import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 11275395112) (lf 155653) (lf 155653)) (lf 57727649128457) (lf 62128917192781) (lf 8523800679)) (node (node (lf 1433735) (lf 117658213859356) (lf 1433735) (lf 1433735)) (lf 62126769446953) (lf 9150593986187843240136) (lf 3187075)) (node (node (lf 18143619768329) (lf 117659958689846) (lf 18143619768329) (lf 18143619768329)) (lf 11585104749883086422042) (lf 1843297) (lf 3260715)) (node (node (lf 87046200935750735069642768) (lf 16643981391) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 963883583378350214) (lf 1941613) (lf 3391835))) (node (node (node (lf 1105927) (lf 14228185172) (lf 1105927) (lf 1105927)) (lf 10994736881380318601250) (lf 1744981) (lf 8389615707)) (node (node (lf 11879456905) (lf 116559507521576) (lf 11879456905) (lf 11879456905)) (lf 3557187603) (lf 68725718605909) (lf 3211529)) (node (node (lf 50031738724379) (lf 15302344762) (lf 50031738724379) (lf 50031738724379)) (lf 139100906021021) (lf 1925283) (lf 3522871)) (node (node (lf 11208532131) (lf 131955757547606) (lf 11208532131) (lf 11208532131)) (lf 110514274869385) (lf 139104396091565) (lf 3359079))) (node (node (node (lf 40134926016521) (lf 17046757502) (lf 40134926016521) (lf 40134926016521)) (lf 130303739076749) (lf 52232641470487) (lf 69827243663455)) (node (node (lf 29138736029701) (lf 116559775957036) (lf 29138736029701) (lf 29138736029701)) (lf 1396180759362289686) (lf 139103322218715) (lf 3227927)) (node (node (lf 8117288054694580748428) (lf 136352327729216) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 140200551866543) (lf 1908841) (lf 3342661)) (node (node (lf 99517145063587) (lf 136354877866086) (lf 99517145063587) (lf 99517145063587)) (lf 1794255) (lf 69826438324327) (lf 3441009))) (node (node (node (lf 95118293082253) (lf 126454038577176) (lf 95118293082253) (lf 95118293082253)) (lf 12819243183) (lf 136903762043093) (lf 17114734785)) (node (node (lf 1237015) (lf 116560312827956) (lf 1237015) (lf 1237015)) (lf 12148088985) (lf 53332690034775) (lf 3391779)) (node (node (lf 14966579351) (lf 15302459464) (lf 14966579351) (lf 14966579351)) (lf 1613893) (lf 136904835915945) (lf 3178833)) (node (lf 56628540137507) (lf 15906480325) (lf 13577312605488510992432) (lf 3441021)))) (node (node (node (node (lf 9518817198302440767492) (lf 12080701492) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10920940892388331929608) (lf 62128917192721) (lf 7986798647)) (node (node (lf 927837191354318982) (lf 131951865233436) (lf 927837191354318982) (lf 927837191354318982)) (lf 97318524526761) (lf 6376087635) (lf 3260675)) (node (node (lf 1261021641035644936) (lf 131953610063926) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 104466222637226) (lf 1585320401457348688) (lf 3178801)) (node (node (lf 88521223381137) (lf 17046683727) (lf 88521223381137) (lf 88521223381137)) (lf 44535120453701) (lf 68727060930605) (lf 3211615))) (node (node (node (lf 581639) (lf 15033491552) (lf 581639) (lf 581639)) (lf 129205167038635) (lf 1531274456545771540) (lf 8523833403)) (node (node (lf 1543675923) (lf 126455112319016) (lf 1543675923) (lf 1543675923)) (lf 3959840803) (lf 53332555767837) (lf 3162383)) (node (node (lf 120409073885339) (lf 138550948364346) (lf 120409073885339) (lf 120409073885339)) (lf 139100905971869) (lf 1892455) (lf 3522875)) (node (node (lf 1368227) (lf 15302656096) (lf 1368227) (lf 1368227)) (lf 7969930299079227113608) (lf 130307497500845) (lf 3539303))) (node (node (node (lf 110512261177481) (lf 98966247473176) (lf 110512261177481) (lf 110512261177481)) (lf 8707655931444491223180) (lf 12618104422856248672278) (lf 1720444884832075870)) (node (node (lf 46731190509573) (lf 126455380754476) (lf 46731190509573) (lf 46731190509573)) (lf 104465886920854) (lf 139103053766813) (lf 3408153)) (node (node (lf 2214846491) (lf 14227767363) (lf 2214846491) (lf 2214846491)) (lf 9371810785588751483038) (lf 66527500755017) (lf 3375433)) (node (node (lf 125906229436579) (lf 138554572243056) (lf 125906229436579) (lf 125906229436579)) (lf 1679437) (lf 110621361578709332567638062) (lf 3539313))) (node (node (node (lf 139271) (lf 139648178307096) (lf 139271) (lf 139271)) (lf 16040583343) (lf 123709622509721) (lf 16980582593)) (node (node (lf 47830836387863) (lf 126455917625396) (lf 47830836387863) (lf 47830836387863)) (lf 16711688361) (lf 69825498701855) (lf 3227941)) (node (node (lf 35736342749209) (lf 138551887888456) (lf 35736342749209) (lf 35736342749209)) (lf 117111747322053) (lf 128108474212521) (lf 3277139)) (node (lf 127005875314855) (lf 15906480269) (lf 8892402629997261095088) (lf 3359103)))) (node (node (node (node (lf 2483101701) (lf 12885426183) (lf 2483101701) (lf 2483101701)) (lf 32438747504683) (lf 132505178546321) (lf 991350)) (node (node (lf 3288473609) (lf 94569274638376) (lf 3288473609) (lf 3288473609)) (lf 106114751766673) (lf 14967087323) (lf 3326211)) (node (node (lf 10805780631) (lf 105565599039546) (lf 10805780631) (lf 10805780631)) (lf 104466155389082) (lf 1585320401323032608) (lf 3473717)) (node (node (lf 8265006124671624773784) (lf 126458065109076) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 57729259970569) (lf 139104396091627) (lf 3342687))) (node (node (node (lf 1630343) (lf 15436144742) (lf 1630343) (lf 1630343)) (lf 59926403964965) (lf 121510599237781) (lf 1711436586065690716)) (node (node (lf 1220629) (lf 139649252048936) (lf 1220629) (lf 1220629)) (lf 1387137825643986964) (lf 68725718556749) (lf 3293455)) (node (node (lf 10478164982626875818004) (lf 12885549120) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 9298023808193998979228) (lf 13208400242012188368934) (lf 3440961)) (node (node (lf 29139809902627) (lf 138553498501216) (lf 29139809902627) (lf 29139809902627)) (lf 8560262142083443753096) (lf 9298240007368015970476) (lf 3309933))) (node (node (node (lf 1155085) (lf 10201096216) (lf 1155085) (lf 1155085)) (lf 1433647) (lf 122060287959238) (lf 17114833145)) (node (node (lf 83418980732527781374738436) (lf 139649520484396) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16711606453) (lf 123709890863261) (lf 3522841)) (node (node (lf 6375596059) (lf 15435874371) (lf 6375596059) (lf 6375596059)) (lf 21475369008) (lf 66528037642281) (lf 3490121)) (node (node (lf 125906229502117) (lf 139654889193596) (lf 125906229502117) (lf 125906229502117)) (lf 7315497029) (lf 9372026984762366017742) (lf 3539315))) (node (node (node (lf 253959) (lf 100066027552796) (lf 253959) (lf 253959)) (lf 35737416622121) (lf 136904298930389) (lf 16712081633)) (node (node (lf 84022336846697872777953286) (lf 139650057355316) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1116998272919437480) (lf 105785658228184424664121374) (lf 3309863)) (node (node (lf 53328528777241) (lf 14362001487) (lf 53328528777241) (lf 53328528777241)) (lf 125358017413317) (lf 7449976939) (lf 3490133)) (node (lf 26940786663461) (lf 909391) (lf 1007699) (lf 3473791)))) (node (node (node (node (lf 4630618117) (lf 13422878792) (lf 4630618117) (lf 4630618117)) (lf 58827831894059) (lf 5704933395) (lf 2040041)) (node (node (lf 82209907429036952849055752) (lf 105564391079976) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8855301943827363070096) (lf 1810525) (lf 3482023)) (node (node (lf 7969714099905612644488) (lf 13893058618) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103916399665309) (lf 1925349) (lf 3408183)) (node (node (lf 2617548835) (lf 139652204838996) (lf 2617548835) (lf 2617548835)) (lf 12101532530700077023240) (lf 139104127639725) (lf 3473761))) (node (node (node (lf 40133852209157) (lf 16644104312) (lf 40133852209157) (lf 40133852209157)) (lf 11068532859376786292748) (lf 118761551593620) (lf 16980484317)) (node (node (lf 46731190509587) (lf 105564659515436) (lf 46731190509587) (lf 46731190509587)) (lf 1499191) (lf 105180088500219139439820828) (lf 3490065)) (node (node (lf 121506572230805) (lf 123158187999296) (lf 121506572230805) (lf 121506572230805)) (lf 140200686117051) (lf 131407277777063) (lf 3547567)) (node (node (lf 29139809902597) (lf 16644866168) (lf 29139809902597) (lf 29139809902597)) (lf 12175328519692063703106) (lf 62129856929839) (lf 3309935))) (node (node (node (lf 24740957888517) (lf 116558433779736) (lf 24740957888517) (lf 24740957888517)) (lf 3154468903) (lf 999917878962077846) (lf 17114800369)) (node (node (lf 117110136348821) (lf 12080144436) (lf 117110136348821) (lf 117110136348821)) (lf 12282306713) (lf 139103053717661) (lf 3326235)) (node (node (lf 14966595743) (lf 13422420040) (lf 14966595743) (lf 14966595743)) (lf 175926222913568) (lf 136904835916005) (lf 3244363)) (node (lf 30239724216359) (lf 14027432133) (lf 62129856946281) (lf 3219847))) (node (node (node (lf 1302673) (lf 109961632350236) (lf 1302673) (lf 1302673)) (lf 62125695672361) (lf 136903762026649) (lf 1144052860462039232)) (node (node (lf 819742003801809030) (lf 109963377180726) (lf 819742003801809030) (lf 819742003801809030)) (lf 1414162721943142426) (lf 140202699612375) (lf 3457321)) (node (node (lf 35736342700049) (lf 1867983) (lf 35736342700049) (lf 35736342700049)) (lf 98530627489893313900199942) (lf 16040960235) (lf 3424599)) (node (lf 57727649128487) (lf 1958095) (lf 8523817079) (lf 10201653272))))) (node (node (node (node (node (lf 286725) (lf 11543085063) (lf 286725) (lf 286725)) (lf 10920688686960707141640) (lf 53331750395921) (lf 8523800663)) (node (node (lf 1433759) (lf 123155772080156) (lf 1433759) (lf 1433759)) (lf 62125695639569) (lf 1794139) (lf 3195139)) (node (node (lf 18143619751945) (lf 123157516910646) (lf 18143619751945) (lf 18143619751945)) (lf 11585104749883086422042) (lf 53332690051153) (lf 3309867)) (node (node (lf 88521357631641) (lf 16644694136) (lf 88521357631641) (lf 88521357631641)) (lf 1035941177416278150) (lf 68727060930667) (lf 3244381))) (node (node (node (lf 73735) (lf 14362001415) (lf 73735) (lf 73735)) (lf 102816082665643) (lf 51132995624981) (lf 8389615675)) (node (node (lf 14026940553) (lf 117659019165736) (lf 14026940553) (lf 14026940553)) (lf 3959873587) (lf 68725718605853) (lf 3326217)) (node (node (lf 10404368998033204142098) (lf 126456320278586) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115557138589) (lf 128658297356450) (lf 3359035)) (node (node (lf 11476967587) (lf 136353804124246) (lf 11476967587) (lf 11476967587)) (lf 114912455614601) (lf 132507057627309) (lf 3424615))) (node (node (node (lf 40134926082057) (lf 85772107743256) (lf 40134926082057) (lf 40134926082057)) (lf 130304812884109) (lf 52232641372183) (lf 14093884496544902529118)) (node (node (lf 46730922074117) (lf 117659287601196) (lf 46730922074117) (lf 46730922074117)) (lf 11437512780695877238806) (lf 123709890977949) (lf 3277079)) (node (node (lf 8117414157133615939732) (lf 138551351017536) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 140200551866527) (lf 66528037642343) (lf 3211591)) (node (node (lf 125905424130211) (lf 138553901154406) (lf 125905424130211) (lf 125905424130211)) (lf 1925327) (lf 69826438324271) (lf 3457393))) (node (node (node (lf 112710479126669) (lf 131951596797976) (lf 112710479126669) (lf 112710479126669)) (lf 11745452199) (lf 119311441764505) (lf 17114603713)) (node (node (lf 17044108140563) (lf 117659824472116) (lf 17044108140563) (lf 17044108140563)) (lf 16711590057) (lf 69825498701915) (lf 3424547)) (node (node (lf 14966841503) (lf 126457259802696) (lf 14966841503) (lf 14966841503)) (lf 46734412161093) (lf 132506789388489) (lf 3211601)) (node (lf 56628540203047) (lf 13758931085) (lf 13577312605488510795824) (lf 3473789)))) (node (node (node (node (lf 1335431) (lf 12214255623) (lf 1335431) (lf 1335431)) (lf 10920940892388331913224) (lf 101553901283135817486237712) (lf 7986667575)) (node (node (lf 1187857) (lf 136349911810076) (lf 1187857) (lf 1187857)) (lf 106114751783085) (lf 6376087579) (lf 3285391)) (node (node (lf 1261025489527685128) (lf 136351656640566) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 104466222637210) (lf 1585320401457348640) (lf 3375413)) (node (node (lf 123705863938201) (lf 117661971955796) (lf 123705863938201) (lf 123705863938201)) (lf 57729259986953) (lf 62129722466349) (lf 3244383))) (node (node (node (lf 1122439) (lf 1867783) (lf 1122439) (lf 1122439)) (lf 129205167022243) (lf 1531270608053633044) (lf 8255266875)) (node (node (lf 1812111379) (lf 131952670539816) (lf 1812111379) (lf 1812111379)) (lf 1482805) (lf 68725987057741) (lf 3211535)) (node (node (lf 119857371906203) (lf 139650460008506) (lf 119857371906203) (lf 119857371906203)) (lf 139100905906333) (lf 57731273252903) (lf 3350935)) (node (node (lf 1400995) (lf 126458870415456) (lf 1400995) (lf 1400995)) (lf 8560226109437932765320) (lf 139104127393965) (lf 3211625))) (node (node (node (lf 110512261243017) (lf 100065759117336) (lf 110512261243017) (lf 110512261243017)) (lf 8707709976289488486540) (lf 12618104419007622332438) (lf 1720444884563640414)) (node (node (lf 46732801187861) (lf 131952938975276) (lf 46732801187861) (lf 46732801187861)) (lf 12953510069) (lf 123709890928845) (lf 3424537)) (node (node (lf 2214846487) (lf 14362001475) (lf 2214846487) (lf 2214846487)) (lf 9371810785588483047582) (lf 66527500754985) (lf 3408201)) (node (node (lf 99517413531813) (lf 139654083887216) (lf 99517413531813) (lf 99517413531813)) (lf 5436448837) (lf 140203907735783) (lf 3359091))) (node (node (node (lf 253969) (lf 92369446043676) (lf 253969) (lf 253969)) (lf 8781505959783715651750) (lf 136903762043081) (lf 16980517089)) (node (node (lf 47832447000599) (lf 131953475846196) (lf 47832447000599) (lf 47832447000599)) (lf 16711688345) (lf 69825364451415) (lf 3211559)) (node (node (lf 53328528793625) (lf 139651399532616) (lf 53328528793625) (lf 53328528793625)) (lf 125907840344261) (lf 136905372803273) (lf 3375445)) (node (lf 100617059360931) (lf 663631) (lf 1007735) (lf 3383707)))) (node (node (node (node (lf 4630585349) (lf 12886007872) (lf 4630585349) (lf 4630585349)) (lf 32438613270563) (lf 8855446076609906966672) (lf 8121139304)) (node (node (lf 5435957257) (lf 98967321215016) (lf 5435957257) (lf 5435957257)) (lf 132503030833297) (lf 14832853147) (lf 3350935)) (node (node (lf 10268876937) (lf 12482797626) (lf 10268876937) (lf 10268876937)) (lf 106115557187757) (lf 15101305041) (lf 3506485)) (node (node (lf 8265006124671624741008) (lf 131955623329876) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 12101532530700077023300) (lf 132507057873069) (lf 3375457))) (node (node (node (lf 1122313) (lf 16107044871) (lf 1122313) (lf 1122313)) (lf 59926403915789) (lf 120960776315076) (lf 208915598884972)) (node (node (lf 29138736029715) (lf 98967589650476) (lf 29138736029715) (lf 29138736029715)) (lf 169328347742228) (lf 51132995575837) (lf 3326223)) (node (node (lf 10478164982626875768844) (lf 13893107776) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 106115691405495) (lf 13208400238713586106406) (lf 3473729)) (node (node (lf 29140078338083) (lf 139653010145376) (lf 29140078338083) (lf 29140078338083)) (lf 745549) (lf 1957999) (lf 3211631))) (node (node (node (lf 15944059559941) (lf 109961363914776) (lf 15944059559941) (lf 15944059559941)) (lf 3288719403) (lf 999917878962077846) (lf 17114833137)) (node (node (lf 99516339658901) (lf 100067638165556) (lf 99516339658901) (lf 99516339658901)) (lf 12953510057) (lf 139103322218653) (lf 3195163)) (node (node (lf 6375596055) (lf 16107044931) (lf 6375596055) (lf 6375596055)) (lf 21475368992) (lf 62129453998121) (lf 3539273)) (node (lf 1368103) (lf 5167947789) (lf 8855513644349823500462) (lf 3252619))) (node (node (node (lf 385055) (lf 102265050841116) (lf 385055) (lf 385055)) (lf 62125695688745) (lf 123709622493337) (lf 16712081601)) (node (node (lf 84023517438318590189256710) (lf 102266795671606) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1116998272919339160) (lf 105785658223678075989245982) (lf 3375401)) (node (node (lf 35736342732817) (lf 15033172047) (lf 35736342732817) (lf 35736342732817)) (lf 125358554316997) (lf 7315742763) (lf 3539285)) (node (lf 22542605918217) (lf 1712335) (lf 1007667) (lf 3506559)))) (node (node (node (node (lf 2483200005) (lf 1105999) (lf 2483200005) (lf 2483200005)) (lf 58827831861283) (lf 6107619411) (lf 2040025)) (node (node (lf 9731940489) (lf 11274838056) (lf 9731940489) (lf 9731940489)) (lf 3691421747) (lf 53332555817045) (lf 3514795)) (node (node (lf 1269787) (lf 116560715481146) (lf 1269787) (lf 1269787)) (lf 139100906021045) (lf 1876131) (lf 3424567)) (node (node (lf 2885984291) (lf 123159664394326) (lf 2885984291) (lf 2885984291)) (lf 12101532530700077006856) (lf 139104396091621) (lf 3490145))) (node (node (node (lf 40134925950981) (lf 16912449543) (lf 40134925950981) (lf 40134925950981)) (lf 11068532859376786243596) (lf 120960574849172) (lf 16980353213)) (node (node (lf 46732801122323) (lf 11543273516) (lf 46732801122323) (lf 46732801122323)) (lf 30239992635415) (lf 105181121531399715726917660) (lf 3178773)) (node (node (lf 103914386137229) (lf 15302393920) (lf 103914386137229) (lf 103914386137229)) (lf 105015911309487) (lf 16040911047) (lf 3178821)) (node (node (lf 29140078338053) (lf 16913301628) (lf 29140078338053) (lf 29140078338053)) (lf 1695949) (lf 69826572574823) (lf 3342703))) (node (node (node (lf 9887797112474236461060) (lf 117657945423896) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 7449468971) (lf 122060220711062) (lf 17114800353)) (node (node (lf 98966516727957) (lf 109963242962996) (lf 98966516727957) (lf 98966516727957)) (lf 16711606441) (lf 139103053652125) (lf 3375389)) (node (node (lf 10671579287) (lf 116561655005256) (lf 10671579287) (lf 10671579287)) (lf 565315) (lf 128108608659625) (lf 3260747)) (node (lf 56628003282983) (lf 14832771277) (lf 62129856946257) (lf 3375485))) (node (node (node (lf 1433745) (lf 10469629980) (lf 1433745) (lf 1433745)) (lf 35737416605713) (lf 136904298930377) (lf 1144052859925168320)) (node (node (lf 1253401) (lf 12214460470) (lf 1253401) (lf 1253401)) (lf 1414197357163462698) (lf 8265145767599913156766) (lf 3522857)) (node (node (lf 53328528744465) (lf 15435874383) (lf 53328528744465) (lf 53328528744465)) (lf 98531217785703672605851654) (lf 1941739) (lf 3473751)) (node (lf 57727112241161) (lf 1712209) (lf 8121147495) (lf 10469212167))))) (node (node (node (node (node (lf 286739) (lf 11543830572) (lf 286739) (lf 286739)) (lf 10920940892388331929636) (lf 62128917192777) (lf 8523800631)) (node (node (lf 1695903) (lf 15302098972) (lf 1695903) (lf 1695903)) (lf 62126769446929) (lf 6376104027) (lf 3227907)) (node (node (lf 10330320810210796666888) (lf 15302311990) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 105015911211163) (lf 53332690051105) (lf 3391789)) (node (node (lf 106113677910173) (lf 16912449615) (lf 106113677910173) (lf 106113677910173)) (lf 1035945575865442438) (lf 68726792478765) (lf 3277149))) (node (node (node (lf 188423) (lf 14362402902) (lf 188423) (lf 188423)) (lf 102815948431523) (lf 51132995510293) (lf 8523833451)) (node (node (lf 11879587985) (lf 123156577386536) (lf 11879587985) (lf 11879587985)) (lf 3691405347) (lf 53332555767885) (lf 3244301)) (node (node (lf 10404369013426501148690) (lf 131953878499386) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 103915996946589) (lf 15906676933) (lf 3391803)) (node (node (lf 1351843) (lf 138552827412566) (lf 1351843) (lf 1351843)) (lf 119310502125705) (lf 139104127590605) (lf 3457383))) (node (node (node (lf 79791760605864921497911300) (lf 92369177608216) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 6936768500368374268044) (lf 65427317907479) (lf 1720444884832141422)) (node (node (lf 46732801155093) (lf 123156845821996) (lf 46732801155093) (lf 46732801155093)) (lf 1396180759362191382) (lf 139103053766869) (lf 3293463)) (node (node (lf 8117414157133615939724) (lf 139650862661696) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 140200551833775) (lf 62129454243913) (lf 3227975)) (node (node (lf 99517413499043) (lf 139653412798566) (lf 99517413499043) (lf 99517413499043)) (lf 1925339) (lf 69826438291503) (lf 3482023))) (node (node (node (lf 112711552966797) (lf 136349643374616) (lf 112711552966797) (lf 112711552966797)) (lf 16040452267) (lf 123709622509769) (lf 16980582641)) (node (node (lf 30238247673875) (lf 123157382692916) (lf 30238247673875) (lf 30238247673875)) (lf 16711590041) (lf 69825498701911) (lf 3506467)) (node (node (lf 1318945) (lf 131954818023496) (lf 1318945) (lf 1318945)) (lf 46734143692805) (lf 136904835899593) (lf 3342673)) (node (lf 88859811084653856798556166) (lf 15906611405) (lf 13577312605488242360368) (lf 3506557)))) (node (node (node (node (lf 1327238) (lf 12214919222) (lf 1327238) (lf 1327238)) (lf 8560081976655523119240) (lf 101553901350691461298487312) (lf 2039929)) (node (node (lf 5435957261) (lf 138548935098396) (lf 5435957261) (lf 5435957261)) (lf 132503030849709) (lf 8255135771) (lf 3293443)) (node (node (lf 1261025489527668744) (lf 138550679928886) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 855787295844155546) (lf 12986944728738600452128) (lf 3391797)) (node (node (lf 106113677893777) (lf 123159530176596) (lf 106113677893777) (lf 106113677893777)) (lf 57729796874309) (lf 68726792233005) (lf 3277151))) (node (node (node (lf 1237127) (lf 1867911) (lf 1237127) (lf 1237127)) (lf 1053937981860438178) (lf 12544200348022960848916) (lf 2072701)) (node (node (lf 3422724115) (lf 136350717116456) (lf 3422724115) (lf 3422724115)) (lf 169328347856932) (lf 53332555702301) (lf 3244303)) (node (node (lf 119859250970779) (lf 12885450816) (lf 119859250970779) (lf 119859250970779)) (lf 9298023808194401697948) (lf 61029808136231) (lf 3375425)) (node (node (lf 1351717) (lf 131956428636256) (lf 1351717) (lf 1351717)) (lf 8560262138234951729288) (lf 9298240007368016167116) (lf 3359083))) (node (node (node (lf 756688309946753158) (lf 102264782405656) (lf 756688309946753158) (lf 756688309946753158)) (lf 8707709974640019669132) (lf 12618104422856248573974) (lf 17114587327)) (node (node (lf 46732801122309) (lf 136350985551916) (lf 46732801122309) (lf 46732801122309)) (lf 12282405033) (lf 123709890928797) (lf 3473689)) (node (node (lf 6375612447) (lf 15033172035) (lf 6375612447) (lf 6375612447)) (lf 1581121) (lf 57731273269289) (lf 3424585)) (node (node (lf 125905692598437) (lf 138555109113976) (lf 125905692598437) (lf 125905692598437)) (lf 6241787981) (lf 140203773485287) (lf 3391859))) (node (node (node (lf 385041) (lf 94568469331996) (lf 385041) (lf 385041)) (lf 1450033) (lf 119311441666201) (lf 16980517057)) (node (node (lf 47832446984211) (lf 136351522422836) (lf 47832446984211) (lf 47832446984211)) (lf 16711491737) (lf 69825364418591) (lf 3227943)) (node (node (lf 53330676293663) (lf 14227767375) (lf 53330676293663) (lf 53330676293663)) (lf 125908377215173) (lf 136904835670185) (lf 3391829)) (node (lf 8486285992611741450374) (lf 647239) (lf 974931) (lf 3408255)))) (node (node (node (node (lf 1409392645) (lf 1105987) (lf 1409392645) (lf 1409392645)) (lf 58826892337187) (lf 5839167571) (lf 8121139304)) (node (node (lf 3288604689) (lf 100066832859176) (lf 3288604689) (lf 3288604689)) (lf 8855301943827497320616) (lf 14967070875) (lf 3416479)) (node (node (lf 14563877013) (lf 109963645616186) (lf 14563877013) (lf 14563877013)) (lf 106115557187741) (lf 8302034753247350751392) (lf 3522869)) (node (node (lf 8265006124671490523280) (lf 136353669906516) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 12101424440460528091144) (lf 139104127639781) (lf 3408225))) (node (node (node (lf 22541129293829) (lf 16107233392) (lf 22541129293829) (lf 22541129293829)) (lf 11068262641749675245580) (lf 990910679573102740) (lf 208915598884956)) (node (node (lf 46730922074131) (lf 100067101294636) (lf 46730922074131) (lf 46730922074131)) (lf 12685058197) (lf 68725718556701) (lf 3408145)) (node (node (lf 88521223397525) (lf 116561118134336) (lf 88521223397525) (lf 88521223397525)) (lf 106115691405487) (lf 108203214782563847118569510) (lf 3506497)) (node (node (lf 29140078370853) (lf 15436906598) (lf 29140078370853) (lf 29140078370853)) (lf 876611) (lf 62129856929895) (lf 3260783))) (node (node (node (lf 24740957921293) (lf 10201194520) (lf 24740957921293) (lf 24740957921293)) (lf 3288719399) (lf 122060287959190) (lf 17114833121)) (node (node (lf 117108525703317) (lf 102266661453876) (lf 117108525703317) (lf 117108525703317)) (lf 12953510041) (lf 139103053717709) (lf 3244315)) (node (node (lf 10805829787) (lf 16643981379) (lf 10805829787) (lf 10805829787)) (lf 175926222913568) (lf 66527500509225) (lf 3162443)) (node (lf 30239321546787) (lf 7315628109) (lf 9372026984762365821102) (lf 3449251))) (node (node (node (lf 9961593105864873607174) (lf 105563585773596) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62126769446959) (lf 136903762026697) (lf 16711950529)) (node (node (lf 84023517546408279781031942) (lf 105565330604086) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1116998272785121432) (lf 123710025195735) (lf 3408169)) (node (node (lf 53328528777233) (lf 15034081376) (lf 53328528777233) (lf 53328528777233)) (lf 1630279) (lf 7449960491) (lf 3359063)) (node (lf 57727112241189) (lf 1695943) (lf 679987) (lf 3539327)))) (node (node (node (node (lf 4630683653) (lf 1695879) (lf 4630683653) (lf 4630683653)) (lf 10994520702001000833058) (lf 5839151123) (lf 8523849851)) (node (node (lf 11879456909) (lf 109962437656616) (lf 11879456909) (lf 11879456909)) (lf 3959857203) (lf 68725987057755) (lf 3547567)) (node (node (lf 32437673631771) (lf 117660227125306) (lf 32437673631771) (lf 32437673631771)) (lf 103916399599773) (lf 1925351) (lf 3473719)) (node (node (lf 2886000675) (lf 15302574166) (lf 2886000675) (lf 2886000675)) (lf 114912455614661) (lf 132507057823917) (lf 3514795))) (node (node (node (lf 22541666230281) (lf 16912539772) (lf 22541666230281) (lf 22541666230281)) (lf 95119232770189) (lf 990910679573102740) (lf 139104060407996)) (node (node (lf 29139004497941) (lf 109962706092076) (lf 29139004497941) (lf 29139004497941)) (lf 1396146124410372118) (lf 105181121517887267174711324) (lf 3195157)) (node (node (lf 121508719730837) (lf 126456722931776) (lf 121508719730837) (lf 121508719730837)) (lf 105015911309471) (lf 131407143297191) (lf 3195205)) (node (node (lf 10773096719422698307588) (lf 17047519358) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 1794253) (lf 62129856897071) (lf 3375473))) (node (node (node (lf 9887797121270329483268) (lf 123155503644696) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7449468967) (lf 123709622509781) (lf 17114800321)) (node (node (lf 116558702772373) (lf 12080242740) (lf 116558702772373) (lf 116558702772373)) (lf 16711606425) (lf 9298167940976811278492) (lf 3391773)) (node (node (lf 12819095707) (lf 117661166649416) (lf 12819095707) (lf 12819095707)) (lf 581699) (lf 132506789404841) (lf 3293515)) (node (lf 56628540153895) (lf 15906513101) (lf 62129856913457) (lf 3391869))) (node (node (node (lf 1695889) (lf 13892812828) (lf 1695889) (lf 1695889)) (lf 62126769446957) (lf 136904298930329) (lf 1144050660901912768)) (node (node (lf 18143619768341) (lf 13893025846) (lf 18143619768341) (lf 18143619768341)) (lf 1414197357163462682) (lf 9371954918371161129118) (lf 3195179)) (node (node (lf 53330676293657) (lf 16107044943) (lf 53330676293657) (lf 53330676293657)) (lf 98531217821735768159698950) (lf 16040943787) (lf 3490135)) (node (lf 26940786647049) (lf 62127843418185) (lf 8121147479) (lf 10470088732))))) (node (node (node (node (node (lf 548899) (lf 12080021511) (lf 548899) (lf 548899)) (lf 10920940888539839889416) (lf 53331750363153) (lf 7986798679)) (node (node (lf 1695919) (lf 126454307012636) (lf 1695919) (lf 1695919)) (lf 91882494582086001678942224) (lf 6241869851) (lf 3252619)) (node (node (lf 1261025489527685140) (lf 126456051843126) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 855787295844155546) (lf 53332689952801) (lf 3457327)) (node (node (lf 123705863954589) (lf 16913129596) (lf 123705863954589) (lf 123705863954589)) (lf 1646665) (lf 68727060930637) (lf 3162463))) (node (node (node (lf 319495) (lf 15033171975) (lf 319495) (lf 319495)) (lf 129204227498147) (lf 1531274456545771588) (lf 8523833435)) (node (node (lf 7674638256168252833928) (lf 15302197288) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3691405331) (lf 68725987057749) (lf 3326221)) (node (node (lf 102815008792731) (lf 136351925076026) (lf 102815008792731) (lf 102815008792731)) (lf 139100905971885) (lf 1062977070777794724) (lf 3440955)) (node (node (lf 11476983971) (lf 139652339056726) (lf 11476983971) (lf 11476983971)) (lf 8560262142083443769540) (lf 139104127590573) (lf 3506535))) (node (node (node (lf 110511187435657) (lf 94568200896536) (lf 110511187435657) (lf 110511187435657)) (lf 8707709976289488486564) (lf 12618104422856248672326) (lf 1720444884832141406)) (node (node (lf 29139004465157) (lf 15302230060) (lf 29139004465157) (lf 29139004465157)) (lf 12819292311) (lf 121510733455517) (lf 3375385)) (node (node (lf 8117414157133615890572) (lf 13422362691) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 140200551833759) (lf 62129454243881) (lf 3342663)) (node (node (lf 125905692565667) (lf 136355548954736) (lf 125905692565667) (lf 125905692565667)) (lf 128657491869900) (lf 110620845065368920025317422) (lf 3506545))) (node (node (node (lf 112161729937549) (lf 138548666662936) (lf 112161729937549) (lf 112161729937549)) (lf 16040452263) (lf 136904298930391) (lf 16980582625)) (node (node (lf 30238650343447) (lf 15302295604) (lf 30238650343447) (lf 30238650343447)) (lf 12953395353) (lf 53332690001951) (lf 3178789)) (node (node (lf 35736342749213) (lf 136352864600136) (lf 35736342749213) (lf 35736342749213)) (lf 11953832472922519257092) (lf 136904835899561) (lf 3195219)) (node (lf 88859811120685952352403462) (lf 14832738445) (lf 13577312604388730732592) (lf 3539325)))) (node (node (node (node (lf 872488965) (lf 12483354682) (lf 872488965) (lf 872488965)) (lf 1400875) (lf 123709085556937) (lf 8121139304)) (node (node (lf 2214731785) (lf 139648446742556) (lf 2214731785) (lf 2214731785)) (lf 97318390276241) (lf 104576584825608357357961242) (lf 3318163)) (node (node (lf 10268893333) (lf 139650191573046) (lf 10268893333) (lf 10268893333)) (lf 103366643761306) (lf 1585320401457250336) (lf 3424565)) (node (node (lf 123705863938193) (lf 15302557780) (lf 123705863938193) (lf 123705863938193)) (lf 44535120437257) (lf 13429734148749316948012) (lf 3318163))) (node (node (node (lf 1368199) (lf 15435874311) (lf 1368199) (lf 1368199)) (lf 1417261) (lf 1531274456545656852) (lf 68727732019293)) (node (node (lf 1812127763) (lf 138549740404776) (lf 1812127763) (lf 1812127763)) (lf 169328347856916) (lf 68725987057693) (lf 3260687)) (node (node (lf 1286173) (lf 109964048269376) (lf 1286173) (lf 1286173)) (lf 9298023808194401632412) (lf 13208400242012188368966) (lf 3408193)) (node (node (lf 24741763391523) (lf 136354475212896) (lf 24741763391523) (lf 24741763391523)) (lf 8560262142083443769480) (lf 8855504637150434525356) (lf 3178861))) (node (node (node (lf 900812294115631238) (lf 105563317338136) (lf 900812294115631238) (lf 900812294115631238)) (lf 8707709976289488437388) (lf 119311441649815) (lf 140203706269886)) (node (node (lf 83417800140907063963435012) (lf 138550008840236) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12282405017) (lf 139103322218701) (lf 3490073)) (node (node (lf 2080595991) (lf 1867843) (lf 2080595991) (lf 2080595991)) (lf 175926222913568) (lf 66528037642313) (lf 3457353)) (node (node (lf 125906229469349) (lf 139654620758136) (lf 125906229469349) (lf 125906229469349)) (lf 6241755205) (lf 140203773452463) (lf 3424627))) (node (node (node (lf 647185) (lf 98966515908636) (lf 647185) (lf 647185)) (lf 35737416622125) (lf 136903762043033) (lf 16980385985)) (node (node (lf 47832447049751) (lf 138550545711156) (lf 47832447049751) (lf 47832447049751)) (lf 864791196094234776) (lf 105784551419033653416149022) (lf 3260711)) (node (node (lf 35736342732825) (lf 14228774996) (lf 35736342732825) (lf 35736342732825)) (lf 125908377247941) (lf 1925227) (lf 3424597)) (node (lf 1384489) (lf 778319) (lf 974899) (lf 3441023)))) (node (node (node (node (lf 2483134469) (lf 13422362631) (lf 2483134469) (lf 2483134469)) (lf 58827831877675) (lf 6107603027) (lf 991336)) (node (node (lf 5436219409) (lf 102265856147496) (lf 5436219409) (lf 5436219409)) (lf 8855301943827497287824) (lf 122060556427418) (lf 3449251)) (node (node (lf 10805780617) (lf 12482895930) (lf 10805780617) (lf 10805780617)) (lf 103916399665325) (lf 1892581) (lf 3359031)) (node (node (lf 1335331) (lf 138552693194836) (lf 1335331) (lf 1335331)) (lf 12101532526851584983048) (lf 130307900350637) (lf 3440993))) (node (node (node (lf 22541666164741) (lf 16643981319) (lf 22541666164741) (lf 22541666164741)) (lf 11068532859376786292772) (lf 120960776315028) (lf 208915598770268)) (node (node (lf 29139004465171) (lf 102266124582956) (lf 29139004465171) (lf 29139004465171)) (lf 103366241058964) (lf 68725718491165) (lf 3457297)) (node (node (lf 121506840682651) (lf 117660629778496) (lf 121506840682651) (lf 121506840682651)) (lf 106115691405471) (lf 13208400242012120989734) (lf 3522881)) (node (node (lf 24741763391493) (lf 16107995248) (lf 24741763391493) (lf 24741763391493)) (lf 876635) (lf 69826572574827) (lf 3285391))) (node (node (node (lf 42334217707533) (lf 13892780056) (lf 42334217707533) (lf 42334217707533)) (lf 7449485359) (lf 118761685827734) (lf 17114833089)) (node (node (lf 117110136316053) (lf 105565196386356) (lf 117110136316053) (lf 117110136316053)) (lf 16711688375) (lf 121510330736797) (lf 3277083)) (node (node (lf 12819112095) (lf 16912449603) (lf 12819112095) (lf 12819112095)) (lf 175926222913568) (lf 13282196226605860044872) (lf 3195211)) (node (lf 56627600613411) (lf 7315496973) (lf 1974385) (lf 3187075))) (node (node (node (lf 1187975) (lf 10469531676) (lf 1187975) (lf 1187975)) (lf 35737416605737) (lf 119311307448473) (lf 1144052860462170304)) (node (node (lf 118209782161559) (lf 12214362166) (lf 118209782161559) (lf 118209782161559)) (lf 1531963) (lf 140202833862871) (lf 3424553)) (node (node (lf 53330676293661) (lf 1867855) (lf 53330676293661) (lf 53330676293661)) (lf 56630687899719) (lf 13355992209000642732074) (lf 3408215)) (node (lf 26940786663433) (lf 1827023) (lf 1666398940255895602) (lf 10200743943)))) (node (node (node (node (lf 4630814725) (lf 14227767303) (lf 4630814725) (lf 4630814725)) (lf 10994736874783114616866) (lf 102157552558725185994768402) (lf 8389615723)) (node (node (lf 10805715081) (lf 11274936360) (lf 10805715081) (lf 10805715081)) (lf 3557187619) (lf 53332555816989) (lf 3178761)) (node (node (lf 32437539397651) (lf 123157785346106) (lf 32437539397651) (lf 32437539397651)) (lf 139100906021037) (lf 1892515) (lf 3506487)) (node (node (lf 10699336765825203077155) (lf 126458199326806) (lf 10699336765825203077155) (lf 10699336765825203077155)) (lf 119310502125765) (lf 139104396091597) (lf 3539297))) (node (node (node (lf 40133852274697) (lf 17046683655) (lf 40133852274697) (lf 40133852274697)) (lf 130303739125925) (lf 1761367) (lf 2089087)) (node (node (lf 46731190542357) (lf 11543371820) (lf 46731190542357) (lf 46731190542357)) (lf 1396180759362289702) (lf 123709890978005) (lf 3211543)) (node (node (lf 6936696433977169445004) (lf 131954281152576) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 140200551866551) (lf 1071984270166769830) (lf 3227973)) (node (node (lf 95119098552483) (lf 131956831289446) (lf 95119098552483) (lf 95119098552483)) (lf 1925325) (lf 69826572574767) (lf 3408241))) (node (node (node (lf 9887797121271134789636) (lf 15302066200) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 11142328842871013457958) (lf 119311441764553) (lf 17114734817)) (node (node (lf 116560313385109) (lf 13893009460) (lf 116560313385109) (lf 116560313385109)) (lf 16711688373) (lf 1826911) (lf 3178785)) (node (node (lf 14966579355) (lf 123158724870216) (lf 14966579355) (lf 14966579355)) (lf 680003) (lf 136904835915977) (lf 3342667)) (node (lf 30239724199971) (lf 14832738501) (lf 13577312605488510992464) (lf 3416479))) (node (node (node (lf 1302663) (lf 116558702215196) (lf 1302663) (lf 1302663)) (lf 35737416572945) (lf 136903761928345) (lf 3162371)) (node (node (lf 13745439023113) (lf 116560447045686) (lf 13745439023113) (lf 13745439023113)) (lf 1414197357163397146) (lf 9371954918370892693662) (lf 3244331)) (node (node (lf 53330676293649) (lf 16107823216) (lf 53330676293649) (lf 53330676293649)) (lf 127008023060679) (lf 1925291) (lf 3539287)) (node (lf 57727112224777) (lf 44535388905489) (lf 8121147447) (lf 11274616839))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x129c2144b9f85460d3c5ceca1117212e6e2f884289733039c0728a06972f17d42144ac989be116a37ccac90df12e565918428972718cc53085e6972303ac30582c0860f049c18346cb8d961f543cb8b7c8da31f54365469d8d3a1b42355c6ab00e928f651e810c971f1cc438d8b54971b019412646998d321be25c5c0750ec21f5c3544a2b8cca199c4e589b3050212a451583588def1f5437b4b8983a20ada5c3ca670a212e1633389b29707082c505c35714161bda5c0c40502fa0e6c1ab8b7f94161d325bec4050a211d663ac83b896f705bc1a94b7981ee115a5bbc17d020d2dd6140835896e705c45b74b7186c210ba5b7c04302192db62fd89c496d7046c0b2814496d302c40a34b67818a10aa5b2c1b704151d6e3c2868b87721a2c3ad4b6381c22b82127c065049d2d863ce86ce96bf041c5aec34f16b7282c3654b59853a28ba5abc553080a0e625aac60903ba0afa5a9c27d0b122d463118b4f8c6628641a84b4d804a009c1614a818be617bc5404b4b83ba15341034b4982fa29ac3194b47818a0aca3bac7eb0ee91aee249812a81a30024068867f0fae1aea5a2c5f90c212d0e27a84508fd31fa43f5870a9683283c3ed4b3b8ffa2cea59fc51f00192cf64428517110d2cee50688848b2316442cf83c6967303dc22a4b3786fe11423aac5f90c1d1a06340875507712cd607b8ae0966716ec27286489663078c0f08a06965f1f643414495861612543274b2d8c3a18ca595c7d50fc115e62bc85d504d2099418441958c0a16ec2a389ea8323064403c8194811f024404783568c97057c24a84fc8c93192c2f58648965318a417d4b278bde17cc3234b258aaa185a591c7e10edf1f543b74b218c0a0b0258fc22506112c762f9863496372b4c0448b13824e0cf41854ad384462c4a1d7c3af15a527a642b89e910bd2c663ab83b8962f036457d4b15862e0c2a589c33b06112c461a08343011127a62d3851913d218f2587c225061d2c3606a8afa9617115c41243378bde184219ac335066d2c26272864685130a240444b0781aa046221ec36d08792c1652a87da9607129c2884b0188aa216a57fc225048d2bf6190830a95f7136421b4af98a420f1a57bc60f15eb150c579c8a715e3145c4544aef864e071415b46dd8fbe1b72576caad05652bae2a18ae99582217a573c63d0b4e217a572c2e310912816159870d940a1c321d7cac7075a0ebc1b5841295c70dcc1d44ae186fe115a56fc5fd0c212b7625a8adb8c4618d256cc5f10c6914f629e864e95a72b4c1ec4ad78bfe184256ac813141a24ea569c3af075a0da42094ad18bfe184a567c29b05612b362fd8612866f0cdc0444acb84c2055c0444ac98d321c42563c3f307ea0eba562c805141a231a362c8e71012283234ac6950f2a1442347c68f0d890f661d783ad07b20dca34bc6970f2d2b0e20a842a9583145c4304abf89ee115255ec51711d12aee35f8ab98fb21b4a382c7df0e092ade41a800c956b20e40064ab3893210da558c80900192abe453880114192ab64f7872e955720140064aa98d7e2a9e3ec86fc954b217c551c7f9141918562a08614954318444324a9f8c222a62510ca210db92a762d3863c9537199c42e4a9985da2a5e17088ec952b22b444c8669115d2a4e23f847713290b9e17682e712812a462a1860e951f20844b78088951b18444ca4a8b90260032544c80f00191c0636b87b70e012a1e46b88ef0cd223b2542c2e505c222b2541c47f08da268a377c7b70ddd2a0652e8350948b16545224a7f8c8629f652a879294f70f7c1b84a79820e1c5e38b87eb0d8d29de2de85b514eb01d41dc86ab14e71f643ab4a71878a1372537c361087129b6266843694d728641ac4a698a16299e39a879b8f3a1e6a532c50b14c71f743ef879494c3285c3df4a5f94aa1ef252ec645148329043f447a38faa1e8a390c69d0e41296e25481770a15296608d82fc94af05dc1aa4a558fd61fa2529c7a30faa1fba0adc15b01f129460948496949f13942854a4d82de0d62525c7ef0e371f5438d4a498fde291e3ea8778948b16941e34a438a2e258a520c7eb0e5928fe34e8714947b1c343ef86c894771a6c3894a39896a18d23e5c7cb0bed1a7e03a80450d521f5c34f4a3781b20ada51ac319056d28ce30485309463018412746b38e8e1a4e03a86930d6528be0da82ac945b01840534a2b93f610a2514c17d06a51dc64fb87e08d371a6c3b84a27853a0aba512c4bf09960f1a511ca1906a528863ef872e943f05f450ec353143718d450cc72f142f1f7c3ee4a158fd61e82509c60904ee07741a782bf14231cb4507c7eb0e2d283628d800c94171f543984a09826604c402c811f023a281e00480750d061f643554a058d2a1cbc1a74a038bda10a202ec1330262017408f86a50d0f0024342c6870d09280614e82ac93ff0a6c15649fd85360aba39bc69d0e6d27ee397876d8fbe1db24fcc00907721a143e9875893ef1a5c38749f58c4618ca348c0090d261a424f9c129061d27c638b82c093df1f7c386418f80ea0a1c35487d70e11061e0c78187011127b645582e311d527ae0ee853093d3132426d83c693cf078c2de853093cb03bc27389e3889217d416049e1880212b428849df893e138428549dd920e150c48449db86da10ca4ecc9b513af150c4db49d5919a271c4e9c27d06a1) (ReplayFast.packedGroup 6 0x31de423885304ee0d4439a879b0cce2174254866502ee1444202886298df246c470899518de23fa63ac5d318e703845904c6f918231bc4504c7183aa06bc1014c6f90fe216415187b505be24d40b78a130a3e2642636c605057d31ae15181d9042230d615f85eb05f52e6644f889b140d2c664a68973104e281a518c2750b0629d2410c31d14611ff634987908fd70a6c3eb82af13de1c623efc29f05421a1a189c3e507c210ea186c127067a0c32148c33f06110a2e189828b05220c1e19a830701111f66249830e8faf0a6c16047d585360afa3e9c24b0b260f1a3e8c2a314251f3e3058c6a8f9b20a400647c5907a00323e1c7f900191ede406800c8f6b208400647ad904a00323d2c7fd00191e76416800c8f1f21040064787900200323c0c81900191df640e83c68e57206c00643f5806200321c2c3f507090e061fa838087070fd41c1437d87da0df21bdc3ed06f50de61f6837886fb0d741be437b86ba0dea1bcc35d06f11b6639586d88d4f1cac35346a38e561a8a1dcc78f077101d63c7807480131e3c00446898f6e1a223b4c7b70f691bb63e986ec8dd31f4c37446c18fa61b023a2c7d30e891ae63ec86b88ecf1f6458c46838fb21a0a39ec7d90e791af63ec86bc8d531f5c35447398fae1e1a37dc7390df51b8e3ea86e28d6f1f5435b474d8faa1d32370c7df0dc1123e3ef848e8d6b1f7c35a47258fbe1c92356c79d0d591d763ce877c8ea31e743a8425f8f8a097a358c7c50d611d3e3e287c28e0f1f143d246e58f8a1d3a2bbc7eb0aed17de3e885f68dc71f3c2fb46e18f9a17da2bbc7ad0aed123e3c0848e883f1da420f46b98ece107a1dcc75d0771097e383825e833f1b940cf46b78dc6067a35ac6e1033d026635a80988d631adc04c46ad8d72026203ac6b100e91aa635480748d1b1ab403a40098d1a0022344c689001128ae3288a2a93cb00945cc47578c1627922bcc3f10ead0fe61fc85788d3f008c34f49e78c12279a590c46b15c1174e1518b2083cf009c0f340f1804a03c20f2c02703c9107e1af841e8b930fc42e4440b87d6102a1b3c35b06cd171e1f885c689e70fbc27944ef87de13ba278c3ef09e10116011804486fb00a41be437b80520dea1bcc02906f110361f5840c81eb009407a40f3804a03ca1f9c3f31869013e015804e809b00ac026441387e6104a07cc02d01f107b601781ec89fb0fe42e943f787ee13f22e8c3f90ba117561fc85d489f70fdc27d44ff87ee13fa116c26504591aee09c86ba8c970fdc325415b805a056a635c41501d61122634c6c30d5f1abc03a4b2f80122cbc35f4c3d896a30f2633c4a70c693196150829f03721a1a631c0c5144d318608d814498bf13bc539c3b914e61e22341c68300112b2e0628aca98bb1c943ef87ec98b702c40a14c598aa226da62bc227048d315656b89028e531ce439447238fd61c8a565c4a717b102960528aca8dcf17ec600467f801206f433f87d70dcd11a62348abe8a7b14f4164428d85260a34044430182460c02629c70b0f971fac3e54c518176281a516c0471459313e2d48597078d1a1609180090d0a1b523abc3b90b8e1d5c3ec87b2989b19142dd8c008dfb137c22846d38fb21b4c37e80058246001410f4b97972e0aba1f3c3e507ce092a625c02d005e0b225efc4f70c9d2e565ca86348f431fac3d0852e923324645ef4b2b8bf22fc2387cb2b0e1d312610781ad048d2a462fd8a9096370c7458d4c478b3a149a19cc339061131161ba84568dbf1b7c03a43898a120e2422346df8d521f5c36f4c4392762d545ed4c418b3a30fe0e68526987b032c5f34c3b8c3a18d222cc37f08b130ce61989229873145c46446af8f6e1aba61bc5510c2d30d61ed84129867145c4904c3183a630be2d9853e985b0a6c5aa4b2b96562b6a615c36107f60dd41d54c29923e24ac272891c945b104451649f18fd627c2613c31d04520c2238ac7390e2a27f2612c361016210b2611c517114d308620a8428983f241460ec517120d306e418800c97af18745eb4c19937e305e28b89b6982b150c2a789629827145c4de4c118a2e217a5b6c5f916d9303e28b893a845708ac1874c0d836a229a605c02f006214fa604c29b145d301e27b8450980b30142aa85491151301644e854b12c52ce62348b3898070d141a38088967313dc59c4c0197b624ea5ffc63517fb17c42134bfb95ae24125fcc589136d2fde016800c97eb145c4824bf3866e28bc38787d50fc218442f5863497e315443074bef8a2e26aa5f6c9ab17d7145c4d44be98bde17b45e24be797ae0aba5f2c0e108a92f8e28b89be97c3145c4cf4bdf901e02225eec337055d2f6e28b893c97b30cdc30882af0bd62f5e3878b2b0c692f560708bd389be1152116c57d04592f460df822504892f3e30e8646979b1f5c33f80088e7f1f4c39f4bcb81ca0422025c47f0ada012c1d8477981d605c4224850b0d2f1a5c3bc4bc9938a182448747dd934e182c48746958d2a1f725e3c533142a1bca5e2c2af178728ec2144bc18e6e0d4a5dfc623177b12bc31a475f8ebe0ee25ddcb91177328441a94bb7818a1b3a5dac317056d2ece5ae810a8d9f1b3c0864bb185360b0a5d7c51713891b3e367879d175b1c4c1574bab908228344de4ba988be10da5d3c40707310e9622a83a508b52e965d08b230c692e8e3cb85109743)) (q (ReplayFast.packedGroup 6 0x1cc450786d117222d545b787d1134a270c4b4891396c6041a3e8c16f16f61cc436882a30e5a283c39a879b0e5e1db433386510de702fc0868107006e00f437984a90a2210bc1f5835b071a280c15f46f3929a25cc4d9838d18d91ade5ea850a8d6b246c42c8997132a21fc1518b7b0e5a1cc45078a550e9a2e445aa898b132219944c986670ca226344cc86050c52174c32380e109be2c84229895b05f30dd4108c04316ad015663782f900aa225c44a886b115e22b410886691131084642280bf054605bc5bd872d0e5e1cc439a8a0f0eda1b443cd8b91021a228c2358467113a22942548511071e10ba02ac2f918de015446688cf108e22d4379886d017e31fc5bd847b08d61cc446288c30da203ac5bb405585f231bc02a890b121a212c4388c87017e09dc0b783590e5e1cc43b686d1021a010c47c847b08d6240c48084a91841015617c8c6f00aa219c426884310ca0844337c669109d084615188550fee214413b86b680ab31bc35a8055128225544e688371302249c44582a3017e195c33789cf135e18142548171190a04340838037007a31d43b5838d057e1c643928b29042608421c6c1d91869015658c80550cd2320c328887509520e344a2846b0c0a1de649b84150ef1015658c888d1076255c4c280bf00aa11ec23589b1134a12a40b8860b01d61f423bcc4e50ef11f46642810680ab28ac4b4883b12ae26144a186750ce626c44e48553008602fc254817116e61b1c36486cd141e1c8c36e869902661f4402a8912871b05c425480bf102224b4498892f00862dcc36386c90d9a1b4450787230dba1db434c8797026610bc2888055071a1f44489cc6b14111ad613b86b512aa2604493888b017e05bc63f8351173e1cb4397873113461db43688465021a041c4d78c750952280a35ac277190211ec23586b510e6220c440817d173d1ad613b80bf02de0d64396872f0e621cd4391876d0da21e6c0868107006e00f4075891d13360a8c35a8912990309dc63f88730ff621ec43b88790546010c1a8872d0e621cd4507872314aa1b4437b879b172231ac4408467110605f463c810b016a030c0738a9518e331c407389e50d0e101c3c585110a1e126c2794a95854618143148b2905fa191c10986db89161a12365c6d502450be663782f90db6320454a86cb12162434643c66911e9320e33486671271320646688cf0de719a445c46db90ce213c33488648d971b2c641894112aa273441b8981124e222c05f86570cde19b44e789af138e1814254817104f23214083810d01c203ac63a8c8113461b6c37987930f7a1504099850b09be114c1bf89c103ba16ec10282330bc1321615186c70d92283c39186dd057e31ac09981d500aa2822641cb19150e320c16f8942990719a43338651125a24c443a8945127202fc2548171149e32042b2893a949f2e8c52780eb126d3206302803318ee283c63a85d298ef1dac3c9842f0a220d841fd83b098eb00f401b82a3141e1c8c15f8c6b186b07544f24a4f85462e8c08680e10d8e283c5aa8b2112791b2e527894112ce273444580bf0cde19b44d786cb138d2e8e08487170ba5293e52788750cd2223258cc9110cd224a2527c0bf145625a44a186750ce626c436589c8945702fc33486670cca24bc49c893f0d9712a40b886cb16e5245e3688ba2922702fc254842f06b614441f5802504211f460ea81af040d18ae1f686b306f90be663782f9116a242c4868895109621c413b816f06b21cd43cd87310da202fc083862b0cce1944481890f0952293a315c0e11202199c48184a917a6142a17cc2f90c5621b4439888b108621ac446827705460d443968a0f17222d5444088870ca231d4447462b870e18ac4488897113e1ffc44d8845115e22b41518b7b017e05bc396872f0e62283c39186dd0eda1b44083810d01ce244c3e882110d3e084c0ef8c348fa301643e8491380aa1f4609984a90cce2292315c62b108e219c42688510fee2154432827705461ade1a8872d0e6a283c3918a550f3631ac333866510ba218c32884a902ee278443485110a1618143148b2909d2138c32284090aea29d2315c0bf02de18ac45b82a316f61cb43988a0f0da22e445aa810711862d8c464462b82de02fc13b83590e621b4408380e101d6123449389a30fa22b844e0448d82de02fc13b83590e621b44086803d006e008c083872f0eda1cb4391848d12ae2614494821105461ad2246c0bf02de09dc1ac87310da2041c086803d006e008c397876d0e5a283c24686b7054a075431546b7922e244c07280bf070e27945e681d90e7618ac2fa8429085612cc1b3462b82de02fc15f85ed0c0a28aa246c16f017e09dc1ac87310da2043401e8037020e1cd43cd872f0eda1cb43918a0f054631ac24681d5035e084c35b448d81ce039424686671631123605f84a90a2210bc1f5835b13c90be617c886d10e621ac13b82a306a21cb45078b5516790be663b8891112e227c3ff889b113a21145bd80bf02de1cb439787310e461db43688107021a00e401f8211032e1e1a108c0e5017e0a8c34889e504220be417d848d0be218ac21484b30ebd31de63f886718ee219263fc0bf02de31e263ec04306b231ee5ad810c98f30d4c396872f0e62283c39186d1020e043401b8043007a251c4ac88bd122a31ac15189e50d6b07540d782130d69) (ReplayFast.packedGroup 6 0x174c070862902fa07e4181c3570e5a295417ccbd30c8d07e602182a30c0a0afc0ec85d301ce2d545c8827f03f21ad431580c318fd015637286cc8007219c507872d0006274432d865913622dd44e440038e361fbc507872d0e3e1d7438e86e50d321c643b6872510ce26144ab883b0c0a18a4322864709be01544d886710a2a27241fd82810b7e16ec2db835702d205e435480750d5e1a4c39d87030f1a1d1c00184ef0ebe1054075844b06f6010c2a983630735015638d87ef0c0a18a43238645141e1cb438f8b610e321c9409782a310ce261441d817d09d2138c1ab827f04e201d435787030dae0ecc1818575043e065c3e2403b80aa0be401d83fd9236213433386510cca247c495892502fa181414083570e5a1cc439a8a0f142a2954368874d0f3606546428923122a247459384df1852040e2358b368077040c42c861b0ca221a4314860500761c6c3f7866510c6194443486450b762ba201dc66510c60a0432888690c521814333885d10aa1fdc42882a3045e2d542e982bf10c203840ec81d507fa1fd43f987f10e6e1ca43a8875d0e9e0d5c0bf816d00ea1abc349868d0e061b0c3a38453082a03b42728687088e0dec2a9840500760d941cd445381c2216c0798b21015e214c1818553080a087c2b985e687fb1944434866710ba191c26f84e51601040e30d86650ca2199c195822f08a61c6438e871f141e1c6c392876d0d321b945b0875d0e5a1fbc643810313662dd44e54103854604bc30286290c8a191c1f8810302fa13a4271835704fe09c4140883300ea1abc38186d707660c0c2ba821f032e2ada1d9c12301560394083410387e218a43028827129a26b414085bf0b7616dc1ab816902f21aa403a86af0d261cec381878d0e8e000c277875f082a03ac225837b0086154c1b183fd0735000e15183b3090a122c181821f000607540cd82030086040c1b3842e990f26345ba899288a719442298b0b8c7a169c4de445385462d545c886650cce181431485d3057e2d3407080e703b2114c5858c7902fa0d5c13f828103f207dc315897d12a626844df838d1642030c4b28c7f821a0d9436686e5072d31e61518605057e07642e980e701c22d343148b55172225344b9899b135626b4590828112be0d5c021855318eb05e407e86b50d5e18ac1b2878d072e1d243a58a550eda191c217848509dd2c2e3968a550c8e137c31e85a708aa2672504c40114e9114e4c68993131626440be828116420d5c4ad872d0e62010c52a874d0c8e2d5c26f837508a500260048703043d0be602a82b905f120165c888e28ed31d343cd8c84891b123463c40558ed20152096c12d02891da64028769116e246c42682770cce1944332891f125624940be860506ae1cb43988735141e285452a86d10e9a1e6c0ca8c8512462454235891d18522c9a3b4c12f05461da44238c870fa11da615188050ed20ca445988e10fa21cb43988735141e1b443a6879b1722238c235846711b623940be8c85101f199447547698546199c328866518ea1cb439887330e6a283c3918a550da21d343cd8b91101e31fc3b488bd141223144658a1382fa3212407c999134e26cc4e5846b02fa32144b5476998d60a8c5aa8b910c0a18a42e98b4d0c8a191c07280e70ed120166448a13005a00c4402880f04ee0a8c1a8872d141e2e445854c89825e211c426827705460d44643c72d141e2954333885d0ca221a430286290ba6191c554815309ca138c0578c6f82462aec0794a138cce19443328c87054631bc63a88b311c2239447888eb0e5a1cc439a827702fa283c368874d0f362e7c50985d3190a238c47480e11642236a643c8b71236247c495892504ee05f430283570e5a1cc439a8a0f142a2954368874d0f3606544918c85122a247459384df166e30a248ecb91058231cc48e4c858086154c2028b6f07363206212851098df0ca415c82a318ea1cb43988733141e1c8c52a86d117222d546378c7f134e26cc4e2817d06fe244c058814302b6192c2294c7f85462d545c886050c52174c5a682bf0c8a191c07080e501ce07643b488c3164223223b4c3f10c5204bc13b8aa91652046c2458217028a048c02886d715721da435787890b8e00f40bc86b1081213ba637cc750e661d3c3968a0f065231bc46889b312d6272c31e8277080a154c2c085e698eb1f4446288cb16eb05f45ba4c6f8c520a8c19485d31722038463788c313362aa40be811b18b631e2637c457186b0e0c5b9c51f07e92aa613b835105fa2966392872e94130a8c460898d133209dc0be862906a231e439680b10e46223e52c81428fa309dc1a84055857201523bcc6690ca225143028c83095228ac23587788d6b181415185d3071a0afa17cc34d05f2186c17942f9869a1ad4179822f05f2219c42688430546199c328866510ba21a443186050c520a041a8872d141e1c8c52a85d3057e0bf417d86450c8e07640ea811f023a15d410f84e5155203ca17cc2f910e624a405f816f0cce1944332891f12562494254828106ae1cb439787310e6a28543b686d10f3606542178b73021a1444285892306c2245401983fb18520dfc1d442f985461f4444686670ca21994441888f111205f4302862905020d5c3968731141e29543a68b9116aa174c3238881110e038426f8b2108a60be443c47d1854602fc0b78b7b0e5a))) (q (q (ReplayFast.packedGroup 6 0x310e3148098974718a404c89a8970f2e8c1688b86985318a40024b878502194447888e90c0216ec314864514822e1a5d1c5171695284e39a879b0e621d343688a12970f199c1ab817d16af0b444724b4b85a2239a58cc2810ca2199c481890f02fa18a41ab872d14aa001460f481190222132584c6431492111a527c5bb0bca1ef452a80049263126c252875e925b18a4493c35114820012489c17f036206e462848118cd21944332884f10d2218c314828106a21cb452a800515d11e662df868c8d332e1c1aa43b38b6e1d9a04cc6031611001630085bb0c89000e0018005132e219c04c8928840f145c4e14101818a0ac4388869900862d2c06282b10e261c445b087510d32157c021855316de081c5ab816b03b218aa04cc9cd1286197433a8673136227241d989d1130a255c41d81010e3202644f78b5882030a8c4894099818a0a8c31481f90c0a1c6438f8a0f0e3627bc392876d16c204043f782b10abe191c32281b1037213a427185b701320c042828102876727344a182df150d001600180051632249a002c003000a0eca3bcc9c10df7145c4dc430180ea1abc38186d7043e0c02379ca9d13710ece4a08657139e19b41d989c68cdf138c2748a748abf00f40bd810c87670a8c31489b907661fd43908b5504650ff6021855304150ece30286450b7608ce28b89c0820312a40b881f90c0a1b1c3b587930202278428585110e36138c3f786450b6e13a42048a74836f2bbc55a4099821a041c01e89e4800b000c33780990009040628081710de5026615186691906199402a8935127e181431481f9013224bc0808b9116aa174c49b8c73127904060628931125a204438c871b020227bc3b687ef02d605ec15886470d5606c40dc85050d06040e20c842881330a8c31481f9018a18140218ba301ce03ac621804310221c7438d81010dca1fbc0bd8b570c8a16ec31540558cd219444a24005800a0a8c3348c830ca2199449a8811125a24c445c893f128a09e4302862903f202640808b9116aa174c15f8937127a038407281d5164224bc0218553080a015408186990e9e1ac410582330bcd040e20287990d9a1fc42888b6f0c8a126c25280c30b6e27e2080c71d0e3e1c6c3728b610f361fbc64286470c8a24bc26f84e50b7624dc081893c81330a8c31481f90c0a09e4498892d102205ac0bd809917222d542e986b5126e18ac49e80e1020206dc590892f0aa62d5c10586fb0ea5026638d87ef18990016543822f064e19a449a866919061944332892d1262251449f86050c5200142af82a30c5207e4498892d102221d41d98b9116aa174c49b893d01c22c844978043080a015414183fd16de02c40a181470236014417e872501310ff636386cd0e461ac417e805118c1015602185d301ce1ad431580c300a90ece314860505461c6438f871b07fa1c945b087ef0dae0bf4323815109160eca002c2a30c5207e43028931102205c40b5817b0d5e01d434986d70e061d1c0028b9116aa174c49b837d127a03840728101164224bc5ab87490e46295417e86470916048a002c6290e321c6c39287ef05fa2ca43238645091615d4002455f945602fc3bc84a9149e00cc01b803d0d6a283c38d8c770fde157c32285bb12790156086805516ad0ff638f871b0f361fbc323864509d2138c2db86af0d161024252851083f318140ec85bf057e292c322400380060ae41a682f28007000c0fc899710ce24a40628a2713de1cbc1a88353050205f44e48671136107e60fc83fc970309dc580c9ef0e5e0d4254dc72f06a507e614d81f915362c0454a8a2f11812c064f7872f0fa20d441408aa98cca232a54dc847123b1f441ecc72f13de28ba0fcc29b03f20f6448e8a9510fe02f41574a95818a0aba48ec9ef0e5e2dec1a882810e03199444443d983f208bc14d812f0cce194433283d91332321c30286290e5a283c3918a550ba61f5459482fd0c8e191407280e703b207542ba848b091b048c380821e87b30a6c06282af0e1627bc507872f06a605f463c89b283f30a6c42c81f91086032c15789ef0e5e0d4c0bb8a9a83f30a6c19586510cca21a4431862905020d44396872f0e4627bc01dc2fd055e046c62d40038076265c433892911de000c46781f9111a05bc05f848c83f3219c15187d10e5a283c5c889a50e4631ac39a879b0e621bdc3688a5504ee26144ab883b132e04bc0fc846b08ce25a44d8804302fa042c08680e50186247463841f9825e219c15187d10e5a283c5c88a5503f226c432d89d10c0a18a42e98aa90c8e0394073848b024613bc36c879083f30a8c3e8872d141e2e444d287350f361cc43a686d1130a255c41d899702fa0f644b481f9190a274432c89c887b30a8c5c88b55138626942af837f08ae038408580330a2e0f6248eca9500d61ad2001c003132d244e5aa845380c2270a181c0430502154c5c040618a2e26ea001c2a310ce000c446816f017e2dec3968731141e1b445c88b5516de26944e1896908d6244a001c61b064a08bc1518867130e000c5c88b55134a270c18189d10cb619644d889c902fa0a041ab87310e6a1b443a6879b190a25a42af837f122602c40a38061009a0eba181c2a316aa270c5c889a5130a255c41d86050c52174c15f80e103b22c844b481f9136219c44e482810aa60c0c02180e70c52181463a41f98c0a) (ReplayFast.packedGroup 6 0x2d144584cc795ea22aa5b2c27d112106be0d78687006e2d920d7c1af03aa08121c6c2bf071a0b02662c1790d19330e0be835680e301c463f4987930e0f1a038c00300e2185c2a588109983145c4c8496f92de0f1a65fcabd11cd32e62d085ab12ff25fc1e3419f8b42067a626c8cb0b36231a39cc72f0bda3132038c00300e21ce2495c7df0eb11ce65a2892b0ca630dc4924071800601c439c4ca9825e03721d9c5e7076610243554739968a1ce264fc17706a5244664f842909770f3c25d473990d2194c61b886284770814008820880e3000c488807104762d1439c423b968a08ea585cc95054623da4c4c49b0a1520fe39b8a288cdb0094011810a847708ec6544241835a0ada11dc0bf016205f461b823b04ee0804336423b86b21cbc3828b3b0652051c31e82b700a216040d6823b048119b615b8241840218f41208b0b0ca6232a120c1d10482051c442407180062d14038873902f6157c5b087350c2e1544336827f06b101c60388739986e0d944e5866b13650d9632a865313590c9e1f583f10bc9086e1e683cb085d0806193832910d907ee39b8c6080e301c43b987370d3a185c2a8866d02fa0434100835880e31ce46538c750c2217bc2f6842b079e0d94654816b0e7201c401b80e30219067e2d389b680e305ac61b8617164a0d9c39d873d0d021d8c205807101c72d8439a835280e305ac0388b77021a328407181ff03f6143c5e6879b0436067a39fc73f06cd1ce64c48653186e25f21b2c6110bda0f3c21585fd18ea32a40be8c37107e1ce401b8365021a2d8436887350f2e32e241fc83f0ca620ca39cc17d0e722d8436887350f2e2c9465c473982fa2dbc086861704020d9c39d873d06ae1ce43b1873509e6102c65ec79b0a1d32e665c86a90d5e1d843c6840b09e6143a65dc75f0d220aa43e54cb984e20d5a65bc3eb07de143a65ac40506cd32ce01b801f041532be20084a50a110f3e21483cf085512ee3458785097532b664f84ee994f0d7c1ad842a9223000c6538911018a32b2488cca9195a289c4888713007a05e45b0810c995b23c43298c3711d5244651386170c222fa438989ef0aaa15442f685fd0bfe2d8434d872f08560f3c4888cab195e32b4658c16906a532be4b9866b12f932b648a86a90d5e1cec3618367000200dc07a8108995709c41a84911853a05f45db8201122132a630b85510cdb19b44a28653127d19b632b866d13952c2e58588d0994f2d140014ca584fe328e0bc8356994305a40a98106993f105c2428428992705ec6494b2f965e03d264ec62902a6191a64dc6a90d561cec3418419085210ac1e78366993305343234c9787e20fbc3214c9586be1f2a649c03d0506102435648b98c52225e27486468767179c2f084010765023631485bf0c89000e0018897114222bc45688b9112a211444d87ff113e19a433386510cca226445288b1115605f404686ee99232bbc3c34c8f8dc61fba051c3ad074e028c026408d8c5218140be82a3017e12a45bd872d0e5e1cd4507872314aa1b743cd82bf1652191c322813313c2144412e8575011a19ba58cc60501d6139458c46ef8c52181415183530e5a283c3918a550ba60afc59482fd1852191c32280e501ce09740ce848b0246079437786d6991b03145154c8b8cca22aa45cc897117232261688892917319a444c88a1108a031445c4c878e5e28a245cc66711722292001c00318fd32166218c8394820d4a63fc9bb18f3146c3e240038006314a63bc5bb0c02190a63ac417093610a2283c5e50a0e1922638c5a10c79314e52789b89857180c4d14b71810601e414b4a5f94be17822cac5950c79293e28d8ab48007000c527891a96b32ab41564b01817a05bc4884a4f8cd2194433289351332264c51dc281125a20464c880558a2e263a001c81100aa000a515c711144d248e0da88c6922b0094011810892231c345134055818a19a4333866500aa249449f89ad1173289c3b4c17d0e232ab41a940558cd21da402a891084f30cac31e40558cd2015413c88b9053a24ec6418669124628ec43a841502e2245449b405580aa18a464186690e2224ec2a085650ab224bc49e8405149d1c46334893b053a320c02a86690e2224dc20a860309ca28ac51d88b916b22edc38587130066010c3ba869b0f3624bc2238b671856143a51dcc830cd2248c43a8a9514762e1a515cc8300aa180c20a829d0c5219a40b88875124622e46298b5892470cac54e4711853a01543148669018a1c4448a88b916b21c2c52a8517000a24f248acc830cd2031454e832b152a21d43898a2b09522d843cd846b0d6f1adc0834711853a01543148c830cd20abc5ed87110e9e1c2c52a85470b7618042f285070c851da63288667018a0a04580891f0ed224aa439c72d14aa19223b4c17d050221cc49085410aca156448a89230b761da2439c0c5050205f46388921153a169c1958a0506b221cc0d6872f0952149c3b68b7098e322dc635c1b514092c065808a2698c30a041a84c5b91be0f1a543c17d02de220a47ec8fd078d284e140817d1425000e0018665150e2424628c2d111d52a1e0018a8711e60b4446a4c4d8eda2e1a58cc41516ee11243ba86c68f8f1db42174769880a17943e487c10f8e1a743b44a1394260d5a543c66900062c6447a82d1150d2e1e05f84a908512c664088b871631)) (q (ReplayFast.packedGroup 6 0x37265cd8630946f0c9451b441f8eb2107c31287ca9b8f03dc23184569b1712bc05e8bd88947128c6c54dc586fe11b45bc4bdd8e5e27bc5ee4dc3816e0aba2cfc4db0b3e18f20c2c18d030a02226e0c46515c136fe2fd8dbd8a96183a6ddc5f317211a5634a8636960b2c143224db98e5a28a2388c711055d36de39683529b6b118421b4db38c3e16143194ad9942e1db42538ad9174133d652a8cf49b630a6c302861d01d62e443f587190e3602f450b87ef165a18d45e78645090a0f542b8875a9b5f2f3c5208a2894630a142c38a309b5b17ac6824d7b83b207545034d758eea1132682c2af1aea18d23bdc36100660eb2225c4cd13b50b0e30480eb06ee1dec22585f505863414299477b8c1235ec3bd4dab800a36a65298194873b0e742f44da782fa129c2854da59a021aaa69ec0990fea1fcc390875d1a79368e0be809902161a743fa4da18bea112a6cfc64714fa142a6cec4611a71366e24883f69b3302d406186829b2f128453a4d9581b229b26c9c5f30c650416058810494bf00142dd8a5e9b23360c3f386349b1f0774302861d05361f545c78d830e321f9c3fa89ef0c6618d43228bcf145e0f542e084850771360e14d8737147e1c846c183509b1b12746c5c6210c6936262558d878b0e18da6c2c6350c660f5424e87589b070afc0f882ac9b03181430e829b1b060afc0f882ad0e1627dc52a87e11b01360e30e87190e36285c3f78d818c6a14145e74d7f82fe29d26a2c27f1a8935f65c785bb05022a026bdc7070a6535e627384e114e928f605e816f147a0aca6bbc9ef1ae21a326bac0b1156535ce4f78d7185660ab406087de9adf1aac34686830fbe02cc1574917922e04326b6c5890c6d2f0e25380c517861f9c3f08a3f0ede2e5a5e1c0c5163a18d454a85f1178535ae35581b903620a843414d69883613ac30185bb06ee2c226b3c5470b7a17926b1c5831ac5359613a8a3114ea358e30f86329ac316fc2db8a7498cb0acc63282ae974b129c5d24d5f882a03145d04a6594ca18d25adc35316b6042a531ca630c6935762b0853e9a5734ac3ca4ce5965a18d466785830942339229aca530a6903c605480f09ab715141bb839887131e6c1c484269ab302c421b4d57942e10dc24c86349aab2f3c524844c9aa7288c5964d51880a143a53cca790fad34e622b8d3908a1353e6968a289a73058407c471f8e3e1c6c3ae87ef1a71299e533850e9a9b035c21b4d4b850a0d626a4c3571a2e178a640c17d080a0a1401f83570e621cd4368874d0f36043464083949a8718946a14d47882a111a6a2c17f06b1350e3138a749a83131421b4a098812282269fc0eb1a7b2e442fa8448869f09dc1a74d3b94521cb43ba8a551a7311242f880989a6f29046614d358bea17b41c64d3394ce0d5a698c4050aa61792697c17701960d64696caad055d34ae3b684289a5314bc3d387a30eba1fbc22385f119c1349e25484150852111c3b687769a4b2ab454a4d23818a1faa690c3610865347e2cc83c6971f0a045c7835098fb05f41408c7c93cf279c4f2417182e2041a3d4c3770f5134765aa8a1106ad0ff614083fc94f729ec21b4d1b88ee10e268cc16d06a52ede0be8bb686ab0d542f38d178e9e1cca68ac46108a131ee0608a0506b2004463d4d13803e2d9a53fcb9114fe1f3a688c60501961faa687ca41185134363a287588d6714c429781db0d65342e38986b796c21e6c35b46b38d660de2684c0d5086d341e0ee8b550a6a3416383871c9a0717cc3224d01854a0a9c34147a98a9a18240ee85330f521e9c390875d16aa17d42234cff86da10e267eca6b0c6d29865968a610bc12c8e31a8b23184133de368879699c3180c272864299a718cc3b882ac999b0bf40578b8b85f60bf42b9812316071b643af4a7f8eba1c7a284ca7f0a1129361408a4c959710240bd8b0294ef179c2f08409080229da50fc4a7066d223e1518c4314962e422aac4a7143d0cde311817d050229ac31a43238c2e152c61986170a96000c19188110a962ba42a5855118320cdc5658cbe866f223c3088cfd19a50c8e30b854b1022185c2a58ae90006185c19b83230a9633ea191c5550a9615444478623094e184431a85ed0fc21dbc5c38b3b0646300425386230c6a1f943cd8ccd0fc21dbc3f3869d0e6e32ac5c543378c2e152c40886170a960cdc5744baf92e6338219bc0030c2e152c2a8833719ee223c5a28bae911f2d1466a43378c46129c31a83370fb61f84391876f0c2217b45c38ba1167602c44474cf7983218fc67e8cd497173294658817d19ee19b45c54cfd8cbe2fba67dc51719f3146c60d4cf782fa129c28884270796102a672cca519c933d626f8bce99e7052c0a9850a829305241a94cf1890a2f3a677c9050a361eda395c72b12ed05260a482fc99db052c0844ceb84ae15e2674c0e70581339e39b87d08e57146c3954ce5995632c453a4a899242146c54447b183621a0a1dcc58f07721ec266bccd71351338e2e1864499c3209c4a68a7499bf222419288ca99bb220c19288c499b7146c3c74cd98a362ada66bc51b0f9933564db89a90cbe26f23adc75b0971334e28b8b6c99a3053c17e4ccf8962161c3184aab83922aaa666c3eb07de1422665c35f06b6109a659ccb306cd332648a8ca714e9331e4bb894f105629d2001c00300e2185c4578cc70ca6) (ReplayFast.packedGroup 6 0x51657c831d001608947278e450df2029416281bf051209340938144858b0c747278b0f044a396416288a6927f2ab44fe46f9844a395a162c2c5063a2c3c1128e4f1cb224fc4db42c583de2b3409c831d00162c3c1128e4f1cb2175c37c81c5048a09341368b710b022ed418480b101a6391c179893b10be263c1628e518cb626a2162c4a705891be618e800b161e08947278e590df239444da88e7120a394e6308a1118591be618e8b0f044a393c72c893b11ce24144da81dd05361be470f4af9961e2be2728c31d035a0914145893a921f29545078c2d1ca2243a6e4ce5313690b166618dc90e5d0af616285ef0579297630e8a5d18c1395630188e2828b0f940a24e4d941e295469d8d1f97aa191a3e0cccb01761a0a283c7310f82141c1ab4acd834a0c7458782251c9e39641268d1f13750a3e07584ee8273147c18e8139163d0a260058bd1051e0a2209cce4d063a2c3c1128e4f1cb204e449f8e4915993936727831d00162f4414782611caa398a566c9b91c9a2b344544e4d9b7e26d209cc13908ea393272dc4cd0a290c4e6c7890882730c4c23881389cb3071c627824c9ca731843968a55137a394630e800486270c4c23c813892d723ac1408892927f089418e8309061e0574727800b161e0a343e94313863a0c4c58f48b1914a0a044d64313863a393c1128313034a0932189ce590016398c0ae828d04c202241478225051609b47338e51161e0c742c08c4f127e0a4428f8e491cb6394c458852101620c4c1e348b193520d443978731142e1b444588b2d115e25a46ea8866916325ac4588dd510d128de30e8098927f002c5878c4f0b023964731815d051a0984044828f044a0a2c1368e67146e3984058893f1cbe26a249fc939127e24da733c4611c99397e1a887310e661b443a78e5f12c2101473285e69cbf22ac4318dd512c924fe72f886311d6242449f80eb02fa182c53c4e5f9cbe39962eb8e43114d398e112831d061d39860058e59014a393c587831d028e135c57c4e5f92c210142f387bd0f92283c39b8351109e235c47a8e5d85362e4272dc99b10b626844ae8355126d39667278225063a395e0d282449c9f2c3c7274e5582ba0222729c939127e24bc4a28e0312793946587831d09b218f468fc5ab1a3d393e0328af88fa7092c2d187d29aab229444e88a3115e2254454884509ca0ddc0758d54946f071451b4e31914a22744518e311151393658781391c822be2725c8eb000a23a2723c2611c8d392645389b50a8e26da723c28b069504e628d8225063a29ec723843302720c3a723c225063a0dc41f081a51719391618e8b1e9c8726dc2a989609c830da426b84329c7f02f40b78a0491a3233432d88d09c7b17ac3194e3b928a196c49c4e39921e196c4814e37939e26bc3dcc65f138d17261f886ab00ea1a0c3dc823b0502172271ac9bd1c6719644db4ba780822e9a718c8ab1c0622c2717c9ef142e2c741574a71877e29c2063c0c70fbd2c3e18e8129161d38b623a89da9c5703142144e29816a040a0f3c6eb03cd389e48281c90f6d042e0bd803d021537263b68a171b91389626b84c711f93696094830a9af70d4c396872f14aa27bc32285ef055935e6257817709ca367a591c4b516451b7e0dc81b10d0d060636f81808e2f1c5c1604d698b6e24426b2cb2716a9282e0858717058908365058208813f027c1064d3b8c0a1f5a68dc36d1a35244665389108533180c69d4295894e187431a87db14aa026203dc29500f60a6264dc2851ac929de6538c9a864f0c9c53b491187de2442080c29b020134ee2728d3a9acf008c6d244478c06111a6b0c3f11ac128261f58a089a7f0fbc6bc49e38c16278a69ac0271af5341e1af8d3498af182c69f49eb8c1227aa584c6091a0d2b1e3018b088cdf0fbc33743af958e0eba5ccc6070f410c563138d6880e307bc0384307862a0c1a315c7ff173109ce1398d668b2f165c62b4029805218aa711c0d90f6932e62cc8cb8989b067c626498393060f1a1c2c03107090e0e018838298af071c62b4e2182fe1a3270fc547050208126d2c03d006e369270ecb911c371c842fb46f98df20ab270cc0b114dd05c607581709c2f10142a283929c2b0abc15680c70f61384e5dc87d49ba7188c6e94e0f83ba383a708c7710c6d383e2a682c29c1b236c70188e29c172584701899c9c13139453f4e07805a00c422b438180620e020e1c1c3183538162728d509c0715142dd8d289c03101c0bf85109bff101c287444789ca02642f8844686ab05f420283549bfb130c24b4695895e05dc34a4bff8eda285c5ff4a7b94f610e26fdc28f104137e62c48b2c9bef18042e286449beb0f742094d2b82ee12a46954df3884232a26f8c31b061537be4d88ded8cca26b26f5c9c90ca2272a6f4c665156d379e4cb8de58cca264a6f1c93704fa230a6f0c93504fa23026efc93b04fa231a6eecddd0ce619a44e44ddd927e19944a14dd99bb2251432c893e9bb72a2c3398ab6912f181444b86aa9a5734ac2854dd98cba19cc4e54dd784fa211a129c17f05f6066c1298a069bab05f45b742198eb208643464dd385462d545a0cb410c69374606580bd10b1373e2578a649b9b18745de4dcb805a2cfa43ec87d078d1e9e3d187ef0f4e1d7430184470be2190a694c3770c0613946944a45930629122c8c9830b21)))) (q (q (q (ReplayFast.packedGroup 6 0x2c406080b3036233fc07a8e710502145c1c189bf0c0e26846da84510932137c5324e718bde17ac6618dcb0e5d11161408b491986160c3978a171b0903d60be883b12ae27244b486890502010c3618bb30b4611140a980f49cdf05f42f5871313ee2d8439887e106b20a046f58635093238b44b28d5916dd39b619584d90c7a10cc2d58370977b17ac5de4e6b899a345a183c44b175506fe18381be82270c1c0894c4f860e313a3e9c3070fa528961838a24959b0c1c5664139860e04e21e3c307078d300e1838c0296230c1c5884b1b860e2c6a044c3070111061e18381869cd30c1c0df800c9ccf112c60948df91be0df2731c27506a1398618381bf0f89397e47a860912793966486860b1349395e0628b769b9329b4445444b88963722727c10717aa35425d2c0c51749391e0be8c8d15111c363868a94975b1adc5d6444b88962f5e3028601183d112e300844b17ae112c16d8c229a5b0dfc69c4bd785b622a250ecce51511112e2fc844b14391d2e5eb82ac88971d2c30289050e96112c16b893a8e9718042fc874b0465345e22f89da8e97112c3008bdb05ae180430286031a2e34b407d85eb0bde241c48084610cea240c6ce867306ea0dfc48488f904221d4c3a58ddf947e372e50b8d049a5b0b5c334890c9a2f18143008dc91a2e34b416b89069a5b015428b8d2d1a2e372433a89a89a5b03142f782af018a345c6e485ed0e261a6c5d086691375345e225860118011bce24c86f299cb0c1c0df8ab4957702bc0918abb01e9112e2fc844b143b18043bc444b943a180c300844b070e33944cf89ab0706119c22b802d141a18044da4ce59a5a19c428b8ce50c0603ec6e589f71a2e13346ef4dcb8e6231844db4d2d943a2faa672ca1d1a5a2fac6e589771056253c4c78ce51c1719c44db4dcb8a2e34b650e860112f625444178d2d1355112e50e86030c02372c4bd8951105e267c4d58963089634b64c88ce51c15112e2338671137e34b44da844b110d372e3018e2b143a2fac2f78dcb12b2205c4a3867112ca34b443c8ce512b613346da80b1055e39164fb873118c1339672285eb0bde2a544fb87310fc233926e5cdcb164139163008e4508a52f4605880c517a1391650e86011b92391433389aa9c8b28743338bea9c57145c4ce4e178c0208ca705c671137d377e44289b71a5b17bc05e8d2d1499345e2f78ddf055d2ede61d84991c5928760be86030c0203ec2f78a1d176e345c6e483590e5e27bc15780b11c15372630085f90ef1345e5db8a1d1a2e180c30085f901f607f46e480b10ef2382e6ef8517133e36d44c84ddf816205146da899c9b9305f42f786ce976f345c2f78dc903fa2eda6e4c5ef1a4a330a50ecd1702fa17b424c8dc9143a031471587730e6e1a7408681fd06ad372668b817d0bde02f46e44a1d82fa126450e860108a6204426c8b3c943b17ac50e4dc98d9e0abc0fe870c9a9713643804b598bde2d641ac443d88ea10f2699c995111613644e643cd8a160f342874d178bde1da41564c718e6228a2636c46b08b1316636080f4989b265c44684d7098e261a43ec4d9098a135443e4bf7939a233463889c697a326946da89969733313431e4b718a3e117c5fb8ae08e3f139438f4b6982fa320c5994335866a0d5a587c29b15f303146a74a35863e18f24bcc54506ee2e624bac36106ee385a499c2851945243e0bf8d4a91bf1a443a3485781d6348a1eec27d07b9207623a8cfe8df3121c51846398332281a25bc587096e18da2f2c19b0011031e06382b28ba31b7c3ef80bb055d168e0be858b850234cc6a843e98dbe1d621f3c7ef0a0d0f762c48a6087b3101434c43c399861cb4507877518ad0f066c280b30dbd0eee54083d906a10ce62c58084866b345c2f241e78d0616fc0f3430d8b820ee2183c81d141a25e2162c45d08a10a460e88bb4851b036451a426b82fe1a4a11ec23d027d092e0ee82bc848b078434141a9854631b206fc1a903d9029613d8a74813f0a6c636408782de2e7a042c277036a08da03ec35114322cb2025c245009601f4334893280fb19a4190809f09b618f42d2893a8097091428f804b0495019e2648a5080970c84025863d09b6146c4bc809e8097012c31c83210cce25d417188df0782021c042807d07860eec31f834d05b623f41a5829b163e019c176885703262da46a7404b8096027e290826a809706fc31f832105c6136c333863d0b0216941f483e107ba06a40d281ab06120c3c093864b0096186c219404b869a012c1c18ddf136a26a44b082890a8a0d54228846f10bd012e005856d0096037c0a38193014a027a145c29b1a9d0a264da8e0b135109ae19083c7025206ac187424b848a194428d89bc848b146c4dd41bf8a3e044a0d0c8ab18b2271a0c2c185138a1d544e041859b7e16ec4e74145931e031442f4113863a002c1128e4f15f205141868185022506364c988eb10c62f0c4d64185851a168c1254113863a393c1128145061a0a241488af9077e2b345878e590ba2044c453893b1b9226da089c3330225051657c83bf159a0c740058b0f044a393c72c814505160ce45e8824b048a0f9c2d181ad038a17440898335031a051c0588905114e239c4db89b505360ac4487870a8227089418e8e4f00160a2c12281c503422be412583dd07ce04e41358307030a029c0a3811301bd) (ReplayFast.packedGroup 6 0xc1a07ac5cb15f217ec4da85cb15f217ec118844b01ea0b4c38884f71cf203ec15585ed0bde2aec4e18bad13222a5430b871313ee150434d87e116ce38f41b085810386149a5d6c45d08a20e0c491c36d12452be607a89b901ea08c422585011c6e17bc07a82310b96112c16989411576273457c8995152a27dc3f087310e161c8c4e08609121620e441b8955130239e42f58c3d1c7a18d444585810b1212844668bad039a2a246fd8b1a975b17ac2f781491c7a28c41a84af9884239ec7434abb81ea172c118844b0caa0b4a4ecc5ff17e9195e0b48d6e8b97399c73a823113b213dc74685170c2e197c74e42d396da273a118ce790cae17ec2ff82310b960b4c48345cb8cae08c42ff85ca8463195c2fd8bed0cae17ec1188abb13222be449e4abb95762be46074abb8462015247ec4c909b623f232bc231060e03d44d78995018a2eb44a08be9094e195c4e6414f829e2aea5d6c0f5135e08c474246e7959a2ad2227c4c909b6260a118c6e717b217ec4da8bd90dce17ec11883071d2e1b9c5ec85fb060e08c432b89c301ea1c442278bac97b303d411886e71cf2270430482d312151c4638885fb0bfa267a388c9a30c0e2702373ce750bfe08c42e5cbf505a639e2118ce910bf6300474885fb0462157667c89b4890f146474a444f88be0db45ec42319d2217fc5fa83071c56172c73c855d0bae305437381e916e214fc28b89a902fa1c4405885eb0bde25dc4a78a7b089e3a7c49083530e5a1cbc39189ef142e0bf417d82ad0c6618d424382310ae60f541dc4e2b9d223a8460ace9113b317f4715439f886e0e7c21d46e793b21b9c74849d99d2217ec18389d9182a194c4e14c15860e145c32989ba93b33a442fd8e511d4226ac4df89d9175b305430b49d9975a276430b4ea389aa0f1a750c51716e2185c74ece9d136d3a7e19f82c89d3b153c4b04a638bd6298c5be47118bde1c4273ecd33086d390622f8e409cf339f407a8e789d370fd42284e9988ba3a542194e7d9cfa3a442fd89b51cfa3a4e28f879c9cfb0c1c74885fb1cfa3a4c28b8e978cc226fa74ac36f078d3a4e61b8e9181ea26e407a8a4e8b530dbc2d485269d1f04e40064e8d88ca2cda745c51707053a262fe899c924739ac4914e87932a27041c1860713460b1627b82c49d0b2be44ca4e838a3e3a06703800c9cff04e43e24bd99a2e10e424c80b117b139f607a80fb05560bd273dc5eb0bde0db428b89c10c0e268c22f8d1717cf10e424c80b117cd39e645688a70bf62bc273bcb2512c139d607a86fa975b05f422f85ef06da345c21c849901622eb2739c0b1017a2bec4424e7189b2036a737cd171cb3135426285191305394672885fb0bfa38ac4cf4e5181ea38ee4d186070ef131c663888a8970b0e0c2284a6f8d061e2427949c59ca226f24d3c9a71389299e537872f18c1269e30389a68e1b1c345c289d08e1b194432d89b087830f04386851714cd37664d586091205372e13e8cc29a5b270c304890c9a4323fc304899084b3096453a4af98bde2be2638c60911292f6e4da860912092e9622b802d14192d660588b5894df17ac2f789ef1b95299e482860b1339248e06d8438921f05f43b4ca6706a50f0630483c08e1b241c305899e888b242430489be8783181c480439b981a248c44840f5860e196c07a82db0736240c3048bec873703ec1cd83070cb2196c328865d0782186c07a82db088a17bc5e188ff18e227dc15781450c123302222c44b0bde243441d89851cb227244d889970c12182c0be8a9513861c4c4878b6112d22d8c72b439b860e19741cd893b060e19741cd80f505b623d43048bda87370c1c32d839b13520e6c183865b01ea0b6c481860917dd0e6e22587691c6a1da41cd817d01ea0b6c30d85ef14de1b444fb82af016224143058e71088a1f9c3f2879b0e6e1c341f583ef12e214345acc4991b691c3613a82850c1618240be844b1a322d64202866d0e192d6607d8961136a34b44ce4ab3837e1eda537c5eb0e621f8466186330c6a161c24e89771056253c68c8c9a8ed303d416d83070cb21da4484860917c51da61cd817d0c3617bc3b482af1ce21114058828504ea1f9c3f28cff0e6e1e6c537840515661442537c5ef055e03044ac8817128e34646b781970f010e6e1838651073626ea487c4050e2627dc3cd87311a32243c1ac82750e1b1a4c3c88d510a221214279439b860e194407a82db121a182410340f5860e196c32c865d0ca203d41cd83c1889617b42f58e3b12862e9449a439b873622944578bc311410e6e2f7839b131a26b47228a94873703ec15585eb0bde05f41cd818d17860a044b6881f12922d246618b590b061cbc4f78a1707820aba1cdc9c9132e0a0438640f58c360c1c32e8651089617bc07a88991bb238ec4a1893b1a420abc22280b10fc233fc3a6892f008610142a98a6f07353486183865d0ca2250c2f5844b1bb224ec71d861b0e2627dc3a887e10c6a1264716892f008610142a98d21073536b60df878681eb0c1c32d80f5114a05f432888af0c361da4511844481eb0c1c32d80f519ad11162f78dac81eb0c1c32e80fb05560bbc32c865101ea26ec73785eb0bde0abc15680c1016606c44db89771056253c34384449cdf05f422589f70e620d641408e3481eb05f415c83070cb2186c328844b0bd617bc73782af055a)) (q (ReplayFast.packedGroup 6 0x12a40658c209bff02a4068417582ea37fa750c0a90dbd3a5e1a98e9582ce05cc34640c78dbe031a748c351012a0602743c31f15393a164628e7b837e1f32733c50b079a126c3b34d4789ca351a72fca671181031e06382ac9253269462189289cab246c4504a67837e1ed248dc96d1292207c48d829d0c520d4c5008a2705fa0d440dc8a669ca318f42d0867c97b70d4c5008a2706a206e45ed4e45819a0aca71dc3f708b5244e4898a269c4305b42854dfb89ca31aa6bcc9970c3a35e2591c61d164531ae0bb8c6a988f25746238878999b13946664dd9914622844358c4789ca311a6e7ce691189371e6308aad14010e2620a87ed0fe61db43ae83889b8b16dc498425398861fd439b8a3f0e520d4c1a88a27140202ec06682529a5b1394638cc710fa1348646181bf0f592fce4768995052a2fca668ca4118852fde1a987350f36142c6a8849917ed33360bb827706b231c6396872f14aa27bc5938a2e98d718746e74c6791da2654623c41514d513fe26c867d162618f427f8a510b2130ae13b8c078e5a0d425f3cbe7111605dc06584a914562a2460389cd063e2334609c27718d5301e065861d187a17d45ca4be797ce2fce4e6832b064223345448b93836a2e4a5f3c83712aa2604253861d0c6a1f9c3f287370f3632ac70080ad036a06e44668be7063a2a22056c61d094e18d43f38a3f0fb6295415682b3015a0a7c06686830d5613a45e74be78c3a129c31a87e7147e1cdc3ed8723053a0d4c5008a2706a22f6e05d825297272e045004b6d8c520a7417e87270e461c944fb872d0fda0ab4655835311721b7c7104b398b2218f20e0c1c115692ba66688ccc95a717ac2aa49d9898e135c62d47119332180c4c542979856273a08fc0f51caa23c207ac297023e17ec4ec89ab16da03d4430860d0e2217fc59c890693b3047c2fd829701ea21842ff890705b2047c2fd8297136a047c2fd829713b2264456989bf115217b42f78ae91386129c3f18bf30fce1f844648a3f0ede0ab42138617035a0d842a08c4695d30a5c08f865316d92b4e14b811f0bf630dc45449d9823e17ec14b80f510c218343888463134f381c506429793b2269c16c8297184529ae0658d2a94cf02ac12949d993b2047a2e7c5cf068a193a3d8c8fd0c790a5e14b8517134e047c2ff87b11209274628e83c68f63047c6e28e768c1310dc16ac4990a150a5e28b8e89023f03d414b8865023e1ec44e0860905aa242a4e5ca89136726cc46649c589f2193a4d9cce511151ec614b86fa8b972744302890c88d3272c30189a0852f047c07a865d052d11164e8860113850f064d9860313350c1e4e8860313490a5e17582d71829047e14b811f121618243bc4297823e03d414b830705da212c3048860860f0a5c28b82ed0b950a5e08f830708d20f043d882971cbe31c41c186511a5a271432c8444938b11bc4e28a6b08de299a535cd211ca21f8a4e2cc071bb10a5e6078307052e271250dc6590cb626b24e2c5171c650a5e61183070c7e145c4e28307023e1ec432883c10a2e25842eb8e43050203d42f585ef080a37ec0d681b903620e6c4dd882b129e2e4c2c08e45055e29ac442829715123184396872f0e46285c17e87e30156034214bc51d14360a5c1e34a1b8bd613e452883510932286a535c17714d62ef214bc31d0a3e2e341278223052e01dc00649db898e3a523d8c307023e11a41e0846f0c0e397c63887b117b51f8e2f58c668f6317ac32d86590ca237642228d2d13b6399c69046078a2e3a4a234c0f510961824574411f81ea181c43282d908d104762f585ef05fa0bec08f8121023a1a1c10c44698c0e250407a8865060e1f8c07b8c1308d238ec4e680f510ca03dc456883712aa26042f585ef1cf626e40da8be7119a18d43ed87e70e461cdc51f8dc7132a30f43d8888b1d0a2a240898e9f063a2b4c0f64e858bd617bc65581490d5609fc1a84dc788c6371c4ed83829cf703d443285eb0bde0ab44fb87e117ce18d2516c293031228b273cc521130538ee4dc88ad01ea219432a89af0ca6271c6fd81b5119a0a042f785a71c762654697888b1ceb0cac31e844f8a32113a71dcdc71cde0e0a6fdc5ef1c8a0ab2609c6070df511a623489ae97cf129c4ca846317d11f8e71d860785b60c1c32d830701ea37ec30382dd109d181e60982dd0ca2181c07a884510ba219c3f18a638cb2218a3f1c0f510c21fdc42888550bd62f9c230846b10b2214c253840514c618d40b6817f0fce1f8c51f874f0f6239e25f3c0f510c21fdc42888550bd617bc5f3838310a6101472282af016239d442c84a70f6218d453187e302da05fc3a78e7984e61aaa73acd15087213e42434be781ea17ac4ed8e6710b1276e2f585ef13b60db45f3460781ea0b743034e67894e18d4728c1fb0fcd181e42d860710c11ec62f782af055a006c05d87b084a705b41294e2b808e022270bc2811a6137ee28b8c1385ba172a183c30718262f265e48c2f8c0218144834c13982618145fa47dd8fba18143018900982b21a4302884a97d31264257843701aa222a5ecc17714552eb60e98375185d0c1e18389b91c2e273a57cc32b0fa2233255dc38316f1269e07a8c108b9703d442f45ab934e1804301899e889702ec36f430781ea0b7443482d38c022ba2118cacd0f85070e2d584db0c7903d611880f50cc6) (ReplayFast.packedGroup 6 0x2844ca82cf11da22b441b8955130203dc05880d511162ad40bb8261139a18746e687db0fce295439b8a3f1bee34641ac82b3055e09fc6b5426191da02c460988cd044a0c7c58f830f067a1aec121c59b137103de12180f704c109a63f68a1717d230ea121c0470142265409b824304c3098433c42639a3232ac30e8c3b0c6612ac24e8d7f077109860508047132a04dc130888b02ee0d4c39a879b134626540bb84e511e2142c4b38499086a0db44dc4261864213fa0f5c0f703d5090e29481eb88ae0e0c22a8437087212441d083f702b204620c4c51b11cd02866df8aae8137169c28c831f10fa18f2023cad5008e043c16781370c2226044aa8837115a23b40508a890c52026c04189a30fea0be2050c2cf0c2223b441c88ad106e25544c08047021e02c42948189111605dc050418981622ad408988cd028306d45c082b2827f12642cd4047808e22646de8940814312a40508c13119a05044e681119c5e2a6a050c177067a0cec1a980890e5a1cbc0458a550dba27bc09982af0566005c2f98b270fbe37dc274868c810b187425386350fce1cdc0da834f02fe02b2041c29d0e6e28fc3948bda808f0b3c04184e5082a011c0708111058e11243bf87770eea291c39b8a3f0f261fbc52d82950c22310c4e6898112aa20dc45688ed11162a2457c83090616083c08d808512ce28b446681b51c8a0f5a023c08309ca0b3c21080470c22319c445404781060b3c2108529026e18444c08955106e22b45f988ed01362a24023829504c62732042c98112aa20dc04d8a89052a2734184820f15fa04a420a8e0306ee271c6a3859f0eee291c4c187ef184e0214466409b98861fd439b8a3f06a632ac68c89131401011e21088ad17e620e419e833b0112062408c8047013602844b3813f1c060ddc0948305138e351c3e9877518562332041c083133a069e28d87ac830714641e34083859e020c30888ec82c7138c4c44083810618445894141863e069a08bc51b07e9037e11a872e810704dc30a8b79026e045c07b81630a5203dc04180df0591045e09b85291576060c08b80f708ae38ac2d083a307ea07ac164826104d2146c1d2839b09be192c1fb84910282050c12185e9136e39242dd852f14a619220c1c1370a522aec07b8421023205940c184570062003428d845509be0fdc1de837307620fec3b44bc197821e7a0b1c16308a9168607b813708ae38ac1d183f503d60b241308269067618444568a891726371c46689c70bd2168433c4b7986ea2de230ac13701ee115c1fa86150a3626e23d0c5bb0f4131260658d26988f38344754289851226da5fbc611135d273e1a98351012a09bc0c049458036034248dc61112811f0652a8775179e25a43e089a491e305dc6418377088e05dc5e0877e8f830ddc223413785b204da303c6451bee1704337448f8c8214c20cfcb45138104de16786070c2204dc4a08945127224f4237847f08f224dc49789351c060a546ee41378c2204dc16e89ae826f1844303813711da23c4474846f08fe11e44718e0d11c223ac332829511dd04de3088607033e123c3e0813708de11e412988a1132e1394635887f1a5a23045338a8918861fd439b8a3f0e52246a09bca931302255441b89c1115a26544e6896708c618742a689a31a5213941bb85c118d6222c09b8a8918861fd43f687f3147e285c3ae8a01144e3614750844c826f118c4d188ad09ca04dc0898ab48f830b744c08955106e270445689cd0c3a0a542538a831876259c3ed87e70fc21f9452a87370ede1e6c6fb8d191c0202b4355868d036206e436f87c108322e820cfc611033e123e16e89ce833f1844303819f115a11bc23f86651c61067e31686110c0e067c2478a9314d62fdc237847904a626444ad8e031bcd2fde0bb8a93132a259c23189a309ca33345fb8c8515112fde31688cd063e2fda535c88b08f221fa247cb1308de11fc6238a6b091d2e5e5158a8894d7139420a8a6b110e380c380448f891e2202589c88b091f05dc25480cb153608d64f7876d172d067e3088607033e08d4129848f151218a414e8c430fea1cdc51f872906a60bf40b2811b162611e472a4b13952604bc31684811a662be406a8142891f094c2728a93091e31c4754448f864213fc2404253934611e44c54235833e1844589847f150626044aa8837046a2a24314829d04a508d654184e508fe28b409bcc711199021608d81b504ee1c144f78235010a0acc00a858101620f5c09b863c87af06d413b84e50e0a27bc11a8085145e01441eb85f3053e0a840a38ce10d2212642e0848f0ebd28b641c8a2d16352f9e33289a09627108416e8480833f1844303846f08c611b44b3899517ce2c4c544819f172623320cfca890c5211bc236896708c626545f3838301ee067c5648646833f0a743fa8737147e1ca41a88c61055a2ca4136819f18912c4e2378463132a270441c883712aa260407b8b131d5a233413b81b504c60cec3e883bb01121cb439785c5011629544f78a2f05660a7c1508b27019a1a0c27486aa9d5b11bc6724ea988f2230408987b49aff35fc1a7459b8c7a166c33e4e9799563a5a748c629053a0d4c65581491d21098e7548262945b28b433e41a7834e098a755c88706ee21e2754c321034d38ae0158e2a834f0b240d383089d4f13240a1426385920c2413181ec9d4b))) (q (q (ReplayFast.packedGroup 6 0xa6c48e8e43117a0f9c14084e509d2138c26f840518921c74507871b0dca1cb43f7850706ae16fc2db817f00520e4c1b18cc698932f9469d4c4787ce0a6c48e82789857145c13c43e7850230b42dd85470e360f9a5edca9301062f6c54486290c8e1fd46158d8305ca203a615c6290c8e07ec3fa4bdb81062a4c5ed82e50cca30ac4754c39837e2ac2615ccbf17cf16ec6d4864897b72f6c6138be6975b1f546a38bad0c912bf657e882297b72a4c3328bdb1855306e28b8c1a9857199463888cb11fa30e2613c1bf0f392f9e63888c697b706fc55b8517183623f661685bb0e361fbc32440839526011c47f887111fa011c5ed8083010b0b944694083921a129c30e88fb11ee202c31a87e70e6e020c65580848ba3187425386350fce1cdc6558a3f0d1a17440564bdb85ca234c27188fb11ee202c5ed8a890c52020c3fa8be712093016332890897cf19944848c2918392f6e47d88f710160bdc332890915062f1614087d1028224741dd872f019a0a7c3ef85bf0b6e1c1419cc6ff0eb2088419c40859512021454148fd808e23f448247b1864208a411f87b091fb011c47e4b7988322f1247ec8fd121a2d8e2538bcf0fda2c8e50b8c3a91fb0b944698c71116a0cac2d388fd0c792c4e314864701061fd2584c5a715fe1e1a549c611152626e257fc1c515fd00d601a86b0952718445274989932a23b449bc0cb125f24fc1a940f7968a03da478c4e5133921d63968a0f17ca174a22cc6291a3e174a0cfca55141e0dfc22c80e1033d1bf61bf8b63033f0b0437e8b26822b024c28840b9817211e423b811517b505ce2628ea2822b23c405cc19f008e045449c888310ea11bc4cd88a512062634413894d12e624bc4d884b5036e30ec591817302ce1f6c3f380c90172283c39b8a931d2e0a94343492f920622945f68d7d1bd921d608a8bf688db09fc0b98356822b067c08a8875123611bc23f893709ca11b446bc2e511ad11b6497893518920ddc6004115833e04544c4846f1bb20e261728892822b067c02381150c1a11bc23f846d07122de45848d7913152c260bb84a9036e255c4d2896909ca105452d87a91b3e1e4c3cf87950c4a189c52a87370eda19241ab8b13084d0e26535888d11020e2443c446d88fe11bc2368b79161205dc2548c9f0e6a1e6c52d84e512ba2df45f34bfd819627f25bcc17711ee23fc48088f90952139420a850b1b3e1e4c3cf87950c4a189c3ba8a550e6e1db46a3864906ae109c1bb8b1385020d8c675446d88fe11bc438888110f213943d48b3c84d705b41354115833e04545a28995139a222c2548177036f288c61d4115833e2de45a2898112aa265444584a902ee04544d184e5082a296c6cf87930f3e17cc50787750e6e34ac3ab8357019209fc5494115833e2d144458b1316f211b421f80fb022a1cb439886f7137206dc28b859a836f20dc4aa8981148e08ca08ac17706ae09dc4668115036d2fce5fe864497d3009401382bc962718444ca8b1311d92de60238b80833f067c23c847716f22f6e45289af164a257a5bcc19f11e311e4023898908f211dc5bc88f109ca2d144b387a90ef12de623b847916f12f4e5a288ec91e3118c23c88f097032d144854b7992162c9447c4b4d99ce1f9a584c98b12b613943d4881095fb009438f8b4c95f336b44484abb8c3a129c6c8415782ae0d2a2cdcc05138215344b3444f889e166a47ec51911f9067e023819f12722aec237847f05ca266c472895f120622945f6829b129a25cc1bb854d1b1e2c244d885bb1bd92aee0cf8bf694a704a47534a47942a283c0ee8b550c26092c4f582a5054e054c2e280f30d7e1b0c5238682833f186c0cf48bd94a622f21c4c4e5094e0e2451b4a93857e0b040768d3483930c6415b81c90f692a0e55988b4833f067c5a286fa94a706fc3c0419f833e18444e0419f9236067c240c6111371067e023819f131212041784989968a22b2240c43f0902011c27281150c222a4c4858295139a0ca44c483510e5a184e5078a551ac9067e0cf861314a62d145414a53968a259a309c1150c26294c4534a9b8c22242a309c04705e2184c30888ac8c27153430b89951216184c18c8329151227342538dd294a7153430b89b8948f1abc13f823a8c270adc0e48613156928b60e48786931309dc5c488cc9283006c0cc80d0808f2eac16c804692272d144d7456986da15a41d648f1968a268a46acadf133921f662388e88ac7158c46447d394021c2c4fb87230e623a423b4c4c509aa060a023c2dd008d1aee4dd89771056253c27f88848c970c7c4594615933e167c4d045e986a61cb43978a5513de2c9c15645a183f61f222cfc2811259158e46188bd1c06232a27fcdcd07af1f9c1d8c737147e0982023c611008e1de2182c4e5133d0be64e182f906090e9664f886e8747147c28d89b486e7235462188e2860b1f9c6e642f9947e1cdc417895112f6098213cc8c904d3044c60d4047808e26bc6de88a484c33a5c063c0c70542370a0f5c3cd13be29d209bc36d0ac60e9a087ca231b9903de4e682951345011e0238ad48143136413c4047808e04dc050899501ee2a2431481eb021e03544458c9f0e5a2954621864717a6268a0f5ca89132a14a409b8261139a07ac4d1826918850986544899504c2327c3968a55188607ac4d14261932a18b473e40f7808e) (ReplayFast.packedGroup 6 0x27bc30e8a2f119d014e3e8835106a63604467404f8932202c47d890d1c4a187461d856f0fb61f9c52a8737179e191463087d119560d441a984df0b66242445a826b04da34542c987bb0b8e14a41c1856b073900d60238035112a000417880b9009e228c1c484e5112a1ffc44d889f161a21ac0bb8c9f1c261cb43978735141e29544f7879b1a76026432480ed01de1894313825d13fe27f40cc801b0d0e18ac3ac84ad08061432027cb0d05ca21ac0278892806b01e417880010172011c0ca82e511c6234c40388d911ba139458683a510de1cb4399873502ee283c52a879b164e0264324880f057e0b0431286270b7e0a040ea80ed01de282428684ad1ac21d6434380530069065603c82f1000202e41d08b0d053603ec0ca8177193e384c6c1872d0e5e009c0ec81dd0f3e1fd450789ef1a7627f405480b1086e126426284d507ee13a427280f31296385435f43f78c8e192428686250c4e0fc433c80ef11fa254428b894e832b1994440888909ca06521f3c30910e60c3a1d0c07900020bc405c804707410f861f085ae8743240460f84e50cca24243a281770dd101e617882e5000202e4586804700f2234c1d2872d197e0986507861317aa092a03cc047017200041788cef161a09841f3804f82ee0d4c396872f141e27bc69d89fd01c202c422b84551b6a10e424883f700f2056408c83a1009d0f9e5868b3c84c30f9c6168719141e27bc3968665111220cc4a9897d04c124f612e852d11fb28242e385790f76100c349467993a2267a178c2f10cf122f65078a5505822f545e7410f82ee043a09cc13915610bc600080b905e22d1445e48d7898a121a45ec8ed1372035c72c84368dd32c3443842f1808e0aac1784029968a222a000c001126a00a4549804711ae250c253889911ea303c37447738e322f943eb46e9928624f45918c2c8a0b123447e40299526000446b80471526000401485050c5a3772282c89911ea123460041bd8e3e1f5a081ca0f0eea29545d64029808e2a4c000889911ea18b46ee88fd18010006549804700522254450800102ee24dc1c44001808e00a44508a9301f600044578389094e187444a86350fb61f9c3f08a0f14aa1cdc51f876f1a76027c32283531a3227fc12e817f0332040a000c02910d6011c54980b9037a0e2426f84e51146225445080fb0cca22f45c2889d166e22ac4548001141e1c6c39687ef13a630a44488dad15110006282817f09ca13a43ff889f1a76027c0f181e10d1a040c36086e90ee61cdc51f89d300012e166118387170922f644a84df09ca2ee462488a28f6735846a18644837b2a4c0148389005206f457946e18c92191c3138d60883331cc69d41bd80522284023889505362a4c3ff889b113e03ec33288ab0b7619243fa87ed0fe61cdc390879b1a76027c0f1835302da05fc34686c1072632bc6a186e0800303cc00080bb037a2b3a1c9c415083203ca081c7ff113e1a3436080830c5603cc0668c20810702ec0814029952602e4014817701060e4c3d9810f132d1ece0bb84a9126e06dc5b643938f660e4c64f872d141e30b440847b38f66139426f8177095224dc33288bd05ca23a4471880f12d60d5c3968735033e1e6c55dcb7d11b522f624688bc8f671ecc64f872d0c2620423d9c7b30cca22f42548177050229a41ab48bd85ca23aa3d9c177053634bc2f481f11c25020e0148a93008e202c47b88fb11fe020c27184e90f66243427f80848f671ecc042487382ba04aa359c5bb050213942748357066a1cb42028409142a1aca3d9c4a911ee202c0bb80cb1456199448482811a5e28141ac829f054206e439786890dba1b5c09281308107011c0418c6b1219020e04180848e8b0a042dd887306ad020e47d88f710160ec43fa866512120a045938d2e80532a4c041802910fe1d144468abb0bb11d163a285d8891b12346d585f316a91d1659e83e70e011766172886e832b2f9c59e402981062a4c05c8029032a265c30e88bd179e28dc32283931316138c26f89970c3a25b44a4881f1b1e360c4c887530fce2cb461d8571095614146c2876706a6384c3a287b30e5a07641be819f0b8e19bc4ad85d9174d22f63fa8d8307270b9447041958052020c54988bd09ca0e4c37280b907262f6c172819511cd2f6e26f8b6d094e2f6c591cb230e312f6e5f2824a96c7175c33d4393957613a42718453053624744678c2d0e361fbc7308a890c520e4c32248bd810600a445e8a9316c62db617288ee962718a40d48a4b0c8d22f643a829b123a233c4c2883b12ae2c4c7308a8890eb360c3fa8bce8053020c54980b9005222f4544862916da1fd43238c4309be262c6f2887518c12db639b866518c2264a45ec0291526020c17288e10536247472f46e585ca238a247c2e511cd065628b82e511d100a60148bdb1526020c172866511d606542468cbe832b0b943328195197d123638d87ef0e3a1c1c0ee8547091e00120cac8eb0a522d540ca85f30f461fbc725402997b6139427484e307de020c07d829b00522a243148d830fea19141c98be90ba617dc1af841918de2db21c9c6290536247438c8a0f13de1c943968a2713fe0bf417d8cab017606c42ba848c80532a4c014829b123a0e4a283c665136d0e4e3328363919606fc55b4029853624742728d2107ce0a6c48e84df017230ac6238b370bae)) (q (ReplayFast.packedGroup 6 0x292c69d40b78ed2345a023c04719ad01ce02587cc80d73a1444140478002011c30882e6808f000417081f1016e01ac023807317a6108407d8a9b0c22255441b89cd1346043c51b87f5147e1c8406889fe80e72f4c0358047016e01cc5c0829b0c22273445e80ed8c3a0a6c38587db1a0901ce5e98463084203ec54d829b15fa18444aa89cd04a6043c03940b7827e1b1400082ed016d035648389091202380c47c40d1813e34ec0f589fc816f034406a829b00d602dc3088afd130225544d184e5037a03bc0768177193e384c39687350eea29543cd8099088e19244ef850f0c4a24f2076c62d0842222c6998d08816f03ec21f8b0d0c22255441b888b02ee384c64f872d141e34ec39a879b0e5e27bc4ff89fd0332006c05880b70d0610dc35f8499074a03ca068c0fb00d6108406a84630c220a6c57e898112aa094c23b896702ea29ac0de80ed07120c841958a89119a310c1ce81bb03661fd4068871482eb06f407784e502e90e2603584210c2218b4699824283d702a44a04085837606cc3414073946e1fd451f872113fa0ab415f80851a7501ae0358001168a0bb44ca406b83e201aa00ec4a718761f943cd83a50fc21dbc665861d0fb6295432282f10fce1cdc5078be906a20e4c12b80730d5617d46808ba1003a109a081c177126d03de17188ee80d7040c000804712362a6c1c480f7153603ec21f8b45111601ac0f58a9880d703ec0358a9e871305dc49b8a9e83d707ac1c4406b85f20a54035438985f21874253863515120fdc3ed406b85f2129c03542f9968a27320f5c1bf0c222ad20bac177193e384c396873514aa1e6c04c864902ea189412e81ea8207040c0f8c2ed0001040e546891b020604fe170800082072f4c09f80d5000203ec081832b168a0e244454103820612a45a2898112aa20dc466888b06422a2431483b714aa02641fb410385360e8403581bd01de2d1408188cc80d7184403588cc827f04fc5e94073857e01cc160413f81aa00045a28389111604fc4d181bd01da03bc17c810389ca20dc4aa898103e2283c3ba8a550206027c6a386490a5a27042ad89b887ef18a414d8a0f0e46295469d82fd1172191c057848b18dd0ede385872d13fa346405d81f0827f2d1406a8389111603ec09f82f985f223321d2c4e91c4104fe4dc843f027e01ae41b895513020a6c1d0806b0e5a34640f8406b85360e8441b8981141e295469d809f074a1cbc39a82350f36033403543a586a2346413d826f18d203ca035c83712aa260403581e10ef10e8605d8b78872705fc1ab80970a21033e13e83d880e70bc403984290be20e4c32286c304ba1aba039c2f1015203cc35f86c30d7a1abc067825d003a2fca035c6910d121a0c36180f300e601ac67988970c4a24c21ceca010fd2310a17cc2f913710e260bb898885f3169c73a42f187e20fbc324426b968a26520f8c70b0e5a27f44ff8351019a06cc13d826f140d040e2728a0f0eea2954081809f1a8e192429689c0832b2d144dc41398642294a06ac04719dd02e63ef81b30559000600080d511ca02e417289ae81ab03542108001127222940238903104e25344b981f1136218746c788751b061f9c3fa8b2d187619142b883d5090a1d643ad80c713ee1cc46308cab0af10356000804701aa04e40ca898d1362187449c88a5120625344b98d8305361f9c3fa891d165a30ec322857107aa128434087af16c6163a0f8c001135200044528047120603545f785051bd904e600089a901aa00040238ded0272065617288e482c312345f34139914a240c2828bee817326a405c88a481ab00044d48001114a26bc05ccdbf17dd013e58e8b54806b36d421c836d0706345422b81611b35000656a804f006a22bc0008079821e21aa000c047009e225401a88af05e2000421080fb025e01e44518a370fea28fc39082e50ffe226c449829b055a34ec04f89fd010b0664076894480f30354457861d008e225405c8db509320b944498e4d00a71f6c31a404f806a0bc4027805316da043c2ec4053809e00d4178805316da01e43968a55146e1b9203cc2f1006a013c0238001010a014c5b6861d025e1f4403c8a8919560d4468c827f05ca0a8c471880711ba0dcc27286ab0fea2c4c55c8aa70e421ca40ea85d305f60bf4076838880f30b9409c88b280a7011c05c800105e200d4027808501aa36d426b84c705ca316c47780530e5a098428e88e880a703546da84c709ae316c2b788dd100e126470387d111660d441a98cab050209ac3dd8e8f151218746e986350b8e2c12027c047006a013c029829b0002108407d80790e5a1cbc50789ef17d234ec04f81d5185a1aec03a81f10a2e0be203ccc9f032a2232029c80b11ee23ec48684ff10e1013e027800101aa04bc01a84210172011c07d80790536014c396872f141e27bc5f48d3b013e075403a81f185360ab44fe81b91bfd01d64ab861d1929014e14d812f0fa2065441d8985134a014c2728a89125218a45898cab06a60d4468c87f503aa07c40bf8a3f0e421ca415986af00ea34ec17d82fd01521b5c381838982460edc10f419586a236041a940539cfe014a03cc90d1202187451b8d570fd9013e00080d505e236d424c80b9087204bc01a8421008e013c03c8195151218a472687db15b6313428c89ba832b381c74740798536014c396872f1c9a) (q (ReplayFast.packedGroup 6 0x2fc41b8955130205f4256872f0e621cd43b686d10f3610bc0868163074a1444049821b092112b65a2844104ae2dec4454491871e10b2246c067167111de0e082b685ff25542eb844f09be18f47288591119a019c24b8a89023618a417f8645042e096c337444f996e143c323840b0c4a399c3b14441968a26e45a2844e885b102c3b187610ece1aa43128ce2884f184441b441f8ace169c61f4419907e1e7a200c0550d89095e023825710c61994200440389ca216a200c04707ef2d1443243c99096058428f886084af015412b804710920f2412b804707a7217c023805510920b441e5c84b02c22b021e4c2e310890a1e31d800284af175c33e42439bae0d4202ac05515a9040e2d2863c810710bc288810d0126086c1c7840b008a1a8c3b2406b8c8a040c3234055808e01540358859131a020c4cb40a59b660292041c61d12da252440f8a291b5e1cb439784e314aa27bc50b8645165a30ec2b883d50ebe1d646b88083077206cc0dd86910fbe02cc6a7416d836a0ee2041c61d000a2042035c055048601ac041816d136226b40628287114a095c4fe82db12050c3630e872d0e5e295450b8e2f0c8a2cb425084b10619095e30e870b13ee295439887e10c8a0d4c1a88b2d1876095c0bc816907aa15c42508bae850f0f244148827129a25cc062814102ea23146318b4713fa2a240d689031352167414343c991062a1c149c4b5036d0a1e58d8293104105d630e870b13ee295439887e10c8a0d4c6558ca5165a30ec0b486ab07aa15c4250876682db01540358175010502b62e18758810b00dc0864083808e217443384a718761f943cd87e10ede1f9c39b87db14aa18743fb885110aa2f3c32284e902da07bc1a880830726095c05686ab0d521c24042828682db129c61d87db14aa2f3c27487e50f361f9c39b87f710a221544228cab072605b219cc9ef1c5e0abc250892a82db02b40dc85d080d701545b1405793fa02a44ff4055848618b40358de700d6263402388590486015c02a8a89067205b443f4339931a21640be812f065623046f0833880ab0c8402a405780d6011c1218057131a216402ac87f017a05f464f872f13de015445082db079101564b6881f00aa26441d0c3a10e890f264fe88fe80af04bc035898d008e21640be824300ae2a2451d88a10dde0b6c47f43b781d606f202bc05700d6299a1d0c5470d65094e39a879b0e5a29541e682530a15015e023806b10b223044c68de1025e05f4121805715120ce619c88ff074207bc377433985b62e4c4504057808e01ac42c88c1131a372c39789ef1bc2090c19c88ff13fa21646e5872d141e34ec07f817d18f6039c072829b1722262c70987350f361cbc4f78a5512da252440f89ff03661a1c34481450f060edc4ad8419132200140f186250c4e279420f8a0900ae1ab21dbc12f0c5a35445be84df09c6126425e8595079229444b743a191fe0a6c45081411a3a264428b814486730bdc023806b10b2090c19c839d85b6228219cc8c1131a372c39789ef0e0a37844b68949103e06d41dd85b70b7e24746388d71053e138c19c424798c6037e4fb873113a501ae06f82431bda011c06f885d048e01ac48f8c630e1629546148bec848f2a1c1a9872d0e5e29544f78a950be600145f6406b825e18b403580c504fa274c396872f14aa27bc3b68a950bea2c9c6b48a8084531664114824684d712a438040df81be05d6023817d018a0d4c6a7872d0e5e1cc42f985f505360a7c1508a5513de1db436880990c8e2d9c5a381f102ea2ddc274801f165d08c625284010a2108866b087b30dc209d42818d48820713a46b040df81be011c081832b063e210c0b6884c8207037c0238103109a05b44f4884282db37445ec4103808e1fdc4288855048619944318103108637440bb84a9193e1cb43978a550dba27bc3b6813305660abc00b85f30bea0a7c1508b270c8a10b434884e30b6e0f4c3af4103808e08c406fc243008e211c081884301be0c840b640df808e090c423810301be05b64268b93108a0d7c4e9872d14aa310c1fb82db1095040e6e881030282212c16d884481bf011c121816d1086374425480df193d05b6423866510c6274c39789ef04fa1fdc428885502da08d415782b3053e0a8454081bb0d2237120b6c8470c5a05b40da88450cca218c02587c282db03343fb885110aa08840b6817f04d60d7e332886284d709f44e9872f13de0ab43ef87991501088617b87f710a20d4c2f4872d0e5e1cd42718a550e0a27bc3b6879b055a17cc2fa829f0fbe191437f826b0c7a19942c0886304fa16dc2df8221046d09ae42888550932136c2648511084e0f1c1e5856f0eb1090e1358243008e2fdc5508bc30c222732121c0470c2221944d7899502fa3234544835f093212a4445832104850e263128a0f14aa0afc32285c103c90d7e023861110ca26bc4ca80c5046a321a173c5f10c4a2442129c253097a1e1434586250c8e191427485c30d5d08c6316823084a7189c271864683e30d7c1ad894916ce21420bac025103e395c3fb40a980361f5c0548174808f011c5d541eb9a3203bc2738d750e5905d61a883530faa025412a863881a318745078a55027e1f5c2208bce813f187414d8c3d027e1c2c39689ff13fa034400d80bb0cfe06642fb8721013d04fe14d87ca81a30d4c4e7814b1932) (ReplayFast.packedGroup 6 0x284c48380e911f22c84480406d8e6a1e6c0be830f02ad001e0be82d1056e0b8c0038e271632008c0368c8b04ee01bc047c3570e5a1cc439a8a0f14aa1b443cd82f1021a041c5b7803701c2039c0ab84a50cca186c4a989a112ca0e342278ae10be6181c4df406d82fa008c58c82e3056e175c13e83570e5a1cc4399873514aa1b443a7879b05e20434083816301c2039c034806d012201bc01f84991136228c44e863d08d62b842c08a2d1c920eca034c17d004f1cc4368810701ce1cd43cd823102c61cb452a82f10e5e1db40118157093218f42c08ca70441001e17182d10c1a05f40618007180a008c645827706ae1cb43988a0f14aa1b4437b874d004e03fc21286650c36254c02f803d0216038407581a31342101c622839480bf0bc41c6842d0be6225a013c17d04ee0d5c39a879b0e621bdc36880230c1a009c01e810b0406380407080eb03ba0c040d1402784a205f401180c304ee0d5c396872f0e62283c52a876d0dee0bc407f86ab199610b2003c2e302fa09f41ab872d0e621cd452a879b05e2058c118800700be1264211863d0b02186c01384091a92143c2db85bb09be13943208069113622a44518767033e1d0c44e837d190101a637b86d1007a042c10182bb0dc5009e02f817d06ae1cd43cd823102c61cc4368866d0e5a29541788a0f004e226c03582210be633a2013c17d06ae1cd43cd823102c61cc4368866d0e5a295417886f7141e030c5098161043617cc593809909be13a4013405f82fa0d5c39a879b0462058c39886d10cda1cb452a82f10dee283c04883a50a162df426f84e5004e226c451889d00d61ecc23585f3033e0afc0f188a8804f29541788a0f01fe05843d9894b128e05744a84007856e0b4471340038106095c2008047004e1264003808b00be01a4001406f82fa157c13f8b5c80070bdc31682e30006064c0ac8155011d01a6314806f00d205f414283570e5a1cc452a86d11886191461486470b6e137c049810d020e157c01f80e105c622744548c6d1145024e24d84a5018602d421182d1161632ea02fc4991512199431e83f90126126431e858102fa0a1420483571a921cb439887330e6a16ec36886f70e9e1e6c2f3850f0a82137c272864100be0b44086855f007e0b8c4548895114622740aec46b033d017e25284a90162030c05a82d105c6057402f88a910d622446058e6880bf01a401e8c930216080c02f82bb03aa1a9464a8686847f322c314817d06ae0b44602823f0fea1a74390810d03ee06a211fc64709be023e554863d092e32e2003c2570802020c0138499094a126c003808f173218a4514872d0e5e1cc452a876d0da20bc445c8645011a16dc664408f95121994047809386c609aa047c499151218f42c084a902fa0b4404983570e5a1cc452a86d10cda041c04780e105e2126c25284a902fa284c11f8b1901ce0584110830192a2252c5908946847f22d4559887081272a242548281011f0b8c04b400784ae1004041802709361294254817d0162030c05a82d105c6024c1ab872d0e62283c3918a550da20bc4336808f0c5222e4585864500d6001a047c2f105a2126c252849902fa2a24332863d056e1604047815d06020b04073823f04410c062f9806b047f22ec148894e84372e44160838d01c2252c4a38ae112a1057645a8aef0f6d024e05882e305a2108c061849b094a057410d8c051916024c332897c81270a8c31480931c361ad210dc62905021ffc44a889b0546323c035415d85c612a424c8a890cca18f415b808f0502025e57c886a811f09ac465823f13e632e2013c17d004e025c08a808f06960e4a08ac7310e6a1b443cd81150219025e0be809100d2183416882e3191600f413f83570e621cd437b879b1c02301404981a281230a142048698804f05f40138a89012228a2049c66512a502463148d9f09d2138c1f7872d0e5e1cc439a8a0f0e4629543b686d10f3619143368157017e030c05a809105c60b44003c629180a0a8c0d4825d0d56057400383b5060102463148d9f09c608c4665806a804f05f40498027061e086c04b8091122d0d2e67b810c861f13a41d28d9f0f2a08f63b68b9a8437024c20c802702fa28a40abc51102c61cb4397873114aa1db4368821a804f05f416882e302ae0944011823d04fe0a146454023804a008c0138a0a84a305f427483a501ce367c3c985f313e108f620c80b105c605f465b823d1922224211ec2e305a2030c13882810d560d4c396872f141e1db4665815c82af22541408c04812718340be83570e5a1cbc3988735141e29543b686d10dee1e6c33683a50a22055c7008409012604341688ccb180a0b8c64581a38416080c0ee81d51b321eac2ab41578a22058c33682f1043602c405f80c302ae0b4415b8ccb06120b8c0d184410f0e10b407f86aa843719b4178810d085e2e6c10d835b071d055e0b182f1016202fc06182d1056e0b8c66581570d56057411887b282bb30142168c8a82af02c4128834b02ae0574187844101fe224411e886a81ff076410180ff0579110645a87b110e110b6680838c88170d645108130871f0e3c035842c810719f42208b45111612a412b80bf106e26040be85d709221fd43f687f30e6e1a743b6879b06ae043421783a50a220e4c009821b071e102c041876104e21aa2248c5d708822d1444584a904ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f6c3f38577147e087414f8a948403007c3ef41f5913e226c3ff861d0006140442282dd112a07ce04f80050fea1fb451f8a1713fa108c31a41cf9156227c44d87ff0c3a0b94422800502eb1fd43f68737142e044e30e8ccf06a2398c1a986351ac60a140b48d96815b02b4419897d12a626fc08988eb1b1e242416e8863018a05d40a08a95168e0a7c0dc830d06a632ac6528656822726fc4a9897d10660b9416888631212077430e80030a02044c6558353194a05a434987470f22073c0f987db165a18d42588a750ae219143fa87f10e421c1c12589eb0a6e03ac2a6837883e7283c309828f0495073e25084170c6a1f6c507824b01fa2e52089c61d0e5a1cbc5078a550c26285c12586450c6a03ac07385c10962128462f40ad8c3a044c05682dd014a20bc4bd895111d22184062817514ba31845a385b70e5e06e450b8ccf0671044e30e82e505a2044c4838861026a25444bd82810c3a0d4403e872d0e5e161c2c48a0f0e46285c46486350942073c003c0071511073e1348886822718740b085470b76212c1ee8135116a21c42cf8a8902261eda054c14b015102b630e8281015a241c417897b12a223a414d8d8318c2297403e87e70e5e16dc2c3863513de12844ff82af08961d620d7c58900f9058e0bc803f1765057650b8d630671055e0b78292826b2934085ca19147103fe734888c815b16ec52e40a58c3a024e1408926811f27042a2866b138d01be27589a280db0d74297406b894218d2034c1cf1459017e4268317108d00a613780a480470b8c452401d82f21aaa003c2a315d2174a001ccd7000618fc1a684210801000e00e800700460be4014805f0482000a02fc01d000e008c17c8b45005201a40588003003a001c011805f05f205f42138955130222b44458ab5032e0b344858a290e5a1cc40358a550da2126424d84a5020e043407280110d061a1c37587590c4a191c32284df0b6e170c4e38389091a0a8c544406b82fa03fa034c34d0c7e011c6f9405f8046001c00e82f90052000c0038023069a18fc0d6801d05f20adc058805f094a12a424c806f02fa109c33e8a290e5a1cc439a872314aa1b443cd8b6f168a0bfc445405f80de01b45144023869a18fc0238aa1000f007417181af004622bc02f8329000e21aa02fc02305c606bc02f8a89000e0b4444a801d115e05f43778c8a80bf06bc16882e30046225410b801d115e05f400181ad056e02c40038c8b012e09f45af835701c21cc403486d1022a10240868499007e18f408585810b763522011c1af02fa0b4400e8003069a18fc0238421004628a439887350da21e6c336808502c6017c544800702ad017e18d82508047000c0d682b7035e017c5448629015a05f416882e3003a000c1a6863f008e1084058806b004612640388191026a023c3968731141e1b440d481f30219023e66187d1050208fa035c06f101623dc602828119861cb40368a5509361294035405f815a06bc00e8003035a0adc058806f0126008c3328a2900d209ac6f4808f159a232a011c17d0046057402f810d06b61f1c3644093835e000c0d682b7016201bc05682d11452024c60240ad803a06bc168890d02fa255c41d820102c6261400181ad056e02c4037805f094a02b202fc06f02fa0574036810d19861b1c3648a0f14aa1db402f801f085d06be1a6863f008e0b8c00e88670cca218c1a6863f008e211421083d282af06bc194819102ad06be514872d14aa22e439886f70e46283c3148957111a243402f83250546174c0d488cf05fa03940fa81af0d95094618c8007111907f648681e3859a22ba0d1c79b196d007600e863f069a108402a861d008e078a00ec61d0aaa18fc1a6804707ee18b41a6863f084200720aec06f03fa01b466140038c7e0d3421080030c7e0d34210815d034508c64428c27118d08861b188888437309c44240ad815a28a210bc4e51c121f3c101ca49164d08060be87930f3e283c52a87370d3a330c042805e8007000c63f40ad8e5a1cc405686d10109017e13f827100bd02160618084815b2954507838d00be17cc15382a50c8a1a1c05641a3800601540d18201003b011c02a886705a2212c101810f0039080e14a885a803b10fc00e4201808e23bc30e81e38aaa21220eacc3910dd068e023800315420be40aec61d0aa9000e0ae840105c6000c200815d05a2229448181a31bd9040e26d8102834705845f6415d8006244a0acc7fd09dd020e25d8b9a8007100412b804700060ca40c88083000e055e19487fb10ee21ec100831b151218a40be83530e5a1cd4507872314aa1e6c45c864502c6055c43882a30ba606a40728b2905fa09740ce821702461b5436b86d90d0e1abc49880c30229055e16d8155863618b414340838802000c12b8029865200a4003c4a9017e05f40aa40038106095c20080070005055664f80ff822a01b2013c2e31129001e00380b101fe009c1718c8b00de023e0be8023163209dc0474027800e02c407f8b1902fa09f41ab87310da2043408380e1004e0244204806f007e126431e85811a9216ec171810b9146227459088a8804f05f4058802681ff03fc1688c0481ff001c058817d04fa0d5c049806f05c60b4444a409382fa02c439886d1020e1cd43cd823102c619b43968a5500da0b8c24c863d0b020384178817d05a223dc44a83a10442) (ReplayFast.packedGroup 6 0x211442381cb045209445734419915a2a5c43243f98176001c544883712aa18a414e8a271402191c17d82fd019a066c1fc43f785e222dc40183f6815b0d4c5448837130202b20c2c18505b20a821fbc62907ed1026058813888030c8418f886c852b02c409c8294830b18440c240ad830202b4314829d0c8e079e62e8148830b079c0c282a1000614040038a89115a20dc4aa89810c520b3c4768c610fa60a74396872f036206e43918a5513de0bf432380bb07f3054436d41e7830a0a842eb806d000e000c0f3834b05ee18b4456883712aa260444582cf09a60c844dc88ed0b2a1b9c08188cd1306120c5e243f78c8e02b61a98351012a02b2150c00710ca2bac150417f8c0a21d2048c17f01210fc607a8a5c87db181458943b3876636c21f4c0f51c990f8e6178d5481071874041419f8c0a067a0f5c60b1c3904fe07a813e82f7182c0f5411582f604521eec31f16110f4e07a8e12877703d46c143b98c021e82068c60301a10ed607a8a78864707bc19143b38c16215a1d2c0f50fd50e8607a8d2283870cac0e14229863e08a21cac31715fd0e4e22f8b34871f03d4308438981ea1f5a1bec0f517e10dc60f7859a86bb0e1c732435b87c60dc20f3c18500da001c150860f057218b44aa8837115a222c16788ed0dce233414083510e5e27bc05d87310dee06d40a0891d07760814066829f0b76079a147c543197d06160c2828f05b2001c5758864851f001c147834b8aa22bd2147c28f1159061615082d903090ce618d864a861f274c0bac72d0e5e29544f782af0be605d217cc4f50a290616003860f0c7e22b414083510e5e27bc16788ed01960abc4dc8a810a2e0612150c0070c1e219205dc0bb05420aba128c4cf04a10a564dc8a450c790a3e2a3877883e717c40f9421b8b02178210bc3531cc6007407e8d01058107ce1e78d4283ab05bc05f8106835f19243d085f30c4e0b0422184ee82eb00143bc41138c1e2fd44ee40a98c8a17741a8409f84fa06ba041c6250c4e17c404140758fa20ee2036c63f000e0d3433b4007800619c4001866700da0a3c103809f000e0314036828f0c3a0ce460e829b13fa1fac38589f7004a295403a87310fc2325c0898be2800f01b4003828f05c62af204fc007051e01b428b82ed10c101b600186710006199c0ba800700060754062806d08ce0b6c04f89c91212187411f409f851e001c16d8175018a02a40f88c7880db07540368175000e0a3c2b38003013e268416d88571211027e2948385018a140404f81f308f60b6c05481f1061e0a5400241f392d2256440b8947042d07560ba800703de000c28082ed05b6218c43387f710a22154425861d03e501b60ba8007000601b406282db03aa0be44e441d581f614a41c38383000607542338d3883e3187400287e913f907560ba80c501f6001c1478567084216ec2a2809f082a0ddc18a87a10d8e1cb43b587bd122a274c5b381f1079e0d840ea8985119e073429385810a5e17843d187a7050a09d43f784ed0f65075630e821b042d02a648688fb101623dc10b409f934a208c4b8894b042d01b60ba800703de000c28082ed05b6218c43387f710a2215442585450c3a027c14d8c3d00da07542338c3b084608fa036c5bb0c3a00143fa87f10e6e28fc390870706a627f44ff87d717d201b410d80a882eb000c33880030cce05d20b0ca8902c230a2187c7f50d3a03ac0fa877b021107d60fa87ec82eb14a400381ef061e27b417188d9100e2374477861d02ea392a19cc2db000d0c3e17f8006851f000c333828e861b24b4544430182de02fc5af42ff85da2b92147c0030ce20a3a11fc23f13f9085e30e8217000a1fa4631429585360a5453f428f851e26da17cc90910ae27f44d0870b13de119c173ccf50ee50a3e1478007137620ac4a7897711ce0b9c06282db120a27f44fb87310fc2044a10bc0c50c3a16ec00287f50fda1cdc50b8e2f06a2085c1a942e7800e0bb442f4295853603140758b911a221c643b682e6803b05a400e429385362a52147c2e3000d0a1e03e89c2800f000c333800684e338fc442426b936a167c4db42699afa241212ec8cb0b3e232212bc8890b3e221a128c4c1078d09063ed87e714aa1cdc5e78ca5195613b4346421b92e2105410d423f9c9a1c2a10ec3ef0439086e1f683f107de2b1a0b0ca4b0ba50536172885e800f001c3388002815b05340c0406182d23312003c00700c202b2003c0ad182e02b40038c22826b0bec0ce81e4800f02b4003851712ed001e0b0861d015a001c0628a5d18c216dc39789ef142e38bc54a8b47199e12841508517129e20ac1f4400782c202b430e813505020d44396872f141e1c8c50b8df9199e2cb431a84a10a2e253c47388c705a2241410d800682c305841f7889f10aa0b9416e88dd043b21d447d4161815a058461141d58c3a1f6c3f38a550e6e19145e7835106a616fc0a682850301058605681611821073e0ea88b282c30a0430e83510e5e27bc50b8ccf0c6a358c25085171056253c3ac848f05ba24144fe844b13fd02b605688af1392270c0b0890d05a20b7447781cf10cd07d63b68ac2839f16ec140835115023492056c61d015a1ffc44d889f115622a42dd81cf112607d406280050fea1fb439b8a3f142e38bc1a8835318c6085e66784a104ea05a451882850d562a9c13e8c9b0ece)) (q (ReplayFast.packedGroup 6 0x1ba057cd4d1329017e172885905ca017c43382e3108a0b443e1835f0c7e30541e4405f85a20b9442582e3108a032c42e885f0212145c42e863f10c202bc0ee8113108e2e2402f83ed006a100a089c85510a21fdc3e8872d0e62295437b8439146e291c1b6854d10a5042617280d9021e210a065c2d105ca0b8c422814d019619c443140cb8c7e30541e540c98ce2264a057c47110ba118423a885b10a613943d440018c7e118c239829700010236230847510b6380c429408387aa2e2a033c7b50a36263a02cc54912c100ee01d860500ce23b402c886480cf00ec3028067015a2122033c03b0c0a0b94168884a8077001c6294003968a000c07a800700ce00ec54488371302318c6468629048e0a74385816f02d21c8c52a8b2905fa02343228647091600742db86d28007000c041808f952232fa041c00311da03240034067968a019a036c1e90591019e03380f500060322033c067000600ec00388ed11160314672830f1199019e5a28067007602fc001806d01ea001c0ba8b7b007501b647680070c0a0b6c46940678006019c1c78c371125019e001806d0076019c39789ef0eda020c01d8003017e23b445682af137217cc28b80931381020e00385ed01ea2e1c33388e480cf00ec001816f0bae019c00380f512d60d62033ca4d1159004e0b78a4d16ca0d62001cb45000602bc06586fa800701b405780cb0026222c48586050006134c4e085d700ce2a2461487f50e6e27544dc83291539019e03680af0196242c30280030026222c2698329138216ec041863d0b0226cc13e80670fea1fc439b874f06ae17842f18165011e0fec4b389b908ca0be45224067911616ec32484df1372019c5224013815e032c4e0803b00262a24614809594822dea009c0af0196020c21f890b012a01b418d803b017e05bc4e085bb0c0a000c4c08955106e01b4084828504ea09f446681130fea1fb43f8869d0eda1c1c0ea810d01ce0394355812b0d3e004c379842e825727044aa8837011e00e41228a32822716ec30280030a0200ec00286490be6189c08980e702b1044e38b81d4821300ec05f816f0b761814001850106020d5c073872d0e5e29543b680050c9217c43128627195a0f3c5394083815e032c37d80af0196242c01d89a301d627041c2816100da02bc065890b007603ac4e085bb01e61b1c0ea888b06520254456847700da02bc065890b0c0a000c01d80eb138216ec07986c703aa222c26983290c7a16043de876b0a0226044aa80b11366020c084827d000a297c01985e303ea150404783fb06c20eac4b340f38c0a283c52a8d031721032e04a80070c0a009a057c2d1012a02a616688ac812b2d1404a863f0152000c30280ae8153025403680a90c0a199c48540a9812a001c0d74095812a2fc405482d10df502a6168828113820c3416889c1000601b401d831b01e602a419e89b90196222c269863d148a13d403340cb8636151c2dd8839025e032c31e84cf0982260c095822b001902a6036831b05a202a2079c06d06360b444e085470b7626044aa88390006140414089a301e60cec089888b09a6061c31e858114be17844dc87bf148a1db409c80b10105044e01d8547050205bc05f835716be1d143968443077103ce036831b05a2000c054cdf1023626e4036803b050227042dd85470152222c0b780cb017e18f424c840a81970a042c085e10f921cdc52640a989a636940818595130501b62eb806d01ea02a4064c601197d02a605485d717ae01b2057cbf5179102a62eb806d012b17e430082d10ef100ee01d80f50c0a17e404a80a911da02b616e88d28153025401d85f90c0a02a4172890a81530b3c04ac2d300750166167890a8077016406580f300761cb43978a0f0e4629544f7809515be183c0898543015e30ca04ac00710ca22b417083f911d900ee07980cb00b2061400185010bae01b40038b3b09a6274c09a82a103160254056814b05c2059c147829b151218a40548e6301921fd43858729007502a631480a882cf032c00380030a02016407987550129032652a82f1141e2fa41a88353050a03240c0414b800e000c2808059019603cc0898094815b001c001850100b2032c0798af7012b10641a983511cc60254056413586560d441a988bf116e200c45a828504ea0a8c314818103ce0fda079c0cb00b206142eb806d000e000c308890b10ca222c0c584d30832339446689d30e5e27bc14d8321052a0aba065cb2b039503260a58c990be60b0202cc61100b102be15186290ba602340648c9d0de21a3c17e80af01e503261518629026a06a202cc167030a001c4858a89106e25544c082a30c52072c065872d0e5e283c3918a550dba06a42e982fb05fa02346148645033a02bc2ba812103ca1bac3768aa70d061d9c74a821f00b212cc06481328197072c003835106a6032c20c41cb800e06140d7c1af1215059e3088166822706142eb811282cf059c39789ef030a001c4858bfd000e06144858419035f35f43bc416783960d441a9838f0197059c13a8285019606140018501000e242c41b8955130227f4349870b0e261e4452a869b035e17740f98644835f29540d787788397001c1a8826d050209f420c81cb04520b8414787548453175c036827d050209b4449889107ba229a0d7ca0f0b7606bc00241cb8bae01b419c80031092) (ReplayFast.packedGroup 6 0x4340dc81e68417082c16d86710422087e17188e08417082c10f88a10ce2084210fc671042223fc4c9821d9afa3302108c003000e1814484420b8ce20844450820b0423000c628420b8c3a264c102c093198107de470811f000d05b607a83b681df03bc51440ff907a03fc0acc16f017a24ba082c9bb020a017c0b6846100de24140fb810500be00040b6846112c2010c102815913510816082805f02da11844bb894f1056381c02b8885001a29b40588141118e3a0c0df8a890ce209aa0facc351b39056607a815882db0414000816d129e25dc4ce81f503ef0b6c45341a38c3a325c4b987f302fa068a0fac90503160eca0f9c3b31205062e07a813882db041400080f500be26740c58977129e20ac30e80f50842140402b8671136e0fc463085b70e5a1cbc52a8a170c8e2cb431a84eb0b0e1d6a074c61d01260ddc2a681b10372010c07a835316b61cb4397873101d229544f78a170e9a19143238df71ade2cb41cc85c109d60ffc0b641e98c3a0d4c2f48d7b17061cbc27685c504fe35da0f3c6d10fbe1cc474b41cb9706082c0308d730de906f60b780bd15da0d4a0d7c0430da21d346ea8e19072d06a652a8a0f08b1041608289ba815b02b438f8dba82970d6c21a410591ce06a402f814b08c22584000804305a22414302810502b226a2082c60512c2000402184611b2a19c444289b71c8605bc52682810e5a1cc45c188bd0da21bdc0d6809f054608244638a89057604145da414b80be052c0d4c2e3114d06766d08b90829700044ce86030296062e09c89a8829725840008043133a052c44284711b29052e0b782d1029624120c2c28104222dfc6614181815a1c7c1e181f7057905fe23081bf1d0105d647188d311ca059e075829882c33654435415982fa36bc5ea8b5a82930524475414b81d62d6a0a4cd95111104e62728dae81e703d438589ef05cd017e02f80b7131e26ec0798000826b2b4c48140f395a626a2056c0eb1b45017e338805e811b03ac50780f318620af203ec98f000626da03ac1bf1c45017e05b86011832000c4c7403b8c7e1c440018468800300ec0008a4e80af187407a83b10fce1fd45968635094619141ea85710eb2031c4fb873118c201d201dc9b90003015c176807d0076000402b808d05ba2bc41a680ad01ea18fc0238671069a02b407a863f008e199c5f1834d015a18fc02f820701ea18fc1a680470a02108409a851701ea087430e8281105e2544483828702fe0d442c18587077613ac39787590d161f9c4f787850c6a031c25c413597c201bc60e408d8002015c03e80ad01ea18fc1a680470cce000402b807d015a03d431f834d008e023445782dd121a35f4095c6711391048625f81138996029628c8986811b000402b803b00fa02b431f834d00be029416e889500de023445140a58002015c03e80ad05ba03d431f834d008e029433880f5043a254c18940d19066254c4be861d01a1032e07a8277036a2f1c10240ad957a18fc1a680cb008e224c05681098ce223aa078c5350c8902b66be80ac80fb000402b88e701ea18fc1a6804700fa199c4dd40ef955a27fa03ec05705da000402b803b11ce03d431f834d008e017c4538e0b12ee253c41580f50c7e0d34023850108420a0416e890502fe0eec037835100fa0fc43f3899d0e5e15c42c38c3b09d627bc3ac80c70eb5034624c84cd0c6a0f5c44440cb8c0a02b201dc34d0c7e015c01d80f5008e001c16e88ff0196199c4cb40cb81ea001c31f834d008e032c17688a08197187407a8007129225b440f850102fe0eec3f387f5165a30ec32286710ae20f5424289930eb21d6c6308aad018d02de003898e815f299c43f403b800200ec470405f88de11f408f804680af0004424805f108a015c433885f158202bc42d866710ba0d7c07a800710b2380c59988530fea0db439b841f048502be07a800710b20b6c6ce80b71d15015e02b805f108a212407a800710b20b6c425806f10b6023606880ec80df187403783e90932014a037c61d01ea36d4058823e80af212402b886710be0d7c07a800700de216202bc84901ea001c42c847110ba118442d805f108a0b6c42480f510aa21443fb884b037a28dc07787f50e6e28fc390805680bf212402f886701ea001c42c885f0ed2217c33288630cce217456080f5000e216414085bb0b4234c4057405f80be212460887f710a22154065885d09fe210c07a800710b2217c04688531c5a135c2638182811b032c42f886110ba0e1c1c1808d174a15341c3862d01ea215442887f710b6139469487c10b821cb43ed82628197217c28b8671011a218a057ce2d10a50236052886080bf212407a800710b2217c02f886706be01be238885d011a2b0202fc84901ea001c42c847110ba118442d84e510aa21443fb817f179e1fd43f98737147e1d746a28d1919561a343608c6501e211242fa841d0dbe0ab2000c63f069a0aac01d805f132a219406b82cf05c22a1448580010c0a011c4dc8dc9132a035c1a680010c7e242c3028047035e271c33589cd0c3a14044c08837015e126425f84cb130615bc68d896700de233428b829113820dc454481dd05460fb40d487190e3a283c39287070e5a0bf4299846d19560524090837702b101be30e860512aa1f44396872f141e295450b8bcf0c8a18dc58e858d057e2d540ec8579117a))) (q (q (ReplayFast.packedGroup 6 0x2294458899b008603ac5d98165150e136406c81470c36052a056c20b1156268402180eb0159082e0be820b114603ac272871f18ae1a5c6a8420b82fa23c42c542078c7e38c40788d7d02fa0c142c541998c7e066431f82d10fba001c450898b12b6199c4c6866502fa13942c58992839f073c07a86011579073e003863f069a073c47041e9817a304a0edc2db1a722dcc1c141a78c7e0d340d380f5039f199c02a41a791c2000c40741a38ac623120ccc11f016d056e70384d91cda0c84006863d02b610ca0bcc281150e0d6439888850da226a405e8dd482b714841f0415188b604fe0ad8496825716ec4bc41138b1a16143af41058942105c5ca405780ae293c02b89b8812f27bc114405780ae041404b85170c7e11140038997021f11844d340978002015c04b81051362081c4d284e50c7e0c1c3e08db8812f015c082800101f6024c4cb809705b6043c74580ca821f015c082809705b6243400089a501d6145c4e1810f1512174c38d87ef185204aa087c96906ee0b6c486863f0b960674396867113920b8c47789d301fe233a04bc057115e015c049899708e2041404b8e8b1686044c0e7409792d2269433889c9040e154c14083770772301a049c0030255015e082800101f6043c02b809305b604ec04b412388c2240c03788e4812f0b6c31f87dd0346025c07782e301d903be0be863f0fba18740c58a291202252c411872d0e5e0a6c0778d5307a6295450b8d4f0036066432280b30d0e15c46c240ed8c7e1f7430e88d311c603ac2728d3c812f18fc3ee81a3129a266c48183b305c62392049c057021e041400080970125020e091829d01ea18743968c950105024e07d809301da04ee7458d9c81db024c28b80fb07c603c431f87dd0272069a049c9a70125025e02b810f020a025c0004093812603b464440938a2e18fc2d58093027636bc27282d111c504ee0498b56812f118404b851701f60f8c04b84610c7e1f74078813908c2069a078c95f1336240c70789aa812f118404b80ed0a2e024a076c8a50316228a049c0f503461874049818b1452267c4a5882301d31cb43978a5513de285c32282290b823612049c0f503461874413894d12be266c4d5809306ee153407480ed0b8a076c07840ed82f205a402180610d521d84114871313ee1d443f0839707322cb41e8840c81d3153402180e903d1025e28b84610c7e16ac1688b570272238a02bc1050a2e043c238805705b6025c00080fb0706032c09d847101ea1404210861d02a20a6c0768a0f14aa0e245c88bcf01ce039409f848909de1ae43c4415185b605420e5c87110ee21ec1d98880838f05640a8c671121104ee28080010276241c4bd89510766267a09dc61d000a1fd43f68a550e6e285c076835306a22cb447c88fb11ee202c4808169062a28c2065c4711a71015e04b810f020a00040658a890a2e015a091c16f017a28aa02bc4710ce20e0c0e588ab137e25944be895310662e4c12e80d100ae095c041835104da048c30a8b431b6a381c0068e99038e313c113859702760922091c54d06ee048a041c29d01ea1874396872f0e4629544f78a1705fa2f3c5138b2d15b6054424580b30105048e02180f519560d4c6588165003a2ae40918bcf0fea1fcc51f875d144e03f42264123853a187426f84eb1cb60fec1cc87490ea61c8c51f82fd144e02cc09141cb853a03d430e820b025e072c4548951105e31846e3872d0e5e06c40dc872314aa27bc17e8bcf144e054424580b30d09072e14e861d18521fd46ef87ec8197043c08280970a2e11c43388001070608fc45589bf12ca25f44a9883301a2010c2a681cf13420ddc0f38221036a09dc06581db039508fe1c1800108e2027c10584cd039e09e430e8093000a227c3ff889b113a228c3fa87ed0e6e285c18a835306a22cb40b48a308417082c454897b12a220bc02b8886841718740498005012a21aa0e7cb430a323a6204bc10f020a000404b82db039e2a2417188d30a2e11c430e838304161c6c3f786711c95082e15185d31722038422b88e2839f0b8c55e816102110676075819c82c3187400287f50e6e0d441a9827d02de073a04bc10f020a000407d834d012e2a2410582ef08e2187411f867111562bc400287f50e6e2dec0b0423f8a2e11c41c18671047e241c4df82a305020d443968a0f0ba62e44070845717c108fe2cf8383121225940ee8e0f07da081430a4097821e0414000820b0ce2025a0ceca0f0eea067204bc5170c3a18fc5e4823f115622a42dd86450fea1cdc1a8835304fa05bc04b423f88e208fc4b289bf121215340ee82c3134205260a4826102de36da11fc61d012633e2105c1050ce20b4444988eb0a2e187404988e8840b137c68a410f8c7e0d34102810f039303d402a410f840a0414000810f0392087a087c205020a00040878a89039223844c688a102fa0d4c3968a0f05a223fc1518b551981072600386010c3a15545f7410f8416256c470898d114228a439886d11baa02c408781c910fd082e30e80070c0a082c2aa8902841718742aa8b56840b0414000820b01ea001c40f896d1292081410b88a0840b03d40038205019108ae00180070c02306210bc2db11fe19c44c981f1998203d430e800503e21fd406087370e42085a102c0f5000e187410242299ae21b7c0598c6483cf05bc05e8a3d0d9e) (ReplayFast.packedGroup 6 0x7c1a68097021200140a5832c800b00141a6801f012e021c155808302120b6c4868001029603fc19840058212007c04b808305b6000404380f508f6140430e8bb70fb6295464b8005038e032473586711342254c1d98908800b021c30e801f012e04245db87db14aa1f9c51f808305b611ec002851719fe241c05889fc821326ec00f809701060b6c000808708f614044bb80d1920a01bc4ce894f07650326438806f0395020e04b8001010e03d400f8671010603244e48953106625f44558bb701a21f9c68b8a3f134208a412040c9803e020c2b28097010e0324457814b0502007c1b68001111a145c5268e3f13861ccc0d685bb0a8e1d3c10d85268193025c00f8083176e1f6c3f38a5503f618740028af0810719c44db8087137600040648a89114e31844bb80828193229c4a7882b12ee07ec3f38b2d1bf2161c4638093063a221204bc08701ea001c4cb80c9010e03d4003894912da207c0008501131e025c45082db03e223fa04bc61d129225b440f80f5000207ec3f387f5165a30ec6b1858701261d6c24286468127358c52684a30e5e025c3ac40878cce024c04381090126021c47388ef0c3a007c000834d0bae068c16d88d30a2e23a472581610fea2a241968721054639ac40241a3803e024c04388e70296175c44988ef0c3a00044378a4d0e5a295428b8e4a829713347164087803e021c23d82b519fd021e3388087136d027e15a8436810f052c04f8a8905c6021a0c2c72d14aa30a44da4087810e231c192888482af21ac1928890810f007c0008b7b0e5a283c52a8c29114e26d414082d1120a174c04380e1164226720a5c09f003e11ec1a6822f1b2a0cba04fc319110a0c5c000816f118e19c44db827d06b21cbc50b8df91375024e33380030ce204ac049899305a223fc10e80f08127000433880930256265c43f8993064a027c460412b8ce208aa049c98f02ae024a001c8e100060422078c2e31141015e30280b6803f015c00f8a4e81ab03ac056c71f1722080c62b409b83820a3202bc9b9003f000407d801f030a015c23081da811b240c0ac888280fb101448784df1d35015e03e8185003e015c00081af01e202345448665011a068c0fa82db0352026c121829d12062e4438d87ef18522fba04dc5171336267c6878a28811b199416d8567011a052c04d81bd1359026e28b814b01aa04ac0b680eb118a02b404d414b8296145c103414b883e235c743408d83520e0447188eb11ca234c102817d011a1e4c0a5412b93a61cb439a8a550f3604ac0be84e5166635444b1412b92be04ac4d54207869a25744cd89a1133e378c0be84050a8a16ec19a420590fa23920d7c07d003e015c00080f1035d07d646d88e502fa0dcc53e814a835f19940d741e791c6073e0ac8880835f0e0414482db035206bc4d089ad11d606f60b68908835306a447c41af85b6147c2b0899d0f9a05f42728d510f26023448241a991b625740b6895e834f1014487418580ae01f40d340ad82de02f41da407d85c6007e00f807d00ae02b40ad810f114102b600f807d021e01f402b80ad039d040e0018103000d02b602b86650002015c03e8667015a06144c9898d0502154c202817d066a16ec660418585a208420bcc991132635f447f407d80fa229a0adc003191501f602b866500f9050647080f50489040e07a880e80fb000400f805701e2040c544815b136e01f44b0846102822bec0588c7d1351056e721807d08c22c5c0ad895f10f2327c39682d111f218140d4415b88c22c5c543804302b626b44448c9f16b61cc40708c45035d056e07d89a9030a0b441ba8d9c8207040c03e846102b625842838141950e0a041ab87350f3605040c28d5106ea08120a0c17911c9040e07d807d08c2381c16881f481e3199c02b40ad92b6000c4b2401f80ae000405680f11512199400f86670205007e0a086670cca068c00f895d12be334463041a3934206644d6401f8c520884630801f0b3e1cb452a809917dd0506332866703460504105895c834726844d6888f05a224220a0c66705a2145c10380d481e303c43338665020718fc28b8e3081e303c40e78667020625744af84e5044e05f43a28a428207199402186670c7e047c08188eb1342254c419897d135a13940a081b511963a1c0f38d4a828325f44198953084218b40a088cb1d0e06f46a5414182fa0d3c48781bd080e094a081c6670442068c0b2817d150e136419081031d0e165446283c7081205020d1c2810aa6010c5c18357036a1cc4368810d0a2e02f404d81a281ab0354481401f8502154c021894b1046266c0be8405030a0c0c63e8b83066a007c05981b10b76237a078c6650cce03c44ae896512be13941688281078623e2078c6650cce0b4428b80f101aa081c4d08e0f137d02b602b8001015a2a2411f8960848b18fc02a88e0847f199433389b7047e228c4528243880a1394487423f933a31843968a551745089e332896484170a04333895f1a6e310a0ccc17d1909051e1e08007131900ee01d8007132502b63328199015a199c4b089b7028e229c1ae820b09b218f42c0828106aa26a2110c8e311ca13942d1420b85022a1c1ab87350f3605e40a5c8e31c0a23920a3c32111ce05e445340ad8cca199c1688905015a22744ae896512be0a0427283c2815b0c6c0cc86670c7e0b4448287dd015a)) (q (ReplayFast.packedGroup 6 0x26a44da890502c2327a00ac001003e0134235805705a2187408488a112da207c4a4898d11fe05f430283531b5e1cb439787310e66137c2748a0f14aa285c368819f0c8a26442e285c104962d5407282a5163a359c6c284ab0a060434343866f002a09fc3584057803e013400080fb00ae01c4049846b1245024e03886710842015c47388a701ea024a038c057000603d400388a1102203d40038949103e25b4280861d000219c44c981fb0502151c2dd87e70fea298461d8d6318ee161c242809e80af007c026800101f6015c038837f05a2032a038c001003e19c4026805701460aac23582d100e1028e68b8519144901c64538071137e0524484408384c236da02bc12b0ce222844c9808313220b4447f851700ad020e6be82d111fd013604180b7009a000407d801f00aa028c4dd40b7800203ec00f804d0106015405b80a388ea028a05bc8a7009a187400f808300aa11d400088e713522674416817d0d7606642728a8914ca126421b800d016206fc60988c6810702dc00f800101f6020c23d89bb014715941b68137014502de05b85170ce218fc026811f000e239c4538093936e1404000894f12ee20ac0fd87e70fea2cb46b18c3b0b0e024c678875a816f020c00f847b000203ec1c28097000219c4280863f009a047c00388e71c92229c4ce89b70c3a253c4bb8281105626d40fd85bb0fce1fd453086431ac630ec2c384eb013f024c3ad40838c7e013408f80030192001c000896d1292140430e881f114219c401d81fb131e1f9c3fa8b2d1ac630ec2c380930eb6121463b8cc0809b020c168804d0a2e027a026c01f009a11d404182d1000203ec1c28097013f000404f81a91361027e31f814a8107020c28b8e930107000407d801f05a219c40268475070a020c04bc56506da028a041c8a7136e01c613489b4809b000431f80c90c3a0b443ee80071316228447f80eb009a03a42728180809b18fc3ee800711fe2284338803b1afa264428b80b6800b007c00080fb069a0014026809f00e20b8c081863b028238b46da80b1135205f44738b970642036a038c01f009a00141a680710206050409a801f009a027c038834d000a11ac08181410cca025c0008083151218a44db8a290e5a2954614815501ea191c26f845106fe26d20aacb7111d1020e000817d11ce020c4534097803e01340388103000a025c09a898c80e3007c04f846b009a000407d863f06362a24314807105a228a43968a0f14aa05546ce837f1792191c32284df08aa03842e989070b7630120aac34d000a000407d804d065206440aa413d842205e2038c34d000a000407d804d0652064418d809f0c5a229431d82b51b6a01c204fc04d000a007c000813d013e015409a89a9133a059c482409f85c6027a09ec2db013f013400f813d013e04d631d8e2c813f01340028001026a027c0ba809702b6228c0b3889482b700040d1817d063e0c840ad8167116a07a4438409f803e04f423a804d0c76027a09ac01f027a11d40268097169619944538001034605f418f83210736056c0c582811c7e04d420041a3951206644ce4083863e0c841cd80830317232c0f4888882b7230c0f48880827b01340028087027a015631f834d023e01540a3c63f03ed04f600280e9000203ec026862d069a0c6c1948a89032228a40cc80710e5e262c44084990eda001c05f8a0281d318fc0a3408782b62282026c005003e000402680871362062c0be847505b624340b38a29134a1cb43978735141e27bc3cd82e311de34ec07089fd08aa2f4426f82d4810f007c026856d000a000407d863f069a021c23a82db01d23674171867b06fe068c1b68d17006a04f462083308347007c23a82db05c6239c037890481d3007c026808705b6000400280e905c605d45db8139107e1f9a09cc99b129a25cc0f940e9809a0b6c31f87dd000204e404bc0051351021e000804d000a0d3417181a302810136043801f000203ec07480971392062c23a836d0382007c23a8565000203ec026418b800a000431f8997000e03d40c585ca812f007c074800101f6025c23a836d037a070668b8439056a04f406d41bd812e03a4002801f000203ec31f834d08ea159433d804d809a04de28b8384809b0db409b83ad082201320d7c72d0e5e283c50b8b1d1721025e0028001069a068c4508141000a263400f809708d6000416888ff0c0a28a46d7872d09be067c13089908347001c08480f503170b4407f4097800a000431f834d012e1c444c5898d048a066454483191bf621fa074c0e9137504d62728c13069e02c439a879b0c1103a60d1801f000a04d40c58b71000a068c4d488a70002187407a882b129e25dc4da80e91451062e00089a9031626720d4c9a502ce24320d1c63f0002007c002813508ea068c47789b1115e0b442e5890d14521cb45078a5502ce269413086fd1385068e473863f000a0b440d1814b8fba052a0d1c001003e001409a847501f6367415a837f073e126402988a7136a2414514816184c21cb2029c61d114a240c4d5826100a5052e00089a9027304e44ce4135800a18fc1a681c90002001407f863f05a204d44cb85cb000d04d64c78109800e181409a40ff91c223944778ad3000d032631f8997060e001a04bc63f000e2b4c1e04087800a18fc1a68b62800b199c0024083850209c2002c0870556) (ReplayFast.packedGroup 6 0x129c2aa83530be617ac310872d0e5e1cd450780550f360b043c68da701ce13ca041cb3b01062434480890b01d203be2aa85eb0c2103a618489030f6e089402d88b481070c2c093830901062c7c56b8ab481070054041835306a205f456b80e881db014c0268c9a81d3233413e8e3681070054396872f0e6a283c3828a170f362b5c4e6898112aa2334039804d1b661d9c3af87890d4e020c2538da70fc62c742798cf30581020e41c820f010638dc132827d0b1202240458016805301cc026802881ab273456c89ae81a305bc05f8130807f354401f87fd09e503366df8452819715f413284fc8193183428c81a0817326bc61b88a4816f12a409840ad95ae260204ac7e1009a20dc4c0809480db01b417a40958e621f8404a40a98a6e14c41c583788147234c5e18902813f23b45e189ae812f1cc43f080968133193c4df80990b9a130c268897e813326fc16685cf1156061c1914097809a02566b1805314ea326c651406389a2018c0964093942e38f4308408786322cea02dc309045e13dc02d864e80e712c4039405b835608b200bc239046e005c02d4083935e2f7c4d140738b1a18da037c4b50dba04c408d8b1500d72344462405f971226e4168890480ab285c026876d0c6a18dc5ff8ccb0c3e0f4434540538962361a026c62100d5012e1008b46807714841e34035803e03340dd82b2803f02e43434015968a000a003c2810151001673c8ab48007000c0008a4e800726e4000c01f000203ec31f8005002a11ac171800305b6001c3338d9d06fe00ec68b8e71006900ee00f8015000200142358003000e0b8c4738087007639cc145403b800e199c4d44007803e0054001846b0002001c1b68d17087202c401d804b00de048414589b0809700ec31f801f000a0054235800305b6000407d80071a720dfc5e48d1709320b8c477804b024636bc51484df0e5a1cbc22a8a0f142e038458e82c08097001400a801f08d60b8c477861d00060b6c00080fb000e34e41bf86711cd6392c04a886e80770054001801f08d6001c1b684390162345c24c800505b60b8c000890d11a638bc39785191c4a2dec4384007800e0054043801f08d6000c03789ba800f001417188e680070014171834d0006040c33381408007001417180010076000c07a800712da207c4a48997042e017a01dc00505c6014a00ac04b0a2e007c01d804d0cce001423a82e30c7e00543ee8001010e26a403c81e711c60a6c26c8d591a9d013602585170002007c0028015007611d4171804d01260152026c04b002a2fd2025c01f000a15b41c2803b08ea020c333804b06da19942b483a700920fcc716404b810619940438073009a18fc00a87dd0002025c0b689a1010e01cc000817d009a020c316801f007611d400281e709b210dc3d680b100962e5a04bc8e311d223ac07584e516661c7c52489e2810f00544824073809a020c33380150002266c4d5890311ca03ac1c4871b0fde199c3168005000237bc0468c2900e62a22041c01f007611d41c28015000200142b68083009a021c0be8093121a240448284e506da2edc1d387e507f632f2049c63f0fba024c4d283b711dd024e31f87dd01da03bc1f78dae810f26c409c88e48107007c01d8475070a00142b6808306da0e9c2898e2c810700ec0008015003e11d4280804d00ab25dc4dd80d111cd01361718004807718fc00a87dd000e000447f898b01d600ec33380e909ca02b201dc63f002a1f7400388ff13160004064803b02ce03a201dc63f002a1f74003898b129225b447f8005000214041d982e3028d005616d8005803e00ec23a8083000a269c4534005803e020c01d84751c0e2834000804d002a00ec00f80830cca001407d8d9d06fe01541ba89b71c920a04661872d077226d202ac0551359001601d8083003e00543328475009a00140008b710126229445488ab02fa0b444d3801f000203ec0438a89190630a2049c03b0106007c23a89a70002013400f80150106199401d8475000a03ec16889a9010e2a244db8281030a330a043ce07010e1364720863d001a15ec0df85ae810f021c29181ab01b635041f34087878a15fc1f34083810e308c0438517002a19944db8001012605f40438529003e0e1c1408cc30e5a1cd43ba8a550f360bc44a7899d09ca111c04c83cd06f618940414093810e01345f54087809a007c00a803b0cca000407d838500ae021c45288a311522da44554087935226dc000828119861cb452a899d166626d2041c6271a1901e627280d480af11d404b4055935635f4481403b809a00541a6803b05a2040c0a0403b809a007c00a803b0cca11ac00080870c5a084409e898d11fe379c302828119861cb45078a550df900ee0008015010e013431f80e900aa0b443ee8007131623fc27283c30502199401d404d8cce005600a801f009a020c4dd4015803e013402b801500a62dc400a801f009a015c0418079114d020e23589a680f3187400089a914521cb43978a5513de285c178882b129e239c4da822901ea36142e0864480e303ec06d405380020d340a0800701ea03fa00ac04d000203ec16880151b3a045c00f804d000203ec235805705a200546ce837f00a601c403c88a480a7007c026846b00ae0b4400080fb002a36741bf80d91b6a1264029817d036d01c60008a8700e221c4041888680e3)))) (q (q (q (ReplayFast.packedGroup 6 0x1842032c73f0f15016e4d780bf01aa1cbc64f405382de18442f58010809710a4714841718b20862014c16f005218442f585ff00222432014c16f121626044aa89cd096a0d4c008872d0e5e17cc2f5861f0c42188c50786dd142e0b04068805301ce03945818124803b0e0c02d401182160d4a002c34d01f6001402582ab01ea0314328865500d6019400e833f005205f451484270e5a1cbc3988bdd142a27bc3b682350da226044aa80bb168e2a5463a84a51cae043400885f5053e03845e6869113f22d9c74f806d0e761d1c0e989c10b6a14dc054837706cd007606282ab011e28a43978bdd13de0072047c0ff120501ae329865106ca271c031c17d00c5019607a806518c627dc3988a2917ed0196723891e80bf0a6c14e88f28097001402586510ca6017a02dc4f902a1012e002804b00b6019430b82cd0695019632980e91b7e306202dc00500b62a4456b8c1e80b7194c56b89088097001432889b9000a19445274005800a012c41d895711de031402d89b102fa01844868063139a19644e483530e5e1cc44f7876d046a1b4437b80bb168e2a54252810d002217d414f842b0d221d0416d88af0502284c0ff8cb280c72f741a94061961e26c202dc8ef071e196c4e6404b800a108407d805b00ca2f0c062894d12e6209c031818d00961cbc4f7876d142e2d1c54a80530bea344c0ae404b9786209c4b9894d06a60d440b48275012e01844fb876f152a17d40258b6680c7018c32c809e80cb018c04f842101f6237446c88e502fa129c2aa83530c3e18843978735142e2b645ff879b0c6e030c1e885110d021cec32c8cb50319018e077838f11c9016e002865b0cbe017c1c7805a80bf23b404788ea80b7222c4e3883712aa26040628501002a016c39789ef142e2d1c6318053151205740dd8ce500d5016e4aa835306a2274c0b48275119a02544fb8c631439015621080fb014600f4472894d12e6209c1d0829301ce27dc3988659031a398c04b403d80ca0152014c38f135d007647682931215001600282d1003a255c41d8005121a196c4d8817d0052016c4e483530e5a1cc45078a150dee114c140801503ba151c5aa824b13d6083415382a501ce16d42de803d0b91016e32c800480530074002802785c622ba00ec00505a2009c0028063005221dc3fd887b10e203ac32c888918c21cb43978731141e285c3688b91057a358c029804d054e0a940ec87590ece1a1c00e80848053018c01380050c1a016c32c805f00ca00a441489ad1512020c6e74063800a02b443d88710cb6018a056c027000a016c32c860d0132017e4848903143e0a040be84a715120d4467e83190e5e162456c88b50162017a04cc05517d607bc4a68973104e26b445889ab06a2151c0ee872d0e5e1cc45078a170dee2d546b18053009a08ec15382a513f1015602a83eb07de243a049cbc116f900a6311802880c701544414027800a0b44002802700c500a620a8028804f196c0118065004d020e13e858906a21cb43978a0f142e364c5c84063800a016c011817d06a61cd43cd8cb705c6015444a405b8cb60016002805b00c62734066800500b6078c031cb3b0132024c56f8c37064a0c64077806319ba197c66f4063986e03bc15c842101f609dc3e8872d0e5e1cc43918a170da201346d980730c2217bc2f5863509320c8c0b2866d010a018c17d82fd0426053c5af80b5010625f44a989f88107197c0414063923e197c0314093813202b404982cd02ad024e04980e8815b026432f80ef19ad026644583191512188c2aa89af064a233432f89c704fa16245a7405b815a016c59d80c9064a197c04c40c981de315204ccad7116a024c4844063916e024c492405b91160c6419288cd1512188c2aa801516a638da002c0050572016c4e680cd03f9016e0028c5315be03bc02d8063010736fc5f64063859a229202dcb3b084203ec32f8083019230dc41a8063189613dc0648c37084203ec02d8dbf0131016e0648c3700b60d8a064c0e9059a2a44579406383de0cfc1a283471806061c191806309860f1c064861680c70ef403140e9859a22aa041c2cd134230dc4514017859a2002002c0ad000a2b7c00284151216005c3118029854607aa00bc065106e25544c080151512005c3e78e3701d200a42f98b910e32283c50b872d010500a6014863281d316244e5402980ca1f9c0148737126501960be855506a617cc5ce402981d600543ed87e7141e1cdc5c882bd06a60d44152816904aa00743498d990f2204142784017906e25544c0877f0eee1cdc50b835306a205a401489b2800b02b400b86230aaa001456b8901120613dc32f89090c2e153c4ee8e8d11f1001600b86230aaa00544c08955106e222c48589a3135e38dc15184f716a6233403280e90e460bf408d8dfd000903a639687db01070d4465880ec80cb188c2688065010618cc2c089b903a2093c5c6826d041e0d4452c82fa81071f6c3f387230e6e0bf45b58352802f2a240418017015b273456b890c802f005c05680e9121502b6056805501ff2b5c4d74055802a015200bcb3b0cbe005c48589091506024e13e858906a2024c397401795ae140400a88391302255441b8e371622022c4d9827d0b120d44396872f141e1c1450b8e3d009a014c6b186330ebe17cc35382c1057e005c073825881d303bc481405582fa) (ReplayFast.packedGroup 6 0x18fc07d896716fa278424c849f007202c421d836f0a32145c00e89828073354413e810d020e328401f803901ca13cc3c587890d0e1d9c0ef82150b72097a029c653138d007e011800518a601542eb80530a0205f400f805b132e233c486827d1b961cc439a86d10f360b8c47780bd1c7e26ec0b881ad0ace26942308e4f12d2345c1b68a710a4e0f942d8405b895e001c45a84af000e0b8c02d40078b12001c6e5401f911a21dc3fd887b10da007c171886e80a7018431f8e3902de0b8c02940618cb6220a02dc159116501566298e330cb2336201ec29b1776220201bc731193d008e629865118a6008c01b82db112100de6298023006e00f4457404b8cb222aa01ec7ff1136227c32c88ab0cb6229400f8c88806f008c16d8c52804f1d643108d84803f162413e8dcb16921cbc2f9862113de285c15780c1003d008e0118651004d00a60be803c804f008c4668655135e05f4002812f0c5a34cc485863f004e23b44dc8653138e00a41e980e501d6039c4d1803703c208ca01bc27d02fa00144ca8955106e10fc68b8967019e069c63d848514dd009e0028995025e18b469980d9065218f421d85251371008e0118cee803f36cc31986370be612ac3ac82af0166007a011cc53004605f40028027006e230446788b305360d4c019872f01c203ac4f78a171186118402584551a0a18bc022404b93de285c4fe8b590c6d00de0118c53004e31fc0be83530e5a283c025803700aa1cbc50b8db30e5a283c5f487350f3627bc23088e705360e244ff8d0501c203940d981bb129e25dc310845513f2137c1e64037821e05f41a9872d141e2fa432c805b1cba25c44a589a104fa00da02dc8e3010623aa025c17d06a61cb45078be90e5e27bc002896d129223841c489ff006e039c0d9827b04de012a013c02705c62242013c027000a05f41a9872d0e5e283c50b80f100b62a24151862317220184319865917f1018606c82e3114611846da8439098e121a02dc2e3114e01a4146403782fa330c39789ef142e27fc4fe8db3036606ec05986870d223614310811313f212ac67e4023806e008c02e863f1c72016c32d88c480b70b8c32d88e5143600a44e980fd127d008e4d789cd119a008c5448b530f71008e002890b135e008c4668995115a18fc04d88ed005238da025c9ff037635ba014c02913a500de01b8a8900962a2450d865b13622d4c462404b800a265448589af0546008c266835300661cb44768a0f01b22e444d1845d086d00de01b804b00b6017632d88a480b718fc1718e3900a7014c32d89b111ca23142c4827d19fa0d6424c872f13de27f40588db50106266a02ac8e71cba2672029c00500a3196c4c6404b943600da01ec0eb006500de456890b000a26bc0118995013623b4019c353005328441c44023932a038407589a308ba2afa00cc0eb0769004627c8454801f0adc5c48aaa800b005400289bd000a005466d4007943218da002c007000a02fc0b780190046003c0088651134a26c402888ee8047001c00280330022008c014846b095202fc0b78b7b0d6e1cd2014c4a9017e05bc1a9872f0e6a08d43cd8abb11d5004600382d10021008e0038015000a02fc0b7800f0e1900460088007000a02fc0b7800f0079004600c8007002201540144011806e001c00280bf02de00540118033001e012c029846b0ca237ac570801101c20a041804053895205bc0298965113a256404883530e5a1cbc3988a0f0eda1b445c380851a0e23e2029c4a902de024c60b4023887e00640038015120600cc38680990045014675289fb145100f601e865102de24344d280e302e100f600a870c806f00dc0038005017e05bc00780298ca200a201bc019000e00dc328803c808b137c0224037809600cc00c8007000a19440b780bf001e0044486898512ae26c44e4854705020774254809119860c041068d1d0e5a00dc1528a1513cd012e1718006808b29a41a940338cb2001a014c019006600a201ec9ab120e00f44e1403380320184486402991a6239401e88ee8033196c0034011915e003e25a8353002208f43974007800a02fc0b7800700a60e3c30883530bda17ec2fe85ff0e5e1cc4035876d0da210ac0ea810d0c2e03841c8800f003201b44728365059a02e200cc655138626946e08968801f243432a8902800f001400c82b912aa260441c8837017e05bc097834d01f60d4c396872f0e621cd439186dd0eda023c368879b138e00a40c889af00b607540868a5b13c212a408a80b701c2054c01984df046a04cc5be8511085e2e6c08d848b11da0144007896707f60d8400382cd008a0cfc6018a89014e01ec117805d0552308402582fa808b0b24327853d0a720eaa003c9c7000e0fec1a9872f0dba04cc007805100661ccc3a787310dee1cb450a872312aa260441c8837069a270402281ef0a8e0c9c2ed8065067e300c54480a700f608bc02e81d70552387c0cd82fa80cb0b243278df103a6099c544853103da065c08e4045808a1a8439e8366805302fc0b783530e5e023c4e38a17003200542808655139a12d456e86371c5e2a242c488ed067e01ba00cc0bf02de005448583530e5e1cc439a86dd0eda1b443cd808f138e00a432a89af03aa296c4f084a902e202dc0a9813316fa10bc24584f300320192047c6530cbe0352036c05302de26c41a9806b8e72)) (q (ReplayFast.packedGroup 6 0xb74308883880d70094034c809101a0e3c16b883880cb00944048031005a115c230838f1071009602f82f7101a020403f8077006200bc005802d059e0b243e182d1059620e45458349000a2a3c16280250f9a00a43d2405f901a020403f807700be2462030c38f1011017e016802f1d3e210400582c906660054545405b81ea183a004c6290011015639887e11a3203b41a8405386da10ea028c17700c901361408a56808f19a432880468097118c21b40298052327a024cdb300e601343ac401f803e1daa022c4af1ad900de237845680372adc28d89b6801300dc00d8b2905fa19142ba819b0156002201dc43306d200ea020c0410506082201fc60500f100f62b38c3e8073000c4cc800510d100de17d825b0c8900ce230843280531cbc50b8bbd0c21009616880251072283401282d113710096012851b004a003400b8dbf1835009646a802501b210dc22f82cd1cee229a012c4d7098e060c26384d700761e7200fca0f1cb900666298651000f2abc62982db006e001c117804500322a2402f80330072007c47b880b121a014c481401f8052188c012801f02d205f406080b301fa25344b98827133626b41c4804b0e32283c17d89ef142e1cb41568d631cc61792014c9b10052269201cc65918a500ce32d8c52804b00cc01280eb129600e200fc3a5004a03ac07389a5134225c44a5803e803301540288c53003e11c45438037008a0064438890d120602f42578110803300dc5438019017a00f200cca870032073a00fc03700aa01146298051000e196402d865b003e0124030806a8093220c05e8048803f33fc046851700d221c405e801e80d30a2c05e80c1016621dc3fd887b110222247558879110e03ac0bd8545058601a4598406b85162412024ca87120600644cd401f950e07342b38517070a0234024828b10e2243448488f9095e007a024c36d0ad2149c1d380491be9016e02a8037055601c202ac045006e01446298007069a03ec0df805b08e201543ce831d037e07342b385a90a32003403b807f0efa064c2638129028501a6142816280ab01543e6405b800e314c32c865b00d2016c0df83f5001a00ac03b83ae80b7014401b8045000e06fc629805b0cb639ec02a8a7a80d3001c6298051006e01140df805b0cb639ec02a856d14f5016e0df85190cb639ec02a843913b610da02ac17d01621eb400c87b6808b00dc62980510c7e001c11786590cb60154544805f00b605f42308d4f016236d424c8069121a00cc070804508a901a65118ada80bb13e409f801080b71c34481894d12e6209c4d68623007205a401f80b101fa36d41c484991681015662980fb00a2196c32c8037000e05fc543808d00aa017402d80691375016e2308db5087229c41ef84dd09f20044249805b1a2901a60588a2902221cbc25789ef13fa21c202ec56d02fe196c2308659039a16a471684dd14e234e4008849300b7016c1a180f880ab314c01b80fb00a2118432c865b000e05fc0468a870276015448689c9111a25a405e89fd0e262d843cd8e4e80ab0154482805d00c302f4442405d93fa1c4c5b0879b1c9e258202dc05b138901564848889017a12bc68589fc806f314c16d805118a600dc05880551512018423086590872196c17188eb11ca239c1b6851b00fa236a02acc5300a2001c17188d311de01544718c3910de196c47284af035e327a02ac0fb00d2015201bcc5300a203dc01b805d18a6001c11780fb05c60d041a188d3100e237446c88090112022c03488e300d6196c472406b81d6182c0be8b5f020e1b1c36486cd141e1dd40ce8a170e9e2e444f18757057a17cc15284e104aa063c3468a310dda18c40f285030a5614b42ef40698686118432680f908a900de6298051006e0176544805d00c3196c171806080cb12bc5be406191a6239447182a302fa2eea02ec65b00ba0b8c472801310dd017602e8db505c6276428c88e680bb118407d80d91a7206241fa403798a6014400382e311a601544718c3910de196c47281710da200da02ac2e308c2196432d80551b6a10e41ef8c3914e2137427c89c50926345402dc3110a76088c27e405585c603ec61c80da80a705f401c4051800a01544cb88a11292207c6298007045e014c02d8a89007205f4028405b800a03ec0298dd1015d015602a8c53000a0e7202acc53000a228402988ff13fa27dc3988a2900a1014e002821e80970a7431180f50e4e1c8c39687db06a218cc518841b0dc500fe14e8623144e007438589f70e461cc43f082fd06a21be43194039853a188c1a9872d0e5e1c8c4f782fb05fa289c500819b0156030433f4023817a27f2009cbbf1432327a003c02318a6194432d8659002621ac44888af114a001c455401398a60b6c009401f96fa38bc3ca4007895e001a00ecadb0ee2289a009c01d002622bc32888ac8027008c00e886b112222b400f858900261cbc50b8637095e017200fc04b1159007600f8651003e008c31f8005106e26044aa8995119a242c44580530caa26bc6e587310da2007447680bd02e226e44d180391cde259a01ccdcb0e621b440b887350f361ccc0b78b7d13c2127c01c401d8caa26bc6e587310da209f40b7890b003a268c0b88b9f01622a2418d8476803b19544dc8005132a39bc0028995087e26bc6e587350f361cc4368873302de242c4aa8981106e) (ReplayFast.packedGroup 6 0x187456d89f50ba612ac04640af8b12334a056c70f140102ae0038ac4815307740054095800a217a012c17d0129001e306809f000619640128a89000e02a40558cd91c6902ae0be8281015626ec67d82d1005a2432055c499066d02a60a682e51545029e00c8844800f027c171800701470b9442240078c1a001a012c317001a08943ec8024813f0b7c56a409585020f62009c17d012a220400989a4809333ec20280431ab601243a9404f993e1cb43978a0f142e013a01bc60d006e0bfa039c15f00e5020625b84a3018e358c040409b8abe33dc565401f803e357a024c73716e900d650b80350091025e070809680ff1b7c03f409983720304567409781ea2ec204ac2a3177501ae0358436806b02ec01a409385462e3a048c3bd078a16b2047c03b0019000617988990c1a0002013c72b004d01263958048811b1cac574408b8e560e32041c72b14ed0206395875880ff1cac346407b95aa034c0028aa480ef140433d40738a0213ea037c4bf19ad01ae22e8cd680d313dc66b40658996335a030c65519ad017e33a8cd680ab198c66b404b88e2335a023c65b19ad01060018baa807f1484006403783de0062018c1a5001900be22f807a8057035c0254025844a06fc1f3400b8016020a010c00b1621005e0058a0c801b0034005c00b00d6005a005c01703de002c037401780160184010800315160194012808b002e1e0423a8077006200ac33983af0aca1e72016c2a31a390086005878f002e1e04032808b0cba2a2c32c861900d1005e00b800b004a00b43d6860b00ca1f34045803700421f143348047005e1f0a01bc08b00c2002c55b8ddb0cb2000c3c74021804a002c01687ad011601943e6802115161974047878e805b022c018802d08c2115a010c00b00ca1f34202878700e6009400b8281006e0d6439887330dee1d3c70b85e70ae2017c0ee8273008200dc1ac87350f36002c03287cd011600c440a802107b212ac6a884df1a2a34fc3d64037801601943e6808b005600b40b2817702fa1e943e18479160d0096005878700ca1f340458061010201fc03b8a8f004a1e0401b8a8b000600143c787c30ca219643e28ab7094e0a0401f87ad082a015430d808c80ab002c3e280650f9a129c54588151036008405884290ede0152046c00b151601943e6802b005a04640b283d8807f002c5458005011a1f0a01bc08b0062002c016834d0cba376c3c7803f0f86024401b87ac8123002c03287cd011f380c02f403f8016022c32e878f0cd21f1430e80650f9a129c00b8605069a376c2028031005a00fc02f87ad0b762b242844025801601943e6808b002e0244545865d0ce61e3c012846b08fe1eb401f87c2804b009403280770826022c018802b011e0eba048c077010201fc54780650116009403080310056002c00180050f1e1f0c32c847f00d2104c047c56515c502360458031005a00da045c0611071022629480ca810b27442ae4083967e157203ec3930ab901ee570855c80f314742ae40718a520e12036c529070500be0058a8b00da0a040218078804b002c0128801005e01be545806d0ff20184176883880db002c030800300321e3a034c061107201dc018802b00160ebc23a8070805f002c03287cd004a200403680611072005c03b8031005601bc412802f103215b41d7847f0f8601a401f8840805f01940378825004a2004030883900161f3403683bf0cba20d40308839010200c401788410baa380c6ae883080df018441c865d00ca0ef403f8031005a38ea032c0611072019433a881280cb002c030806f1071009603680611072002c0328a8b00061e3c012865b00c220e40058a8b00f61fe423f8077006200ac1d780610c3220e203dc0611072020403f8077006200ac0028a8f06d211d41d483db0865009603088390016019454580030f1e01b441a8281006200b440c8025008601ec03b808100fe001454780611072002c23884610f9a01e4412407b88ae209403c865b105101e600b80eb02fa2eca012c06110721fe4172802500da20d40058065151620242ae8e53002d01a6030865d1071019603088390cba0ef4030883900d2019441885591059019603280790ff101960308839002e01fc018802d105a159440c8e0f104a01ec00b8e0f00c901a60368081077e17541de8017006200bc005802d0a7e1574034881900f21f0c707882508ae018441c80171c1e209403f8031005a01ee2338e3a80f30184175883880d320b400b80311082181403088390056002c1b583ab075a103c235847f0f9a209403487c280e7153402f406d8bae018441c800b00da21040018dda80e31ed423f80050f8501b60308659107101ae03082e9107101a603c801680cb381c412406195ae005a02fc831004b145c416401780ca017c17b880d010201fc017802d002e18fc035401780d22034012801700c100960058069004a1e3c32988350aa2185c034c00b0f1e00943288838804b0094409806580d20b2c4064025804a20940328adf10710196005860d00061e3c03287c3107a203416880071012002c3e1806d10521834037c0030cb61e3a036c05f053a188c40a881b004228a4396872f0e4627bc50b82fb045218cc2b98d8480cb203403282dd107101ae1a482c880cb20341678060804b20f4406800b004a202407a80650f6a01ac54580050ff2))) (q (q (ReplayFast.packedGroup 6 0x6003890500020b2c49d400780a6000416f893a800300344dc8007001e26dc13e80030002005442f816f06b21cbc50b80330002001c00689b9001e26dc001801a802b00344dc800f136e000c0008007008200543978a170037011401289ba802b00344dc8007001e26dc13e800114ae0102006cbfb069a015446a8015006200040068069005a00a44dd801b004d003600a8001006200345d4806b005226ec013c617004e3a72006c0010056217c058800d006e117c1d180590c2d00de0b7845501c2038c083402b806200ac46a4031806201bc03283c7168a01e45488cd4806300040148037137500061a6804f007200044538031009201d40238dbf010901260188001114e0d340278039009239dc3088ba91d1100c61a6803100f626ea018c34d00920174544808700620ada02ec9b9000600cc31189b9001e001c5fc8001114e09dc0278b4910bd000616681ef009e2414000805395ae26e2027c2e513720b3c5fd400780a6001c02789b880a7001c02989b880af2fec4dc4055859e00e2027c2cd17f50126024804f0071002652a87230011014e30b800b80ba002a025c04319da2dba024c0d31675011e26b8b3a806b01545d5402d89f22eaa013c653175500963288baa804319745d5400185c6000200cc29b000a03d40d989d30e5a1cbc50789ef006a0b046ff89fc8023037c4ff4005871e000c5d58025071e000c5d580110ca202240be838f00062eac008802100320d3c39886f704ee06d450280b1000a019c01384d90ca619444e383fd00a6259a013c38f00062eac00c801100422cec05e802c8023005c0088049071e000c5d58019137220ac4a7800f004e26da012c047004901261c78003004a00ce0238baa804b0e3c629401193760e3c4e6800f1392000c002806717560064008836106da25a4181870c80230e3c4e6800f139200140338003175600640198499002201244b48025009610e2024c011071e2734002881d00cd0046019838f00062eac00c89cd001e272414081ef000a019c07d82ab069a02c4218804912d2015c2b2870d02fa2dd41778c13140a1ccc67d81ad0e9e151c03885270b0203042f080110b660b1c4e24049800a019c24c838f139a003c4e4800317560064012806500de0292019c38f139a003c4e4800500ce000c5d58019006602c42198e2d009631f44b44033800a019c01989a5001e272421e843512d201240254021800a019c07d838f154a008426280031756006403080a1018a194c59d86511512271c1408b0080c302d41a6807a804300845528b3b00c601845d5838f0005018e0318003175619446294063817a018a010c0a101860082026c61101ea1b1201dc04d00761cba034c069175500f6040863f007a0652044c38f137102065d582d9120a19744dc866115a21e744eb83a280f726e432880b880ef18740da80ae80eb131c59d406d802a24ea02ec54b114d00d64f7803480a316242538b4d0c6d013e06c8b3a8003183416882df000222640538baa8083011c01e403f8cba00f6064866918fe032402f862d001e0bac03b40278502330c39789ef142e08a46b18d89004d00ee4f7804e805b05dc609401b88be023a009c6611755003e00b86590c1a19cc05c4007801e004c06582e505be00f4328801b10b201ec003885e8037032c009800f05a20b7c01e8659003600fc17188a1126a0a040be82e5007632a443f8075151200b4408403f80260b9416f80cd001d00f600982e505be003c30680cd018d00ee47a88ff000a212a007c2df05ca004c0078039812a263a007cad50026183401c865105a200ec56a8013019600f4040800e807b001c00288ff132e00f443f403b95aa00fc002803a800f219c0038842807f004c078403b85c6028a009c09f00260102010c0bf078d004e00580cb0ca202ac06780d7001a004c16884611b3a01b402e803a8027183400580cb0ca202ac067800d0356146c04480d701b2196416882e3056a029c009803f07ce00840488051013a02ea009ca89120a004c04988628027004c48240cf8c3610da065c0470195025604a893a819b01ec06e40cb80be032656a80418c1a0102063c039126901d603a8ac4818b28d456240c383862b12050c0a1158903066278ac4817f166456240bb849a2b1205ac5a7158902260e28ac481030c945624073816a2f2a028c3951589013e50b8080807f0c2c1848089092a01cc3274037807e05ca003c84f0c1a000c4348037000e298a01bc84f0c1a000c4348037108a02ec531403d809e33ea01bc85902ee1834001886905b600dc49b884a800f02ec422884f00a209f456284af0c1a000c434800710a611d41b682db006e33fc01e884b0162160414d8e11055d001e42780bb108a014413e8ac5095e05dc202800708c2144434a885b0f2e16043a6803d12ea33ea028c4af02ee0d6405f872f0e6a216450b879b0c6e01142c08ac5007a0db40288852817712bc4278177050202fc42c800708ea02ea05fc17706b21cbc50b8045158a12bc31b8581163a1cd43cd876d1a5e2b7451c8b7d0d8a2a242f8885303a20a442b28c250a4d001e427860d000621a464f872f0e6a285c3cd8a630c1a000c434862d025e01140288ac510a6217c1b68e2d0872001c06d404f895e013a05dc3d910a502e64de80b7800624ea059c9f70fc21c2c3918a0f0536) (ReplayFast.packedGroup 4 0x26ec4538c0d00ee1d2c4db84a7001e263c00c89b88037006c42f800111ce001449d80f500be120200dc011000e006c01e806c803700044738905053600544dd88a700ee26dc00780568027004c4db40198002239c6048b250e1625845078adf1b7e02a44ce8097005d0046015800111ce241407a84810002239c00a89bb000e253c415800f136e00440dd80188013008449d40078002002400389b8801308c449080151376188c00088e7053a003c4db8009000a217c012894f05ba0bb448288a718c20a041dd872d16a21f9c50787230b0e36340468388801300ac0ca8015137600044738231124200ac49d8025129e00240588a27003a1274059801e8013006c49d803f10be08c4490802b004a00246da899d111e007e16b8904801300544dd800111ce08c4490829d005603d44a7882b09322b6c00e80ad00121f6a00dc00d005624ec4dc82d7105600544dd898f0002239c01282eb10be241400f899d001e26dc0a2894f05d2186c453809b0c3a0a6c0fc801f094e03d4018801b005a03cc04c82b1011606c438c876d010500c60b584e91b3d00b6021804b020201cc03f402b92760004473802781ea00842404025801a26e4019805f016d006e14d80f50d8e1b2450789ef0132022a00ac001009a01ec33489b9001b0004003c38f11cd)) (q (ReplayFast.packedGroup 3 0x24ec415803b136e003c2404003800e2d14001801105b626e2001c00313722d14003400380060b5c0084003800e0004473893b0006002c02d40078002239c01380070022000400d88e6800f001c49d800111ce229c004801393720df400940098012001e003898f0002239c4538011000a217c00c89b9164a36fc56f896100fa267200cc00111ce001442f82dd0021001e003800111ce229c00c8015137603d430889b9001e26dc028802115a90066008800111ce006401a801b9276001416c885e8033229c00088e701ea00cc4dc8bf119a9004600d8011120a001c036801915ae007617489b880330004473829b002a) (q (ReplayFast.packedGroup 2 0x72004c005001200fc0ca4009801a26e40108005802a26ec00180251276001401489b8800b0004473893b000a217c1768007801206540018015137600044738025001237343f38a3f000e002c42f8023003d002e17580068013001c00088e7114e004c0108007929e000447380f5002a26ec0018025114e) (ReplayFast.packedGroup 0 0x5c0028003002a26ec00088e7004a001c004885f1b16)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305422 : (runProg 6 (evenMask 217) (s2305422,get4 s2305422 0) p2305422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h31 h44 h50 h58 h64 h66 h73 h92 h113 h128 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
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
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3900,(R u1 Z5 1),(R u1 Z5 1)⟩,Z989,Z2025,(R u57 Z3010 57)⟩,⟨⟨(R u71 Z328 71),Z3972,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1200,Z2270,Z3318⟩,⟨⟨Z551,Z4042,Z551,Z551⟩,(R Z1472 u30 30),Z2435,Z3522⟩,⟨⟨Z780,Z4126,Z780,Z780⟩,(R Z1813 u97 97),Z2753,Z3735⟩⟩,⟨⟨⟨Z88,Z3922,Z88,Z88⟩,(R Z1049 u5 5),Z2117,(R u57 Z3111 57)⟩,⟨⟨(R u71 Z366 71),Z3990,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u57 Z1245 57),Z2335,Z3352⟩,⟨⟨Z609,(R Z4059 u50 50),Z609,Z609⟩,Z1536,(R u121 (R u113 Z2532 113) 121),Z3579⟩,⟨⟨(R u65 Z840 65),Z4143,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1848,Z2794,Z3784⟩⟩,⟨⟨⟨Z160,Z3938,Z160,Z160⟩,Z1121,Z2183,Z3225⟩,⟨⟨Z454,Z4008,Z454,Z454⟩,(R (R Z1364 u28 28) u31 31),Z2358,Z3425⟩,⟨⟨Z700,Z4076,Z700,Z700⟩,Z1594,Z2647,Z3641⟩,⟨⟨Z892,Z4159,Z892,Z892⟩,(R u101 Z1895 101),Z2817,Z3828⟩⟩,⟨⟨⟨Z287,Z3955,Z287,Z287⟩,(R u71 Z1163 71),Z2252,(R u128 Z3299 128)⟩,⟨⟨Z493,Z4025,Z493,Z493⟩,(R u92 Z1434 92),Z2383,Z3479⟩,⟨⟨(R u71 Z749 71),(R Z4108 u50 50),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1712,Z2682,Z3689⟩,⟨Z932,(R u101 Z1937 101),(R Z2881 u64 64),Z3876⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3904,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z995 u28 28),Z2031,(R u57 Z3014 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3976,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1209,(R u37 Z2287 37),Z3323⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4046,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R (R Z1495 u89 89) u125 125),(R (R Z2456 u44 44) u64 64),Z3545⟩,⟨⟨Z795,Z4130,Z795,Z795⟩,Z1819,Z2768,Z3752⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3926,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1058,(R (R Z2140 u44 44) u58 58),(R u57 Z3118 57)⟩,⟨⟨(R u1 Z389 1),Z3994,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u57 Z1253 57),Z2342,Z3382⟩,⟨⟨Z635,Z4063,Z635,Z635⟩,Z1545,Z2594,Z3596⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4147 u50 50),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,Z1866,Z2798,Z3792⟩⟩,⟨⟨⟨Z186,Z3942,Z186,Z186⟩,Z1125,(R Z2193 u44 44),(R (R Z3235 u31 31) u64 64)⟩,⟨⟨Z458,Z4012,Z458,Z458⟩,(R (R Z1393 u89 89) u123 123),Z2365,Z3433⟩,⟨⟨(R u7 Z707 7),Z4085,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1603,Z2655,Z3652⟩,⟨⟨Z899,Z4163,Z899,Z899⟩,Z1905,Z2830,Z3832⟩⟩,⟨⟨⟨(R u7 Z303 7),Z3959,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u71 Z1175 71),Z2256,(R u128 Z3303 128)⟩,⟨⟨Z500,Z4029,Z500,Z500⟩,(R u92 Z1438 92),Z2392,Z3491⟩,⟨⟨Z764,Z4112,Z764,Z764⟩,Z1749,Z2689,Z3703⟩,⟨Z952,(R u101 Z1941 101),Z2908,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3909,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1025,Z2056,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z340 7),Z3980,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1222,(R u101 Z2304 101),Z3327⟩,⟨⟨(R u92 Z578 92),Z4050,(R u92 Z578 92),(R u92 Z578 92)⟩,(R (R Z1499 u89 89) u125 125),(R (R Z2461 u44 44) u64 64),Z3568⟩,⟨⟨Z807,Z4135,Z807,Z807⟩,Z1834,Z2781,Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3930,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1083,Z2156,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z440,Z3998,Z440,Z440⟩,(R (R Z1312 u28 28) u58 58),Z2346,Z3388⟩,⟨⟨(R Z675 u30 30),Z4068,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1552,(R Z2616 u49 49),Z3616⟩,⟨⟨Z866,Z4151,Z866,Z866⟩,Z1870,Z2803,Z3816⟩⟩,⟨⟨⟨Z247,Z3946,Z247,Z247⟩,Z1129,(R (R Z2217 u105 105) u123 123),(R u128 Z3291 128)⟩,⟨⟨Z462,Z4016,Z462,Z462⟩,(R u92 Z1424 92),Z2370,Z3439⟩,⟨⟨(R u7 Z720 7),Z4093,(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z2665,Z3658⟩,⟨⟨Z908,Z4167,Z908,Z908⟩,(R u37 Z1911 37),Z2853,Z3841⟩⟩,⟨⟨⟨(R u7 Z311 7),Z3963,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1187,Z2261,(R u128 Z3307 128)⟩,⟨⟨Z514,Z4033,Z514,Z514⟩,(R u92 Z1442 92),Z2406,Z3505⟩,⟨⟨Z771,Z4116,Z771,Z771⟩,(R (R Z1761 u66 66) u97 97),(R u37 Z2703 37),Z3713⟩,⟨Z971,(R u37 (R u7 Z1974 7) 37),(R u57 Z2924 57),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3916,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1038,(R u57 Z2074 57),(R u128 (R u92 Z3096 92) 128)⟩,⟨⟨Z360,Z3984,Z360,Z360⟩,Z1234,Z2329,Z3335⟩,⟨⟨Z594,Z4055,Z594,Z594⟩,Z1532,(R u121 (R u113 Z2519 113) 121),Z3574⟩,⟨⟨(R u1 Z814 1),Z4139,(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z1843 u44 44),Z2788,Z3761⟩⟩,⟨⟨⟨Z156,Z3934,Z156,Z156⟩,(R Z1100 u30 30),(R (R Z2167 u105 105) u122 122),(R u128 Z3198 128)⟩,⟨⟨Z447,Z4002,Z447,Z447⟩,Z1341,Z2351,Z3397⟩,⟨⟨Z685,Z4072,Z685,Z685⟩,Z1583,Z2627,Z3620⟩,⟨⟨Z878,(R Z4155 u50 50),Z878,Z878⟩,(R u37 (R Z1888 u5 5) 37),Z2810,Z3824⟩⟩,⟨⟨⟨Z264,Z3951,Z264,Z264⟩,(R u7 Z1141 7),(R Z2221 u123 123),(R u128 Z3295 128)⟩,⟨⟨Z485,Z4020,Z485,Z485⟩,(R u92 Z1428 92),Z2374,Z3449⟩,⟨⟨(R u71 Z740 71),Z4103,(R u71 Z740 71),(R u71 Z740 71)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2675,Z3665⟩,⟨Z922,(R u101 Z1932 101),Z2860,Z3868⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3968,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1195,Z2265,(R u128 Z3313 128)⟩,⟨⟨(R Z540 u73 73),Z4038,(R Z540 u73 73),(R Z540 u73 73)⟩,(R (R Z1468 u30 30) u31 31),Z2420,Z3512⟩,⟨⟨Z775,(R Z4121 u50 50),Z775,Z775⟩,Z1787,(R u101 Z2729 101),Z3719⟩,⟨Z977,(R u101 (R u71 Z2000 71) 101),(R u57 Z3000 57),Z3896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3901,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z991 u28 28),Z2026,(R u57 Z3011 57)⟩,⟨⟨(R u71 Z330 71),Z3973,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1201,Z2276,Z3319⟩,⟨⟨Z557,Z4043,Z557,Z557⟩,(R Z1473 u31 31),Z2437,Z3524⟩,⟨⟨Z785,Z4127,Z785,Z785⟩,(R Z1814 u97 97),Z2755,Z3745⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3923,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1051,Z2124,(R u57 Z3112 57)⟩,⟨⟨(R u71 Z367 71),Z3991,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u57 Z1248 57),Z2339,Z3359⟩,⟨⟨(R Z621 u5 5),Z4060,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1538,(R u113 (R Z2537 u97 97) 113),Z3589⟩,⟨⟨(R u65 Z843 65),Z4144,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1851,Z2795,Z3787⟩⟩,⟨⟨⟨Z161,Z3939,Z161,Z161⟩,Z1122,Z2188,(R Z3232 u64 64)⟩,⟨⟨Z455,Z4009,Z455,Z455⟩,(R Z1365 u28 28),Z2359,Z3427⟩,⟨⟨Z701,Z4077,Z701,Z701⟩,Z1595,Z2652,Z3644⟩,⟨⟨Z894,Z4160,Z894,Z894⟩,(R u101 Z1896 101),Z2821,Z3829⟩⟩,⟨⟨⟨Z288,Z3956,Z288,Z288⟩,(R u71 Z1167 71),Z2253,(R u128 Z3300 128)⟩,⟨⟨Z494,Z4026,Z494,Z494⟩,(R u92 Z1435 92),Z2385,Z3481⟩,⟨⟨(R u71 Z751 71),Z4109,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1723,Z2685,Z3690⟩,⟨Z935,(R u101 Z1938 101),(R Z2883 u64 64),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3905,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z996 u28 28),Z2034,(R u57 Z3015 57)⟩,⟨⟨Z334,Z3977,Z334,Z334⟩,Z1210,(R u37 Z2291 37),Z3324⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4047,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R (R Z1496 u89 89) u125 125),(R (R Z2458 u44 44) u64 64),Z3563⟩,⟨⟨Z797,Z4132,Z797,Z797⟩,Z1828,Z2769,Z3753⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3927 u50 50),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1067,(R (R Z2141 u44 44) u58 58),(R u57 Z3123 57)⟩,⟨⟨(R u1 Z392 1),Z3995,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1288,Z2343,Z3384⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4064,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,Z1546,Z2604,Z3613⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4148,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,Z1867,Z2799,Z3794⟩⟩,⟨⟨⟨Z187,Z3943,Z187,Z187⟩,Z1126,(R Z2194 u44 44),(R (R Z3236 u31 31) u64 64)⟩,⟨⟨Z459,Z4013,Z459,Z459⟩,(R u92 Z1421 92),Z2366,Z3434⟩,⟨⟨(R u7 Z710 7),Z4087,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1604,Z2656,Z3653⟩,⟨⟨Z901,Z4164,Z901,Z901⟩,(R u37 Z1906 37),Z2837,Z3833⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3960,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1177,Z2257,(R u128 Z3304 128)⟩,⟨⟨Z503,Z4030,Z503,Z503⟩,(R u92 Z1439 92),Z2394,Z3500⟩,⟨⟨Z765,Z4113,Z765,Z765⟩,Z1750,Z2690,Z3707⟩,⟨Z954,(R u37 (R u7 Z1962 7) 37),(R u57 Z2919 57),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3910,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1028,Z2061,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u188 188)⟩,⟨⟨(R u7 Z341 7),Z3981,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1224,(R u101 Z2311 101),Z3328⟩,⟨⟨(R u92 Z586 92),Z4051,(R u92 Z586 92),(R u92 Z586 92)⟩,Z1528,(R u128 Z2475 128),Z3569⟩,⟨⟨Z809,Z4136,Z809,Z809⟩,(R Z1839 u44 44),Z2783,Z3758⟩⟩,⟨⟨⟨Z141,Z3931,Z141,Z141⟩,Z1095,(R (R Z2164 u105 105) u122 122),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z443,Z3999,Z443,Z443⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2347,Z3390⟩,⟨⟨(R Z678 u30 30),Z4069,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1580,(R Z2618 u49 49),Z3617⟩,⟨⟨Z869,Z4152,Z869,Z869⟩,(R u37 Z1875 37),Z2806,Z3820⟩⟩,⟨⟨⟨Z258,Z3948,Z258,Z258⟩,(R u7 Z1132 7),(R Z2218 u105 105),(R u128 Z3292 128)⟩,⟨⟨Z478,Z4017,Z478,Z478⟩,(R u92 Z1425 92),Z2371,Z3443⟩,⟨⟨(R u7 Z723 7),Z4095,(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z2666,Z3660⟩,⟨Z917,(R u37 Z1912 37),Z2855,Z3854⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3964,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1189,Z2262,(R u128 Z3308 128)⟩,⟨⟨Z515,Z4034,Z515,Z515⟩,(R u92 Z1445 92),Z2408,Z3508⟩,⟨⟨Z772,Z4118,Z772,Z772⟩,(R (R Z1763 u66 66) u97 97),(R u37 Z2710 37),Z3715⟩,⟨Z973,(R u101 (R u71 Z1988 71) 101),(R u57 Z2925 57),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3919,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1041,(R u57 Z2076 57),(R u128 (R u92 Z3097 92) 128)⟩,⟨⟨(R u71 Z361 71),Z3985,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u57 Z1239 57),Z2330,Z3337⟩,⟨⟨Z599,Z4056,Z599,Z599⟩,Z1533,(R u121 (R u113 Z2523 113) 121),Z3575⟩,⟨⟨(R u1 Z817 1),Z4140,(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z1844 u44 44),Z2790,Z3762⟩⟩,⟨⟨⟨Z157,Z3935,Z157,Z157⟩,(R Z1102 u30 30),(R (R Z2168 u105 105) u122 122),(R u128 Z3200 128)⟩,⟨⟨Z450,Z4003,Z450,Z450⟩,Z1355,Z2353,Z3412⟩,⟨⟨Z695,(R Z4073 u50 50),Z695,Z695⟩,Z1590,(R u113 Z2632 113),Z3632⟩,⟨⟨Z881,(R Z4156 u50 50),Z881,Z881⟩,(R u101 Z1889 101),Z2811,Z3825⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3952,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u7 Z1145 7),(R (R Z2222 u105 105) u123 123),(R u128 Z3296 128)⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z4022,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,(R u92 Z1429 92),Z2375,Z3451⟩,⟨⟨(R u71 Z742 71),Z4105,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u37 (R u1 Z1666 1) 37),Z2677,Z3666⟩,⟨Z924,(R u101 Z1933 101),Z2862,Z3873⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3969,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1196,Z2266,(R u128 Z3314 128)⟩,⟨⟨Z546,Z4039,Z546,Z546⟩,(R (R Z1469 u30 30) u31 31),Z2430,Z3515⟩,⟨⟨Z776,Z4122,Z776,Z776⟩,Z1788,(R u113 (R u101 Z2732 101) 113),Z3721⟩,⟨Z980,Z2011,(R u57 Z3001 57),Z3897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3902,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z992 u28 28),Z2028,(R u57 Z3012 57)⟩,⟨⟨(R u71 Z331 71),(R Z3974 u50 50),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1202,(R u37 Z2278 37),Z3321⟩,⟨⟨(R Z567 u28 28),(R Z4044 u50 50),(R Z567 u28 28),(R Z567 u28 28)⟩,Z1487,Z2439,Z3528⟩,⟨⟨Z787,Z4128,Z787,Z787⟩,(R Z1817 u97 97),Z2762,Z3746⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3924,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1054,Z2135,(R u57 Z3116 57)⟩,⟨⟨(R u71 Z368 71),Z3992,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u57 Z1250 57),Z2340,Z3375⟩,⟨⟨(R Z625 u5 5),Z4061,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1543,(R u113 Z2573 113),Z3591⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4145,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,Z1853,Z2796,Z3789⟩⟩,⟨⟨⟨Z164,Z3940,Z164,Z164⟩,Z1123,Z2189,(R (R Z3233 u31 31) u64 64)⟩,⟨⟨Z456,Z4010,Z456,Z456⟩,(R (R Z1366 u28 28) u31 31),Z2361,Z3428⟩,⟨⟨Z702,Z4078,Z702,Z702⟩,Z1597,Z2653,Z3645⟩,⟨⟨Z895,Z4161,Z895,Z895⟩,(R u101 Z1901 101),Z2824,Z3830⟩⟩,⟨⟨⟨Z293,Z3957,Z293,Z293⟩,(R u71 Z1171 71),Z2254,(R u128 Z3301 128)⟩,⟨⟨Z496,Z4027,Z496,Z496⟩,(R u92 Z1436 92),Z2388,Z3485⟩,⟨⟨Z758,Z4110,Z758,Z758⟩,Z1727,Z2687,Z3696⟩,⟨Z940,(R u101 Z1939 101),(R Z2884 u64 64),Z3878⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z3906,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z1019,Z2035,Z3052⟩,⟨⟨(R u7 Z338 7),Z3978,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1212,(R u37 Z2296 37),Z3325⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4048,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R Z1497 u125 125),(R Z2459 u64 64),Z3564⟩,⟨⟨Z798,Z4133,Z798,Z798⟩,Z1830,Z2773,Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3928 u50 50),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1072 u69 69),(R Z2142 u58 58),Z3158⟩,⟨⟨(R u1 Z395 1),Z3996,(R u1 Z395 1),(R u1 Z395 1)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2344,Z3385⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4065,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,Z1549,Z2613,Z3614⟩,⟨⟨Z864,Z4149,Z864,Z864⟩,Z1868,Z2800,Z3801⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3944,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1127,(R Z2195 u44 44),(R u128 Z3247 128)⟩,⟨⟨Z460,Z4014,Z460,Z460⟩,(R u92 Z1422 92),Z2368,Z3436⟩,⟨⟨(R u7 Z714 7),Z4089,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1606,Z2657,Z3654⟩,⟨⟨Z903,Z4165,Z903,Z903⟩,(R u37 Z1907 37),Z2843,Z3835⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3961,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1182,Z2258,(R u128 Z3305 128)⟩,⟨⟨Z509,Z4031,Z509,Z509⟩,(R u92 Z1440 92),Z2401,Z3501⟩,⟨⟨Z768,Z4114,Z768,Z768⟩,Z1752,Z2693,Z3708⟩,⟨Z966,(R u37 (R u7 Z1971 7) 37),(R u57 Z2921 57),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3913,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1030,(R u57 Z2067 57),(R (R (R (R Z3077 u28 28) u44 44) u64 64) u188 188)⟩,⟨⟨(R u7 Z342 7),Z3982,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1230,(R u101 Z2317 101),Z3331⟩,⟨⟨(R u92 Z588 92),Z4053,(R u92 Z588 92),(R u92 Z588 92)⟩,Z1529,Z2483,Z3570⟩,⟨⟨Z810,Z4137,Z810,Z810⟩,(R Z1840 u44 44),Z2784,Z3759⟩⟩,⟨⟨⟨Z153,Z3932,Z153,Z153⟩,(R Z1097 u30 30),(R Z2165 u105 105),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z444,Z4000,Z444,Z444⟩,(R u92 Z1326 92),Z2348,Z3393⟩,⟨⟨Z679,Z4070,Z679,Z679⟩,Z1581,Z2619,Z3618⟩,⟨⟨Z875,(R Z4153 u50 50),Z875,Z875⟩,(R u37 Z1883 37),Z2807,Z3822⟩⟩,⟨⟨⟨Z261,Z3949,Z261,Z261⟩,(R u7 Z1135 7),(R (R Z2219 u105 105) u123 123),(R u128 Z3293 128)⟩,⟨⟨Z479,Z4018,Z479,Z479⟩,(R u92 Z1426 92),Z2372,Z3445⟩,⟨⟨(R u71 Z733 71),Z4097,(R u71 Z733 71),(R u71 Z733 71)⟩,(R (R (R Z1630 u30 30) u31 31) u64 64),Z2667,Z3661⟩,⟨Z919,(R u37 Z1913 37),Z2856,Z3861⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3965,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1191,Z2263,(R u128 Z3309 128)⟩,⟨⟨Z519,Z4035,Z519,Z519⟩,(R u92 Z1446 92),Z2409,Z3509⟩,⟨⟨Z773,Z4119,Z773,Z773⟩,Z1765,(R u37 Z2716 37),Z3716⟩,⟨Z974,(R u101 (R u71 Z1997 71) 101),(R u57 Z2928 57),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3920,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1044 u5 5),(R u57 Z2080 57),(R u57 Z3106 57)⟩,⟨⟨(R u71 Z363 71),Z3987,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u57 Z1242 57),Z2332,Z3339⟩,⟨⟨Z602,Z4057,Z602,Z602⟩,Z1534,(R u121 (R u113 Z2525 113) 121),Z3577⟩,⟨⟨(R u1 Z823 1),(R Z4141 u50 50),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1845,Z2792,Z3763⟩⟩,⟨⟨⟨Z158,Z3936,Z158,Z158⟩,Z1108,(R Z2169 u122 122),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z452,Z4005,Z452,Z452⟩,(R (R Z1362 u28 28) u31 31),Z2354,Z3413⟩,⟨⟨Z697,Z4074,Z697,Z697⟩,Z1591,Z2639,Z3633⟩,⟨⟨(R Z887 u50 50),(R Z4157 u50 50),(R Z887 u50 50),(R Z887 u50 50)⟩,(R u101 Z1891 101),Z2813,Z3826⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3953,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u7 Z1148 7),Z2250,(R u128 Z3297 128)⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z4023,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,(R u92 Z1430 92),Z2379,Z3452⟩,⟨⟨(R u71 Z745 71),Z4106,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u37 (R u1 Z1672 1) 37),Z2680,Z3668⟩,⟨Z926,(R u101 Z1934 101),Z2866,Z3874⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3970,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1197,Z2268,(R u128 Z3315 128)⟩,⟨⟨Z547,Z4040,Z547,Z547⟩,(R (R Z1470 u30 30) u31 31),Z2432,Z3519⟩,⟨⟨Z777,Z4124,Z777,Z777⟩,Z1791,(R u101 Z2742 101),Z3722⟩,⟨Z982,Z2023,(R u57 Z3002 57),Z3898⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3903,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z994 u28 28),Z2029,(R u57 Z3013 57)⟩,⟨⟨(R u71 Z332 71),Z3975,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1205,(R u37 Z2285 37),Z3322⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4045,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R Z1494 u89 89),Z2444,Z3540⟩,⟨⟨Z788,Z4129,Z788,Z788⟩,Z1818,Z2767,Z3750⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3925,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1056,(R (R Z2138 u44 44) u58 58),(R u57 Z3117 57)⟩,⟨⟨Z386,(R Z3993 u50 50),Z386,Z386⟩,(R u57 Z1251 57),Z2341,Z3380⟩,⟨⟨Z628,Z4062,Z628,Z628⟩,Z1544,(R Z2593 u122 122),Z3593⟩,⟨⟨(R u65 Z849 65),Z4146,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1865,Z2797,Z3791⟩⟩,⟨⟨⟨Z185,Z3941,Z185,Z185⟩,Z1124,(R Z2191 u44 44),(R (R Z3234 u31 31) u64 64)⟩,⟨⟨Z457,(R Z4011 u50 50),Z457,Z457⟩,(R u92 Z1373 92),Z2362,Z3432⟩,⟨⟨Z704,Z4079,Z704,Z704⟩,Z1598,Z2654,Z3651⟩,⟨⟨Z897,Z4162,Z897,Z897⟩,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2829,Z3831⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3958,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u71 Z1174 71),Z2255,(R u128 Z3302 128)⟩,⟨⟨Z499,(R Z4028 u50 50),Z499,Z499⟩,(R u92 Z1437 92),Z2389,Z3488⟩,⟨⟨Z761,Z4111,Z761,Z761⟩,(R Z1735 u50 50),Z2688,Z3699⟩,⟨Z943,(R u101 Z1940 101),(R Z2885 u64 64),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3908,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1023,Z2048,(R (R (R (R Z3074 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z339 7),Z3979,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1220,Z2299,Z3326⟩,⟨⟨(R u92 Z575 92),Z4049,(R u92 Z575 92),(R u92 Z575 92)⟩,(R (R Z1498 u89 89) u125 125),(R (R Z2460 u44 44) u64 64),Z3566⟩,⟨⟨Z799,(R Z4134 u50 50),Z799,Z799⟩,Z1831,(R Z2776 u50 50),Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3929,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1076,(R (R Z2143 u44 44) u58 58),Z3166⟩,⟨⟨(R u1 Z398 1),Z3997,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2345,Z3386⟩,⟨⟨Z652,Z4067,Z652,Z652⟩,Z1550,(R Z2615 u49 49),Z3615⟩,⟨⟨Z865,Z4150,Z865,Z865⟩,Z1869,Z2802,Z3810⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3945,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1128,Z2205,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z461,Z4015,Z461,Z461⟩,(R u92 Z1423 92),Z2369,Z3437⟩,⟨⟨(R u7 Z716 7),(R Z4091 u50 50),(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R (R Z1627 u28 28) u30 30) u31 31),Z2664,Z3656⟩,⟨⟨Z905,Z4166,Z905,Z905⟩,(R u37 Z1910 37),Z2850,Z3837⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3962,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1184,Z2259,(R u128 Z3306 128)⟩,⟨⟨Z512,Z4032,Z512,Z512⟩,(R u92 Z1441 92),Z2404,Z3503⟩,⟨⟨Z770,Z4115,Z770,Z770⟩,Z1755,Z2700,Z3710⟩,⟨Z970,(R u37 (R u7 Z1973 7) 37),(R u57 Z2922 57),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3915,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1032,(R u57 Z2070 57),(R (R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z344 7),Z3983,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1233,(R (R Z2325 u105 105) u125 125),Z3333⟩,⟨⟨(R u92 Z589 92),Z4054,(R u92 Z589 92),(R u92 Z589 92)⟩,Z1531,(R u121 (R u113 Z2516 113) 121),Z3572⟩,⟨⟨Z811,Z4138,Z811,Z811⟩,(R Z1842 u44 44),Z2786,Z3760⟩⟩,⟨⟨⟨Z155,Z3933,Z155,Z155⟩,(R Z1098 u30 30),(R (R Z2166 u105 105) u122 122),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z446,Z4001,Z446,Z446⟩,(R (R Z1339 u89 89) u122 122),Z2349,Z3395⟩,⟨⟨Z682,Z4071,Z682,Z682⟩,Z1582,(R Z2620 u49 49),Z3619⟩,⟨⟨Z876,(R Z4154 u50 50),Z876,Z876⟩,(R u37 Z1885 37),Z2808,Z3823⟩⟩,⟨⟨⟨Z263,Z3950,Z263,Z263⟩,(R u7 Z1139 7),(R (R Z2220 u105 105) u123 123),(R u128 Z3294 128)⟩,⟨⟨Z482,Z4019,Z482,Z482⟩,(R u92 Z1427 92),Z2373,Z3446⟩,⟨⟨(R u71 Z739 71),Z4099,(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R (R Z1631 u28 28) u31 31) u64 64),(R Z2668 u50 50),Z3663⟩,⟨Z921,(R u37 Z1915 37),Z2859,Z3866⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3966,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1193,Z2264,(R u128 Z3312 128)⟩,⟨⟨Z529,Z4036,Z529,Z529⟩,Z1447,Z2414,Z3510⟩,⟨⟨Z774,(R Z4120 u50 50),Z774,Z774⟩,Z1773,(R Z2722 u49 49),Z3718⟩,⟨Z976,(R u101 (R u71 Z1999 71) 101),(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3921,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1046 u5 5),Z2086,(R u57 Z3110 57)⟩,⟨⟨(R u71 Z365 71),Z3988,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u57 Z1244 57),Z2333,Z3351⟩,⟨⟨Z605,Z4058,Z605,Z605⟩,Z1535,(R u121 (R u113 Z2529 113) 121),Z3578⟩,⟨⟨(R Z833 u49 49),Z4142,(R Z833 u49 49),(R Z833 u49 49)⟩,Z1846,Z2793,Z3764⟩⟩,⟨⟨⟨Z159,Z3937,Z159,Z159⟩,Z1109,Z2170,Z3211⟩,⟨⟨Z453,Z4006,Z453,Z453⟩,(R (R Z1363 u28 28) u31 31),Z2356,Z3424⟩,⟨⟨Z699,Z4075,Z699,Z699⟩,Z1592,(R Z2645 u123 123),Z3635⟩,⟨⟨Z891,Z4158,Z891,Z891⟩,(R u101 Z1892 101),Z2815,Z3827⟩⟩,⟨⟨⟨(R Z272 u5 5),(R Z3954 u50 50),(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z1151 u31 31),Z2251,(R u128 Z3298 128)⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z4024,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,(R u92 Z1433 92),Z2382,Z3469⟩,⟨⟨(R u71 Z746 71),Z4107,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u37 (R u1 Z1677 1) 37),Z2681,Z3670⟩,⟨Z928,(R u101 Z1936 101),(R Z2880 u64 64),Z3875⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3971,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1199,Z2269,Z3317⟩,⟨⟨Z548,Z4041,Z548,Z548⟩,(R (R Z1471 u30 30) u31 31),Z2433,Z3521⟩,⟨⟨Z778,Z4125,Z778,Z778⟩,Z1799,(R u113 (R u101 Z2745 101) 113),Z3724⟩,⟨Z986,Z2024,(R u57 Z3003 57),Z3899⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
