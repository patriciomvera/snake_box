import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2462515 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3539301) (lf 286739) (lf 286739)) (lf 58826892337187) (lf 53331750395977) (lf 1648386740300070958)) (node (node (lf 5436219409) (lf 138549740404776) (lf 5436219409) (lf 5436219409)) (lf 26941189365801) (lf 16846119067) (lf 68727732019293)) (node (node (lf 88521223397517) (lf 136354743648356) (lf 88521223397517) (lf 88521223397517)) (lf 94905178124557991190806554) (lf 9445746397716005191840) (lf 3178765)) (node (lf 55528357437477) (lf 125907571875973) (lf 57731139051561) (lf 3211583))) (node (node (node (lf 10000375941) (lf 3252619) (lf 10000375941) (lf 10000375941)) (lf 1053944579064430763) (lf 46734814781461) (lf 811059)) (node (node (lf 10109185075051814354963) (lf 109963242962996) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 864788446912512144) (lf 68725718556701) (lf 69827243663423)) (node (lf 4228112411) (lf 69823216705567) (lf 15772442787) (lf 3424537)) (node (lf 125905692598437) (lf 40136939708425) (lf 1117020815994978472) (lf 3342661))) (node (node (node (lf 110512261111941) (lf 3473789) (lf 110512261111941) (lf 110512261111941)) (lf 130303739125925) (lf 990910679573102740) (lf 206716307161192)) (node (node (lf 99516339626117) (lf 109964048269376) (lf 99516339626117) (lf 99516339626117)) (lf 169328347856916) (lf 139103322218653) (lf 141304359002305)) (node (lf 53330676293649) (lf 35738356162593) (lf 130307766132933) (lf 3391779)) (node (lf 11342766243) (lf 8560262138234951729288) (lf 16040943787) (lf 3244369))) (node (node (node (lf 918828891648401540) (lf 126454307012636) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449468971) (lf 1117015867454554312) (lf 8389615675)) (node (node (lf 32437539397651) (lf 139651399532616) (lf 32437539397651) (lf 32437539397651)) (lf 12416622761) (lf 140202833862875) (lf 3227907)) (node (lf 11208532131) (lf 1153027619828400288) (lf 131407277777095) (lf 3457325)) (node (lf 57727112224777) (lf 7315497029) (lf 139104127639725) (lf 3162463)))) (node (node (node (node (lf 872488965) (lf 3359083) (lf 872488965) (lf 872488965)) (lf 10994736874783114616866) (lf 123709085556937) (lf 139654017663206)) (node (node (lf 10805715081) (lf 105564659515436) (lf 10805715081) (lf 10805715081)) (lf 26941055115281) (lf 68725987057755) (lf 1711436586065690716)) (node (node (lf 88521223348365) (lf 136354877866086) (lf 88521223348365) (lf 88521223348365)) (lf 1126004372998078634) (lf 1859683) (lf 3162383)) (node (lf 29140078338053) (lf 125908377182341) (lf 128108608659657) (lf 3326271))) (node (node (node (lf 13221666949) (lf 3408249) (lf 13221666949) (lf 13221666949)) (lf 59926672416811) (lf 1531270608053633044) (lf 2056403)) (node (node (lf 5704425491) (lf 126455917625396) (lf 5704425491) (lf 5704425491)) (lf 3557187603) (lf 105181121517887267174711324) (lf 14093884496544902529118)) (node (lf 35736342749213) (lf 12953575611) (lf 59930162520101) (lf 3244315)) (node (lf 99517413499013) (lf 57729259970569) (lf 8255283307) (lf 3424585))) (node (node (node (lf 1155085) (lf 3383707) (lf 1155085) (lf 1155085)) (lf 130303739076749) (lf 1777863) (lf 141303956185273)) (node (node (lf 98966516703364) (lf 126456722931776) (lf 98966516703364) (lf 98966516703364)) (lf 101167217918116) (lf 139103053652125) (lf 141304224751841)) (node (lf 123708011454621) (lf 1441187619047604256) (lf 1062977070778040484) (lf 3309861)) (node (lf 11745419427) (lf 876635) (lf 1941613) (lf 3342675))) (node (node (node (lf 1433745) (lf 139648446742556) (lf 1433745) (lf 1433745)) (lf 91277957943850287122169894) (lf 8255152219) (lf 8255135803)) (node (node (lf 10404368998033204142098) (lf 1736788) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 16711622825) (lf 1843297) (lf 3293443)) (node (lf 11476983971) (lf 46734143692805) (lf 1044962122311188646) (lf 3178801)) (node (lf 10920940888539839889416) (lf 7315496973) (lf 139104127393965) (lf 3318163)))) (node (node (node (node (lf 2483134469) (lf 3211631) (lf 2483134469) (lf 2483134469)) (lf 96218878664867) (lf 1728595) (lf 1007735)) (node (node (lf 14027071633) (lf 125355869110316) (lf 14027071633) (lf 14027071633)) (lf 11215908654132681342992) (lf 68725718605853) (lf 139105067180253)) (node (node (lf 8117288054694580748428) (lf 2064508) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 9224227823600260169882) (lf 7181492323) (lf 3293455)) (node (lf 95119098552483) (lf 1026937276964839556) (lf 128108608430249) (lf 3440961))) (node (node (node (lf 2751537157) (lf 3506553) (lf 2751537157) (lf 2751537157)) (lf 11068262641749675245580) (lf 121510330785989) (lf 1728691)) (node (node (lf 3557007381) (lf 105565599039546) (lf 3557007381) (lf 3557007381)) (lf 12550840499) (lf 139103053766869) (lf 141304358756543)) (node (lf 2214830097) (lf 17114341567) (lf 13134568226422340206660) (lf 3391773)) (node (lf 6641602578041397330052) (lf 12101532530700077023240) (lf 7449960491) (lf 3195211))) (node (node (node (lf 9887797112474236461060) (lf 94568469331996) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1062946280693907596) (lf 16711885013) (lf 140754200363192)) (node (node (lf 153933775536136) (lf 139650862661696) (lf 153933775536136) (lf 153933775536136)) (lf 101167217803412) (lf 9298154428528259072156) (lf 1157564759124410592)) (node (lf 123158188531856) (lf 141300197744817) (lf 1892455) (lf 3326247)) (node (lf 1384489) (lf 1925339) (lf 68726792429645) (lf 3473749))) (node (node (node (lf 2214731789) (lf 105564391079976) (lf 2214731789) (lf 2214731789)) (lf 11745452199) (lf 14967087323) (lf 16980598971)) (node (node (lf 14631256219) (lf 125359358771296) (lf 14631256219) (lf 14631256219)) (lf 136902151184553) (lf 1585320401457348640) (lf 3449251)) (node (lf 1351717) (lf 11953868503918762827780) (lf 66527500755045) (lf 3375413)) (node (lf 8560118009301034123428) (lf 15906513101) (lf 1135037413930401964) (lf 3440993)))) (node (node (node (node (lf 4630814725) (lf 3342703) (lf 4630814725) (lf 4630814725)) (lf 129205167038635) (lf 1745107) (lf 1007715)) (node (node (lf 3422724115) (lf 138550008840236) (lf 3422724115) (lf 3422724115)) (lf 106114751766697) (lf 68725987057741) (lf 140754468946140)) (node (node (lf 990879889489035404) (lf 139654889193596) (lf 990879889489035404) (lf 990879889489035404)) (lf 69823350956091) (lf 15772459235) (lf 3358995)) (node (lf 125905692565667) (lf 15503794375) (lf 136904835670185) (lf 3547567))) (node (node (node (lf 40134926016521) (lf 3375485) (lf 40134926016521) (lf 40134926016521)) (lf 11068532857727317475340) (lf 990910679573217476) (lf 8523800679)) (node (node (lf 5704687637) (lf 125356808634426) (lf 5704687637) (lf 5704687637)) (lf 12550824099) (lf 139103322218709) (lf 1153061708313116862)) (node (lf 53330676293661) (lf 140200551866543) (lf 13134568226422339960868) (lf 3178785)) (node (lf 56628003282983) (lf 119310502109321) (lf 16846266603) (lf 3342667))) (node (node (node (lf 95118293082253) (lf 109961632350236) (lf 95118293082253) (lf 95118293082253)) (lf 3288719399) (lf 123709622493385) (lf 2056315)) (node (node (lf 18790744072) (lf 126457259802696) (lf 18790744072) (lf 18790744072)) (lf 1466535) (lf 69825498701855) (lf 1157563659344150720)) (node (lf 3422855203) (lf 1153027620231119024) (lf 108203214755541699262988326) (lf 3195179)) (node (lf 57727649128487) (lf 6241787981) (lf 13429720636300764741676) (lf 3490139))) (node (node (node (lf 3288473609) (lf 125355600674856) (lf 3288473609) (lf 3288473609)) (lf 16040452263) (lf 14967070931) (lf 16846250171)) (node (node (lf 10478164982626875818004) (lf 138553498501216) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 11585104751532957909034) (lf 141302345474257) (lf 3383707)) (node (lf 29140078338083) (lf 125907840344261) (lf 66527500754985) (lf 3506485)) (node (lf 8560118009301034107016) (lf 15906611405) (lf 69826438324271) (lf 3391845))))) (node (node (node (node (node (lf 141839281831940) (lf 3359079) (lf 141839281831940) (lf 141839281831940)) (lf 58827831877675) (lf 53331750363153) (lf 140203773485287)) (node (node (lf 82209907429036952849055752) (lf 139649252048936) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 35737416622125) (lf 9224371956933029675162) (lf 1711436586065690716)) (node (node (lf 121506840682651) (lf 138553766936676) (lf 121506840682651) (lf 121506840682651)) (lf 105015911211163) (lf 9445746397716005126304) (lf 3195149)) (node (lf 29139809902597) (lf 125908377247941) (lf 66527500509225) (lf 3244351))) (node (node (node (lf 11074117765) (lf 3277175) (lf 11074117765) (lf 11074117765)) (lf 1053944579064422562) (lf 51132995510293) (lf 679987)) (node (node (lf 1220629) (lf 116560312827956) (lf 1220629) (lf 1220629)) (lf 1466419) (lf 68725718491165) (lf 69826975227999)) (node (lf 6375596059) (lf 11732417495893935505438) (lf 1053968771944571042) (lf 3490073)) (node (lf 99517145063557) (lf 44535120453641) (lf 1925227) (lf 3211591))) (node (node (node (lf 110512261177481) (lf 3506557) (lf 110512261177481) (lf 110512261177481)) (lf 130303739125901) (lf 14967054547) (lf 25233924214)) (node (node (lf 117108525670533) (lf 116561118134336) (lf 117108525670533) (lf 117108525670533)) (lf 1387137825643986964) (lf 139103053717709) (lf 141304358969569)) (node (lf 87046201075363972919820304) (lf 1441187619047604256) (lf 130307766132901) (lf 3424547)) (node (lf 127004935774371) (lf 8560262142083443753096) (lf 15772442795) (lf 3342673))) (node (node (node (lf 253969) (lf 1277980) (lf 253969) (lf 253969)) (lf 4228243495) (lf 1794139) (lf 8523833451)) (node (node (lf 50031738724379) (lf 123159530176596) (lf 50031738724379) (lf 50031738724379)) (lf 16711622837) (lf 17114603743) (lf 3252619)) (node (lf 11476967587) (lf 1613893) (lf 131407143526567) (lf 3522861)) (node (lf 57727649128457) (lf 5167947789) (lf 139104127590605) (lf 3211615)))) (node (node (node (node (lf 1409359877) (lf 3244397) (lf 1409359877) (lf 1409359877)) (lf 10994736881380318609451) (lf 123709085556881) (lf 131407344877742)) (node (node (lf 11879456905) (lf 109962706092076) (lf 11879456905) (lf 11879456905)) (lf 35737416605713) (lf 53332555816989) (lf 208915598770268)) (node (node (lf 121506840682637) (lf 138553901154406) (lf 121506840682637) (lf 121506840682637)) (lf 1126004372998078618) (lf 6913040483) (lf 3211535)) (node (lf 55528894341157) (lf 1026937276964864197) (lf 128108608659625) (lf 3350935))) (node (node (node (lf 13221798021) (lf 3424633) (lf 13221798021) (lf 13221798021)) (lf 59926403964965) (lf 12544200348022960848916) (lf 2056371)) (node (node (lf 29139004465171) (lf 1474612) (lf 29139004465171) (lf 29139004465171)) (lf 3959840803) (lf 123709890978005) (lf 14093884496544902529086)) (node (lf 4362346527) (lf 106115691405487) (lf 59930430971973) (lf 3277083)) (node (lf 125906229502117) (lf 57729796874249) (lf 7315742763) (lf 3457353))) (node (node (node (lf 24740957921293) (lf 3408255) (lf 24740957921293) (lf 24740957921293)) (lf 792728653582860428) (lf 122060287918278) (lf 141303956054201)) (node (node (lf 116558702747780) (lf 1572928) (lf 116558702747780) (lf 116558702747780)) (lf 101167217918100) (lf 9298167940976811344076) (lf 141304224751809)) (node (lf 123708011454609) (lf 1441187619047604256) (lf 1044961022799544484) (lf 3211559)) (node (lf 15503515811) (lf 181426532859980) (lf 68726792478821) (lf 3375445))) (node (node (node (lf 1425552) (lf 94569274638376) (lf 1425552) (lf 1425552)) (lf 11879702695) (lf 6241869851) (lf 17114833147)) (node (node (lf 10404369013426501148690) (lf 136353669906516) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106115288703145) (lf 53332690051153) (lf 3326211)) (node (lf 15235080355) (lf 55530236715013) (lf 1071984270166769830) (lf 3211569)) (node (lf 10920940892388331929608) (lf 100344827939109294114897932) (lf 1135037413930598604) (lf 3342687)))) (node (node (node (node (lf 4630618117) (lf 3244399) (lf 4630618117) (lf 4630618117)) (lf 102816082665643) (lf 6107603027) (lf 974947)) (node (node (lf 14027202705) (lf 126455380754476) (lf 14027202705) (lf 14027202705)) (lf 97318524526761) (lf 53332555767885) (lf 141304224653533)) (node (node (lf 990879889489084564) (lf 2080894) (lf 990879889489084564) (lf 990879889489084564)) (lf 1564735) (lf 6913024035) (lf 3326223)) (node (lf 99517145063587) (lf 1630279) (lf 136904835899593) (lf 3473729))) (node (node (node (lf 4899020805) (lf 3539321) (lf 4899020805) (lf 4899020805)) (lf 11068532859376786292772) (lf 121510330785941) (lf 137454121795762)) (node (node (lf 5704491029) (lf 109963645616186) (lf 5704491029) (lf 5704491029)) (lf 12148170915) (lf 121510733455517) (lf 1153061709118554334)) (node (lf 4362346525) (lf 140200686117039) (lf 13134568226422340206628) (lf 3440925)) (node (lf 1368103) (lf 12101532530700077006856) (lf 109412288176133265261609002) (lf 3244363))) (node (node (node (lf 9887797121270329483268) (lf 98966515908636) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1062944631225090188) (lf 15101272265) (lf 140754200232120)) (node (node (lf 153933775536136) (lf 116561655005256) (lf 153933775536136) (lf 153933775536136)) (lf 12819308711) (lf 1826911) (lf 1157564759124410560)) (node (lf 1335331) (lf 141300197744801) (lf 61029808136231) (lf 3424553)) (node (lf 26940786663461) (lf 15705260236) (lf 68726792429613) (lf 3490133))) (node (node (node (lf 3288473613) (lf 109962437656616) (lf 3288473613) (lf 3288473613)) (lf 12819226795) (lf 14832853203) (lf 17114816747)) (node (node (lf 1286173) (lf 126458870415456) (lf 1286173) (lf 1286173)) (lf 1116998273120764072) (lf 1585320401457250336) (lf 3482023)) (node (lf 24741763391523) (lf 11953940561512800755716) (lf 57731273498697) (lf 3391797)) (node (lf 8560081976655523119240) (lf 14832738501) (lf 1135037413527748780) (lf 3490145)))) (node (node (node (node (lf 10000343173) (lf 3482023) (lf 10000343173) (lf 10000343173)) (lf 102816082649251) (lf 14698586323) (lf 1007699)) (node (node (lf 5570207763) (lf 139649520484396) (lf 5570207763) (lf 5570207763)) (lf 97318390276241) (lf 53332555702301) (lf 139105000063196)) (node (lf 2214846491) (lf 69823350956079) (lf 15369789603) (lf 3391763)) (node (lf 125906229436579) (lf 15436677319) (lf 1117020816129425608) (lf 3178821))) (node (node (node (lf 4899282953) (lf 3391869) (lf 4899282953) (lf 4899282953)) (lf 11068532859376786243596) (lf 990910679573217428) (lf 1684415537923154022)) (node (node (lf 29139004465157) (lf 126456320278586) (lf 29139004465157) (lf 29139004465157)) (lf 1482805) (lf 123709890928797) (lf 1148555359906676926)) (node (lf 4362346513) (lf 17114325167) (lf 128108474425541) (lf 3211553)) (node (lf 1324083581899038754) (lf 128107668906121) (lf 15906726059) (lf 3457357))) (node (node (node (lf 112710479126669) (lf 116558702215196) (lf 112710479126669) (lf 112710479126669)) (lf 4228259887) (lf 136904298930389) (lf 8523849851)) (node (node (lf 153933775536136) (lf 1638472) (lf 153933775536136) (lf 153933775536136)) (lf 1564839) (lf 1576312652513886238) (lf 3162371)) (node (lf 2886000675) (lf 1153027620231119008) (lf 108203214782563847118569510) (lf 3244331)) (node (lf 57727112241161) (lf 7315529805) (lf 13429788191944845393964) (lf 3195229))) (node (node (node (lf 5435957257) (lf 126455112319016) (lf 5435957257) (lf 5435957257)) (lf 16040583343) (lf 16846151899) (lf 16846119099)) (node (node (lf 10478164982626875817996) (lf 139653010145376) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 11585104751532957909018) (lf 141302345441441) (lf 3178761)) (node (lf 55528357404707) (lf 112713432342661) (lf 57731273269289) (lf 3522869)) (node (lf 1400875) (lf 14832738445) (lf 69826438291503) (lf 3424613))))) (node (node (node (node (node (lf 1335429) (lf 3408231) (lf 1335429) (lf 1335429)) (lf 32438747488291) (lf 1513254010118275088) (lf 140203773485231)) (node (node (lf 10805715085) (lf 98967589650476) (lf 10805715085) (lf 10805715085)) (lf 35737416622121) (lf 1810525) (lf 208915598884972)) (node (node (lf 86322065875085) (lf 139653278580836) (lf 86322065875085) (lf 86322065875085)) (lf 138001528610971) (lf 9445746397715736690848) (lf 3244301)) (node (lf 55528894308389) (lf 117111747289221) (lf 13282128667113555558440) (lf 3277119))) (node (node (node (lf 13221601413) (lf 3309943) (lf 13221601413) (lf 13221601413)) (lf 1417261) (lf 1531274456545771588) (lf 13651140118577370775602)) (node (node (lf 1946329107) (lf 123157382692916) (lf 1946329107) (lf 1946329107)) (lf 3959857203) (lf 105180088500219139439820828) (lf 69826975096895)) (node (lf 6375858207) (lf 11732696719620923834398) (lf 1876069) (lf 3522841)) (node (lf 125906229469349) (lf 57729796874309) (lf 7449976939) (lf 3227975))) (node (node (node (lf 92368641532036) (lf 3539325) (lf 92368641532036) (lf 92368641532036)) (lf 97318390243469) (lf 1777875) (lf 206716307161192)) (node (node (lf 117110136348821) (lf 123158187999296) (lf 117110136348821) (lf 117110136348821)) (lf 1387137825643986964) (lf 121510330736797) (lf 141304358969537)) (node (lf 106113677893777) (lf 175926223028272) (lf 130307497435301) (lf 3457315)) (node (lf 11745435815) (lf 745549) (lf 16846250155) (lf 3227987))) (node (node (node (lf 385041) (lf 136349911810076) (lf 385041) (lf 385041)) (lf 7449468967) (lf 6376104027) (lf 8523833435)) (node (node (lf 50031738740763) (lf 125358553464916) (lf 50031738740763) (lf 50031738740763)) (lf 12953526441) (lf 17114587355) (lf 3260675)) (node (lf 12013838499) (lf 55530505183301) (lf 1071984270166999238) (lf 3359023)) (node (lf 10920688686960707141640) (lf 7315628109) (lf 139104127590573) (lf 3244383)))) (node (node (node (node (lf 2483101701) (lf 3309933) (lf 2483101701) (lf 2483101701)) (lf 10994736881380184383522) (lf 123709085524113) (lf 139654017663150)) (node (node (lf 14026940553) (lf 116559775957036) (lf 14026940553) (lf 14026940553)) (lf 35737416572945) (lf 68725718605909) (lf 141304224768237)) (node (node (lf 121506572181645) (lf 139653412798566) (lf 121506572181645) (lf 121506572181645)) (lf 1126004372998013082) (lf 7181475939) (lf 3244303)) (node (lf 55528894275589) (lf 954875284611965060) (lf 136904835915977) (lf 3375425))) (node (node (node (lf 7231862348606289805445) (lf 3449251) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 26941055082509) (lf 1531274456545656852) (lf 1859795)) (node (node (lf 46732801122323) (lf 136351522422836) (lf 46732801122323) (lf 46732801122323)) (lf 3959840787) (lf 139103322218715) (lf 14093884496544902398014)) (node (lf 6509830175) (lf 140200686117051) (lf 59930430971941) (lf 3326235)) (node (lf 125905692565637) (lf 99135754491495030974873608) (lf 7449960547) (lf 3490121))) (node (node (node (lf 24740957888517) (lf 3539327) (lf 24740957888517) (lf 24740957888517)) (lf 1062946280693907620) (lf 15101272277) (lf 136904835801273)) (node (node (lf 116560313360516) (lf 136352327729216) (lf 116560313360516) (lf 116560313360516)) (lf 828761849185206420) (lf 8265136760400524181660) (lf 141304224555201)) (node (lf 105563922071696) (lf 175926222913568) (lf 1062975421309026468) (lf 3227943)) (node (lf 15503581351) (lf 1794253) (lf 59930565189677) (lf 3391829))) (node (node (node (lf 1187857) (lf 98967321215016) (lf 1187857) (lf 1187857)) (lf 12819243183) (lf 6376087579) (lf 16980599019)) (node (node (lf 120409073885339) (lf 138552693194836) (lf 120409073885339) (lf 120409073885339)) (lf 136902151184565) (lf 53332690051105) (lf 3350935)) (node (lf 15235113123) (lf 55531042086981) (lf 1071983720075411622) (lf 3244337)) (node (lf 10920940892388331913224) (lf 14027432133) (lf 1135037413930598572) (lf 3375457)))) (node (node (node (node (lf 2483200005) (lf 3285391) (lf 2483200005) (lf 2483200005)) (lf 102815948431523) (lf 5704933395) (lf 974931)) (node (node (lf 7674638256168252833928) (lf 1409068) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751783085) (lf 68725987057749) (lf 1153060609606910172)) (node (node (lf 990879889489084556) (lf 138555109113976) (lf 990879889489084556) (lf 990879889489084556)) (lf 35738356244527) (lf 7181459491) (lf 3457297)) (node (lf 125905424130211) (lf 21878079559) (lf 136904835899561) (lf 3506497))) (node (node (node (lf 2751602697) (lf 3187075) (lf 2751602697) (lf 2751602697)) (lf 90673421184014633310388236) (lf 121510599237829) (lf 8523817079)) (node (node (lf 3556941829) (lf 116560715481146) (lf 3556941829) (lf 3556941829)) (lf 1532083) (lf 139103053766813) (lf 1153061709118554302)) (node (lf 6509830173) (lf 12819325103) (lf 13134550210374361710628) (lf 3490077)) (node (lf 25841275035683) (lf 128107132035271) (lf 16040960235) (lf 3260747))) (node (node (node (lf 9887797121271134789636) (lf 102265050841116) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1062946280693858444) (lf 16711950553) (lf 136904768684216)) (node (node (lf 18790744084) (lf 123158724870216) (lf 18790744084) (lf 18790744084)) (lf 1564857) (lf 69825498701915) (lf 1157564759124213952)) (node (lf 2617548835) (lf 141300197695649) (lf 108203214782563847118798918) (lf 3457321)) (node (lf 22542605918217) (lf 1679437) (lf 59930162339885) (lf 3539285))) (node (node (node (lf 5435957261) (lf 116559507521576) (lf 5435957261) (lf 5435957261)) (lf 16040452267) (lf 16846135515) (lf 17114816731)) (node (node (lf 10477894764999764770828) (lf 1835104) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 1531963) (lf 1585320401323032608) (lf 3514795)) (node (lf 29139809902627) (lf 11953940565911115702276) (lf 57731273498665) (lf 3424565)) (node (lf 8560118005452542083208) (lf 15906480325) (lf 1957999) (lf 3514795)))) (node (node (node (node (lf 11074084997) (lf 3359091) (lf 11074084997) (lf 11074084997)) (lf 129205167022243) (lf 1794259) (lf 1007667)) (node (node (lf 3422773267) (lf 102266661453876) (lf 3422773267) (lf 3422773267)) (lf 106114751766673) (lf 68725987057693) (lf 140754468831452)) (node (lf 4228128799) (lf 69823350956063) (lf 15772475619) (lf 3375385)) (node (lf 99517413531813) (lf 1646665) (lf 1049465172316979368) (lf 3195205))) (node (node (node (lf 9740205152083120300036) (lf 3416479) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 130304007577771) (lf 972894631594852500) (lf 2039929)) (node (node (lf 46732801187861) (lf 1523770) (lf 46732801187861) (lf 46732801187861)) (lf 29140480991253) (lf 139103322218701) (lf 141304359002361)) (node (lf 6509830161) (lf 1144019871287689390) (lf 130307497681093) (lf 3326241)) (node (lf 1324114368627277863) (lf 8560262142083443769540) (lf 16040943843) (lf 3178833))) (node (node (node (lf 95118293049477) (lf 123155772080156) (lf 95118293049477) (lf 95118293049477)) (lf 7449485359) (lf 136903762026697) (lf 8389615723)) (node (node (lf 1269787) (lf 136352864600136) (lf 1269787) (lf 1269787)) (lf 104465954128038) (lf 1576329145188302878) (lf 3187075)) (node (lf 3422871587) (lf 1153027620231053472) (lf 131407277777123) (lf 3309867)) (node (lf 26940786647049) (lf 5436448781) (lf 139104127639781) (lf 3244381))) (node (node (node (lf 3288604689) (lf 1376296) (lf 3288604689) (lf 3288604689)) (lf 8781505959783715651750) (lf 14967070875) (lf 9372081034554964132026)) (node (node (lf 10478164982626875768844) (lf 126459138850916) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 11585104751532957843482) (lf 9445746397716005191888) (lf 3227913)) (node (lf 55528894275619) (lf 125908377215173) (lf 66527500738633) (lf 3359035)) (node (lf 32438747504683) (lf 15906480269) (lf 1648378493627318318) (lf 3457381))))) (node (node (node (node (node (lf 1327236) (lf 3309929) (lf 1327236) (lf 1327236)) (lf 58827831861283) (lf 1513262256791060496) (lf 140203773452463)) (node (node (lf 11879456909) (lf 102266124582956) (lf 11879456909) (lf 11879456909)) (lf 35737416605737) (lf 53332555817045) (lf 208915598884956)) (node (node (lf 121506572230805) (lf 1884262) (lf 121506572230805) (lf 121506572230805)) (lf 855786745484361882) (lf 9445746396616225063072) (lf 3326221)) (node (lf 55528088969221) (lf 125907840311429) (lf 136904835916005) (lf 3309887))) (node (node (node (lf 11074183301) (lf 3375481) (lf 11074183301) (lf 11074183301)) (lf 26941055131661) (lf 1531274456545771540) (lf 2056419)) (node (node (lf 3556941843) (lf 125356405981236) (lf 3556941843) (lf 3556941843)) (lf 3557187619) (lf 105181121531399715726917660) (lf 69826438225983)) (node (lf 1318945) (lf 11732696719070832476190) (lf 59930162520133) (lf 3195163)) (node (lf 125905424130181) (lf 44535120437257) (lf 7315742819) (lf 3342663))) (node (node (node (lf 109960827576452) (lf 3359103) (lf 109960827576452) (lf 109960827576452)) (lf 130304007577765) (lf 1827033) (lf 25233924200)) (node (node (lf 117110136283269) (lf 125357211287616) (lf 117110136283269) (lf 117110136283269)) (lf 169328347742228) (lf 139103053717661) (lf 141304358772929)) (node (lf 123705863938193) (lf 175926223028256) (lf 1062977070778040516) (lf 3178789)) (node (lf 15503532199) (lf 876621) (lf 9224444023324234498218) (lf 3277139))) (node (node (node (lf 148437157003280) (lf 138548935098396) (lf 148437157003280) (lf 148437157003280)) (lf 7449600047) (lf 6241869907) (lf 8523833403)) (node (node (lf 10404224882845128286226) (lf 126458065109076) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 16711688377) (lf 139653010940122) (lf 3285391)) (node (lf 15235063971) (lf 55531042054213) (lf 1071984270166999206) (lf 3457327)) (node (lf 10920940892388331929636) (lf 6241755149) (lf 130307497500845) (lf 3277151)))) (node (node (node (node (lf 4630585349) (lf 3342701) (lf 4630585349) (lf 4630585349)) (lf 10994736881380318601250) (lf 123159329734800) (lf 139654017630382)) (node (node (lf 11879587985) (lf 123156845821996) (lf 11879587985) (lf 11879587985)) (lf 11215841098488869093392) (lf 51133398294557) (lf 141304224768221)) (node (node (lf 720662262378037388) (lf 2031736) (lf 720662262378037388) (lf 720662262378037388)) (lf 1126002723126591642) (lf 6778806307) (lf 3260687)) (node (lf 88255274378863047984037892) (lf 1026932878649892996) (lf 136904835915945) (lf 3408193))) (node (node (node (lf 1122313) (lf 3473785) (lf 1122313) (lf 1122313)) (lf 59926672416805) (lf 119311307530437) (lf 1859763)) (node (node (lf 1946329093) (lf 138550545711156) (lf 1946329093) (lf 1946329093)) (lf 1482931) (lf 123709890977949) (lf 141304358887615)) (node (lf 53330676293663) (lf 12953575599) (lf 59930162274341) (lf 3375389)) (node (lf 125906229436549) (lf 12101532526851584983048) (lf 8255299691) (lf 3162443))) (node (node (node (lf 42334217805837) (lf 92369446043676) (lf 42334217805837) (lf 42334217805837)) (lf 8707655931444491223180) (lf 14564368585) (lf 140754200363224)) (node (node (lf 2214764553) (lf 138551351017536) (lf 2214764553) (lf 2214764553)) (lf 99517749035156) (lf 9298167940976811278492) (lf 141303956119745)) (node (lf 123158188531868) (lf 141300197744825) (lf 1062977070777794724) (lf 3309863)) (node (lf 1035923583082487970) (lf 1925325) (lf 68726792478765) (lf 3424597))) (node (node (node (lf 1140957193) (lf 102265856147496) (lf 1140957193) (lf 1140957193)) (lf 16040468655) (lf 104576584825608357357961242) (lf 16980599003)) (node (node (lf 14631010459) (lf 139652204838996) (lf 14631010459) (lf 14631010459)) (lf 136901614280873) (lf 1585320401457348688) (lf 3416479)) (node (lf 8338730055520019054755) (lf 55531042021381) (lf 1908841) (lf 3309873)) (node (lf 6789194545579406164104) (lf 14832771277) (lf 1067481769849749676) (lf 3408225)))) (node (node (node (node (lf 4630683653) (lf 3309935) (lf 4630683653) (lf 4630683653)) (lf 129204227498147) (lf 1522266157712302098) (lf 974899)) (node (node (lf 1812111379) (lf 136350985551916) (lf 1812111379) (lf 1812111379)) (lf 106114751783081) (lf 53332555767837) (lf 140754468946156)) (node (node (lf 990878240020267148) (lf 139654620758136) (lf 990878240020267148) (lf 990878240020267148)) (lf 35738356244511) (lf 15504023779) (lf 3490065)) (node (lf 99517413499043) (lf 21878325319) (lf 128108474212521) (lf 3522881))) (node (node (node (lf 4899086345) (lf 3219847) (lf 4899086345) (lf 4899086345)) (lf 11068532859376786292748) (lf 121510330671253) (lf 8121147495)) (node (node (lf 5704425477) (lf 123157785346106) (lf 5704425477) (lf 5704425477)) (lf 1466531) (lf 123709890928845) (lf 1153061709118423230)) (node (lf 35736342732817) (lf 17114325179) (lf 13134568224772871192612) (lf 3522845)) (node (lf 56627600613411) (lf 128106595147913) (lf 15906726115) (lf 3293515))) (node (node (node (lf 95117487743109) (lf 105563585773596) (lf 95117487743109) (lf 95117487743109)) (lf 3288719403) (lf 16711885001) (lf 1153058409375531192)) (node (node (lf 18790645768) (lf 125357748158536) (lf 18790645768) (lf 18790645768)) (lf 1515687) (lf 53332690034719) (lf 1157564758855778496)) (node (lf 2885984291) (lf 869299194036617376) (lf 108203214782563847118798886) (lf 3522857)) (node (lf 26940786663433) (lf 5436448837) (lf 68726792233005) (lf 3359067))) (node (node (node (lf 2214731785) (lf 123156577386536) (lf 2214731785) (lf 2214731785)) (lf 12819226791) (lf 14832853147) (lf 17114816699)) (node (node (lf 85837127537679366701088780) (lf 136354475212896) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 67624193450011) (lf 141302345490653) (lf 3547567)) (node (lf 55528088969251) (lf 117111747322053) (lf 66527500755017) (lf 3473717)) (node (lf 8560118009301034123400) (lf 13758931085) (lf 69826438324327) (lf 3539297)))) (node (node (node (node (lf 13221568645) (lf 3391859) (lf 13221568645) (lf 13221568645)) (lf 1053937981860438178) (lf 1744981) (lf 811091)) (node (node (lf 5570256915) (lf 105565196386356) (lf 5570256915) (lf 5570256915)) (lf 106114751733905) (lf 68725718556749) (lf 2089087)) (node (lf 6375612447) (lf 69823216705583) (lf 15504007331) (lf 3408153)) (node (lf 95119098552453) (lf 44535120453701) (lf 1117020816129196200) (lf 3227973))) (node (node (node (lf 92918464454789) (lf 3441021) (lf 92918464454789) (lf 92918464454789)) (lf 95119232770189) (lf 990909030104334484) (lf 206716307161192)) (node (node (lf 46732801122309) (lf 138550948364346) (lf 46732801122309) (lf 46732801122309)) (lf 169328347856932) (lf 123709890863261) (lf 141304359002337)) (node (lf 6510092321) (lf 1581121) (lf 130307497681061) (lf 3359011)) (node (lf 1324114368627269666) (lf 7969930299079227113608) (lf 16846282987) (lf 3211601))) (node (node (node (lf 112711552966797) (lf 125354795368476) (lf 112711552966797) (lf 112711552966797)) (lf 4228243499) (lf 136904298930377) (lf 8389615707)) (node (node (lf 32437673631771) (lf 138551887888456) (lf 32437673631771) (lf 32437673631771)) (lf 12953526453) (lf 15101321435) (lf 3195139)) (node (lf 87650737709102135901454371) (lf 9445602264933327044768) (lf 128108608643271) (lf 3391789)) (node (lf 57727649128485) (lf 6241755205) (lf 130307900350637) (lf 3277149))) (node (node (node (lf 5436088337) (lf 136350717116456) (lf 5436088337) (lf 5436088337)) (lf 1450033) (lf 14698569883) (lf 2072701)) (node (node (lf 88521223397525) (lf 1867876) (lf 88521223397525) (lf 88521223397525)) (lf 11585104749883086422042) (lf 8302034753247350751392) (lf 3326217)) (node (lf 29140078370853) (lf 117111478853765) (lf 66527500738601) (lf 3440955)) (node (lf 32438613270563) (lf 8707854109071898083468) (lf 1648386740300103726) (lf 3506533))))))
set_option maxRecDepth 524288 in
private def p2462515 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ece3d983ca963704cc1a346ef8dde2c664148646962f15bc3234aeb85c20b223fcc7f90dde20a458b87d10de61ff45758534962f10a430a863e8ff31f343fc8b06962b26343e64b138a1614c2588c1b303cd2c3e05c8b0d827e0352585c0f1022d2c2624b8afe960f14d430f8428960b115c3274b03826a0352580c45511f52bfe1b3842c95fb1654174865095f704fc5774af9826a2bba57bc4550c9d2bd622f8af38b26193a578c13315df00ec06d4aed8d961a72575c6130c892ba6323892712812b9e31b890c95cb0a94571c0b905812b862c5854895bf02e42144ab5956a190a56ec05b02292b6e12980dd03f60bfa56cc66b12252b5e0e082dc95ab2ad43234ad3870615323dac7df0dcf0f2c37387b495a3017c12a4acf8c520ddc2278438959b00ec3238acb958a035a564c647158f0354562c83115871fd43914ac185ba0c4c55fc0d506870d0c55ec9490e412aee1528978950f145c2c58a8695732a340d381f50a92152c1fa801f071927c60d389f0956f145c1cc85890ad12ad649382c0956714cc30c86849333187430b899895630c24183867b01dd2abe09f89b50d092ab649382be952b12c454a4aab81720b1a554c2b506520c2a553c47701dd2a9615882c89547019c19387858e1e20543c24aa192561a1254fc1a703e92a76047806a953706b454cc199000d2a463148a90952f0e0c21c4a95883610fa549c51706fa16242a54a91887219b43378a8f87060f4a546c1a70712152a545c6350c852a2626f841d08952a1e0ca8548908f211c4248770950b18d432047af811e09bc03546dd8dba1ebc1e54a838a1614ca540c30b08fa1aea53fc65b0d0929f6416883e94f716d4306827b04ea0c2253cc47d09cd29de05c82c10c4610a253ac66705f129ce30b861d0d5929c632386430afa18d44824a6f8c32187429a8945928a0afa536c5830c8d29ae45681851201284613c826f03ed1bc637882c50c3a188c343842b0f9f20fc37ac82d0f9d1bc63ba87790de21bd441f87d3142129a630e868694cf01ac52ec21314b92996109806a94c7121421f4a6186fa151a4dcc6c11371297e3d883ca94bb0cd418447358dea1cd252dc6bd0d3129660d282cc94af0d3452a878f0c2a1bbc3e6842894ab28643214a538ce219dc3684a518d7e293e27186b6949b0e644544a4b842a0c3a524c4c7083210ea523c9270c852916195806a94870c2c516830e8df31be442386ac948308c411d85ab041d28fe3368a3d8cde0f4a51dc33300d528e60fb816103f128de4c48428946b1af43274a33842a0932518c989058928be15c8006945b09cc0354a2b93c60d32514c5170a8d289e0cb82ce944b065c1644731907a1cc2511c34d1443278c1634a1f87ea0fcc34a4a1d8cd61a5250dc911122619ac2f286949433252c1a64a178cb6174c3424a158ebe20a23cbc7970699284e3308686942310ac507c61b0d0d283640d884094170df42a54a09932a0b0a503c50b0ae214d2502c3310d69280e1618a01928a14d24ffc7f5108527f6136806a93f70a5c0e281f693f31bcc3bb47378dee1cda3b0c81b0ec127de49487f893eb0a5c03549f3907a1fe24f8c195000d064e0c982c893df0acc164496f883610ea3cbc96f0f2d27b6250868893d70e642b44727906e1c9a3afc83d0ebd27a644a82991195279e414864493cb179434b49e3924a1e3a3acc8370eb1278621489391051277e315869a92bf257c39849dd8ae219024edc37d0a8e18b421c47fb905a1fea4ecc62b0d2d275e44f88af0d9622b24eac8e311de1b0c475499993320d124e9c2e30ca527462c3864e939f1e44378872101a9273620e8632939726b43f649c9855e0b224e3c2af059d271603383cb0e1620dc3d849c385c627062288652937f0d8c21e442f8c5a10bc2a549bd897610ea4ddc4c70d3126e63358696936f161c32849b592b20d323f9c7f50fe526ce27889b1907620f43f749998d56266442349af871210fa4d6c849108d26ae49082c8935319c431949a7905a20aa401c8030aad269628b858b0acd268e0cd81af000d268620c8632933f131c34d499d88a219524cdc41b0c652666424878c932f12fc25783d2932b1bdc3bd49938832112a4c8c0d7131f1dcc4c6c83d0e3d262e2e48684903b1894343881d109220e24c4c9650ef1261e2508686930b2074312498382e2152237dc067007a1c2441a86fa93030314167497f80b20952389c7a70ddb019c376871292fb0164035497b893a13c24bcc17f057d25de0c582be92eb05140354973829601aa4b8c77b12df191437b883292db0d8c214496b81460b2a4b4c185057d259e498883e92cb1bd43e94963854a0b024aec13f12b925864ac834692bf20f43c7495d868e256e34389598f1e255e41e883a92ab0bac1ac495385c619424a8c8491005253e322894d868e252e4158949905a1e42026c0fd01f2013407080df128f000c03386df106e1c2a371c0030dc31b8c37049458eee250e40d87fc92830a9415f493f8dee1e5a49ec4b11277130c1e94939907a1f3249bc0a3059d24d600183cb0dc220843d9493389721a52268c3d109a124c63788774925f1984342492d8d0a1904495c83b125320f441449279052249641e877286070c0c1284923828e01aa490c1930346001a48fc4b509920f4a48ec37d0871246e47f8571120d) (ReplayFast.packedGroup 6 0x1f823abc7990ead1d8e3cc87628e3320b438c47a9905a1ea2312c83d0c491c5641e87148e2320f438847438fea1d0a386c7f50e191d9e3fa87ac87d7206c1f5471b90361c6a38bc81b0e2d020e40d80828ecb206c3d545b3909216ca237c84908dd09a6424826882bf21240af40a19092028231dc8250c751d16411863a8c4b207c31245b3901216ca237c7d708dd1d0e3ec846e882f1f1420b47418f92105a39fc7c7082d0fae3dd83ea87971edc1e542698eca09a238dc76704d1057e39f815e8e331d0c0af47178e8a057a38ac74102bd028638c80a08e231c6c05040838e2a020a386c7170105019e38880668e131c2403346e98e1a019a001c6e900051b9637280028dd71bac0014c478a2e18ca533c2b514cd2a0633d8a80969b12dc5a649dd8c6e2772622c5711505297615a8a5c944f0acc51349fb85ca27ea512c2b314492ece13a8bb29887041c5534bdf8d8e2f7a620cb6d0d0d30f6271850097f32fac320423f985e08fc4314bed87321592387c70f00cd1dee2508bec847f232c15d841f0fa608fc61e8bf906ba1b1c3bd863512251dee11f864310661e643bd8c3f95ca22f23c2c2a9054e060c37143238f0a0c8a61ec32f179e016408a8119019a03c4002802707a230f25fcc23f17f202e45de849511e92fe660188b7092a2fe2601c643180620ca11fc8cb0fa6107c15d8329047d1b7e36f8002987b088c1254c3b8afe23fa61cc2170499299624a8a64986f198461acb7f0d091df6424877c96d312545b449fd811e27f256dcadb022930ce17982dc986312545dc4c2d8a3605ba613c6210a652f6632d863514cb2dfc341430789c6140a11fc2b518122994616805f047e0f4c076830694cb309c5ec8a64985f02e42508bb6985b046401380cc8db7000c0c786db106a1d1a37cc4d30df130ae31082c29853160c3224bd980be2f62532ca650232045412580ed0b7603341e9801b07e20252613c24d04aa0854612c05d000d308e33d830a930b21244c24c218b92094a60fc0e905fd307610a830897b301741218a2f061a0c240768bd894cb29941254c1b8cf20c2260cc21702dd1b8607480030dc21ca23d8c3cb0bfa1ec441b8810982f1c7c06a4c1588ea11c435b47cd906620a43cc883d0ef61f34609c9f905810fee1fc83fb04a130464b382c6981f18ac16e4c0d89c61aea605c7cf0d0d302615a8c078cf208641844c0594262114601c7990ef62b92600c92b0d052ffe05c8b6897fb061447f4b6996d220f441486430c2e2fee30a898905852fe605c8bb697ef0a4c5fac29b00d52fce2be864497e3108421247398e72019a5f7c5170ad91ce638488350e712fb605e8bba97d724ac3434be98cb61a1a3c2c78500cd1c3e40a870e8ddf1bbc509430d861a18ac1834be7830a22425f2c3f909952f8e02e8a2e97c311d423b830a97bf0cb41ae4bdd824e0d72401c84910052f6e1cc844a97b319e41e944218c3e108429a4bd7890a2ee25eac1c505b929f632d8a7c97a70c4c5e8c5f50d5511ce239847108952b9e31a8ae6979f0cbc0354bcd831605fc43c4bcb932e213a43dcbcb0b0615dc43d4bcb90e615e446c4bc9907e1a1a5e3c29f13e92f1619d806a89a30f3c2684bc38c2a190a5e0c2b5061520ae4158829105a20f441f87cd10771a1c30d84248ddf1bbc41d4bbf853e01aa5dac5d311fd1dd61e884ca8ee72ed44bc87730eea20f44168829107e190c3088686953f010454f4bbd8c2e18545ce4bbb94fa0b025dcc65b0c6a2ea65bf868692530ea406b47d3890a02e43e982c10c2e188c21389290f991f4e24280b90ef21fd43e984270eea20b441f861517512ede5da8ab50582184453ec77514fa1a1a5dac61716fe29a25d9c5c1043d2ec60c8821504952ebe10a816e975b010c0fb4bab854a0b125d4ca6915692e9e41f8682974b196c3564ba3906a1b6c001479f90421e7a37ec8210df92e8617782d0973f0a641ac4b9d858226264c484269737190c414883d0f9a02f44fc8ab49733131c5cbc419087d2e563308b93893a1a1a5c8c0b1170d1ee63dc83ca971f02e45c34b8d85620b3a5c5c6d50ca5263605c849501b626345b44b8981b22af41a64b8781b6263c1604b858b921a6a5c1c44f14912e0620c844f08752dfe41d89299252190a5becaa10c8d2dee4a6864296f302e406d4b7786520b725bac61d0c421a245b9c7fd0a652dc6288851312692dbe24a842696db186c2134b6b86ce2c4a5b4c7730f9a2d9e16189f98c46109a3aac9f90ea91f3e3e7842696cb11543294b6386ae2d8614e829500d5283609a84f493ff1a0c3feca0d0ff91c8e4ff87228e4320b43904b5f8d1e2b3c51f4b5d8e3e2c32392c2c3124e191a37bc6f70e492d6e228843a8e171c2c0334b59931e036a5abc2a515a92c8e1438b2296ab2ab43224b53818a0b2a5a8c0f102292d3e4b882c0969b18a428383ed08712d2e2c6864e96930a1c50c4b4780be094a5a2c05f16151bce37987549687101403387bd106a1c225a0c599167f115c32a4b3d85c22cee0e382dc967304e450cca190c8d2cde0ce8aea966b18fc4fb8a8296671b2c3284b3185be0b22597c02701952cb622b8652929325240f64753905a1d4a595c62b1653069417582c8964f06ac1674b2587ee1532591ca1914d92c860598af8963f1b2447d494992921d4a58ec4850859)) (q (ReplayFast.packedGroup 6 0x4d4414893919b61df4692861f082a03a406b80310dbe3414693815b0ade15fc0ed88c70e2a327c0ff888882b734143ab82ff03fe056c14881e69a4f1b7c0a982af05be0b2467182ca9a4b336c4d68427130a124c27687ad0b5a1aa2247c41301c6123c684846e9a4703cc597c2af05be0b2c59782c89807150c6018d23017222aa691cd191156258c6918779006a04ec56180da9a470a944b18ad5156a2ef43bc89250afe160c30a8ac312ca1e3c21483df1a36347c690c12b062e0d1a68fc7090f360dcc68ec03101ad346e1428315068928ae0f18a2a9a33232c68bc6c1122534562f2869a9a2703a42d84d118cce047c06a4d0f82a6001a686c28d02760d2a685c833132a2b944554c4b8e1e312a684c41308ca109a683c035027a0362601c543180622aa682c2ab02ae0bfa681c03501ad3406384870b0f361b7c20a842708520f7c1b9411f823a047c35647398e72050a67fc2ab19f9336633384d919b133f60bb850f08422612601c6351805150e2a1887c99f703040d482d099f302e465a45438a86244267bc13f19eb0d1c679c7910e420362678c40509e533be22b865699db115447c4c7388be31ca675c1a919d3065c0034ce7859633960b08ce3804e001a670c0050199150e2a1890e99bf04cc06a4ca399460b0a66ec0cd0231336e2098487084d336619086ac99af02cc06a4cd586c60ffa669c3790b12151a56ec0f115b9334601d88dc999f19b42ee869a999b066c00345438a8623a2663c9e3057d329e18c8b1a930702c40998a2a8a87150c6538983198e232a665c17f1129331e66388bc8fff14d440087ff132a2594664c2c30c462b7a663cca9054a33165718779158602e4661c8db198300ec06b4cbf847608cc0288203197b1b74380411181e2044265dc2e719732d841b04ca985ce2cb25a8c2e70ca12a0e4c88ae29307329c4c18c4f16a202e465c8be7155624943c78ca9068a04fc1898a8315330c6445e4a8397ce2aac3bb86f30ade07b401d894315b21a542e48a990b1a23fc541890695332f9c55587770de623845278a98997315bc2c988bd112a236c4b1828702fe00ec64e4cb79556263c5774cb592c60c646524cb38b1a241a657c13310c5260e65380b9130632bc1438c4f110e2f9c44889630ef21ddc3278965128631b422b888a9963115c46d4a3d8bc217a451e8698995f329c4c180b9195204fc65788b9116e0614327845f155622cc3bb803b0b021bcc0f64caf8172258c492878f068a0c64656cad90d312f9e0bf8be69533223c47888d502fe00ec2c081ec9307260c14388950bca2a6434a49838172260c09f8cad15ee22da656c0b912c624943c7834506260c6456c8cab91ea293c4894ca9945622e40c28a22993b1d540f64983945632742f286951446189c4c14a2b9456258a653c0b90d961b2435e8913117a232c47a831912c604fc652c9e3068d328e3bc8ca19586035264fc5e50d362a6631385470a9200ac54c4c9d910e326e0bf8a2298af0c6c18e86e88a87315c2a188aa9933142c2ba8532992f101436e87bc8a87313c2a14b51850e22522a1c2e30ca20abc34e869913920b2c336866f0a86009c2f783fd16a2032a64ac13f0699324e2f185dd07a532460c0853298b704fc099885c98af1b2c36486bd117a232c489831918b6236c45582e318ea2cfc4838c5711fd2b060f381b31581315e28586390aea23d418c866711560abc17189c9059605c4051802718ae1e343c78791135a24e44f987210d5a1aac583853318ce17dc2fd83e118d1316e47a813f11560abc17189c90596028c0138aef15861e5462bcc5b18ad323e273844a991b02cc24b84269917145c2c3854899130b8c32a4c87869a32163c8872116192cfe2c98b3e99070b5c2b44c8198ea31fe16b8ab693930b8c4e44c7d8aca15a413c860c98f70d8c29a4c7986ce14d263bc403080231a263ac45718e7163432a4c718a161562637c45715e531b62c08367160d31ae0b3863298d3135426c89c498cf00d409e80da984b309408c451383fe144c0af4c65806207a2025c289009608ea631c415084d31862f485e107a5317e060800698bb163458245b18cce1aac18082610b62019c40b85fc98b722ac512800698b318b42254c5798a6225262ac171126d314e143834498a30e641df4c4f8d321a74336866f189b17a41e94c4b8fce136a624c8cb05da22aa566c713072d297e2e48532871b152c2a483f50719212655e80da907b06040f648378c06159241ac49d027203e2416c8f10afe21da412c6290875208e32d8827106620a44d6893f12ae2e941a383450d0e047c23284db00fa1bb43f54821842a306c1e9481f881a025240dc67b0905205628c86328483090c120802c901303b433d8aa88feb0a9c15486e28fd31f841fd825107ee10fa3f0c3f907ea10fa3edc2b5066e19dc18447d989aa1ee4373873f0dd61f5e28789848f930ae418747c78c5210f23e2c631087d1eee427818510bd1ede5d186e30e8e1ecc2e8818e8f17160c56646eb8f161baa3c4c78b0f111d463c587508e7b1e2c39e472d8f161cb2383c78b0e0d1bfe3c586fe87971fa41e540678fd2019a001c7e900051b9640a86e4882f208420b474d90421d323d2c8210f491eb641b8a5e8dbf20dc36f47ab906e1f6a3cec8370f391c0e41b87028e1320d43844799906a) (ReplayFast.packedGroup 6 0x2a405b86e301d20aac17f43b18efa0ec4374870f0e56307c214898505560ab437180e90062341417e834101b5307e3118415183d361e323882912ae24bc6ae4d5989c63562243c79b090d36161438c949b0735fc6c0c9c502560c741a34d7f850a0c6c1a247b58f6a22f26bec7590e1535ee28f81cb0acd35e616482d10566317a6bbc1ab0591355e6ab83569aeb27cc49c836f030e2c1a3dac7b51a1623a269cc2a5127e265468d8d2112da258c15f870b014e02d469c4741930a1bac3a04d73857e1c2c69cc1750dbd1ed66ae87b511d1150e2a182f88f6b1984323882912ae1ed46a18687094212541f2848d1ae634e419f8647104e1df443188f50f721b1c4898d6b014602a405b81130dd6037415581ff05fd34e6323882913e6209c69c80a3015202dc6b480a311ea1ee436386eb048a33fa6b9c5cb1add35c62ec83cb1019091631a8869048a226a6b4c863112a23fc08c81ab00ba0b3c15980069a87191c4148957125d34e619f864710661bdc3ab882711ea1b1c48987ad0f6618d469c8065006a036c03e8d4303d635a46b7cd6311fd091612281188f6b191c3da88ca9ad7191c41986f71ad535b620984249ad7340c69c4d699a921b8c1568415130a142c3664d398f721cf43238c0302862b2268fc1ab138d2b6e18f85f98bf21aaa3dac82912ae24e4419893f104e26b43be86611a361a1434384a107ca12343da8d21138a25b6146813b06991ed62e486610b46173c2d285cb0f6a23fc4898863112a06ac4e380c1000e0acc28d896d0a9a10443118adb0c660fdc566c67507a50ec669c86170c2a18dc17c8429062e1c2468f8acd0f7a00ec20383b08f6b18d418c86aa848b016416f8bcf048912963da84a49acf317c42e4d6580760ec2122c2d1048a0d5a6b1c2df055e35864d182c89a7b143c69e4d5f8a2e16242a4496d938e1534051896c9abb012443e4d5b8662293a6acc4530a0125364a68a8a9aaf25fc5e74d5586620b7c1ad4d5382560d1a6a8c13b0dd1353e28d80069a9b146c2a64d4b82e607fc119823107d201426a4c031030e07b24a5cd3512962a2a6a3c0b3159135163718d4383da05540f5404980922442688c1dd01b1300e41986f7104e26b431a8d10947b04d45644819814609223ebc2af05be0cc416e4543855a1b8a024c04911d106fe09f8346809301242a188bd195a06fc2bf869d0d3216c6336866f091f08d447f41bf8c6a190c419893f037e02e4455869d014628f444a8d350492232a243c78b06e504c601a813101b506fe31a8643105224e441986f7104e26b4688866713e61d8c3be869d0d321724336866f046a23fc0df848f189a22540c08c6d160e3114299804b06da0dbc310861f0a1a1eb43eb870b01c20c7c2d841bf8d3a1a64336866f046a23fc2e48a3d037e225211ac5e307a506fe31a8643105224e441986f7104e26b4688866713e61d5c3b18181160e3114299836d06de187c287850d084e08d460186a90d5a0c7c2fe881310321d3437681bf0512079a11ac48718ce1eb43dc870b0e0e0a040fe80510469342e68586469a83313c4444049809222f269fc7f50f6534f60bb853296630abc5984d3b854e0aa40c186e318ad34e601a813b01b5342609f8a18993f04e41a34c4b906624fc1a24c039a12109c0adcc9f189501262a18c0302b6028c0248d310c6a190c419893f09da271c69c8d35119534e644a8a271a6f06a40034d358632314a024c4e90092028c124863d0d3e1b5a699c03b03d11f0633780f08f33121c278404980923462124c2af05be0b2a024cad90166028c09f80490afe1e641468a188093012414387c080930d343c7875f10c6046434d89c7009217240b8823b04911f0612489c68f33028c05980a9016e2b6409f8647104e20a441889f30fe62864143869b138e17240b887990c2618641248cff0a721b8c211836d06ce1f0420284f48493092434d47998d36271c2e48533049322540d582490232217a0adcc030a86056c3cc8d31027a319c56187951a320a341a647998f3234c64898d2f8d7e23d2696c3d907ae10b2695c6f701a91e663cc87d512ca24fc37b88310c8e346409f80db1a4f078c1a647998f32349c68c4d298bca23fa693c12d062e34965868ac30f2a0d1a3cec79f06e51e666928615193e10a466d8d19027e1e64018836901b62b0c39087950fe2349a3ccc13f0f322b0c390879510621fc45368d268f3304fc57780db1a52191c2bf81e31a3e0dcc18a879b0f3a0d2c3cc87bf0f2a137420287f309e534a64198831127e1fcc693cd130e121c3c3de87e7080a137427947d78f721b74375879b05561f5c1b94d259a1a3462689c285062a0d2a686c64310661bdc5864d05806200640f6415b8c6a199c3218827106620a43be89ad127e1bdc49c8d1102b60c6435686ab1a1a2c6c6848b0d0ed217ec2fc84db0fc61c9c3d68c9f0c4610546894c9f884e0f7c2144c4b8dce1f7c25347699a12312a0adc15b0c6a190c41987158dee340a366c74b037d056e0ad88cb09db1b3447a415b8c6a190c41986f701aa18d432188291272209c4d686670efa056c18f86ad0d5613b413084270c460be20adc6350c8620a449c8827135a20cc37b8d110e16056c31182ab055a109c21486df09260da41b78d1e82b718d43218827135a20cc37b8d110cce1c2c39387090ed2))) (q (q (ReplayFast.packedGroup 6 0x26ce4d986869c27265415f49b193621a1a708c01b004e07d2111c19f00ba095412585bb0445383e09a897a9c1b163c2b54e0b8d0e382665088428cfb0f341e7851f0cfa18ca703c0b9177938161608785058d380e0518ca09c0326c43454dff8f1e187449282be9803300431f4dfd82e20b3a6fdc50b192137e65b083589bef26b45e84ddb9bb606fa6fac7090e0201426f9c4490ad137c61b587f49bdf05041a64ded82e227226f5c419087137a628e86329bcf12c421d4de58cca1aa26f1c61f0a6d32de05c8cb69bc302c457c4c99830a32626efc58f0ca137761b986eb0f41376e4f182c09bb319bc25886989baf11745a54c4f989e221a6eac0b1058d374e37b80d89ba304fc1a54dcf807603626e6c2f113eb372c5e789f506b1372e0a2829f06c1372634c869d1b8f19bc6494dc588b6364a3ffc5810ffd370e0c582c696231bcc58847ff86ce02e43ff4dc18d922d92695c1331a56109a6dfc9850ee136f61c480270a9d36ee227891c9b73116c3294db789a636626dac5e1127936ce17689c09b6320cc37b8af89b5f00a40034dad8cd618ca6d5c5950ca136a625c86c90d31369e28b8568929325241a64da58c6210ea6d1c44f087936861c480069b3f04bc1a34d9d827e2e3a3e7c0b309421f3c1024d9b92b21a126ccc4511325363e1778d8e9b2f1b0c5b2421f84e2087a6cac18d0585307615c8c1c843f05a410f4d9385ce194a6c8c2e916c9363e0ce8aa4946f249449c8a768fff06143ff86210c3e28dc1614d8d81f203f409080530e061c2a3ffc1850ffd1c4e2ab855503721c4c1ca4d2b9a561f520aac1550aad360e21c843b1ad700a41c74d698f8e0fcc4124d55806202bc06d4d4b81620b02103c5cd040d351610e816e9a870adc0034d1f86fa342c2a54d1d89c6264a685c62d0879340e4da868a99ff18a422546058c0a1ad267ec2e316c933a639087f09923300c2e98841928621043424c3d8d0a259c15f4bc383562722210c4950d0e20fc3fd86f510720d9c2c08aff17861cec21285d10b96188c30a841508421ee467e81870dd5307e4b38a129807174c6484b15962a035a5e1c3670b0214c430f84248e5b0be417d85ab01d21cb43dc4af181662bc239dc413091a1cec3434adb8d86115461e49878b26117c6444325892a0c94341495d85c60abc16645ad8b5a2612183c6c7060d252e165802719d1206667589c8836b12544ae4143917a050c6ae81b511d215e42bf856f0cc222ac47f890701720a9428b8963156a1de4498861512ca20fc56f86850f6b0d8c2e485468e7b218c05984a1040a20fc37a89a71786109a39cc4a117710c9641f86f5085906d64748d5d028606d42bc85830afe236c483873d0e720c94321473991fe198439c473d91fe241c46d86610e7a23d436389130c6a190c39cc82912ae1ce4342473d892a1a1c41f86f5134e190c30a881916dd1cee41f86f508490bf624a8ba8836b35740a1857f0b0615e417e81b484070e6446a41b58cc2232c44a88ff11b60a1c1018687108a20fc49f87630dea269c4b68d1b1a420d3432187090e1604cc30a8701084e02a405b81b48407241c246849f04061ce62e487388407252c33086851072211441f893f134e25b468d8d210c86019c4e28613102e080c30085b28e73268c6af43b1850e2aba17ec57f0b0615e433083b10d0a172447f88db05fa241a1d8c57f0af215bc41f86f5134e190c30a88ff0356347c051842906c6152c180c517120d0bf60d58d5e855b10542144143828622f2144c96d1b05081e2868c90828723a40a18d0a82370c5c08d83468287050c47441b59a961b7a0a1cd5d0cc21ed4323882912ae0ec46a181b502861a1c05b80a90146191c4148957040a0cfc41986f70eae1d8c413877d0cc21254246849f1ad2173c3d98207006a0a246a2420785fa1cf20a1c6471052255c3308687036a191c4148957040a350c19f8661092a123424f82070b9e191c414893910661bdc413877d1a06050a103c647064a0c0441488330dee209c6b885a70b560914681833f135a081c01880db15b61ce2103c33f135a1df456d82070e161c9c60f4245855a105431241b58c8e20a44ab8205036a27cc41386611a860914343448784ca09740f342458ba617442e58661091a028c05b80a90f66091467f86e2840b19844c341b59a8617442e584870c8e20a449c8427082620cc3ab86f7040a209c3d981b5138a0c066018300890f350c2e885cb092a123419f8d6b060109166aa824482871eb406a84870e7610a40a18623023a046e08d82fa890f347436e84869b1709743d84adb95b60c026c4c8db0f0f2adc48343258c6a0c066aa8912840f1df438580670e4e1b7c3c380e9055614541038985060218d419243b18c8e20a44ab8d5d0cc20ec43434205806a10b406d852f00fa07b20dac205015202dc37182ab02ee143c0da42059272109c2168d750c46187c20a852f0dc606d60da820502bd0bf63d982fd015202dc37182ab03fe0bfc09082f885fb1ee406a811d0236035c17e82fb006207fc15686ea8e7b1ee439e87070f661bb40a1828101aa02a405b8d4b0dc5361e24689c4876335746c383b1119534163d9850f0dc50ec632388310ece20a449c88330dee1d5c49f882712da346c690849f091a1254250877d0cc22714374870f0b4e16ac2e5872b0762) (ReplayFast.packedGroup 6 0x3cfe0518b5a980b12546024f3d92863112115c2a5104e20cc414877d132a255c17f82bf04561a12600c49518013cee0c487f4941328244194f3980ba095279bc6ad04ce1aa279ac067102d3cce49c89571d313cc64198829132a3cbe49c8b668f9319e43e44f2d8426092a795c67b1e5303b41854c1b8b76306a793c1850f6d3c964ca8e2e9e47174424c868a9e43196c74a8a7f0d0e174424489c49e3f24944ab82c7057e38b476f433d927e06fa139c2dd02de09cc19e4dc58d9e371278ec18302ea1b8a62ac19317432e840034baf8572147c0c88bae907b160441e48018faa20042148c550a693c6e0768116903703b440d4e0d8c5a151a268c06909a134ae0598d2a9a8b163c70645f38a4235122f6c5ed079e17ca0fbc2e503ed2efe3168dae95730b945df49f585ca27d2111c005044501260e8804890430ae44104a9f953e2ae2706c2e91c1927ee17289fa8e77197c39d4d4b854a352a289c2ab0a25207e2ef881e96d715cc5b54f1985d23a7a508c2e91421351615c8d4499a7145c6694f1798c2225274dcebb11e934a66948894906f147441b4c398cf23a6a40fc1991871073e02c881e82d305a40e74d2b894234aa3aac755057d3c561b486ea937f028c4df4f13811a0112788c5e10d2d3c3e2558f0d896e0f4a785c36b031a14d2784c2e916811346305839b081a141427e814709a13c1e20c88ea853f142c2b9853283f30a7c0fc4f058bca0952781c0b906ce10a2780c3291dff0ad416e41f7978e071c2c881f713d52a7e2cb8a9e83ef18bc0e3859103ed3bf6258841b1b753bee0618b989b4f162c6d3499b9a86266a77cc5dd0d2d3bd636589c093f727ec0e282971dea00740f84ef7826a3a9277ac069008e27ea0facea9008e07d2779c2b5038a0cd619a82dc9de3030c0034daf887236bc21d4eef89921a72776c6cb195137363658dcc9dd7366464783cd08e22d6c6b584389dd30d641ad829712e93b9e0598b089dcb147c0e1856698e315cc6384ee392ae1a2a63cc5730a1631e2706ce0d0ca93b86201814109e93b7e74a8e369dbb19dc19b86b49db718443424ed9890a2b6a41dc93912ae20ea766ca8d07123b3428c8ed7898a12cc1e94ed5887a10ec1f9838e9c0304d424e8e0109e93b4e0e2833b05b93b462de86329d9f0adc56b4ecd951a030c765c62d087d0c462e0831083ef0b740fb8043179d2efe15a832905ba07145df8ec08bf718e418d85fb0d55103e1f8840e83270acc0c94ba181822e82764c67105620c2a5d0c1a317413b1e4888ec58d7a244a761c3f507213b064ba83569d7f232c36589109d7b1c8c4654ebb8d9e232a75cc39907813ade19483589d6b1af43284eb389b21ab2677c59919dd1c8e362891281a71c8c06941f9808607e24a3c14106820be40ab8257128d3ac605a803301b53abe27086750d6d3ab624a86869d571de44988965107e3102652cca5058d3aa60f8808b03e93a9e077830e8d5f377c0e386ae97eb09b45fa4ea5893a26ca751c65b172528462c786551c1a377c7518a11038e37cc357c62f0a3a0b74357860c9c1b071c2248e0c9d47163c32a8449038e163c70685690c5e147c16e800704f600fc0354c7d890a2e722b2c5170b0e15a463e8565039616d464585471d4300ac0034e9f8b1e195274ec419089a12e46c14e678b22399a74dc67b07a509de139827702dd273633a89cc964b0ff459249ef833627ba74ccb6d0d053a5e0c282a9014e0b0a74ac65d0b961a12749ce8f1d232ab43234e8f8c2e18844fbc9f70c8934162868d049d1b18a421f4e8b90661bdc581c0b116053a2624e80b1176d38e62488e389c470b1c15f80ab017618741538a690dc61a1424884a31c453a1e0c585d3057e18743424e858afe191c741c833132a0b1a740c439087630ae1b180a3185614d273fcba30f360dc2495c92b14fd27de4fb8532958f2b1c3214b9b892e2e6a73ec78f0f2224944d382c10c2e190a68ec3991a39337e6ea8779158602c466f4e7b80f22a8a73cc5350a660f841b84a01887610e4051836314020b1a73bc25b09ea13c404081250dd139d6271844a875b0e5c1d64b558c2618842bf818516a939ce05582c09ce30afc31085349cdb06147364e6f82fa1b8a736c18b051d39ae0c285389cd30b846bc4e67873215aa6bcc9211af13996198835b0f5e0d6203bc07b00ee13ca731c6370af21902730c1791c552d6e20c8b5a9cbf19742e786849cbb1b0c6c84e5b8b1e16641cd4e598fce137272bc8870ba622e272ac7fd14fd283e4ab8939092a283c5b74e53891212643d64e5199d20362718c2c11c621a1a727c1710a95393609f8e4b892a13c24e5c6ad139613c2724c47109cd391e2e581771269391606289bc9c8702a405b86de9c83028c0684e3f87ae271271ec5950ca938ee2448e398cbe1a1a71bc6870d0a0f9424487b29c6b161c32a4def851a37ba719c0b102662d665ac82c69c63028c242843a9c5f0b1c15f8e2d816a1fd2715c70b0dd21b7c3fa80a70581309e61382be9c530b9c4e04df9828a2f3c6fc4e27892a2622712c2e91bbd262605c8989108a20fc4ca86f51825262605c8a690d0e2b8c30d89889c47172c3d94e218662111c35b4a6f85aa293a420c1850a7229bc4204e1f830a0b1a70ec0a3058d386e18d831d138938661b1843e9c2f166470ac45d0ca9)) (q (ReplayFast.packedGroup 6 0x27f415c83d30a421f245d8833f04de024c0b78f6f1ef6064443e827711d21724189867f0fb6072c169881912261b4c4be890705a2243c32d863518860c1473188f5104e1be428143b791fa061445443918a06141c2698ba508a623bc4868b6b11c10c1633f84e9092a1dd432381191052028c799426f849605bc13582a0848f1ddc4988943107e2aca0e7c1c310fa08540028a4b1ed23dbc47f8df7042a073c15c851f039605bc1238277000a292c7b48f6f02e21f6c0c8826f11d2244c487865b0c6a30ec3208b55106620a44ca89f312ae0b1c29a84230d0d073e10a8277000a292c7b48f6f039e049c18288e90386085415c851f039605bc0b88df710fa30ac65b88d6860b085415c851f039605bc0cb81c31ed209443ed840f07220e642b68a7b060a09ec61941cf842a3da412881cb0a3e064433f8277000a292c62883fb13320f4c33c85b514ce35ec2b685a1076e073a2d0c005149608547b48f6f038609dc62883fb07a609442da8d7b0b4237dc3788a53017221d2529cf69000a292c10a8f6f04ee37dc1fd825107a616d45294df7842a0ae428f81cb02de065c45546f18386001452582151ed23dbc1288c5107f60f4c2da8d7b0572147c0e5816f0b4209dc0c8848502e21bc4529c8ff14a623a2378c87910ea21cc1b386f098a3001410a82b90a3e072c0b781971ed209dc66e440f84ee3da410a800514962d841258197081e0ca441080cd07f604625fac87511ca15fc475499987f6132a207c005149608545b081c31ed2092c0cb81711ede09dc1288ec3032205240a2840f008a26625b3c0b9092a1a0c422883f132a1bd45b3499991fe23a4455887d11ea02e43ff8b6911b62fd4487426f84ee08547b4819702e209445b082150fb609fc47488ab1196244c52985f504de302418983451332331a529cd7b0b1a30aa4f5cdf70ee11fa61738f00832300145258a5303222442307c7db0c1d0e462c689ea860b19e433b860c84df09bc3064191842a3da41288b6104a6064415c8671061209b415080930116065c0b3830504ee00145258f6f121e1fa447488ab10fa1a5c34d86bd09920e441e985c70c1e2fd4615c7ff11b52fd622b8c50860b0014525830514a7318448843058fd2244410a8f6904a22d841298191032e059c0b88277000a292c7b782b902a619c4184831313fa09b443e88ab11d20a8461d80930fb6244c31a8641104e20cc41489ad132a27cc18283d30b46171c2fa86ab0c3a186433282c30a6614d405f80ad07c224d23f4c005149608547b48f6f11fd0c1626483ff1856046213bcf671222001452582151ed23dbc5fa81c310fa0ae47af830504ee1fa428f8a5302de05c412885c9121e30ec1898551115623fc5d7869f0cb618d43208f73104e20cc41489ad0eae27cc5d286ab090e3e0473584650a1a0f7c3d84baf8fb6244a182c2b917ea1fa47b489fd1eda0c145d74f779226196c4ad8344975f147c4d04a5383962fd23f4cbf503960ae47af8005149608545fa8821183a18a418681c304ee2ebc3f480ff14a630ca5d7cb611865070e0e18bae984324ac5424bf5800a292c5fa882100be2ec4610887c97632fdc5d84c21842a2fd460e8627000a292c4108ad30cee0ae47af8f7715ce3df40518c2111fa22a42bf8f8298430ae47af8bf5183a189c0028a4b10422b4c13b8f6700be3ddc10a830d1efa074407f8a531efe0bcc33b8ae70cb215e4320882905ba255c0b08c210d093e0e32081851d053e06128824b0b9205c42994f7f842a0ae4481890b115e07441798e63105227cc16e8c9902c230827bec05f098a19dc31481190fc210fc3f4812704a60d8c1bb827f16c205c47b08ae70c7e20a44f98f7d140e241a7beca55118d3dde13b890e94a7085418680051496208402f8c1d0c5209dc5b0835d04a2294c1fa844d020d2fd67b48f7717ea2ec27bbc2b91ebe3da40028a4b042a3dbc7bb8f7b90fa2ff44554f779ed2001452582151ede0c4c13b8f770b92094413f8b61121e21f446589071896398a7bcc4c507fd3dde19b897d121e3dd657388ff166a241a7b9c641105227cc4ab86830c32196c29989049ee319c44dd4f6f833235a41294ad38332179c56942778832114413b4f6d842a001452581150f923dae26283d29ad3177c6b44f69800a292c02f805907a619e45334f67800a292c33884c71ecb318434d4f5f832e26026b4c5e707a509de0028a4b057209dc7ae83d30a4219e4319497d90fa23fc2ba8906820f10e4083843c84ef08540028a4b057235a47af81990a3609dc7b2838307a6177c4be82529ecb146c0cc84390a9a13147b1c5df07a53d7e6b48215000a292c76a8f5f0872131408387c907a53d7e10a82b9000a0e3c1fa83f307ee2d1c128816713fa045418286329ad308540028a4b183a20846b484c500be028c062843907ea0e0c5a3825102e2064413f887d1ebe3d8647f858111b53d7e45588db007632741634f5d86ee131421c4f5b86fe030c21e4f59816204cc5114f5785de377a7aac6bd0cd63d4e34b83f90d31277e4ef82ce9ea3234436188c48eeb0f3c3ba4f4f924a255c53482c09e9b0ac41654f4b81761fd2525c0ed0cf628bc5254f4988ba24727a3ce8f05853d1605c84269aeb02dc6ba4f438152318a7a0c35502853a36746869a8d9b1b7c366432b86560c32656c4c11959) (ReplayFast.packedGroup 6 0x2c56309818508322802541c931090a2f223dac33f0d3e0e2c33f85a108a21b5432745a18b423e2410145a18f6a080c01d86170b422a0c47247b58ad60e2c28b858711d2185430b80b915c61de44988965107e10a43da8a7e8ad718e448342038c72241c0ea8203162a236c16bc58d08aa195416b845507322a242c6856b0ad216f428f800707a60dec20483bc962b235464088f084070e2c0ea869f0c2e061415f89310f2220fc53f8be91d2a174458a88d504060a2422b8463091a323c20c88e2962b11545f488db051216341cc848d1c7223a443184191eb6267400382d70a3e15a21c5c38b122115961cc856487172c5431c8e510716241a676c0a301721b921c5c1d511ea0e2c0ea85071bd61b244e888ff0c723e247c5450788aa23d21c5c1d50c2a185c1b1838b08aa11444718adf0faa2654571438b83aa33b447a841f0d9231744e8838b07da287c2838671024e3a7667c88bc99db075447a86c918ba27444748c879d3a0fd434e4b1583aa18d430a8617090a3dfc6768c8711ee12e458a88ea990f12140ea86150c2e11542288c8699db33b448a4f7f9efe3e1448846a380761a8a7c2c485097218e431a8f851c0f381c4754f858d923e147c5c6c90c9e241c2c688da9f0b3e144e888ff1f131ffc4744f859c0e239a3aac6170eaa07b27bfc1d511e9321e4718b1581722e72351c61501722c547a243d98c6610e421d834b8052350a106cef116b5075609f86390c22185c1ec8171030a0754106834b1ca2321c557834d0b921e3c49282c101461a8c64586e49ca318d44874c87841a07541ec817f030a04fc31c8c8712161b940518cb51efe22f2643c3d903a20aec7bd817f030a05c4645871b9a5224421a5c635121e0f640ea820d03ba0d2c0518b5b11d11b965ad88e68d47028c5ad85a0869704fc30b8b86841b0f6430b820d03ba3672106c13f0172321a0eac48503aa0f6409f8617016208320eac48507b204fc30b81d5041b2e1c16081dd069507561ec818302ea1b9409f80a703aa06fc1a686a503ba394427841d582ea060c0bf878f0f221e4c3ca89250e421fcc27a84f11746000c35286a309b21ef43ae8d0701b238ac01d81d503ba101438d83c704191b9609f86110c2e32d418c8a4b014e1e343ca877d0fe60bec278846d0dca136439580e887b304fc1ec8cc686971de449887f30f2213c4352834a998f185c663834c931f263c16143d987b23e127c3c8eb10ca131c48a43d9827e185c15f877912621fcc3c881bf0d4a13c41ec84f29f0b0a34142813f0c2e0afc3bc893115861fcc3c881bf063a1a9438484f30f7a3e0e6e784049daf23b476b88669eff19c4694869a9cf3184c73c4f7d8a3e18b41cc844f1326323c2388bbe9c9f20a449c8833132a185430b80b915be0b0c1b18e4e9eef0abc5944f7585d219527b9c6c90ca53dbe015838e9edb029c05a86ea9ed30e842aa4f67853208fa7a5c6370c813d1e17484551c793cf60c28f469e733d2c1634c4b9896191a761c6710d353a0e2428be89cab04d45c847858f0a2aaa6fbc17f058d372e09f8a5499c302044e24cdd82c60b3a628c6471e3e20a2619c5d3125930ae26d86a8984305043764c01833e3ce25f5c49d17712ec60628248975f2fac3234b359d061912378c1810de12a8631b86f094a717246104a4b86320d1a4fec28b138926662e4894594fe20fc4d38a8a92572dfc53f490d934e190a410c13f16f51f2679e87768eeb26544a046f9928a14ca378c5711669183e17682c88c1324ac32043cf830a251464c43919542398a13ec4b507a509de6e58a451dd109be1a28959142d073e17781928127073c049426d90fa30ec4874093800a292c10a8f691ede09dc0c8809307aa0f3c15c87db176225f4304839104da0c4c60e862704fa065c12989c904de05bc2e4806d036621f447f88e9120e244c465890f0a160c6c31c831d1cc6209c5ec8951091a155c2e3c5f71389108e4ab868484fb064410a87db1ed2024c1e7860904da09f41c88313183a19640028a4b1ede2ec413b85c7084612fc20745c7842a00147b487db1762024c13e8277079e182413683910626307431382b902e2094c13783f9011e3372211c27f12fa00140668423024e0462211c8cb1156288c1a6878f124a27cc4ab82bf0d0e18842d08535084623a22d0c0b911c909f610a8f6901260e4418983cf0fb618240c8827704960fec0b0819704fa338408c8923042a092c0cb840f91d20fc64558e2711e90e467b4821517621f6c04983d5079e064433f8277000a292c7b7897d0c1209b420781970496094c4e4827f0b920fe41f886d3119623fc47489071226243c31c865b0c8230044138833105223d44d6893f13e60e44093834a881f3dec20785c904a209fc46588ff11d222ac7bb85cb091a1ecc1a2878f124a0afc16380bf0fe9103e43e88ff120e244c45583059caa3262136c329042a3da45b0824b032e058404983fb04ee001413e897519b9024e0028a4b042a3da41e988210a4219e404982510b8e09b40e7860e8127024c0028a4b10420ca446540938b923da45d8887d01260c144878005149608547b48f6f18762ebc0e7869f1ee90c160028a4b1ed208545d8887d03223dbc47f85c9103222ac0e7890719321f6c3fd8913107e29fa169c8191155024e0028a4b104208547b481710496)))) (q (q (q (ReplayFast.packedGroup 6 0x5347c486171f1e2b8c3bc8ac30172193431d8af7160a236c57d88f48b4305fc1438754829b3e240a6887c89a3185c571877915862c3a0a6c63b0c9e24cc1bd82bb0c2e3e3456d867f198a23a47138ae30eee250c0a6839b14de1684478414d8cfe0b9c2b7861311fe103c60184e3112a29bc1da84fd0a0a3e4433982d50d72182c3d784d104ea05340858f809f23138c52786b309a22f12662c61715e633144744a6f89c6112c3148a6e95b718ec3278f8d06f62b6c7c7861715c61de44b28615120e244447f83cf0b923e2c50e4f8f926623a256dc63b12660dec30a861715e623a446d80b9173a00ec5c384851b3a049c56d88f49723185c5c84f8d9266161c2c6838a9f1712147a2493392663e2617388ca9b5b12e43574a1b94361de2641c1850f763e24481493388a20ba44994a838c22185c0c28a82962b0aec308861711fe3dec541c2bf1506320a499cdad0c76193c2b789330576184430b88ff10fa3dec15f8931107e1a1c2428b149b5b18ec327893306f6165457989d110fa0e6c46d803b0832112c27188f5027e036438f8a5f8c22185c49289571c61286e56180d892670ba44888a1b08a20dec335863b0576185c3278f8b1b5a19ac3278f8b0ade1ddc4a1861311ea23fc7bd8a5f12653e2e47a84b9126615046f54a1b88a2286a6d6c2c1057e02c47c54a1b8c760dec30b864f14360b0415f80a3016205c46d68f8a943718ec0ea864f0ade0dec335813f0ef21ddc49887350fe6250c3c8834d068e0c4c12d86b709a6286c43e828712da19ac15d861311fe3dec29985351f1217241f088630d2a02c42428d8d002603f250dc13f10fa0a1c44a84f1090a286a7c5c7bb1f1319ac4dd4be7979a2f9c4354dad8cd636b449e85dd1f12146440a854d056e36827c4c62d086215326d6c4410a821a5229ec3890a7a350c6d6463b85d20dec36186bd0c763d2615d8649881e244231dc1d51d7a21f41bd86c311ea18ec324864a8e8b3a544e2464b8576185c7bd82be8c930dec35e89110c9618f40ea8611126220fc34384850932122447f8e950dce1d142ba8b148c7704fc1bd86490c961af40ea86110c2e3d2416082bf014602d4053817102ea347c48880030c760e6c20c8b5b08963e1624284d3136518ee31e85510c753d26292813f0c221de44988ac30f2220fc1a682871d8e1a1434385c9090a12642448d710b463d2446d8aef014610ec220841b151d3d261be8e0d1e913dfe31381d50c2e06842a485c90bce16e476d83d3108a11d44ca8ae3058223bc05188249efb131c34d8029087217a41c745c58b8a05ba5c9c61117253d8e25d8f3f883236ea77bc093000d3bd678f871f01b10dee0ea8912808301041bd8eb89de7043c08c847701e13a762f38e9c9d57030c1c284409d3b06b41c3854e9ca32f841e94e2998120f4a709c53706c611026f9ce9502fa1eda6e2c9f10a9d35ae00d844099db162c6764c8186c62e6250fc61717f9075631a81d5121d00a621c802908751abe21c843b143e35aa0eac639120e320422a8df3017207540e3858f05d232046ef84570d5e22f46768dc51d363afc4b184951d5537ce6408ca188a223a20eacca11902075430a861110ee22042288875017212546054ca1990219fc65082e90b1e194422888e911ea3afc357813f1d39371605c86150c2e0c644b18ddb0ef2235447889651e051abe0e382e91a8a163c77986af1be533b628b89f1153e07d2650c1d510f9321e173865697f7185c05c8bfa990318e448381d51e3221f25fecca10ef20b0257cc2e91c79263e23d863283ab075472846e5931e2be2144c6130c2e10e4640843a83ab1b9414481d503a22ff446582bb05ce267447f856f1ef6320c242861714fb29f415f4c8388a21064309861716b610e4640c0a306c6280a62ecf7d0732320a5fec28903aa3afc71488ca979312e4643843896df0b9c4ce499b814e1baa372c635121e1b940ea88ca8dcb0a2420f86390d3e18445b78dc505ce2f24479841908a2267459f839b1b32323c269847b08e23bdc372843910c2030c29d899a96df0b9c5b78bc98b0e26725b7cef512151a8e0c286171c250a260ea828911950b5e05c849517790a2631c89070c72394414481d10576185430b82e7122223a405c86a31c6a23fc7bd87ff0586236c3bc82d712ca2dbc47a46a39222115422b88f511b6125435147b58c2e264416145a1830a185430b80b90ffe0b0c46f88d50ef225945b74289920e0a2436582e7136e0e2e47f8f8911b50a263658c5c84072b0c66041d58c6a243c1c581d50c72185c101839d0076168420f828911e60e6c22a841915121ed42928bc919da1b946f582c1170e00a41c18007126204ec0958d430a360f4c3c8883f0c66168c33c8d7f14fe2fa445e86ed07ca34d440785d8979318e40ea828911e61684101803b0c2e12ec4308b9182662e423dac63908320aec3098617076e23f415f85811262280441f8e82851307541448587179223d2144c5a107161ed45e4851717fa32044988791107e29fc5f485c907ca322c2a3802b0706106400382b71af6066431985bf112a0f4c72f84630511320630b8f3f05812ff63088617090a12ec25b84ab0d0e21144ca82bf058225e40b880b110a23d8c6454bc98b42116c30b8bc912622ff415f4bc984060e747b085a1071620fc5f4848511fe) (ReplayFast.packedGroup 6 0x259441f8adf1db60d8c2e482d911fe241c70684e3077f114c5ed42db82362e3c3d7841f06f60b6c1c58525051202e416c891111b619ac01d8bbd0b421214694869485b70dec08d8b8f051218dc16d891102360dec271866b149e1acc13d811b08a60aec5c787af017218dc4838c3b11fe3dec1cc87f906c601ac3da840d005e0efa16dc289122219ac527839d05b636223d7cb8f02360dec3d788b711d2236c20c844d162922de31b88b6918b091c15f48b791d222dc48347af82360dec14487af122122de22c8d1c8f5f23a438dc66b09721a62144c6bf1221006e00d80c8823723d4465811b0f5e0a2408d871a905b18dc47388fd01721c9238dc61711d204fc05c8d9d15aa39f469343e983c2191a144c11b029a23340efc8f709a223aa08dc87d0c2e0fa408d81df118e06142bf8e9083bf046c1f482890c2e077c478882d030a3a420efc611027e077c45b89330e36235a45bc6171206237c0c2890883bf04fc48881df090a10642278a1b08751c6e0c2857f18a1046e1f4863705120dec30886170e3623e446288f30a2e10641db8a2b11aa22dc2c18a6d15aa209c41980b5014e1df449f8995023625b468d8d728e370dec38d88ca945719dc535485788320df42c4844f07320f041de8f5b1e251c6e31b813f10ae1c6c49988d88e3704fc42b841f0a2e1064515848503be237c38d803b0c662c7c3398ed683bf184430b8687108a20fc49f8995134e325415f81df0c8d28ae20c813f1266237c7448bbb0c66273433b8673116628ac0518bfb951e10fa515c61715aa28ac5c34bbb90b20adc0038389018610fa38dc52511be0adc591800711320e240d6871b0a9929ae15a863290af18dc1be8857121610642278dbb087a12140518bb690af14942c48517152629840b883b7198e0a1c38d43e98512053415d8611119a23dc48a813f07d2237401d8857120229ac77a4857829a23341bd83e911ba00ec30b813f170e028c58f8865083e3c1c42b813f0c222eec24286871ba621125ddc43f07122e666a18b919a9e18ca42bc6730cea0f4c2628383087d0fa609f814d0576184430b839d07d224045358f1f057e331c3c787ef12620a341428347107e1a1c74a8499091227143d681250f7e33c21f4c41f0c22185c1be8f07089e36ec21e848501462eea1dbc6110c2e162428b8a9314c205c42e48c3c851321f414482bb0c2e0fa442b8b8f0c6e23641db8909955a29b242bc3e905120dec335841f10ae232631b890690af19fc0a688cd11ee2374484803b0af62c7c2d08f871a2a225a1f4c8f506f60a241f48b8f11960aec3098c3b0c8e20cc41486f713e6236c57d80a3016223fc7bd8863190214d21f4c66b0a2e0fa446288d50076106431982b7000e0e245c88efb10b90fa628b8b8f0cd60fa446084190c660ad415b88b1000e0e245368833132a352c77d885687d3145c5c7866b083218cc16c864710661bdc46d8afb056e028c058800710c60e245cc42d98b06236a144c87d057610642278b8f0c6e0b6446488f307d223f41db857f05121c9426380b110c10fa609f844f0832185c1be843d01462ff216ccb8f06f6113c20c839d083e184c30b8399132613945fd8c3b05b233144788185051212142638c5b10ba02c41618b870ef21ddc01a80310e6a250c73c80fd0a661e841f487071eb20a1c02942d98cd6231c0c2828909860f4c301851d0ada0b643194cc5827e31ee20c86131592191c05180b11052292421e89f310be1eec63d4bfb873210646dd8589098620dc1e94b8f829a243a5b2c2b719c52c565368b0194be20a2392c617030a15fc39249338b06191c01d8dd3106518ee22a8e7484fb22045c788de829b07540a6863b0ca609f458a893316022d9466288c4971f240c3ff88ec962b2c54499827d029a18ec32989c1171e2fec662c3311c4218ac33982dd088e1ae413c860a97f7233c16b88c2971f075448c82d711dd2c5658a837b0c76075456c814d1c42194a58fc6171ca92c5631d81d515b209f40a689c1118602e45de84850d312b6e7328a04950737e465d4a6f83aa220c477889b02fe2fea3aacad9137509f60a6863b0ca609f4283464991c6130442d427d857613a43aa86491506053431d86510b321d5456d8a6f1b56185413e877912ca23fc78188e884fb19ac31d861715c60b0415f88e50162062c42d888d0d2e3d5434c85e104f92b6e26888d2950724cc0a6863b0ca22a0c56d859c960b0d1c78f878e95b7053431d8b2c950704fc0a6863b0ca2185c2c989c110fa23a446d803b171d29be0a6863b03aa270426888ee9267053431d86510b1e26dc2c68755071621f23d7c4d110e91d560a6863b1381192e3aa8f508c77075475e837b0d8618ec15d840f0c760dec361864b029a385c49988f5027e114420c87af1437297c38f89d581460352499c4511e311d5636786c511f5192e325837b0c9b1b0c47a464b8c7619340ea87551d7a21f433f84e91e9204fc30b88db00762e1c05187af0b0e286c32547af8c220e6c6cc8f8516b51d560a6863b09d219fc4ce8f488c9b05340ea82bb0c9a1ebc20f875512261b0c20747558eaa2c7c48c47af8c7a07544ea8e150ade164c31d837b0d8621dc54188f08eab1af436188f88c9b18ec326856f0b2619fc2748b151e91193633f84e9029a38547a4463b83aa3b1a0a6c2e910fa)) (q (ReplayFast.packedGroup 6 0x185c0e3833100820b9416e8ced178e26e43238833105226544ab8ad5057e1a1c0518171090a07bc3e2801f1a851abe08d837b089220dc48882e5038e0cc416e862b0082106436088570d6e1394223893b0d5d20de2c58517151a071c19882e51a860b72224c8cb171e18dc22489068f8f19cc40a4449971e0dec45d88f5023601040e886110c2e04fc22489b915aa191c50c80b5014e20cc414899512ae0afc3428687045e12246f988fe8893046c0e384191b4e1c943398675143e2a3c05184490f8d01060e38419089e0e642c8844b0ad220dc272851f000e01041e948bb9176232a392c58b0a2e2a3439248bb971e18dc48388f5027e0dec30b88bb11b226e456a80a3016224445028a1b898e218a502c37b0cd626e4323882913e6184c5cb836311fe2e1429849b991fe15f446d48d98236071c22783990b2215a441b851f177e287c05885be9177046c0e3837b0b16145c54685671a86180c50f89cd014602c454785bf172d1fe62be8ac88e4b350c31945bf883e24f476b43e9806e0362183c0ed1c510b5e25a869884fb10642278f5c840707540a6891708322b9c28b811b038e369c2c58a8d1a8618cc56c89190ace16fc2248f7f000e27c40b7854b04ea2a3c33d8220823721f408d82d704fa0dec1018331060e1f4c3638eaf149e19cc45d43078662053424286c71d5e293c33983d3096e381a101c11b06f60cc408d82d706f62e3c31b83e9040602e439288e68407046c16b827d06f62e3c31b83e90d8e293c33b872511ce0c1c101472585ae046c1bd86c70e4a0fa427186b90c0e0e2c4b98d5887d31b1c75784e3149e1ae433983d30c52138c363844d0ff20fa4303897290af19cc535472582360dec198837b0e4a19d43398b8f04fa0b5c42b87d311773c34474485782360b5c1bd87250cea19cc33b8b8f0c6e09f442b80b9060e26e4101c6c710c222ec0a489631ab21de410188d8937320b436384e30d72181c4b9814290af20b436384e30d72239c1e98607126625cc281482d889a2a3c6f5472582360b5c416837a87d3112c27e840907350efe3638a4e876f028c3c543078c2a185c392427d85ae046c183837b0d8e0edc31b83e912160cc42718a4f1d5e1ae431486730c0e0f4c4b987f9077e09f23fcc44d16990ede363814d076e2452183c6150c2e1fe431b837b0d8e215c05c882d0cd619cc33a890b07a60cc427186b90c0e25cc4998c7d060d24ce205806a90af20b4314866b0ce619d447683d3151e113425b8438905b1b1c6ad43d98972106422683d88ff305340ea8917122a0fa636383b78cd6356a16bc6150c2e2e3c1db80b905ae0fa43fc885d0e4b12845ce43e987d22e3c61d8b8f076e02e430b8ad487d31c945c783b7017218dc08d83e911e623e419886c10cd6281435b860309ca0f4c2f18a1d090a2ef21f4cb8f076e0fa405c861705b22b521f4cb8f11920b5c5c783b70172185430b85170b12393c4318135191a1f544ca86f716f20fa4161472585ae0edc05c81d50c2a185c47d8869092e2e72351c82905b2191a16bc8f5076e0b5c5c783b701721a8c42b882d0cd61c92416cb8f076e215c499841f105924ce42b8b8f076e02e449987258e4a240a499c8570d46046c3608b8f076e02e430a86170662281461d86b70c06191c27288331052265449c82c31e8a2f9c2428c4d0d39215e35188570cd6244242bc6a30236244429286c113721a642ee84b5091d1a8e5c783b70172075448c86a30e4a2412351c3b703aa2b6420f811b067e346434c89e5090a29ba1dbcb8f0c6e046c0a6837b0d4619ac33b86730cea0edc47188e711da0f4c744885b1266191c5368bf510ae234a499c8b50c22185c4198829132a255c55d82bf0d0a22340b885c916c22b4242bcab719a607345f2897502850ede5c7885712662e3c31b837b0d4619ac42b8a1b076e19dc45f890310ce15fc531c0b116ad286e58a890a876f0dec35186730cea2a3c42b866b171e286c1db8a62943723e44338b1f005e00ec46f8589089e3ae242bc85714362e3a5fec1271b9d2f6e2c1857f11ad215e5c78637120e0dec35186730cea19dc33586290c4e2e3c5ed885714c719cc33a8a8f0cee0b6432388bd1052255c41989950c52258c50980a314c52f6e54780f3117e0f4c76b8857087e237c05180c30076001c569889913222aea351c6a311d12c564798e8910c11a8e5c786a314370aec30b8c3b1ef63a42372c40509dd1a8e3518b8f0dca24ce47a87f99d12218a372c6a3171e18dc4838b8f0c22145c42b84190c660b6415b8647000e20a41c480c312ae1fe434346a386f62e3c49986e5120615fc32386a310651b965c788f5023622dc50d886301620aec30b88db1ef61b9250dc11b116e18dc50d88fd10c202c43924a1b889e0e644c98c3b09ca046c45b84190d82191c63d8833105204d44ca89f3162a320c42f84c31d0124ce1bd811b126624445c7863702362ff450d8bda97fb1b045dd88f30662281435b860309ca0f4a5edc8db10c600ec58f4bbb8986178c50e4b1587a629ae3018a04943718dc48385170b12298477e8c929267244445bc6c113751fe62428b968f6b0e0c2f3854e8f5f0dfc003471b800e131475545a189620f4a08dc87d0236232a16dc6bf0e35046e5c7863702360dec30a86170f5e02e416d872515c62b543bc89310ade) (ReplayFast.packedGroup 6 0x38bc163870518ae02d44b6828d006a1e343c78793155e26b44ab8be91c6e126472f85a500aa1aa427580829f0b24c441f8f209f0306140bf8d70860f0c1c47a4f7f92ae397c6924f3b8cb61e343c789ad12ae3d3c3558a7f091a127c2fb8d71031a3492729c4a11ca53ce632d8771126226b43c8883f0d560d1c6bf896d14fe2fa4095870b07ca169424687ac860f0c1c69fce27122100c601880da9a4b24947a782c1091a34fa183c8e9060e23d267ccae31e762aaa183cd25062604fc67c88bd01720c1c79c849710c50c1e05c830716ba19c405c892518262b8c55584850546062c34d830b183603b42474307912a19c47ae82b5060e0c2a692c13f017234927bec36d08593dd628c85489ebb13247a8c5e90d353d262cc8f749e8b1fdc27a4f2f924a3cba680c00d0172061401a803b02ea340279ccc1316b93cb623286ac9e2701e40068e2a9e1b19c458b4f0780f20362781c66509aa1ab277ecc570b4a1aaa5fdc6290cf619e45fd4efb93462a4a77ac62f05991abe28c86ae9d8f25dc4b38a169bcf106c6f34a1f859a069450f4d839d8e10645a08d991c7a139c1e684b11b0503a604b80e89daf20fc6f1c7fb0dea378c2124ec79cb6195275ccb4111412c5626c8b14855b02b41564ead833e07ca755c2931e593a963fa8179057d39265ad843d06fa0e6c7248d989d030fd42f74e79857226a273ac139093a394a631c0ad18c539ce27a807501ed399e033876f051d28ce0cb8a329c0f061c7034e6583520b3a72ac07b09e930860978c209ca725845f44e4f8c5219bc5fd4025804a0e3a714c28704dd388615889a89c3b17946284e0786de14d246cc05d0232043c016847711b137164d182ce9b770d9c5034da79daa00ac21e4d9d9ca61c2a3b2c3af0eca20ba6c5c6990d2e306c48f4d8989422e144228be898b30a9462c46f98c3a186437c485f92062e3c42f4d7d8fea3b7a6b9c9951c3a10f26adcb85108928860bf8a2118a535664858b8f970a2e3a1bdc833132a0dea694c28d028229521bdc96306f625025c7c8451d452e164ca893f170a2d365a682a91ce52e166bf8b85068e2e3c1a64d1d893a3d3a678c50b0aea300a663c3e11cfd1e6626a8798998b30e45214a7194e2292a64dc8110bfd320e0e281ee99031b7c3a581ba8ab71fcc418437b802a0a9418c8667104e20cc3be893f05f6292c1bd8344872b0e542ad4c7d9cfa0d1263dc6ab0bf617dc634477b89421dea62ccdbf1281314633886969827249449c8c12989b0ad41848c3d85ba05a61388168981f0a2c1a64c0b8bca35325fac57f0c7d2fc609c8ea4977b0a1c1a642fd8cc20bf25cec77d130a0bec17f850d062a35f41044b8f851a315a5c2c129026e1ba25a6cf1d16992dce15480ab15692d5e18e8d9e969b3ce415f4b1f850e2ce258bc6d70d312bfe1b389f312722fc457f4b15825e13c2580c65b05f92b9e3fe853895b73cdc3d886a8959b21344258995156f27cc7384a7193c62502537c17f0b0232442e98621118929ae1438c9a8ef702f432d877b0c46302a52fc17f1282278c69a4a1f859a068c76a4a0585c62e2a352c13f0c2212540da86a51365134628f84d093eb031452449bd808222aa4b2c0c7000d0b6e31781c705b6350a1bdc09706f5251e3398acc9277181c19d86ba9253121450049198bbe1532477c58907320de41e048e196e61a1246cc3f3099522ee1c48837835a15321dac3b50735163e48f88648a571844756451d8cea2a3a268c1cb0ad10f6640a8a8e86f704bc4a342db8b162a7a101c58f03bf11547ba41d58b4a362a08dc4191ef9010608d81df00820dec36382030082077c0ea837a8407138c19882e50d6e1ae431586731da6182a0eac6c70236138c0e3833105ca303c35b4041808220da0a6c12b1c5501060a68b8f0082046c0e381df09c6134430a861711d2236c05c8ae315aa1de4561896512522b7a020cb8f029a0b6c465811b03be1134020841907b2297c41482030c0607544dc864683ab10640ea87248407077c226841914be20a408d81c7162e080a1ecc1df09c6113430b83d905821de456180d5024e04cc43384bb051214021ecc419089a028c05889bd10cd080e22685671af614747878bbe83ab19d4787882c829b0b6c08d814d03aa185430b89171232080c47780b915c62b543bc89310ade259441f8adf1db60d8c2e4852b1b8a2412101c1d5029a245c08d81c703be11341ec88e1040610645808a7087b311342c883990ad22a2428e851f07a612dc5df42db87b20b6c47480b9177a12140ef866b0d7e1a62268c4530b220e6462c856885b70b6c0ef43d983aa2b640ea811b038e077c30a861707b223bc05c8ae3177a22ec3bc848512ca2b7c1b1869509a2238478189050b16145c4f8854a89a3114c2c883991cce0ef454485b508120f4a1ecc3d90c5e134245dc4e91a61134625c844d083218cc224c51f177d077e08d837b0892077c31b84d11176239c47980b905ca2ef424a890b11931b043358ada9177077c26884490236185c0e382e511d202e40fb8ced13722b52268c8f51176134446548bb889223a242bc1251545077e224837b0236053447b88eb0172077c42b88cc83bf053422481de90af2ef424a8497122a219436089f4906f23245c74449971e112446446af8bba1532224cb8f08920dec357811b0c22))) (q (q (ReplayFast.packedGroup 6 0xcfc20f830701ee12541d580f7067e107c18383a300f60ba40d1886c87470cfc20f830701ee12541d183ab977222b21d1cdcb067e107c18380f70632227415a831305ba01ec0d1886d038e22a40d9813f0746229c28584950cb62fa44d98eb910721a9c2b98802874719fc34f833f0daa36aa1a1cc5f10c903de07b807b05c612545dc82e110fe068e09f849517d2211449f86f71a22325207bc07b02e203da0c8c8971396219207bc65b036a0c6445e82b1059a028c5ae407b8d3e0cfc20f830700f622ac171833f083e0c1c45582af0d3e0cfc20f80f703460644440807b068622f43338319037e1e343c889ad0e42256446f83a309261aac2fa86ad027e351448583e918f50e8e18c8667037e1e344d686ab0bea04fc3ca87f30d5a13d4770840118f6351448543438d3e0cfc20f80f703460644440807b060e22ac62a88670bf20cfc20f830711560c4c1d541918d3e0cfc20f80f7034601ec18388ab032222f41d188670dfa256446f803b068622644a582b30df733ec0034343827e0cf66798c5283231a7c19f841f01ee0c1c45581a30dfa04fc158833d092e219c16482cb004e028c00381910df6226219ec69f067e107c18380f71156068c37e833d0d3e0cfc20f830701ee01ec45582b103461bf409f8799162a13d44ac88df120622641438dd112d60d0a481c2b11aee240c1658aff01461c7c57746fd86260c6445f82b107570b741588ce70591080615789a30599068e34f833f083e01ec6e584950cb60c1c455813f05c6068c27a820101020eaa100ce4d092a04fc27a831d0636196c4a68687108a24fc37b8763192a0a1c62b870b0dfa2c3406c80b3016e390c01e840118ee13342e782010471253618c88bd129a22524acc45717152536158894b92960b221d5c68712b23252084c10904a900c605b803086871e44390878f12721e344d6813f06860eaa0d1c4950cb626c203dc30701ee2afc03d894d0626068c580890e8347245454588330dee0b847678b0d000e028c0d182d0929b372c4a6407b860e03dc55f8f9500f626d44408b0110fd26d609f828714ca12544da8be894cb0a1c09f8a551229082e01d858303d901ee09f831b063a0c64105888110fe21ac43784950c861ce41578c4f106620c459386f70fe621e427a807b174d082e53280b3092e082c5aeca0f16b9082e105891494cb04fc18d831d0632244424a8a6510ca225c45e8093055e317c593890117d22114421893f0fe637bc5d3c6ed0f86125432d879909ea2e9c4e284050b96341e1b38ed70d052e9e2e88de3174d299624a865b027e190c532883310621bdc3f984f507b6341c18d831d0dda1f0c7c14dcb8cb606d24a6c94d122936361ed84f4957f22bc58088ac839f073c5d040f781ee23d2557c4c9155d257e545883302661bdc66b415b82b62db21d1c49701660c641d145f9892e02cc1d1c13f0bf103de07b8f931b160e8a2fccc9f12be17e21d1c13f07460d1a37dc287157d17e63ca87f3027e1bec2fc4d8b86260c6445e82b10ce20c24696cf8d1392009c0b18006868704fc633828d06850e8e3c8872107460352627c84f10d6272e0498c5e92bf1e443ca87210fe6395406d46fb89b22c544e587ef12722db22fcc4f50f321e343c78791135a24e439083ab81b610b469685f88747028c7c640f79f2a0c641898f9301ee0e8c24b86fb117a219415783aa8df7124c24b848506360c7418c8313027e190c41986f70ec6372c14582870e121c044af80db099a1bec42a8e6910dd257e18c8313014602dc02886fb10de1fc615782e105951bee33882b106121a6c0fd85c9047113360048df4874703dc7ca831906263e4c1d188bd055e145443f828709990eae33883aa8a2b0abc4d544cd8ce23b2406e813f0a2a13341a6895f01f1145633880b3099b21941d5c6d71b150e8e09f8643106620c437b87f309ea01ec09f864310621fcc27886a709ea20a449c88330dee209c4a8882f06360c7462b870b0e9a2c3406c80b71c86372c14386fb074e31dc1d183ab084a080428a84cc8e2f0ac418444cd8aaa188c0de871681ef3e5418c80f7090a3c3445e41318d3219c462740f7827e3e5418d831d06320c4c7c9820b117a225c60486711d922c5c06e8477123e133443283d501662cdc43f8d8d01ee04c438f87210e621fc473940f78dda1c243e18701080a03dc7a24d8d816604fc6c68afa81ef1bdc39b8d5500a603da59bc2af166d082e09f864310621fcc27a88330dee01ec09f864310621fcc27a8829127220cc37b882f06360c7418c80670e161d7458680d914aa390c7338f9703ae0f1c1eb820b084a188c30f87169f2f1bb43e18e67007610122fcc3a70bf13e564a6890e93570b844d54f8f81463e3a03dc07b01b12bfe2c08afe9bc70f5c1ed8de28bf310143df87bd0f5a1c2433185f8867b0cf43fb494d827e25326c6c0b30e3e1c8439889390f2203f4216834d068e35fc4b6801307c60a1c6c64f93860e22aa7c8c68f00913e3e1708f4c8f6316943d84f8d855e0b8c165498d8172125479787ef027a39544c646e58dda31a43e186e49f13098c2ab4307860e232a7c3c833132a2aaa557c5e30d351f363e6864293fb10b427a80db00f634b41d38405007a1bfc3e147938ce21a62382c36f0fe90c1e18388e881a7034c75140839cbe27f202ac65b027e) (ReplayFast.packedGroup 6 0x2c462c68c5c9603059c4b2472d87ca1cb257fc5750a1614d43fe868695eb15d46fd4af19b6e2e92573c5d10a612b4e31a8ac69583170c0b68522957f049c0244abd9e562abc66783d2956b225c0c88ceb17192a7e10186d51ead1d0e20987428de318dc378422b8cc208aa54cc2b11aed29de0cc8c0a916f19ac45b415b8cb6056a139c2b704e5198e020866294eb010462c4a6583a23d02510c4511b05133603784cc939701045b949b5812630920a1c1d10285252e0208ab492070abc07b48238a362b4a3d8c04117350fde1598f5e804b0fdc0124727815a199615482c0862303bc1884137826e0d32073c0e71221198e0998b7a84bb04cc66b40e781ce074404e890f04ba22ac3318a7f17d2127c05c8ab50c86188c15382a9106620a44ca8939058e2b7c29780191efe1b6a331c09d16fe243a12ec09d121e198c321865b104e26b43558833127e01ec274834504ba208a331c09d121e039c18c88bd05c21ce432188631052255c4818895142e242c47f41df82762952073c0e71221056e33186650c36056a073c1df013a21f448780e701723ce473e872681cf02740ef890f10fa039c419864283bf24440ef809d0cb621f448788ab0e72190c4318827106620a44d6893f12ae25b45dc8d7f14fe127c246894b0f621aaa4a5c3191c3622f42e7891f90062252406c9230231077e0ef89110a4a027432d887d121e22ac7318739104e218c4d68391101a173c2d288950d56240e4018a98901b398c4148957106624fc32d839112da2fa41f2848d1c361e666298d7083bf24442a8897d013a196c43e890f11fe19044138833105226b449f89570bf6077a156c49f0ba21a0a0efc65b07222ee44b68e950ba212346c0409d813a0ab42ca81df00f507d62ca82ef034a07d44818ef5153d1cee3648d90855b0ab403d86c91b220272156c09d00f6252c48888ff11562034285809d03a201ec17483cf0f32236c2b983670e76247c53b82ad0eee24c44a1883f16d63c2c6f985349297027448889b5117a0c644a581cf10c526d647f809d05de01ec6c788950f32203610189068f3302743cc8b4111b50f3e22f8f48813b21f403d809d0d9226d457a807b136a0274364845f169619fc4be89cb144222f43338319054a2b9447f87710eee06143be894314ea241c1e7850b0b5631647038535082610541b687b907961bac40681ff0bb5288603d809d13960aec36489b508be2d2c47f89071ef62aac3bb89431932172462849cb813a26d403d845f11560b8c7b949b591b601ec04e89b5132300ec05c86c91396288445e899115c928864a68e1d10c600ec6658e329397107c1c5495392a60b8c157856f158126d604e896b00f526c65788abd194d25ae455895d8d9233f24a6c4c10f25247e3ea86f5132a20fc5718aab14fe285c74a82a7055206343db4727868e35fc393814c8e8b196c53e86870c4220fc3fd85348acb06a45c6446f8e3e035a0d1c1330345027604e8910829b04ac6a8409d813a21f448f88ab08de3ce45718aab054e05c47bd81831916172453f8845127e0532237c8ab017221f434f831b063a11bc24f848d0e8a039c4228a7f0b92322c0b88aab0ef22b0c2b28cc281cf24fc0734745915621f447f8f7b155624c43c8883f12da1d1249bc80310c5247e1f4807a9007024c48f43e985c6200c63988ff11b63d841b383e91093206444a409d813a24423f2c03b03d51e1661c8f2907a51c9e3c28ae28d5304ec4b680351091027604e887c89b70034068424780321fd204ec247120e0b8c45580b9013a3ce45108ae315560a9c0c18f3b029b0d1c6bf896d0299027632d807b09d20c6c18e846f093e123404e828d18ae386c37685f70a221fac3f280b90cb61aa204ec46f091a127c18e831b0cb6027426d813b18ae386c37685110fd61c9c3f2c18302ea3c743fa8e2b082a36fa393c0b90cb601ec27486a9858e1dc44d68c2a89b711bc246831d0172196c03d84e9069a288c3c6878f030626b449286a915c61fd43f284da813b11bc24f85f70d4e0272237c0b90cb61a1c7a788450f1e039e4ca896d15c634ec555409d863a0c6c18c80b91b12196c49b813b1c361c2c24684130e4e1a1c41c884508de2654073809d15c524de1a68a230f1e060c692491f98be34dc5c642a184260a82485c2b11ac1091e43e890700f6244449b88ab048e149448f88db0af6242c45e8ae506323ce2485c989091a127c01d80b90cb60ad448580d70e3a1c7c39089ad124a255c51b8791058229fc1b4896d1ae21fd477e4247915602e432d897d11fe3dec1638931048e3ce43c8883f0b96174418d831d12da361c34349378cb624da4a5c1331ca524de40c8895126e27244f78ce31f1924de4be8dfb11fd247e22f85930ca9242e1438a2102fe0c4c16382dd16221dda481ce1103e9200e22a8e348f33285c2e9883f0ff62daa37ec59d0ca917e60b380068beb060411943e9942e174c0c08ae68757123434343a3924221fa10bc2830105068e25080b31c1501ee03d88f481ef0b8c4e48f8d19ca0b7203dc07b067e107c7c9407b81ee01ec7ca410d821a12d448f8c61042e094a03dc07b02e203dc4ae80a3190a06fa07bc319117a1a7c03d80f70626068c1d18171067e0ac41678ec90ce2310c58b43a3856205c448a89371a19068e18c88bd05c60ac40b882c881ef)) (q (ReplayFast.packedGroup 6 0x2b34228811b11562bac553411b883219c4263811b15e12a9e553803b15f5157e338845108322be432782b5174e26a42af839a95f73dec7198862954f19c4228841910d60ad460e89a906162a9c5df4af98d9236b2575c451083219c41128aeb098e2bc66d7869b1bd639e42908e8095d72f345758cdf109d2bae1438f5910c52b364558041013a0e2c43a41d594fe2fa41f2846503a92a7e1588980953304fc6e94a899cc238ba537c489121527ae15a81a515d5274605c8a3706d23dfa4dfc0a90dd5252601d8cf49217175c2e787b891c704fc5c447458cf22052137ca17031609bc42282830e8a24fc6a9471b81261c6c416c2b518121e12293cb8b09ed083618d831d142e062c4228745127e26541a68e2f029900ce019890e8403009421f40339222083410080330a4e1a7c19f884d105a0e6a396c7b70e59213620c8d99191e11c423d8029173120b636a89d08f33106415a839b1b32323c238867b00522e42293c4510401093e33d8632841b0804019845b15f2083410080330a4e22f43db83190082116c32d87990b0e21f44318b1708322d6c12780a31af627ac4b147b7826602c465a479988b60c64292839b10fa297c44a8b170f32218c396834504fe1064544824f103e20b2396c2a50632010432d878d0f1e1df44d6892512ae0bec5d2896314fe284c091846d014e1cb2293c20d040200cc22d82b50a4e145c20c86330cf23c3c5ae452788b60ad41cd887d162e2d7419ec41915122054416420d8402116c0198af9041a080422d88ab10fa00cc1718e35117a080419e8bc311290cf61cd83191a6a1e3448389ad0c722bc2106c20d0065080619f8527060e149c019869f067e080436a8afc8403149c019833d117a0c643db88d31146238c43a813f068e1e443908afb01460b8c10047b78cb61a960da88f4867b1a943db88d31146238c43a803b027e0b8c54c833d11191ede32d81b504062292352c6a511a6228c471887500760b8c09f8a99111a0a1c5c446a5862602743528903114919f624a89b28a4f00cc54f8f4711d20fa604e88ab10fa18e41f4890685a724fc4ca896d18ae09ce7178f1d014e3812106c8ab04070b8c48540338066244202ac0c3023100ce01988fe806f0c7418d8e2a80670b4c22884190cb6080c34f8055006e08345d3839b1e3221cc43b81bf19ee1e3c019892512ae35f4718420d85a6080c02a841908a2083413988da841b0b4c101803700aa1064228865b00821a7c10686ad09a636641cd8f1917ce19f45c5884e841b062c32d884d109624fc4ca8957068e38c409982a5181622f201bc05508a21a7c1898319063a0c6c45e82b5006e2e9c1cd85511e323094439813f0a4e213c3db8be71812024c1068f2b1ed51ede09f8527109e196c78f878f0fde32543a2886b1cce024c770848504191d1650b828b108a3c94374452781623824751403791b6114420c82730316302c058813308a21064139818b06360c74293878f0e3e0d3406880371ccd149e0be818d03161eda139c9bf0a1615cc50084850e8a2fa41b18d731089015632d818500aa09cc2938c2b11a9149e02a827305df00ec67b88f484e7236c22881850b020bbc27484f70cb6010420f8a6f108222f41528a7514fa23142868527094a2b347964055830a114432d80410d3e0c7418d8c4f174e0e4c13988d51e3e2e3c3c7805512da3e12139c31b063a114420c81850b0200ec47a813f04e6252441f828d1e41313e18c88bd11b600ec0c28e3314dd30e60588b5894df196c53786fc98573c7c3c781be984b21dc47982e91675302e22d86fc971705f40c6818b026602c41a3878f0f6f24944ab82c114fe3a5471c82a90f6d26fe22d880d90fa3c6448346fd912a218c25d86fc8f533d645c2828d108a38e470d46fd812636bc3148a5d000e030c02e880c89ef04cc0588ca4875f142c500420384062442139c03b0e421ea457d89bf075d080e10188fe849f12ec6d7420397160b4c34f833f08a2093c1018c0b11523c644364203920e080c43e424f8832114434f85510c720e6c5d388ab049e04cc612424f8736366426984510d3e2e9c20c833f055e0b8c4e086fd09ee248450f8deb005225941c78ecf03820fd41898ba5109a212c49f89570692285c13f88951466093c0b6827297172e2c46d4c25984a22aa5c5cb8b185622aa33ec419097637ac0148007071e350c049867c98570b4c20c84510d3e0cfc6058c259c8a218a5c5c03b1715302e2288a04971704cc32d8cf517120364146871f12ae2e2c3424ba788a210647754b9b805203225c6c65b15fe2fa41b18845087a1bdc7204b8b9d2a38e45bfc5d11c350b4e1698a9f80822dfa420c623118a29f42e5846709490bbe2c083650ba22102169c2ef05a6239e45188af114a1a9404e42d385a60bbc34f833f16fe18e45c58a9f11cd2e2e48886a511e90ec62e983b085a723a404e88ff10fa244430886131ec23244169889485df2e2c5bf863908aa22ac1778e9f120d2e2e5bf863911d222ac43e890707d224425bfc09d11d1093e012838f07ea093a5bdc6711a292d362f98a8e826f0a3409b47998cb601045c28845109a29fc3438e390d560f942d287b3169a24c43c8879896e712fc1e94a758cce29d258bc65b162d14ee21c853b0c652d7631486790cf62a3c21c4b17890a12ec3438d5b10c5) (q (ReplayFast.packedGroup 6 0x2b8c609811b00321fd41ef87dd094e118c63083ce80f300cc31a864310661bdc49f813301660d1c1a680db063a0c6c03c415b87ce00cc31a8643105224e4419893f104e26b403d84e9166e13e4431889509823b0c2a18345068e0a0c03e812b1f1e18d40ad87690d59150e158867106260c2460d821f05c20b7227cc95f00650f9e01986350c8620cc49f807b083e0f9c27c4527987e22aa27cc67f117a0c646538347024e3574260886287cf00cc31a8643106626541f384f91156225443e817f155513e61f380330c6a190c4198995105222ac43e80b91826387c2428b7b11fd0f9e01986350c8620cc3b1893f00f60f9c27c82b10ce2225443e8863050e13041a28ec30626172460d8f2b0612123c0fd85f489f30f9c01986350c8620cc49f8133112a2ef443e43e7806618d432188330e6e1bdc49f8225100621f4431896d1afe04cc059834700620c4c18e8ec90e16037438180f501f20f9c029426f84de341429a8e470a6101e603c8e6688af045c02f805919890f3e43183c381260f060038bf718010ebe600800686ef049c577433d854a36fc4b1430583120b1a177cea50dc50b4e2968a7e84df12346b641d796d608bc6dd411b8852188c4a54107830a2d5429a40c98c4214da022c0b3139e0d1a019c90f003700cc78481070066011434f801b162231d200dc107083200cc22e804500361a7c064859318de3cfc72484c309621a4c3478dbd07a6350c40a40c9808a00cc00d810708ba046c37e8419056a26a406484c704fa3b0c6d785b7012617ba064c2b50ce2075c291800502da03246f38ea683af0ad41e885c31d4d046e00d8107006611744e989c9055e3e344b2841902ce2d7c3194107808a0cfc2af803305c631d4474856b0139011600d803308be1b2402289d31001011622f84b91b5218a4336866f006f10e41bb83d280372444019869f067e006c022811b12b22c4419f80450066006c34f811b0832115c01b827d1eb61b54083887710da21e40eb81bf04de1cb4435820d9dee22f20ebc3130632083445e882d10d5041e019827d08ae106420f865b03ae041c0df878d0f1e1df44d6892513e6255c5f4848516b637ac6d780a306c60b4c45388fd04e6010471b85f70d550b4e5f484890932196c019839d07623a5470f88a9110a1ecc1e585750a1617ec049879f0eba14d445e81870679041e079841f0cb6229447988f1008206141828af50aea142c2e8888f1402210424284b314ea207457f83d3117a0a8c1b186790432041c18741d7883200cc22b8f5b04fa0c4c18c88bd056a3cac1e986790c6614840034037808a006c62d82d303ae21dc4368879109e149c751849d016213dc7a7884502fa06343c789950e6e00dc64a807301f90b4e00d833f00661a7c36a41d78036316c02280330236106432d84570782075c429885d0f760b4c58241d78236106401984570d3e0ebc73a8313063222f4177839303ad0f06478885f114d075e1d78ea3093a20e44228951127e32540eb8d591151075e31c85750a1615640e981d717190ebe45288f3170a06142ba850b0a850bbe15a84191b32323c53c8c2282370cfc553809d0082239a022c01b0066115c34f833f1409006e019811b05de006c1d784570b1a375c1cc804509a21eba00dc41908ae164c637837d1e7e3d8c21e84f900360f0a1d7c03305de106408d8457115625f443e8041078223fc7bd8b17075d0bbe400811b8066115c177803308ae046c20c8e4513923e344c380c7079e21f447f8e290f33001c39dc19711290f3e15782e306260c6416e88bd02d22ac208dc2bb02350f0632d88ff1ef60f3c45e83190e5a29c44b68d7f1a421dc44988067135a20fc40b86ab1d2a17f2022c3c1077a023402284f91ad51bf64a688bc8dab1b5463742d3830a2184285857505a6150e50088451d0513de75180b118210fa64f18bbc879f0f3c27b826f0df90f3e169820d108a1bf453f8e950ba21ea219ec3710a6a05dc104854285df1634644411b91d200cc48883cf07d1037e33380df09b229cc17d4033921e00cc34f811b05de1cec51042ef823623a404e863904072844483411b90fa046c3cc80330d3e080c228884d11ae0cf445e82ef1142235415287b71bb621640518a48909b046c01982030d3e235c22882e3109a38d41cd48d788a21b2425c8a910d31080e10188008abf157c553480191d2157e4de809c8407046c46d8203117a23a44d882e310c63e344f78c5e823721f43cc80330abe046c45e894d1002236c22889f518b62522400c2af1001046e4728abf08a2046c46b803b15f622aa472c2b11002114420c8e2113922c046d348019ec2236c47f88f511d204fc04e83670c2618547c6880101461bdc577455f80661b2422a855f117a257447284191791239627488e511b626444b5455f9b821b2434f82e30abe2b3255fc38b11552a9e18388a294e306144a048e58cfe228c47287b7030a192455f8a70929b22ac47a8f7b027e29c246bc8a111ae21640c284f68f3300cc34f8319117a2a9c3cc8d8b067a2baa3ccc033063222f4553869f1b16253419ec41908a219c415a89a90a2e0e6c3cc84b9067925364de809d067e21d445183070d92253470e885b111a04cc0588a6a954f19c434f8aa71b162bac228841915f228861748a2095d70cfc455873b060d2a9e46d8d8b0626) (ReplayFast.packedGroup 6 0x56c3438685090a242c0a18895033a21f20fdc6bb120e07ec301899683c3198420f81e1069a29543c786150c6e255c3e784e30d0e218c24281fb855e241c59e893b10fa248c0a1410982b609fc157841f10c6085c44a819d10fa0a340a1856b11fe2c9c0d58108833b0b84767819d18be0b420f0c66109c61aec0f0882912ae08143438685090a127c2e4882912ae056c13f841f10c6085c44a81fb10fa0a340a1856b124623fc13a81ab049907ee44a82e11d9e0eba0f0c6430c8e18dc157863d120e2cf4136887d050e0b6444a8c7f1aed076e09f8c9514aa1e3c4ab852a837b050c4374191801622f2082c13f092a20c43f984f51052255c419893f192a056c343882b0102197471f40a9815203de03c89128153002c45e8313121e157c05480cb9032198447a8895092a256c6c240b78346218a054c2af135621f2050c6b7088e274a045c4bf15b90146003803d81823992005c313001600f40938133027e01e420f88630562014433f8f2b112a307453380590142359c003811903522f9446c808b12fd028602882b11e563074184821918be2dcc4da403d80f216cc01e40838b061f9201ec079007a244a02dc0c1035e0b3a01ec03d00160d0409f813b0266049c431831311ea00461588f2b061207ec112841f09c61aec13a85c11766182c002816302da0f4c2a8806b07aa12fc02d840b09fe114c0418647106620a4418876312ae1d9c0ad8e5f0f5a1ee43d187bf0e0e00442e486d507fe101c46d887d06c600ec1d640838ade0e344dc4065893e097a01ec00b027e04cc093831300f200f402882b106120f9c2a180650abe0642028c6770cf219ec47d889b10d20f4c04984bf18be26d201ec00b027e01e4189803d056219dc07b8916807b089415883130612019448782e305ba020c01e4011846e08cc00880508107170410f403d846200f2005c1a3001500f660688f6801700f41a6878f12ae056c3ca87f300f20284041803d069a1e443a9800b05620c4c03c85b3061201944878f8d0c9a2724051817112a5020e01e834d0f1e255c0ad87950fe6002c2e1831300f21bf404180a1892a392c1d581251cb1020e158830900ca150c0f0890e80cb34b448b403d8b860a1c12d828b04fe002c11282f500f2028403280cb02b6397c29586870d16020c30c85d7045e0494726858d0fda1fdc3f780a9016e254437b883b01b2242c3d686ff0ea2204401e85ff07520e842aa8229037a129a065c8430fe6215c725406585620c4c20f85b31226150c185830903b6028c6218065000a086c10e80cb00d603b408280ff07a6102c04a802f01a21c7c49c89570d0e1a2c30d85c919aa10aa032cbb300c902861128313092a123424f85b31226076c1d182b10616028c18481fb01ba035438e871f0ebe24e436e80a08a87240c47b40a19cbe028c342861d0c36028421485430026006411c45438f721c1c49a805102a608e46f683428747089448981db014638220edc2b10b660c2466e82b10b660c245d981db1f1a0e8a041c15b0106097e2eb868a8463193435a41e18c9a293a0edc2cf00cb359c1a186c30d69002e2e1831300f2002c032825b04be0d3452a8a190f1e1e4430886151272255c39086850d0e175c2e981db069a1e44390803116461e3c4ab8a550c221a142e985d71cbe056c3af890b0f661c1c3cf805106e608c452b8173137d076e72f815b0dfa1a4c06d84290f66003c1d4879c8017170c158831300f2002c1a68a5514321e3c3c886170c22184c4ab87210d0a1a1c0ad8e5f0bae150c0188b8901aa07840ed80a90b0a16ce33b89128b0b0c240fd87191269150e0ad82f506261bf44858789064e018c34980d48017170c17a831300f20a2c14385851072211441f88430dee1d8c37a89a70c862a8c30b86110c26185431b8121024a150c06c80d50016028c05487010b66127c2eb842507c617d22d9c2b10e020c240fd85b30b9e08bc48589350e321d440de45b385621c0418481fb0d1e16cc30088110e0617ea2c2c15b1cbe1614343868b0c2218642eb85d3045e08a43218827106620a441589510dee24e406c80d51e860f2c3d9800b094e1d3c40b879f06e606f42ff83a91ed1161637e82f506262a8c09085848dfb196433b86851106174c37e4585893e397c0ad82b106120f2c3dc81fb0e9e201c34980d515921c7438f8ac3127220c432186170c26185431b8edb0e2210a40de85d3045e057c78a85848d27127c0ad80a3016e1a4a380c6770fe2220a349ce5f0d261b7434246fd93d6241236ec87d0dab27ac5da46938c221a043218a150d1f1b7438085fb80a217d6158830903f637f411c45c38b86068e0d1861b1a55170e49b88948b1b283c3f78e4a8ad7056c74a89c5093e1744345455f8d86293a2a1c65f091a1d0a27cc4dd078a1012253c15b14d2057c49a43e79f1a2ad21e7cb27103224021d5c95702b61a1c345883b0cba0f8437342478cee299a0adc65f0755039e1238aaa80f300cc31a80e7006618d43218833132a01e4293851507cd01e601986350c8620cc49f815b00f20f3c1a2834700fa04ac01986350c8620cc4ca88ab112a33e41efc2830dd10f3e03c815b063600cc31a86431066265449f88ab112a33e403dcc57029a303a03cc15b07ce074433f80330c6a190c41489391066265403d84e9044a01e445580b91556)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x259450f41fb921e076c4e082e910f9078e509896712c50476174891111fe062c2288419133a20342b7811d0a1624a45ba41db800623a20dac66b056a0cdc55e41a38f66197c71b419d8fea0b0405382ee8323174c0c5829e82571b0c6dc411d8ade165448888ff176a062c46240f7831a39ba073c2b51355028636c86b480f3045c0428112808b00fc0cf802c802301042be83670c8a28dc414400381ee00440998003008900f649c89f88023000c008803d017201e435e8d2f121e04fc0734079802201e456c80a1023a00f445e8ae50ef22b0c58788f481430cdc05040cb89263df2024c1fd04d100f64558863023a01e40088ad90006012401e82af1a5e078c09f81d1068e1e444d386471cc630ec065812b120d00f6008807915b21a6425a81e311ea074409f803c831f324c47f4049802201240b9c6bd121d04ae28b89cc80930abc03c8ad90d321a5c7a984b507a601242db86b30c66110c4e9890e823b01e400886bf195a218a008c0111221039e73e83468023004420f80e7081d046e330833c81cf004407388ab0236039c4558003068e049c76c898882371e3c4928ae5117a19dc19b855e81cf000c45580410172243c0058c7d0c8639f430e82a7055220cc4148347132a24e44ab812b02762aac08d868503460064073852f17461d1c0c7828502990046488801110c6000c0c8811d117a1984352411d855e19dc19b830913923e340b18c5e8117064447a402f92c21a12008c911121e00bc00888f4805f000c08e401190c6107c0b981e3005e022c008402f8006107c33b81db128e050c09384fb068e1e444d38cf50c8e398c01782d9187623bc483401189c6078c20f8011117a07ec7318833127e348468d819c8023138c35d81e309d21f6c48f8275050e248c035806d002105ce20f81b503c6022e0e8833706762f1449181430116121425783d3117a05cc377408b879a022a0f1ce6910f906d62718003083e293c35c8677036a076c0a18127068e1e444d38e6312460786303890683b712fc4a341b5949e19cc27186b91d5e0abc0da860b12462cf41e98bcb1266140a0dac2af04f20b74170887c8347056c0328e5f0506271208ec13f036a0d1c308890d0f21020e27486d6800703dc03c80030626020c56c86bd014104160bf8cb6800701e40418ad906262944001813f11e9000e0d18003020a000c03c808315b202e4189811d0e3e1c84492893918261e443938aab15c62b9466d8493092e0d341518623054e22f4432825b15be3cac00c80e7126a1db43c185a3064e0f4c0318aaf1cda240208ec11d0005068e189807901062b6452880030172010456388f6820b02e402080790209047605c80d4821b0a944a541058c86252c52a8833054a096c37b80c11cf62de2065c87d02e630ec55783d281431ad434c8c1500933d4c34b85b507a500c624280488007020c018800311550146209842680070c4c03c8ad9000604fc08e400386260c5418b80a10a2a01e456c8a5105ea000c20f833f00a2053c6ae84850142145403c8ad9023a218c43e80b30d52041438780f90fce038c26e825d19d213c2028c2af0c7a032c01e83d1096a139420e89cd1aba1a6c24180ff059e14fc0b380510bdd00f631e80cb10fa0abc1e9817314320a1c44a8c61007a043434d417390fa18f42b7857904da0b6448385190c062fb2086c895000e1e640868a26823b294447a40a180f22b64050890e821305cc0db851281431af405040838006244202dc1511de500c61898003010600c448888ab117a0ac44d580a90d7a21f476480dd11ea04fc487805b10c602cc082810880b70ac418480cb0f0a243c43e82b11812087444a8007050e016c1368a188213125c07c41058e661cc439089a70f1e036c69386468197243c43e8f5d155e22541368b4881530c2435a8f530d321704728408380620a2452740318cd619dc45f4003800603da005c0b91295000e00583f1006202e402080790152252c5db86430c3a0a9415382a9093e20cc41489950dee1d5c49c89571556030408d8685003214bc36f800317461e043a4879b064e0dcc131825b13a2020c0c740a980620c4c05486590cee22f45728931107e1a1c2428629121e1b0c271845515ee18ec35c84fd0ac20ed2060c11d01a902a6189855f121d00c6455800b80f2244c018800b015222f447a8315062e04140ed40a9806202a432c862b0c4e002c18988bd062a0c5c4a388bd0e7a030443e83d5083e03cc25f8143024e248c06580b70d0a17240848a190ade15e416c80d997da241a065c41f0286049c30389070c6e0e4405b8a550b920422060c2e11d9e068c003892110c6030416640b7908a20fc49f86f7134e0d3406c81e30c8d00c60f080b7001622f401880cb10f900c60f080b7001622f418b8315015219cc33a86590c560f4c47b887f07aa04fc24a8687108a20fc421893f0dee1bd43f98c9512da36140188f4309ea39dc384889703461b8c3de8153080a0d0c21083ce840b35a444b41e1921e06461718d96816f0c4c1708ecf121e2e8405b40a980f2244c054863d001619fc189833f0322198418a8317033a1b6435b84d311ea04fc33e41db8c86191c47a86150a5604fc24a81db107e210c37a87f3084a13d41eb83a501022d0a0cec1e1027604cc093866109c6107c43186ed03f618dc321882912ae) (ReplayFast.packedGroup 6 0x1aea064c18b01911c0e2508c128e0305fc6ea46ff8162172c2e880410b420b0416382a7031a14b449a864109223d3c41446fd8cd60cc436086b68ddf0ca415a83088dbb040c19546d5816228f21bac375002e006416246c3862e0c546ce8a128d7f2f1c1ab46bb85de019235cc0f70f651ac607f832a8d5b0d841ad829d14891aae1738a828d53146c352c2b70c65108e414861d08451a4e33886cb0d311a3e498883f17290b4e020882705a61902344ce2d058d19f615282fe86e704ac1b94305816a0c12332c03b1871198e783863b9cce09cc37440958cbe1224341401d803a02521dfc32d0cee0efa312c0c705a1186e24b8a0c8c2f19fc7c840e7855e19c418480e71879181e5e3836086432594165404d8302013216ac3630a7102de05b82d5193d085e2bf82171631037e19080de80ab017402a46058b9224aa300c5c9186917ee66783890bf32a541e945f59ad235322e1c68714de1a1210bc95713e6060410b45c18afe06045de878f13e6255c10b431b88ce18920f6c13301620104545866312962954419831d06360a9c4ca86f7058e3c4c06d4081818a1fc201ac13d006a13d404081ec8b7b0df46d145a1814e19922c6c0411f0e190228bc833132a0a94571882912ae209c33082a50082284c74a868507ca129429484671309056e28b8ae080cb397c032815b0f65161602082a50cce26122b5ccf10ba627fa22bc0ed022e2f8c22b45618cd6296a2afc6731da21ad22a1c6730c0914fe1be804114c215342b78171166914ae2ea823b07c614e2291c6290cde19b43f083d28a3b00547154513918a1be431088e089f31b2435e84f88a07030c1c4844089ff331c29a44f9860e2342253c22513d2300224fc7fd19e1120e32e85cb0d05115605984a1088604d438f8cd6888724e44ab8c4083ab0c640ea442b858e0afc05186211c25075632d80330c6a209c4198829135a24fc4ab8ba50d5607541a242b3883218cc1598dae85a71dc441c82d3057d109e5ae89a082470c8417d81230d5910762e98d06881f397c34584990f65102e1528976865725d4109832a87ef04e41a643f19d9615321f3c2af05c22962064c5d3142e211441f89950ff6032415f43d7898e3cfa10ec21d06110f3e22e8af284c30c7c17c82610d550ed668c8754875f010432143ad941219021d5c0410c810ea61e683d10bdd0e8e2288dea809b04d424e85d30cc21a2442287370ec6012c026838f83fa0a04119438d9c1a10fa1b9ce5f1c6d0d0e2c08c02868312745fc422780822ab432140b7827e127416a8bb9192a096c05b88291062255c3f98b951c1e13d40928081154502de05b822505aa325412d849d177204fc321861117262fc442181250fe613d40408e670e1e1c2453687e70f7a13e205bc2d5192a096c24e8bb9027e02dc14583410c86185c3088b9317e220e442281250efa1cdc3878aa30fce137423682ff044e03ea1a0c2d5192a02dc145825b093a2ee4414883112ae1fcc5ca88571c1d02de16a8c9504b61274189813f016e20a441889570fe638e434586871c1e13d41ed865d024a338205bce89110a04fc32186371726224c1578b3d016e21aa16ac78f0f22255c4d38b930c850a6e33887c084eb15fc31a86411052255c419893f0cb604dc71c8b7f1259085e2e98ab28143031415780a1059504460c085d30762361430c878f13e614da050c0a102220b8c48740a181420abc335869b04ea085c2db89a0842f085c1e94275814219ac34d80c504d310643f04217855e260406283cd083609a454a411181420abc0628111042e146c20c843f0f8e147431942178222028406284191b4210fa088c21705c202845d880c5083210fc21d844f004a0b5414d800507ee0e3c1e6834104ea0d0c1a0827517b60a1c50c812702210a6e20c80a1018a10fc15780070056260213ac899112221ac2bf8647106620a413a893f12ae0a7c14d434390f221bc44088730cc2174c2be8b7c8683233c44488b1118e21c42e986610afe24b43098c90867b0a1c6254327850e21f216ac0a1018a10fc54f8a2b005617e214fce951cbe224214dc88f1132221c690896d0932122468d89c484eb20cc414893f12ae0a6c47c827511310a6e343868b0cc2395a134c2691d410a2650389f31052277213acd851101028620c80a084d3251c63540a1818a0abc5a98f8d098a12cc25d84c717620f4c33986330b7a0b54050425f8ce637a20b2c16102ca0b7212ec2af05be0b7211bc18503d9085e20c844d1c89067679a85fe825706740c48e2e823b085c08e812b121e000c43a86bd0cd63d5434b86990bc2168210bc12b121e1af40ed82e91381067e6288db50d3104ae43e805b842e067c0ed8911121e0ba44e0899d1cb636643588ecf09a6114420c88bd0256047419f866100b6316c47a89b3090a36ba02dc2e91382267472d8d990d623b3c22884191c7a385c6d7848503c6028c02d8ed4833f243c0ed811d05d20cdc76782b51676114420c8e3d145630242914045833e01747558385008a01aa118c4b31e3508a620d83d28447177c7ba4217921e076c1748e1708a210644e0899d1cb636643588ecf042e22aa02dc05d1cba016c10dc0690536088a0fdc0a31c31047643e890f03f6076c50882e91c2e0e6c22884191b3238f43588ecf042e1af4488889511562ed408e4217855e)) (q (ReplayFast.packedGroup 6 0x1a1c27a8e770f46197c1ed812b1ae10a3e09f80410c8620cc37b89951052255c52a882104b6126424481a3079604ac3b78f07051d01ee03d88cb0066244a047c29b00d6023c08a407b80f6232a183ce8b151503060608eb280f7010447a864310661bdc36b807b10d202c4586407b91ea01043218833127e06fc1898307063a04fc36b87c1149618f40f6885500f621447868c0912791f060f688668daf0c744888913060e131c47a80410c8620cc49f813f149618f403d86d7026101ee09f80410c8620cc49f8b57037e295412d807b0cc7010409f8a550516190c41986f7132a2c3405a8a88863b23d4465813f0082190c41986f7132a20a44ab8a551042096c489831d0f3a198a35cc6b91ae11efe4148957106626543df45d98af218dc30e862114d21fd41c8855710160f942d285d880fb01f43b6814d05211efe0c28e228acb031c2b247bd853225523ddc2b51da601aa0f7c1a1049a09c40f881ef0b2e011a39ec059179d01e603c8a428a2f20cc28b877484a708642ef82528dfb255c49c84a11d310b3615782df05991bc601d8acb18511bae0e587d68c23184430c89f68dab174c0c585710a25079613181e48d83099c2ff40bf808202fa352c9cd151d10be1be8d1f085e10fa302c1d1023917c64f086448bdb0b9475b83290bd70d6c14b8a9c806f24f401b45b9973610ea2cdc51f0d4910ae0518a94847b26544f9842a807f18cc54083090ac6078411e803f00d504a618b8129068d06d626381b48b271f6c3cd8a2a88ef177450e442386f2164c2a342f185e21cf21a8c2f11b550d3e5e982dc80b709ac4e081d10c7a0d3c34f86bd00b63af21a7c26b133a396c2288e3d138218f44898ba700663aea135c1d10c7a0bc44658033023a244a0b5c35b04d62a72054c0031d7e389c74d4005815222f402188cb000a05ac16f88aa82d705ac0b6c2e7121d05ae48880410c0a244a010c21501263a9a002c8cb000a0084003816b07a617c433d82150ddd05ae4888005145e05ac4558041122617241fc83f50d8105ae16489a30f3208942f64043917a232c0548005004224f4349890f0f26108c2dc804308ee147c00340438b7224f434987930ce228bc2e480070a4a243c0b3816b02da147c1848aa1148a0d441a78f7b03e207bc021859a8b73353c47f4423815222f400284228a8328bc4d04477945e1724550817105920d3c17583fd0de221f2211ca2f0ce226821fec671079b225460e8006804316e42dd86ee800b232c00280210b721bba010c00511960ff419484230042009c23b83cd064217c223bc00511960ff4194830d0846030c0774423861a17ac21186310f8a1f8423b83d288470c24314854087fb19c4377432196c2092a002c0051226232c2dd84230ce224f43498793121e13b415a832915520c8445583fd07a6106c40488630dd617ec21f837f13721b52375c5bb127a1a4c48780a3026a2b4a1fec5bb079a0ff42f4821f01de030c08c835505b9108e46585bb0bd60ad419484230dd517ae1c483f50bd50c8616f83208dd724442e483a31226251448746c1874624ac48740a9919602a445e45418fc20f4c2f58be1135d02a619680a888470fe472843bf877e23d2054c67711962aa405482250846244437e847d1e2d108e465869f0fb602a411e85b1121e19dc52e854111ea2aa415a8c1b0cfe108c45582df1aee3b042f583cd01dd16c61738ebd1d6d15064b98bde88471f6c46580a9047a19dc60e8a5d056a306c7448863101225d41e98007047e0fe402a88e881531f6c15a8c1b0b92225410f8f0104ba1fa417288ab121e21f4020817f015224443218423044d02a633b82b50d8202a218ac041055e22aa091c3010b0e152a030c2a5044a0104263894b0246190c051806d1066265455d840b10fa23fc66783151c9e2abc4cf83d30bf62a54030837d0a8204640238007178e0d5451c4315898e26ec2d8869c83bf010418a828b03bd147615283b582fe2422091c0410c860a944a580b5014e20cc4ca82bf02f21bac3db8911017223a40588863104e26b43be8315076a199c09182610a391ede41489570cc21a14509822b08d6242a18ac2a50082190c4198995057e05e449f894b1a42147418a828306891ebe49c8d7500a23d0c49a44d9870a3de208fc4d9023e13c23d4c44f08951e8e74a85a11d0e29a4343868b057e1aec32f817d1e4d1e7632d83728aa318d401940e78aa2039a3cdc5511581056e0ad890684bf097c48344498892241a3c4cee5120d1e0e5a589068f032cec48347699df6241a3aac55118991d4e4d2890685b70b6c48347258e4a241a268c4d1120d05a62a881688ea33894483474f99da241a0fbc1f7120d070e0e189068e933d5c48347479452241a3a1cdd7120d1cf66ef89068e63334c483472d9abe241a393c55110f51c8662389068e3b2fbc4834719950e241a388ca93120d07360e689068397072c48343998732241a301c603120d147e28f8906838f071c483459d8aa216722c3c587120d162e2c589068b23164448345898b12241a305c5510c1515b62b689068acf159c48345698ad2241a384c551123515762ae89068ac7158c483459b8aa2166a1cdc5510735167e2a8859e891b26dc4834051891a01420d5c1ab0a32246235dc0b51b2900fe01f8eac817f190c4a58833105202fc056899512ae) (ReplayFast.packedGroup 6 0x3e042d5867d05f2048404b86e081cb061437c8a71054a1dc43bb877d0de61d844a18237046608ec735852b001e07f4266806f062e32fc07282fa8aa31ab41ac814b1489123e02080f70a520aa44c2809b0581108e40985fc86ef0f942d28d7086ab192434c42759d2a09d203cc67b01da01e2174c4ad097a0f4a164ca8b12250b1620d84ab1239029607080a501f108d6157863280f7134c20c87a880c30dc43cf87b2801300241ee805280470d8c215401b8cfe2b6411a80230c7a006c03081a50b2a188c174807a80c308d44d1837700c22a6c11a4061915621f411a8061004618f456c801b09f219c445e82a50cda19bc1e983551b8e05c41648eef10a202f416287791586214405e8cc111150b26336866f07a60d5416488db1b8e0184011863d15b2006c27c8eef0ce222f455d87791586218c6f083ad8a0e364a1c3c01b11950d560118dc70c4e108a011c23500c22b64338802306aa001c0cd81950332232c00188a3116a21d452f888c86ab19b43378ad900460f4c6e3823502e201843388627070e06bc2a3856f06aa00cc2a88641000620cc451877511690d5645888cd15d2227a011c66f0cda008c1e9435381720eb2011c731100601842478dc7046a05c456c86710fb620040118353016202e442d43538c720d4c2bc8641106620a44ca82c3054a22d442a84971e5d0d4e47588650363125c09a8f2f182d008e0b8866f0ce23bbc30b8127004622f41528ca280473bbc1a98355099207440518165102e03c40d88023022d200624788aa8e63200c030848f1b8e2b643388a3f0fb61cc440388ad114218d42c1863f10661bdc40088531dde2ff430b480195b218d403088a30b062002403cdc7147e1cc44018061046a05c4338890f100e01047c38642902f13245a24807916a234c15289088ea7071c3a94803846a27c4247886d10fe2b6411a817100c221d4338886f054a02e45048a8a8fb713b43ed45f182962f3a247c9a3046b19bc3368525091e018456c8235006617c440184f90cde19b4313854d0d3a0fcc1e944f98d9613e2401c235121d188e4eb889f06a222b22f8cad9046a00cc4558b311392233211ac235115619bc33683d30c4e178c2a4856f0a9a0d8c0308ad90c6a19c44018b4f0c460a942f888b49007189c2f1854d07e62c94030866f0ce2028c40182a51616201a406c0b110c5200e31385e30a9215bc2a683f3164a018456c86350cde19c43208833132a200a403c8b5017a2152401c0a301622c2c571885a8593232c03081da846b08d451f86270bc615341f989de846b28fc31385e30a9a0fcc03086710cfe08d434e82c916560d546ae42c9846a0ddc164800305c221c21bbc06111d10b2656c8061147e178c313854d0a920de41f980a30ade18d433882350d3a2994164864110661bdc00188c106ee185a164ca3f0c4e178c2a683f315b201842a4856f046a19c434e8a65164a22d446183190c8e20cc49f8c53111a095413f8344846b18ac16440618cde19b43138a8f046a200c2b7880d0cda19bc547867102e2205c4038ccd103201844378ae910d90186336866f151e205c666880d103a0184455481d947e130c401856f0cda19bc5478629087e232c3238833132a24fc0518171058e19b43378a8f102e2b64338889d1a6a221453b80069033203456c88ad0066018446648038cda19bc5478802902f19bc3368629004e0f4c261843e901b19b43378a8f0c4e27c411ac2350a9901860308817100e2032030c66d0cde14942478a8f0c4e201c314893d087e1534013867110c622f44878061000e29dc44a480d95b2203440c830710fd2036336866f097213b440648198cda19bc5478627026a371c2a681710cc9205e336866f151e18a449e843f0146205c33888191166043446e48198cda24f479f48178cda19bc49e86cb101b08d434e48078cda19bc547893d0745200e31382350a8d20060598db10c7d1ebe4ab89390afe12545b68483055a1eba3fecdf91971120600188ca88f311e44c7447f88fe120431945eb8bd60d622adc0a305a114162ad84f0881b10340a585048fef138c27e43bd8732114c1de47ed88a2322232accb30ca91a965fa882913e6041a12fc41904be0c0435247e78b120c0453047a987321ea2280c501012213f23f2c2ed0fbb141c32947db897a1a72246cbcf06b11126365848c8567112415947cf89c61aca3e3c0370f8312e434c47a38cb630ca130c66704c11dbe19f8f668237010408d46d185ca181a01bc459006d192625c8648813b154404e44e989d21b42230c4e908c105462748150899f13a426744cb89d2132a36cc4e90db1053e274814e89cf13a427345058a0a23d2280c50111e913f627e88f48297052c47a44df89be23d2257c4af11e912b625688f4895712ac47a444d889a23d227dc4fb11e9114e22988f4881b103447a44e189c223d2271c4e311e912de25b88f4897f12fc47a44bd897a23d2204c40911e912ee25d88f4828f051c47a44c1898223d225cc4b911e91b3e36788f48d8f1b1c47a445b88b623d20a4c14911e91b2636488f488b3116447a46d78bba29822b4c5e30e6100de314866d0cde00da22fc3990ad10f6e2e4892e863b117c47a407b9d6a2ccc32886c900f50a6e1738e14851f1b2c1a8412b827e010432188310fe620cc4148957132a2954410828f0d16))) (q (q (ReplayFast.packedGroup 6 0x21f400188e90082023446d859706fa18042a7408d82e2149403c887d0082190c41489570d0a17240ad85770082190c41489570d0a20cc37b8995104e25440678ba90932122403c8373161a168405a83770db62dc40aa40858cba01e409580ce80f30cfc31e867f019e1b6400188e903a204ec08388db05b229b441988310fe6051c44a807902e2021456a80a3029a196432d8661122622f419b86b709a60234431813912f5053608382d9010a2b54051807902e2033c46d8a6d1066051c44a882912ae209c3be81d10276000c474833f00821a14343834107ca12244318097117a0236049808d000d021603c80cf020e236c53688330dee0af45864079819e041c46d8a6d106626540a388951052255c16c81d10276149400188e900823a444a082c70546187453488bd01461a141a08485091212642e4886317f626d46b8809314ce168c03c8091010a0f4c26c8006820f074409d80cf020e053449887911b0905360e8813b020e05fc00188e906fa010415f861d028e20cc42286411cc61a142b785c90e8d051e067893f1b0904ee0678041057618f447f826d1ef61a94320851307c220cc41485cb132a255c15f80190fea068a083c895000623a41be810702b2218c25984c507a614642ef8a9b0a99041e0018f3f11d1033e00188e902b2218c25d8107019e3cfc46d40cf828e033c7318833132a0744083800311d20564431863d073a167c0a68895153604ea0a6c1d103c904ee25d82230f6a0f4c09d80a30186258c106413b889a25ba067c107028e000c474815910c612ec020887d019e04ec320892d0c1220cc30e8913132a2b5415f80a302e20534123c39b0383113420c8616829b165c217413b897615bc2bb8ecd11b6116448e80070c5a065437c40cf820e051c00188e902b2218c25d85c9019e15bc2bb88db08b2276a067c5c910fa000c47481070a4a056443184bb008219044198829132a255c2d081c115aa0afc05180b5034e343c36d85d7000605640a3810710fa010432088271066265441489570b42070456a80b5057e20c43b3893f12a214947b686db0dc61e9c3d087c3045e0dd41a6834502760534067840704ce098c1d9839483831724474886309760a941538a69117a0f9412383c3112a173c2528463034e001c0ca81c1169a35320d3c1a707120fc2123c5c90146030c163800702e207040498d4d0be622541c183d30312173c2318934820f051c00188e902b2218c25d804111fe1c2436a8641112a20cc4148517132a255c45e8093048e172408383c110f9041e02086411066265441489f3000623a40c28107058e0d8c05181c3889a11020a3c2bb038621f40a3825f11fe30ec7bd851284bf000c474815910c612ec180825f117a09cc2818b5d0a8109ce0a381c310fa000c474815910c612ec02084590c860b644198829125a26544ab861d12f2091c44a425f828e070c43e800311d2056443184bb00821984164892d04be0b6400384590a05051e0e1887d000623a40ac8863097617240a388bd066a0c04164825f000e22ec139889484bf0adc226825f1bd50b2648981d505910cd60ac804111fe30ec28b8640828f0cfc31e82bb03860bcc00188e902b2218c25d84db04e622544da8147056a01ac0e6833484e721f40f2c32702fe01043218a55106624fc4ca875718a637dc13980cf03ca053226dc5c9038621f40ac8863000623a405180c3000e147c0498895176a37dc29f89250d45070e00188e902b2218c25d80410c8620cc414899512ae136c47f85171d0e22f444a81c3048e17241e0424794fe1a14489861d048e0b040a380a31369136e43188e90b160c0476681d30b921a1449786590a8222f20e9c719000d056602080b10266074c3218833105224fc4ca86f712ae0d342d082c70582056430e86850dfe08bc26d86da83a704cc058804103a229ac3df8525105a398c2bc8827106620a456a879712a22654163818303a6255c2ec482d8082291c05881d10f7e000c47482c702e21c443c588da9057062449a46a591fe010431e887d04da1a923dfc87d008218f447f826d0f7e190240ec83310522654032c95719f201921efc3371e550a862808bc50d6d094e271850084630a2c1ef408d87120174016823104a60f4c2f384d9168e2b4404682a0808b024c003805d008a08c41e9821917ee092a40cc50b11fd17ae002869a80ff01fc278407180e201d4279407f80fe13ba0a5c2e509da052c2f548178a26172c49289f312ae0afc7388df103451ff62e987fc900f0b940e38f008aa31b3c2a84803853a015c12a4801892a02e45b3861d14622db20c3c18718c91ff60c585128f5315f45fc477580823a2c3214761906620a44ca89571c451cc62e885cb008214b4320882912ae38e435c82a901562b5237cc597141518965e78bd500d5064e0c989210c4a001a175c2eb1af10be63d68c9a8033006400b82c684af12e434a4015854a209c419877d127e265417c8345068e25044b185a104ae055c0a680150dc51b8619b81fc8da312745d446ad948a0c2233dc6350f4512f625e86948caf166418e865682972f3c0a586d08c470c5c6cf461789c6112a2fec3610b4b09541268085145914ae16f87fc8a0b0e642394275806609d458d44cd829601aa1aac5050c8d0bee6978354846f174c55041fd89c61ada04bc01502ea) (ReplayFast.packedGroup 6 0x13bc03bc39f03e501c631b863f10621fcc3a587e30692137438580710516050420180770e190d2631b863f10621fcc4138951025e07cc1cf84f305f304944a7429f8f5a1b9c1a488110fbe0a2c2ff84a9162a271204ac2250a4a174c50b8095053e0be21a4c7ad0dce1ee440887df184217fc25483491dc2386a18dc13f06350dd619a8344868310542098934866b099c7c4431b8a1615f431b863f105227cc2988535045e2862132c50b18e215541328c690bfe067440884d70f590bee207868505de18740c482be84fb010440e864284d3010c46d826911d22e0c1eb8a3f0186267c2f785b7000e0adc4d04195832a074a134c27d11d1096e14086cc8087010c474423185ca096c19486be81e319b477c40439196010c5d888aa8087232c263839d008603c44cf86290ce2006c337823081e3131c17d826901e217ec667831b151e001c20d868d0d510c6e2638ccf0bf103c61d484c70bde2e5c2dd839d05f61a342638025022e1bbc07842fb898e1a7429189ba8087232c26380430d961a744dd866d0cde0f4c1fa83a28087225417d831b008619c400d88b88637028c086890e85f70bec45e831b0afa243a18dc40b124a20a40208645121d0bee17a86710087010c4cf421d8cf20ae410e41fd88a6138c0fe840d14750bde27687c685e70dfc063843c85ab197c2448ba885a70b4c32d8a850c1220cc41485cb0ba226544ab82bf17d2123c294831b0f650b2620c844d08750b1622c82c4802f16bc2d6400f86e2005c00780da840318a401b801b04010b0621f87e11ede0b3a111c6610c8620a4111895713150af66978bba85271f0434e86290cda3a0421c42738cba197c3d9426f8c3e1054573826e84e3160c699426380361c8212fc483126905ae0b5835884b71bbc15a897504e22dda07dc1c70b2203ea11ec833105226544f981e4833f113c0cf4231887e0094585413b9da62f1c09d42239052255c41989951282258c5098171014612141f8421b92da38aa106c44d1bd507ce2aa855904ca06ea0f2c2bf1ce2309c15382a90032331a0efc1331b9d074e28d86f8836b0b840c941a7896e0f4a03cc63f00f220ca0cfc39909ce264a0adc45d0ca905662c3874682ab3b9c3e8894318f22dac0b885c913b2183a0a6c45b1b25051e18e878282771b1c266835e82630d5c1ac84e9099904ae0c58a02820f14842e2863281a704d406940fb85ca2f3c5e38bac81d705c416a40cf8526320a042c4a10885011602281df0029011601f8045122222f400188e9019e021425c82bb083216e2067c03f000611344744085800623a401f8015008a2444338899f0b9202140c78c93031603ac07982fb056a29ec06740eb88b226e474940cf802a062c550800311d20114488803f0972010431e80cf0c8215bc1368789038e36bc3168566819f20cc11e8828810b00fc0228911000623a425c841b09be206a00ac015019e22f200ac08511fe000c4748045122200fc02080eb1e2e19bc3e08d310cce0c6400a864281d7000c4748045122200fc25c80410d361a7432c80371a62236c18c801517e5033e44a800311d20114488803f097219c40cf8ec31a623c5c0f6886301263bc422b4085912a000c4748045122200fc25c801b1a2900fe1d788330dee24fc0228911007e006c00188e9008204fc1a38b0d14aa096c0588863098e021468a88950cc608c2042cb570c46244c0da88bc80e710ac163403f8082190c47f80451222000c474833f0c7a20cc414899513e600fc112818b081625dc45e82a30c420a9c154867100e6218c7b8899f0106172419b8c270a6e306c2be80190bde0f5473f407391fe20cc4ca803f00c702c46e1403f80c620cc49f88ff000623a40228911067e0aec31e889500e6327c1898085117a19c415a830b033e3024041893d0d363c5c1fe841b08fe2a042c9855d0ac600fc1798efe810b20cc47f806300e601e64ca8d4a80e722544198995104e0114488800311d20cfc31e8863098e01cc17a837b14e22504489887d031a05f403c8d430436054402a4079800623a402289110c7a0cfc43180730cd6267c78b841b08c60a9402086330a1216843a04073898e22f40988671133e0ad478b83df0105018e32c861d10661cdc4ca893f11fe0114488800311d225dc15f82c100f217242d4899f10c604e41fb8c9f0156096c07b87290eda202c73685db00c601cc1e2849b01f60bdc075407991fe1874419899512ee0b0405182bf05763dec0b8882913e60114488800311d2203444a86190cb223fc4cf8f171bce2a541b18bf70a6215bc38489b9038e0ee40f94045800623a4067807910fa021447f83af106620a44ca8957020e3a1c30e8661112a0afc16088bd02e2028c0228863093a1cc43454107819e021447f808d00063b7c34386850f3e1264083812b0a5a38ba095c0410c82209c414848f156d041e00c8370811b01043d4857d093219044968827106620a42e5899512ae205c2478e36810b041c46d800311d201e443e8041019e190c4198995011a18745d484851052255c34285c9010a0b1c05181a703a615dc37b893f104e254424482a9054e18842928821027e3ac464a837304b60ddc6408556820f023430e800311d201e443e80cf0082165c1be8643175220cc41484850dee255c5868685014617241c6408d844e0216042817100f2)) (q (ReplayFast.packedGroup 6 0x5f602282e1115505564558045119502fe05f814b8ede225201fc03f115504161578ed280b7016c465863d0c0a0a7a02dc05b0c7a041445581cf10c605f4095c12b15fa23fa095c105115618f402d81cf10c605f43f2812b1222149408288ab0c7a016c0e7886302fa1d2419f826b0296236c77387d1128631e45b581710b922ed444a89e90bfa1ef20a5c63d00b6041445581cf10c605f41358b2c82570414455863d00b6073c431817d0e9209ac3f28155165a236a082c05b0c7a04ac0be814b11fe04140c68911051e0e0a0c6c14b11fe041431e805b025605f405c826b031a2c2467788da831b04ac0a588ff00b602e419f826b0faa2654101850b1b862aac4f482f0829718f402d812b02fa2bf2082c63d020a22f402d812b02fa09ac32b88db01720d9c0a58911094210b43e886f5128620fc0c688950322201a0a5c0b90c7a0a3c58e8692820b016c31e812b02fa09ac32b88db01720d4447f8367020a052c48841058cc2128421687d50dea265441f8105175504ae02d80b904d6218c0fa86cf0cae09ac13b88bd11b6016c57e87510d5623fc44a850b06ce15cc09541f583ea373448842998cde0b5a0facab9117a301402dc05b11d106ce19f889513d20b741ab405b84d62d0402d417d921e000c75f88cb0d9e1c8c0be88ab03661bd441f8ea2836702cc135800311961b3c75f8495191a10b430a861f06c62d0446d8b0911fe16540d281f50a9e048c0d985c90dfa380440283a5073e15620bec90f0006232c75f877b0e4504160be852913d902a600188cb121e04140548350820b000c43e890f11960a640828910853302f40548c6f11b600ec381846e831b09ac19f829903190bc60c588950dea20fc0be88bd031b154475185b082fb1bd441f87cb02fa06340208661054a27b44c285cb0ba20d02147c0031196041447f890f083e13e43e889430faa265405882e716a20a3c2f682f10b3222f446d8bab16d605c40c585c9112a27a45cf85a519750a3e15d8f7b058d041648786cb070e22541a4813518de0a3c46d810510f90d261a4890e870f006c4f243839dce32a446d437f9dde28fc34b437b826a19921bbc21311290dd602085710ec21902125c24b11290ba607882e886d717d444a434f91be3cfc476419f8d3e067a141c0fb05050d2628386c91b250cae24c809682570a94095432188b2247218dc301046906ae20d823482af06ac44a40db9a2a2252037c4190e49019e03389c50eba122c071866901f21cbc399877d126219f416381570411002609a8ac30e6a1fcc06d80fd01f213c427a806f00120f742368cbc85f312e434d42dd81261b740a2897506561ac4109810106423a843e2843f0c521ab216dc39917b50a7e1c389128333066444a428b983e2502141c2db0f0109a63a981c705b60d3a132c485059108b679b807f0e15087e41b889483e7071c3a741d78b020d9c49c89f31aea09bc21241bb866e1c6a0cec4e109560a820bdc09f082d050624e814082bb0ce418441418272340a097c65b092a060420e40478776011a092c6cf0fc9042e22d865281eb1a64788893c81370b94464891281330a9419f809915c609a204cc01b05ca0a640d085e51a2a3c140858d56812b0d8c746403985ca0ad419486710dde0b7404c8039043e146404a40998ce21bbc403879b012b0ad43388aa9046211fc07740399a2a0ad41948aa904622f8407740178c6e15f400b863f105227cc0eb8796802f18dc2be8f4b10661bdc3cb894f002e0e741cd803909c623a403bc44d132500e619389130626005c31b857d0f460c644748039117e12e44ea82c88073011448888ab05c2039a00bc6370afa18fc419893f0072327c0ce8283007204e431b857d0c7e20cc49f8bbd06360dac1b288310fe620a44f98737104e25442858077012a2d5c092812109e60e7c6388555002e31142e687ad10221b0200bc17b045a06ec64080f50e96026404d80170f5901de31b857d0c7e20c43f9882712a2142c0978077028102562be86370c7e0c6c0ce828305161ba43a68039027220cc49f8bbd02ba0d9441489f3012a27120aec50b0afa18dc31f882712a2067414582830dda1fac01c8139106624fc5de831b10621fcc6388557073e057427986a709b906762be8b39007105061cf8554807318dc2be863f106624fc01c82830a16209c4a88374812b1734622817b037500e631b857d0c7e0c6c41389510a1600e42aa83a1012904be0a084f4812b18dc31f8a99106501c626a8de480730c6c1b583650afa18dc31f882712a220c43f9882913e620cc3ab8763127e01c40c08207050e079c41e8553036e00e41d3826509e604bc04a819d1bea1d6469a8a4080e301c409f815d863618dc2be863f106624fc1a380778c6e15f431f88310fe60a7c1e4850b104e254417c874d00ee067435386a109e213cc233839f130a31c40ae81f280ef18dc2be863f10621fcc41389510a16135c03b84f109e611a4233839f130a057463842f99026315c2ff429f9dc2100c0a0c46509e501de092807709e5025609781410e1501c631b857d0c7e20a44ab831b06ca02541b388310fe620cc49f829f0b9a18dc2be863f106624fc41887f30a16209c18d836706ca20a44ab8095053e17dc4f98c4502f601c43d584a9069204bc17c84f086933b844a885f70dda1ba43f5874d09ba) (q (ReplayFast.packedGroup 6 0xc4658011122219643388ad9003619b433788bd11fe0f4c2858d75048a2cc41248b2f02e2028c0138c5f0a661c543cc81530b92012437187db01821ba2023c011122223a400188cb001a21f416f8b31049223240b880a3122618d4671851f033605840b288ff1e020c4c45e8667008e30ec31f40479226003443e8827105226b449c89f318da236c1cc8bd10ad9004647480031196003443e82df055e028444a8d771876191c006887d11d2000c46582df055e011c05088951aee30ec47f882900a2218c05984a103ae236c02d8a3d0021016e39c891280a3003443e88e90006232c16f82af008e028444a8d77187623fc4148d7512ae24e433f863d0a56033c48984e90cb60ab407d80a318be016c02881531e86097a07dc8cb112a0b7c16881970df5033e16f86eb0df50286006887d0142085c47f404791d2003443e85790c6e18fc41489f3008e33c405088fe80932544243828103720cd402440a1855e000c46582df1ac1011e44a8ceb11d2000c46582df055e22546bb88ff001a21f431b85790c7e20a44f98047188a17442e58d750a1624e44198757104e25442ad80510e2a1eb43b580a1036e155c0f384870521028647489390006232c16f855b00a20b441578d7711fe003443e87af126a016c7a14047801a21f42bc88e90c6e18fc414800311960b7c1578d7711fe35d44f9893902e205dc2ad82d10f5e011c2978f3300b723a400188cb001a21f424284a110c6317c0a480930285011e1378428807b00ec13881eb045e1a12008c6c709c6114c1cc8cff03f90036008800d007a201c46540398bae0bbc139400d80b6243c31b800d10c600e4488804711fe1c2428a88ab0162028406782d30c122a141ba82a90ba2172c41486b909223d3a067c01100b6243c28a88ab008a232c00688630072244474480bf877e244a050c18b1b862ed43e440478022003443180a10562011c09980be814300e4488800d10c6016c48788ab008a033c44a89e9014230bc47440a18342004402d890f115601144658911001a218c74482f5000a093410982e506520ad40508130819f00e4488800d10c622ac058805b121e004413e88e9019e18bc1518a2f15aa15bc54640cf9156016c4878045119600e4488800d10c63a2406780a11225033e01c8911001a218c02d890f04fa23a40588637019e190456a8609106620a415482a70bae173c4ca8957058e38e441540cf80b6243c02288cb00722444006886301623a242b7857711b60b940678845132a0b1c0b880f783f21892067c37d17d229fc24285c91c1a0c82023c0110562011c05fcb291195011e00188e9008e25941f34047800623a40d2805b121e18dc0e988db0aee011c4a7408194662252023c31300220ac41708ad68073011c02d890f02fa00e400840478022011c01cc0391195011e02d890f008a000c455819311d100460088081001a218c05880be8023011c1728011014602fc0c988aa817f016c05f890e813309ec30540798cc21b42008c05b121e003443188bd11d2011c06780110132298c59788aa802323fc02d890f008e22f40068863055e0c54455801100f2236c38481f6819f23a400688630166011c45e805b121e3ddc08688aa81430b94198813a81330b944dc870901f61e02040c7f1115501b60ed88ca808f232c01ec05b121e01144558003036a23a200fc5211831003602d890f001a0644465400d801a0bac455400d831200f4488800d029213b4303400d807a244400680391179003619f805b121e00344898a8b1066265401e8911013223fc20589e9112a18d441389ad19b20a943be8189129616845728261057e028c474817101ee131c37480a1083201b44ba843f0876071406781f1003e011a01ec05b121e00344898189007a09dc45e82a512962ee4051848502f222546fc80a0807b00f455c88bc807b0204051805b001a19fc2748149007a23a425d890f031203cc08280a1867e22544f483570e7a0462040c05b121e2ae405f403d80b6243c006867f122618d40c480b90c8620cc4ca8963117a09dc27481490ede207444a400d8312016c487800d010223a400188cb014222ac05c803d04ee02fe08688bc807b010402d890f0d3e345c3638643122220a424a803d017d028604088e900060bac465408180b6243c04088cb008a02844554081810222f433b8230810322dc488841f010104160208661186e190c5d485cf0bae08ac23584a48103041402d890f010222ac0bcc041054a05e2082c33f001a06244f4833106ad003602d890f03a2049c0c68911020a22ac0208045119625d40a481450666190c4198829132a255c00688e9036622f43308373039d06ce0e8805b121e049c0c68911020a22ac02288cb029200344748975066606240f781b2801b010432188310fe620a449c88330dee02e45b4849516f200344fe41ef80b6243c08288ab008a232c0a48041031a2444321882912ae20cc4ca814503120dcc33087bb1179073e02d890f0082190c41489571066265402288cb052e062444a81b3117a2504509892f05aa168424c85c90d72129c74a81ef11fd04160c480a1119604144ba40a180060284474418d80b6243c0c68191808a000c4558081810223a20c6c69f0312232c68c897506663ba20c4c2e5031905e63218227021a1edc0bc81891335063602d890f1196) (ReplayFast.packedGroup 6 0x25b41428aa301a309143c781bf192a1c7c09f80450066244c068811c80c30114019819d12261934030834711790186022803312260674326800311d2116c327856f014604740e882bb12c61de43bb87351286069c46d83cf028e090c47f8f7b1932046c29a85d10b96104421c84850976218c09980f901fa038c0098060834f01140198913000623a40f68315074612ac0d341ed873a000c12388e8833b0114487413983fe218a00ac4e11225002600188e90cd6005400484b10271059622d819c827300cc4898561121d00260b2800907a60414261869510c604e413d891303da00ca09cc3750066019e0b98912801307d40b2837b117a218c0bc8033122609ec0198913023a02c409c85a31306258c14682850ef224c43c881290162002424d806686f70594431837b03da244a1bdc17902ca218c13d8375808202c468641f583ea0aae1e98015006608c6155891283eb130c1184165933e07d40b243158c9a0c52055c0bb015624d20b5c2df02d609721b9c4ed0cde1a621b5c0b3026a03f21b3ccdb05862c1c38287b286c318dc2bc82870f2d0d461438d08869b139448943478cee1b82072c0e50c921e4c45e415d86ee0572155c337034108ce19b891283bb05c40ee8e41059d083619f815483ff12ec1064043816202e40218862831f063c34b41d994e224c441f87911d2a37bc361834682bf060428781ff055634f40af81d90465014631880508533369402841198232218a054c525053202a443143499762218a0e2c1c50e210d062bd88da85d313b41748792867720745454335835a0692090c8b5054a2a2c4a58827106620a43be899512ae0482197c4b510c50cae0088154849f0ad412743238966218a190c4b7152d0c5633986030f9d087e1c0821e860b028c0588303853e0b2217dc33b0a850bbe2d082c7016a0bba17ac4e312250a8625584e10cea0a82178c80910c50bae05980b111450b8e31a8a5484af00dc12b42dd8ae215e443c42d78a1a17342994065924a0192169c2cd069a18746cd42d1802222ac48887d311d10b361f48978818b031443141c18382244a15fc4190b790ac61be82c503dd0ab679b842285331b2c1bf8299031d036e00d80da83e70b940f9429f8976218a0c6c1c9031a30b214ec13914d50a5e05180c5195e2bba0a4c14910c50a561138006852729c445e4291835a0d72147c635054a2504497852d05a50a0e276825684fb12dc106426581460992104c2090cf900e62d083050071059e3148166843725040c181751a36348410d427b9a5e095a0f9c28303e5099e0ba82a71d2101fe4d68041023e09ec78184d500e2099c03f832284f71ecc3fa8041151620c43f98827135a047c3d6822d0d722ffc3ec42779e06135479b832283df06641b540c7818e08bc31781ee84df2b643e0403985f6397c17780391c6d0486152892f0cc2284c195894081a30484068883503ba1ccc49882c684d706843c2425f932a255c3ce425582fe0dea128c71f160505ee33082a500821dc4498877d0f2220fc3118d1b1bde284c49786e90dda126424487b90a2216ac4c2817b05fd0936498863a812f02c4152878f124a025c4a04221866e08820d1c6e3034508862288220848b02c468e42438f060f3c40c4241801a21f2108c9a3019e15320fec7c500a1059e20d843303f901460c98051059d05960bc83d282170b8c085405180a2001a04ec66d0421023e39d8ea0810f107c008890f12220aec04389130006232c62488c8810f107c008890f12220aec34f809d053e312475f824110c60dfc15782491b26272462f816502ce2f3c1978145088a0d8431980870d22023a120c41f0022243c34f8d23053d08fe1c38894837706ec44a4225844a0a4a021c225008503d607a889484633d4444a422f91762252115c8031129089e2b288948043008444a42218e36225210cccb91129085660388948427289444a42119e22225202ac0551129080e6b4889483fb3d9444a401f803e22520fccceb112907d67ae889483e32cdc44a4093812622520f7cb27112907ae74e889483cf207c44a41d7983a22520e9c8231129073e65d8894838b2a6c44a41b79aee22520dacb63112906ce1208894835b2d8444a41a987f622520d2c23f112906866048894832f297444a4193944e225202cc0591129015e02b88948323090c44a418d842222520c4c295112905f610c889482f3178444a41778bbe22520b0c2250bdd017602e889482a7085444a413b844a0882098c2511129017e02f8894825f179c44a41058bd2225207dc2551129034e1818894819f179444a405183522252024c1ad1129011e14e8894804f004448788e91222009c0238913053e0124028890e8143268c166408b8076034a028c9a31391012648788ff00a2012402dc895166206a43cc4051991232c432d800d084221f2024c8ff0cb61254006887d025e2ed446d8683093e32ca023c011121e01b417686c5066205ac3eb40278022243c0458011121e049414f401191d2000c46580111222011c0138d6f0a16003443e86370af218fc41887f3105227cc49c88330eae1bdc41389ad12a2000c46582df1662092446481710146244c299853518f217241f086970d3613b4242803519b62db40608713090e171a013c00d10fa23a402386370af218fc41489f310661d5c37b8827135a))))) (q (q (q (ReplayFast.packedGroup 6 0xc64189803303e20b84157878101ce22cc45c8133002d00de0068911006618d447f819f006e2fd4120403783b600dc17c85c90972116401988ff106620a449f89f3014e03ac14c896502ce10e41b1859b05ba2c4a075c133177a0902053c0c5138e110405380ea833f24440ed819f0cda19bc1e984c3159d067e0ed82ab089e0acc282819e855723fc0ed8033151620cc37b813f089e10644ea82aa8103020400342ab938e10f40b882aa853b031414e42bd818a0a7c14c400f801e14e429a85a70bb50aae1b1828885430314164429d853e2e02147c63d008909ee1cd81c08247048c035426d81fa03a41e9426b9dc6279a129c11702c9093e08b815c849b02e4086404f8baa126c027836507d5091e0768aa88487069c34e422d8836093a112c0c50605088e02c81148443249449c8cc883ff28bc0ff421b92e21c0210ac0c3000d07fe00381f582a60084076830e82e7069c0f6409982e602640b241ed865e0f4a0f0c64b0fb90766280806a838b20cc414899512ae0a3a079c0f3099d03be07980ee821f043c4314115822a218a089c11310c5070e2608862837f12fc43141bb895e218a02cc05910c5017602e88628187030c43140ff81fe218a0a2c14510c5017e02f88628367131443141a78992218a076c0ed10c5040e08188628203040443140838d3e020a0d1c69f09d1067634f86d2831b1a7c273417b8d3e18320b9c6b31225059635b891282bb1ad448941598d8e244a0a8c64d1225053e3018912828f0ce448941238666244a08ec1e11225046e1968912822f0cc448940fd8cea244a074c6731225039608f822c81c7010411140d59b920892054c63d0151034e171803281a3125c1b540a78afe090204bc6311b89024e1c58240812306640c640898af20b6a010c2b90041018628c86d680ab12b41b94045801a09b2017c00d1ef500b600888aa8013000c47480450066244c016866b005e09ec6978009057a17741e98061121d00260228033122600b400188e90cd600bc13d85c91a5e0474004828702fe23fc487845b146a15bc7ac80e4805f01144878055027e01140198913005a002408e8bbd0f1e249400188e9005e131c35e8793052623fa02ac0450066244c0168173005a01140198913000623a401784c7023a0024143817f027e288c0518a1d177611dc1e9841b0a7a2a52017c0450066244c08e802d0012218c058829c805b2444048802f005a218c058849d03c6038a017c091027e24440228033122604741438d8514d60b34169878f016a029c15385d70b9e255c0d1402d812e000c474802d117a024c0448055000d00b6488802d008a00cc489800311d2034c47f8389005e168c06840d3812204fc48880450066244c0ec811c805f0244488802f142612644978e3b0a4a35c204bc091067e053c09f8911005a0d8c02280331226047400188e901aa23fc088809701a6076445e40d581aa2444016800311d20e240228033122619cc1e88d4308320f6206ac911005a01140198913000623a406a838901a10356048833f029e04fc488802d008a00cc489811d000623a404b80d501a622f40ec88fe81ab0244488802d06c601140198913023a044447f40d3856a024c1358385000d025e4888091008a00cc4898313066e06fc04b88bc8123244401680450066244c00188e9033a116c326806101a60f4c1f9809081a701140198913033a193400188e9005a034c24284310976218c05881e3117a0cdc15a855e81a701140198913033a193400188e905f601ac22d825281a32a3c20d8675173102461f687f680c319d40b2402d81a2024401682a500c201140198913023a000c47480b10266078c242844108b611646688b8681a30244030800311d2218c25d81c2812300b40178097172a024204bc02f142612644978e3b0cc201140198913023a1e343c7877d124a025c4b14091805a00bc5098499125e38ec15280450066244c08e813f059a198464a896d1a42346c126877f008a00cc489811d1a3634844b682a50436271438787790b561cac56182ff01d20352017c0450066244c08e8d39108900b602280331226047445e80d10162218c07e813f005a12140448d85005e0b32044c00311d212cc26282aa805f1e3c4ab8a68805b018400188e9087e034405a80fd000623a4030811b008a00cc48988bd0f8a19dc058886302ba024c09f833f0836001c02e8055022e2a740a88089012200b40b880d30b9206cc1848313037e37fc01740d381a60ffc10a83d2823704fc0228033122604741438d85059a0b4c3c7861d0b9e255c3fa8e3681fb011445e80610066000c07e88e881a3011445e80610066000c47480d101fb243c489867708b61934220843d054212ec25b8631066e3b7418883d281a3011445e813f0066244c08e8a6b000623a448780e30442218a030c0450066244c08e81d10576028c0ce806101fa046c45e80d1058e05c40918f7a81a301140198913027e0474535800311d21de44988ac30f2220fc5778c9512da38ec46d828508ba071447f8e951e4606ec4e280d110c5046e0ce806101fa04fc05180450066244c08e896303b224c447f883f07b6056207ec045014600cc489811d000603f40bd896281fb028c09f80450066244c08e8a6b000623a445e80e310c6030c049800681c701140198913023a09143c78c95037e) (ReplayFast.packedGroup 6 0x6b40b0835881eb05b4001409b86460f4a04cc72301fd00ae08d81450055023e0a3808f1222029c0018d1715b203d2047c9110216022447f808f013215fc04d88a301620eac0c28135106620a44ca86f713e63a5c79e82c31aaa378431082a709fd026e04788ff021602642bf808900062b6468b849704a6134c0b140998006026404d8874813302240018ad91a2e125c12984d3051e058a047c0a70006042c455808f11d223fc0c280b103620222047c08f15b2345c08b890f039e04741738296811f345c04d8ad910fe023c0bc8f170d3211c404c410b821604dc4884173830a163209bc0a70006345c56c8173026d07761e98105048505ce04488ff048215fc56c80031a2e029c0b988a3030a0eac55088310b921fcc34e8485022e094c26984f1035a2f720b9c8ff001e22aa09bc11704a6053c08e81731a2e1a740ef8f168217029c001813703ba042a0efc1df0525077656c80a7000603fc04e858f0d3104de3918d171229029e09b80a702a323fc10b8240814f029c0a3c0030456244209bc0a7000604dc33f890f004e1c8c6d94137814e000c4888d17121e021c17680e19942194a053c8ab01c223fc05382410afe04da070c8ff031601040538089051e051c12080e117ea095411e4147814e000c56c8d1711fe04a41208141801e23a2053c003011205044558241014e243c39188ff026e24447138f610e8623a20a0c8ff02a205041208181046e24420a0c00302c205040a8824103a20aec0a3802682c31c8c4874151828208ac001414780060cfc4878c490ca2194c22e859c828323fc4558241014e15d409bc7fd1221029e56c80031a2e029c127412994361a62088c6410f6208f2047cad9028d023615a803680cf1a0404640038482022447f80670afe000c01fc3511195004e2e48e92801f02e40fe400380ce004c56c867f011223fc465800311d200fc047800f02a222f2007c13f0afe191c41986f7127e03bc6898d21167204dc37681dd0f42203c0074023905227cc41989950afe39ac0118f3c80cf004c465800311d2243c00488ab00ce270a047ca1b011d03ee119816081c302f424b8f310755004e0098240801f15fc32388310fe620a44f988330dee04fc07d800301c2373c007849b1b1903862bf8647106624fc68d81290e1620a44f988270c223a3c69e853301c21b7a009c911011223fc465801302220a1c2e981408223002404480b703ae22aa070c6130c3e03845ce40139196022409f800311fe07e41d882870302174c6c281110c32340c3c784990ebe27cc139823b06861e7c009837083f3000c4748009115605ae06281f9138d0586076830a82bb386429a411d823a0572053c6971ea616d40b040898482080417a808902b2094c0b588ff115616cc053414f81d2053c0ae42238b661c5a100c90f02fa02220ffc8ff03162aac3bb894319e2024c18e8cb3190d07860a48159022e0a42085c0ff122900de01b806a81130904044810b011201b41378910821734c4488408983c2232c47f810b011204cc2e0408983c2232c036810b00ae04cc47f857f040222f43308223050a0a3404486610c8207fc4a7892d10520c5c2e589571c722712111c13311fe15fc0448796840316cc0a8c233044e0f32085c8cb00da015c0a8810b121d05460a8890e83ff128c2e8826a83fb061474241e1919600244558003044a23a2047c0c503fa023c4e3402b805601aa0ebc849121d06d62d98190835316cc0ff417d85ce0cfc0f04153951620cc12f8828821f05240ac811b06b5040e33c817d0ddd03fe17381f0805716cc0eb8377006e0c34081810101fe001c3e2802b0495016619482e70369007602c8119021e03b426581a9003a054c003418f840204620c1cdd9031d05d602080b906a62ffc11082a70552124c6ee40318172107c633818302ea34043748b790dc6049c0188c6283eb16dc2da80d883230ae40fa411581da088c08a8a4503220c3214bca9d06b10a566c9844704a509466098250852711f40d6822302460d72132c1c30d39086618e8d92802b00541294189843217c40c4422b9a2e05aa106c13513aa092202fc1b300be0462100c05d000d05ae08b816a83e308640a281ad0919077e0a2806a83130d641ad81890999051e7628696811318d40e08089159209945d740378b66051c01b419f8d2e1a647a9817903d9059e074816482c704d41aa40fb9aaa2b14323404f8802013a077c2af00af0024455401d80ae0fe41f7801d01f5039e024812f0455029e0208293124e2fd2028c11702b20d7a01bc3770611005e00b820d0065005e4888037002e029c0ed80330c6a20840628a1b1372191c419893f01de058c3e080e70c6201441678921064e0d12073c43f0876009407341638c5618a416040ef94360be434e88250402039e27d8118814f00dc01980a704822f6c3238833127e329c45e40a78482005c01b803317b60cf4019803717b6076c05381930c8e20cc46d86f7052d029e14a81da802f00dc4888017014e0c4c0ed803301ce19c409980ef014625940eb816310e61fe443c416397b62d22077c0a70626039c157867106123b240ed82cf02c63a8454a80ee81a70a1c06940e7814e0c640198635116621bc45c8bf510661bdc0ef40a78632076c45e80c5055e286c76184190581005e0ed8017018a1fc200bc0371222)) (q (ReplayFast.packedGroup 6 0x450d8241006a000c31a88ff051e18fc41489f31066265400988ab00463cf47358f170146025201ac0350692000450d82410b921a6c314866d0cde000c333863511fe01f4147863f105227cc4198995104e003c455802f07a60a9474b83d50d760b0c03880a302b900d60008a1b067e0082015c013121e1b2c0294021800a3b0c45e4001922200d400988ff048200ac05280011156061414588bd067e00ac00980050089000647f8241002602944558185004215d4289803500260294455807d0932122447f82410042000c31c850b0cb617242e58001117a01160d68329004a243c1738356800323fc3d9805d0ee226b43be83cb0eba1b9c007801300060a9413080010b09008600788e9008a090447f8035002602944558185051622f419f800500260ca40d08025121e1fa401081cb0429011601588ff0482004c05288ab030a0114289807d0932122447f85cb00be1ecc02e84eb00b21e943bc88db072e1d9c6b240458482003c2b78f6111d20a6c022405f808201f424c84890006196c47f85cb0f662b6c423805d830a1a244b44059801e01ec4744035922200ac001865b00fa18d447f833f048215fc5fa8827106620a441889ad132a1d5c4ab87f300be061474b894100ba1a0c241811f006a01642e88277138a352412c818680bb23fc2bf80030c6a2fd44198185105227cc4ca882700ba3a4a02fc3491155017603e84990912000c32d800f11fe172c03387b3091e079202cc8ff000601f454581c510621fcc4148957104e196c0098bd90906174403f4025828a06b4522806b06ee023409840218026008402f809a8043004c047811908ba01740128007004210fa000c73f0002027c104402b91d2003e015841f0482003c016404f855202b4161402b809e107c0ed80131196243c424802a80a702740cf866f03b9013e001841f03b601f400988ff0cb612541208053119621244558041030a301405c87ff131a200445e8f2f015e172c3f7884b009e3cdc26a8c9709ea049c02c40538902090403e84950006196c47f8013015602cc05784210d0e0214422883f0fde1cdc37a861b01a210b403a84050f861c1c1b780528157004c06081f105be02ac45540c180fa000c33f81a281772f3c03581c904b902be03e80030cb623fc2e8836d064902ae713807d80fa076c465801301561b3c1738188815702ac487400f801e23fa055c0ab00fa23a2055c24111fe15fc03e81730059024e39c88e880fb000c03e8033089a024c00982bd00fa0552049c24100fa024c001863511fe2fd4419893f1052255c00188ff04ea232a049c07d01250086314841b004101f603e805b121d01f603e80a7802622ac052c24905be084c4b2407d848223fc2bf8003083e0614542807d073a08f203ec8ff0482000c2bf8a85106626540528185128222f40a48013053e090419481a111b601f4051805f022603b41e940a5830a375203ec8ff030a20cc4ca82c311fe15fc41489f3030a188441987570dee004c105827115de3c2c12c87f500f9023e4128191031d00ce01988ca811736941a58dea810f11cc031c18d0895013e24a865b131a3cbc38f87ef10960304372404d80d60ddc186404b8d9e086200cc0d903ea117c13c817a8027004c0a8804c8027004c00c80030066012c465404d8032004c0018017119601340088911097213b422680d480970494487401980320a3c02580030cf623fa025c013003223fc12080030c6a005c4658bf510661bdc106834900210066009800311fe00cc465890f04820bb4025804d0cfe196c24e8019004e15ac45e815b1e9a236c051808a809b000c01988cb0026243c17680871d7e0382025c013000600cc465804b0cfe0d24013404b9196243c1768911010e3afc4748129018a18ac165401991fe000c50b88450ec6174c0c0804b107e1fec39b8839135a1df424e813502be037c052804d015e1b7c1c7870a802722ac00c8151011e23fc0c5804f0006006431a80171196018c492882917e62444147824111b613b40a0801304ad013e455808f11fe062c00c80030c6a0a3c12086410222209c4198829106220bc02783b5135a26544f987f31396099c30e82c705ae02ec05586df09aa122c072408f915600640a88003003223fc00b8241011e232c48884ed04ca050400282f70a3a236a047c8ff0afe000c00b818b0c6a2fd44198829132a24e44f98abb040e244445e8671011e23a450d85ea811f02e4065808e8127000c00b88ca811f02e41b34071935a000c47f850d0a1e34143ec86e3055a01c202dc6cf0299006604788ab00b6090447f85d30316000c50b8845132a1d8c74b82ef1d8e03243fe840b0eb60a9c00c85811cfe0f1c1f1823b04720a04107408f800600cc465890f1156090402d8e270d9e107c0ff405b800600cc465805b121e3afc17380e080b7243c20f80030066232c015c8ab1d7e0b9c59680928007000c053805b0055022607e834d02c900ae455802b0162023c044849d026a23fc0018241030a0b1c3bc873501f2037408b80f50112023c47f81850d1e0b1a07ac8bd0b662f02015c0f511fe029c0158002811b0404186402b8082190c4198995048206142bf89410b1a023407d88bd005623a207dc8bd11d216cc0da82b501f608c41e980ff000d0236023808d117903fe061805e81eb029c00180f5022e) (ReplayFast.packedGroup 6 0x3b4018405d838e04044fd82e500ba01aa018c6350c8620cc4ca8031014a00c431a8009009a190c41389ad11da02b432d80eb85ca04a2018c04d0062201c0538c31115e237c44080d381721e2a052cc31115e2b9445f405d814a3aa2018c0ed001201340fb80eb00ba02b46188030815b18d447682d501a50176026832900ba30c4488408d81ea03fc52684d1000e020c038405d81ea002447688a3007206841e9804500fe02b4046805c81d7013407580ed97d60c1c45740eb88c600240fb82f101a603ac018c0f50c6a03fc4578881117e2a2c05c82a50cce209c4198829135a265437b893919b20b0c01880d9063e2f42075c00908c607dc1788c3101a723b4451812110e901f600d807d097902d6276801b03861a62059c4ed02a1029e00488e8813f06ec0df83d280230024008409b80363d4c04ac01b01e207b434c403d867e1f4c45e81ad034a009401e812680f301e445a404d801201b201ec0ed022a0514522804c803303fc00c402b91462284590886c802f006c34d809f00fa0f4a007ca1b01b50026004802b010a03745b74009807a00244658017001e345c00d8172807b03ac007c90f001e00244658017022e00f400a8159029e034a01ec03d001e018601c8910807b003c00488cb001e005c08b8061002a05640a7812701fe02cc06f803c80c3005c030807f0136244400b8e89012a08a42cd83d3000e0c8c039409581fa0f4a030c0ff028e350c030863301d203f4059806f81be001a030c41b000e029c00fc1cb0282007c1e94017921e005c05a81050012006c03788cb0226025403e80ff151620cc4ca8061025e2aec002412f801221cc1e98043045a046e086886e8227006c1418307020f006c50d869a820b005c075c8ab003610640ba40e582be22aa05ac01b016a029c15b81cb0282007c114859a816b03fc067803d828e001a00bc90f001e005c48889990cb6010408d8643106620a44ca875712ae168403488db048200f40bf826704160b1c14080b50d99030e058878a802f24440078a8b1052255c004801701231724497800480e701d40618b96802f03fc0078147002e01cc046c141000d01ce07f81471a86010402f8363000e02440e5801f02f604141c988db011a0902030c03501ea0394088806102e201cc1e940bb9a2e0542047c0cf028e055c067801b0d36001c21b8192811b30a42c1803b0ec9021602b88ca80730104321882912ae20cc4ca82d5007101a616c8240807f023c02f856f14a5003e00788ab005703743f6400f915600ac488800f00d2243c07f82af011a02140e580bb007e03ac07489a081d70234069c3d3016609f205dc01f0025023607f80fd035501a64b289c7011a001a01fc11304820b6401f401381660f4c03f805e801f00cc15780bb002601a45458bb901a612140074013839602140ce8033055e03fc0b580a70122007c00983d3095611e422681d8817700cc05d8069151620cc49f80d3020e03ac465410781fe031414f80d5012e08d2069c8cb03aa22f205dc0330cb603fc545882912ae001c4c5814680d30904465813f01a5006607a8018805722ac15782df025e03fc20c802b010a072c0b7810701762a94034813a8003353c00040e781ce00020bac31b0001000e001817482e7000c0c1416d864200020b2c2e90001058610f8000815302a400040c7818e0002037c06f0001057e6b1800082bb0afc000415b856200020abc2110001024604880008093012400040cf819e00020a8c23f000105361028000828f08bc00041418332000209bc157000104c61a7800081b7036c000412f836e0002094c2690001049e1018000824b1aa40004097812e000208fc19500010476131800082371f9c00040f181e20002071c0e30001006e00d800082330b14000406180c20002089c769000104462b480008217112400041058e3a0002080c58b000103fe180800081f31cb400040f58b120002072c711000103863c3800081bf07bc00040dd8b0e000206acbfb000103466a6800081971d1400040c98a760002060c6af000102ce5478000815f3cfc00040ad83d60002055c1e70001029e0e98000814b27c400040a1967e000204fcccf0001027640a8000813705dc00040958bba0002047c54b000102360d78000810b066c00040838702000203fc12f000101f62f1800080f71514000407587120002038c5470001019e2a4800080bf1534000405d8a9e000202cc51b0001014e28c8000808b0de4000403586fa0002017c597000100ae00089650141008e4d18000802b056407e8014804307cc000401780020c043f385890031004e05b88ca801f0004180844d084d000e2928001801e23a400b8013000600cc01180010d9600846ec809d07a5000647f80170026000c01980a5115609040c2800100fa13dc4884023802e243a010c003002e00cc009810509862bb200bc02100fa000c00080b7002d0086010800100060c1c03e4021801e23a405388ca8003000c0008033001e0004474807d0026000c31e80210cfe286c00b80831a810086011800100420904001863511fe15fc320883300fa20a44ab893f1afe34a45ab8f208047000446540218006005c4674001800200ac00788e9000618d447f8001067e286c1a4828f0c7e209c41989950046142c01088ab005e0a942c28289058610440fd40238692))) (q (q (ReplayFast.packedGroup 6 0x236c2cf8091005a004403a80068023038c5fe80fa801f3a244404005921e0014010801701a60902002c8e9121e000c0088009001a1c9c3238833132a1bdc4558009002a001400740178012236a008c003001a005c47588ed114600245f5839b08c200e4056832905e206841e9807f004a00443148062802f22ac00e8017060e243a00bc017121d007e001817f058e2d643bb8931027a04b4379883f03d2170c0dc86ec802f002400b800d0832007c24281b3064600c41e988810a3a22fc15a80ca803f10640068009002e007c09281531102147445f83b701a90076001800d11560024488859f121e1c9c744802f00060e6c20c801f03660c8c0438127003a10d4038402f94a600b602c814100cd007e0398006802f00e446f40158482378446d400980123bb4004801509da01f402a80f107a500560af80148003033c04780c7000100560048017003e005401688eb092e22ac1758250805b002400b80198176006400f40279c06057200cc0030c6e090445585790435005e4878015002e04d41758ad2802f002400d88ab151620cc4148995127200644748241001605fc1238bff090a005a00cc8e90172033c06d8485065e069c5ff842d02e20d8c00e805e802b0054004400584820cfc3808abb000a041a00ac03500361064057815d0962130c00e83d30c662d940604009802a012c488890f0012006400a815908a60bd42068123011232ac07483d308120b4427e4009921e006404980088033005422c8119083205b400c802705e6000401a890f004600fa013c65b02ba028c0578485048222ac34381e3108a26546fb83d3020622f200cc459083205b408c815905ea10341e9812302cd005600a80030012006448a8135005e00b44408579004e351c476402f80121dd4457401980120064013802d121e000c31b8beb022e09740b4822308aa01e2016c2af05be00bc49080f6804f00d420c80af02ba113c1798001046a11d4079896507f2008c0684019801222ac744890e801300540af890f1222000c00482410af20064455817f0b1a009c474402b924a20a41d54019829222ac00c833f0669006600c88e8804f00d409c4019806a116414f815b042a1102004c15f121e00640048027022622ba013c0091c4e000c004863700320bf444e4021883e00b200cc0090032245471388aa803300640048911083e011c01640198012107c00c832905e206840a683d3004a0114008862702c201ba00cc009122230c401b400991d20d24001839d0032008448a88af110218dc2bc8645106626540048abb117e0ca40ae8215043a16fc0984009806a0e7400480df064604c2010c90f001222ac0108031090a02ba010c03501be0c8c057401d80a60f4a00cc11f001308540ae4003801201b4001801905ce042a00cc009004e000c04280dd16a21b3c4558d3f014d005617380a08007000c4874011832e007403540038022000a005c241157622f2001c00900da002c004801b0042000c1758019008200ac08b8d17029e094c2698043002a01f41e9404380d2058c24b88e8805701a400482eb0c6a23a43228833132a1bdc015816500861c0466088a080571ec40154041801601a451e80b28033002c0888019022e345c0a78041002a0f4a020c00b0036006468b8253022e053c001811100120bac0248497115601043e64049801203fc45183d312960a8c23c4043823621b2001c00b0012076c0268003003f345c04d4003803e01a400480b50c6a2a2c4198829132a1d5c49c88e90086039405c817f000608841b488da800705fc027800306a6082c13882a704b5010e010886d10e6010c086886f056a0bc408e801708223e2a00fc0090176036c5458485065e069c414893900920adc00f404991d2001c02483d301820d8c45580b90859013600581110032345c04a40198032072c070401981ea03fc00380830031002e005815f0099006600c8070808f1254018c7730481002e004806d1222002c4558c2f014d002e0188009011a01744558047001623a2023c8ab007222ac02086431052255c053803d892a284c01e401d808e039c066801c806f0ad41788231006e0f4c07381a8811b00c40fb80a7011a22ac005c7d30292002400582a5017e06f204fc5b31955023624a88ab0082190c4148957142600e401e40318012076c018808d11d2233c3bd889e811b00c431a808d00ba027c45788df110202c4378409f80ba027c004877b114221b4175878a813f017400488a311a6030c43a408d8062002404688ed115e02f4082832903ee220407a863501fe190c41989950e02068407081cd02f60362046c08d0ef6029a046c009114612845ec85c9011900c602680310c6a00240a4809f014a03b407588ed11be02e402e86f1110103ae00480eb02020cec0a540eb8cb618d40048bb9151612144138143135a03ac43a40ed814a052431a8009115e196c5458827135a03ac07c40a58c6a002440388e91156029446f888101721bc2052c1490012076c076409f806205240fb80a5013e03f40048101022702e4082c10d117d04063e98143049a21ba07ec14903ee029400488af01f321b45eb8142813f03d400488ed114622d443a82a50286121404f8a7d02e207d407c40a5814e24440a4800903b60294076c33b066902961788329056a03d40468c1b07a6011420483bc8063) (ReplayFast.packedGroup 4 0xa52004c8ab0016002400a82450e3d002e0018007000a22ac004824111b60d040058149002205fc173805b021e0144474827f00763274293400b8006001400482410682002c46d80070e4604ac455801105ce003c45e80030cc205fc01d89410ee224c4084883f0039004600280070131002e19f89111d7e026a003c005000e1b3c1d64007800e001445588e9015234fa003c003000a00241cd82e71b321064228899d00c6021c23d808b01910016487800300120014003839b0482002c46d80030c6e15e432288330dee00ec008400b800622ac0038117000a18dc12085790c8a20cc4ca815903c2027c005401183820bac06b40078482001c00180050af2004400b88ab00561c0200bc005016a2442008c0b31221001e00182410af22a144148833132a0014455800702fe0b1c032830511d1001e4558241000a005c06181ad00120cfc0a481a511d2000c1cd844d08320a7c0b68029000e02ac1e984df00ed003e001811700210016487800f000a0062007c00f121d007600f8f6d0b8500462d98754801f003c03088aa801f000c0048637002200343938645106620a437b8957004222ac0078de100390086455803d1221004600888ab1d12244200ece8911bd0046001800500120cfc455824103a215e41d5883310521bdc4ab891111d2)) (q (ReplayFast.packedGroup 3 0xa000c00b0002003c00a80b71221003e0018015027e00340b5800b80ae0052004c00504f6008c01a811908b2056c09b89651a16004a002c0050066002400580150266000c006c3610481002e004801503b604cc0058003000a000401986391222090432d85790f2e0e444a7827f0b920c6445e82270101002600280030016003c0068033002a03bc0ed8011122209041b0813f053a002200ac0051195004600d80c514360b3c34d809700f610fa007c00500660cac0b5800b800a05540194009800a000c01987270c8e20a44ab8e830541001e2bc8b1e800b057c002800702fa0024005801b1221002e00280070e46) (q (ReplayFast.packedGroup 2 0x540778001023211640034001802a076c12080010012236a000c001002a09046c28795027e009a004c03b002a000414388e2800300040eb800a800300040ed8014800f001420c816d07a609b404e400180060054003800102660032000c003000200240054007800208940054001801e00540008241000e) (ReplayFast.packedGroup 0 0x1503b6000c000800504f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462515 : (runProg 6 (evenMask 217) (s2462515,get4 s2462515 0) p2462515).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h28 h30 h44 h56 h58 h64 h75 h91 h94 h107 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u12 := (R (R (R Z3956 u56 56) u76 76) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have good : Claims4 f s2462515 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3783,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1030,Z2022,(R (R Z2831 u39 39) u56 56)⟩,⟨⟨(R u7 Z344 7),Z3997,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1183,(R u101 Z2322 101),Z3166⟩,⟨⟨Z680,Z4155,Z680,Z680⟩,Z1473,Z2484,Z3372⟩,⟨Z877,Z1754,Z2663,Z3608⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1073 u69 69),Z2126,(R u57 Z2927 57)⟩,⟨⟨(R Z410 u11 11),Z4022,(R Z410 u11 11),(R Z410 u11 11)⟩,(R Z1233 u120 120),Z2348,Z3226⟩,⟨(R u7 Z719 7),Z1569,(R u121 Z2532 121),Z3434⟩,⟨Z903,Z1822,(R Z2699 u120 120),Z3641⟩⟩,⟨⟨⟨Z183,Z3877,Z183,Z183⟩,Z1109,(R Z2169 u122 122),(R (R (R Z3074 u28 28) u58 58) u64 64)⟩,⟨⟨Z483,Z4067,Z483,Z483⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2371,Z3294⟩,⟨Z778,Z1614,Z2579,Z3479⟩,⟨(R u91 Z945 91),Z1868,(R u101 Z2742 101),Z3691⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3975,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u7 Z1145 7),(R Z2275 u76 76),(R u57 Z3112 57)⟩,⟨⟨Z605,Z4113,Z605,Z605⟩,(R u91 Z1422 91),Z2411,Z3321⟩,⟨(R u65 Z840 65),(R Z1658 u94 94),Z2626,Z3531⟩,⟨Z986,(R u37 Z1911 37),Z2788,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3801,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1046 u5 5),Z2048,(R (R Z2853 u103 103) u120 120)⟩,⟨⟨(R u71 Z365 71),Z4002,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1194,Z2332,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z689,Z4159,Z689,Z689⟩,(R Z1495 u94 94),Z2488,Z3382⟩,⟨Z881,Z1758,Z2676,Z3612⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3859,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1080,(R (R Z2141 u44 44) u58 58),(R u121 Z2940 121)⟩,⟨⟨(R u12 Z444 12),Z4029,(R u12 Z444 12),(R u12 Z444 12)⟩,(R u57 Z1245 57),Z2354,(R Z3232 u64 64)⟩,⟨Z761,(R u91 Z1580 91),Z2548,Z3445⟩,⟨Z907,Z1834,(R u37 Z2708 37),Z3654⟩⟩,⟨⟨⟨Z247,Z3881,Z247,Z247⟩,Z1121,(R u107 (R u75 Z2205 75) 107),Z3096⟩,⟨⟨(R (R Z487 u73 73) u76 76),Z4074,(R (R Z487 u73 73) u76 76),(R (R Z487 u73 73) u76 76)⟩,(R (R Z1336 u94 94) u122 122),Z2375,Z3302⟩,⟨Z800,(R (R Z1630 u30 30) u64 64),(R Z2589 u122 122),Z3495⟩,⟨(R u91 Z954 91),(R u37 Z1885 37),Z2753,Z3706⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3979,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1151,(R u37 Z2284 37),(R u57 Z3124 57)⟩,⟨⟨(R Z621 u5 5),(R (R Z4136 u56 56) u120 120),(R Z621 u5 5),(R Z621 u5 5)⟩,(R u91 Z1429 91),Z2435,Z3325⟩,⟨(R u65 Z849 65),Z1727,(R Z2644 u123 123),Z3545⟩,⟨(R Z994 u28 28),(R u37 Z1915 37),Z2799,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3820,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1050,Z2064,(R u57 Z2919 57)⟩,⟨⟨(R u71 Z369 71),Z4011,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1206 u56 56),Z2339,Z3192⟩,⟨⟨Z700,(R (R Z4163 u56 56) u120 120),Z700,Z700⟩,Z1499,(R u57 Z2499 57),Z3388⟩,⟨Z891,(R Z1763 u97 97),Z2683,Z3616⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3863,(R u12 Z155 12),(R u12 Z155 12)⟩,(R Z1097 u30 30),Z2148,(R u121 Z2944 121)⟩,⟨⟨(R u12 Z452 12),Z4050,(R u12 Z452 12),(R u12 Z452 12)⟩,(R u121 Z1268 121),Z2361,Z3247⟩,⟨(R u12 Z769 12),(R u91 Z1586 91),(R Z2562 u58 58),Z3452⟩,⟨Z911,(R Z1843 u44 44),(R u37 Z2716 37),Z3663⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3961,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1126 u94 94),(R u107 Z2252 107),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R (R u12 (R Z567 u11 11) 12) u28 28),Z4078,(R (R u12 (R Z567 u11 11) 12) u28 28),(R (R u12 (R Z567 u11 11) 12) u28 28)⟩,(R (R Z1340 u94 94) u122 122),Z2380,(R Z3311 u120 120)⟩,⟨(R (R Z809 u76 76) u79 79),Z1641,Z2594,Z3506⟩,⟨Z970,(R u101 Z1901 101),Z2770,Z3712⟩⟩,⟨⟨⟨(R u7 Z336 7),Z3984,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u71 Z1167 71),(R u101 Z2304 101),(R u121 Z3138 121)⟩,⟨⟨(R (R (R Z651 u69 69) u73 73) u79 79),Z4147,(R (R (R Z651 u69 69) u73 73) u79 79),(R (R (R Z651 u69 69) u73 73) u79 79)⟩,Z1438,(R (R Z2458 u44 44) u64 64),Z3333⟩,⟨Z864,(R Z1734 u33 33),Z2649,Z3563⟩,⟨Z1018,(R u101 Z1934 101),(R Z2803 u120 120),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3825,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1058,(R u121 (R u107 Z2093 107) 121),(R u57 Z2923 57)⟩,⟨⟨(R u1 Z395 1),Z4015,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1219,Z2343,(R (R Z3207 u94 94) u122 122)⟩,⟨⟨(R Z704 u94 94),Z4167,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1557,(R u121 Z2519 121),Z3401⟩,⟨Z897,(R u107 Z1799 107),Z2693,Z3620⟩⟩,⟨⟨⟨Z160,Z3873,Z160,Z160⟩,(R Z1101 u30 30),(R Z2164 u122 122),(R u57 Z3010 57)⟩,⟨⟨(R u12 Z456 12),Z4059,(R u12 Z456 12),(R u12 Z456 12)⟩,(R u121 Z1279 121),Z2367,(R Z3262 u123 123)⟩,⟨Z774,Z1594,(R Z2567 u58 58),Z3469⟩,⟨Z924,Z1859,(R u101 Z2734 101),Z3670⟩⟩,⟨⟨⟨Z287,Z3968,Z287,Z287⟩,(R u7 Z1135 7),Z2260,Z3105⟩,⟨⟨(R (R (R u12 (R Z571 u11 11) 12) u28 28) u44 44),Z4109,(R (R (R u12 (R Z571 u11 11) 12) u28 28) u44 44),(R (R (R u12 (R Z571 u11 11) 12) u28 28) u44 44)⟩,(R u91 (R u75 Z1381 75) 91),Z2392,(R Z3316 u120 120)⟩,⟨(R u1 Z819 1),(R Z1654 u94 94),Z2618,Z3519⟩,⟨Z977,(R u37 Z1907 37),(R Z2776 u56 56),Z3739⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3993,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1174 71),(R u101 Z2313 101),(R u121 Z3149 121)⟩,⟨⟨(R Z675 u30 30),Z4151,(R Z675 u30 30),(R Z675 u30 30)⟩,(R Z1469 u30 30),Z2475,Z3341⟩,⟨Z869,Z1750,Z2656,Z3569⟩,⟨Z1022,(R u101 Z1939 101),Z2821,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3784,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z1032,Z2029,Z2843⟩,⟨⟨Z360,Z3998,Z360,Z360⟩,Z1184,Z2325,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z682,Z4156,Z682,Z682⟩,Z1487,Z2485,Z3373⟩,⟨Z878,Z1755,Z2667,Z3609⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3855,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1075 u69 69),Z2135,(R u57 Z2928 57)⟩,⟨⟨Z440,Z4025,Z440,Z440⟩,Z1235,Z2349,Z3228⟩,⟨(R u7 Z720 7),(R Z1574 u27 27),(R Z2537 u97 97),Z3437⟩,⟨Z904,Z1825,Z2700,Z3644⟩⟩,⟨⟨⟨Z186,Z3878,Z186,Z186⟩,Z1112,(R u107 Z2197 107),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z484,Z4070,Z484,Z484⟩,(R (R Z1312 u28 28) u58 58),Z2372,Z3296⟩,⟨Z782,(R (R Z1627 u28 28) u30 30),Z2580,Z3481⟩,⟨Z947,Z1870,(R u101 Z2745 101),Z3696⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z3976 u56 56) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u7 Z1146 7),Z2276,(R u57 Z3116 57)⟩,⟨⟨Z609,Z4133,Z609,Z609⟩,(R u91 Z1424 91),(R u107 Z2414 107),Z3322⟩,⟨(R u65 Z843 65),Z1712,Z2633,Z3534⟩,⟨Z989,(R u37 Z1912 37),Z2796,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3813,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1047 u5 5),Z2052,(R (R Z2855 u103 103) u120 120)⟩,⟨⟨(R u71 Z366 71),Z4005,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1196,Z2333,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z693,Z4160,Z693,Z693⟩,(R Z1496 u94 94),(R u57 Z2490 57),Z3384⟩,⟨Z882,(R Z1759 u97 97),Z2677,Z3613⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3860,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1083,(R Z2142 u58 58),(R u121 Z2941 121)⟩,⟨⟨Z446,(R (R Z4030 u56 56) u120 120),Z446,Z446⟩,(R u57 Z1253 57),Z2356,(R Z3233 u64 64)⟩,⟨(R u12 Z764 12),Z1581,Z2553,Z3446⟩,⟨Z908,Z1837,(R u37 Z2710 37),Z3656⟩⟩,⟨⟨⟨Z261,Z3882,Z261,Z261⟩,(R Z1123 u94 94),(R (R u107 Z2217 107) u123 123),Z3097⟩,⟨⟨(R (R Z488 u73 73) u76 76),(R (R Z4075 u56 56) u120 120),(R (R Z488 u73 73) u76 76),(R (R Z488 u73 73) u76 76)⟩,(R (R Z1337 u94 94) u122 122),Z2376,Z3303⟩,⟨Z804,(R (R Z1631 u28 28) u64 64),(R Z2591 u122 122),Z3500⟩,⟨(R u91 Z958 91),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2758,Z3707⟩⟩,⟨⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u103 103),Z3980,(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u103 103),(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u103 103)⟩,(R u71 Z1161 71),(R u37 Z2285 37),(R u121 Z3132 121)⟩,⟨⟨(R Z625 u5 5),Z4137,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1431,Z2437,Z3327⟩,⟨(R u65 Z853 65),Z1728,(R Z2645 u123 123),Z3546⟩,⟨(R Z995 u28 28),Z1931,(R Z2800 u120 120),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3821,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1051,(R u57 Z2070 57),(R u57 Z2920 57)⟩,⟨⟨(R u71 Z370 71),Z4012,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1209,Z2340,Z3198⟩,⟨⟨(R Z701 u94 94),(R (R Z4164 u56 56) u120 120),(R Z701 u94 94),(R Z701 u94 94)⟩,Z1553,(R u57 Z2503 57),Z3390⟩,⟨Z892,Z1765,Z2687,Z3617⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3864,(R u12 Z156 12),(R u12 Z156 12)⟩,(R Z1098 u30 30),Z2150,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u12 Z453 12),Z4053,(R u12 Z453 12),(R u12 Z453 12)⟩,(R u121 Z1270 121),Z2362,(R Z3258 u123 123)⟩,⟨(R u12 Z770 12),Z1588,(R Z2563 u58 58),Z3454⟩,⟨Z917,(R Z1844 u44 44),Z2722,Z3665⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3962,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1127 u94 94),(R u107 Z2254 107),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R (R u12 (R Z568 u11 11) 12) u44 44),Z4105,(R (R u12 (R Z568 u11 11) 12) u44 44),(R (R u12 (R Z568 u11 11) 12) u44 44)⟩,(R u91 Z1372 91),Z2382,(R Z3312 u120 120)⟩,⟨Z811,Z1642,Z2613,Z3510⟩,⟨Z971,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2771,Z3713⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3987,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u71 Z1169 71),(R u101 Z2307 101),(R u121 Z3142 121)⟩,⟨⟨Z652,Z4148,Z652,Z652⟩,(R Z1446 u76 76),(R (R Z2460 u44 44) u64 64),Z3335⟩,⟨Z865,(R Z1735 u33 33),Z2650,Z3564⟩,⟨Z1019,(R u101 Z1936 101),(R Z2805 u120 120),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3830,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1060,(R u121 Z2096 121),(R u57 Z2924 57)⟩,⟨⟨(R u1 Z396 1),Z4016,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1220,Z2344,(R (R Z3209 u94 94) u122 122)⟩,⟨(R u7 Z707 7),Z1562,(R u121 Z2523 121),Z3403⟩,⟨Z899,(R (R (R Z1814 u67 67) u97 97) u103 103),(R Z2694 u120 120),Z3632⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3874,(R u12 Z161 12),(R u12 Z161 12)⟩,(R Z1102 u30 30),(R Z2166 u122 122),(R (R Z3024 u27 27) u43 43)⟩,⟨⟨Z457,Z4060,Z457,Z457⟩,Z1288,Z2368,(R Z3263 u123 123)⟩,⟨(R u12 Z775 12),(R u91 Z1597 91),Z2570,Z3470⟩,⟨(R (R Z938 u3 3) u27 27),Z1864,(R u101 Z2736 101),Z3675⟩⟩,⟨⟨⟨Z288,Z3971,Z288,Z288⟩,(R u7 Z1137 7),Z2261,(R u57 Z3106 57)⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),(R (R Z4110 u56 56) u120 120),(R (R (R u12 Z572 12) u28 28) u44 44),(R (R (R u12 Z572 12) u28 28) u44 44)⟩,(R u91 (R u75 Z1384 75) 91),(R (R Z2404 u39 39) u43 43),Z3317⟩,⟨(R u1 Z823 1),(R Z1655 u94 94),Z2619,Z3521⟩,⟨Z980,(R u37 Z1908 37),(R Z2777 u56 56),Z3743⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3994,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1175 71),(R u101 Z2316 101),(R u121 Z3150 121)⟩,⟨⟨(R Z676 u30 30),Z4152,(R Z676 u30 30),(R Z676 u30 30)⟩,(R Z1470 u30 30),Z2480,Z3351⟩,⟨Z871,Z1751,Z2657,Z3570⟩,⟨Z1023,(R u101 Z1940 101),Z2824,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3786,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1034,(R (R Z2034 u39 39) u56 56),Z2847⟩,⟨⟨(R u71 Z362 71),Z3999,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1187,Z2329,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z683,Z4157,Z683,Z683⟩,Z1489,Z2486,Z3375⟩,⟨Z879,Z1756,(R Z2670 u56 56),Z3610⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3856,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1076,(R (R Z2138 u44 44) u58 58),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u12 Z441 12),Z4027,(R u12 Z441 12),(R u12 Z441 12)⟩,(R u57 Z1242 57),Z2351,Z3230⟩,⟨(R u7 Z725 7),(R Z1578 u27 27),Z2541,Z3439⟩,⟨Z905,Z1830,(R u37 Z2703 37),Z3645⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u76 76),Z3879,(R (R Z188 u67 67) u76 76),(R (R Z188 u67 67) u76 76)⟩,Z1114,(R u107 (R u75 Z2200 75) 107),(R (R (R Z3076 u28 28) u44 44) u58 58)⟩,⟨⟨Z485,Z4072,Z485,Z485⟩,(R (R Z1313 u30 30) u58 58),Z2373,Z3297⟩,⟨Z798,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2586,Z3483⟩,⟨(R u91 Z948 91),(R u37 Z1875 37),(R u101 Z2746 101),Z3701⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3977,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1148 7),(R u37 Z2278 37),(R u57 Z3117 57)⟩,⟨⟨Z615,Z4134,Z615,Z615⟩,(R u91 Z1425 91),(R u107 Z2420 107),Z3323⟩,⟨(R u65 Z845 65),Z1724,(R Z2641 u123 123),Z3536⟩,⟨(R Z991 u28 28),(R u37 Z1913 37),Z2797,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3816,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1048 u5 5),Z2055,(R (R Z2856 u103 103) u120 120)⟩,⟨⟨(R u71 Z367 71),Z4008,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1199,Z2335,Z3186⟩,⟨⟨Z696,Z4161,Z696,Z696⟩,(R Z1497 u94 94),(R u57 Z2493 57),Z3385⟩,⟨Z884,(R Z1760 u97 97),Z2681,Z3614⟩⟩,⟨⟨⟨Z87,Z3861,Z87,Z87⟩,Z1088,(R (R Z2143 u44 44) u58 58),(R u121 Z2942 121)⟩,⟨⟨Z450,Z4031,Z450,Z450⟩,(R u57 Z1254 57),Z2358,(R Z3234 u64 64)⟩,⟨(R u12 Z765 12),Z1583,Z2554,Z3449⟩,⟨Z909,Z1841,(R u37 Z2712 37),Z3658⟩⟩,⟨⟨⟨Z264,Z3886,Z264,Z264⟩,(R Z1124 u94 94),(R u107 Z2250 107),Z3098⟩,⟨⟨(R (R Z490 u73 73) u76 76),Z4076,(R (R Z490 u73 73) u76 76),(R (R Z490 u73 73) u76 76)⟩,(R Z1338 u122 122),Z2377,Z3306⟩,⟨(R (R Z805 u76 76) u79 79),(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z2592 u122 122),Z3501⟩,⟨(R u91 Z961 91),(R u101 Z1891 101),Z2760,Z3708⟩⟩,⟨⟨⟨Z334,Z3981,Z334,Z334⟩,(R u71 Z1163 71),(R u37 Z2291 37),(R u121 Z3136 121)⟩,⟨⟨Z635,Z4138,Z635,Z635⟩,Z1433,Z2439,Z3328⟩,⟨(R u65 Z856 65),Z1729,(R Z2646 u123 123),Z3547⟩,⟨(R Z996 u28 28),(R u101 Z1932 101),(R Z2801 u120 120),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3823,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1054,(R u57 Z2074 57),(R u57 Z2921 57)⟩,⟨⟨Z386,(R (R Z4013 u56 56) u120 120),Z386,Z386⟩,Z1210,Z2341,(R Z3205 u122 122)⟩,⟨⟨(R Z702 u94 94),Z4165,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1555,(R u57 Z2506 57),Z3395⟩,⟨Z894,(R (R (R (R Z1787 u3 3) u33 33) u39 39) u43 43),Z2688,Z3618⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3866,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1099,Z2154,(R u57 Z3000 57)⟩,⟨⟨(R u12 Z454 12),Z4056,(R u12 Z454 12),(R u12 Z454 12)⟩,(R u121 (R u91 Z1274 91) 121),Z2365,(R Z3259 u123 123)⟩,⟨(R u12 Z771 12),(R u91 Z1590 91),(R Z2565 u58 58),Z3456⟩,⟨Z918,Z1850,(R u101 Z2729 101),Z3666⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3964,(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z1128 u94 94),(R u107 Z2255 107),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R (R (R u12 (R Z569 u11 11) 12) u28 28) u44 44),Z4107,(R (R (R u12 (R Z569 u11 11) 12) u28 28) u44 44),(R (R (R u12 (R Z569 u11 11) 12) u28 28) u44 44)⟩,(R u91 (R u75 Z1373 75) 91),Z2385,(R Z3314 u120 120)⟩,⟨(R u1 Z814 1),Z1651,Z2615,Z3512⟩,⟨Z973,Z1905,Z2772,Z3715⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3990,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u71 Z1171 71),(R u101 Z2310 101),(R u121 Z3143 121)⟩,⟨⟨(R Z673 u30 30),(R (R Z4149 u56 56) u120 120),(R Z673 u30 30),(R Z673 u30 30)⟩,Z1447,(R (R Z2461 u44 44) u64 64),Z3337⟩,⟨Z866,(R Z1737 u33 33),Z2651,Z3566⟩,⟨Z1020,(R u101 Z1937 101),Z2806,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3833,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1067,(R u121 (R u107 Z2102 107) 121),(R u57 Z2925 57)⟩,⟨⟨(R u1 Z404 1),Z4018,(R u1 Z404 1),(R u1 Z404 1)⟩,Z1222,Z2345,(R (R Z3210 u94 94) u122 122)⟩,⟨(R u7 Z713 7),Z1563,(R u121 Z2525 121),Z3432⟩,⟨Z901,Z1818,(R Z2696 u120 120),Z3633⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3875,(R Z164 u3 3),(R Z164 u3 3)⟩,Z1106,(R Z2167 u122 122),Z3052⟩,⟨⟨Z459,(R (R Z4061 u56 56) u120 120),Z459,Z459⟩,Z1296,Z2369,Z3291⟩,⟨(R u12 Z776 12),(R Z1603 u79 79),Z2573,Z3475⟩,⟨(R (R Z942 u3 3) u27 27),Z1865,(R u101 Z2738 101),Z3689⟩⟩,⟨⟨⟨Z290,Z3973,Z290,Z290⟩,(R u7 Z1139 7),Z2263,(R u57 Z3110 57)⟩,⟨⟨Z599,Z4111,Z599,Z599⟩,(R (R u91 Z1389 91) u123 123),(R (R Z2408 u39 39) u43 43),Z3318⟩,⟨(R u1 Z825 1),(R Z1656 u94 94),Z2621,Z3524⟩,⟨Z982,(R u37 Z1909 37),Z2784,Z3745⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R Z3995 u56 56) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1177,(R u101 Z2317 101),Z3155⟩,⟨⟨(R Z678 u30 30),Z4153,(R Z678 u30 30),(R Z678 u30 30)⟩,(R Z1471 u30 30),Z2482,Z3353⟩,⟨Z873,Z1752,Z2661,Z3589⟩,⟨Z1025,(R u101 Z1941 101),(R (R Z2829 u39 39) u56 56),Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),Z3799,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97)⟩,Z1041,(R (R Z2035 u39 39) u56 56),Z2850⟩,⟨⟨(R u71 Z363 71),Z4001,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1193,Z2330,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z685,(R (R Z4158 u56 56) u120 120),Z685,Z685⟩,(R Z1494 u94 94),Z2487,Z3380⟩,⟨Z880,Z1757,Z2675,Z3611⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3858,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1079,(R (R Z2140 u44 44) u58 58),(R u121 Z2939 121)⟩,⟨⟨(R u12 Z443 12),Z4028,(R u12 Z443 12),(R u12 Z443 12)⟩,(R u57 Z1244 57),Z2353,Z3231⟩,⟨Z758,(R Z1579 u27 27),Z2547,Z3443⟩,⟨Z906,Z1831,(R u37 Z2706 37),Z3651⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z3880,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,Z1115,(R u107 (R u75 Z2203 75) 107),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z486,Z4073,Z486,Z486⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2374,Z3300⟩,⟨Z799,(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z2588 u122 122),Z3488⟩,⟨(R u91 Z952 91),(R u37 Z1876 37),Z2748,Z3703⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3978,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R u7 Z1149 7),(R u37 Z2281 37),(R u57 Z3118 57)⟩,⟨⟨(R Z620 u5 5),Z4135,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u91 Z1427 91),(R (R Z2432 u79 79) u103 103),Z3324⟩,⟨(R u65 Z847 65),Z1726,(R Z2642 u123 123),Z3540⟩,⟨(R Z992 u28 28),(R u37 Z1914 37),Z2798,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3817,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1049 u5 5),(R (R Z2061 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩,⟨⟨(R u71 Z368 71),Z4010,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1205 u56 56),Z2336,Z3187⟩,⟨⟨(R Z699 u94 94),(R (R Z4162 u56 56) u120 120),(R Z699 u94 94),(R Z699 u94 94)⟩,(R Z1498 u94 94),(R u57 Z2497 57),Z3386⟩,⟨Z887,(R Z1761 u97 97),Z2682,Z3615⟩⟩,⟨⟨⟨Z141,Z3862,Z141,Z141⟩,Z1089,Z2145,(R u121 Z2943 121)⟩,⟨⟨(R u12 Z451 12),Z4032,(R u12 Z451 12),(R u12 Z451 12)⟩,(R u121 (R u91 Z1265 91) 121),Z2359,Z3246⟩,⟨Z768,(R u91 Z1584 91),Z2560,Z3451⟩,⟨Z910,(R Z1842 u44 44),(R u37 Z2714 37),Z3661⟩⟩,⟨⟨⟨Z267,Z3960,Z267,Z267⟩,Z1125,(R u107 Z2251 107),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u12 Z557 12),Z4077,(R u12 Z557 12),(R u12 Z557 12)⟩,(R (R Z1339 u94 94) u122 122),Z2379,Z3309⟩,⟨(R (R Z807 u76 76) u79 79),Z1639,(R Z2593 u122 122),Z3505⟩,⟨(R Z966 u67 67),(R u101 Z1892 101),Z2762,Z3710⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3983,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u71 Z1165 71),Z2299,(R u121 Z3137 121)⟩,⟨⟨(R (R (R Z647 u69 69) u73 73) u79 79),Z4139,(R (R (R Z647 u69 69) u73 73) u79 79),(R (R (R Z647 u69 69) u73 73) u79 79)⟩,Z1435,(R (R Z2456 u44 44) u64 64),Z3331⟩,⟨Z859,Z1732,Z2647,Z3550⟩,⟨Z1017,(R u101 Z1933 101),(R Z2802 u120 120),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3824,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1056,(R (R Z2086 u33 33) u43 43),(R u57 Z2922 57)⟩,⟨⟨(R u1 Z392 1),Z4014,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1213,Z2342,(R (R Z3206 u94 94) u122 122)⟩,⟨⟨(R Z703 u94 94),Z4166,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1556,(R u121 Z2516 121),Z3397⟩,⟨Z895,(R (R (R (R Z1791 u3 3) u33 33) u39 39) u43 43),Z2689,Z3619⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3868,(R u12 Z159 12),(R u12 Z159 12)⟩,(R Z1100 u30 30),Z2161,(R u57 Z3001 57)⟩,⟨⟨(R u12 Z455 12),Z4058,(R u12 Z455 12),(R u12 Z455 12)⟩,(R u121 (R u91 Z1276 91) 121),Z2366,(R Z3260 u123 123)⟩,⟨Z772,(R u91 Z1592 91),(R Z2566 u58 58),Z3458⟩,⟨Z921,Z1854,(R u101 Z2732 101),Z3668⟩⟩,⟨⟨⟨Z285,Z3965,Z285,Z285⟩,(R u7 Z1132 7),(R u107 Z2257 107),(R Z3103 u123 123)⟩,⟨⟨(R (R (R u12 (R Z570 u11 11) 12) u28 28) u44 44),Z4108,(R (R (R u12 (R Z570 u11 11) 12) u28 28) u44 44),(R (R (R u12 (R Z570 u11 11) 12) u28 28) u44 44)⟩,(R u91 (R u75 Z1375 75) 91),Z2386,(R Z3315 u120 120)⟩,⟨(R u1 Z817 1),(R Z1653 u94 94),Z2616,Z3515⟩,⟨Z976,(R u37 Z1906 37),Z2773,Z3733⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3992,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1172 71),(R u101 Z2311 101),(R u121 Z3144 121)⟩,⟨⟨Z674,Z4150,Z674,Z674⟩,Z1463,Z2464,Z3339⟩,⟨Z868,Z1749,Z2655,Z3568⟩,⟨Z1021,(R u101 Z1938 101),Z2817,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3835,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1072 u69 69),Z2117,(R u57 Z2926 57)⟩,⟨⟨(R u1 Z405 1),Z4019,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1225,Z2346,Z3211⟩,⟨(R u7 Z714 7),Z1568,(R u121 Z2529 121),Z3433⟩,⟨Z902,Z1819,(R Z2698 u120 120),Z3635⟩⟩,⟨⟨⟨Z179,Z3876,Z179,Z179⟩,Z1108,(R Z2168 u122 122),(R (R (R Z3073 u44 44) u58 58) u64 64)⟩,⟨⟨Z460,Z4063,Z460,Z460⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2370,Z3293⟩,⟨(R u12 Z777 12),Z1606,Z2574,Z3477⟩,⟨(R (R Z943 u3 3) u27 27),Z1866,(R u101 Z2740 101),Z3690⟩⟩,⟨⟨⟨Z293,Z3974,Z293,Z293⟩,(R u7 Z1143 7),Z2266,(R u57 Z3111 57)⟩,⟨⟨Z602,Z4112,Z602,Z602⟩,(R u91 Z1421 91),(R u107 Z2409 107),Z3319⟩,⟨Z833,Z1657,Z2623,Z3528⟩,⟨Z983,(R u37 Z1910 37),Z2786,Z3746⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3996,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1182,(R u101 Z2320 101),Z3158⟩,⟨⟨Z679,(R (R Z4154 u56 56) u120 120),Z679,Z679⟩,(R Z1472 u30 30),Z2483,Z3359⟩,⟨Z875,Z1753,Z2662,Z3593⟩,⟨Z1028,Z1957,(R (R Z2830 u39 39) u56 56),Z3782⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462515 ok2462515)
