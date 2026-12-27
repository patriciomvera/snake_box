import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2486090 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3424613) (lf 286725) (lf 286725)) (lf 127005875364007) (lf 6241787981) (lf 9298240007368016167084)) (node (lf 10805715085) (lf 12819226791) (lf 118761685827734) (lf 16913301716)) (node (lf 118757994471560) (lf 855787295844155546) (lf 69825498701855) (lf 3482023)) (node (lf 53330676293661) (lf 141300197744817) (lf 130857454854342) (lf 3391803))) (node (node (node (lf 1122313) (lf 3309935) (lf 1122313) (lf 1122313)) (lf 58827831877675) (lf 62128917192781) (lf 132507192090855)) (node (lf 10403111059) (lf 106114751783085) (lf 6241869907) (lf 208915598770268)) (node (lf 120409073901723) (lf 1564735) (lf 1843297) (lf 3178773)) (node (lf 106113677893777) (lf 11953868503918762827780) (lf 16175145191) (lf 3260743))) (node (node (node (lf 24740957921293) (lf 3219847) (lf 24740957921293) (lf 24740957921293)) (lf 26941055131685) (lf 132506252353681) (lf 62129856913489)) (node (lf 47830836387863) (lf 483379) (lf 53332555767885) (lf 140203773386943)) (node (lf 990895282651873420) (lf 96114251522628260181950494) (lf 9445746397715736690848) (lf 3244321)) (node (lf 11208532131) (lf 179227241021511) (lf 130857723322538) (lf 3195219))) (node (node (node (lf 1302673) (lf 1277980) (lf 1302673) (lf 1302673)) (lf 3288719403) (lf 120960776315076) (lf 9445818464107210014928)) (node (lf 118209782210711) (lf 12752183462) (lf 139103053766813) (lf 1157564759124345056)) (node (lf 10671579287) (lf 140200551833759) (lf 13134568226422340206628) (lf 3178801)) (node (lf 15369347237) (lf 128107132035269) (lf 68726792233005) (lf 3359067)))) (node (node (node (node (lf 1335443) (lf 3359079) (lf 1335443) (lf 1335443)) (lf 15637733541) (lf 6241755149) (lf 9298240007367613317292)) (node (lf 11879456905) (lf 1450033) (lf 119311441764505) (lf 8389615675)) (node (lf 50031738724379) (lf 106115557187741) (lf 123710025195735) (lf 3178761)) (node (lf 53330676293649) (lf 1153027620231151776) (lf 1071984270166769830) (lf 3350935))) (node (node (node (lf 84122371432581) (lf 3441009) (lf 84122371432581) (lf 84122371432581)) (lf 102816082665643) (lf 62127843385361) (lf 132507192058031)) (node (lf 696339) (lf 132504104607919) (lf 6107586587) (lf 1153060608667254972)) (node (lf 1286173) (lf 69823350956091) (lf 12986944728738600452128) (lf 3326231)) (node (lf 123705863905425) (lf 125908377215173) (lf 15638241481) (lf 3424585))) (node (node (node (lf 95117487743109) (lf 3441021) (lf 95117487743109) (lf 95117487743109)) (lf 11068532857727317475340) (lf 1080987069898653840) (lf 13577312605488510992464)) (node (lf 47832447049751) (lf 3691405331) (lf 53332555702301) (lf 1153061708313116862)) (node (lf 2214846487) (lf 140200686117051) (lf 6778806307) (lf 3211559)) (node (lf 1351717) (lf 15436677319) (lf 62129722712109) (lf 3375445))) (node (node (node (lf 1187857) (lf 139650460008506) (lf 1187857) (lf 1187857)) (lf 3154468903) (lf 52232641372183) (lf 9445818464106941382832)) (node (lf 2214797335) (lf 104465886920854) (lf 139103322218701) (lf 3162371)) (node (lf 14966579351) (lf 9371806279240076607646) (lf 130307497435301) (lf 3391797)) (node (lf 1368103) (lf 8560226109437932765320) (lf 132507057873069) (lf 3244383)))) (node (node (node (node (lf 4630618117) (lf 3506535) (lf 4630618117) (lf 4630618117)) (lf 127555161342116) (lf 14027432077) (lf 69826572574823)) (node (lf 14027202705) (lf 35737416605713) (lf 123709622493337) (lf 8255266875)) (node (lf 87421711769747) (lf 139100906021021) (lf 123710025162911) (lf 3178765)) (node (lf 106113677910173) (lf 1613893) (lf 57731273498697) (lf 3473729))) (node (node (node (lf 110511187370117) (lf 3359091) (lf 110511187370117) (lf 110511187370117)) (lf 129205167038635) (lf 123709085556937) (lf 140203773485231)) (node (lf 237573) (lf 106114751766673) (lf 14967070875) (lf 1720444884832075870)) (node (lf 6241394717) (lf 69823350956079) (lf 1585320401323032608) (lf 3522841)) (node (lf 1335331) (lf 125908377182341) (lf 7449976939) (lf 3195211))) (node (node (node (lf 112711552966797) (lf 3359103) (lf 112711552966797) (lf 112711552966797)) (lf 130304812884133) (lf 6107619411) (lf 13577312605488242360368)) (node (lf 87421443301523) (lf 1499191) (lf 68725718491165) (lf 141304359002305)) (node (lf 4228112411) (lf 140200686117039) (lf 13060772241828668530722) (lf 3326247)) (node (lf 3020201989) (lf 44535120453641) (lf 68727060930661) (lf 3490133))) (node (node (node (lf 2214731785) (lf 1753174) (lf 2214731785) (lf 2214731785)) (lf 7449600047) (lf 1540282755446259734) (lf 1007667)) (node (lf 119307817394327) (lf 11585104751532957909018) (lf 139103053652125) (lf 3252619)) (node (lf 53328528793629) (lf 175926223028272) (lf 57731273252903) (lf 3522869)) (node (lf 1324087980348203042) (lf 876635) (lf 132507057823917) (lf 3440993)))) (node (node (node (node (lf 11074117765) (lf 3309933) (lf 11074117765) (lf 11074117765)) (lf 127555161325704) (lf 15906611405) (lf 69826438291503)) (node (lf 221203) (lf 11215908654132681342992) (lf 977398781112287384) (lf 1711436586065690716)) (node (lf 120407060603027) (lf 139100905906333) (lf 140202699579551) (lf 3260687)) (node (lf 123708011454623) (lf 46734143692805) (lf 132506789404901) (lf 3178821))) (node (node (node (lf 13490069641) (lf 3539315) (lf 13490069641) (lf 13490069641)) (lf 1053937981860438178) (lf 132505178579089) (lf 1144045712696983726)) (node (lf 1237015) (lf 16174817457) (lf 68725987057755) (lf 14093884496544365527102)) (node (lf 846764701413228684) (lf 69823216705583) (lf 9445746397716005191888) (lf 3326235)) (node (lf 2886000675) (lf 1026937276964839556) (lf 109412288176133265261609002) (lf 3342667))) (node (node (node (lf 253969) (lf 3506559) (lf 253969) (lf 253969)) (lf 8707709976289488486540) (lf 6241820755) (lf 141303419363561)) (node (lf 118208171548823) (lf 1396149973036613654) (lf 139103322218715) (lf 141304224686305)) (node (lf 6375858207) (lf 140200551866551) (lf 59930430971941) (lf 3326251)) (node (lf 11611185315) (lf 12101532526851584983048) (lf 68727060930605) (lf 3424599))) (node (node (node (lf 5436088337) (lf 1884262) (lf 5436088337) (lf 5436088337)) (lf 16040468655) (lf 119311441649815) (lf 1666398938913718322)) (node (lf 972865490711134344) (lf 103916399583387) (lf 53332690034775) (lf 3326211)) (node (lf 35736342732825) (lf 175926222913568) (lf 13208364209916567371814) (lf 3473719)) (node (lf 12282355879) (lf 1925339) (lf 139104127590605) (lf 3162467))))) (node (node (node (node (node (lf 141839281831940) (lf 3457381) (lf 141839281831940) (lf 141839281831940)) (lf 1035927981531652258) (lf 6241755205) (lf 8855504637150434525356)) (node (lf 11879456909) (lf 16040452263) (lf 122060220711062) (lf 8523849851)) (node (lf 1269787) (lf 103366643761306) (lf 69825364451415) (lf 3514795)) (node (lf 35736342700049) (lf 141300197728417) (lf 130857454854310) (lf 3440955))) (node (node (node (lf 1188963496839159812) (lf 3342703) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 58827831861283) (lf 53331750395921) (lf 140203907735787)) (node (lf 10335994003) (lf 132503030849709) (lf 8255152219) (lf 17249050861)) (node (lf 981871590655615122) (lf 35738356244535) (lf 53332690051153) (lf 3211543)) (node (lf 123705863938193) (lf 11953940561512800755716) (lf 15638257865) (lf 3342663))) (node (node (node (lf 24740957888517) (lf 3375485) (lf 24740957888517) (lf 24740957888517)) (lf 59926672416805) (lf 1080987069898653896) (lf 62129856913457)) (node (lf 47832447000599) (lf 417827) (lf 68725987057749) (lf 140754603065566)) (node (lf 990895282853224588) (lf 106115691405495) (lf 9445746396616225063072) (lf 3359011)) (node (lf 11476967587) (lf 179227241136199) (lf 1941613) (lf 3227987))) (node (node (node (lf 1433745) (lf 1409068) (lf 1433745) (lf 1433745)) (lf 3288719399) (lf 1761367) (lf 9445818464107210014896)) (node (lf 963857191877664914) (lf 12752183446) (lf 123709890928845) (lf 1157564759124345024)) (node (lf 12819095707) (lf 7084410014100092207262) (lf 13134550210374361710628) (lf 3211569)) (node (lf 15369281669) (lf 128107668906181) (lf 110016382146554406048989228) (lf 3440987)))) (node (node (node (node (lf 10872832132) (lf 3408231) (lf 10872832132) (lf 10872832132)) (lf 11879637129) (lf 14027432133) (lf 1957999)) (node (lf 14026940553) (lf 35737416622125) (lf 123709622509721) (lf 8523833451)) (node (lf 32437673615379) (lf 139101174472891) (lf 140202833862875) (lf 3211529)) (node (lf 87045020344130017658339344) (lf 9445602264933595480224) (lf 130857387475110) (lf 3375425))) (node (node (node (lf 9731907717) (lf 3457393) (lf 9731907717) (lf 9731907717)) (lf 129204361732267) (lf 62128917192721) (lf 140203907735727)) (node (lf 237593) (lf 12953460909) (lf 104576584825608357357961242) (lf 2089087)) (node (lf 2214830107) (lf 35738356211759) (lf 1585320401457348640) (lf 3408153)) (node (lf 123708011454617) (lf 117111478853765) (lf 16175145161) (lf 3457353))) (node (node (node (lf 95118293082253) (lf 3473789) (lf 95118293082253) (lf 95118293082253)) (lf 11068532859376786243596) (lf 5839167571) (lf 13577312605488510992432)) (node (lf 10256632915856673923090) (lf 3959840803) (lf 68725987057693) (lf 140203706269886)) (node (lf 4228128799) (lf 106115691372719) (lf 7181492323) (lf 3227943)) (node (lf 3020202019) (lf 15436792007) (lf 68726792478821) (lf 3391829))) (node (node (node (lf 1140957193) (lf 1572928) (lf 1140957193) (lf 1140957193)) (lf 4228243499) (lf 1540282755446358086) (lf 9445818463007429755056)) (node (lf 2214797321) (lf 1531963) (lf 123709890863261) (lf 3187075)) (node (lf 14966841503) (lf 1581121) (lf 1062977070777794724) (lf 3424565)) (node (lf 30239724199971) (lf 8560262138234951729288) (lf 130307900350637) (lf 3318163)))) (node (node (node (node (lf 303109) (lf 3539303) (lf 303109) (lf 303109)) (lf 1044931881714614408) (lf 14832738501) (lf 62129856897071)) (node (lf 7674638256168252833928) (lf 62126769446957) (lf 119311307448473) (lf 8255135803)) (node (lf 102815008792731) (lf 106115557073053) (lf 140202833862815) (lf 3162383)) (node (lf 123705863954589) (lf 46734412161093) (lf 62129454243913) (lf 3506497))) (node (node (node (lf 13490004101) (lf 3391859) (lf 13490004101) (lf 13490004101)) (lf 102816082649251) (lf 132505178579145) (lf 140203773452463)) (node (lf 696349) (lf 132504104607917) (lf 122060556427418) (lf 1720444884832075838)) (node (lf 10478164982626875817996) (lf 69823350956063) (lf 123710025212113) (lf 3195163)) (node (lf 2617548835) (lf 1026937276964864197) (lf 7315742819) (lf 3244363))) (node (node (node (lf 918820095555379332) (lf 3383707) (lf 918820095555379332) (lf 918820095555379332)) (lf 6936768500368374268044) (lf 5839151123) (lf 13577312604388730732592)) (node (lf 100615582834835) (lf 1396149973036711974) (lf 105180088500219139439820828) (lf 141304358904033)) (node (lf 6375596059) (lf 140200686117023) (lf 1876069) (lf 3195179)) (node (lf 6778363941) (lf 57729796874249) (lf 62129722662989) (lf 3539285))) (node (node (node (lf 3288473609) (lf 131956428636256) (lf 3288473609) (lf 3288473609)) (lf 11879702699) (lf 12617996332616565440534) (lf 811091)) (node (lf 119307280507017) (lf 11585104751532957843482) (lf 9298167940976811344076) (lf 3260675)) (node (lf 35736342749209) (lf 175926223028256) (lf 61029808365607) (lf 3359031)) (node (lf 1324114368627269666) (lf 181426532859980) (lf 139104396091597) (lf 3490145)))) (node (node (node (node (lf 13221601413) (lf 3211631) (lf 13221601413) (lf 13221601413)) (lf 1400875) (lf 15906480269) (lf 13503521126143666995246)) (node (lf 679955) (lf 11216124835161333678124) (lf 1008925627905540248) (lf 208915598884972)) (node (lf 120409073885339) (lf 1135012671898730668) (lf 1008928926708973726) (lf 3293455)) (node (lf 88521223381137) (lf 55530236715013) (lf 128108608659657) (lf 3227973))) (node (node (node (lf 13490135177) (lf 3252619) (lf 13490135177) (lf 13490135177)) (lf 1053944579064430763) (lf 132506252353737) (lf 1974385)) (node (lf 30238247673875) (lf 16174686353) (lf 53332555816989) (lf 141304358887647)) (node (lf 990879889489084556) (lf 69823216705567) (lf 8302034753247350751392) (lf 3490077)) (node (lf 6644097059) (lf 1630279) (lf 16040960235) (lf 3178833))) (node (node (node (lf 385041) (lf 3539327) (lf 385041) (lf 385041)) (lf 8707709974640019669132) (lf 5704933445) (lf 141303419347177)) (node (lf 118209782161559) (lf 11437260579116744491030) (lf 123709890977949) (lf 141304224686273)) (node (lf 10805829783) (lf 140200551866543) (lf 57731139018789) (lf 3391789)) (node (lf 15369281699) (lf 12101532530700077006856) (lf 68726792429645) (lf 3473751))) (node (node (node (lf 5436219409) (lf 1966192) (lf 5436219409) (lf 5436219409)) (lf 11745452199) (lf 122609976533143) (lf 2072805)) (node (lf 118757994471574) (lf 105015911211163) (lf 69825498701915) (lf 3350935)) (node (lf 53328528777241) (lf 106115691421873) (lf 13208337187768711561254) (lf 3506487)) (node (lf 15503581351) (lf 15705260236) (lf 130307497500845) (lf 3342691))))) (node (node (node (node (node (lf 1204357) (lf 3506533) (lf 1204357) (lf 1204357)) (lf 11879637157) (lf 5167947789) (lf 9298240007368015970476)) (node (lf 14026940557) (lf 16040583343) (lf 123709622509781) (lf 8389615723)) (node (lf 32437673631771) (lf 104466155389082) (lf 69825364418591) (lf 3547567)) (node (lf 53328528744465) (lf 869299194305052832) (lf 1071984270166769830) (lf 3522875))) (node (node (node (lf 1188989885118226436) (lf 3375473) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 10994736874783114616866) (lf 62128917192777) (lf 132507192090799)) (node (lf 204819) (lf 12953460911) (lf 6241869851) (lf 17249050845)) (node (lf 981886983952629915) (lf 35738356244527) (lf 53332690051105) (lf 3227927)) (node (lf 123708011454621) (lf 117111747322053) (lf 132506789388489) (lf 3375433))) (node (node (node (lf 9887797112474236461060) (lf 3391869) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 11068532859376786292772) (lf 1008921229187940496) (lf 62129856716849)) (node (lf 30238650327059) (lf 417811) (lf 53332555767837) (lf 140754603065534)) (node (lf 1302559) (lf 106115691405487) (lf 6913040483) (lf 3522851)) (node (lf 11476983971) (lf 127008023060679) (lf 62129722712165) (lf 3277139))) (node (node (node (lf 1433759) (lf 1490998) (lf 1433759) (lf 1433759)) (lf 4228259887) (lf 52232641470535) (lf 8892402629997261095088)) (node (lf 963870386419851410) (lf 12282282134) (lf 139103322218709) (lf 1157564758318907584)) (node (lf 14966579355) (lf 9371810785588751483038) (lf 13134568224772871192612) (lf 3309873)) (node (lf 125905692565637) (lf 128107668971721) (lf 132507057873125) (lf 3277149)))) (node (node (node (node (lf 1089541) (lf 3424615) (lf 1089541) (lf 1089541)) (lf 15637815463) (lf 14832771277) (lf 62129856929895)) (node (lf 11879587985) (lf 62125695688749) (lf 119311441666201) (lf 8523833435)) (node (lf 10404368998033204142098) (lf 103916399599773) (lf 123710025195679) (lf 3227913)) (node (lf 87046200935750735069642768) (lf 1153027620231053472) (lf 1908841) (lf 3408193))) (node (node (node (lf 110510650499205) (lf 3482023) (lf 110510650499205) (lf 110510650499205)) (lf 102815948431523) (lf 12396716465226405969936) (lf 140203773485287)) (node (lf 204805) (lf 11879686289) (lf 14967087323) (lf 69827243663455)) (node (lf 1946378253) (lf 35738356211743) (lf 12986944728738600452128) (lf 3424537)) (node (lf 123708011454609) (lf 125907571875973) (lf 1080992019110461640) (lf 3490121))) (node (node (node (lf 95118293049477) (lf 3506557) (lf 95118293049477) (lf 95118293049477)) (lf 130304812884139) (lf 6107603027) (lf 111225344864161882050265136)) (node (lf 10256777031044749778962) (lf 417829) (lf 68725718556749) (lf 141304359002353)) (node (lf 6375612447) (lf 106115691372703) (lf 6913024035) (lf 3260711)) (node (lf 55528357404707) (lf 1646665) (lf 59930565189677) (lf 3424597))) (node (node (node (lf 2214731789) (lf 1638472) (lf 2214731789) (lf 2214731789)) (lf 7449468971) (lf 1540282755446358038) (lf 1007715)) (node (lf 1261025489527685128) (lf 11584834533905444192282) (lf 139103322218653) (lf 3195139)) (node (lf 1318945) (lf 35738356162593) (lf 1892455) (lf 3473717)) (node (lf 56628540137507) (lf 8560262142083443769480) (lf 139104127639725) (lf 3375457)))) (node (node (node (node (lf 11074084997) (lf 3178857) (lf 11074084997) (lf 11074084997)) (lf 127554490237064) (lf 15906480325) (lf 69826572574767)) (node (lf 1204243) (lf 62125695672337) (lf 123709622395033) (lf 2072701)) (node (lf 120407194837147) (lf 139101174472877) (lf 140202699612375) (lf 3211535)) (node (lf 106113677910169) (lf 55530505183301) (lf 62129454227529) (lf 3522881))) (node (node (node (lf 10268844169) (lf 3424627) (lf 10268844169) (lf 10268844169)) (lf 129205167055019) (lf 132506252353741) (lf 1080995317913796782)) (node (lf 696325) (lf 132503030833297) (lf 1810525) (lf 1720444884831944766)) (node (lf 88521223397517) (lf 34638576148511) (lf 123709890961617) (lf 3244315)) (node (lf 2885984291) (lf 954875284611965060) (lf 7315742763) (lf 3260747))) (node (node (node (lf 918828891648401540) (lf 3408255) (lf 918828891648401540) (lf 918828891648401540)) (lf 8707709976289488486564) (lf 12470404365078758055954) (lf 132507192107241)) (node (lf 118207768879251) (lf 1396149973036711958) (lf 105181121531399715726917660) (lf 141304358904001)) (node (lf 4228112407) (lf 105015911309487) (lf 59930162520101) (lf 3244331)) (node (lf 6778298373) (lf 12101532530700077023300) (lf 62129722662957) (lf 3359063))) (node (node (node (lf 5435957257) (lf 1835104) (lf 5435957257) (lf 5435957257)) (lf 11879702695) (lf 122610110881991) (lf 811059)) (node (lf 119307817394313) (lf 11585104749883086422042) (lf 9298154428528259072156) (lf 3285391)) (node (lf 53328528793625) (lf 1441187619047604256) (lf 61029808136231) (lf 3408183)) (node (lf 12282290339) (lf 1794253) (lf 139104396091565) (lf 3514795)))) (node (node (node (node (lf 13221798021) (lf 3244399) (lf 13221798021) (lf 13221798021)) (lf 32438747504683) (lf 1712209) (lf 13503584177088541573166)) (node (lf 1812127763) (lf 11216124826914795126800) (lf 1794139) (lf 208915598884956)) (node (lf 102815008776339) (lf 1135012671898730652) (lf 1144037465621479582) (lf 3326223)) (node (lf 106113677893785) (lf 55531042086981) (lf 15638257893) (lf 3211591))) (node (node (node (lf 900803498022609028) (lf 3449251) (lf 900803498022609028) (lf 900803498022609028)) (lf 1053944579064422562) (lf 123709085524113) (lf 62129856946257)) (node (lf 47830433718291) (lf 132504104607889) (lf 68725718605909) (lf 141304358887615)) (node (lf 990895282853224602) (lf 69823216672815) (lf 9445746397716005191840) (lf 3522845)) (node (lf 6644129827) (lf 56630687899719) (lf 15906726059) (lf 3211601))) (node (node (node (lf 385055) (lf 116558433779736) (lf 385055) (lf 385055)) (lf 8707709976289488437388) (lf 6241820741) (lf 132507057856721)) (node (lf 100615985488019) (lf 105015642742935) (lf 139103053766869) (lf 141304224555201)) (node (lf 12819112095) (lf 140200551866527) (lf 59930162274341) (lf 3457325)) (node (lf 125905692565667) (lf 114912455614661) (lf 68726792429613) (lf 3490135))) (node (node (node (lf 82209907429036952849055752) (lf 2064508) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12819226795) (lf 122060287959238) (lf 2072789)) (node (lf 118757524684936) (lf 104466222637226) (lf 69825498701911) (lf 3416479)) (node (lf 35736342732817) (lf 106115691421857) (lf 13208364209916567142438) (lf 3522871)) (node (lf 15503646887) (lf 1679437) (lf 139104127393965) (lf 3375461))))) (node (node (node (node (node (lf 1335429) (lf 3539301) (lf 1335429) (lf 1335429)) (lf 11208532105) (lf 7315628109) (lf 9298226494919463764140)) (node (lf 10805715081) (lf 8781505959783715651750) (lf 119311441764553) (lf 8389615707)) (node (lf 32437539397651) (lf 106115557187757) (lf 12913288357382577635358) (lf 3383707)) (node (lf 53330676293657) (lf 1153027620231151792) (lf 127558852591782) (lf 3277119))) (node (node (node (lf 1188989885655097348) (lf 3408241) (lf 1188989885655097348) (lf 1188989885655097348)) (lf 10994736881380318601250) (lf 53331750363153) (lf 140203907735783)) (node (lf 237587) (lf 16174686383) (lf 6376087579) (lf 139104127525053)) (node (lf 981886983952621714) (lf 35738356244511) (lf 1585320401457348688) (lf 3277079)) (node (lf 106113677861009) (lf 112713432342661) (lf 16175145189) (lf 3408201))) (node (node (node (lf 86321394720901) (lf 3416479) (lf 86321394720901) (lf 86321394720901)) (lf 11068532859376786292748) (lf 1080978823225868432) (lf 62129722499121)) (node (lf 47832446984211) (lf 3959873587) (lf 68725987057741) (lf 140754602934462)) (node (lf 2214846491) (lf 106115691405471) (lf 7181475939) (lf 3178789)) (node (lf 93469629776035) (lf 14362935495) (lf 68727060930667) (lf 3342675))) (node (node (node (lf 11678236816) (lf 1523770) (lf 11678236816) (lf 11678236816)) (lf 7449485359) (lf 52232641470487) (lf 9445818464107209818288)) (node (lf 1253401) (lf 104465886920854) (lf 123709890928797) (lf 1157563658807279808)) (node (lf 12819095703) (lf 9371810785588483047582) (lf 13134568226422339960868) (lf 3375413)) (node (lf 1026915284114751620) (lf 7969930299079227113608) (lf 139104396091627) (lf 3342685)))) (node (node (node (node (lf 73733) (lf 3457383) (lf 73733) (lf 73733)) (lf 96768164659336) (lf 15906513101) (lf 69826572574827)) (node (lf 14027071633) (lf 62126769446959) (lf 123709622493385) (lf 8523833403)) (node (lf 10404369013426501148690) (lf 139100906021037) (lf 140202833862871) (lf 3326217)) (node (lf 88521357631641) (lf 1153027620096835744) (lf 62129454243941) (lf 3440961))) (node (node (node (lf 10268778629) (lf 3539313) (lf 10268778629) (lf 10268778629)) (lf 129204227498147) (lf 12396716473473078755344) (lf 131407411994799)) (node (lf 696345) (lf 16174686381) (lf 14832853147) (lf 69826438225983)) (node (lf 6241361947) (lf 69823350956087) (lf 1585320401457250336) (lf 3490073)) (node (lf 8265006124671624741008) (lf 117111747289221) (lf 1925227) (lf 3162443))) (node (node (node (lf 112710479093893) (lf 3539325) (lf 112710479093893) (lf 112710479093893)) (lf 130303739125901) (lf 5704933395) (lf 13577312605488510795824)) (node (lf 10256777044239291965458) (lf 20669939748) (lf 68725718556701) (lf 141304359002337)) (node (lf 2080595991) (lf 140200686117047) (lf 7181459491) (lf 3309863)) (node (lf 6778298403) (lf 44535120453701) (lf 68726792478765) (lf 3473749))) (node (node (node (lf 3288473613) (lf 1736788) (lf 3288473613) (lf 3288473613)) (lf 7449468967) (lf 1540278906820018198) (lf 1007699)) (node (lf 88520954929289) (lf 11585104751532957909034) (lf 121510330736797) (lf 3227907)) (node (lf 35736342749213) (lf 1441187619047604256) (lf 61029942616103) (lf 3506485)) (node (lf 56628540203047) (lf 8560262142083443753096) (lf 132507057823949) (lf 3408225)))) (node (node (node (node (lf 13221568645) (lf 3359083) (lf 13221568645) (lf 13221568645)) (lf 127555161342088) (lf 13758931085) (lf 69826438324327)) (node (lf 188435) (lf 62126769446929) (lf 1008925627905638600) (lf 68727732019293)) (node (lf 102814874558611) (lf 139101174472861) (lf 140202699612319) (lf 3244303)) (node (lf 123705863954585) (lf 55531042054213) (lf 1621357445551800420) (lf 3547567))) (node (node (node (lf 110511187435657) (lf 3506547) (lf 110511187435657) (lf 110511187435657)) (lf 129205167022243) (lf 123709085556881) (lf 1144046262788374702)) (node (lf 10182981046451145162756) (lf 12953460881) (lf 53332555817045) (lf 1720444884026638398)) (node (lf 121506572230797) (lf 69823216705591) (lf 141302345474257) (lf 3277083)) (node (lf 6644080675) (lf 1026932878649892996) (lf 7449960491) (lf 3293515))) (node (node (node (lf 918828892453707908) (lf 3441023) (lf 918828892453707908) (lf 918828892453707908)) (lf 8707655931444491223180) (lf 1744981) (lf 141303419363565)) (node (lf 100615985504407) (lf 1396146124410372118) (lf 123709890978005) (lf 141304358772929)) (node (lf 6375596055) (lf 105015911309471) (lf 59930430971973) (lf 3309867)) (node (lf 10773348923200854310916) (lf 12101424440460528091144) (lf 68727060930637) (lf 3408215))) (node (node (node (lf 3288604689) (lf 1867876) (lf 3288604689) (lf 3288604689)) (lf 12819243183) (lf 122610110881943) (lf 679987)) (node (lf 87971199107208) (lf 94905178124557991190806554) (lf 1826911) (lf 3293443)) (node (lf 53330676293663) (lf 1441187619047604256) (lf 13208364209916567371846) (lf 3424567)) (node (lf 15503515811) (lf 1925325) (lf 132507057627309) (lf 3539297)))) (node (node (node (node (lf 882795696314450053) (lf 3285391) (lf 882795696314450053) (lf 882795696314450053)) (lf 32438613270563) (lf 62127843418185) (lf 13503584176538450182190)) (node (lf 5570256915) (lf 11879702701) (lf 6376104027) (lf 1711436586065690716)) (node (lf 120407194820755) (lf 1135011022429847708) (lf 1144036915530088606) (lf 3490065)) (node (lf 123705863938201) (lf 55531042021381) (lf 132506789404873) (lf 3227975))) (node (node (node (lf 1155085) (lf 3187075) (lf 1155085) (lf 1155085)) (lf 1417261) (lf 132505178546321) (lf 62129856946225)) (node (lf 30238650343447) (lf 450611) (lf 68725718605853) (lf 141304358756543)) (node (lf 8117414157133615939724) (lf 69823216672799) (lf 9445746397716005126304) (lf 3178785)) (node (lf 87650737709102135901454371) (lf 179226167279687) (lf 16040943787) (lf 3342673))) (node (node (node (lf 148437157003280) (lf 1245208) (lf 148437157003280) (lf 148437157003280)) (lf 1433647) (lf 1531274456545771588) (lf 132507057660081)) (node (lf 118209782145171) (lf 104465886920854) (lf 121510733455517) (lf 141303419248833)) (node (lf 14966595743) (lf 140200551833775) (lf 13134568226422340206660) (lf 3522861)) (node (lf 11611185285) (lf 110514274869385) (lf 59930162339885) (lf 3539287))) (node (node (node (lf 9731940489) (lf 2080894) (lf 9731940489) (lf 9731940489)) (lf 16040452267) (lf 122060287959190) (lf 1876181)) (node (lf 972865490711134344) (lf 104466222637210) (lf 53332690001951) (lf 3449251)) (node (lf 53328528777233) (lf 141300197744829) (lf 13208364209366475784230) (lf 3359035)) (node (lf 127005875298467) (lf 5436448837) (lf 9298240007368016167116) (lf 3391845))))))
set_option maxRecDepth 524288 in
private def p2486090 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11fa518c2b9071928be3b589910d3928b605c84f708fd28ae2df8238945307640fb822d038d289e08b813c944b07ec314858294470aec510c039042d287e16e8216943b114427c846a94371a0c35a4a198096066c0a14a17907e1ba4001479b90761e6a50ac4c30d41284e05780b30315284601d82168e1b20ec38649218c4e1602422c9211089283e3448a0d89961a723dcc7b907e51c06076870106f1282e15f82d689bb13742594a0989ce123c2304a05940a07e41724a0783f20b82502c06702ba0b8a501c6710cea1a7c500c7730ac127fe2c9839913fa15ec2bb81ed0c1a225a4fec54b0a9a225a4fdc3c50b0127e615f82ce93ef02fc05d88a693ab0e5c4ea49f59002157a4f9c69b13e323cc32949ef81860b524f6c3bd0af524de0fa88fe91170ac4150806685330a64445805e9007157c3b9c93710051cc62e8869a8e0b1c1439847158e2a017a383c7730e0e27ae3c5837293d30ef44f3c5450aed279606a80a293c717f44e349e183fa0b824efc8fb0a612776212853093b7037c17247b38f660fca4ecc17906e5275e225845e93ab15142af49d381b612024e8c3970b2a159a397c0a10e5d14a627b8528939f0c8417049cd81720b8a4e5c0db05c503be077820e939307d417047b58fca1bd61f986f50f69271e028825c915309ec0e2823c8e5f0584093472d8fea1cba380c8a90e591bfe3b5876d0dfe1c0442488030d3e19b42b0430f861e08c412d48d9832e23624e2c0db05c9166e1e2859b0b0d270e14985d9137d2556344833712aa1a6a4e0c59d042126fe34483230d3626f645b8370937715844dcc66d0d3526de0c388fd0d351f5642987d48f0f0d0c17f4721834e0adc1c6434180be0d0438c881f0f0d02de00180b70dd220fc39049b581b211fa4d9c50908f926c606b8066935f05b41b949ad83920b3a4d5c32f06e1236e46d877e90a321444298766935322b442142a7854e019a4d3c03107560faa4d2c5ab0cd5268e15e82a900cd1ebe046827900cd1bae37587af07e5268630884fd0d6d267e16a82d3018e07bc0f688a6933b2104376499b852e26662158652932f0f2c2d183c6932b1a0c34d4993917a1a6a4c8c83d109101c6039807106ed263e0b284b10a392636225846c80eb0f6403a83d4931715142bc49898d1e0bba4c3c6710d6926160258974930719b433885631303228c167497f8c560a9c334497d90921f3641e87cc92f70aac3944979866e0b524bbc6710d3925d639d806712e7044c1ab82fe8e7708a439d49718502085a4b7c6110c9125b608b80a292d71ec41f94969858e0c8c178473b86aa0bf2381c7030e75259e1ad835d00cd259628786c692c707640e3472983b2083a37dc72907e61bec3dc4347868a0d1a4b0c4fd0d69257e1ac82e292bb07e41aa82de92b710c42a14959894e12942964957887612542a149558d6a254e476884292a30d441a98066929f085c0e08218929b130c298494b855e078410c494983b608524a3c2af0bea19aa4a2c1fd04291e8640f87a092870c8c1b74941878a120249fc683127b177434d493b916215ea49cc6890d3924ae125892b0d3524de416884a926b07d41724933869e1b12498c8a30ac5106e12982550836014a1a3c34700cd24b60fc892c925f09dc0ae8066925b0d2c16f473d8e0a1cf2495c84b0ebb20b43ae4929854a019a493c567124b209c3ffc8470ffd248e10c82170382079a37ec7ff0dfa209c32949218dfa1fbc29843b987da0fac20583b8923f143c23f48f58e461cce42087328eb7211c3ad47cb91ea1f2a48ec1e10b52084a48dc7690f19246624980fc8ea721043a949178a1a12ca48ac43b07d9244e249886e900320f440049118572198a487c56f0d652436246887092170ae433445738ae61aca3a6c81f0e992426358890791da1fb2482c3370d69240e309860d1203017c1f9871510821ec247fc2e105ca059c07148fd916e0de247dc7930fe71fd43f948f98a5623de42288f5908e1fba479c8b5104d23c6476882491df1acc46fc8df10a1203641e880c8efb1c143be48ed90a62142475c80d107a215a474c59d0b05239e42b8777907a1dda472c1fd0b0d238e23688e190ae1f6641e87d891bf214c3c548dd8e0a1dc2418c6790d3a20c446dc8531085155e2ab88490dfe1dac3e682cf0ab6117a2abc69d0d4219c42ac8557059e117c3e8876e899f133c34e48d98352019a46bc8310cf1235615c81950719234e02f80250e2620fc38448d180960972467c7a30e3b017c37d871c919b132c29548cb8096024a464c1d3059d231e06880a2918b071410148c383d2084a460c2bb006a085a45fc18706e522f644a88488fa31c0c3e848bb84ba09640e1823c91730dcc45bc78d116b211c42248b3888214fa458c7fd1013214c40448af8f1622b642987729157169c15d8219011619aa454c83d0f1d229e001805f0dda210438a46f180061bbe37886ee914b1584451c76d114320b4401489f85820b3a3cac7050f29227605c82d49137211c3e5489980c2018c1b1489780060fcc377883b0f65225637f876a91271a2434d489180061bec37c4769908e1da2447c2af0cc5223602f829d11171c4c41f87608327068c0c98066911318ac36248878b4207f410b48858cea0b4a441c1ef0c2615e2264c421099214c225dc4bb09f214aa440c29306e1) (q (ReplayFast.packedGroup 6 0x24a659e8b13069606444948386967b068459dc2b7071d2ce63fd8766964b1f7440841e5964a1b0a0eec1dd03ca002a4d4c9a905ad2cde18282fd0612048a59ac7c110912cce457874696630cb4597c17706e52cb60b6810084f71f1c3c841c584f6071411c42a785760a9a595c2bf065e0b5254cc43b07dd1de63e2877894c314f42a18513153108061a582e105c608044d8423788a2114c44b40c1846e071a05ec0c1017a229a21cc2b508722982594c6d306b229e247ec8fd0d4123c635888f10c912c9e4ca88f391e6192a592c60b0aed2c8e450884b0d352c8627e86b0963f1a6c4798648963b22f41674b1b8abe19cc22f4b1985e2027458bc2ef05e216d408687390f712c5622684bd16221a72484c9090a4d240e329864b085610844814b1386960e22588c8490f9a117a468c2b111a12c3e1ff87b2961b13dc50d4b0b8292055c2954b09864e0dcc0a382f095d70b1c05f8aea960f19cc2bd4b058c461b0a581c7b30a921bc2580c7530e292bfe0ff858295fb16c44804819866e1aca2f1c5e307e6206257dc2f505de05440864af98c1e1aca3dac7b509a52bde0a782f095eb13342eb869895e707041704af183061bda577c17306e52bb62db822495d70cd416a4ae9869e0b8a573c4f70d690cfe19086c4867b0cfc19e871490e706041b947f5896e14aa3ccc6cf0d9a21ca375c7b90dd622443cc82cb0fea0e8a3f2c4210982149a26ac6f50fca1352572c173064e0dca571c14b029a1ad2568c68f0a022b42570c68f067218543594adf8c16160a56ec7c110ad2b6e2e987b295b30ca455e4ad795620c841c24ad58c221ac2569c5c50a8e1582568c33b0d692b3e08184f709652b36478864a9597246c16749d986522762564c24b048a011411086eb0e212b1e19883330ded2b163ff87a695871a3c1948960958324943254abf8d1e258255ec68f15612aee35888e108d52ae61cb8562956f12dc26087b8956b1a3c194837111be2ac2559c7f30a612ac630886b2955f15142bd4aad8032050a555c41d0ca52aa633d8876954f13ec2808900954b239c3594aa38032002a550c5d513a12a7e210890092d716dc48bc0030eae089247ac09d119f043447a80cc90a7129c3774847843a229a420c8cf078520fe1498652907b058405080e490770c34025825290730a3c2e38900906f0c344684835845a07640fa81c690670aac1c2482d860e0bec1c0825890570d64182481f806e10fc049481785860b1437847eb8056024a090c12109ae245a150c30705420ac43f5480f8a8e1fea3fcc4fb09fa1ee437a871f11221fd62a487fa823b034408e80a28fd70d1c033811306011f8e350869b097e134434287b28fc3040407b848901c91e2615f82d48e8f0afc16941d7942e1bc43a387b30bb6075a32bc2850cad1d663c487588ea31e243a847398f121ce2387c7890e1d0fce3f583f280bf1fac02f40038fd6000a379c81f0de5115641d84548e9720ec3a5472590761c923cfc83b0f3d1c6e420871a8f2f21044b546ed90821bb22a8c83f0aa11c4e41f8712837f1e5c0df475f8f2e1d7a3e0c83d0f811ea641e87a88f6f211c3db4781908e1e0203ec7f500f91f763fa87dc8f5b1fd43d647c7905a20aa3e2c82d101d1eae41687aa8b73214c2dc474590a61d1238bc8530e2d19e641b86788f8720e433c47c1906a19e23dbc8330cf116e640b85b88aa31fe42a844ab8fc612aa3a2c7e1095511563e184548e871f1c22a471f8f8a115238dc7c108a90fce3db83f2837f1d140df47178e8606fa03ec71f00f9017e38d805e8e271c4c02f46f78e2e017a001c6f700051bce37980028caf1af42dd86570c6d27fe1c989fe930b0c344c24a238b56288a54ec59d14ad269e24989a6861f17b41874979858e25e24a5c5a7129528962d08a2495370d6436548c584f62312515c27f14552a6621e8066952f0d3c36a838c931718444c54a958a1e14f2549c7270e331c6402f499d819a000c4ce8722952307ec14346ed8dda000a547c02b041d2a363c0884710a92a2e27b86ca951324e4081884f150f0bc43c2c7970f091dfe429877e925f02344974a8581be0b8a374c00303ae1ba441f874691af045c17f47fb90a6235a151c2b50546019a37cc0030aa21be43c487fa950708a417e4a81845a0bf2117c22f038d29fe1568066903702d4377c10d00061bbc39a47b187e6186c3d88841103529f607082e294f7143c3654a6b8c56199a4c8c30d14d51dae4c8876a94f3188c3624a77881a10643334975861a25d253ac5f10ad529ce01a80f694e3169c3354a6f8a0a140c480473f8e7e017a1e7c527079e11aa0c5c05f03161cfe389883f0e7d29b62f88a5694d708c417e4a698c5a1b12533c6830d391c6640f871891970acc0d088ca94cb13f450d4991932224e2465c43f1195298e025813894c317dc3334a5f8b3e189c33444f5825213d252ec62314b717a433347718f2e1dc41674a5981aa11fa52bc1e10ad5295611082ee94a7104c20c856a945f1a0c5174a518642293e30586b2949b059c0334a4b80760402524c389071e059c494434b869a0d2c03346ff94061bfc1674a47856e24a21b0c35f06c2019a522c0db01fd290e01a809294831a7451fc66f08bd28f6225846e947710943294a3985c207e403380d705c528de0fe82e6946b07f41724a338172) (ReplayFast.packedGroup 6 0x212c42685010f521f1c3f986490a62183c30a8185169523c634185d1098e12e45b888f092df1754639892512dd31e61a58a7d00cd31de0fc835505c12d563f98b5498eb0c5c27886a898e7074c2ea8c1894a329441704c71856e00ac10c4abb8b26184455d4c6f92a62af2636c1f70b05304e6098854955f16445574937801224da635cae7090531a606f8482957316442a28ab898cf109c0c4853098cb109c2974c63861a045c0a049ed8b2215144f64c6197de2e5a62fc2e502ce0b8262ec16b0905316e34186b098b311bc3ee867898af1f744024c558ef20b6a629c3bd01862d642bb4c5186421b1a627c69f10921f344008b1a96c3130c5b089d49483226c45a8a40989b0ebc00f4845884a05ec2658844989730144154c4983f20d7c1704c478cda19bc2bd8b2508dd31162e885450af6202c40888b50fba1a6c337846e988717445918c1a9883084400a8216987f0ab40158c3d83be0862583cb0708dd30ee1de83d4987300cc1d683e8986f072c3784c358bb22652602c0a118092e8630885d10b1e2e843258321104a0b8440481e9181d30ce0dc81f098630cc430c86b2985f00cc616c1e304312e8634185d1174130a62c78c2898570cdc55f4c298ba22c9a613c68f15860b1c56e4c258c161612406c44b09fa203430881e90e212ece2e88bb31835308e1848bc7070920363088c0f1626203405c885705c60c844d04c21866e2af260fc849127d305634184fd182930761a888889837174460c433d867a1c5428086b488b71a6442488010aca116c4184c198a8a163c2b046478d0613f43238b210c8a18fc5b2464790aa216445a87f30d32191c2934c0d869630340334c178b7618e260ac4cb02f623e2609c8b5127d304630888431012303a589c4fd0c22303c408880d0fba215c589846c981f15142c78578981b03741714c0b80760862604c0390431301e0c4836d05de06d413088a6809f013c09d4c0582c2038a601c50b0d8d11ce47687d50d06140c3a28473143605440654c018a3e14ea5ffc2110112085242ec0b3015621725fdc18109fa2fea5fec18117f71a0c5fcc4cb11f128363418a0c97ef078c0ed800a97eb1da445a82cf0ce21a7a59ec7cb0a4d2b3634185d10b2a2b3430786150d362da4421841f085223b453786b495770ef427e8b3d0cda19cc55d4bf38be6179c1fd45898b460f142c44bf184fa0a040e34bef8d0a172c34d4bed83d2083a5f5c0d305c92c0e2a38b0297d30adc152834b00ce0b9e06b82e697cf034c48c4be581b62f8e244848097c31b443634b9b940224fa5bdc4bf173525de16780a7016219c416189770de21a6c25f84d116f52f7e0e985dd059e19c434d4bdd8c4e160a5edc10102b603f25ecc1fd042e040407e815b054d2f5e13285310a5601ec0ac86f697ab099c1318578979f073c0ea8bce97a70b3c33a856297a3073c3784bcf814e1bb25e6c25d04a617a411e4bc783422f1a4fdc62113f52f2e3108582938f0abc4e34bc981ba0b9a5e3c19100cd2f16243847c978717c40f08a9d04ba006c33f841707692f060ce838e977f04542594bbd80720fa2422c8450d412eee4a986b290731dd445688b50f160dcc3b0c32b065a1c743898761107212e42638b750f720a745dcc6850b9e1a6a41cc7130ec21a7435086850d0e20e448085e105392ede0c383789743163c5d04bb58ba226525d9c77313292ec615f868313de1dd43bb80ab116a215c4ca869d14361acc24f84070b621ed25d7ca1b11bf237c45f4bad8e2a213c3768bab91ba073c1674ba9852e20e62eb8838974f141450d4ba58faa11c25d1c0c3077a2e8c23786770ce60b5c3bcc7790af52e8e3ef87db0efa1f1416b86750af5241e35a89070a550b6635988e705b12b3656686b297432ac43088acc954b161c2c081e90c162a943a34b9f92a62ac2562c55f158a0f525c5c687143a2e2c34e48038d4219cc4014b9d89722e6e343869c9733131c2eb86a0972f1a7434d8407172b12e43d94b938d061dd43bb88b510ae1a742928a1a9723194c4f889f3105e12e426386850f2a2e325c7c32102da0e125c6c37106f22cc41958189120123ae30888ea971722d43eb4b8989fe13e44804b8781720b920f2c4f703c92e161678b83815a205a5c0c4e70a792dfe38a80a50dd927c64f886a096fb19b434c4b7b8b961eca5bcc1e90afd0f9e04783e696ef0cc4199890096e7171c5b94b75851e20e44808b738d0a1a6a5b8c6150c1e240247cc8f90d392dbe212859312dd2db60bd88cc96d71eb41ed4b698ba216544f948f791ee1a82475cab111d615f25b3c09701952d9634c88f70a4d2d8e23f82e5050205ac1b249e78b1e18444f3498b8b1e262a4f4c61113d12d863b986a096bf13f427f834096bb265419788b896b70f9c1c8855e96b32c942384a4f91da293a5abc645153e1a2c3594b3f8ef61ddc3ee8857167d238e47d852e8e230b8417283210172238c35b40458e261c440224b55884a14ba3e5c7cb08bd2d363458b4c96a7112c2354adb8b8a2b6a5a8c39b102d2d3e3088ab10d6e1a2c5534b4d8d1a24025a5c4fd154e21041ca83d4969319cc2bb4b478d1a1ac254fc42b153d2d1606189ef0cee11b25a1c26b06812d063fe8545101215da13cc66b0cc209e431c4b3f88da19bc4b04b3d8aee204440687dd10ae11ac589c66f1641))) (q (ReplayFast.packedGroup 6 0x36b6345868d16ed365662e803b08ae364c4308d9501ed31ae3378c6a98bb191c62e8d82954f1acc6188617154d36ae0fa800a98bb115c24b83c901b60b8c1728d95050203dc01a8c5d00cd332e2a586170f6e332a59ccb39113d36a633e84969b4f28640334da58e4e032a6d1c18f0271298e08b8a6300cd3686270813c9b3f34940b1813896031dfc3fd82f105ea151c1928b010449367604b80b6939f07f44e789609b370ccc5974d9989fa2d4a372c5fd0dc9365e16280ca996732cc1674cbb980e0dc2388c1770a55191e0fe87110912124c43883c710da2d2c32388f183fa16842c3464790ee21d443f84fd10d621ec212859518f61a0c5b485d1052e191c4ca88f110860ccc65d471183fa2714437887510e2112c43f84fd03fa358c3884d9581e22c626c9c0b310dd36460a1801f09e20eca58cc19b14092bde57b8b18802b005400e83e89b1f1c846ad4d8d81aa25b26c5c3d900ea008a6c4c63306be1b2a6c3c41d07a92fa60fe8be89b0b19f4437464d924a19326c1c0b310c136060d3834b05c535fe0fe8be9042d2806500869a9afb104c2794d7b834e0654033488f8b42223a6bcc8630bee17a41fd4d778bde17941fd4d758b4221e26b9cd4110c10e9e1d383fa9ae31e9c1ea4b3d872e2cf22cdc59d091a0f1401d859b12820fac0fb80d51a1d005e2b58017076a294c205853a9adf17ec2f583fa9adb03ec08080d9006a019a6b5c32b051e0dc26b4c19b00cd359e00188209acb066c07b4729951e0ab4394800a9ac7182c6a44d618cc202443314d5f8cfe21ba6aec1ff0b0d356e1b08a38929307d44a44d5983c6011c00f4d5780520402603c177180d355601b806691e723cc34d4d53805e03f2612c1e9077630926a8cb1114cd353e542800a9a9b10dc1fd4d4b98060fea6a4c58b132e160a6a3c67f10ed3516316858a9a8717b41fd4929862e24a26a0c4e109e20fea69fc69b1a7b19fc65f4bab9756213a69dc13d0282056c04081ae92b7138c247895a9a73002c691c4ef1a4534de66782ce9a6b10d41fd4ce38a1e338a699c4e909b20fea698cbd118c134be1d584609a5b18ac0334a6183262982695c1e906420b7a694c293176d349e0c380ec914b22941674d258272050c25781269a470ebc2304d21872211824b1ca8f12c6002a68fca8f001534765fb89c09a37073c0eb4d198bb61ed268bc5a1197d3456450855e9a27022c0488216945f28bc167471389b61c4a688c5c319ca219a687c3ad00151b9637286a895972b2c1bc4d0d90f221c4436859b10ed342e29584010a5d34261948372967f13f459f4d0793aa24943244d058726117a681c74b158d34060e78b7e99ff062414b837899fb06744194cfb814a02b44484cf399e61a7267cc611164d33de14985d9164d33d61de846a99e70bc41b884a5175133c60d988a699df01340a04b958de22e52676c5d709a21a82675c5d90d35070e0e182fe99d306741c2497d872e174422f897d0d31339e05c847099cb13b418886a899c7121423e4ce183121c72655c1df195532d61638cb499bf122423e4b8f89fa25845c7852a927715141de893b13a9337604b82d699b70afc19782d299b31e5c14582910e2922de4d588b713291bf62ca84250df9335e1498ac093030afc63981d313012b062ea8c730b1e2b0266acc5f18ee019a669c9d10b2a200441484250c9133461b888b7127d333e3b68895114221244dd4ccd88ba1a72665c8550d653326424867510021582663c8ad11da2cac662ca2d0d69330e05486ec9983285c3844a81815e217a41dc30d10762a0265fc87710f6174443e4cbd89ce14ea65dc8ed14c920ee41d82771976058c53f4cbb845a0c341814bf1857e27ba41dc22d061a076441d830317e2058c03342a184ee0a841b34cb98ba2159a65bc87f10ea1b4c43d4cb5866e0b4a659c0b1102d32c6334840f0cc5307e44a8c1e995f0ae41c24cad8bce1aa2655c04d04b932a635a82710d61329e02f8820994b08a41294a4d82360bfa2dec5bd05f902261c7838904ee02245264ca38bb6311626386a097071a0c5f789950d3a176c25c890091df1da445a82cf1706318239fc8ef06e50d9662f82e1038e09f41b2418d8e7e063256fc1e915bd2f0e11885e90c4217023ddc5bd06091c4e08d84b28c13163c62243ff855e2f0a1e7c4c30d061a7442188ed16421f5422584fd08d621243e6845f109a1fcc1e7896104e226340aa852b0a4e01e437b879f07820ffc38987bb0c2210b2300c60107ee18225bac29716e911ce228847297b316845ec4b618b222d824f4c58f13d1271e2fb89c6962b1a1c58a4a8f855a2a3a4eac59113a930e62d48c38985f16a46174c1d8daa3072468c31311a127ee2cf89fa9943045c0054c9f8b661be264ec37106f20c940c486f69937125454c4c99877a112c2a28591072e158c3fe88050faa1eb423783d90172008407e4c978ff61ff264ac23106052ace20e8ab28e0f1c1c3a34c93917a1a82648c0e501fd323e26b84e307f532361cd81d50ac5322e2058446847315142c8856083870d1418181c30471322603c80770c9d2d263ea8809169211ba643c67b10f932160fe8b4a990716a463c8c81856e302263fc34305c131f64378c7b8cfa21f2547c1df151d2d96620821103b2002a5a5c59d0b0d06162ca84250d06174434c8b651092) (q (ReplayFast.packedGroup 6 0x14c4133829c80b321dc05a886308c60cbc6c98861115a23b45958cdb00b21fdc3f8879511ba1ea405480710a0205dc56887cb10ce0e5c1d3886c80e3039c06687230e4e1c9437687a103d606cc0f686f7113e0f0c0c4807110ce0ddc1d3807b10da0e5c1eb4059915a336c59588ed016a039c0548b0b0172118c02c864703da319c43c894110d92676231832f1b6d214619780a910a21e2c5988dbc90a302a419788ad11da2cac66d899d0f261fcc05a8850933b0dc4598829105162a4c066485183d22c2c02c864703da319c686464780b203340f58a928a4b0a4c4ee88fb06e90176437852510d5016644886f30dda1c9c066805d00b22c2c19e868b156d14966dc8da1057e08cc1978525092e24346c9844b1a2e031c06488610cf621dc1d388670d1e309c56186470a92216c0ea86f10f2a1e1464e8c071a110e9e18c803b10760d9c00581df009a0c3c6a08cef02360e9c00f4647913e214456145259b42039c231848d0c8e19ec43b81cf03aa14944f18cdb115a1e2c59880a91339278e4368877072e039c19782bf0152000c44886f30e9e1c9c066805d0a022cc40bb81f30f961e3c2a28459156e1a2c3e0452590ee07540e7886d072e0cbc3c48775115a1ddc44d878b10ae2cc41b883730152062437886f704ce1adc29286b28c8f12342318da1065e36e4119867b0c8e278c66d87750ed227e24f1c0e713f222543c78b3106e20dcc1318189147d191e19780b30f1221843ba83190ed2227c433883b06ce002c01781df009a273c00f80f10c8e0ecc14f89e29b7321bc6d0886310d60cbc6dc8497121a13f468b80c9018e36f445687d511da2d5c66d8d990d6e168c6dd4dbd8ece1e2c4fc8371016a072c148828b114d2d5e27e832f115a1f544768b5719b6366435b8dbb8aea21e26dcc32f01ce118c6dbc67b10ee074c4fc8767112a22b43c78b2b19b62cc41b8829104c628fe38c872701520332292c525147d316e1888c5a9b5b184456046fd83a6175414986fd154136861198864994b0a7c6524cc7902e072c1674cc5915a23b4662878892bb06cc063895c953f0cbc66347b1953e186c3d8882308461c72516c8ad11da0b545168a1a9a2b06042658d149b230eb42b54d7d8eea28cc3c44d17967e1e225abc8ad0faa23b45ab4b7196e22d343594c258896113c06649078f92117a3e5c9070a5619bc3e54b578e8e366461286b686cf0c4408b88d7060608c41148367027204f402884e107f51d9608b8c9507f50a7603d805f16ae1d9414e43b9877200741f54ce182ee338268ac8b914cd339e00d83b686cf05741b34c5b823636825fec07903191f3e3e7866d1a292d2e03b8dac939f01346c84973809a050c09c801f095e35f21efc689167108ce43f887510d625cc119887d0d062ff40fe8c5b05ca21c406b83cf139e21bc42a88b5132a299c25a84611a922d2c4cb83c707be085c3d7810096972d2c68b858697fb21f443c8a05079621c427e8ce717fa2182673c87d163202e427e8ce7020200d401d886d14720ef4190847111c22992673c87d1632035c06980b9079e21bc27e819b00ce31dc4338ac310aa216445a87dd132a11c433f8cbf077a339c4364b19963203ea4b9c86b12e636d633e8d9498bb16745fb894492e708cc4b98c5b03fa352462f82e1050a019c01a819b0201316e0fe80db13b624d46a9800a92e708cc33e8d950cfa21bc33d887710f228141e58871101a21ec4b9803b0b5636d462e83b892e721bc406887b10da316c64c8c77062225ca6dacb1901fd339e01d8ce699af184466b4ce78b560a9c4d38ce69b6700ec1d485a907d5343e43b85a907d625246874ce7929e002a4b9c1c903a625cc153886300ce17d441b4c5b90da21bc62d886696730b0459c48a58ce219b4452446b8faa339c2354b5993da0ef45ac4db186e61e2c3c688ed0ed2261c1674daf82aa11b26d1c1131b452d8e06d8b6305c5281606d80fd01f6021c5024dad80f614ba6d4c3ab003d36566c988608feb13ec3fa4d698f821e0a119c23310fd34ae229809708dd34160d9857a98d707641078c65853e29fa62ec0d700760a9c10b821905ba005421f8a38822304440514c5b95860ef442c87dd1b312a9e0fc820e846708cc43a4aa386e60dc403b828b0319191e40f86468e931bb43a481f088d723b4235495d802602da119c23310d511ae3ea880908d619bc33986b51a5615ea323c18f00cd08ce323823310f221bc489848910da21c41de84fd12ba02e423887d70faa1f6445a87ed10ae36a443e8683132a299c50d8c5b1862101c25c8333154d2576437848910e213f43238879122621b41de8d8510fa1a0c5fe88611546216c42a88590f0a22d43ee899514ce11c450e846b080e19dc4ae886706522bda4aec81f12ba0b8c1ab8066954713f45518a1a955b01a451c4aa78c2e24040c48c6495470c8417149a18c2e1bea40fc0351ac908ce323823310f221f434184c3079e299c438890d1086212442680db079221b447687cd0fe6319c40f8a1b18d63414553481f8642272a139c18f1ad108ce22b864718ba00ec6ca80b901a6035c0788879121a13f46c9898d10c21f543ec87ed10ae2b0c4338311103e019c0fc835505fa08cc13982350016083c6a08aac903f13f4034881f10f6268456a87e51b59207e01d85ab054e207c4a78aa30431) (ReplayFast.packedGroup 6 0x219c1978865064226bc4f0887919ee370c4314dbf8d06133c5338861096a067c1868991149a36fc1fd4dc381663706430830d1a0533de3088683052630d42ec8cf71086213c425859311da1e543e3886d15aa0de4327849509ee05b420e85409a0720ec52682fd11ae08a4118800b03260fec0268d028c87210c42788ed0f2a1acc3218370937b0a4c4de8c349b7f01440a14dbd95ee0b526ddc1431b43013400542d9865e1a0c4d5837305b236823e5ca9f0f952e4e19787111a9d2cf60b98b3c8e231e5446e837106e60a5c147871083e318442e88683132a2ecc5c98843052e0a3c40488ed13161acc0d9832f03e136e63de842e9b6f13b418c86a89b43060c44640298052024a6cdc32f154936663418a2f0d3a19d442488010ac5365e0a6818c95e305cc5784d8d85de358e0dc81f29aab064c09f4d4f8d06210c42788ed0f2a1acc50d837106e618540a6829703191d9608b8765027934ee22c869c8ecb136c2758764853b0b04194829c9a0713ac0a141f19a0607c268bc5ab054e30240fc8210822303740884c098b560a9c60480669a1b27246a74b238b2a2c8a478c48b078e23c267ac49519e300ec48a80fd01b60f2a068c8d9020203ec01a80d100cd33be1e5891484eb16ac01d8495042a086413a82a711b2036606c80fe985324fc2ee884910022752557c03502011d3617280ff03f22362356c545077a112c168880911da1fec6148aaf18620b0c393874d03e111ae33688090d5a11aa66cc8790b222aa265dc31b02851bee26686fa9853112c16887d508d61fec51e85051b2d309e24a88d901f6040406b8d5496470e5c2e88b231971307e24589d28d5b1ab42bb49158b562452603c69b109220044ea8876979f112c67a4ba5897a1a725c9c61118512c961de8a3d164a15f25abca39006a06a40804b3d83061c520f5c8ad11da07ac65a4b2d822e34ec05149af8d560dac4d74adf858e219a4c3c01b07690b66131826705b12386470898695b317c43354ab581be11fa551c21b05f9277e10d8244917709fc45d48fb98be0a9c1074377852e10ac4ef837691a723ec1b947bf801e234a387c70f0f7d2a4e40b84550ff528fe0e781d5014a075a15ac975056a20da4f1c44f0ff5273e131888c935f0164540499d88961fea4c7c1fd11d125ce02c895d90be24c6057886e8b6316c43d9490f8d1a13ec35a405980b221fa087c133014e043a473cb3119b22e32467c8c90bba324a3fbc0130f12025c3fb48519662032427f8ba50f1520fe49889f88fef0dc41b9874700ee098c67845738d060cbc45688ed0ae61e242338a1a8fe32a344c447cb865e22b44768cdb0d6607a46b147a18d060afc059832f199615cc3b3878b108627e43d0899514ce004c05484bd099a075c4fe81b30f861df466d4573857e0cbc45688ed0ff615cc66d47b1865e22b4476890f19b51e8619783731546052457188e716551c460b786468dcb07640fb8212853b1a3c56c8ab510b60a5c14787950f0a0dcc584829c80b3016443a429d8166063202cc05910d508ce60f88c880b31b9402c8233053a016411986e50e22219419782bf10fa28b4197878b108626ac6cd83730cfe06245c9887719b6098c5c1471189120a7622b80e710ca0cbc15f887d10e2345414e46e58cfa0162323c7150dee2f3c659457583961bb214eca6510b623743be82cf05a62574595405980b221ba0f5cadf0d6501660f5805904660a7443543a7965a0dd214ec0e70aea219414e8d9501660c341d341eb80b208cc43580b30c8e219419780e708c621f443084c30dca0afc1d38a67145e07ac42781c9005e25cc3ca89ae8dcb039c14e464790e215d61e7887c853b21f41e7829c874f21f434184c30d3a219c3238842853b0afc43e84c3145e218c0e9885083d7363441d800a80e3008c1ed405d8b2a1754212883e80b321bc43580591b42039c02e83191b290176197805d098a218c430831110ce1a3c03888ed12c2191a02ec32f0152017468b80c90dca218a02ecd9310c6214443081d3062227e443386470ecd01666d0832f00ba08cc15f8d9310c2016443884fd0896345c06380c901721b94431867b10ee02d41d387670f161f243f68575096a130425b81eb053a219a2bac45f0a560e5c0b6886d007603e21d3c67b10ee112c27e8da1065e08cc45687d511da336c6cc86b50d6e2afc2ba868b0d1a09bc43387b1074e07ac43684b516791b9627e832f1b7a22b43ea88ed16ae336c6cc86b70aea21e42ce85a30b4221dc43686fd10f5191e34782bf065e22b43bf88ed16560bc456886b5013a129c46740718f162cc40548dbc80b336841978d9310c20afc02e823301ce2674431867b10ee016425a84c1096e01c43b3878b016a07ac433845901520a763478b031ad20a720f5c67b074e20ec1b3800b005e077c026801f0766271c3724071846622b459580b9153e1a3c433883b06ce002c677898f08fd016643b886308c60cbc6c98861057e02d402c87670f161e943e487ed0152191c038877503d61e041d3829d10cd01c61978b2b00e2336a323c5010e210a763478d091976227a0f5c77710ae1dd43c080a9057e21dc05a8863065e364c430886d072e319c22f866f089a1ad435984f708fe03540f5816d053a002c0d8883b0dda1bc4433833d05de098464e429d805e077c4e741eb86ee)))) (q (q (ReplayFast.packedGroup 6 0x1f543cb8a3d179e1c8c2828b668d5b217c355836b00b21484437848b10e2112c3d08865077a02cc3418a1910ce09e40548b150d5a1f544768399147a2f3c61886b31a3e141430b878d01961bec52046ad90de2c5405486ab06d6217c02c848b10e2112c3b387c910860b3c22f84cf016a0b0c26688630de211ae5dc87b287330c841de87d5101228f45e780b90d5e2de416f4279877a112c341839904f21f543fd8a3d179e0b0c16285050de6369213cc8431999008e437836710f61aac1b5885f00b2008c43c85a10d021b642358495087609e4330866917e60a9c26c819712ad11ae355836b10be0164437836710f61a0436c802310f2168443b846b03a6218c2fa8947111e10d431083fb09b21aa418c8d8288d7217c355836b00b221bc1b3887b00460f64432832f0d021b6443c85a112361d9c45688ed0e8e07a4356846b0cda2f2c2c1860b0c5209e435c88d9086a13dc1fd84d90a7911ae356885f0d560dac02c886f06ce21ec340891b0ece22b401183d910ca2cac05c832f0e8e07a443c85a108d621c45e5858308fe09e42848d3488d721bc43b886d072e112c2358d828d5b21bc42f86ab06d601641b3887b00460f64432832f0d02246c3b388ad0e8e07a443c85a109160f1c2c3446b90be1aac1b5805910de0d9c43d868112361db445086d910ee159450c8d1087b321e42d088f103fa2f64172802f01b6034c1e38d5d0015017e15f832f0d06265445b8b5d1086212403b88ad11da1d1c5958d8d04c6017a13cc6d90c4218a446c8d330a85008e43b886f06ce21ec355836b10be01642b685450ef221f436c802310ca11ac1ec803b0b5610ec54c89470722218c0e989f90ece1db445688a11656159405c85c30cc209e431288d901f10f66355885f10de0d9c43d856d0a8a0dac1ec805888d70dac02c886f092a0f664368cd9072e1b6441f81d30166218c43085f51b6d008e437836710f61aac1b5885f00b21de443e88770ada33d4011885f0ada21bc43683c919b20e5c4e9887119320ef423581d5039e1e946c580a91981008e42f85450ada21bc355836b00b21254245886d10e233641cb83bd08d61e943fe83d900ea02a464685630046073c660446b877a11ac356477990ee21bc1b3887b0d560dac42f80590a421a0c5438865065e1e84225887109162b3401d85ab122a2a641dd83910ef21ec43b3884313f215644ca47798a8a20fc0e481d310c60abc10981e90ef21d1a566c6ab06d6217c02c85210f42113c226868310ee15144368591072e301c614883f0b9602d468d4a878ada21bc1b3887b0d560dac42f8059150e33c442f86830ada21dc43683c9072e301c61489d30b9621c464c81d5039e02a458a81d6950f217c43b868310de0d9c355836b00b2148424a848b10da21c42c88397180e1ab41de8b150bb6172c3d283d500ea1e5c6dc4a198d1e2ce248dc6d9113e219c0598861033e339462d8bf28ea32204386c91b13f11916341864514ce12d44ca85db17de24fc160854516f61ecc3a5870d0ffa32343a881cf03ae08dc0838a870f851d463fe8d210ac51c363bf880911da0bbc4f68c31186519161608545108621243bf880911da1fec40082ef13da30c42298c8d03721d22038c68314361acc56685050a061854322829716e21bdc1ca870d1972075403841bb880e2c5a02fc71900be1c9c3a78c2503e606ec3e0461b858e22b43bf88ed196a2624359826f0b6e309c30d875110450c0e08b88d7060609f40c9876486cf02bc1b346e381be25b21b3c63b0dc602cc1b38d4f14312a866c6818c943318ec37189af0a422864059836710ca219c68483711ad601dc55043678166286431d86e3053a26bc355836b10ca217c430819f09da0d9c43188810f1a1da44fc81d315510d9e18883669b1b05245718d598ce20b521b3c367107636ea613c2c70d1e363465a4a198c761b8c0598a19184e353e3c5878d0efe23b43b480a910ce1a3c160889f0d6a0bbc17880b5036a353a613c63b0dc6286405989af0a420dc414b828f15430dcc6ac88669433217c059863b0dc60a744d78861033e13b41888a1910c622043c68143027a1ffc08b8aa11b2e21e2550c1fd18ee33546138035010621b462e820f10ee07245504d9798e62aa26acc18d1a3e1a3c16086b5151a2c226a7c15310a5347e1b9837100ee365a661c0b519850dde0c4837699971a2c6654d07881a103c3544bb1815e2ec25c5c4b91715340e2c98d0691e312544784a63861a298a49dc591127525be2c7896e8ecb0c343b24ce78056356266bc1a714e52cce20b8ce6943328644ba4af5906a07f41728cd501a6347a3bec0e100cd1b8e197832906420a744d7886710ca278443c80b310c20c44681886319ae2aa231fc29705f705f41bc429d90fa21ec05786e3137a218c34189af0a421aac42f829d10ca0afc05988611a9e265457a8a670b8632fc25a84bd03c2369c43c82a110ce0bec359885b0efa1e146de42fb8c1618fc474837103d22cca150c19f061a340c09e816305f60a8412a4da7935e148422c87a0853b217c37189bd10c626bc290898f132a32fc0f084cf10ce0a7443c81fd0b3a317c4e08bff19ef0a7c03344cf94ce12d434184cf10c20c346df835506ae369a4c7c6831086213c6a788ed0e222ac4359887710f2182c4c746e38d560dac3718a810652) (q (ReplayFast.packedGroup 6 0x21ec157807110ca09e443e80cb000e08b4068811d096a323c53380c1108607a44568746823b217c355836b00b2005c248846081a32ccc1db841504ad032e355836b10be016443e8279002e00c443b81d310c6017c43d856d0d06032c25a84d709c6299c1fd88430bd208c452785c08197217c00b83c90d560dac02c8031039221dc0e9886300be21ec157807104f212442308b330196002c1db811d07ea10d420a825d04ae0be411489e511b23002065c01710be1aac1b5805909221184432805f10f600c40e98863055e21f40e4802f075e04841298257061a034443080cb042504860028491046208a41fd88d9024226cc64840d18b86196c32e8b5d02da150a065c1e904061d1c383825f0eea05f40b787690c8d01c6248883518ee23640688101005e002a02fc0170cfa01c431d80310392217c355836b00b2005c290887d007619fc43b8cbf03e2265443c805f0b4625144324071802e19fc00b867d006221dc0e9886310da165431d885f0d560dac02c80170a4221f465f81f1132a21e4421884911da1ea4400805f10ca0b3457a887110ce0ca4038405f9726213a018c0170cfa1aac1b5885f00b2148443e86830062219419782bf13f228bc3b388950ed222b4476878f109209d43a386b306e626540be816f16f613441378afc806300c443e80170d560dac42f80590a4200ec02f83a90b52326c43d80cb131e26f44ca88630b86295a065c85f0d560dac02c8017092236cc19089cb13c20f2a02fc85f007621f4355836b00b2005c24888770726032c48a805f16c62f641e5405f8b56217c355836b00b2005c248836700bd032e43e86ab06d6217c02c85210195017e42f86ab06d6017c02c439390be1aac1b580590642017e02f89e110f607c443c4031802e1aac1b5885f00b2148413c803110c20d9443289f90ed209d21b2c05909ce1244230819f16322d5c08080d305ba00bc01a800b19aa0d940ed81d9166632ea018c0170cfe00c21b3c35706aa0a9c46c8067006a287c07f403184f221f434188770062219415f89f9145e1d9c44a84bf09a222b4476878f10921d1c5958a1b0d660dcc5f7826f02ae05f4480403190ee09e4436887d10be1aac1b58059002e148416882cd10e200c41ec80cb90f632fc4c7899480631a0c2c883bd006212fc26880cb17de25dc3b3889511da1e3c50d8c3106e20dcc03b8a6e859b2f9415ac0db146a0f2213cc85f0d560dac02c801709220c841978b5710c9032e2c885451086213c424880911ba20042bb8cb30b6208e2018ca671b3228bc421839507360b0c1628a03102e1bb42e587b30e4611ca011c01d0015005e00b887d0cf6008a00bc0230aa621bc1b3887b0d560dac42f80590a421a0c00b85a500620724065824310ca0afc0598275116a02a44ca869d08b202d43db87a1036e327a13ac78d0eea21544d583730e8e01dc1318aa08487125401d8915128a09d41e540cb802e21bc1b3887b0d560dac42f805906420cbc02f88648063217c355836b00b221bc1b3887b0046005c01885a5092a148413c88650076252400580d30e99017e24a803b1396278467740318b4a00c41d68c9a802f1a0c011855310de0d9c43d86ab06d6217c02c852110da005c0e482430ce606dc065832f0f42169c43c805f0b8616cc2b58551154a0e44384881507760f1c2cb848b198a1e9405a8d8a819721bc12180b3002e06dc436802306ce21ec355836b10be0164290886507b215b42a583c901960ad4341855306ce0e644ca869d080e12f42f187b303a202a437840cb8486217c355836b00b221bc1b3887b10ca005c1ec854b016621840db8673039221b419080cb10c6272c0e88871077a0b3425e84cd155a2dda166ca670152354442186f10de60e4c39384730f65090e341886f0d560dac42f80590486219419782bf059a122c23587b710aa2b9c6be446b857e1a0c51688431a750b36011886f06ce21ec355836b10be0164290824310ca169c3418871078e112c3d08d9b10f1090e437836710f61aac1b5885f00b20f642b683c904860ad660f887084870ad442f86ab06d60164437836710f6005c1ec886d0d06008c2a98521089602cc16684bd099a0e644ca824310c6178c2678ccb0582219a121c1d11772090c3d98371102e1edc3c643999086213c3ea88ed0f2a2f3c6188d1e859b0b3441842b590be1aac1b5805910de0d9c43d801707b221b434183210652219c4e588710732210c05489950d3a133c20384bd10c62ee40e881cb112d032e437836710f6008c2f88329056a219a00bc86d0d06008c437836710f61aac1b5885f00b21484356827910ca032c33a80b3059e21843b38895033e1f54476878f109226542e185a707b215b461883c913a621c41de8bcf147a13dc68f80b9064203fc16f8207002d09e6341832f13f202cc3b38895115a23b43c787470d6a1acc1378d1e81971ab4436868310de0d9c43d86ab06d6217c02c886507b215b41e489d310e2112c1de8279143202a458a8d5110ce133423587d511da0e645e78a3d0d6614144d080ca88d721bc355836b10be01643b38843059e133c05a881708d6218a356c86d0d06008c437836710f61aac1b5885f00b2122c1e386ad10f216641ec8d9b10c91ab643786ab06d6217c02c848b10e2112c29083bd0f421ab433a854b059e28bc3b384bd099a) (ReplayFast.packedGroup 6 0x225a198c3fb07fa2402197cd6f10c50ca6621887686071b4c36386c50a2634b20f8c4cd03e10b6651586c4859721d453d8870848732dc4b2887083e3178435041bb8d0e2e920becb030ac50476165821f1311037e20b898680e302d402fccc70de100b60e98750802f07c41cc867f002e037c43a81870732115c43e887702fa04744328863005a017c03883731a2a2ebc43881bb10c213dc433883b156a11fc13c835500160b74547877c80bf00b400b887d023a218c1948398805b005c43e811d10c60e6406f8875030e1a0c02f80e706d6121c43884fd00e22fec1b288f906660cc44308867096a20ec18683d904860e94028800b0282050c0068113035e01a40168b83158e007c427881703921dc2121c0df10ea21f45fd886109fa005c0c3868301ce0dac47c8365096a2cb443340df85b214841cc845710fa017c00b8877023a218c06f8865065e0afc05583af10c20c0c43381bb04860dcc1b88ae519b6060c4e7430390760c3450483ab0606002a06fc01710ee21f408e886300be0e642478683082a02ac430842910ce06ec160837306e22b940c180df002e06ec1b88373023a0a3c59e8753075110a6273827906aa064c1504415802e21dc43e811d10c6017c1cc848f06530c84194886704f209d60558860823b09d408e43d986420ca417c886686cf030c1b343af857e0cbc34185d10e622d74421884f0c8605cc45687950fee34da1b3c4fd06cd0ea616086830ba21cc442186430efe23b469b89890d66073c57643999262005a1b2c32906c90e4e0578d8480bf017c0f8c1f11b090d9e59f89ef11c22d121b2c8df15850d5e0578d5e80bf017c16cc1f11abd0b3625c80d0854320ec18681430eca368214ec5b7048d03462f085cf0f71017e43e801710ee017c43a80d110ca26bc0bec32f030e1a0c15f837302fa2d745d7878b03aa176c2e580a50ff1034643e887710da005c068801700be21d40c3887d10ee1a0c14e811d06e62ebc3c684fb116a23bc5f78a3f13290a7600b805f10ee21f407386ab06d60c8414e897304ea218c055886110760c3417c805109de1b8c0a081430016044c0d7808703be313214ec321002e017c43a887d10ee039c438849b17f626bc430886f04ea218c13cc2f904c320ec27780511a4609e202fc87710fa21b400b805f01a30344433424386521a0c3ba88ad0eee1e0445a878b10ae0bc45f7899514ce276450d84a71a310346194868303760b0408e8d0915ca0dc40c180df01a20a3c098c1d51a01037e446826704c21fc4359405f8a4221f443b8683002e037c432832f04860afc43880af10de121402f40df90ee21f400b80df015621840f8886f09ce0474431830d130a1cec0c98142823b24fc0e98cd1109e0a2c098879515dd037e43b811d10fa005c190827510c60a8443c8a371452037c00581df059a218418682f9138e0a7443784851a450b3605580168543005c43e887704ea218c190811d0ada0f240f8886f090a120406f80ab10c220ec69c82f883e302bc00b411d802e21f44368871078e02bc43782a10156218427381f110f20b3443182d910f603440ea81cf02390b660fe85a105b216143148192859b24fc0e98cd110860a2c09888ed174d07c600b8871015e21bc15080ab10c2139c2a2859103e221ec0188863061a0b640b68193059a0d540e489c705f10b6641d830d055e0b6417c835706aa019c220804b0fd6328409f42f9861a264452683fa85b320ec1868051138e04fc0ef8ca0859b1a0c1b98db10e7e1e3428186170ed21ffc5c282390bb61eca018c1d300610a8600b80af10de039c190827510c60a8443c8a37180a02ac430830d09ce2644526830107f608a40288d548543005c13a8863064202bc43781f110f602ac430830d09ce264441d8a4d07f6271c02881df04f3318c005427586620ccc49f81d3109e04c43ca88dd06f22e145784243865e2ec20ddc0ab037508b62a5857683770b0419486830f161e343bf88ed116a0bc450d89951272054c25380a5037505f6197870d117d04c649f8291109e1bdc46e8b848243061c3c6872b0fde2edc0768b4b0f7d047634185d1023a265442188ed0d661ad430a850516fd047614b842916d103462e88595132a332469b40c18bae1ed203bcb3308c101c627e8bae80bf017c4fc88c9014a02b40e786f100e22a7c3c5837302e603a416c40718ba222dc5ae828f15e1017e3b3876911da2c346be40318bba2e6a00bc0170cfa005c33f807110fa1a0c02f887b00620724355836b10be016443b81d310c600ec2d582af0426090c0f48865065e336c3838775115a1ddc45a878b10ae265434e8bef1356286c3598ae30bb601dc24f8267120101c600b867f10fa1a0c02f803110be1aac1b58059002e124422b852110ee01c443383290182219406888ad11da186c4bc8a1b0ae602e427b847f10e103461608329039e0754341878b10860dcc4ca869d0aaa04c413a80b70197026c3db40c180e2219c194887710da21f402f887b10be1aac1b58059002e124416882cd06ca0f6443888610b221912038c05f10f600c443b81d310c6005c355836b10be016413c8071018221e45e18c8f10be005c432887d0d0600c40e486ab06d6016424887cb0f16210c1b989950d3a170c09882a110c1030642f86ab06d6016400b8031039221dc0e9886300be))) (q (q (ReplayFast.packedGroup 6 0x1dec05680a50ed21e0439687dd059e07240e786f10e6a04c401080ed02da05cc0c38875015609ae43084e70542219c34482f1021a12a4253846c82630864107858d0b4221e40f48ba2817f0c8405f858d0b4221e42a2813084c307842f885a7129622ac2b583b1007902fe190892110f215142c88130817721f443280af10de003c1ab887704d621d405d887b197e091c436848704f6098405f827484c3061c15f861b0e0e22fc05c81e90f1a11fc3b48519135a2ffc67b8210817f09ac43a80af10de003c190832318a202fc43385150b1e098443c8a6907f509ee0c382bf0b1a168c69b887903aa073c05f861b0e0e22fc0f7879113ee1f1c4cd40bf857e34dc0e781d506560cb405f87910f8e266c5bf424790f6061c15f8595084a34dc5c881d5039e0a3c14b824713ee186a05dc26b10ea061c15f800f055e09ec44a82cf0156072443082eb017509ee1358875030e1e3c4248bb706e61d841918c5100d209ea175c5ab042208640f480390e0e0c8c628827b90ce146428240bb84d621d41578187017608440f4870706420c8c62888670a320c3446b883b0a0a30fc00540bb855e168443c83c904f6061c30d870706e602e405d81ed0f1a1e4c24188b50fe613dc0568bef0a56342c5ca427b86420c8c62886c510ce146432a88370a0909ae057886f0b6612142878c510c3602ac0b68b8110c1091e43d829718a21d8427b8b551099003e00782748487076c10841318d8a091c36340bd86e61e2c3c688ad116a356434d402584f60172007c0af10de19f4431800f05a21aac43e835710ee00940e985dd015e21bc25a84e709de137c5fa887507f61e343f781870aea16bc5db8373119e1a84148828b068205440ac86710cea19dc421884f10921d1429688dd10022e145878564804b003c431887d06ae21dc0e985dd05a21aac05e81870d5a15d4012887102621dbc44a8ccf0e5a1fcc3c78849176e0dcc34d8bb90d420a44145834102b21a1c26381550f2e1ef4076852f07a610b2098c18703a61774057886f11922f7c12186750586213c424884d015a0a4414587950e0a20043f98b7f06e615942b0815502b20e44230848701da14bc1e9886c817b218c43e81d30bba02f443386891326227a05ec87d05d6218c0e985dd015e21bc16886ab017a21c409882430eda22543ae878f048a0de41b283708487074c2ee8bdf170a213c3ca875f06f20dc4122826b15e104c61ac887510c61aac1d482930d8a21ec30586270c5611cc43c819312b621b4171859104720ef405c8b490ff902f61ac887510c6177443781290d56118c242850f12ca090c165859708fe0ea430580e108022b040b688790a7636243168d4d00cd017e3d98687172d00960c3802502622eda012c18705220a2c02f80250ece22543ea878f10920dcc34d8b5f068219bc6d7405f830e19c433b869b1086213c3ea879506e62d7c6d78340804b0b3c05680a5039602f45bf8a1709fe1c24012805f0d350096421884f109a1f5438287f308e203b429783d1004915d616086890d3626dc421884f05220a2c3bf879511ba2c2444f8715015a02942ba440191fa0de43c68791116a1f1c34d8b730c9e1a1c20087b4801f0e4c00746af83a627e202fc68717721a84263805e8d5b177469482930f1a26dc3b48671119104c63c688fd136e02b43b484c709721a1402fc7b3014a017a05fc32d065633fc05f884f11ba04c44fc45cf83661ba205fcbb719fe1d82007c00f030e218c432887d057e1abc148828b10721ab416a8373017e1e343b485ce8d5f061c5db878d0ed222d44fc8bb90396074405286f111222e5c34380d1112e131c47e46ad865a0cac1488761117a173a322c5dd0bc3074c11c45cf93f2072c322400f815e219443a85b310fa218c00786ab057e173c65b83a90bb217841958af10e960d5c43b898103a623243b3876d115a1d7416b8d630489173e0b680af10de21d42d9887d10c6173c43d85e10642351c2ec82bf1302074c43c8d3714d2165460183fb12b621b2322c9f903a22dfa2f0c5e11101173e057886f10ea16cc6a382bf0bba074c46487670eda22b445082d505ae0c840f486c50606189c5118879047221b2007c00f0b9e219a321c1d31885173e057886510ea0c8c2d9861a848f13dc3058c5280d725fc530400f815e219443a85b310c621f417585cf052617641bc87010f1a003c3ad8769116a029430d89f900be2dcc195832d03961d5437b822700d6091a2e7c865015e21d42d9886310fa21ec15f80a5015a186c195832d0b9e0de4380878b0f1a00844568769116a0b5c4fc8bdf03d2072443b85a70429173e14482910b9e1bda30dc3730bc322bc3c445cf857e017c37887670ede22b439682d701da07a40f680211aea085a2d9c86f0172030c4388485123d16c60ea8bd08b4b0e745c4435f8a2e2efa174c1f906be0ba20bec4c1096e11740be45978a161c4a2b9c83b11ae0bf417f800b0452044c53f8caa8aa300ac0ef801e8a972aa443e450580ce259c4444503887e2692267c9d510d912fe4978087042d12f603383610c661b1224dc361060511ce59483591a9511ae0e989d082bb05741b1441786b20b8220ac8d313b90f662f785a50cc10ebe45c869a8753218c1498cb6874b005c43f43998b7e09fc31a436582e6060c5a14355905630144af43338376) (ReplayFast.packedGroup 6 0x1a24290824705e2048449c8b730d361294060412190c202fc43382c10d120bbc421884f0faa2374135889f0e6a06d437840ed89ce338c242850f0cfe0eec2308cbd10ee0e4420e83dd0e6221b442487a907ad033e039887d001e064c11f81d710ce0d64098407390fa003c03580af10de1aac039816d02f205cc0c3836d10c221d465b80bf0da6219c344832515e22cf439980ad014a1bc4067887d0d1221bc4388d3f0582210c427877f11ba06bc44f40cf89ce338c242850f0cfe118465e8877083a0f745b4886c80e702ac035836b02421b9c31d8875064221f40078193015e21bc11f88610176219c34482c1064a0c9c0678871015a02940d18939098e12e411182cf0ede225439687f30f1e0de44468b4b09ee1b2c313887900e627f4076846707bd088e43a867f1a6221da0d1c63b10fa003c11f8843109e21343ca87050fe60de4446807300f62d2c076853109ee13e423384c70d961fec31389fd10f1033e007819300d60dac09086e710c202ec4338327064a21f4344887505a202bc43786ab08c602b405280cf1272131c25c867f10ee318458186f108aa073c1ef40cf814a18ec11f884f109a1e5438287f306f2223403980ed00f6033c5a585310e4a127c3f485068243003c03581930d5614843698cb7015621f4057886f01ce218405680a5034621c409088670d120c941938d3f0582210c427877f0f2a23741bc82cf052e1c545bf8733035f06dc0da87fb05ea114408641a390c21484190887d10de118c242867f059610a443b8cbf0c16219c200868905820c941938297175a1cc2090c1af0241064e43e800f10ca064c057886f02da05e40b9818710c221d42d980bf10ce1a2419182c70f1202b405287750ed21e0445a89f905e20bbc49c81b5094a1bba0c9c86510fa01ac057800f047e0dac0c981d706e6186c38380ab10ce1e3405c85b303d221843b486e7061a20ec4fc82af12da0724108800b0cb632aa0c9c86500d602bc437800f06d60c84191886703261b9c15780ab10c20c3441d88d7001601340ef8cab138e32942f4865b07f630fc26f835f00cd064e00788650646219c190813181563702035c39300d602bc437800f10fa04c443d81a3032605b40bc81730306061c430887509ce02fc150886710e21a24160824705e2040c09d804b06c2088a123c0ad05821a243c1877f112a1e2c421889f06e21a6c1478ba916fe11440db87c08447219c344887b18061b143638513048e0fec028813b0e5e28dc17486348327003c0358131034621f4057886f047e075c43383590d8a1b1c0c9826104e9064e1ac80af10de064c13a41a3815e21bc0d1816d030e21d40bc886109ce0a8443880bf10ce0c94578887d0d120c84601836d030605cc43d86c50d8e182c27b8513015a029407486f1044609e453485bf0b7618c443c806700960ab413d825711e607842c7887684f321bc4308875017e219c34484e707f60cc41fe805108a204ec23681030e5e1f642558a3704f221e2150c4851529068e0d18274835f08a462582e883470c8436384f70d8a182c0d7887110fa21ec057886f04c2219c34482c1064a0c9c05680a5034621d447c84c709720a8467f842b11c50a8638a890104461bb20d1c87d10ce1a2436386c510f6144c12386c70a26300c43784e70a42219c09486c507f601441508063034618d409d872f146d0a8643e86890c1621ec03384bd053e09fc43c827b08021a6c14b88430e2a1bb42a682230ff61144198427b8b8632fc0f0825684f30b04344871d0e2a1f9c37684d30a9a114425283df0f8606d43c282f484c325d4186806300c22934090851a835f09d443e80af10de0c8443d836b01ce1b1436389650a2a14640c988670d120c9419380ad014a06bc123ca690b7e16ec318887900ce012c15682570392078419441af90ce0b04344887b07f613bc02881af00d21c54376867f10ee2eac39842238d122dcc2e3854f044616e442141af80ce06bc09d872f05d1064e4ba82791322018c23b8a370c6904c643e80ab001e01ac057886f047e218405d8867026221d40c3819303ad04c627382af0262126c0d1844111662974360850b08720fea0ebc2c10d120dcc3c5878d0efe1da445a82ef05e2227c49c869b036a16d404c84a5015a075a098c0bb0261064e007806b10c202ec4338327064a0c8416086890c7602bc437823f0d8a1b1c311862b09ee0294098887511f212d425c84c70326019c034888d0e3224045db89b70e6e16d43c5810d0efe0bd20c9c51702ca057c1fd8051027504c6362862b0936139c0c98c03009604ec39782e281770d6418682f90bee15ca035c39310ca02ec438806b10fa0afc43d80c3015e21bc007824702da05e40b9818710c221d409880bf17e2219c3ba88ad0d121e0445a878b19e61a6a123c61b04ea04c6190832310ce21f4057886f001e0c3441d88d7001601340ef8ca50cfe21dc65f812110ea091c43680331b5104860c980be80d7219405d806b10f902fe27382a080d70afc00782af10e2030c05f83cd00d607244fc87670ed222b44f782d706420cac1968c5103d213dc5118303024221d2035c5ab057e030c057886f042208640f4802105ae1dec39680ab10c201ac693887480d716ac21d848f09ce01aa05fc2bf055e21c406180af10de039c43683c704c221dc05f8bf10eea)) (q (ReplayFast.packedGroup 6 0x20d21b2c48d06c910ce0d3874487b310cc1ec45758daa15d23e5c5a714d91b862498d2e8a43148437044978a42125a279c52109e51b9e29086e6888b148422244498a421122221c52108851476290851c8a37148428d45418a8221d229dc53b10e914fe29f88748a7b14f443a45398a7221d22a1c54310e906a60d48874835b06b443a4197832e21d20ccc19910e91426284887489b7136c43a44d989b221d226bc4d710e906ae0d58874890b121443a448b891621d224ac49510e914de29b88748a6b14d443a4437886e21d2220c44110e910f621e8874887710ec43a45338a6621d2288c51110e9144e28988748a1b143443a450b8a1621d2287c50f10e910d621a887489c7138c43a44eb89d621d2274c4e910e910c621888748da71b4c43a44e789ce21d20cfc19f10e913b627688748dbf1b7c43a4491892221d2272c4e510e91b6636c88748d9f1b3c43a46d78dae21d20d2c1a510e91b7636e8874891f123c43a430b86161b6c3e54847878a161a41cc993059d20de523838c906b0ae450843a5874a21aa2f1c5310a5601ec5c441eb866e07aa24dc49b0bc51d36183874c90330ab46ad40ef9af607e4077892c8b331e842cc481783c20952116c307045920560f686ee86530b043448939145e210c456877f11da0ca2401c2c10d12050c09c84b515111fde6b3861c875f034c4af41478d1226fc1ee83af028e075a3f8c5ab18151fa616780a70b611f9e11885eb04b51f3e0d38aae8f970ae41ab46398b4618e23e4c545192e08e23e1c1fd1446104e1a5870487df104c20683ee8f83307403347bf8b661b123dec19513450d961e283648f6f16cc36147b59aea1612313c4870c4d0d0608e83408f3318ec3cc85b31aea1b1436186631ac205ac4b3827706c20d8a3d8c34705fd1ea618583568f431c1401a834a8f230d2c1c64467869e119a17bc2c1016a02cc054891710a60bda3bcc38105ce291a3b8c06900cd1d960fe83d28c73080401b86b683ff07fc52886388eb702a43aac0b516051d4e1de8a3d18ae27523a8c7d510122c1a3a6c2b106ae06544454745856e290a39fcd7b14860d1c419473b8a022b8c29547378b5610fc5de45758c560d44364456d898616541cb85d1100615d2239c56d08e50e662b683988383070443c43d387a621e2396cbdd10f107ae0f588788e5731b443c4725990a21e2372c6e510f11c8e62e88788e272fa443c459b8b3621e2386c8e910f11c164f088788e03223c43c46fb9a8a21e2371cd5d10f11ade6bf88788d6328d443c46ad9a9221e233bcd1d10f119865e188788b13162443c43ff87fe21e232dc9fb10f119564a288788403080443c463995fe21e231aca2510f118ce54888788c632a7443c462f94be21e2316c8e510f118a64e088788c4f250443c41fb83f621e20fbc1f710f107fe0ff8878878b0f1443c46218c5221e2303c63310f1179631688788b8f188443c45b98c5e21e20fec1fd10f116762ce88788b47168c43c459f8b3e21e22dbc56d118916d62b68634840715b4101458b8b1621e22c2c58510f1160e2c188788b0f161c43c45818b0221e22d9c62710f10f2e2b683ca8b5b15b431c45a18ada16b21e4c56d0791166644388788b2f166443c4575872e130c4be87cf08bd15ce2f286608a9f0ae453844118822111a28bc30b0a0f0d5c1c482b7068d141601a80f889f31a2467544018076036c6c0840089a70d3c5f044bd8d1e0ca20dac68f036912ae2618938895300d46ad40f19af603c4496449b8b621eca200c48d14890ac61c7838905620d1a15ec309057a06845e3834708010af61c4838f057a0d1a240c317178111d6160823288e710fc03185ab0cd2305c28144678daa363a22ac309068633a221cc02f1859090e0fa8242885b0b0417a44298d0e12e434c44058d1e2412200c2a9070d0ff61c78389069a291a1efc0d3103e356a1eec2f111b61a6a166c69d059a1a6a199c0a906650f4e01d85a304290f465dc81f103761eca02cc47d1366145402c43a98b5236421c9c2c10d1e1fea1b2c0d509010d7e265826a86af0e3c1c381a7068d0d0634782f11312041408388468677069c1c743399826299216bc9ed116208e20aac2d705a6055406641b582f2004c4c482f10d6616dc0da8099122d0ca60bc8013066e25e465a89890d66025c0d9896a85f72dcc5bd8ced12022dd417d41c183823522192c5df049610142b34303801e21fa17ccd37114a19d450042eb8d1e206216cc27d0b810b2e23a83c6854313dc5a9427b917a232213cca411ae109ae2ec86a084c310fc334423b8476071a123c4fd08e108b61a28a8284470cec17881530d69075e14b828f031906be32586530c262ff20d1c60d045905be5bd837106e605bc5ba4193858223220c3c18106f1060e007885e82f30ce4177826d0d6505ce1fa83f90c0d055e35886b704ca2d32098c1f518d504862d38ad881db17744dd40e382b6038a075c7730acd03a60ab8788819f329c30e40c186560a2c1b840bf85b220aa05dc5ef0cd501ce45a8a0e801f02bc437867d001d01ae2fe8d42801f01ac007823f06d621f40c98073017e21d4373818703ae219c05d8274817f01cc43e800f00d602bc43786ab0a4232dc067816d02f205cc0c18861017e219c34480e901d603040768870818302bc4378861017e219c05280ad0582) (ReplayFast.packedGroup 6 0x1542200c00903ea1ca46ad43fd8a16136429f43ed8e5a16cc2cf83c70b150f8e1dd8b8714790d8605c80f68263018409882ad01a6002c024855101260e446c3434183522aba179c03b092a0fb20f1c02f03c60bb410780831ab5076e0ed8bff1ab5007639b801d18110bb61d881e3003d0ad658884aa824b1cdc604843f054e0d02088c6750cda0bc206dc2ed0ce20bca051c87107c6123415a8871024a036c4ed81f90145036e43880db126a002c017812510e20f8c244811101b6005c43f83611aca36521f1ca0510e104964e58870822303bc43540a3940a122c06d8111014631a40b184b11162257c092439980ba2494639437b878e18b21a0c569117d0c2e617809118710a7e2d3843884870a7c553420b87321b2a0dac1b5113d081e0178c3c838307d41218c5f054d03ce00c87ea81e322d427c40ef81e221b4105819d124221bc105819d038203bc1038bf710ee1514078886d080221c401d81c901e6251c06b8a4708aa219c160830b19d20c5c189887d10c6130c34485dd08b50c2e1a5834f05ba288c43f880d10f5082e4308d9301e221b4249820a848f00ec0d584950201081e078886d0076034c079c92d01e503c607880db040d03ce6bd80f681e30f3407781c903820b4410380b901a6035c523820b01e203cc43883bd17ee21dc2a2859105ce21bc248830b001606c40ec894f10c6168454b887f09fa091c5ac87d70fb61ffc3e28645191a15dc43e86190db624a43a480a710c10c2e10380d301de2fdc43b887101ae291c1e681c90382077c431830b10fe119c43d85a10baa31040f482d6861703bc0ef8863001a082c0e081c9040e02e443880d317ee21dc173886f09220ef407880d7148e2aec123887b0fbe1f5c3c287ff0c8a21f436d892906160e34430886706420d2c160806906810b9e1de8a3d18ae2ae2105c4810202069c1f14207925a35ec07b80ef040e00d41a582de8403243443640ef81de0dec07b82e701de080401a820b0f2103fe01d849501fd0dee17381f904021312173c20101de0ff44b98a4706f60b9a262c0d705ba1c8403340ef927e03ba100c201098a07e46bd87cf136203ea262c779041e120601a83e3869628e21c0c6df10f50806100803b07021de410743818402244c486844b0382125401d80f103d207e40fa80f70172034c06b800b1812291c0338c2f18e221ec034887707c62c4c00f887f008e0124368886110c621f4262835f108621243ea88090f9a11b4607845f0c1a184c2d2420184020d2c1c08035041e0b7466b4201840207044e5848103d20b8c05c80d701e6291c10c886d092e166443e86db0c7319fc2d04599948e08642c68871077a1d444218c470d2a166440887dd048e21fc34d86d51a79166643889ed1a8d08060e0848b0dae1b7c24886dd10da21c443f887b10de21f41de86830b261844100848103d2273459244818ef20b7c079820e84030704190834b070223ac01a8bec838307f438981c10f42083a0e0c7a10402069c35881c903fa1c144e2834f0b3207640e0860b090219f435b858d0d6223dc31c8101092225d443b897d10fa2ed4434873092fb21f442587c70ba21924212886c89031c4c31c868112ea21dc436886f10c636542ea848119a61b722ccc1fd138a1c141a782e501a608040d380630e26166447b8639001600643f5810112fa18dc1fb83f908861cbc2488535027636524bec1fd0d5925de248886e92eb1c4c2cc887a921321fc430886d10ce21bc438868f09fa1314212890892e7083c07780350f2125b6230840b0cfe0eda462c873014e16c45eb41978352065c0334071916a01c41e8415d89162314361887502ba14f24b3c6c30d8e05761b08967050a05724b2c1a9087a15024adc43d0a850a2e148828b0ded235e18688d712ce0d6c1ae819b14c515be0f4858d0c1615bc2c1495783d2252e05c8a0a9293123c21d8542928f1254525494588a6031c236494183f6084249fc2a51af514ae0fb800a80f301e429549218076124c080407980f2149a48fc6df03560e3248dc6dd07fa23940cc8a47070d245615c89150dbe0e1a48ac6df11c9017e17c85cb0ed21ffc45a82cf17a62d4402f49118dbe244247bc1fd18fd233621a83b4903f132c47b88cc8cd70d2c5038c78847319ac3338d750c160ef45a082388c7b107431e8b5a8e47226c3ff8b1a8223034c40f811100cd01c605480708d631ac40698722920b188c5828513054503460688c4491f30d345e447b78a161eda239c2bb08e523c62d5897e91df14f4206854091d308dc23648e5869606b41fe48e3820e042444b48e1878e1602193c327165d237e2d98700917722ec12c48db87ea0fe42ff42a38546199a46cc199035a019a1f6c43b07d9228e451864491a7110433348538b56214a462c50f0d8d22fe33586bd0cc922e61538668916f27e43b68895114221244dc85649167132c51742c58b621554162809b0ff522c6258851c90d31a2443445738b8e15ca1d0c3a10f361eca457c50f0da62c12455c4350a85229639281fd13b60f1a447c48b08f909ae261826a8ca3184c14686509113138c2a148878882254243cc3c5178921d629e808f0a71214e21d866a908f07dc42343eb87da0fac20583fa906b12540d5854287bb1a241ee41798d1e05e2111c68f044511ae2ea846a817f0d6405f47458b56))))) (q (q (q (ReplayFast.packedGroup 6 0x3bc435801710fe028c231895f18ee105c1ac823b1ab602e406b81e903fa0aec1e5801d10da008c14f8876804716441de801710fe2d64623875109ee210c36386cd127a21f200ac43f00290066039886301de21ac00b887f0146118c149804f039200641d7841704762fdc0f481fd041221dc1e5858f18e6175440082d7105221b45558014803301cc43180ef10d6013c00b887f1ab600d400c80d305c63594190802310ee00940d480f6804b2184149818106ea1e3445a835f190d008e00480050aa6079a00cc0ef10d6005c43f8d5b006a01cc4318867009e072414980a317ee21dc2ea80830016008c0068019004a03dc08080b9011a1c140228947092221b44378d95089627441cb81291b3e1ff4403880506361f543af87d10d2a2634122824b08be127c110840909a90116382832103fa1754077886b002e21fc6ad803500d20a4c051804510da168c4898d1307d20f8c3ef87950ebe0dd412281770152087410f88a6808b1754149859500ba20bc41387950ebe1ffc1ba8325048a092c0c08177043a0112012c0ef10d6005c43f8d5b006a0a4c051846302da06a409881fd0e0a12fc19085a306ea00944364131833621840d483cb073202cc436813110dd020e4318bf710ee1754077886b002e21fc6ad803510ce072414980a3139224d419080b9010630644038795074e0236149808d10da244c22581a2811b17543a9839912ed020e077886b002e21fc4e4832103ea218c5fb88770baa219c1608d5b006a01840e482930146118c356860b0d7a1b0404685a3042e12fc04181db10fa0c6c34483dd125604b4692886083b703bc435801710fe07d405184631ab62fdc356860b13921af42f286c1011a168c2c38035042e020c25f89350642218c43b85d510ce01a40e482931b6a04a46a08921027621bc081872f016a0f8c24e87df0fae1e143af87ff02222b241ce856481e319f46c9408d90c621dc2ea886b10ce0a4c4368595011a21f407886fd1b0903c60e48db510ee21b42ca88630baa21ac14981a909da19f429f886f083a19344e8408d8d1223ca027c07301de21ac00b887f0146118c0278c49047602340fe83d317d60f1c0f1800a811b03bc435808d002e21fc6ad803501e2002c0698d651b0503c61218877014608ec433808d10c603bc435801710fe07d449a81db017216a443683bd147a1f5c078854a8487028c43180ef10d608ec433808d0896005c43f8d5b0526068a11dc0ef10d6005c43f83af1b56105a0d1c5d503a631cc403875f049620143e887fd0a8a01a416087fb016a02cc3498ac9073a102422f408d81de21ac00b887f1ab600d443781a3041e2fac046800b124203bc435801710fe312420b80a308c6356c01a8215132e078c31d863883c71bec11d41a390de03bc435801710fe356c01a886303ea07f400580d317ce0f7c17180fd01ee21b44308321092205b429283990996152a027c0ef10d6005c43f8d5b0146118c03982ad078e21b40178863034607f43928655041e21dc2c6808d0106013c1fa81e308ae0ecc00f41e38baa00bc077886b10de355c00f84910722074c493805c809f00bc0d181fd041e020c077886b002e21fc051846300e60ab41e386fb07f6013c626886e809f001403080ef10d6005c43f81a303fa105c09380a308c601cc15683c70df60fec3928877005e083c046886d08ae078c6ca84eb009d078e039886301de1bf443541a38146118c03982ad10da218c0d181e308ae125c121802f0201078e21280ef10d6164c05183bd00d200bc149801710fe21bc1cc887703c60bb40f48081008e03dc43080b903021d443c587ed104a0dd429784c9097628ec32881590b9224020d1c1a900e60ab4436859301460ef4017886301ce040407b8491017221bc51e87d70fb61f7444d87ff0f561f140d1844b0b260ef40068c7310ee02cc4308ce70722117c05483d51b16107c38587970dda128c161854d0cf10ab601780ef10d6005c43f82ad092a356c0d48100855b03bc435801710fe356c077886b0146118c3b283cb005e218c149830b10ee17542a2858f026221bc12182ad005e007c0238d82855b112c1c8855f01ee1ff4402880101721f543e8882908da117c29186528487066c6c1413189260eac1f38d5680e70ab4039800b005e077c12182e90262124c1d58bdb003e01240334273855e1fc2098c86f055a002c0ef8131005e090c1398d8285d304c401781df048609cc43082e910ee19fc6c942e990da077c01780ef10d6005c43f80a30aa60c74174895f082e0d646ad80b903d207f461f8b590b4213dc363865915350c76098824304e63652174c55302620ab4077886b002e21fc40c802f03be090c139820f040e07f42d08d5b00922f3433e831c80e704c4077886b002e21fc05180d3075e2fac1748d5b10ce07a40fe8273035221841f0886d080219fc43b89ed0cfa202c039887c8803028c23180ef10d6005c43f81311ab606a40698035092e03f21f0c0ef10d6005c43f8d5b0262034c174827310c200d448c8d9282630ab4077886b002e21fc09880d314e6356a156c0ef10d6005c43f84a9080104c600582ad001600bc077886b002e21fc6ad872903d207f443680ef10d6005c43f8d5b01460ef461f858d005e03dc05c81310ea21e92156c0ef10d6005c43f8d5b055a012461f8a4307c2) (q (ReplayFast.packedGroup 6 0x7a463d887f10f6021c6af8876810f30445da40838106218a019c01500662572018c5910061020e1898860809f172c2ed849a806731ec039800d0046005442f803310c60b84190834b069e0d0c43382c1010e020c02788e5062609d2027c34f10fe1a0c1a1886706421a541bf86df10f6013c42d88550f0a22d4177869b0436170c40b8cbe8107218c04184cb10c20c4c0d0804b0285020e43f886705821a0c0418862810f0d0c43382c1069e21fc341886306960c8425a8087010724e4421877f11da0bbc55f821b010621c2043c4b5069e21fc341834310ce0d2c19084e309ae0fec49c884311da013c359887b0c161b7c2208a5a8107276c4b140338066351a03fcc6f09f1013e190834f157a21fa019c45710be15142ee803318fe219c1608689009e1ff4400877f0ff6212434f80ab015a02942508a930e861cd467d821f15f5013e0e985450aa608fc2f0856110da16341088c4100fe2bcc0f3403380660b84190834f067221fa019c1d3047e1a540278083069e105c019408383a6013c23185dd0aa608fc34a887f176621ec48a8083069a0d2c1a1837d1446110418f886d09ce164429f823902e6147a041c2df071a038c0d6815b000a00240f3820f1a2e00f2027c6d70dbe21fc5d9887a80670e341c381a5063d003600a885f009e020c43682890046005415c82ab10f6218c006803303d22aa46d68c7310fe1ff436888091266182c607403398be291a006ca47010e21fc62f8a47069a272415b82a5181a002c006887d0556218c15c8289040a0834019887701122ba2049c6890c85022643d858f0bb20d3405c80e102d20584438820b0d8e20ac36b88670d1213e447989f31886210c309860d085610840e687d5171223a2019c34d13923034005803319060eb41d483cb05c60fa40b4840f0d8e112436b4087948e021c1a682e2810f21f415c887b0c220aac43185d9148e0d3414480dd01c205841e5808703ea08140058ba110ee30e41d4841d0c9e209c45a840f0c0a1eec27c8866810f038406e88fe8107008c00a8073148e0d3404188f905be038447f408385720aac43182b7148e0a240f48205041a21ec2c9834d079a29f443883bd0106021c43f8abb0c221b740cc857d10161ffc63988770112322c22385f90ad5022653e887101120b8a046c50d0a7d022605c8169164a14fc272886e810f2ba40b484d281070d3453e8871077a21ec2c9887d0bb233e443f8ae9017205a43a886c7104a28ec36b4073802a0176027885e8047005442f8023009f00744354023803218ec00a8023010621b4039804f0c0219f402e408383fa168c382807f869a0d2c5238a20809f005400c805d0046218c1e6807310ee217c0e9870511ee219c1a7887f069601a419088770b2a1754160804f03261d9c347877f11da0bbc178817904461acc35a821b0442040c30584f7094e13742e08330809f21dc43382c110fe21f402789950a92210c05680a50efe23b4378817904461bda039c1fd0e0a1674452834b17ee2ffa02ec01512b9008e209863b0046168c436859d055607f442f8063151e0b94170834f00ba276c005872903b208bc043807f0116071c31b858b08f611e4039824d01121a8c2ff8521083214ea039c63b11a20974430831506fe21f465f88450a81017647b886703fa0b841a7887f0d1e0c84031863b004616742d186ad0c1618dc2df85bb00ba21f465f8bbb11250176155867d062a096448d804b1211013e43b863b10fa32fc2b080258ee6224a011c2ab03fa2d9410b89db05c20d2c01c83c70b0d00660fe801510be21ec6ba8019055e007443587c316ca276c1bd401990f635d40fe801510be257400e886b11ee1f0c15c886704223104382834f10fe1a3c01189db00322fdc0058877036202b405286f10cfa21f4630895303fd008e49b83c70e4a079a00cc4850031007600b8302803335d40fe82b90dbe24544ed8c410e0a0df400582e50cd61b8c689847b0a81005600c887b002a07f46ba804e802b01cc077886b003221ec00b887f0146118c1e58023003a21b401d85ab009e07e400a80611ab500562d582a71812019c00a8922803b01cc00c802510f6007405184630796008c43b886310ce0ef402e81e913da20443ee8a1d13da20443ee880b0ffe204c2c883bd0a8a074c16085e1191a177c2e68d2b0f72224410f81be80bb03bc435801710fe028c23183cb00e60064012887b003a008c43b886310ce356c17282e100d200d405c832111f60724173886f00ba177463d405d858216441de82d70bc21ff43bf87d5169211bc238826f0cde13fc52a80ce804b21ec05184630796008c43b80ef10d6005c43f804510da00946ad82e5006a02e447d834103921244173886e809f03bc435801710fe23046ad40458b560bca012c1e910ee028c43180ef10d6005c43f83bd13da202c408889b0ffe1f746ad8341092221bc225893b072e2ae45e785df0b9a117c6958013039a127c44b4023808a013c012804503f2065c2d380ef10d6005c43f8d5b004600d415d844105ba10e445f80931aca17bc02b404f808a07e42d380ef10d6005c43f8d5b0046018409240458b4e07045f58bf7001600bc47d402581de21ac00b887f0146118c6ad8023006a0b7407e867f092d008e2d380ef10d6005c43f8d5b05c600d415d80d317ee086200ec87b10c6) (ReplayFast.packedGroup 6 0xe5c2a283bd07ce079416b84070f4a01d40d183d48417082c10b417d800e08f412b416595a6159c2b185d302fa15240b243e7889615141cb81e5120d09c6138886283c3078443142b38566218a103c20710c509ce139886285470a8c43143e391ae218a0e6c1cd10c50f8645d886287bf237c43143af8fce218a1d6c74d10c50eae632886287531cfc43143a78c62218a1ccc6e510c50dfe330886286f71c0443142b18562218a11fc3ff10c508b6116886282e708fc0b9422f845e218a090c12110c501ae035886286eb1f2c4314367992a218a1accdbb10c50d5641d8862838708fc0e141dd83ba218a1a7c83310c50d364458862868720b4431430f861e218a1a0c97b10c50cfe48e8862867308fc491404b8096218a115c22b10c5093e127886280af08fc02b42318462218a198c23f0c0909361268862864b17b4431431f8bd6218a18ec23f0c050136026886286330c6443142ab8556218a02ac23f00a9096e12d886284af095c431425984b2218a028c05110c50c6e2fd8862862b17f4431425584aa218a12ec25d10c50c4e11f831e861b17a4431430b8bee218a183c5f510c50946128886283bf077c43141d983b2218a157c2af10c50c0e189886285fb0c3443142f3891614f2176c2850b690ba61a3838485cf02a440d42298452218a079c0f30f510b960e781d5122d09c63a38a0b064202e467e8833034e354c20d426f84de09c43a340e982b203a2129c25310c50b8e1b283c50b4600ac4d3800a85c31a2c57c42df832e22aa16ecc9d051e1bda16bc54513aa07943fe427d8bce188c2e08b050d8a09f42898067054e234a166c6d30a1e1b22164c6ed02ed0b0e2f8886284cf194c133864883ff10ec0ff415d8a1e05720f0c5a903c2302a156c29f095a150211dc23b05590ace1908337070e0c1c43342ad913e0ca425c8238853f10ec41a42778d06177434f427589b2090e27483fa84770afc4594239912a21243b3877f115a0afc34183371272224c4bc84c715ed088e2ec88388443176464989f8843f1dac44f40d197720b3434380d1171908362a28add15a9022e0f0886280c719a465884451a26018c045820b929e080a104c4ff1b5d081621d86d30a7107fe0cb854083fb0b1c19b898883f329d443141f589861a620f5c8ad101215f42bd860b067e22120f2c3bd0faa20240f28bce83cf174451d41e38566218a0edc30710c507362f4890481af35ac06b878a838b132c0e241c786b60bf20e2c18111f9070613b86c4837f0c54431407f866e01fa0d1c42f0e1e362a0bfc6f101921bda0bdc4fb168d05de0bb81890e2905d625b845e82cb117c227844d112d006600c886482c310ec466415b852a26620a2c32106860d9c4324131801a2192092c1d30acd048e34781ea81e724fc28b40e383f62842070c4b102ca146a06ec17f02e20a6206bc809115a220c0f7832b1109034e19682d4819f23743ca87110c7e35ac1968646817f00d41a340a392da150a049c4bd113d02260f483c708c60552043c6850d0e1eca040c2c919b9011e32580470c9101e616489e280c335d433440498dbe214a023c07b053100ce36a857511b214fa018c6d30c5d00ae2d1884680471b4c3df401589f61a343fa8ca900f21cec0c5400d806607e4039800d0046005442f8a8110de00c41a7808710f600ac438804901260184269820b10fa0d5443386890cfe21dc0238cbf0146310c27f8089070a0724300808104a5028e00a8023001a01cc0198031010e07e41a78a8110de217c015804901260184269887d041621c443d8877008e32fc0ba84ff15d2207c602886110560c4c43386010111024e36b80a280c313dc030887b069e07e442f851b07f212c42da89330da221f433f8877197e236c04488670f0e0c1418381c481131a244498c43109a07240e987f310c62db44688860809301cc019803103f2019c024801500e600cc540886f006207e40338145069e1b1c36b867f008d01260b48ae8808f0054011800d00e600cc018808710f621dc2c7854510be2a04437802b10e20d3c0f4836b09a6082c43e8cbf15d202e460286091056219c16086891126310c421884b109a074c40487fb0f8e1fcc607845108ca240c3098b4b053100ae0fc802b00ce1df428c848308fe121c1e4402b869e07e40158385178e09d2015c34f1a1a00ac18a8313060e012443e886110ce1a2402386c7071a13dc287816d17f1011e36b8383141e05ec26587eb15662132015c34f1a1a00ac0308a8510f607d40fc886301121b4436b887d008e0c7c05f8a9b041616d41fc8b36808f00ac611804705da219c0498876817f218c43e85d910c20c7c1af884512be2124436847b08ee20046398d0e81130d3c54286c7071a14545e38123017e19f418f408783f22a5c5e3803984ea217a018c015004600340398033150221bc42f80870cfe21bc43b803918f6151443f81f9011221b405580310105022606780890dbe028e46c838c8113033c43f80a301122182067c34b06fe11ca044c87f182a21c42d5808908e6320421f8d0d070603ca051c3090626219c23a8862811330543358870807321dc43f886f03ea07e433e887d011209d45e38385069a0d2c68b8039087e03cc46581e681131514436803110c602ac4308bc7070a0c841a583430096200c4334087802a008c0198a8110de))) (q (q (ReplayFast.packedGroup 6 0x35ac424876d0eba0afc00e82931102092c565832d00da03440c643e793f2225442487670efe22b415f83230d12087c4b4889305aa12942eb8af687c70b344e185ce84db09b44b541bb966206ec5cc8b7316ea2e321efcd6b08350e96545887e86b3142c43f43558d9e21fa185c46907850c0e05880a7112d0bf63688c2110fd0bce6bd84891ad90b7e0e989f9117a09da0dac8ed0efe0b040da42ad83ca125421d81ab0559036623183cd007608046058a47032a036216bc0b5015230dc16742cd86460b4a0e3c1c710fd098e169826302ed0af62db825685430bf443041c78452071a138c2af1aea081a115c40d0885053e0a788f4844b08c42e042238da621fa102cb350d35075e287887e839b1a243c5884306e60dc434e889303ae12e45d441a985721b7c15441a3841e07a42db8270821b05e408682f08287050c430419f8c420a042c2418390c20c0c09e416f89c221820a3c4df10c1024e15f8092811b171c1bd405d8a9a3412007c2bf0d2a154c22a886b004621fc43d8cbf001e0234433805d03a627e40168293119e088c45b876d065a0cac56586870d0a100c3ae890100da092a046c2bf0646224c0a38711109d0176435845510fe008c43d81830d2a154c65f82bf00ba213c35084b5011a21840b787e3112a1fa2046c2fd033e0d6202ec0cf10c20bf41aa819f07c60d6400584db09d601341fd8da30462119a018c2ef05e2089408484468047079422a887f011a017401188af0916143c1fd84350a8214e40cb84190c56199c49782cc804704c402e8023079600c4022886c8063008c046803107f610d4438805d08aa21fc0f2803310fa0ef42c880730616068c032862b0545068e0cb830b0a8a10d40f282af0cce182c2bb88110fba068c16f853f054221ba0d1c4e309d63652039c1d3114627e2011c08d00620fec22a887f03ca008c0398767115a1d1c0f483ec80e71abc18583de8047115443f8321004500c622a887f03ca188c5828513054e01cc6ba803111c101ce0f2845510fe29e41908b050a260174438807310ca16bc31d83cb008a21b42c881a3039a0c3422082d900cd023622a887f0a1602340d4885f015e21bc26b848f040906a621d845510fe0794285849511e207fa046c45510fe0794046886f00ba124426b81a883cb18ec36f8455196d0236436839708ae02343b387a512ba02cc430819f09b60794438822b0a7e107422082bd08aa21fc3db859118750af615e886702360c243d842bd83260c0c0f182a88457136c28584b110fe04f422a830306120b5a0f2c50905e50236436808d02bb136c6c1408d815e217c046886702ba02cc15e886082bb115443f87b702ba16442a281e510e10236057885f006621f434482c1011a115443f87b702ba15144ce8870811b02bc42f808d0326078c059886106062f02046c0af10be06ac11581d305720232115c89510921db4450803310fa12741158ab90f6e21fc1f3853d0a120e921f3c48b074b21c422583e6811b0aa41818d82806700cc01cc67d12b900ce01981ab1b6a0c5c019803909b21b64354838f1346197c04642df89220b7a019c033074900e6019887f0072115213ec197091635b201cc03904fa36d21cfc48b0a2226d216cc62505b10aa60d5838e84fb1b6427683171959090e1cb839d073e1baa01cc6d917e60fec2748c7510c200e40d588ab038312446c940398db231d401c40758156217a019c1c10066142c5f94033848601d436c8033110e1b1a121c1c109b22fca0e0c47300ea0aa40d5827d0db20ff412186d900ea070415480330a26268c03386670d821c82154c0750cfa1b6423981c111b211d401982a90a26268c024447588e61b6403a81c111b20ff413e824288e701d422089510db21b1c28987c0855300cc2a1850f093107061548a6a80eb1b6403a847508e613a421a88ab0382065c42f800f10d5070631581c10ccd11ce13e83fb00ea1b6423941a98a1606a223ac0750db22fcc239c50b09b206a629e887512cd01d613e81a90a1601d42f983fa80eb19f44ae87990352143c43886950a961b6433e886f0352125407384f70c7621b45e787d70ffe01d40098ab8835309f436c81a9086a110429a86c70d8618ac033816309660fea0d4c4730db209f46c280af10be06a429f83fd048511ce13e82750db2259c29f427d8db209f2038c76900e111c6152838488cf0eac0ef825288cb35d42c14455802e21aa224c347060100c621d803087d71edc43f4059891a00ec2d5865b078a01641f5444787e61d5a21fc19f10c110be15581bf071d05660ac804685f712d4230416f8f1e21246b58ced05f60cb40b7441f86aa218220dcb310ded105e273886084df0b043448222834b0694430426584de192c13182650e8d104e2d5826086cb16c404341e185560782015c02b06ca002a207c621045218ca204c691101d0a7e36f829e880f086c12a4401850a065a1acc355144e0d621ffc5c7122102ee21a80ba87d31b7c24284d70a1214f446c847d079218d213dc32d06560afc446827b0ec1043608687330e290f9e3ad839285af064c433408798c2328c043422b8bb60e742668b7d0ac9034e06480d281a33384068421785821a24261883083d71704115806683470ef415f85450d56074c357883f0ece0e6c456880903d60b542bb81ed03de031c3fb40758b22) (ReplayFast.packedGroup 6 0xc841a484f110ce010c02788710a2602ac041831d17e1013e05584871262121420b88748087003c27881ad06a6291c020848710be0aa41fe804310e22abc248886f038221dc436844b0262003c1a48867058e1a2404185dd03a61f2428b8b2310f5010e007835104f901060c18041009e02ac43b800f09ee075c24c8a4703060b4c2ee8871090e069405781d3032621bc3b3876d082e1f544508073129221ec60c804280e721dc0e985dd0262030c007886d00e611b428b86730a061582169c48710ce02ac0d283090715013e0078183008212645238487015609d2020c00f0692219c027887703060b4c0988041063b1dd43b4819285a7075c438404f801e13c40d6834910ce0c840c181d709ee21dc43881310082030c16387750ef61f744a2846d08a21da4097889f0ba2013a0c1c499001e121c0c1800f09e2217c0d68aaf09221a020e0c1c1155d060e41b81ab10bd04be3448781116a0bc434f8103025e12d40c14275834a020c1c542698902128210ec4e31155065e21e88348087123c24384a1094611e4240849906b2236403383fb087a2222020c32106922b7c4f7402389ae0fea007c0230cfa003a011c363001e21bc057885f006621ec1aa8877001a2194020848b0046100413a898109010106007886b10de00344328363006621ec438829310ee1754057885f03a6260435782bf0ece1db4456875d1142034c122824b08d621b410e80430082065c19082d305aa09a40dc80c7114d065e1aa84a3094212640cb421d90ee1abc44a878f10be0c744338943043a01b40c64363801e21bc00680b300660d5418c84cd0d520c9418a83fb06b212cc08d8115094a128c176847906c501862238060801f003c43b4333866627e2007c00d001d134e15084d2801f21f400788648a971284356828106c5150e454825686f7111c1bd4333839e07545f78332832f125423c8481032e019c13a895a83ff11a4011406580ca07fa200c35503ae008c29e840109451506150886689a7071c26980668a1b134c0e3850d028513b61a4872111aa019c189c35b0625098620d826109d907fe24c81fe8a2f0ae46ba84870a2d14ee0d2848706920c241c4452f8336063c03382a1038d0bd617a852592b21bba26fc1a10322071c0334277882e124413b409d87ce02d404e431d899a0d5418886a9087e00cc24a853d0a861264683843d063a019c1ad85bc847b046c11e811b09be04fc1a3824f060108f60d087b0800f001c11e84668a4713c42514521833a050c07b813902de1cba19dc9a30675147e21a853e8a3b12fc02881428a331ec408980668a2f111c334844109d914560d080668a2706b459d4511856e13c2287c83d0271134e1ae84d28a1b012c033450b86421282284c487035600d4278838d148e126425144ed89e213b2281c87b10ee165443644ff888e1282277c58100460f1a276c44708361282071c0e31af5106620b8485034a01de03b814285bf0c241c2427789ba2ccc0a141e58032198c29b866480af04a402b8347088210ca011c1d70949006600c803310fa13bc6bb887708320fec2dd8d7903ca170c25a802303a60ab437f886d0b2213b200cc03310fa13bc6bb88771af212d431d8455055a0b7c13b801889df135c6c984c4855b13bc26b82ad12b913be20c83fb0b7613ba256c285095a082c27dc03509e30d4c1a8806684ef21f4436887704ee1dcc32244ef8b5610ec36f890a81cb0014017810101ee122c07244ed9aea1294250853302d622e21f5c22307d60fea08fc3fb023e231a0b4c62702d221e2275c67d09d30ae443786db01660c5c4ae84e7833a0e3a130c59f04c1138622387b489bf012c09f44dd882e11820acc6111086212c40488ed0f8e220c56a8159156112c628d84a482d305a42584367822e0d9a26dc19b00cd1366421884f11ba06d2176c4a505da128a26ac49900cd134e150811305fd0c4e23984a0825304a418940578252015a029c12900a504e609c8860827f04fc430413b827621820a0c14110c104f609e886086330c6443044cd89da2182264c4eb10c1131626d8860831f063c430419183222182025c04b10c10136026886083430684430419b833621820cec19d10c10c46188886086130c244304317862e2182028c05110c112fe2778860897b13c4430411b8236218209bc13710c1045608a88608227044c4304135826a218208cc11910c1045e08b886089771aac29043698d560da2258c6ab0a3912b635585ac89531b2c43f44a58d8621fa251c6c710fd1286362887e893f1b2443f44998a2621fa243c6d710fd12062f2887e86b70d6c43f435d86ba21fa1a9c35310fd0d461a8887e88fb145443f447b8a3221fa23cc60710fd0d261a4887e88eb1afc43f44738c5621fa234c62310fd111e2d9887e886b1b0443f441d8d7621fa20dc6d510fd104e366887e88231b4443f44038c8218f20a2c14508a90b9e05982e685cb074c17243a985560ea2166c2c70599079e2ca81e683ff12540ff4175889a05d215dc2bb0825012615c804887fb12544b243ed8b2e15ca158c1db05610486157812087c70aec2814085810a10420e6c2bf003a072c440878b0f1a22b40388d9d05a9027615f801d06461a2404e878b039a0dcc58481490f061ddc16a409d8d120c8c15f88ad0efe0f8c16a809d12d103464fc88950f1e)) (q (ReplayFast.packedGroup 6 0x7c1f885c508b200aa035c877001e010c0f485af09021ab42c4804080870c8c38382cd03121dd445687690f1607044fc40418c7621dc4368503072e02a400f84b709821ecc2d88755107d007e054832300820ddc021879511ba06b44fc400790d6000c02f8867064621bc18c82d1001e18ec43b85c3062a0c940358d73093a001c231844b003e02044368503005502062d1803b064a35cc035805f0632021c1d580810732002c08c854b027a11e426d4087831e045409e40818b4600ec1d583990016046409e81410966066c1278475083a18cc033402b857e02d41918397008202a42608b030abe20fc3fe81cf0812225a00fc04d005e077c0a1801f02da063c1d987070756168c4614007893a219c31d800f10ee21c423e84b302320454003802b0a0621c4191802b001621b40d88425008213041cb80b501521bb43ce8b0307862b12003c04d005e077c2338007003e22a413f85890765017e18c805f1ae6026a03dc19b031e019a037c39d0e45017e1928182800721ac00e800310f9010e1cb87d3100e05d456d85b1016a0592020c425072e1c8c1bb878d0eea1e9c3f783df0f120f54293879f0615000e435800f10ee010400140298096134a001c87b10be04c415f800310de00a402185c30b96176c2ac82cf0ece1dbc44a88ad0e061e3c4248b31173a1ee43cb8b8d0e72033c1b983230ec2219c03780bd0996043a021c13110be010c436849300be020417d8391116d017e09886a11086213c42688ad0f2a23743f989f9039207540e78086808704c415f8043098e132c25c8081059e22543b4884917de04ca021c131057e1a840218b1c8053000c09882bf10be025c2e585db005212d426584b90d2e052c3cb88670646017c3c68775171a033c1b9405f8ed21e044fc89690132126a014c00300be025c2ed85cb0262217c0658843109e2134456879511ba1cf43f989f9039207540e780290302061c439830304f601ec06240cb90f6176c2e585c310de24e45ce869d10ce02f40c9898301620e8205ec14b097e051c1fd84690449017e04b85db0b9604c415f80bd099612e434b87b300be04cc421884f11ba0b144fc405f8bb6172c15f805f0aaa032c24d41338f2e1e343ba8b8d019e0dcc3b0832300d2134c43340bd812e176c2e5813110f60abc05e8843109e2134456879511ba1cf43f989f9039207540e780290302061c439830304f6109c062c06f026502f62ed85cb02622e7406280bd00be064e0e78302817b2e743c687ef171a02f443940c59272219c5ce85db0b96170c098841f054203140e4849b04ba0254066c04d001503165ce8797057e017c3c687750fde2e340678373017b319c3b0409785f207240ea81cf01021a84421884f109a22b43ca87f3010f00a40c088c5038902060e781d50392217c2658081108622b40144081899612d4449814b10cd010e0e781d5039204c43508843109e213445687950fe600a40e2887318ce09ea014c13110be21ec15780b7012a020404b81e90f120c8c433841f0542002c026802f04ba084c29784d30cba00a2001c131057e217c43d82af0986010c0018559059e2254424869d0cde155a001c58d098604c415f86a11086213c42488ad0f2a23743e68801166227e405480b50392073c2ad80030de6275c3a7872702aa03340f4878904260cac01d84cf03e5010e2618131057e217c43d82af008621b401d85ab017a172c2ed80871086213c42488ad11ba1f344fc80a9016a07240e7855d0de6084c4eb872703d20552043c4c302620afc1998b9d0d3a021c3b3876f112a0fcc3cb866d0f3e22b440487f30f1e20845c680c5019e0dcc19585e2819f0db413140c590da21ec43883bf00b215dc5ea861c817b130c17c86a1039207540e78843109a084c45687f303d202a43a385b10dda0cac0bb8bd711f9010e2618397016a02a458a80430b96176c24d8b03107d010e3508c4f109219b44fa404190be21dc020858f0b2a21ac00785d1017a174431d80c510de04c4373886d05c6033c433804307cd033e0a584bf028e0fec134848106ba12c2062c5d1142a213c3ca88dd19fe02a409889f90b620f7a020c877001e21ac02085d1017b132c350884f019e04c2020c85f10d621dc0078199017a174417c81cf03aa115c020887710d6003c2e882f90392107c436803b029612d4350884f0f2a33fc0c98095001601346d440bd90ee003c2e882f9039e075422b80bd0083010443340bd801e107c0988425079a21dc2e882f9039e072431d8b9105120a3c14b80bd1086213c456879507be1d2c2d88081012a07a40f9800b0b4200bc10940bd852e0a3c2e884291732021c5f787610f2e2dd42d88177018a02f20e0c0a9035b0c9c2d882dc833317444378a1510961f1c4cd884f0f2a0be405481938b620f7c098418b886a16020a5c2a10135052615f82650316052c0a482d48267256409941838902089204dc52f0a19010e0ea81cf00830b0434488931086213c3bf8795161233fc05b809b01322c02007c00f0082060c02180ab062d060e020800f090e217c0218317035602cc437849109ca14f424c8837155e13c2021c4870a2613c402140c388f21282021c48700861282020c04110f901ce1558274809f06b42488aae80870e241c381990f5d0106021800f0082121c251404390ee003c0208131090e) (ReplayFast.packedGroup 6 0xe342788035013616ac6ba858d06a20d4c19086890186172c2ed80c5113e07243f080970012080a062c545057e1d9c3b688ad0efe22843a382f1191a07b447140c3857e04bc3ba889d19ad026e002821904a20dea03ac0110006003c04d8074817b012c21940b78106137a03ac08300ea106c42f886f0556067449083850a3a110c278804b1485026e22b802d0d2a1a0204bc0430556083c01a84f1071a35ec07a8473050e09343338445081629dc2304095869e071c6bd40618186019a016cc7b10fa00b442e8060811f020c15584e681032c0c2b040618006004415580610106017a03ac0830556017a030c41110f901662d189211af60a94071403986920c242388385056e1462012c44705720982008c059002221dc007887d0262132c15f88ce8023016443b81d30006003c43e85dd004a023c42f876d112a1d74450884911261a6c0768ca317de10a40578010804b21f443b85dd02620094001800f033a01844378921007221b4281887b084a01d4433834906120e141448a4713e2044c25a813c80eb074c2ee80e70d12224c5b48b1f1086212414682950efe20040928ad30ac20e6c30f8549104602dc38e810b066a0442030c003033a21f443b85dd03a6003c261806110ce0d2418483850d420a24523884f02261d7c4ef830080c321f400784c302620afc43b85dd03a60094344869f015202d442188490f9a00e443d856d08b621b433985470a9200ec22f88910202090c3d1890d07822e2a01cc0250006003c20d8d75088e0ae40308cb104c2198c1c6844502e60d4c66b87cf094a11dc28d40118cda219c3dc856500721d6443d859507420004008824b04920a34113405980b200b403a405980060c5c208805f056e291c278819100b100b6078802c80bf0e1c1c781a109e100e615c805e804b21dc0128003007201d40e9808110f631cc40388dd011f27e4098408183a60ae4098887d0bba27e444a88491126219c02fc41b06920c24189838b0946057c28a4039804a00e2021c05f070e1ef41c44025801e21dc0128c7310022124021835f10fa0094078804390ee31cc4008829109217540218003001e0674016886d10fa079c449828910ce0d2416f406b90da079c43e402d805a000a012c8770086000c007886d10f60ae420d802500d621f42ee864509962004424869f0d1213b4433406b90ee000c15c841b01e2009601684e710fa0c242ee8645004a219a02fc353067613c202cc411062e0e22021c87700b221ec0078003008631cc400884906be02cc63e405990ee003c0018043007603bc15c85ab000a082c001841b08e60ae42d58663070e00ec19c8059062604a202cc6a70dc2364a021c02d01de00ec0ce802b10f621f42ea8c731002212450a892110dd00b60ce8411062e0e2428884e680570ae420d85ab000a0e32001c00310d5007619083a4800f034c4cf400592e2082a001c00310ee003c00380f10009001e435801d10be21dc0018007001e00ac33e886b02621abc3b388ad00b21e2405c87470eda22843ea841303a621bc01683cd0b56010c0f781ed00d621c4100805f08e611fc209847d08f62fcc1f1806680d71abc3b388ad0f1222543c782bf01a6031c05a86f10dda0a2c0bb836e80bf151420984a1094a13dc0b582a70cc6170c5f9856108fa15c45a9887080b3104c190832310ce0c4428584691ae61aa417f811b17e5010e2d5886f088e13fc02c84a5057621c427b816b00ce2d4c1dd819e805b04c44368ab91aea111c27f84a5064205ac3c48747054e02e40f4806119621384222808f05961412015c13110d6000c43d829310ee17540e98007005a1abc19083230eda219c3ae83111546091200fc66f0411001e001800f10ee21ac002c87d02621abc15f8895119e1e3c42484c709722fbc4734003801e000c00280f110f60abc209830706321aa425e816f07f60034234802b0cc6199c25085ab11321112002c131000a03c400140058006001c01c80030cfa21dc2c78003063221ac007886f01ae00146b9805f003e219c191804300d607b443880810172025402883fb08fa11fc241848d079102560a1814102da063c081837307561e2c12c877f0436036a02fcd730b1e035c18c85c3062a0fec04d88670646010c0f6805f10da01ac438890d08fa28cc040c3230c3602d405482c880d7010c0f683230b1e035c15f844b016a02a404086ed081205dc4f5405f884a017c3068d02800b003c43b858f01ae0c642d783250056219c191804303d207b402f886d007601ac354809710ce0c8c2d783f9000a002c04a808110e2243406a8a5901f210740af819b03d5020604080b511222ada002c005009a050c0a0818f024d01ae0078319064a21dc01588670646010c0f681e90b1e035c25a808110e21a94043806b012f07641174087809a077c12d825d0b7e0eac23d84a4810302d405483770de21bb437b81770192186a035c00b096a025405a83770de21bb41ef86f702ee1e4c30d87f31615017e2c780d70a8a0e5c054883f03aa22443768ab702ee1052015c319083e00ac020c367001500ae02681df061d007e18c809a800f000c33e895d10de000c18c886b001e21dc02f8867000e010c0f4806b1ae61aa400f85a30b0611e420e802b0096014403383fb022a12ca015c3e10756063c0a1401f90ee18ec43685030082)))) (q (q (ReplayFast.packedGroup 6 0xabc0d5838d0642000c0778491043a1a0c2a285910792017c43883bd00ea1ff44218c8d00f212d434f85cb0bb600c462a80b901f500c616381ef03da00c411b8d6880f3124429e816b01ca0edc2304075877a21dc2c88545058e000c34180090efe20243fd898913da15dc22981ed016209b202fc2470dbe12440d5821d00120abc1c683ad01de0fa46bc83fb00be337c004800302d614cc1b482850545017e02f800280df0c34046405f8a7a05ac16c8368804321ec42f86df00120abc01080ab034a0e3a010c009004100ce43d803310f90086055808280230564398400192ba000c00086830012005c435887710de04c426182bf00be00442b6839710f609c46ba83cf14ce290458a8d5110e2210c3d387ef10aa113c3bf873b0166020c0ce834f0642286c35984f70c161cac00580d501ee335c2418021068e0eec43383d7084e043202fc00902620afc26180030d0621dc2a2805f00220e5c5b08a6710622c542e585db1092113c400849b1571017e43b854500061a0c00485d10b1e05640fa401190da00ec4358003079e080408080b303390006437801100be000c00b886b026221f4275887b0166109400183cd002e21ac2758503001206fc43b8397055606741c2832100de219c000868f10e2125c4b0807510b200845b5406f833a0d1c1a2804b075208ac0a1400180120aac0df819d070a0c842128003079a13ac2818877072e219c037802107b61e943d3877f11da226c3ff8ad1080a0b8457080a900f200040e7816480f3000c347800905ed01be0ce81bf00de03dc29080d5019901d60ce810080df07dc1a0405f90de21dc00883970b22000c00b886b00120f34098887d00be21ec2d08425016606fc07782ab033a023c1c28005004200d41ed83470f4a219c47682fc80bf000c00b84e910d50046436800910de0044001801710d60aac073803b0b46284402f80e3026221f40f48871057e06fc1c2832106c201ae59f82da802321b4001801710d603bc00482ab002221dc01d806b121a04c443e844b09fa02cc15f81bf041a0674347838510ce00141a383e5017901ae0018017016621ac0ce8a4b10d9004643d84eb10f900260088008803f0a940fd82350b720a1a004cc7b00d621dc004801f10da21bc001868303a62c8a035c87d00d6000c00b886b0dba04c4437801f10da002443b846b057e1ff43bf895d035603cc433868f066e0bc40598103062e133409e406b90de007c4368009084a000c0358877072e18ec281801710d6175449881d308d6217c6698805100202cc0ce86150c1e1eb43e887f310520f541ed817502b60084080849708c60f0c420879d0a021f943cb406b90fa002443b800310de175400f886d13aa1ff4404898b026207b400b886b100220a45b786dd11da1dfc2a28611057e257407988670d1e0cdc1c982f100f202cc05a86b9089a054c377401f802231ec43780b3002231ec001801710d621f400f86dd099a0c5c0d2895d10d6065c52480fe803f31ec00f404390be0674490401f9262217c1e68003002e21ac035801f0b46017c077819d007621f44378871062e000c27e887703a600242ea80a9016a03dc05c883d131a04f43eb87d50fb212d43ff80430fda215c00a8080803f21dc0e98003001217544b78611183236b421584210ffa0a343ea880911da279c0bd8b4f00de0efc27e8b21003e055a037c79d0f461e5c38e868b0a022b52035c00910ee16342c7805f10be21dc001803b10de04c443882bf119213f400b886b033a1d9c3ea83611319017e1e2885f08c6000c00b886b121a036401d83b8809313441ca80eb0d3d011e14f82ad0091010e26085df00dd00b624486351ad90026004887d0023000c09882bf046621da004c003002e21ac275887a800700240558002801f04d418040038022000c0418009005a003c43b804310ce0d2405b834e8087010c43d85d101060dac34482c11126210c427884b109a22b43bf88dd0f8e1fcc02f834f02da06440d0834d00ce04c412f82c115d6029405682cf0392073c5bf842b008e16342c7894080bf020c19084f107ba012c0d081030271011e023826d05e9010e041841b03c6017a004c07510be02cc001802d0022003c43b80090022000c021886700b30d240ed80948087000c008800f005a132c43b85d10d4221343f9884b0f8e1a541b582c100b221bc021809710da01ac212826701ba14c204bc86f02620aac26585d10d4221244008843115a00ec48989210706025c07782ab183607240d14059805a1a2400180110556003c26588770ba21a8442687f310961f1c4248801108620243bf869510de010c02c886d00d6109413386490c16026c1c6849f02da14a204dc36b064213c41788069020a0a6202cc86f055600ec489892102da069c6bd84f100b2025e2d180e280b3151460d81c9041e07a4141857b0af2127c1dd84030a51010e001863b10ee163c02c8502801321ec098800d10de106c0f18043075a219c00481a71af606541be8473093e026c2c68d750b5621b404b85c30cce111420683f50816146c2448460812f151434484cb0d3e21244008c8d0ac207240e784cb0d121a7c4218809115a0afc20d80a7012e1bcc0f4872713da055204dc6630cd232c412882730889002620d83ad10ce010c0f1886f071a13c401a809b0b5621b420d81e30086) (q (ReplayFast.packedGroup 6 0xc402d84af005204e2012c87d00f2009202dc0a109e50096004886f10ca009405980e4804b009443d809b057e0dac004886f098609ac11085d900e202bc42781c90eea1fbc413885f11ba1d7c6bd82d70e82207406b886d084a2534293814d1426016c644829500da0a7430f40d787a600ec0f4894b01ed009604f844708360ae40128663018e160406b83c681cb026c04f808301b635ec07240db8012257203cc87d013e002443784c310ca02cc03c8071015e299c3ba885f1086067409188670612036a03cc86510fa002443780b309860ca44338079004e12ec047895c81d7111c232404f8f36013a072c2ab01160d3c27d8218813711e404d40db813e036c25d850681b732bc19083470e8e07a446040bd8012027c04582ab017a036c10880df07ee150a06cc00901160aac06c80bc81c70ae403e40dd87f2070c016407d813e0294295807c81b70324004809f055602f405283b480f3020c04582ab00f101de03b80d981be097204dc1fb0135007e00f887a81af11f425240d3823204ea067c309023604fa04ec067093212a2000c59b0001000e001809c819b153c00040cb80061be205dc0bb0001022e04580008193078400040c79aee0002062c1dd0001030e1978000817b0e9c00040b797ee0002058c3ed000102b600186e881570ebc00040a588720002050ca530001027e2ce800081371c3400040978c52000204ac23f0001024e0908000811b0f64000408186ea000203ec677000101de0fc800080eb0cfc000406b863e0002027c0030745012618d800080670ec4000402d8ad60002013c2c30001007e2d38000802f19ec00040118b520002007c0010b3a022c155821909f60e32004c67f0001000e2a98001801a007c00081310cfa0afc43b80110a8a000c0078075003e21f43418a0d10862124426877f11da20043f980ab10be005c4368591191a0024433833702f207f4175840505e2185c08382e500921fe2004c00f003e21f426580030d06115400482ab03b600b40018455001208b41794017801e21f443b801f00062834055885f108623b43bf884d057e132c34180110a8a20c400b807500120f340198867066e05e455f82eb15620bc44878617020e1c6c38f870b0ec60cf437a80b1025604b4013829b084601f2019c03b0006115400482ab003e076c1ab84bb0b561d141038005129e16dc005830101422462008c13118f60afc001800f003e002434a868309962834421884d115a1dfc47687f30156217c0088867066e07f461582eb080a0bc443884f7020e122423f80b1017209b40dc82da8023000c22a80090556007c0ed83ad09760044016cb8f10e1004600184550c6a0bca007c00308aa0204006803318f6219400f800310ee0024016803306d6013c008887b011a020c03581910342003c03383471af208a408d830080d7078c041803100ee0c341188259009604dc2244011800621dc2c785d10a8a1a0c0048010809f00b40048033003e000c43b804f10f601ac046c867066e08ec19484b9047206d4052884306c901ae0f1808306fe01ac03bc0310a3a051c1fd404f806621dc2e88009003e000c0278867066e0ca444984b9108608e40da404f80120aac00f863b000612ec03b81a1009d01de01680090106007c0018031071601dc0a2887080ef007c0018877096a051c0c2816910d9003e041819103420d341a380670452003c12c402d8102217c0168033033a0024041801f000621f40988683057e010c436808f069e12ec190808d10ce024c25a813d00ee040c244887105e22a34615409390ee164415f801f00061a0c2a289391062210c42488ad0efe23b440082f115a230ac4878c8d029e027c40a82da811b06740418031068e051c0258d79068604e2016c02d010319f4019406b832206840338347081d00b6098885f001221f400f800100060674021808f097601ac016887080d70024041819d069e0c8415f801f00061a0c43b846309fa29941e3885b10aa21643c288b50fba251404081e900d602e40648cd7068e219c4498b9d19462c5a040cd750b0d01e612e804b009d01d622b80338002007e00f803310dd017e0d58083069e00341a2834704fa012c2878cd6806700245408003002e21ac01981db03560ac41a783470166012c2198537006100ce43380091502000c00b886b035604c419b803310fa02cc04181a9197e1364449404f810608b428c40498bb60122010c0c702fd007e001801f0042091c22a4021800611540108009000621dc42f813118f617440558417034a013c4338893066e1362027c1db0061008e08b800a803f007c22a8002803f008431d801f0a06002400188770356008c0198cbf026221b443e82bf0d062ed442188490efe23b4400804f10ce0cdc0fe8ae107ba0b84083810905ca01242b080b11605013e00481ab03b60d3c027834680671b74217401f8006005c63d801f10d500c620f813d0286045c066401f801200840018877176a210c427880911ba00c40ed885f10da02ac20b81a50286147420c813d009621c408d8113068e019c4f4801f07f500c645688ed0efe000c0048867012604c2011c0090106008a010c00300421152011c43f04ed0086004887b055e00cc36f8021092206ac077838d043a091c098886d006201bc0118078806321dc36f8009011e0eb443382c7048e) (ReplayFast.packedGroup 6 0x15400082b9123e001401a80bb009e06ac01680b7007204ec00c84c503ca03341fd86250a6a0da40b380fa8073058c08c8067018e0a14488402d805a084400c80c7050204ec08a8368802b005443d40338922137420b8033014500de0eb888e805706ac243801f10f628c415c848709e2110406686690032147a00ac00103c6009c36f801f01260054077808b040e02ec220821100a60af2011c5c3080d005636f80930882007c047807301060d2c0154013802e036c01b80150262000443e80390996007443684250b26004c1af85d90442210c42689f103a2072c45687f3051a0a5405386ed0e2a05c4074852c80270004265801d10da0f2402c8867141e087c42180b30026029c404886f015a07b402e8023077a02e45f18870807300340008865057e21f4073801d10da10942c9836b0086176401c886709f21a241378843109621344f981d1039622b43bf87c70fe60a54120842d05de02640a481510a4900e60ce803880870004155808b033a020c1a784f1006a012c10785b704a500de00a887b01b603bc000841b003a007c15c803700c611cc6bd40378002106c00e801f05720e340318469095900ae0158042802b005c000801d10fa21b434180150c7618442c98425097600dc06d800d10ca000434182ab011e0acc5cf8a0c802b003c43e8047001a130c533887b150221343f9884311da1dfc3418865003e0ae405982bf01ce1cec1b58015009e219c19b811d05ce0bc2027c001033a0c240368385017e082a023c00f01b603bc22b8001003a21ec00f82b901160204013821101be0af2021c01d10f60ae401ec08b10f6007c03b40378bb22c7a015c0010572007404180270102022c12e803304aa012c2db803d0425007600b801c804b07c402783d0803b025400e4023941e0b1c4d4401d803a036c43e8023001a219401b84c3033a004401d802b10f609ac42188ad004a0882015c001007600ac1e7890d020100de073804310dd00960e480f712ae0852011c0c901b5003e004886e8003003400b800910de02cc000800910de003c43580af10be10fc01b887d0046022443d88650006219c02383fb099200c42ec829300e203443c6882703a20734060837906420cb40c6809b00d200946444031854200c2023c023001e21ac43e88650002022443d800910de000c4338037015e120402385d9052601c4068878d03a20734060837906420cb40c684a9013601a426a40478046030c0c14037801221bc0598001001221bc007886b00460d64262887d011221ec432800300f6219a007c0230002036c0238037090e01f42518353069206ac243800f148e04a41544037808e000406d81ab0046121c00485a3092a01bc02d84f507de23bc01b849909e20182037c48706b20ff4291404781b6008c000848700de01e402384c907f6120403e84a4808f01e403780db000206ac011804700fb027c0d5848703ae12641e3818b106d011e0118001090e129425180470a7d01e6037800101b606ac011848701120d64262853f010a00040d58023090e0d64262853f094613c404880d300f901be000801d803a036a02dc0230002121c0cb883509e210c413483fa80af0d64262853c808f1204278843707f500fe00489308047005c43e845510ca00244378001008e01bc02b802310ce036c04a8337057e01e42ec84f912aa0f7442184a702a61dfc08e82e68047027c43282bf0d06002443784550002036c0d5808d0bb21a6c427875f012a0c2402d806d09920fec2d7827d10e2112c10280a9016a032c0d881cb037a0924122803f051204e40528022812b00246c9405b800211540d5830900da09f402d408d83b6030c06c406f90fa011c43282bf08aa015c046806f10ce0cdc06d80950bb2255456783dc812b1154004886f000202cc03c408d801221bc000815c80df0fe41fa863b013e0024437800100de0cc4057885f035602cc0048309019e046c06f80dc80df002443781db01b202cc11e4057801221bc22a8001015e091c42f404788aa011c04f8001070221ec15c80bb07f6031c1ff404788aa011c1fc800110f6027c1c082b9017618d406d891f01c6047c1b44047801221bc000887b008e01bc04f8a8100ae0c240d4404790f60004004886f008e2a02044c4471aea088c044843b011a02c41f54077804e01da037c2ab0116027c00486df0176009c040806f012a18d406f83b503b605f202bc6df057202ec0d4891f014a015a044c447044613ba03dc11b096501e60d2809f017a0aac0458083011e0d3c32b809703f616041b4839f078d01b61a2847080b70c2409e8113107a291c66b82e8804b182c04e401d834a251a000c01710fa0094435800910de02bc22a84c310ca0afc000886d01520074038878d0eea1fbc59880c100da319c43d8719088e35d407587270112160200ec00910de00944358865016a02cc0548455001221bc057885f10fa130c04f809b011601ec01488670956087c42180ad115a06cc166400190ca0094435800910de02bc42f887d08aa016c00e800110e10076004886f00e21f5c3ba878d0b4601b400e887a80db130c0608b31044233fc0e58cc30e29007622380eb0b0207a41dd8747003a2d4a02dc02508aa168c004886f015e217c43e84c3013600040458871089602cc054807b016a00a44338217043e06dc05640298542))) (q (q (ReplayFast.packedGroup 5 0xec49c821f0646210c01a88ad0e8e00dc02180ac801f00141fd847d00ed002643e807910f6219400f8035012a00dc0128871008a0024013800f00de06c43c686ed0de22cc4060817705160de2004c079000a011443d8095006a00ec15f886d00562144004806f0f1a202c3eb87ef018211bc63380210e3a011c0218823106200b4342861c801300ec04082af00120e44150806b10cd003e03c8871008a219401b8095006a00ec1e6802700de1e343ba80c1005e07244fc876f112a1f44424800f00f500be03c8865166200e415f802f04260a24153837106f20c84191818902ee219c37b86ed022601c402381cb00860c143b3821b0e2d00be03c800503d2016c02e82cd08e60a0443384a901c20c12013c0390076009c0458081055e01d41c8805b00d6150412a4025803e21ec2318865005e21b401280270116020415780670422016c12b402f88c600e4025802f009e010415380b700bd009603c803b006a00dc15f806f0f1a1dd43f78b310182319c38c87150e4e1bb4021803e802b009c04082af00290026004803c801f00940074029801200a203ec52f01b5001e135800e8003001c0004005800a115203dc9d7001d000e001800e80f30014435407785da0002039c43f01b501c616b800e80df01c4007406d8376003a035c2b5001d01a613c800e80cf002406f40658916036a031c0050dcd018624a80da80bf1fc406d405d8406000202dc5b7000100fe01f815480b300fc0d7800080ab00fc5fe405380022f3c007404f97b6036a026c00f13fe0002025c90d01b5011e2a68000808b112c007404383da0002020c0d501b500ee261800e807300ec06d40378152003a01ac0b5001d00ce07c80da805f03f406d402d8afe0002015c3bd0001008e2c98000803b0a8402680ab07f5006e004808102c2024a00cc0db0446019400d82a70032214a00dc0db0002088c21d8495008a14e40eb83ca802b036c000808b005e006c15e821280270a8420f806b010e0102002c00d01b6001400980151b2606ac2488509020100560008865057e06ac243801d10da005c43e802b0b26010c2ec801510de008c43885090a76219c344800108960ef407380b5015203dc05c8a3d18b21f5c3ed854d116a1eac50b869f0e1211746c54023800200741e48036802b06ac00e8032800b003400980db012a000443281ab003a21b400b887d0d0600143088593002a30d403f85d91086219c59388ed06120a2456b40158002005c43e80050d0621940d580830556022c1a7805f0642219c558885b10aa1e1445a81fd00462652002c001001200741c0887b002a007c15c891f014a02ec00283b5006a) (ReplayFast.packedGroup 3 0x31400e800a8003001443d8007196e219400f800910fa025403c800500de1e343eb877510f600644368cb7057e003c438805309ee00d400083230022219a000c07900020a441b84011800a128c002807906420d741ad87710001003e002807310f632dc03281d703fe015c47783fa8013005400d400790ca002443e8013000e18ec031809500760044010886d10ce008c212800f006e21c40158b8b009a01a2009c0791026202c3ca88b500d9003e00282a10116004c03b800f08f6012402883ab04b9001e03c82bf00de001c3c6884f19fe2cc46b588dd00e21bda008c005002221f4045802110ce01f4014402180f2)) (q (ReplayFast.packedGroup 1 0x219c00282930bb201bc3c68775104e35ac4408379065a015402c864f004615bc4368a0b0072018405c8032800b01cc20f82a10062131426483fb06ce) (ReplayFast.packedGroup 0 0xd002e01e4432887d000e000404a80730006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2486090 : (runProg 6 (evenMask 217) (s2486090,get4 s2486090 0) p2486090).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h10 h26 h28 h30 h44 h58 h59 h60 h64 h84 h92 h122 h124
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2486090 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3778,(R u1 Z6 1),(R u1 Z6 1)⟩,Z961,(R u37 Z1907 37),Z2801⟩,⟨(R u71 Z362 71),(R u71 Z1172 71),(R (R Z2220 u105 105) u123 123),(R (R u122 (R Z2998 u90 90) 122) u124 124)⟩,⟨(R (R Z598 u74 74) u92 92),(R Z1497 u125 125),Z2392,Z3335⟩,⟨Z774,Z1641,(R (R Z2641 u113 113) u123 123),Z3591⟩⟩,⟨⟨⟨Z141,Z3824,Z141,Z141⟩,Z1032,Z2025,Z2833⟩,⟨(R u65 Z424 65),Z1210,(R u37 Z2281 37),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨Z641,Z1553,Z2435,Z3412⟩,⟨Z798,(R Z1734 u33 33),(R u84 Z2680 84),Z3647⟩⟩,⟨⟨⟨Z261,Z3868,Z261,Z261⟩,Z1077,Z2057,Z2865⟩,⟨Z500,(R u57 (R u26 Z1242 26) 57),Z2340,Z3257⟩,⟨(R Z703 u74 74),Z1579,Z2486,Z3471⟩,⟨(R u65 Z840 65),(R (R (R Z1788 u3 3) u33 33) u39 39),(R (R Z2748 u113 113) u125 125),Z3699⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z3977 u60 60) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1132 7),(R (R Z2165 u74 74) u105 105),Z2906⟩,⟨Z538,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2365,(R Z3311 u124 124)⟩,⟨(R u71 Z742 71),Z1598,(R Z2563 u58 58),Z3545⟩,⟨(R u84 Z903 84),Z1856,Z2773,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3784,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z1000 84),(R u37 Z1914 37),Z2805⟩,⟨(R u71 Z366 71),Z1182,Z2253,(R u57 Z3112 57)⟩,⟨Z609,Z1529,Z2409,Z3351⟩,⟨Z778,(R Z1655 u92 92),(R Z2645 u123 123),Z3613⟩⟩,⟨⟨⟨Z178,Z3828,Z178,Z178⟩,Z1051,Z2030,Z2839⟩,⟨(R u26 (R u10 Z450 10) 26),Z1217,(R u37 Z2294 37),(R Z3208 u125 125)⟩,⟨Z652,Z1557,(R Z2457 u44 44),Z3430⟩,⟨Z802,Z1752,(R u84 Z2689 84),Z3654⟩⟩,⟨⟨⟨Z285,Z3876,Z285,Z285⟩,(R Z1101 u30 30),(R Z2061 u103 103),(R Z2880 u64 64)⟩,⟨Z512,(R u57 Z1251 57),Z2344,(R Z3262 u123 123)⟩,⟨(R u7 Z710 7),Z1583,(R u57 Z2497 57),Z3500⟩,⟨Z864,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2757,Z3707⟩⟩,⟨⟨⟨Z334,Z4064,Z334,Z334⟩,(R u7 Z1141 7),Z2188,Z2910⟩,⟨(R u10 Z547 10),(R (R Z1393 u89 89) u123 123),Z2369,Z3317⟩,⟨(R u71 Z749 71),Z1605,Z2586,Z3564⟩,⟨Z917,Z1867,Z2783,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3791,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R u84 Z1018 84) u92 92),(R u101 Z1935 101),Z2811⟩,⟨(R u71 Z370 71),Z1196,Z2262,(R u57 Z3123 57)⟩,⟨Z626,Z1536,Z2415,Z3372⟩,⟨Z787,Z1712,Z2650,Z3617⟩⟩,⟨⟨⟨Z182,Z3833,Z182,Z182⟩,Z1058,Z2048,Z2847⟩,⟨(R u26 (R u10 Z457 10) 26),Z1222,(R u101 Z2317 101),(R (R Z3232 u59 59) u64 64)⟩,⟨(R u10 Z665 10),Z1562,(R (R Z2461 u44 44) u64 64),Z3439⟩,⟨Z811,Z1758,(R u37 Z2703 37),Z3663⟩⟩,⟨⟨⟨Z293,Z3880,Z293,Z293⟩,Z1120,(R u57 Z2076 57),(R Z2884 u64 64)⟩,⟨Z520,Z1341,Z2349,Z3294⟩,⟨(R u7 Z719 7),Z1588,(R Z2511 u33 33),Z3506⟩,⟨(R u26 Z881 26),Z1825,Z2764,Z3713⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R Z4144 u60 60) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1149 7),(R (R Z2195 u44 44) u59 59),(R u57 Z2925 57)⟩,⟨Z579,(R Z1470 u30 30),Z2375,Z3322⟩,⟨Z762,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2604,Z3570⟩,⟨(R (R Z938 u3 3) u20 20),(R u37 Z1885 37),Z2792,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3816,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R u84 Z1022 84) u92 92),(R u101 Z1939 101),Z2824⟩,⟨(R u10 (R u1 Z392 1) 10),(R Z1203 u20 20),(R Z2273 u124 124),(R (R Z3179 u58 58) u64 64)⟩,⟨Z632,Z1546,Z2427,Z3386⟩,⟨Z794,Z1727,Z2674,Z3632⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3841,(R u84 Z186 84),(R u84 Z186 84)⟩,(R Z1072 u69 69),Z2053,(R Z2858 u103 103)⟩,⟨Z493,(R u84 Z1226 84),Z2332,(R Z3237 u59 59)⟩,⟨(R Z699 u74 74),Z1568,Z2482,Z3449⟩,⟨(R u1 Z823 1),(R Z1763 u97 97),Z2722,Z3670⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3885,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1126,(R u10 Z2124 10),Z2890⟩,⟨Z526,(R (R Z1366 u28 28) u59 59),Z2358,Z3304⟩,⟨(R u7 Z725 7),Z1592,Z2554,Z3525⟩,⟨(R u84 Z891 84),(R Z1842 u44 44),Z2768,Z3719⟩⟩,⟨⟨⟨(R u7 Z343 7),(R (R Z4159 u60 60) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1165 71),Z2205,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨(R Z594 u74 74),Z1481,Z2383,Z3327⟩,⟨Z770,(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z2616 u59 59),Z3577⟩,⟨(R u84 Z948 84),(R u101 Z1901 101),Z2796,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3780,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R Z969 u67 67),(R u37 Z1910 37),Z2802⟩,⟨(R u71 Z363 71),(R u71 Z1174 71),(R (R Z2222 u105 105) u123 123),(R u57 Z3106 57)⟩,⟨Z599,(R (R Z1498 u89 89) u125 125),Z2394,Z3337⟩,⟨Z775,Z1648,(R (R Z2642 u113 113) u123 123),Z3593⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z3825,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,Z1041,Z2026,Z2834⟩,⟨(R (R (R Z436 u74 74) u89 89) u105 105),Z1212,(R u37 Z2284 37),(R u122 Z3195 122)⟩,⟨(R Z647 u69 69),Z1554,Z2437,Z3424⟩,⟨Z799,(R Z1735 u33 33),(R u84 Z2683 84),Z3651⟩⟩,⟨⟨⟨Z264,Z3873,Z264,Z264⟩,Z1089,(R Z2058 u103 103),Z2866⟩,⟨Z503,(R u57 (R u26 Z1244 26) 57),Z2341,(R (R Z3258 u123 123) u125 125)⟩,⟨(R Z704 u74 74),Z1580,Z2487,Z3477⟩,⟨(R u65 Z843 65),(R (R (R Z1791 u3 3) u33 33) u39 39),Z2753,Z3701⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z4014 u60 60) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1135 7),Z2170,Z2907⟩,⟨(R Z541 u67 67),(R (R (R Z1390 u89 89) u92 92) u123 123),Z2366,(R Z3312 u124 124)⟩,⟨(R u71 Z745 71),Z1600,(R Z2565 u58 58),Z3546⟩,⟨(R u84 Z906 84),Z1858,Z2776,Z3737⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3786,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R u84 Z1002 84),(R u101 Z1932 101),Z2806⟩,⟨(R u71 Z367 71),Z1184,Z2256,(R u57 Z3116 57)⟩,⟨Z611,Z1530,Z2411,Z3352⟩,⟨Z779,Z1656,(R (R Z2646 u113 113) u123 123),Z3614⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3829,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1053,Z2031,Z2841⟩,⟨(R u26 (R u10 Z452 10) 26),(R u84 Z1219 84),Z2299,Z3211⟩,⟨(R u10 Z653 10),Z1558,(R (R Z2458 u44 44) u64 64),Z3433⟩,⟨Z803,Z1753,(R u84 Z2692 84),Z3656⟩⟩,⟨⟨⟨Z287,Z3877,Z287,Z287⟩,(R Z1102 u30 30),(R u57 Z2067 57),(R Z2881 u64 64)⟩,⟨(R Z514 u3 3),(R u57 Z1253 57),Z2345,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u7 Z713 7),Z1584,(R u57 Z2499 57),Z3501⟩,⟨(R u26 Z869 26),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2758,Z3708⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z4076 u60 60) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u7 Z1143 7),(R (R Z2191 u44 44) u59 59),Z2911⟩,⟨(R u10 Z557 10),Z1447,Z2370,Z3318⟩,⟨(R u71 Z751 71),Z1606,(R Z2590 u113 113),Z3566⟩,⟨Z928,Z1868,Z2786,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3792,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R u84 Z1019 84),(R u101 Z1936 101),Z2813⟩,⟨Z386,Z1197,Z2264,(R u57 Z3124 57)⟩,⟨Z628,Z1540,Z2418,Z3382⟩,⟨Z788,Z1723,Z2653,Z3618⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3835,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1060,Z2049,Z2850⟩,⟨(R u26 (R u10 Z459 10) 26),Z1223,(R (R Z2325 u105 105) u125 125),(R (R Z3233 u59 59) u64 64)⟩,⟨(R Z676 u30 30),Z1563,Z2463,Z3443⟩,⟨(R u1 Z814 1),(R Z1759 u97 97),(R u37 Z2706 37),Z3665⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3881,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1123,(R u57 Z2080 57),(R Z2885 u64 64)⟩,⟨Z522,(R (R Z1363 u28 28) u59 59),Z2351,Z3298⟩,⟨(R u7 Z720 7),Z1589,Z2541,Z3519⟩,⟨(R u26 Z882 26),Z1837,Z2765,Z3715⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4149,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1158 71),(R Z2196 u59 59),(R u57 Z2926 57)⟩,⟨Z581,(R Z1471 u30 30),Z2376,Z3323⟩,⟨Z764,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2607,Z3572⟩,⟨(R (R Z940 u3 3) u20 20),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2793,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3820,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1023,(R u101 Z1941 101),(R Z2829 u39 39)⟩,⟨(R u10 (R u1 Z396 1) 10),(R Z1204 u20 20),(R Z2274 u124 124),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨Z635,(R Z1548 u90 90),(R Z2430 u103 103),Z3388⟩,⟨Z795,Z1728,Z2676,Z3635⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3854,(R u84 Z187 84),(R u84 Z187 84)⟩,(R Z1073 u69 69),Z2054,Z2859⟩,⟨Z496,(R u84 Z1227 84),Z2333,Z3245⟩,⟨(R Z700 u74 74),Z1569,Z2483,Z3456⟩,⟨(R u1 Z827 1),Z1765,(R u101 Z2729 101),Z3689⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3886,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1127,(R u10 Z2126 10),Z2896⟩,⟨Z529,(R Z1367 u59 59),Z2359,Z3305⟩,⟨(R u71 Z736 71),Z1594,Z2557,Z3528⟩,⟨(R u84 Z894 84),(R Z1844 u44 44),Z2770,Z3721⟩⟩,⟨⟨⟨(R u7 Z344 7),(R (R Z4162 u60 60) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1167 71),Z2214,(R u122 (R u121 Z2977 121) 122)⟩,⟨(R (R Z595 u74 74) u92 92),Z1487,Z2385,Z3328⟩,⟨Z771,Z1634,(R Z2618 u59 59),Z3578⟩,⟨(R u84 Z950 84),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2798,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3782,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 Z997 84),(R u37 Z1912 37),Z2803⟩,⟨(R u71 Z364 71),(R u71 Z1175 71),Z2250,(R u57 Z3110 57)⟩,⟨Z602,(R (R Z1499 u89 89) u125 125),Z2401,Z3339⟩,⟨Z776,(R Z1653 u92 92),(R Z2643 u113 113),Z3596⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z3826,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,(R Z1046 u5 5),Z2028,Z2836⟩,⟨(R u26 (R u10 Z443 10) 26),(R u84 Z1213 84),(R u37 Z2285 37),(R u122 Z3196 122)⟩,⟨(R Z649 u69 69),Z1555,Z2439,Z3425⟩,⟨Z800,Z1749,Z2685,Z3652⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3874,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1098 u30 30),(R Z2059 u103 103),Z2869⟩,⟨Z505,(R u57 (R u26 Z1245 26) 57),Z2342,(R (R Z3259 u123 123) u125 125)⟩,⟨Z705,Z1581,(R u57 Z2490 57),Z3486⟩,⟨(R u65 Z849 65),Z1799,Z2754,Z3703⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z4047 u60 60) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1137 7),Z2181,Z2908⟩,⟨(R Z545 u67 67),(R (R (R Z1391 u89 89) u92 92) u123 123),Z2367,(R Z3315 u124 124)⟩,⟨(R u71 Z746 71),Z1603,(R Z2566 u58 58),Z3550⟩,⟨Z909,Z1861,Z2780,Z3746⟩⟩⟩,⟨⟨⟨⟨Z35,Z3787,Z35,Z35⟩,(R u84 Z1003 84),(R u101 Z1933 101),Z2807⟩,⟨(R u71 Z368 71),Z1186,Z2258,(R u57 Z3117 57)⟩,⟨(R Z621 u5 5),Z1534,Z2412,Z3353⟩,⟨Z780,(R Z1657 u92 92),Z2647,Z3615⟩⟩,⟨⟨⟨Z180,Z3830,Z180,Z180⟩,Z1054,(R Z2034 u39 39),Z2843⟩,⟨(R u26 (R u10 Z454 10) 26),(R u84 Z1220 84),(R u101 Z2304 101),Z3225⟩,⟨(R u10 Z657 10),Z1559,(R Z2459 u64 64),Z3434⟩,⟨Z804,Z1754,(R Z2694 u124 124),Z3658⟩⟩,⟨⟨⟨Z290,Z3878,Z290,Z290⟩,Z1111,(R u57 Z2070 57),Z2882⟩,⟨(R Z515 u3 3),(R u26 (R u10 Z1296 10) 26),Z2346,Z3292⟩,⟨(R u7 Z714 7),Z1585,(R u57 Z2503 57),Z3503⟩,⟨Z871,Z1818,Z2760,Z3710⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z4111 u60 60) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u7 Z1145 7),(R (R Z2193 u44 44) u59 59),(R u57 Z2923 57)⟩,⟨(R (R Z571 u28 28) u44 44),(R Z1468 u30 30),Z2371,Z3319⟩,⟨Z758,Z1614,Z2594,Z3568⟩,⟨Z932,Z1869,Z2788,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3793,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R u84 Z1020 84) u92 92),(R u101 Z1937 101),Z2815⟩,⟨Z387,Z1198,Z2267,Z3158⟩,⟨Z629,Z1541,Z2420,Z3384⟩,⟨Z790,Z1724,Z2659,Z3619⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3837,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1064,Z2051,(R Z2855 u103 103)⟩,⟨(R u26 (R u10 Z460 10) 26),Z1224,Z2329,(R (R Z3234 u59 59) u64 64)⟩,⟨Z680,Z1565,Z2472,Z3445⟩,⟨(R u1 Z817 1),(R Z1760 u97 97),(R u37 Z2710 37),Z3666⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3882,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1124,(R Z2086 u33 33),Z2886⟩,⟨Z523,(R (R Z1364 u28 28) u59 59),Z2353,Z3299⟩,⟨(R u7 Z722 7),Z1590,Z2548,Z3521⟩,⟨(R u26 Z884 26),(R Z1839 u44 44),Z2766,Z3716⟩⟩,⟨⟨⟨(R u7 Z341 7),(R (R Z4150 u60 60) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1161 71),Z2201,(R u57 Z2927 57)⟩,⟨Z590,(R Z1472 u30 30),Z2380,Z3324⟩,⟨Z765,(R (R Z1630 u30 30) u64 64),Z2613,Z3574⟩,⟨(R u84 Z945 84),(R u101 Z1891 101),Z2794,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3821,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1025,Z2011,(R Z2830 u39 39)⟩,⟨(R u1 Z398 1),(R Z1205 u20 20),Z2276,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨Z637,(R Z1549 u90 90),(R Z2432 u103 103),Z3390⟩,⟨Z796,Z1729,(R u84 Z2677 84),Z3644⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3861,(R Z189 u67 67),(R Z189 u67 67)⟩,(R Z1075 u69 69),Z2055,Z2862⟩,⟨Z497,Z1228,Z2335,Z3246⟩,⟨(R Z701 u74 74),Z1571,Z2484,Z3458⟩,⟨(R u1 Z830 1),Z1773,(R u101 Z2736 101),Z3690⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3951,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1128,(R u10 Z2135 10),Z2897⟩,⟨Z531,Z1384,Z2361,Z3306⟩,⟨(R u71 Z739 71),Z1595,Z2560,Z3531⟩,⟨Z897,Z1845,Z2771,Z3722⟩⟩,⟨⟨⟨Z360,(R (R Z4165 u60 60) u124 124),Z360,Z360⟩,(R u71 Z1169 71),(R (R Z2217 u105 105) u123 123),(R u122 (R u121 Z2978 121) 122)⟩,⟨(R (R Z596 u74 74) u92 92),(R (R Z1495 u89 89) u125 125),Z2388,Z3331⟩,⟨Z772,Z1635,(R Z2619 u59 59),Z3579⟩,⟨(R u84 Z952 84),Z1905,Z2799,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3783,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z999 84),(R u37 Z1913 37),Z2804⟩,⟨(R u71 Z365 71),Z1177,Z2251,(R u57 Z3111 57)⟩,⟨Z605,Z1528,(R Z2408 u39 39),Z3341⟩,⟨Z777,(R Z1654 u92 92),(R (R Z2644 u113 113) u123 123),Z3610⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),Z3827,(R (R Z165 u3 3) u20 20),(R (R Z165 u3 3) u20 20)⟩,(R Z1049 u5 5),Z2029,Z2837⟩,⟨(R u26 (R u10 Z446 10) 26),(R u84 Z1215 84),(R u37 Z2291 37),Z3204⟩,⟨(R Z651 u69 69),Z1556,(R (R Z2456 u44 44) u64 64),Z3427⟩,⟨Z801,Z1751,(R u84 Z2686 84),Z3653⟩⟩,⟨⟨⟨Z284,Z3875,Z284,Z284⟩,(R Z1100 u30 30),(R Z2060 u103 103),Z2875⟩,⟨Z509,(R u57 Z1248 57),Z2343,(R (R Z3260 u123 123) u125 125)⟩,⟨(R u7 Z707 7),Z1582,(R u57 Z2493 57),Z3488⟩,⟨(R (R Z859 u89 89) u113 113),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2755,Z3706⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R Z4062 u60 60) u124 124),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R u7 Z1139 7),Z2183,Z2909⟩,⟨Z546,(R (R Z1392 u92 92) u123 123),Z2368,(R Z3316 u124 124)⟩,⟨(R u71 Z748 71),Z1604,(R Z2567 u58 58),Z3563⟩,⟨(R Z915 u90 90),Z1866,Z2781,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3789,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R (R u84 Z1017 84) u92 92),(R u101 Z1934 101),Z2808⟩,⟨(R u71 Z369 71),Z1191,Z2260,(R u57 Z3118 57)⟩,⟨(R Z625 u5 5),Z1535,Z2414,Z3359⟩,⟨Z785,(R Z1658 u92 92),Z2648,Z3616⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3832,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1056,(R Z2035 u39 39),Z2845⟩,⟨(R u26 (R u10 Z456 10) 26),(R u84 Z1221 84),(R u101 Z2311 101),Z3231⟩,⟨(R u10 Z659 10),Z1560,(R (R Z2460 u44 44) u64 64),Z3437⟩,⟨Z809,Z1756,Z2700,Z3661⟩⟩,⟨⟨⟨Z291,Z3879,Z291,Z291⟩,Z1112,(R u57 Z2074 57),(R Z2883 u64 64)⟩,⟨(R Z519 u3 3),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z2348,Z3293⟩,⟨(R u7 Z716 7),Z1586,(R u57 Z2506 57),Z3505⟩,⟨(R u26 Z873 26),Z1819,Z2762,Z3712⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z4137 u60 60) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u7 Z1148 7),(R (R Z2194 u44 44) u59 59),(R u57 Z2924 57)⟩,⟨Z577,(R Z1469 u30 30),Z2373,Z3321⟩,⟨Z761,(R (R Z1627 u28 28) u30 30),Z2601,Z3569⟩,⟨Z935,Z1870,Z2791,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3801,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R u84 Z1021 84) u92 92),(R u101 Z1938 101),Z2817⟩,⟨(R u10 (R u1 Z389 1) 10),Z1202,(R Z2270 u124 124),Z3166⟩,⟨Z631,Z1542,Z2424,Z3385⟩,⟨Z791,Z1726,(R (R Z2669 u20 20) u60 60),Z3620⟩⟩,⟨⟨⟨Z185,Z3840,Z185,Z185⟩,Z1067,Z2052,(R Z2856 u103 103)⟩,⟨(R u10 Z462 10),(R u84 Z1225 84),Z2330,(R (R Z3236 u59 59) u64 64)⟩,⟨Z687,Z1566,Z2475,Z3446⟩,⟨(R u1 Z821 1),(R Z1761 u97 97),(R u37 Z2716 37),Z3668⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3883,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1125,Z2117,Z2887⟩,⟨Z525,(R (R Z1365 u28 28) u59 59),Z2356,Z3300⟩,⟨(R u7 Z723 7),Z1591,Z2553,Z3524⟩,⟨(R Z887 u20 20),(R Z1840 u44 44),Z2767,Z3718⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R Z4155 u60 60) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1163 71),Z2203,(R u57 Z2928 57)⟩,⟨(R (R Z593 u74 74) u92 92),Z1473,Z2382,Z3325⟩,⟨Z768,(R (R Z1631 u28 28) u64 64),(R Z2615 u59 59),Z3575⟩,⟨(R u84 Z947 84),(R u101 Z1892 101),Z2795,Z3764⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3823,(R Z87 u74 74),(R Z87 u74 74)⟩,Z1028,Z2023,(R Z2832 u39 39)⟩,⟨(R u1 Z405 1),(R u84 Z1209 84),(R u37 Z2278 37),(R (R Z3183 u30 30) u58 58)⟩,⟨Z638,(R Z1551 u90 90),(R Z2434 u103 103),Z3397⟩,⟨Z797,Z1732,Z2679,Z3645⟩⟩,⟨⟨⟨Z247,Z3866,Z247,Z247⟩,Z1076,Z2056,Z2863⟩,⟨Z499,(R u57 (R u26 Z1239 26) 57),Z2339,Z3247⟩,⟨Z702,Z1572,Z2485,Z3469⟩,⟨Z833,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u101 Z2742 101),Z3696⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R Z3957 u60 60) u124 124),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1129,(R (R Z2138 u44 44) u58 58),Z2901⟩,⟨Z535,(R (R Z1388 u89 89) u92 92),Z2362,Z3310⟩,⟨(R u71 Z740 71),Z1597,(R Z2562 u58 58),Z3534⟩,⟨(R u84 Z902 84),Z1848,Z2772,Z3724⟩⟩,⟨⟨⟨(R u71 Z361 71),(R (R Z4166 u60 60) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1171 71),(R (R Z2219 u105 105) u123 123),(R u122 (R u121 Z2980 121) 122)⟩,⟨(R Z597 u92 92),(R (R Z1496 u89 89) u125 125),Z2389,Z3333⟩,⟨Z773,Z1636,(R Z2620 u59 59),Z3589⟩,⟨Z958,(R u37 Z1906 37),Z2800,Z3776⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2486090 ok2486090)
