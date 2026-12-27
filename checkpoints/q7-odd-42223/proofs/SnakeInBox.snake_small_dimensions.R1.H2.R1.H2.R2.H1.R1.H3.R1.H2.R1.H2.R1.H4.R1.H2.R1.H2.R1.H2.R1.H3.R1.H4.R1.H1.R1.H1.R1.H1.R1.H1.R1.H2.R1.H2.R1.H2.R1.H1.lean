import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2455314 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 29140480991253) (lf 8389615675) (lf 141839281831940)) (node (lf 1237015) (lf 140750441922720) (lf 3178789) (lf 1237015)) (node (lf 2885984291) (lf 14967070879) (lf 3228023) (lf 2885984291)) (node (lf 102816082649251) (lf 1941613) (lf 102816082649251) (lf 102816082649251))) (node (node (lf 2751668233) (lf 12752044182) (lf 1711436586065690716) (lf 2751668233)) (node (lf 1269787) (lf 1925325) (lf 3359035) (lf 1269787)) (node (lf 55528894275589) (lf 15772442787) (lf 3506559) (lf 55528894275589)) (node (lf 1433647) (lf 130307900350637) (lf 1433647) (lf 1433647))) (node (node (lf 1433745) (lf 35738356244511) (lf 1153061709118554302) (lf 1433745)) (node (lf 6375612447) (lf 14564352151) (lf 3260747) (lf 6375612447)) (node (lf 125905692565637) (lf 128108608643239) (lf 138549740404776) (lf 125905692565637)) (node (lf 4362477615) (lf 139654017630382) (lf 4362477615) (lf 4362477615))) (node (node (lf 1220629) (lf 12819325087) (lf 3326211) (lf 1220629)) (node (lf 2214830097) (lf 14832853147) (lf 3457381) (lf 2214830097)) (node (lf 92919941079177) (lf 860201) (lf 126456722931776) (lf 92919941079177)) (node (lf 864788446912544912) (lf 2056371) (lf 864788446912544912) (lf 864788446912544912)))) (node (node (node (lf 10872832132) (lf 1387139475112755220) (lf 17114833147) (lf 10872832132)) (node (lf 10671546515) (lf 6778626117) (lf 3522857) (lf 10671546515)) (node (lf 11476983971) (lf 193520355475488) (lf 3219847) (lf 11476983971)) (node (lf 1053944579064422562) (lf 68726792478821) (lf 1053944579064422562) (lf 1053944579064422562))) (node (node (lf 92919001391241) (lf 35737953443865) (lf 139105000063196) (lf 92919001391241)) (node (lf 102814874558611) (lf 5167947789) (lf 3440961) (lf 102814874558611)) (node (lf 125905424130211) (lf 13134568226422340206628) (lf 1245208) (lf 125905424130211)) (node (lf 11879702695) (lf 130307497500845) (lf 11879702695) (lf 11879702695))) (node (node (lf 9731940489) (lf 69823216705583) (lf 17249067261) (lf 9731940489)) (node (lf 12819112095) (lf 118761350283414) (lf 3277149) (lf 12819112095)) (node (lf 56627600613411) (lf 1071984270166999206) (lf 125355869110316) (lf 56627600613411)) (node (lf 4362477609) (lf 202317522370608) (lf 4362477609) (lf 4362477609))) (node (node (lf 29138736029701) (lf 9371810785588751483038) (lf 3547567) (lf 29138736029701)) (node (lf 4362346513) (lf 8389369947) (lf 3506535) (lf 4362346513)) (node (lf 792726454291169416) (lf 15638241449) (lf 1884262) (lf 792726454291169416)) (node (lf 3557187619) (lf 137454121795762) (lf 3557187619) (lf 3557187619)))) (node (node (node (lf 10000343173) (lf 99517749035156) (lf 17114816699) (lf 10000343173)) (node (lf 84628054252200188107210772) (lf 1630279) (lf 3178801) (lf 84628054252200188107210772)) (node (lf 29139809902627) (lf 7181475939) (lf 3441021) (lf 29139809902627)) (node (lf 11068532859376786243596) (lf 7315693613) (lf 11068532859376786243596) (lf 11068532859376786243596))) (node (node (lf 9887797112474236461060) (lf 11585104751532957909018) (lf 14093884496544902529118) (lf 9887797112474236461060)) (node (lf 10478164982626875818004) (lf 15906611405) (lf 3547567) (lf 10478164982626875818004)) (node (lf 99517413531813) (lf 1062977070778040484) (lf 139648178307096) (lf 99517413531813)) (node (lf 12819226795) (lf 8523735147) (lf 12819226795) (lf 12819226795))) (node (node (lf 11879587985) (lf 106115691405471) (lf 141304291885248) (lf 11879587985)) (node (lf 14966579355) (lf 729113) (lf 3440993) (lf 14966579355)) (node (lf 15503532199) (lf 1908841) (lf 1474612) (lf 15503532199)) (node (lf 97318524526761) (lf 974947) (lf 97318524526761) (lf 97318524526761))) (node (node (lf 86321931657349) (lf 1441187619047669792) (lf 3244303) (lf 86321931657349)) (node (lf 106113677893777) (lf 68725718491165) (lf 3375473) (lf 106113677893777)) (node (lf 1044931881915941000) (lf 109412288176133265261609002) (lf 138553766936676) (lf 1044931881915941000)) (node (lf 12148170915) (lf 17181769944) (lf 12148170915) (lf 12148170915)))) (node (node (node (lf 13221666949) (lf 12819161239) (lf 1711436586065690716) (lf 13221666949)) (node (lf 972865490711134356) (lf 1477237858288320520) (lf 3473717) (lf 972865490711134356)) (node (lf 55528357437477) (lf 15772459235) (lf 3359103) (lf 55528357437477)) (node (lf 1062946280693907620) (lf 68726792429645) (lf 1062946280693907620) (lf 1062946280693907620))) (node (node (lf 95118293049477) (lf 1126004372998013082) (lf 141304358887615) (lf 95118293049477)) (node (lf 990879889489084556) (lf 1794259) (lf 3424585) (lf 990879889489084556)) (node (lf 125906229469349) (lf 1892455) (lf 105564391079976) (lf 125906229469349)) (node (lf 16040583343) (lf 140203773452463) (lf 16040583343) (lf 16040583343))) (node (node (lf 10403094675) (lf 17114341567) (lf 3252619) (lf 10403094675)) (node (lf 1318945) (lf 104576584825608357357961242) (lf 3539297) (lf 1318945)) (node (lf 1035923583082487970) (lf 7047274537) (lf 139650057355316) (lf 1035923583082487970)) (node (lf 97318390276241) (lf 811091) (lf 97318390276241) (lf 97318390276241))) (node (node (lf 702645114753925252) (lf 141300197744817) (lf 3473689) (lf 702645114753925252)) (node (lf 864779649745649808) (lf 121510666272924) (lf 3482023) (lf 864779649745649808)) (node (lf 10994520702001000833058) (lf 16846282987) (lf 139654889193596) (lf 10994520702001000833058)) (node (lf 1466515) (lf 2056315) (lf 1466515) (lf 1466515))))) (node (node (node (node (lf 1204357) (lf 1387139475112869924) (lf 8523833451) (lf 1204357)) (node (lf 10268893331) (lf 1153027620231053472) (lf 3408169) (lf 10268893331)) (node (lf 11208532131) (lf 17114587295) (lf 3252619) (lf 11208532131)) (node (lf 129205167055019) (lf 7315742821) (lf 129205167055019) (lf 129205167055019))) (node (node (lf 84122371432581) (lf 35737953542185) (lf 208915598770268) (lf 84122371432581)) (node (lf 32437539397651) (lf 1925339) (lf 3350935) (lf 32437539397651)) (node (lf 88255274378863047984037892) (lf 1053968771944571042) (lf 3539327) (lf 88255274378863047984037892)) (node (lf 7449485359) (lf 139104127639725) (lf 7449485359) (lf 7449485359))) (node (node (lf 1433759) (lf 69823350956091) (lf 1153061709118423230) (lf 1433759)) (node (lf 6375858207) (lf 14967054487) (lf 3342667) (lf 6375858207)) (node (lf 125906229436549) (lf 128108608413863) (lf 139649252048936) (lf 125906229436549)) (node (lf 35737416605737) (lf 202317522370664) (lf 35737416605737) (lf 35737416605737))) (node (node (lf 29138736029715) (lf 17114325179) (lf 3350935) (lf 29138736029715)) (node (lf 4362346525) (lf 14967070875) (lf 3506533) (lf 4362346525)) (node (lf 128104447402149) (lf 15638257893) (lf 138551351017536) (lf 128104447402149)) (node (lf 864788446912512144) (lf 1859795) (lf 864788446912512144) (lf 864788446912512144)))) (node (node (node (lf 2483101701) (lf 12148162724) (lf 16980599019) (lf 2483101701)) (node (lf 1237139) (lf 6778560517) (lf 3244331) (lf 1237139)) (node (lf 15235113123) (lf 193520355442720) (lf 3375485) (lf 15235113123)) (node (lf 1417261) (lf 68726792478765) (lf 1417261) (lf 1417261))) (node (node (lf 83572548509828) (lf 1405158271937216536) (lf 140754468831452) (lf 83572548509828)) (node (lf 120409073885339) (lf 7315628109) (lf 3473729) (lf 120409073885339)) (node (lf 99517413499043) (lf 13134568226422339960868) (lf 125354526933016) (lf 99517413499043)) (node (lf 12819243183) (lf 139104127393965) (lf 12819243183) (lf 12819243183))) (node (node (lf 10805715085) (lf 69823216705567) (lf 141304359002305) (lf 10805715085)) (node (lf 14966595743) (lf 122060287819926) (lf 3318163) (lf 14966595743)) (node (lf 11342766243) (lf 1044962122311188646) (lf 138550008840236) (lf 11342766243)) (node (lf 3288670225) (lf 202317522337840) (lf 3288670225) (lf 3288670225))) (node (node (lf 29139004465157) (lf 1581121) (lf 3178765) (lf 29139004465157)) (node (lf 106113677910173) (lf 8389369933) (lf 3359083) (lf 106113677910173)) (node (lf 1044931881915957412) (lf 128108541542568) (lf 2064508) (lf 1044931881915957412)) (node (lf 3557187603) (lf 8523800679) (lf 3557187603) (lf 3557187603)))) (node (node (node (lf 11074084997) (lf 12148048020) (lf 16846250171) (lf 11074084997)) (node (lf 84628054252200188107210760) (lf 21878325319) (lf 3375413) (lf 84628054252200188107210760)) (node (lf 29140078338083) (lf 6778806307) (lf 3473789) (lf 29140078338083)) (node (lf 97318390292645) (lf 8389501005) (lf 97318390292645) (lf 97318390292645))) (node (node (lf 95117487743109) (lf 855786745484361882) (lf 14093884496544902529086) (lf 95117487743109)) (node (lf 88521223397517) (lf 14832738445) (lf 3211591) (lf 88521223397517)) (node (lf 95119098552453) (lf 1044961022799544484) (lf 92369446043676) (lf 95119098552453)) (node (lf 16040452267) (lf 8523735143) (lf 16040452267) (lf 16040452267))) (node (node (lf 7674638256168252833928) (lf 140200686117051) (lf 3162371) (lf 7674638256168252833928)) (node (lf 12819095703) (lf 1777817) (lf 3473761) (lf 12819095703)) (node (lf 127005338427555) (lf 7047274597) (lf 125356405981236) (lf 127005338427555)) (node (lf 106114751783085) (lf 974899) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 99516339658901) (lf 1441187619047604256) (lf 3326223) (lf 99516339658901)) (node (lf 106113677861009) (lf 12839492372788972978204) (lf 3408241) (lf 106113677861009)) (node (lf 1400875) (lf 16040960235) (lf 139653278580836) (lf 1400875)) (node (lf 12148170899) (lf 2097384) (lf 12148170899) (lf 12148170899)))) (node (node (node (lf 13221798021) (lf 12752142502) (lf 208915598884972) (lf 13221798021)) (node (lf 972861642219094152) (lf 1477237858288304136) (lf 3506485) (lf 972861642219094152)) (node (lf 29139809902597) (lf 15369789603) (lf 3383707) (lf 29139809902597)) (node (lf 1062946280693907596) (lf 68726792429613) (lf 1062946280693907596) (lf 1062946280693907596))) (node (node (lf 112711552966797) (lf 1126002723126591642) (lf 141304358756543) (lf 112711552966797)) (node (lf 990878240020267148) (lf 1728659) (lf 3539273) (lf 990878240020267148)) (node (lf 125905424130181) (lf 65428391780423) (lf 1376296) (lf 125905424130181)) (node (lf 8781505959783715651750) (lf 139654017663206) (lf 8781505959783715651750) (lf 8781505959783715651750))) (node (node (lf 14161191059) (lf 140200686117039) (lf 3260675) (lf 14161191059)) (node (lf 35736342749209) (lf 14967087323) (lf 3375461) (lf 35736342749209)) (node (lf 1384489) (lf 860261) (lf 1523770) (lf 1384489)) (node (lf 106114751766673) (lf 811059) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 810733705035423890) (lf 141300197744801) (lf 3522841) (lf 810733705035423890)) (node (lf 864779649745617040) (lf 1826911) (lf 3506545) (lf 864779649745617040)) (node (lf 102816082665643) (lf 16040943787) (lf 102816082665643) (lf 102816082665643)) (node (lf 12550824099) (lf 8523849851) (lf 12550824099) (lf 12550824099))))) (node (node (node (node (lf 1335429) (lf 1387139475112869908) (lf 8523833435) (lf 1335429)) (node (lf 10671562903) (lf 140750441808032) (lf 3424553) (lf 10671562903)) (node (lf 11476967587) (lf 139652943790238) (lf 3449251) (lf 11476967587)) (node (lf 129205167022243) (lf 8389501035) (lf 129205167022243) (lf 129205167022243))) (node (node (lf 92918464454789) (lf 35737953542169) (lf 140754468946156) (lf 92918464454789)) (node (lf 50031738724379) (lf 15705260236) (lf 3375425) (lf 50031738724379)) (node (lf 95119098552483) (lf 1876069) (lf 92369177608216) (lf 95119098552483)) (node (lf 7449600047) (lf 139104127590605) (lf 7449600047) (lf 7449600047))) (node (node (lf 11678236816) (lf 69823350956079) (lf 1153061708313116862) (lf 11678236816)) (node (lf 10805829787) (lf 14564253847) (lf 3277139) (lf 10805829787)) (node (lf 8412490009117514285188) (lf 131407143526599) (lf 105564659515436) (lf 8412490009117514285188)) (node (lf 3288703017) (lf 1657385143260479536) (lf 3288703017) (lf 3288703017))) (node (node (lf 29139004465171) (lf 17114325167) (lf 3449251) (lf 29139004465171)) (node (lf 2214797329) (lf 9224371956933029675162) (lf 3539301) (lf 2214797329)) (node (lf 97318121824393) (lf 128108608659625) (lf 139650862661696) (lf 97318121824393)) (node (lf 1466419) (lf 1859763) (lf 1466419) (lf 1466419)))) (node (node (node (lf 4630683653) (lf 12148162708) (lf 16980599003) (lf 4630683653)) (node (lf 1302679) (lf 13691822212) (lf 3391789) (lf 1302679)) (node (lf 8338730055520019054755) (lf 193520221224992) (lf 3391869) (lf 8338730055520019054755)) (node (lf 11068262641749675245580) (lf 8389501029) (lf 11068262641749675245580) (lf 11068262641749675245580))) (node (node (lf 92368641532036) (lf 1531963) (lf 2089087) (lf 92368641532036)) (node (lf 981871590655615122) (lf 14832738501) (lf 3506497) (lf 981871590655615122)) (node (lf 125905692565667) (lf 128108474425509) (lf 126454038577176) (lf 125905692565667)) (node (lf 16040468655) (lf 1067481769849749676) (lf 16040468655) (lf 16040468655))) (node (node (lf 10805715081) (lf 12953575611) (lf 17249067201) (lf 10805715081)) (node (lf 10671579287) (lf 122059885166742) (lf 3375457) (lf 10671579287)) (node (lf 127004935774371) (lf 1071984270166769830) (lf 139649520484396) (lf 127004935774371)) (node (lf 4362477585) (lf 202317388120112) (lf 4362477585) (lf 4362477585))) (node (node (lf 99516071190675) (lf 11806208975238511067168) (lf 3162383) (lf 99516071190675)) (node (lf 106113677910169) (lf 6241755165) (lf 3285391) (lf 106113677910169)) (node (lf 1044928033423917192) (lf 7449976939) (lf 2080894) (lf 1044928033423917192)) (node (lf 1482931) (lf 205617131085926) (lf 1482931) (lf 1482931)))) (node (node (node (lf 13221568645) (lf 12819259559) (lf 16846119099) (lf 13221568645)) (node (lf 84628054252200188107194376) (lf 1884359) (lf 3391797) (lf 84628054252200188107194376)) (node (lf 55528894275619) (lf 6913024035) (lf 3506557) (lf 55528894275619)) (node (lf 130304007577765) (lf 8389500973) (lf 130304007577765) (lf 130304007577765))) (node (node (lf 95118293082253) (lf 1126004372998078634) (lf 14093884496544902398014) (lf 95118293082253)) (node (lf 121506572230805) (lf 1712332) (lf 3342663) (lf 121506572230805)) (node (lf 125905692598437) (lf 1062975421309026468) (lf 1277980) (lf 125905692598437)) (node (lf 12819226791) (lf 8523735087) (lf 12819226791) (lf 12819226791))) (node (node (lf 1812111379) (lf 12953575599) (lf 3195139) (lf 1812111379)) (node (lf 14966579351) (lf 6376104027) (lf 3490145) (lf 14966579351)) (node (lf 15503515811) (lf 57731273498665) (lf 126455917625396) (lf 15503515811)) (node (lf 106114751783081) (lf 1007715) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 99516071190661) (lf 11806208975238511067168) (lf 3408153) (lf 99516071190661)) (node (lf 725166411895472272) (lf 139103053766813) (lf 3441009) (lf 725166411895472272)) (node (lf 32438747504683) (lf 15906726059) (lf 138553901154406) (lf 32438747504683)) (node (lf 1532083) (lf 2097368) (lf 1532083) (lf 1532083)))) (node (node (node (lf 7231862348606289805445) (lf 12752142486) (lf 208915598884956) (lf 7231862348606289805445)) (node (lf 972865490711134344) (lf 181426532859980) (lf 3522869) (lf 972865490711134344)) (node (lf 55528894308389) (lf 15772475619) (lf 3408255) (lf 55528894308389)) (node (lf 1062944631225090188) (lf 59930162339885) (lf 1062944631225090188) (lf 1062944631225090188))) (node (node (lf 148437157003280) (lf 1564735) (lf 140203773386943) (lf 148437157003280)) (node (lf 990879889489035404) (lf 14967054547) (lf 3195211) (lf 990879889489035404)) (node (lf 99517413499013) (lf 108203214782563847118798886) (lf 125355600674856) (lf 99517413499013)) (node (lf 1450033) (lf 131407344877742) (lf 1450033) (lf 1450033))) (node (node (lf 14161207443) (lf 140200686117023) (lf 3285391) (lf 14161207443)) (node (lf 35736342732825) (lf 14832853203) (lf 3391845) (lf 35736342732825)) (node (lf 89462576903014139050622984) (lf 7047258153) (lf 1572928) (lf 89462576903014139050622984)) (node (lf 106114751733905) (lf 13651140118577370775602) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 810731505810817156) (lf 106115624206496) (lf 3391773) (lf 810731505810817156)) (node (lf 864779649611399312) (lf 8523604059) (lf 3539313) (lf 864779649611399312)) (node (lf 102815948431523) (lf 16846250155) (lf 102815948431523) (lf 102815948431523)) (node (lf 12550824083) (lf 8389615723) (lf 12550824083) (lf 12550824083))))) (node (node (node (node (lf 1335443) (lf 1387137825643986964) (lf 8523833403) (lf 1335443)) (node (lf 1253527) (lf 1613893) (lf 3457321) (lf 1253527)) (node (lf 15235063971) (lf 193520355475544) (lf 3187075) (lf 15235063971)) (node (lf 1053937981860438178) (lf 7315742765) (lf 1053937981860438178) (lf 1053937981860438178))) (node (node (lf 92919001325701) (lf 31339638497305) (lf 140754468946140) (lf 92919001325701)) (node (lf 102815008792731) (lf 1679437) (lf 3408193) (lf 102815008792731)) (node (lf 99517145063587) (lf 59930162274341) (lf 105563317338136) (lf 99517145063587)) (node (lf 11879702699) (lf 139104127590573) (lf 11879702699) (lf 11879702699))) (node (node (lf 1187857) (lf 69823350956063) (lf 1148555359906676926) (lf 1187857)) (node (lf 10805829783) (lf 122060287918230) (lf 3490139) (lf 10805829783)) (node (lf 1368103) (lf 1071984270166999238) (lf 1409068) (lf 1368103)) (node (lf 4362477613) (lf 1657385143260479536) (lf 4362477613) (lf 4362477613))) (node (node (lf 29139004497941) (lf 17114325151) (lf 3482023) (lf 29139004497941)) (node (lf 4362346521) (lf 1810525) (lf 3359079) (lf 4362346521)) (node (lf 128104984289447) (lf 15638257833) (lf 1867876) (lf 128104984289447)) (node (lf 3959857203) (lf 1728691) (lf 3959857203) (lf 3959857203)))) (node (node (node (lf 9463472261) (lf 99517749035156) (lf 16980598971) (lf 9463472261)) (node (lf 1253401) (lf 15302434948) (lf 3522861) (lf 1253401)) (node (lf 1351717) (lf 6913040483) (lf 3416479) (lf 1351717)) (node (lf 11068532859376786292772) (lf 7315693645) (lf 11068532859376786292772) (lf 11068532859376786292772))) (node (node (lf 24740957921293) (lf 11585104751532957909034) (lf 69826975227967) (lf 24740957921293)) (node (lf 1286173) (lf 15906480325) (lf 3522881) (lf 1286173)) (node (lf 125906229436579) (lf 1062977070778040516) (lf 138548666662936) (lf 125906229436579)) (node (lf 11745452199) (lf 1957999) (lf 11745452199) (lf 11745452199))) (node (node (lf 11879456905) (lf 106115691405487) (lf 17249050817) (lf 11879456905)) (node (lf 12819095707) (lf 1777753) (lf 3408225) (lf 12819095707)) (node (lf 11745435815) (lf 1071983720075411622) (lf 105565196386356) (lf 11745435815)) (node (lf 91880723694654925561987088) (lf 1007735) (lf 91880723694654925561987088) (lf 91880723694654925561987088))) (node (node (lf 99516339626131) (lf 1441187619047669808) (lf 3211535) (lf 99516339626131)) (node (lf 106113677893785) (lf 8389369885) (lf 3309935) (lf 106113677893785)) (node (lf 1044931881915957384) (lf 7315742763) (lf 126459138850916) (lf 1044931881915957384)) (node (lf 12550840499) (lf 17248887001) (lf 12550840499) (lf 12550840499)))) (node (node (node (lf 11074183301) (lf 12013854871) (lf 2072701) (lf 11074183301)) (node (lf 88520954929289) (lf 1477237858288320580) (lf 3424565) (lf 88520954929289)) (node (lf 29140078370853) (lf 15504023779) (lf 3539325) (lf 29140078370853)) (node (lf 792728653582860428) (lf 7315497005) (lf 792728653582860428) (lf 792728653582860428))) (node (node (lf 112711552868493) (lf 1126004372998078618) (lf 141304358887647) (lf 112711552868493)) (node (lf 990879889489084564) (lf 185823505571858) (lf 3408201) (lf 990879889489084564)) (node (lf 99517145063557) (lf 1062977070777794724) (lf 98967321215016) (lf 99517145063557)) (node (lf 16040452263) (lf 13503584176538450182190) (lf 16040452263) (lf 16040452263))) (node (node (lf 10134659219) (lf 12953575583) (lf 3227907) (lf 10134659219)) (node (lf 14966841503) (lf 6241869851) (lf 3514795) (lf 14966841503)) (node (lf 15503581351) (lf 860263) (lf 138550545711156) (lf 15503581351)) (node (lf 106114751766697) (lf 1007667) (lf 106114751766697) (lf 106114751766697))) (node (node (lf 99516339626117) (lf 1441187618644951072) (lf 3424537) (lf 99516339626117)) (node (lf 864779649745649816) (lf 139103053652125) (lf 3457393) (lf 864779649745649816)) (node (lf 58827831877675) (lf 16040943843) (lf 139653412798566) (lf 58827831877675)) (node (lf 1466531) (lf 1900760) (lf 1466531) (lf 1466531)))) (node (node (node (lf 1122313) (lf 11946737814) (lf 1711436586065690716) (lf 1122313)) (node (lf 972865490711117960) (lf 1794253) (lf 3211577) (lf 972865490711117960)) (node (lf 55528894341157) (lf 15504007331) (lf 3473791) (lf 55528894341157)) (node (lf 1062946280693858444) (lf 139104127639781) (lf 1062946280693858444) (lf 1062946280693858444))) (node (node (lf 1302673) (lf 35738356244527) (lf 1153061709118554334) (lf 1302673)) (node (lf 4228128799) (lf 14564352199) (lf 3244363) (lf 4228128799)) (node (lf 125906229502117) (lf 131407277777123) (lf 126455112319016) (lf 125906229502117)) (node (lf 3288719401) (lf 139654017663150) (lf 3288719401) (lf 3288719401))) (node (node (lf 7748434236364146507923) (lf 12819325103) (lf 3293443) (lf 7748434236364146507923)) (node (lf 2214830105) (lf 16846135515) (lf 3424613) (lf 2214830105)) (node (lf 89464347826477860678565896) (lf 7047258153) (lf 125357211287616) (lf 89464347826477860678565896)) (node (lf 797232803100295312) (lf 2056419) (lf 797232803100295312) (lf 797232803100295312))) (node (node (lf 810733705035423876) (lf 140750441922736) (lf 3522845) (lf 810733705035423876)) (node (lf 1335331) (lf 8523603999) (lf 3359091) (lf 1335331)) (node (lf 129205167038635) (lf 9224444023324234498218) (lf 129205167038635) (lf 129205167038635)) (node (lf 1482805) (lf 8389615707) (lf 1482805) (lf 1482805))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12422bdc1c704dd 0x1252248c46d0a0e 0x100420d457d8a1e 0x160623284968aff) (w 0xa7422b8503097d 0x11a425745838002 0x161627c84e0895f 0x162619485878932)) (q (w 0x115e000845908ad 0xc8a22cc5050951 0x1c0a24323820e 0xb4c1fa458b8006) (w 0x163e045821e8b1b 0x240ac8057043d 0x139e28d84e68b23 0x129c2c9c50f0a19))) (q (q (w 0x66c08281888b2b 0x79c1024597833e 0x166e2c085108b33 0x11ca2cec11f0405) (w 0x118e25a803d08c6 0xf72239c035033d 0x143c23a43dd89fe 0x11a424e4495892a)) (q (w 0x12d628d84a4893b 0xefa27fc3810849 0xd2c1a6831d0372 0x167e0f681510436) (w 0x8722d0c0dd04ed 0x146c28c45a383da 0x169e1b483308b4b 0x8722d4c0870591)))) (q (q (q (w 0x16b60fa85ab810e 0x10cc25ac4b50a31 0x16be2d284f08a33 0x133a2d8c59309e5) (w 0x13522d9c50d0a1e 0x16d625684d589ae 0xfca2dbc59504ed 0x102421245b986c6)) (q (w 0x11bc28484bc8b77 0x2b22dec03d053a 0xab421545bf81a2 0x82a2e0c3a5066a) (w 0x12d413945c383da 0xfc61b183f08b8b 0x155a28cc51904dd 0x137a2e3c54f089e))) (q (q (w 0x15f425344df8a0a 0x172e1d384248b93 0x17360f9806d0419 0x82a246c50f0919) (w 0x94c11b45cf83e2 0x174e093820a8ba3 0x13cc2eac50f09b9 0x17660ea80448baf)) (q (w 0x126223fc46908fd 0x53c0b745db88ce 0x32402245dd83aa 0x8822f0c1ab0bbf) (w 0x1122f1c14f04aa 0x96422045e584a2 0x17a627c85128bcf 0x8222f5c4010839))))) (q (q (q (q (w 0x11f22f6c2770b92 0x4ac105447d8a1e 0x17c61d383308bdf 0x1122f9c5c904ed) (w 0x93410e41b18362 0x96c12e80448beb 0x17e6131821c8bef 0x6c22fdc1d10089)) (q (w 0x8dc11d81b18192 0x17922ffc0c50bfb 0x5f411d45e5849e 0x180e22484268c03) (w 0xa72302c25f0469 0x112c2dd44bd897a 0x18261d983c28c0f 0x8da302c17b0c09))) (q (q (w 0x114305c0a704c2 0xf5c20e460d8c0a 0x6dc0d6816e8c1f 0xf4c1eb84348c23) (w 0x34417183048c27 0x3dc01f80fc8c2b 0x3f6282851081ef 0x79c103859b0835)) (q (w 0x18661fd841a8c2f 0xca230dc1cd0799 0x79c101461d861e 0x1440d680448c3f) (w 0x188e1bc83e88c43 0x9c2312c10f0405 0x214022462781b2 0x18ae02880448c53)))) (q (q (q (w 0x7bc105462d8196 0x3cc0ee82828c5f 0x16417080ac8c63 0x7d4126823685c3) (w 0x39c2db841a8c67 0xf5c1e985188b6f 0xca41ea841a8a33 0x137626e850d0c6b)) (q (w 0xa62286c087043d 0x54146463786c2 0x5b41988333055e 0x5fc0ce46398276) (w 0xfc616983f08c77 0x18f621083d50651 0x1194233851109c2 0x11da232c4970932))) (q (q (w 0x244136863f88b2 0x87c10d8081047a 0xa7422e84c084db 0x13060a5821a88bb) (w 0x10aa04bc09702d1 0x8404a4641889e 0xfca322c0df0c87 0xb4c1fb464786d2)) (q (w 0x121c27c84788c93 0x12fc14e464b812a 0x193622c84b8897f 0x193e073829b04ea) (w 0x9d422cc4590909 0x1414242465182be 0x116622c815e890b 0x164410f81b50439)))))) (q (q (q (q (q (w 0x16461f0800700ae 0x86a329c44f07e5 0x119c243465582a2 0x195e24a809488cf) (w 0x1592237c46f0079 0x10242b64659844a 0x11a6234847a8cb7 0x106a23bc50508ed)) (q (w 0xb44322447b871a 0x1976168830c8c8b 0xc32270c5e909c1 0x124401e45e981be) (w 0x74c02241cf839e 0x16c41e6449183b6 0x121a330c41b0cbf 0x89410444878bb6))) (q (q (w 0x198e27083288bb7 0x19961eb83db0842 0x177a319c4130c65 0x177e10f821d036a) (w 0x125604a84950409 0x9da26ec50f09b9 0x57a287c0930c7e 0x842333c11d06ba)) (q (w 0x130c14e466983de 0x130e177841c853b 0xc12335c1d704fd 0x19b616482cb0572) (w 0x5441a484390435 0x141c22980008cdf 0x19c61fd843488a7 0x432339c1e7040d)))) (q (q (q (w 0x5f40cb467582fa 0xdec0c34677824a 0x125c07e841c86f7 0x125e030820481fb) (w 0x19e613282670089 0xde410d81510779 0xde6222844307c2 0x112222c1dd0bb1)) (q (w 0x88233dc25704aa 0x3f233ec23d0102 0x53c10d40fd87f6 0x1a0604380988cff) (w 0x8ce11c83e10465 0x14aa11cc3fb0839 0x8d2341c525023a 0x1a160fa841302fe))) (q (q (w 0x66a343c0870595 0x110a159c2b10566 0x110a344c2df05b6 0x23410e468b87c2) (w 0x1a3e20982348d1b 0xf72348c17d0469 0x22c10e43dd8a36 0x1a561ed83288d27)) (q (w 0x12822f0c0510bc1 0x115400044a18a36 0x7a408d845688ab 0x1044223469783d6) (w 0x2d605a82e0888f 0x17ba0d9c1b306f5 0x98c22342e183e2 0x111e0fa860486f7))))) (q (q (q (q (w 0x8722f7c3a30c75 0x7d4306460583ea 0x118623080008c1b 0x222dc45b0001) (w 0x11c401e400188be 0xf6236803c88bf 0xb6215bc4c5056d 0x13ac1b842d9898e)) (q (w 0xfb628083ec86e3 0x13da1b8c51b06e1 0x135c16c446d89f2 0x11c628284b885b3) (w 0x1222247c4b1091d 0x141c01e44898962 0x11562848454807b 0xfb2258c5090979))) (q (q (w 0x13b422d43ed8a06 0x6265800088b7 0x185a230c4a308c1 0xe6409144a38802) (w 0x114c22b8481097e 0x114e0bf82a48247 0x8ca240c1fb0475 0x12e62f28045014e)) (q (w 0xadc230831307b9 0x12f617e829d08ba 0x13160e981db0971 0x8d2263c4110ba1) (w 0x7d413184cb8822 0x29c130823289af 0x7a40f5845684c3 0x7f40fd800883d3)))) (q (q (q (w 0xb9620a82e483d7 0x13ae0be868f0549 0x9f424880850c09 0x7642fd44ed849a) (w 0x7041c285bc89ef 0x140601a819689f3 0xa32281c63f0129 0xc5c1998331055e)) (q (w 0xf32283c3630a0b 0x118c1494509838e 0xf3424284f488c7 0x8f417d84428a37) (w 0x10341d582a48ba3 0x17ee213842b0816 0x185e01082d10c6d 0x9ba31dc0210c6d))) (q (q (w 0xe041e6463f8386 0x7cc037820c8d33 0x7241b0864e8d37 0xd840af464f8042) (w 0xbfc2de469d8042 0xecc219469f85fa 0x11b41e546a187d6 0x1a961da845e8d47)) (q (w 0x17c618b83630be1 0x90c13784b50d41 0x6dc1df44b5880e 0x82a353c3470696) (w 0x8a413746a9827e 0x1ab620386a08d57 0x1abe18b83630661 0x9da358c5d70789))))))) (q (q (q (q (q (q (w 0x46419446b381ce 0x8a40e486b28d6b 0xc3c1aa83288d6f 0x89c325866686ab) (w 0x914123845e8c97 0x1ae608b85ec8ccf 0x166235dc5c904e1 0x90c35d45f38be6)) (q (w 0x119c34e46bb8b32 0x15f410444678932 0x95c24846bd8906 0x159a12bc2850502) (w 0xebc22045f18be2 0x172410146bf847a 0x102c1cf84288d83 0x1b162d783c48d87))) (q (q (w 0x10d201bc0370b2d 0xc44194424b8496 0x16403e46c78706 0xecc1f584308d93) (w 0x1b361b083cc8d97 0x84a367c2430d59 0xed421946d1827a 0x92a124c4070492)) (q (w 0x10a2125c40705fe 0x90413846d3874e 0x7b410640db81b6 0x1b5e07182708dab) (w 0x22070c0e10619 0x1b6e03786d980ee 0x86a36ec0e704e1 0xe4c20c46df8206)))) (q (q (q (w 0x9f434684908dc3 0x12fc18984568dc7 0xa140ed85f68dcb 0x19ec14045f78502) (w 0x96422682808dcf 0x1bae22683f28dd3 0x83a2d0c1c90b41 0x16441f446ed83da)) (q (w 0x1b540a1832d00f2 0xcb60f683630b86 0x1bbe1ca81c50cc1 0x170a378c59b0bd5) (w 0x43c0ae46f3827e 0x18410f86ed028e 0x7b404980950102 0x106c2cd820282bb))) (q (q (w 0xf0a37ac38d023a 0x106a2d8c41b0b62 0x1b6a37bc5850a26 0x7b410685c30256) (w 0x1bee23b84d08df3 0x1bf621885af0785 0x86c10e81570c51 0xce41b541578cf6)) (q (w 0x17d60fa85f48c53 0x1e237fc1ed0435 0x4c42e14701802e 0x1c16098862e8e07) (w 0x1c1e0fe80a9046d 0x140a348c1fb0d21 0x1a42f682770016 0x140e2ca841a8017))))) (q (q (q (q (w 0xf34384c46d0955 0x116413b470b84e6 0x8a40e4869c88b3 0x193e168864e8e1b) (w 0x22387c44907e9 0x242388c137024e 0x10241f4471381be 0x5b4027802a8e2b)) (q (w 0x71434e471782d6 0x3c40ee82848e33 0x3ac2ec827e8e37 0x176638d86e70cf6) (w 0x1ee03d800300fd 0xf2a03fc5c90409 0xbec21f45c986c2 0xc2c2da82748dcf))) (q (q (w 0x1c761b383f28b6b 0xd5200dc01b0519 0x19c3224355823a 0x1c7e20284308c8b) (w 0xa5a390c31d07d1 0x118e34f84630512 0xf2613a87090791 0xc601e846b0061)) (q (w 0x6e357801b065d 0x5aa01ec1310415 0x35c346432f8e22 0xb2c164866d07ce) (w 0x1fe03f86dc88d7 0xccc19883a50519 0xf7c198466d8636 0xa341d282ad0852)))) (q (q (q (w 0x1c8e248827e851b 0xb1a345c68b0439 0x16cc18347258876 0x10ec10e47278832) (w 0x21c2d482cb07ce 0x16ce2d984228e53 0x1cae1c6835b0cc1 0x9a2396c3b30b61)) (q (w 0xd32397c4390372 0xd5c304434d86ce 0xda409a816a8e63 0x1cd600f816e8e67) (w 0x24a39bc49d0405 0x12bc23482710cfa 0x1ce62d286708cfb 0x1a5e10486970409))) (q (q (w 0x1cee1da83b10b79 0x16f439ec3fd0835 0x1cf239fc1c109f2 0x3bc340473d870a) (w 0x1d06161821c8d03 0x1c8a32fc65f0845 0x1d0e07880eb0cf6 0x1a2e06380cb0d15)) (q (w 0x18761c6811d0c39 0x8123a2c6950405 0x11543a3c1e900c6 0x7a23a4c46f08be) (w 0x176e2ed820300d2 0x12fa3a5c36307ed 0x107420d82ab05d2 0xba41ff841c8e9b)))))) (q (q (q (q (q (w 0x1d461b483f68e9f 0x120a3a9c5a50d41 0xecc36244838b26 0x11b423c46c58d42) (w 0x13e61c984f888f3 0x1b123aac4e10c31 0xe2c20d475786a6 0x6f40b7438b87fa)) (q (w 0x9fc34586208eb3 0x1123adc2590502 0xcaa3aec0f101d6 0x21404e475f823a) (w 0x1d8e17e83068ec3 0x19ec02280850441 0xcf23b2c1dd03aa 0xc4437247678766))) (q (q (w 0xadc20183dc8dcb 0xe2420d42b7897e 0x96413f438987fa 0xff609785ce87bb) (w 0x25601082d10129 0x9ba201c0c50c55 0xfda2e7c1c90446 0x10e42cf462b86ce)) (q (w 0x87c10d82c5069a 0xfdc38e815103da 0x94022476986ce 0x86c00480d30372) (w 0xd2c1f2831f043e 0x1dae0a88367069a 0x154411280670409 0x9cc253857d0a52)))) (q (q (q (w 0x6f429a855d01c6 0x4c012816b0cf6 0x7940fb823d0012 0x1dac162821f0442) (w 0xfdc169876902a2 0x4a400441e586ce 0xf9410f42738276 0xd9c1a68349058a)) (q (w 0x10e41df434d82a2 0xc761f2831d0436 0x1cbc099803f03c1 0x7dc0fa82790012) (w 0xd2c162821f0442 0x5bc3088151063a 0x1c740a881e502da 0x7961b383f7069a))) (q (q (w 0x7942c7c1f90b1d 0x188c1df41e582a2 0x10e410f805d063a 0x1760fc821b0372) (w 0x130a21cc22504e1 0x19c29444c387f6 0x5ac027816c8c47 0x88c1138526809f)) (q (w 0x14e4112852482db 0xd0c14a476982da 0x264008809c8edb 0xb6016809c8023) (w 0x1dbe0fb8155043d 0x1dc607382290129 0x2c420f80a509f1 0x22410e441f839a))))) (q (q (q (q (w 0xc3c1a9833c8113 0x1dce28584e709f3 0x1123bac0f50505 0x2260fc867b0112) (w 0x15623bbc2250ac5 0xd4c19446598cb2 0x1de61c6830f861e 0x15723bdc44907e5)) (q (w 0x113c2b5477d844a 0x6ec3ae477f8aba 0x1d7413e478184fa 0xe343aa87788f07) (w 0x157c0e385488f0b 0x15740e385468a93 0x1e2600f81708f0f 0x8da3c5c1370425))) (q (q (w 0x151a3c6c40f03de 0x1dc3c5478f8df2 0x7c60f885d28f17 0x174e1fd838d0ead) (w 0x86c273814709f1 0x174c1e2823d09e2 0xfac1d9838d06a6 0x33431981868eaf)) (q (w 0x75c0ee80450972 0x86c0a7814b0f06 0x3360fa824d043a 0x86c10f80d30e5d) (w 0x1542069c1510692 0x9e40b743498efa 0x54410f4633842a 0x1574329856a8e5f)))) (q (q (q (w 0x13060fb84c08efb 0x764012813302e1 0x1e4622683488f07 0xb041de837707d1) (w 0xdec10d821d029e 0xdde208826303ea 0x5be0b5801302dd 0xdee1c686f70ef1)) (q (w 0x9960a782650435 0x13e0b5804f03c1 0xaec2d1843b0599 0x54414a80090116) (w 0x220f0c137024e 0x78421dc21f0116 0x7b42e18127026e 0x16ce2d9830c83c3))) (q (q (w 0x1e4237bc0df05de 0x1bdc29a41e183c2 0x1bda3c8c38d05a2 0x8f426046f785a2) (w 0x1dde3bb85568f27 0x16ca0f0c1e10a51 0x81a2d9c2ef01c6 0x3541104795823e)) (q (w 0x59e0ee8167008a 0x9641f9837907ba 0x10c0ea877487bb 0x10e12c83dd0082) (w 0x9941f082c30885 0xa0a1eec2590bc6 0xfcc021875d02ce 0x9641fa83dd06f2)))))))) (q (q (q (q (q (q (q (w 0x39c385404383c2 0x49c09b843a82cf 0x59a093c1ed02c6 0x49c2e141378722) (w 0x7841f985290eee 0x58c2e141278086 0x7b41f982c3043e 0xdcc212416387ea)) (q (w 0x58c21f8379877a 0x14a41a481ed04ca 0x58e20481e10e3a 0x110c21f81b906f1) (w 0x58c09343798812 0x96c3ae41278086 0x11020b1c28504fe 0x1d021eec41104c6))) (q (q (w 0xdde1bb826303ea 0x1e4439586f90f0d 0xddc2ad84010692 0x7841fa871d0a52) (w 0x191c2b38043024e 0xa2c2c1404383c2 0xe243a641278512 0xa2e05480ba83c3)) (q (w 0xb321a6c34d07ed 0x9a21bbc2bb0116 0x7543ae443b819e 0x156a385c27f0502) (w 0x940b847418d5a 0x113c2ec477583ba 0x47c1c8830e8bb3 0x1e6617b842a8f2f)))) (q (q (q (w 0x156a3cdc2270aa1 0x103c214479d83ea 0x53c12f821a8f3f 0x9cc282425f83ea) (w 0xd34323863900ba 0x112282c569062e 0x1ea3d0c67b0d1a 0xc1402f82db0172)) (q (w 0x12404583770c2a 0x1dd40b88009009a 0x77401f83e507c6 0x1ee0a885688093) (w 0xac2ee41dd8a0a 0xd440ee43778082 0xdcc00d41dd86ae 0xc5c1a386a70542))) (q (q (w 0x1e6c0ee853a8037 0x16c20eec35b0ace 0xecc1fd83e3871a 0x1e5c2eb86088a0b) (w 0x9433d47a38722 0x7dc004855d0c66 0x18ce162821f0442 0xd2c3b586110639)) (q (w 0xd341fb805d0c66 0x8941b381510e3a 0x5aa02ec5690aa2 0x53c0ea83770026) (w 0x9e40b540138bba 0x1bf218ec4c10252 0xcc4166838105f6 0x1e841f283e7042e))))) (q (q (q (q (w 0xcc209dc13b0eea 0x151c04481350092 0x16c41c083950012 0x52c0a7808f0276) (w 0xda41fd8151052a 0x10b420b864708a2 0x77402e83b307d6 0x17428285668093)) (q (w 0x1412024c04903ba 0x15a42b3808986ae 0x7762fd85468277 0xc34173856b0efe) (w 0x15ac2ec853486ef 0x13541bb80df0a0b 0xecc3d184f909d2 0xd6c11282d107d6))) (q (q (w 0x1240a385510692 0x191a274c56700ba 0x154411284e90efe 0x18e400440498092) (w 0x9e40b744e986d2 0x13a41f280090436 0xd243238369063a 0x1d02024c0490b1e)) (q (w 0x133411e824d0b4a 0x37c2a383770cd6 0x4ec3bf85050f46 0xce411282d10ace) (w 0x1544024834906ae 0x394231404980ba 0xf0c18683b1076a 0xbfc238846d09aa)))) (q (q (q (w 0x1c9c28885130a2a 0xb441fd838d0832 0xe7c212405d86b6 0x12429d413b8816) (w 0x7d410d40498f36 0xdc426d416f849a 0x8ec0828186863b 0x8a42d04371849e)) (q (w 0x7c43c5800886ef 0xe8c21243b18d36 0x5fe0bf823a88c7 0x562243c4870405) (w 0xfc2ff44e98212 0xe001859089f3 0x13aa133c2670d15 0x11342fb44eb83f6))) (q (q (w 0x1646002866c8a0b 0x2a2d0c3590c39 0xa34147400b844a 0x1fe112807e851b) (w 0x1cfa147c3690659 0xd9c1a6432d839a 0x1776114864e869b 0x19d220fc401083d)) (q (w 0x17de0fd831f024a 0x17fe08d811108ad 0xe642dec2e90b79 0xfec1c48619083a) (w 0x184617584228713 0x187636e87390949 0x8da319c3750d1d 0x1082327c4150156)))))) (q (q (q (q (q (w 0x19b620086730b36 0xb32240c4130901 0xecc35842cd852a 0x132e12984ca8ceb) (w 0x6fe0e581bf0d3d 0x2ac20a81eb0c01 0x18060f7820c83d7 0x15f42c9860f0409)) (q (w 0x1a2e1e7841a8c1f 0x1a3e21282b1084d 0x17b237ec4490812 0x12e22f6c06701ba) (w 0x40c08481530a02 0x12e61c6832a82a7 0x1c9e29e83530a7d 0x1c9c1ae83590add))) (q (q (w 0x1ce61d482a48e4f 0x1cfe1d583a30549 0xd415284130c19 0x183600281eb0076) (w 0x1a8239cc3a10e71 0x17542d0857307f6 0x173c25284a70b4a 0x4b439c819c8e83)) (q (w 0x150c2e9853e8ed7 0x1e1429f47758a7a 0x1e2e29e85410a86 0x7242ea87790abd) (w 0xfec35086c50a3a 0x15943a085588a3b 0x43c194451d8a3a 0x1e6e0cd81970702)))) (q (q (q (w 0x17da33bc4f70ced 0x137425345f7829a 0x12aa3d2c35d0b9e 0xd7435586a38d46) (w 0x14342b3853b0a52 0xbdc152837f075e 0x40c00281eb0ed6 0x8d411e81bd020e)) (q (w 0x103c0ce812503f6 0x10a40be860d0336 0x66c262855d081e 0x4962b5817d0c1a) (w 0xf020d6c1ad077d 0x19d41aa43bf89ae 0x1cfc2b5435586ba 0x49600281eb024a))) (q (q (w 0x14441ed84df0651 0x1a441fc841b0dea 0x5b42ae87a5047a 0xd741c681fb0a1a) (w 0x66c2628551021e 0x5f4306812b024a 0xf6c26f879a8e7f 0xfe420d86f50a22)) (q (w 0x5f43d2823d0d22 0x5b42ae879b86ba 0x7ec0b785510a1a 0xce402e416d8702) (w 0x25423c83c280bb 0xc440bc831c88f3 0x115c14e848b0d8e 0x11e4034806308c2))))) (q (q (q (q (w 0x89c1ae805d05d2 0x14a42a8856d0ace 0x43c0cd83810316 0xfe4153853b032e) (w 0x6ec34884eb075e 0x3bc3ae81a1049e 0x49411680ff01b2 0x1dac0a981fb0996)) (q (w 0x17dc30681970256 0x140f5817d098a 0x1f415980bc80bb 0x17412684ed09d6) (w 0x1c26281970256 0x18340be800503d6 0x154c0b6853680bb 0x434095810f0bee))) (q (q (w 0x66c0fd831f02aa 0x1e6c2b340ff82fa 0x143429d87690aba 0x43408785f701fe) (w 0xe040fd831f02aa 0x18343b5817d0336 0x174092800503d6 0x1cfc2b340ff82fa)) (q (w 0x18343b585f70a76 0x4340ca800503d6 0x3fc0fd831f02aa 0x144431a40ff82fa) (w 0x54e24c85810b0a 0x65c08681a903c5 0x15bc3d2855482db 0x68626b851c82f3)))) (q (q (q (w 0x8f4087812b02f2 0x494135838109d6 0x19dc3b580ff0e4e 0x7ac1528481014e) (w 0x6ee306817d000a 0x5e6135851d02f1 0x78e2b7811d0aa9 0x1d042a985d30ab1)) (q (w 0x170c0bc81e383c6 0x3fc39381bb09ae 0x13ac11e876b0392 0x5f424080a70cee) (w 0x7ac15283810c1a 0x1dd20ddc125000a 0x5f40cb81bd09ae 0x135c3c5422d847a))) (q (q (w 0x105c0be822d021e 0x1dac09281bb01fe 0x1204053867709d6 0x7ac152860d02fa) (w 0x1d4c26d41bb800a 0x7ac12684ea845b 0x6842b0424f800a 0x18343b5824f01fe)) (q (w 0x13ac11e812502fa 0x6ec1c0800503d6 0x157c08e854e8343 0x93e0878197098a) (w 0x1c9c1ae805d0abd 0x7ac0be860d0ed6 0x93c0d042a7800a 0x19dc0dd82a70ed6))))))) (q (q (q (q (q (q (w 0x7ac1528481014e 0x686306817d000a 0x5542b287570ac1 0x4942af81fb09ae) (w 0x65c0de81bb0ed6 0x684095810d0c1a 0x140f582a50642 0x65c26281fb02fa)) (q (w 0x18340be81a10256 0xfec1168778821b 0x65c2a1853f021e 0x14e426284cb00ba) (w 0x7ec0dd810d0a7a 0x13ac11e81250ed6 0xa9424080a70cee 0x18340be800503d6))) (q (q (w 0x6ac07f83be80bb 0x104c02e819b06fe 0x183415284eb0642 0x17600281eb02fa) (w 0x1d040bc838d0add 0xd52053c15b0e4e 0x6f43ba410d871a 0x65c08187808343)) (q (w 0x6ae0be860d098a 0x6aa0ddc51d0ac1 0x5e40dd41ab849a 0x5e639384170f16) (w 0x6f40d081e3049d 0x154a0d0c10f032e 0x1592053c38d014e 0x29c2af85610ba6)))) (q (q (q (w 0x5e41c0819b037a 0xb8420b81a10f16 0x7ac3b583bb0356 0x1741508125000a) (w 0x5f4130867709ae 0x1b7c0cb40a78c1a 0x1834053823d03f6 0x4342a7417982fa)) (q (w 0x4362af85610aca 0x15641c68675061d 0x6a410d41a18aaa 0x6842a941bb8806) (w 0x78e1c685668343 0x8242c085110836 0x8f40dd80bd00c2 0x68411181bd0342))) (q (q (w 0x1c9c20b878b021a 0x16b403e410d837a 0x5b41588051017a 0x7ec003810f033a) (w 0x29c11e869107be 0x5e415083bb0356 0x135c130867700ba 0x1f60be80050c1a)) (q (w 0x43415886df0339 0x1dac33b81fb00fa 0xfe4119800503d6 0x5e4053823d0d22) (w 0x98415083bb0356 0x5f426b860d00ba 0x1607f82e1024a 0xfa202ec4510e39))))) (q (q (q (q (w 0x15ac20783f7057e 0x5341b3834b03f6 0x4a42d3407d863e 0x29e1c083910ae2) (w 0x3fe38d85e50e15 0x4360948369009d 0x4963cb83530d61 0x15c40a6c4510c8d)) (q (w 0x29c2bc83b3024a 0x86c1318563038e 0x152c0fd826b0296 0x15d40f88557000a) (w 0x3342b140a780fa 0xecc09240a7814e 0xe440e382630af2 0x3341268562819b))) (q (q (w 0xc6c0858571046a 0x15d40fd80a707be 0x155c002854b00fa 0xe4409240a783e2) (w 0x19640438530819b 0x1394257826b04de 0x15642a681c70f2e 0x87c10d823d04c6)) (q (w 0x42e0a581f103f6 0x10941d6818509ad 0x42c2bb84490dfa 0xc94053840f00fa) (w 0x10fc15e83f48217 0xa94190837307d2 0x1bf4212842705ea 0x49620781fb0892)))) (q (q (q (w 0x15cc09483690b21 0x29c002810b024a 0x60408683ac8217 0xbd411d84290212) (w 0x103c0fd82a50156 0x3342a34109800a 0x15a41d987870aa2 0x51c28640cd84d6)) (q (w 0x59c1ea852b067a 0x13c427387930d8a 0xecc1f58357078a 0x9ac06685490ade) (w 0xe041d281f103f6 0x1420782f70852 0x15240b3852a82db 0xb0406683f706a2))) (q (q (w 0x9ac0a5821f0a1a 0x140f88381073e 0x8d411e832107d2 0x9ac0b68109030a) (w 0xf02066c1fb081e 0x6141bf82350372 0x10a417b81090642 0x9ac20781fb019a)) (q (w 0x29c03e810b085a 0x3fe22780fe819b 0x157c084c3530f45 0x15840a5825f021a) (w 0x3fc2a780050a8a 0x4942b2410b83e2 0x29c06680ff0216 0x161c30f407d80fa)))))) (q (q (q (q (q (w 0x70c08b818e814f 0x170c38086d4819b 0x42e0e186b281ff 0x332086c1170411) (w 0x18c2ff4125872e 0x1cc10941678e9a 0x5e603a821282db 0x19820c0c35d0ddd)) (q (w 0xbbc21141858802 0x90c2e286ac833b 0x6ae1b882368343 0x18420ddc3950835) (w 0x8f431341eb8726 0x93e1fd872c845b 0x1182130c2d30ea1 0x9da153c06300d2))) (q (q (w 0x1a7a074c0e9039a 0x7340e08383071e 0xace35182748563 0x1d6215ec1f5043d) (w 0x8f40498275003e 0x12bc10f821b0102 0x90c138409388d2 0x151c369856684eb)) (q (w 0xf3c1e986f4857f 0xf4c3608276861f 0x39c11381c90637 0x15ac1d38546863b) (w 0x159c08b810f0d5e 0xfac2b4831d023a 0xc863578568863f 0x16dc1c083258ace)))) (q (q (q (w 0x43c08e81c9063e 0x89c1f583cf063a 0xf4c243815e863b 0xe441ae86b482bf) (w 0xcf61ae8328863f 0x17d218fc3d1063d 0xe04357434b8102 0x164c1018619021e)) (q (w 0x18ec25d84b7093a 0xd8c00d877d0522 0xb4418e822707a6 0xf4c39b4355885a) (w 0x1d8a1b8c11d044e 0x12cc2fd84b105ce 0x1b1c14982890a8e 0x139431b829b063e))) (q (q (w 0x1dfc1b884bb09b2 0x159c08e830f0ad6 0x841b082d106aa 0x15a418e822707d6) (w 0x9ec10e429387d6 0x3f607e82028537 0x15a4149862b0a75 0xa4c29d431d87d6)) (q (w 0x9cc31c87168527 0x9d43ce4273862e 0xf0a049c4af0126 0x13f418583cb0562) (w 0x159c1ad809309b2 0x163c07383af04e6 0x7fc1a4855d069a 0xd9c0a882cf011e))))) (q (q (q (q (w 0xc7414983670ca6 0x159c1ad83e28127 0xd342c783af04e6 0x5441b383cf0ad6) (w 0x15a41498093011e 0xd94139409387d6 0xa4e34282a484e7 0xc7608e838d0651)) (q (w 0x81218fc5890405 0x129c2be859302ce 0x16dc359831b070a 0xf4c073856b0392) (w 0x9ba0b3c53b079e 0x11b425483cb0d7e 0x159a137c4990b02 0x724010815f023a))) (q (q (w 0x151c20485ca82bf 0xc6c08b83558ad6 0x1aca18dc0e70392 0xd840af4371838e) (w 0x15b4224856a82bf 0xe0e049856c86ff 0x11342b1877702cd 0xe3e0ff83830892)) (q (w 0x11343b4841702cd 0x1574047838f0706 0xdfa1c7c383089a 0x6f435940938126) (w 0x160400f84a902e2 0x39c1e98205092a 0x1d24061830a873f 0x12bc24e84d50872)))) (q (q (q (w 0x7340e085170a2a 0x1cac3458121022a 0x22061c38d06f6 0x18e4090c1f703f2) (w 0x7060a883170cde 0x145c0de87350cf9 0x159c1c6868b0b6e 0xd9c0a882cf0382)) (q (w 0x23c02183cf0c56 0x1e2414c41c181ce 0x1e1c19d8471026a 0x16dc2d88511037a) (w 0xd5c16883cf0d16 0xa5c19d83ca8533 0x12a4255847108da 0xcee1ab82d10d66))) (q (q (w 0x5c400a84730055 0xa1c29a833b037a 0x4d41cf833700ce 0xa641c083950a8e) (w 0xb442b4844d06d2 0xe0c02180930382 0x159a00ac38f011e 0x15a416880150186)) (q (w 0x24c1e780e70382 0x23c1c783830086 0x561c1844d0aba 0x16e4112815f0a75) (w 0xae00a83f306ce 0x105c29d82250635 0x541c1822502ce 0xac00a83f306d6))))))))) (q (q (q (q (q (q (q (q (w 0xc2c2e884388127 0x126c2c084d50952 0xbd4152415f81ce 0x70621383a302cf) (w 0x14d42a384250dfa 0x80c2b38067023e 0x102400a83d3040a 0xfd4167840902be)) (q (w 0x541c18647044a 0x30c2b4415f8126 0x8941e7856b0ace 0x24c323815f01ce) (w 0x541fa82cf0056 0x24e3a182568057 0x1e82061c75b0bcd 0x30c1f0821b0352))) (q (q (w 0x964374827f00a2 0xac00a83830aba 0xae0a98202802b 0xc720afc1f50bf1) (w 0x1024061429987a2 0xfac29640c38896 0xa54235431b8a62 0xc6c169831d810e)) (q (w 0xe0e00a85288677 0xcec1c7c74b05a6 0x10bc2e7439f802a 0x160423684a90b92) (w 0x1a0c0e482030932 0x149429885270ed2 0x2ea1ddc01507a6 0x3e4038809b001e)))) (q (q (q (w 0xc1402082db0022 0xb1c30a80d704d2 0x88415e83e70242 0xfdc23583430a1a) (w 0xe7c1dd82d3010e 0xb4c1b583f6801f 0x541cf800f0636 0x1c6187852a801f)) (q (w 0x1aea07cc34308d5 0xd9c14a426981c6 0x21c235830f87ee 0xe7e1c182d30637) (w 0x26c2f0801702d1 0x3a013c0270022 0x1c4297400f873e 0x1c600a85250ed2))) (q (q (w 0x9ba1cfc1c90b91 0x1da434182030392 0x102400a83d30a4a 0x69405f85bc84df) (w 0x173c0748277083a 0x11b42548511073e 0x88c1e784990b02 0xfc429440e98392)) (q (w 0x18920d2c0150892 0xe141c986af01d2 0x7241b086610702 0x1da429783cf07a6) (w 0x69432480150a4a 0x166c0f040e9801e 0x14bc29586830406 0x541e783d30ed2))))) (q (q (q (q (w 0xfb4074877b0c92 0x3a6007842d0672 0x696224858d04dd 0x143411083e70e49) (w 0x21c16987290686 0x69403882d307ea 0x3c074835106c6 0xb4c38740718aba)) (q (w 0xfd414a872881d3 0xfd20d2c38305a6 0x6920f0c2d30e52 0x1a32038c00f00e2) (w 0x7820d2c0450cf2 0x1c41c182d3061e 0x4277400f801e 0xb4c2944001876e))) (q (q (w 0xa641c6875480e3 0x54298852b0a4a 0x48413d801084df 0x11ac3b6850d0442) (w 0x15ac137844d010e 0x113c1fb835106ce 0x1c4007838f089a 0x54226833b002a)) (q (w 0x1c41fa400f801e 0x3e007801500e3 0x5607980ed0089 0x106a137c4110e0d) (w 0x544110427b8cc6 0x22c07c858e8533 0xcee205872081f3 0x6a1a1c1c30d71)))) (q (q (q (w 0x103c212401b86c6 0xe3e01c80088707 0x13a21cfc2f5016d 0x7d411a821b035e) (w 0x26402685de835f 0x183a026c0870136 0x1dbc004409985de 0x1d4004409b810e)) (q (w 0x21c026876f00da 0x21c235404d83da 0x148c257822c80db 0xb1c20382fb086a) (w 0xaf411e83e70ab6 0x1db40088221043e 0x21c07c806d0136 0xb4c18e83f705a6))) (q (q (w 0x1b4111855080db 0xc72036c55d0a76 0x1b6169806d009a 0x26e1eb83d5063d) (w 0x15b4169831b00d9 0x3e6055839e80db 0x842116c1c90b69 0x1cc3004211827a)) (q (w 0x5042f782a480e7 0x1b4c17a82f70072 0x5fc15242bd881e 0x1b42054c1fd0152) (w 0x724159417f80ea 0x33c05642c78766 0x5e2067c2350476 0x7c42e680090e22)))))) (q (q (q (q (q (w 0xaf4146833682f3 0xa361b483a7026a 0xaf61ad83910a11 0x84a18dc3650665) (w 0x10d203ac0750286 0x66a18ec40505fa 0xbd415284530746 0xeac214431f85ee)) (q (w 0x1a9428c433785ee 0x129c2be820303d2 0xcc21b2c1c70af6 0x188c13443198632) (w 0xd9c0a8804e84d3 0xd9c0a8816a873f 0x8dc0558292876f 0xa4e207833703ea))) (q (q (w 0x12141ddc1170e19 0xd242a383710952 0xe5c1e443bf83fe 0x1a841ea8405056e) (w 0x115c22d85690766 0x80c0878113073e 0xade2d285470f0e 0x80430982ff06c9)) (q (w 0x16940738063056e 0xdc4253857d094a 0x8060ff83490a8e 0xade1eb86a10ad1) (w 0x804136807f02a2 0x16943c380e70016 0xd242a38371094a 0x11402382d103fe)))) (q (q (q (w 0x182c1df853b04be 0x103c036852903ea 0xd341dd853a8017 0xdc42b484a9090a) (w 0x10cc1d781ff0692 0x2c2ad8407096a 0xdc425285a50f0e 0x14a40ff83490a8e)) (q (w 0x60c152400b80da 0x1e7c02382f7008a 0x63403483810062 0x45c1a180cd024a) (w 0x129c24680af01ce 0x5cc0ff834906e2 0x1e7c173865c8063 0x1f412f81870c66))) (q (q (w 0x8d405580310a76 0x7d4207860b046e 0x90c12382450ab6 0x12b426a800b047a) (w 0x105c2a3878706e2 0x14a407381ff0692 0xd64163400b80da 0x17bc0b382be8063)) (q (w 0x103c0c5810f023a 0x10a41ad869880fb 0xc3414682e70ace 0x1fe20780e705a2) (w 0xbd418f80a9071d 0x3ea066c005081e 0x2ac07c80bb006a 0xd403e870c81f3))))) (q (q (q (q (w 0x7d4223860b008a 0x2c20783370a76 0xd2436e84a9090a 0x1f6036852903fe) (w 0xc04309849701f1 0x2ac15c82e505f6 0x33421483a3054a 0x103c19b807f037a)) (q (w 0x15f425285a50016 0x1354255846d094e 0x7fc1a486dd095a 0x1f603e806d0a52) (w 0x9d425484850e19 0x1fe07381ff0692 0x336087811d0be1 0x1694367856900fe))) (q (q (w 0x7fc1a48275094a 0xd3429d407f81ce 0x10cc2b483af00fe 0x9d425285a50d9e) (w 0xd2403e855b080e 0x1b429480e703fe 0xa4c2ad407d8016 0x2c03e823d0486)) (q (w 0x15a41d985188017 0x129c2be81e5040a 0xd0c29d85350dae 0x19c07385470f0e) (w 0x1f60ff83490a6a 0xc606680310ad1 0x16940f282b70409 0x1b5c253857d094a)))) (q (q (q (w 0x1f4018853b0a6a 0x1b5c253857d0412 0x19c07381ff0692 0x1b0c0c340318a6a) (w 0x2c412f84c105ce 0x14ec08f847d0ace 0xdc41a185ed094e 0x7fc1a485470f0e)) (q (w 0x28411a806701ce 0x1f620781f5046e 0x47405882e7057d 0x72425385ed08fa) (w 0xad203fc06706ee 0x940198053053e 0x2402280ad09ee 0x14ec10e808b011a))) (q (q (w 0x62c348844700fe 0x7d411b80a100fa 0xd242078031047a 0x3dc29480e703fe) (w 0x9a42ad40318a6a 0xd2400585350062 0x2e036852903fe 0xc61d987730c31)) (q (w 0xfec350838d0649 0x12fc2ed810f0702 0x186411c836d0556 0x16942be85930866) (w 0x187425284a705fa 0x1d32019c3fb0dba 0xe142be85930bb6 0x14e35985b7094e))))))) (q (q (q (q (q (q (w 0x159c2c085110711 0x14ec33386470bb6 0xfec02981c9039a 0x17fa029c245048e) (w 0x15f42c9874d0e8e 0x1acc2db84a7070a 0x15a203ec1c90236 0x1c740a3838d0062)) (q (w 0x14ec323821b0ace 0xfec228805300fa 0x90c2ad81f5047a 0x7fc1a4856b0066) (w 0x2e005806d0a52 0x1572018c3a50851 0x414004400b8016 0x1b5402c85c3002e))) (q (q (w 0x7bc20782350f1a 0xce11e82430ab6 0x14e02f81b50875 0x168a018c2f70061) (w 0x22c2c782bb00a6 0x83c0a1812f0012 0x12140ae405383da 0x18fc0e184a908ee)) (q (w 0x1f6098816c80bf 0x1fe05484130549 0x112050c7390661 0xc5c18d408d811a) (w 0x2c611285da8153 0x1b2066c1ef0d51 0x3de216826b07d6 0x3dc2b482d30099)))) (q (q (q (w 0x120c30c404d8a52 0x136026855081ef 0x3c216826b00d9 0x1c32026c529009a) (w 0x159c29d838d01ee 0x140c1bb406d8ad6 0xe342a386f90a6a 0x159c29d83fb0232)) (q (w 0x13403685510ad6 0x174044856880db 0x159c2b5842d04d6 0x9ac005405d80da) (w 0x17602e800f085a 0x72430b864d0d55 0x3de1c6861880db 0x2c42ff80630d2d))) (q (q (w 0x151c0e1850e8163 0xb4411480cd0102 0x14ec01085a301ce 0x151a07cc23d0aa2) (w 0xb4411480cd00be 0x154429d802101ce 0x184029405f81f2 0x9c425484770ee2)) (q (w 0x154429d80e70452 0x9ac02f855b0486 0x53402e804d085a 0x14e02e842d04d6) (w 0x14c005c00f0015 0x2c2029c42d04d6 0x195c104405d844a 0x9ac005855080bf))))) (q (q (q (q (w 0x14c01980b1885a 0x14e033805e8067 0xbfc17e861b0e75 0xacc144832708da) (w 0x17742558651045a 0x159c35580e705a2 0xd8401082290392 0x17e29d804d0066)) (q (w 0xa441d9801b0ad1 0xd8403680e70566 0x8a4019842d0392 0xa5200dc04d00be) (w 0x6c29d405f8e96 0x1b61ba823a8037 0x151c1ad8787026d 0x33613587050ace))) (q (q (w 0xc2c39882b10795 0x148428f84d508da 0x3e61ad83b30d42 0xd342cf834501a5) (w 0x15a438e836703da 0x159c07382d101f2 0x9ac066855b080e 0x6c019804d085a)) (q (w 0x68438187868067 0x84a066c0e704d6 0x15a405485070032 0x4e4317855b019a) (w 0x2c400d804d0066 0x7a408982028037 0xec03f403388ae 0x104c036403b8516)))) (q (q (q (w 0x1b603b8210809b 0x42a03bc2e30b7d 0x1444196407f8452 0x10941b982a48153) (w 0x110421386890d1e 0x1b5408286d88163 0x98c11a87070b86 0x2c2066c1ed0822)) (q (w 0xf5c23d40b184c6 0x94099801c81a7 0x10641ea833c803b 0x3e616d8378804b) (w 0x2ee05d804b016d 0x12fc10280630065 0x15f41eb859c8067 0xdc40e384a70b6e))) (q (q (w 0xbac01940fb8736 0xe2c20d842307ae 0x42e1d8853a8067 0x164c10280690065) (w 0x129c1eb83ff0afa 0xe540e383710b6e 0x12fc1ff874c8067 0x117426482f28227)) (q (w 0xb44185830d05aa 0x52c36d411b81ce 0x4e413286ed009e 0x1542027c36903da) (w 0xce135804f0066 0x154420080cd0ab5 0x9ac3c380fb0b6e 0xce2b580330ace)))))) (q (q (q (q (q (w 0x13e1b887090579 0xe5c25684d50235 0x2bc1ca8371070e 0xce2a3853b0066) (w 0x15a408f80a70f2d 0x112438e85670aa2 0x2c42ad86470a8e 0x42c29d84090892)) (q (w 0x165421140338066 0x5aa053c39506e2 0x13c2b340b18252 0x166c2cc404f8c8e) (w 0xbbc05340fb8bd6 0xcc29a85470ad6 0xcc224804e8067 0x1bda019c5470a76))) (q (q (w 0x1a4091404f871a 0x4041b7805505ae 0x166430f85eb0836 0x15f42c9822f0462) (w 0x9c425284a70942 0x2a202ac1e70802 0x17cc2c082eb05d2 0x9da053c59901f6)) (q (w 0x11fc2c980db083e 0xc3426c84cf095e 0x14d406e82d105de 0x1544382855b0df2) (w 0x15412080a68153 0x164c0698204814f 0xb4404884750afa 0x243c183690ace)))) (q (q (q (w 0x130402280810116 0x98c12f815f0d1a 0x39c053855b03ea 0xcc29d80a90316) (w 0xabc22940818ad6 0x764239801d0a02 0x1bb200ec0390266 0x7400440398262)) (q (w 0x1432781a50e0e 0x10440fa826304be 0x2460fc8692803b 0x11ec168867d0a2d) (w 0x1ccc0b48567003e 0x7e07381d1029e 0x15a42b3811506f5 0x11bc1db836908aa))) (q (q (w 0x4cc02381d90f06 0xc0c0a882cc808f 0x23402283e70442 0x4cc00f8047034a) (w 0x90426080910012 0x39c02a823d047e 0x100429d80330316 0x154429a801d0ab6)) (q (w 0x18c29d80330072 0xe42a8862300d2 0x14ec2b5808100c2 0xc3200ec033011e) (w 0xe8418c401f85de 0xcdc0e084248073 0xe8c07c82a4808f 0x1c7437e8425084e))))) (q (q (q (q (w 0x7401984490812 0x1384195401d8a76 0x1561cd86348067 0x272031c01b0ad9) (w 0xe54211406985a6 0x2e00585648103 0x9ea046c0430ed1 0xae015809b07b6)) (q (w 0xe740c882a90655 0x29e20486028137 0x1792016c0110059 0x2a6142827f01e6) (w 0x34e2ea85930c79 0x152029c0df00a5 0x1562c985d50232 0x1bda06dc0430039))) (q (q (w 0x69c0c340dd872a 0xdac1f940f98326 0x2d402681aa8203 0x7bc300862f04a2) (w 0x42e0f784ca809b 0x2c208ac2630885 0x31c30240b18296 0xa040ed85e48237)) (q (w 0x38c00f4123850a 0x14542718024803f 0x47c1c88694804b 0x10040dd40e38b3a) (w 0x7ec03b8236824b 0x7f403b4129800e 0x4a40d982350466 0x98c20884410886)))) (q (q (q (w 0xb606a802c8253 0x131a06ac44b084d 0x16e42b4413383de 0x51e19c8294826f) (w 0xc8a0a5c3170ad1 0xd042b4414d8672 0x57619f856882a3 0x15a20afc3470ad1)) (q (w 0xce41de416b869e 0x56619c815882db 0x15a20b9c3670ad1 0xee42b4418386c6) (w 0x5560aa8568830f 0x15a2001c3390005 0x1d2c2b4415782ae 0x68638e8568831b))) (q (q (w 0x15a20d2c6a70ad1 0xa642b441a784e6 0x6d619d85688357 0x6ba0ddc76f0ad1) (w 0xedc2b441af8672 0x70e32a85688383 0x4020e3c72f0ad1 0x19c38941018672)) (q (w 0x6961f781a4839b 0x7460a581830665 0x76609080870021 0x1c0be8005019d) (w 0x2a40768490800f 0x19ec14140a98246 0x5f6014809c819f 0x6ca06dc15b01b5)))))))) (q (q (q (q (q (q (q (w 0x9fc22081050326 0x156c31782530216 0x782082c3f90802 0x1194103410b828e) (w 0x6ce0a385a88327 0x17e169805f03c1 0x2da0f2c0f302ad 0x178a05bc0bb0bfa)) (q (w 0x25e00a814f012e 0x1e1205dc6650325 0x4740154193823a 0x19720f4c38d06ba) (w 0x18c00541fb89aa 0x7f622786468017 0x2a0ffc44f0b19 0x36a005c77b0ca6))) (q (q (w 0x32408d40db811e 0x80611386448237 0x692102c449026d 0xe3401241a5889a) (w 0x81e2278136804b 0xe36a800301fd 0x43207fc1ff0a51 0x89c0e2811708ce)) (q (w 0xb440878052821b 0x8432082ad066a 0x89c22787990a6a 0xf7c152853b074a) (w 0x14e07f840d0816 0x157207fc5c70c8d 0x1dfc2e0405380a6 0x102c1ef8417054a)))) (q (q (q (w 0x7fe32d801b081a 0x102c20683a50549 0x83e03d858e8413 0x1542108c10302b1) (w 0x14e32d801b00a6 0x1e642e68003026d 0x105c152877f0012 0x6c104840d0816)) (q (w 0x14c09781430cb6 0x2c07f400383fe 0x6c001813906d2 0xe20b865b03fe) (w 0xfa2029c40901a9 0x19c08640d583da 0x105405580b681ff 0xec03680088157))) (q (q (w 0x140f786db0156 0xee17780fc800b 0x168a055c22303d1 0x83205bc5e1018e) (w 0x110c03b80fd80b2 0x1b4137800880ef 0x10440f7823700ee 0xb8c0f7800704c6)) (q (w 0x7bc11b84370822 0x22003c43d0822 0x7bc09e812b01fa 0x16400280ac80db) (w 0x1b43344005816a 0x1617180d1000a 0x105418280cb0245 0x7bc099824d046e))))) (q (q (q (q (w 0x18c2ae4005800a 0x16400383dc80b3 0x18c2088115000a 0x9fc08d8490800b) (w 0x142ae824d0246 0x14d4167801e800b 0x145426a86f907ea 0x22003c4010836)) (q (w 0x1e4200fc17f0b9a 0x7c29485670d36 0x4f42e1405985c2 0xb8402c800900db) (w 0xb8400f40598de6 0x1c540a6815c80ef 0x542056c56d087e 0x10410f83e90422))) (q (q (w 0xa1413f80c901ea 0x15c056801b0aba 0x82c01e820d032a 0xb84036800903e6) (w 0xb7416d8047074e 0xe8c152840d084e 0x15ac03b83f30756 0x7cc004403d80b2)) (q (w 0xdc33d4041827a 0xde150827f04aa 0x67c0cc804b0361 0x156c003856a808f) (w 0x1e01e85bb000a 0x141412c82670e45 0x190a003c0070aba 0x145c23483f5059e)))) (q (q (q (w 0xdc15240598c32 0x10ac21282df0816 0x83403080590ad6 0x4c4004853b03e6) (w 0xa1402380d9027a 0x14a401e800504fe 0x6c2ae82e1003e 0x83202cc0070ada)) (q (w 0x10617082130082 0x16424880b704ad 0x1c2b6801b0aba 0x66c1be8596800f) (w 0x8440a8804b01aa 0x87c2ef85e104aa 0x2402d80570b46 0xfcc12b85c3027a))) (q (q (w 0xf4002815b03da 0xa12025c2e10082 0x4c433581d7008e 0x11e01e804b0a76) (w 0x10c03e85b30a69 0x10e2b5801b0ada 0x10c29d822900e1 0x15b42dd83f5059e)) (q (w 0x1c023855d0036 0x76c2ef4007807a 0x2402b8257006e 0xf84152820b027a) (w 0x14212840b081a 0xb8402080070702 0x1e2002c01b0aba 0xf940f983350032)))))) (q (q (q (q (q (w 0x15ac0f1813f0d52 0x10400f86db000a 0x16003838105c2 0x16ec2b586f303c5) (w 0x1c1c080050ada 0xeb415182f8800b 0x14c30380078d1e 0x15b4002856b0cb6)) (q (w 0x28c05285828033 0x18bc0f880f8806f 0x13e406284130466 0x7bc13f8281088a) (w 0xe0c0268426807b 0x106002856b081e 0x14d2021c0af0251 0x15b40028043019a))) (q (q (w 0xdcc37340438036 0x1a3c17383ad060e 0x15ac32d80a7084a 0x13ec2c984d5024a) (w 0xfd416782bd09e6 0x6c2b680050a8e 0x10e2b380430ab6 0x14a402781630a69)) (q (w 0xe4433081bd0b1a 0x1bac1a881050ace 0x142a380430aba 0x12e1fd8180808f) (w 0x14ec0d083530e59 0x11c2b683fb0096 0x159c00285470722 0x109c0038424808f)))) (q (q (q (w 0x14087820b07c2 0x1e023856b0762 0x5d4017869f0d95 0x63c0c8809b02ee) (w 0x13cc2d2848f0baa 0xe441e384f109fa 0x151c1d8853506a6 0x101c0d083b3000a)) (q (w 0x18242d786ac805f 0xbc0de827f047a 0xd4c00285470722 0xec400c402f8342) (w 0x66021855d008e 0x15742b38007005d 0xf2003c0190086 0x11c003855b0082))) (q (q (w 0x1bfa003c0430aba 0xa0402881df0352 0x157413f8005000e 0x1c08040198086) (w 0x6d40d68284805f 0xb1416080f102d6 0xbc06181bb0cf6 0x41c1fa858d00f2)) (q (w 0x162c00b81450206 0x640f6820b041a 0x1574023856b000e 0x1b6a002c0050086) (w 0x1e2003c6d507fa 0x1b5414781430576 0x1400383f30b86 0x1d400440058b1a))))) (q (q (q (q (w 0x1572003c3fd0b9a 0x19fc3d040178156 0x47c01540198cf6 0xbe03d816e8057) (w 0x52015c39b0055 0xb4c0ec403d83aa 0x5943b24041812e 0xb4c3b040418082)) (q (w 0x10e22280ed0082 0x85414183ef0139 0x5a40b88097042e 0x672020c0410086) (w 0x159c29a856b071a 0x11e02085aa8087 0x9e401483ef02e1 0x1432023c0470cf6))) (q (q (w 0x5f400c404d8082 0x1340a78015010e 0x25a00cc041008e 0x18c4022403d807a) (w 0x53c00c80850432 0x5940674041809a 0x13401e80190052 0x66020803d00d2)) (q (w 0x584014867b0441 0x5403440198032 0x6604385e30032 0xf615e85d70f2d) (w 0x6ca020c0190ab9 0x21c2d581ab07ce 0x51c343404785a6 0x1ec02280d7009b)))) (q (q (q (w 0xa4090850d029e 0x11c043809d0022 0x85401381208023 0xc12013c047010e) (w 0xc3c2d482b903c2 0x13402380110192 0x46013850d00f6 0x42013c1ed038d)) (q (w 0x39c32e401185a6 0xa635b84ad09aa 0x17a2023c003084d 0x146c34e404d85de) (w 0x2e0b9800a80a3 0x1c2029c5d90ab9 0x1dfc0028551044e 0x15e20b80530a76))) (q (q (w 0x1c202cc44f0009 0x714366405b8d3a 0x151c2b380698722 0x13f4244805a80db) (w 0x1642a8811700da 0x59a02cc547038a 0xc02380310276 0x157420b877f00b2)) (q (w 0xc6029853b00ae 0x15b2023c2fd0e3d 0x1c0c2a340538186 0xfc076802c80af) (w 0xfe1c683cc805b 0x151a02cc37302bd 0x1ec0d3405b8126 0x95c2a3406d841e))))))) (q (q (q (q (q (q (w 0xc540a4876680eb 0x1e617586e080ef 0x151a03ec01d0a49 0xc2e54085826a) (w 0x25e378861e8127 0xf0a04dc12d0a8d 0x151a04ec3cd0346 0x6dc0ac40a385c2)) (q (w 0x29e0028550814b 0x151a055c1970a8d 0x24c2a340ad82f6 0x2d60dc816c8127) (w 0x151a05bc1410a8d 0xea42a340c38756 0x3260cd8546818b 0xeb2066c1d70a8d))) (q (q (w 0xe8c2a340cf8316 0x3560e9854681a3 0x151a01ac0350a8d 0x13b42a340d78d0a) (w 0x3d6248854681db 0x151a07cc6e30a8d 0x19ac2a340fd8d52 0x28605085468203)) (q (w 0x151a01cc0390a8d 0x62c3c3410388c6 0x2a60548546820b 0xc200fc01f0a8d) (w 0x102c08140318316 0x197437d80948207 0x7e051801e812b 0x1e3c29a82ef0051)))) (q (q (q (w 0x1574294856b0a76 0x7c226844900ae 0x7e00f85288053 0xbbc2b381fb0049) (w 0x3f4087853b01be 0x7b42e180570a6a 0xa4031877f0f1e 0x150a00fc005003e)) (q (w 0xa62b285310032 0xc2202bc0670131 0x6fc22f831d017e 0x72c2b68457024e) (w 0x135401f8289013a 0xbbc03285a508da 0x14d428585130a2a 0x1b1c1fa844d0c6a))) (q (q (w 0xc4c1e884b9001a 0xfdc1a8838d0652 0x115424f822a80c7 0x14cc01480650076) (w 0x113400c808f00c6 0x9ac1fa86d50aa2 0xc4c1ed84b9001a 0xfdc1a8838d0652)) (q (w 0x8c004400d8d02 0x55404180f3013e 0x7d40b785f502ae 0x792011c57f0ab6) (w 0x156c014c0ed03ea 0x341ed84a30f2a 0x144424e84df0652 0x1b542a880230a2e))))) (q (q (q (q (w 0x361c683f706a2 0xe3423d84e10679 0x69402c83208047 0xee0a5818d026e) (w 0x39c0e4802108b1 0xc1202cc11d06ba 0xb2416582b9005a 0x7a2016c147010e)) (q (w 0x35413f4063844e 0x5603a801504aa 0x20e0e283950d99 0x17439e81eb0225) (w 0x1acc253857d0b26 0x14d202ec1c90446 0x184006408785de 0x4740a980890ce6))) (q (q (w 0x105c228838d06ba 0xb4228400d8ada 0x159c0c6802d882e 0x114400c853b001a) (w 0x1c2b3400d882e 0x7c00c853b0096 0x105c228800d0aa2 0x11b401f400d8ada)) (q (w 0x14ec28981c506ba 0x14d40bc82ef0102 0x7c00380730ace 0x21c18440078aa2) (w 0x8f413e80d901de 0xa240de81bf0ce2 0x1354363875f007e 0x14542d284df08da)))) (q (q (q (w 0x3c28585110a26 0x78c07b835d023a 0x14ec003818d0ace 0x1144006855b005a) (w 0x114400c856d082e 0x1e16983f5082e 0x1632006c0cd0509 0x1c2b6801b0efe)) (q (w 0xb602d8534800f 0x14d2025c2f50a69 0x193c29a405b817a 0x19c018853480c3) (w 0x23402c807c8063 0x23c06d801f0aa2 0x159c00d856d04d6 0x6c074856c80b3))) (q (q (w 0x5c008853a80e7 0x14a42b380730ad6 0x9ac00f855100b2 0x154279803e802f) (w 0x159c135810506ba 0x5e4294403f802e 0x154401f853b01b6 0x13ca01fc01b0ada)) (q (w 0xe4415e835b09ba 0x15ac01f811f00ab 0x14ea01fc0170ace 0x38c11180598342) (w 0x13f4279849d0baa 0x5c2b382bd06b6 0x15b401f8449014e 0x1c3400e403f8036)))))) (q (q (q (w 0x15b41358529011a 0xf400b401d8036 0x10a01ec567007e 0x4642c9853b0762) (w 0x112415e805509e6 0xf42a880a706fe 0x6c2b68567002e 0x36c1308528802f)) (q (w 0xf600b801b0ada 0x1fc01fc05f0a51 0x14ec04184fd095e 0x5c00d856d007a) (w 0x5c35b803e8087 0x81202ac01b0ada 0x15ac2b680170216 0x121400e801b0086))) (w 0x29c08b80550952 0x7600d804306fe 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,311994441502579271313643421700),(1,16980599013),(2,2097333),(3,2080921),(5,139099563147317),(6,1153027618821636140),(7,974901),(8,1384601),(9,1044941228167471256),(10,140750441619500),(11,1867841),(12,12953395353),(13,1040449),(14,4362444841),(15,1482796),(17,4612235513113841311780),(18,15790975932580309049380),(19,99517144940646),(20,869297542688194604),(21,4612154448317730168877),(22,140750440726556),(23,106115422822502),(24,9334340760813263069205),(25,14056905430107817541668),(26,86321394720812),(27,32039338390617948640468996),(28,1058473471150161964),(29,8560320683380504297574),(30,1384513),(31,17114636312),(32,11342651456),(33,8389140525),(35,1720444884563640411),(36,98964569792537),(37,139103053766684),(38,1585335794216968217),(39,68726254968857),(40,32644834304590289467375641),(41,16980123774),(43,15385147538217069944857),(44,17180704808),(45,990879888884989980),(46,562985691106320409),(47,17114636441),(48,986392784549593116),(49,563005482315620377),(52,202316917874729),(54,125905424023654),(56,2097176),(58,140750441676844),(59,108203546859985970909224995),(60,208915598884941),(61,11342766182),(65,202318528487465),(66,125905424130092),(72,1556627),(73,140754468773932),(74,3394453133683826302996),(75,4612100382032457539620),(77,125905155678252),(78,202317388120111),(80,8560320698775344807980),(82,1076452681126789223),(84,1153027620029538348),(85,792727003912568876),(86,102816082649132),(88,1044961019443880099),(90,131407344558183),(91,125905155432492),(93,309517654655852345187541221396),(97,139104127393836),(98,130307497500716),(100,1062946280492335148),(102,106114751733804),(103,1067481769849749549),(104,139104127639596),(105,126035128867289459990429732),(107,129205368479788),(110,68722496872473),(112,1585317652275109905),(122,106114751643692),(124,869299193633833004),(125,4612100382032457539604),(126,125906229542956),(127,238715522013962265),(128,1153027620230996012),(129,140754468823084),(132,572013784303312941),(146,208915598368813),(157,140754468823269),(165,15369789542),(185,15637749862),(192,563017030408970281),(193,15638241382),(194,563009334029017136),(195,140203772993638),(201,4686036001307274682409),(208,17181253734),(215,1126004372997996647),(223,4685950428514630377513),(224,96768365985894),(225,104465551401062),(230,84628054252211733247762454),(231,19344621101943065130811408),(232,125907236061286),(238,140754468700204),(241,15301845101),(254,139103590424745),(256,1261037035473575961),(259,139103590424678),(281,104466155389082),(292,1720444884563222575),(293,1720444884563222559),(295,572025879401398375),(303,12550791337),(333,1157531219052994710),(334,224307486343244),(339,1842001386934575125),(364,129661795582611912733114394),(398,1720444884563484734),(400,129757741351014),(407,8560104498502152011922),(421,12953542679),(426,1153061707708334124),(447,17248010364),(510,15369412771),(566,3481969),(567,215507366297616),(571,3449113),(586,217894373831281602579136675848),(590,3547445),(600,216061149134924),(604,13134644787616005259300),(606,562167574122569584716013230855115742789636),(609,208915733127197),(618,3514721),(623,3449189),(627,3383655),(639,140754468946029),(703,208915598770235),(704,3449141),(710,2097305),(713,3416445),(716,1387141124581662740),(720,13134644787066249322537),(722,3383679),(728,563017031013466216),(737,1482916),(746,3416421),(754,106115691405456),(762,12953542806),(780,208915733127276),(784,131403519107230),(785,83566440718357),(788,128108406833255),(790,122607426191521),(803,17181745321),(805,2048741263435771121737145893683208),(809,16980443329),(813,16980598910),(814,193520220766233),(815,563009334029287472),(816,563017030879215664),(818,37782916828106975730884644),(822,37782916774040687840886804),(829,12953575568),(839,140754468946125),(847,4685950428514630352912),(848,1720444884832018494),(862,1337599879211679764),(867,1603340298196131876),(868,810733155279609988),(882,3726688208735562776580),(908,10920724717956950687769),(918,4686036011753105326183),(920,202318663221351),(926,25502392427),(930,881506399244266231986234236964),(935,25502392411),(959,17247993920),(971,1603338098971156525)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2455314,get4 s2455314 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2455314 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xdfc00e86470a75 0x7600d80170086 0x5c2b6837f06a9 0x154402e801d0036) (w 0xf429d801d003e 0x6c2b68017007e 0x76224856c802f 0x1dfa01ec0170ab9)) (q (w 0x7b40e14017802e 0x4e00c8012807f 0x1da003c05f000d 0x60c01d404387d6) (w 0x46008806c8077 0x15b202ac4110ad9 0x112c2b6405d889a 0x1b612c856c80bf))) (q (q (w 0x15b2039c2530ad9 0x96c2b64077830e 0x1fe12e856c80fb 0x15b2040c4410ad9) (w 0x10fc2b640878886 0x23605985348113 0x14d2047c2f70a69 0x3bc29a406f80de)) (q (w 0x27e07885348133 0x14d201ac0350a69 0x2e429a40a381d6 0x2be05782f8814f) (w 0x22604480b5010d 0x2ce10e82c3010d 0xc2a05ac0df0129 0x175426886c7037e)))) (q (q (q (w 0x25423a847705da 0x19c06f82010c96 0xb44010811d06ba 0x29e01a80a6812b) (w 0x21a05cc06d0101 0x1f402240bd80da 0x137c3a2407d80fe 0x145c288849d017f)) (q (w 0x2fe2c080be81ab 0x11200ec01d0849 0xc435e40db813e 0x37e03980808063) (w 0x9f2071c62d04fd 0x1fc07a40e7819a 0x1fe04c82850502 0x17401640e980ba))) (q (q (w 0x3b604c807481d7 0x33a077c35b0acd 0x33e212868f06e6 0x16e05386c900b5) (w 0x7203bc0770101 0x18a4329401d8cb6 0x6600c853a8103 0x1882029c0530079)) (q (w 0x21c140827f0196 0x1ce02a807301be 0x1cc2ad857f0ad5 0xe443cb84df0a22) (w 0xf4029855100ba 0x33c05c40538ace 0x21e01e805d0cb6 0x9fc142809f00f9))))) (q (q (q (q (w 0x14c02e800480fb 0x1740d04053807a 0x14e29d8053007a 0x15aa000c3130001) (w 0x156c1c881c5030a 0xf402e807301de 0x14e04380530ace 0xf2039c0a301b5)) (q (w 0xf2043c05301d2 0xa92053c05301d6 0xb6c044404b8096 0x1dc0714089815e) (w 0x1d60368075017a 0x30c0688089084d 0xf402f865b003a 0x196c02f807500a6))) (q (q (w 0x15ac0538053007a 0x1f40668524803b 0x14c01e805d00fe 0xca4035800080bf) (w 0x1941c6866d0d8e 0x73a000c38d0cda 0x27432f830d0182 0x11b426a80e1060e)) (q (w 0x144c28a82cf06a2 0xe3421183f507e6 0x14c01e826b00ba 0x7402f82ef0ace) (w 0x16c404e800080bf 0xf5402e80a90ab6 0x13cc26f85a10652 0xe3421180d30a22)))) (q (q (q (w 0xf404382ef06ba 0x154408e801d00a6 0x602f85290ace 0x29a02fc08d0465) (w 0x400e8567009e 0x1082000c053003e 0x7617882890066 0x162019c0170009)) (q (w 0x113c2a885670212 0x13e2b58001007a 0xac00c80490a51 0x401e856706b6) (w 0xcc015c551009e 0x159c1c8872c809f 0xcba029c00107f6 0x9c03d82790116))) (q (q (w 0x140298173007e 0x14ec01e856706b6 0x1c2002c04f0056 0x5c27a80bf0092) (w 0xd7408c839100d2 0x142b380010aa2 0x60400240278066 0x9c00083fb0ace)) (q (w 0x400d8040800b 0x113c016401b8a76 0xae047804a804f 0x1a8439883f909fd) (w 0x133426985a508da 0x14a40ee82e70cba 0x404006823d01b2 0x401e8005089e)))))) (q (q (q (q (q (w 0x39c06380da801b 0x15aa016c25f0bea 0x15aa006c01b001a 0x7c2a8800d0016) (w 0x2005c53b000a 0x159c1ad838d049e 0x43c06a857e801b 0x3401781c10ab6)) (q (w 0xe34294804906b6 0x159c066801f0aa2 0x6c000803d000a 0x19ea005c53b0016) (w 0xe6400e401b806a 0xbe0318566803b 0x5c0ee81030055 0x12c2015c417000a))) (q (q (w 0x8f42378289063a 0x137c13e824b0972 0xed40de81cb0b4a 0x198428585110622) (w 0xe3430c80230b62 0x1544007811d06be 0xfec2b38005003e 0xa42ad80010ad6)) (q (w 0x1429480190132 0x14a400b80ec807f 0xfe002803f082e 0x159c00f81930aa1) (w 0x642b580050002 0x660158529007e 0x114056805f0191 0x28c04f80f50bca)))) (q (q (q (w 0xb6126802c8057 0x154400580630031 0x15ac2b38005003e 0x6601e8005004e) (w 0x1b9425e803705b1 0x1ac032855b003a 0xf6418883130052 0x199428585290176)) (q (w 0xbc0f180250046 0x641fd82ef0986 0x4741ae8001007a 0x154400785670016) (w 0x25200ec005003e 0x5c00a8529044e 0x2c00c8567003a 0xf4002801f0aa2))) (q (q (w 0x1600680018002 0x400280810ad5 0x601e800b02b6 0xda400040058022) (w 0x3606280008017 0x2008c1430001 0xff400040158c8e 0x660508000802f)) (q (w 0x200ec0390001 0x60c000402383a2 0x9e1908000804b 0x2014c0b10001) (w 0x81c000402f8296 0xe60fe8000806f 0x2003c0070001 0x4ec00040038006))))) (q (q (q (q (w 0x10607e8000807f 0x2022c09b0001 0x214000404f8126 0x16605b800080a7) (w 0x1c62000c03b0001 0xd84028403b822e 0x17e173809680a3 0x1860fa824d00c1)) (q (w 0x18e0f9806f0419 0x156c25b85930afd 0xe041488061052e 0x9c0008019050e) (w 0xfdc167802f0046 0x17c02d4001804a 0x17d433d855b006a 0x7e404580910536))) (q (q (w 0x43c02280590012 0x14ec02483610002 0x142a8856b0a52 0xf401283f300ba) (w 0x45c0e280508003 0x14a429d83950092 0x1400085510ad6 0xf401283f300ba)) (q (w 0x601283f705a6 0x5c03180110011 0x600080098b86 0x14ec17780490169) (w 0x4311856b0a52 0xfcc02e80050aa2 0x941fb82d3004a 0x15ac06e8528800b)))) (q (q (q (w 0x1400f80010023 0xf401283f705a6 0x732000c03d006e 0x3ec23a855b0696) (w 0x1603382ef00ae 0x6ba00bc3950b61 0x66000806d00aa 0x7e02b84cf0099)) (q (w 0x8e11081f70149 0xe4c289846d0e61 0x9600083fb00f2 0xa72013c44f009d) (w 0x16643a7873d054e 0x3941538494805f 0xbe088802e806b 0x2aa006c00d0055))) (q (q (w 0x1cc0c480e70036 0x14c0098029003a 0x2e005802d019a 0x35c07c800d0549) (w 0x360fa824d00c2 0x124c285802f0405 0xd434f401383ce 0x11c2188249053a)) (q (w 0x4c27385a50086 0x156c0f385b1070a 0xfec1d9800f001a 0x42a88049003e) (w 0x7c005853b0042 0xb442a88357004a 0x9c2b580010092 0xfec00b400b8a52))))))) (q (q (q (w 0x12a006c0010766 0x3e213803f0d1e 0x342b58003089e 0x14ea006c00106ae) (w 0x3407f80110072 0x1c294800b0aa2 0x14ea006c0eb0017 0x494289846d0106)) (q (w 0x17400a80190ab6 0x3a009c00d0016 0x17400a85410006 0xc42b5400f8016) (w 0x14a408b82270076 0x3c006855104d6 0x2c02e858d0026 0x14ec1138004801b))) (q (q (w 0x342a883f5059e 0x14a4005805d002a 0x16005805d0b1a 0x2e405982c30045) (w 0xfd40368015017a 0x6000800b00ba 0x1400080030ad5 0x102001c0090003)) (q (w 0x105c00081ed0022 0xcc00040038006 0x1e80070006 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h30 h36 h42 h48 h56 h58 h64 h91 h92 h94 h100 h106 h107 h122 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u43 := (R u107 Z2170 107)
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u107 Z3028 107) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3921 u42 42) u106 106)
  have u67 := (R (R Z3922 u42 42) u106 106)
  have u33 := (R (R Z4085 u42 42) u106 106)
  have u97 := (R (R Z4086 u42 42) u106 106)
  have u39 := (R (R Z4114 u42 42) u106 106)
  have u103 := (R (R Z4115 u42 42) u106 106)
  have good : Claims4 f s2455314 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1296,(R u57 Z3112 57),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z493,(R (R Z1655 u92 92) u94 94),Z3488,Z493⟩,⟨(R u1 Z817 1),(R u107 Z2421 107),Z3853,(R u1 Z817 1)⟩,⟨Z1060,Z2753,Z1060,Z1060⟩⟩,⟨⟨(R u36 Z161 36),(R (R (R u91 Z1392 91) u92 92) u123 123),(R (R Z3183 u30 30) u58 58),(R u36 Z161 36)⟩,⟨Z599,(R u101 Z1892 101),Z3589,Z599⟩,⟨Z884,(R u121 Z2532 121),Z3885,Z884⟩,⟨Z1129,Z2786,Z1129,Z1129⟩⟩,⟨⟨(R u71 Z321 71),Z1556,(R Z3259 u123 123),(R u71 Z321 71)⟩,⟨(R u7 Z714 7),(R u107 Z2200 107),Z3666,(R u7 Z714 7)⟩,⟨Z909,Z2624,Z3997,Z909⟩,⟨(R u56 Z1191 56),(R (R Z2857 u103 103) u120 120),(R u56 Z1191 56),(R u56 Z1191 56)⟩⟩,⟨⟨Z440,(R u91 Z1591 91),Z3327,Z440⟩,⟨(R u48 Z773 48),(R u101 Z2311 101),Z3780,(R u48 Z773 48)⟩,⟨Z999,(R u56 (R u36 Z2666 36) 56),Z4074,Z999⟩,⟨(R Z1232 u120 120),(R u121 Z2941 121),(R Z1232 u120 120),(R Z1232 u120 120)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R Z1314 u30 30) u58 58),(R u121 Z3132 121),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R u91 Z531 91),(R u36 Z1724 36),Z3515,(R u91 Z531 91)⟩,⟨(R u65 Z849 65),(R (R u48 (R Z2459 u40 40) 48) u64 64),Z3868,(R u65 Z849 65)⟩,⟨(R Z1075 u69 69),Z2758,(R Z1075 u69 69),(R Z1075 u69 69)⟩⟩,⟨⟨Z184,Z1411,(R (R Z3209 u94 94) u122 122),Z184⟩,⟨Z631,(R u37 Z1912 37),Z3616,Z631⟩,⟨Z894,(R Z2563 u58 58),(R (R Z3951 u42 42) u106 106),Z894⟩,⟨(R u71 Z1161 71),Z2798,(R u71 Z1161 71),(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 Z361 71),Z1568,(R u124 Z3291 124),(R u71 Z361 71)⟩,⟨(R u71 Z739 71),(R (R u107 Z2220 107) u123 123),Z3746,(R u71 Z739 71)⟩,⟨Z921,(R Z2642 u123 123),Z4011,Z921⟩,⟨(R u56 Z1200 56),(R (R u56 (R Z2883 u40 40) 56) u64 64),(R u56 Z1200 56),(R u56 Z1200 56)⟩⟩,⟨⟨Z454,Z1603,Z3339,Z454⟩,⟨(R u48 Z778 48),(R u48 Z2332 48),Z3791,(R u48 Z778 48)⟩,⟨(R Z1017 u92 92),(R u124 Z2688 124),(R (R Z4135 u42 42) u106 106),(R Z1017 u92 92)⟩,⟨(R u57 Z1244 57),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u57 Z1244 57),(R u57 Z1244 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1339 u94 94) u122 122),(R u121 Z3144 121),(R u65 Z63 65)⟩,⟨Z569,Z1765,Z3545,Z569⟩,⟨Z866,(R u57 Z2493 57),Z3876,Z866⟩,⟨(R Z1102 u30 30),(R u56 Z2766 56),(R Z1102 u30 30),(R Z1102 u30 30)⟩⟩,⟨⟨(R Z269 u5 5),(R Z1470 u30 30),(R Z3232 u64 64),(R Z269 u5 5)⟩,⟨(R Z675 u30 30),(R u101 Z1939 101),Z3620,(R Z675 u30 30)⟩,⟨Z901,(R Z2589 u122 122),Z3959,Z901⟩,⟨(R u71 Z1169 71),(R u56 Z2808 56),(R u71 Z1169 71),(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z368 71),Z1582,(R (R Z3314 u112 112) u120 120),(R u71 Z368 71)⟩,⟨(R u71 Z746 71),(R u48 (R u36 Z2241 36) 48),Z3760,(R u71 Z746 71)⟩,⟨(R u91 Z952 91),Z2647,(R (R Z4025 u42 42) u106 106),(R u91 Z952 91)⟩,⟨Z1209,(R u57 Z2920 57),Z1209,Z1209⟩⟩,⟨⟨Z477,(R (R Z1629 u30 30) u64 64),Z3385,Z477⟩,⟨Z798,Z2349,Z3826,Z798⟩,⟨(R Z1022 u92 92),Z2722,Z4156,(R Z1022 u92 92)⟩,⟨(R u121 Z1270 121),(R u124 (R (R Z3099 u122 122) u123 123) 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u91 Z1384 91),(R (R Z3179 u58 58) u64 64),(R u65 Z70 65)⟩,⟨(R Z595 u92 92),(R (R u36 Z1843 36) u40 40),Z3568,(R Z595 u92 92)⟩,⟨Z877,(R u121 Z2519 121),Z3880,Z877⟩,⟨(R Z1124 u94 94),Z2770,(R Z1124 u94 94),(R Z1124 u94 94)⟩⟩,⟨⟨Z290,(R Z1497 u94 94),Z3246,Z290⟩,⟨(R Z702 u94 94),(R u121 (R u107 Z2102 107) 121),Z3654,(R Z702 u94 94)⟩,⟨Z905,Z2594,Z3984,Z905⟩,⟨(R u71 Z1175 71),Z2850,(R u71 Z1175 71),(R u71 Z1175 71)⟩⟩,⟨⟨(R u65 Z418 65),(R u91 Z1586 91),Z3322,(R u65 Z418 65)⟩,⟨Z758,Z2299,Z3764,Z758⟩,⟨(R Z966 u67 67),(R u56 Z2654 56),Z4033,(R Z966 u67 67)⟩,⟨Z1220,(R u57 Z2926 57),Z1220,Z1220⟩⟩,⟨⟨(R Z488 u106 106),Z1641,Z3436,(R Z488 u106 106)⟩,⟨(R Z808 u112 112),(R (R Z2377 u106 106) u112 112),Z3830,(R Z808 u112 112)⟩,⟨(R Z1044 u5 5),(R u101 Z2740 101),Z4167,(R Z1044 u5 5)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z3105,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1310 u30 30) u58 58),(R u57 Z3116 57),(R u65 Z21 65)⟩,⟨(R u91 Z522 91),(R Z1657 u92 92),Z3509,(R u91 Z522 91)⟩,⟨(R u65 Z840 65),(R u107 Z2427 107),Z3854,(R u65 Z840 65)⟩,⟨Z1064,(R u56 Z2754 56),Z1064,Z1064⟩⟩,⟨⟨Z178,Z1405,(R (R (R Z3184 u30 30) u58 58) u64 64),Z178⟩,⟨Z605,(R u101 Z1901 101),Z3613,Z605⟩,⟨Z887,(R Z2537 u97 97),Z3886,Z887⟩,⟨(R u7 Z1139 7),Z2788,(R u7 Z1139 7),(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z330 71),Z1557,(R Z3260 u123 123),(R u71 Z330 71)⟩,⟨(R u7 Z725 7),(R u107 Z2203 107),Z3670,(R u7 Z725 7)⟩,⟨Z910,Z2630,Z3998,Z910⟩,⟨Z1193,(R (R u56 (R Z2880 u40 40) 56) u64 64),Z1193,Z1193⟩⟩,⟨⟨Z443,(R u91 Z1592 91),Z3328,Z443⟩,⟨(R u48 Z774 48),(R u101 Z2317 101),Z3782,(R u48 Z774 48)⟩,⟨Z1000,(R u124 Z2675 124),Z4077,Z1000⟩,⟨(R Z1233 u120 120),(R u121 Z2942 121),(R Z1233 u120 120),(R Z1233 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z1336 u92 92) u94 94) u122 122),(R u121 Z3136 121),(R u1 Z38 1)⟩,⟨(R u107 (R u91 Z535 91) 107),(R u36 Z1728 36),Z3521,(R u107 (R u91 Z535 91) 107)⟩,⟨(R u65 Z856 65),(R (R u48 (R Z2460 u40 40) 48) u64 64),Z3873,(R u65 Z856 65)⟩,⟨Z1076,Z2762,Z1076,Z1076⟩⟩,⟨⟨(R (R Z189 u67 67) u100 100),(R (R Z1419 u27 27) u60 60),(R (R Z3210 u94 94) u122 122),(R (R Z189 u67 67) u100 100)⟩,⟨Z635,(R u37 Z1913 37),Z3617,Z635⟩,⟨Z895,(R Z2567 u58 58),Z3954,Z895⟩,⟨(R u71 Z1163 71),Z2799,(R u71 Z1163 71),(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z362 71),Z1569,Z3294,(R u71 Z362 71)⟩,⟨(R u71 Z740 71),(R (R u107 Z2221 107) u123 123),Z3756,(R u71 Z740 71)⟩,⟨(R u91 Z945 91),(R Z2644 u123 123),Z4015,(R u91 Z945 91)⟩,⟨(R u56 Z1201 56),(R (R u56 (R Z2884 u40 40) 56) u64 64),(R u56 Z1201 56),(R u56 Z1201 56)⟩⟩,⟨⟨Z457,Z1606,Z3372,Z457⟩,⟨Z787,(R u48 Z2343 48),Z3801,Z787⟩,⟨(R Z1018 u92 92),(R (R Z2696 u100 100) u120 120),(R (R Z4138 u42 42) u106 106),(R Z1018 u92 92)⟩,⟨(R u57 Z1245 57),(R u57 Z3010 57),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z1340 u92 92) u94 94) u122 122),(R u121 Z3149 121),(R u65 Z64 65)⟩,⟨Z571,(R (R (R (R Z1791 u3 3) u33 33) u39 39) u43 43),Z3563,Z571⟩,⟨Z869,(R u57 Z2497 57),Z3877,Z869⟩,⟨Z1103,(R u56 Z2767 56),Z1103,Z1103⟩⟩,⟨⟨Z285,(R Z1494 u94 94),(R Z3233 u64 64),Z285⟩,⟨Z680,(R u101 Z1940 101),Z3644,Z680⟩,⟨Z902,(R Z2591 u122 122),Z3960,Z902⟩,⟨(R u71 Z1171 71),(R u56 Z2811 56),(R u71 Z1171 71),(R u71 Z1171 71)⟩⟩,⟨⟨Z386,Z1583,Z3317,Z386⟩,⟨(R u71 Z748 71),(R u124 (R u107 Z2259 107) 124),Z3761,(R u71 Z748 71)⟩,⟨Z956,(R u56 Z2648 56),Z4028,Z956⟩,⟨Z1210,(R u57 Z2922 57),Z1210,Z1210⟩⟩,⟨⟨Z478,(R (R Z1630 u30 30) u64 64),Z3390,Z478⟩,⟨Z801,(R Z2354 u42 42),Z3827,Z801⟩,⟨Z1023,(R u101 Z2729 101),Z4157,Z1023⟩,⟨(R u121 Z1271 121),(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R u91 Z1389 91) u92 92) u123 123),(R (R (R Z3180 u30 30) u58 58) u64 64),(R u65 Z71 65)⟩,⟨(R Z596 u92 92),(R (R u36 Z1844 36) u40 40),Z3569,(R Z596 u92 92)⟩,⟨Z878,(R u121 Z2523 121),Z3881,Z878⟩,⟨(R Z1126 u94 94),Z2771,(R Z1126 u94 94),(R Z1126 u94 94)⟩⟩,⟨⟨Z293,(R Z1498 u94 94),Z3247,Z293⟩,⟨(R Z703 u94 94),(R u121 (R u107 Z2106 107) 121),Z3660,(R Z703 u94 94)⟩,⟨Z906,Z2611,(R (R Z3990 u42 42) u106 106),Z906⟩,⟨Z1177,(R (R Z2853 u103 103) u120 120),Z1177,Z1177⟩⟩,⟨⟨(R u65 Z422 65),Z1588,Z3323,(R u65 Z422 65)⟩,⟨Z764,(R u101 Z2304 101),Z3775,Z764⟩,⟨Z970,(R u56 (R u36 Z2659 36) 56),(R (R Z4056 u42 42) u106 106),Z970⟩,⟨Z1222,(R u57 Z2927 57),Z1222,Z1222⟩⟩,⟨⟨(R Z489 u106 106),Z1642,Z3439,(R Z489 u106 106)⟩,⟨(R Z809 u112 112),Z2382,Z3831,(R Z809 u112 112)⟩,⟨Z1051,(R u101 Z2742 101),Z1051,Z1051⟩,⟨(R u121 Z1279 121),(R u57 Z3106 57),(R u121 Z1279 121),(R u121 Z1279 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z1311 u30 30) u58 58),(R u57 Z3117 57),(R u65 Z22 65)⟩,⟨(R u91 Z525 91),(R (R Z1658 u92 92) u94 94),Z3510,(R u91 Z525 91)⟩,⟨(R u65 Z843 65),(R (R Z2432 u103 103) u112 112),Z3861,(R u65 Z843 65)⟩,⟨Z1067,(R u56 Z2755 56),Z1067,Z1067⟩⟩,⟨⟨Z179,Z1406,(R (R Z3206 u94 94) u122 122),Z179⟩,⟨Z609,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3614,Z609⟩,⟨Z891,Z2541,Z3940,Z891⟩,⟨(R u7 Z1149 7),Z2796,(R u7 Z1149 7),(R u7 Z1149 7)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1562,(R Z3262 u123 123),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u71 Z733 71),(R u107 Z2205 107),Z3703,(R u71 Z733 71)⟩,⟨Z913,Z2632,Z4002,Z913⟩,⟨(R u56 Z1195 56),(R (R u56 Z2881 56) u64 64),(R u56 Z1195 56),(R u56 Z1195 56)⟩⟩,⟨⟨Z446,(R u91 Z1597 91),Z3333,Z446⟩,⟨(R u48 Z776 48),Z2325,Z3783,(R u48 Z776 48)⟩,⟨Z1002,Z2677,Z4078,Z1002⟩,⟨Z1235,(R u121 Z2943 121),Z1235,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z1337 u92 92) u94 94) u122 122),(R u121 Z3137 121),(R u1 Z44 1)⟩,⟨(R u107 (R u91 Z538 91) 107),(R (R (R Z1760 u97 97) u100 100) u106 106),Z3528,(R u107 (R u91 Z538 91) 107)⟩,⟨Z859,(R (R u48 (R Z2461 u40 40) 48) u64 64),Z3874,Z859⟩,⟨(R Z1097 u30 30),(R u56 Z2764 56),(R Z1097 u30 30),(R Z1097 u30 30)⟩⟩,⟨⟨(R (R Z190 u67 67) u100 100),Z1447,Z3211,(R (R Z190 u67 67) u100 100)⟩,⟨(R Z647 u69 69),(R u101 Z1936 101),Z3618,(R Z647 u69 69)⟩,⟨Z897,Z2571,Z3955,Z897⟩,⟨(R u71 Z1165 71),(R Z2802 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z365 71),(R u91 Z1580 91),(R u124 Z3297 124),(R u71 Z365 71)⟩,⟨(R u71 Z742 71),(R (R u107 Z2222 107) u123 123),Z3758,(R u71 Z742 71)⟩,⟨Z947,(R Z2645 u123 123),Z4016,Z947⟩,⟨(R u56 Z1202 56),(R (R u56 (R Z2885 u40 40) 56) u64 64),(R u56 Z1202 56),(R u56 Z1202 56)⟩⟩,⟨⟨Z469,(R Z1627 u30 30),Z3382,Z469⟩,⟨Z790,(R u48 Z2344 48),Z3823,Z790⟩,⟨(R Z1020 u92 92),(R u37 Z2703 37),(R (R Z4139 u42 42) u106 106),(R Z1020 u92 92)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R (R Z3024 u27 27) u43 43) u60 60),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u91 Z1378 91),(R u121 Z3150 121),(R u65 Z65 65)⟩,⟨Z572,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z3564,Z572⟩,⟨Z873,(R u57 Z2503 57),Z3878,Z873⟩,⟨Z1115,(R u56 Z2768 56),Z1115,Z1115⟩⟩,⟨⟨Z287,(R Z1495 u94 94),(R Z3234 u64 64),Z287⟩,⟨Z685,(R (R (R (R Z2058 u100 100) u103 103) u112 112) u120 120),Z3651,Z685⟩,⟨Z903,(R Z2592 u122 122),(R (R Z3971 u42 42) u106 106),Z903⟩,⟨(R u71 Z1172 71),(R u56 Z2815 56),(R u71 Z1172 71),(R u71 Z1172 71)⟩⟩,⟨⟨(R u1 Z392 1),(R u91 Z1584 91),Z3319,(R u1 Z392 1)⟩,⟨(R u71 Z749 71),(R u37 Z2278 37),Z3762,(R u71 Z749 71)⟩,⟨(R u91 Z958 91),Z2651,Z4029,(R u91 Z958 91)⟩,⟨Z1213,(R u57 Z2923 57),Z1213,Z1213⟩⟩,⟨⟨Z480,(R Z1631 u64 64),Z3433,Z480⟩,⟨(R Z806 u112 112),Z2365,Z3828,(R Z806 u112 112)⟩,⟨Z1025,(R u101 Z2736 101),Z4160,Z1025⟩,⟨(R u121 (R u91 Z1274 91) 121),(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩⟩⟩,⟨⟨⟨Z87,(R (R (R u91 Z1390 91) u92 92) u123 123),(R (R (R Z3181 u30 30) u58 58) u64 64),Z87⟩,⟨(R Z597 u92 92),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3570,(R Z597 u92 92)⟩,⟨Z879,(R u121 Z2525 121),Z3882,Z879⟩,⟨(R Z1127 u94 94),Z2772,(R Z1127 u94 94),(R Z1127 u94 94)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1553,Z3257,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R Z704 u94 94),(R u107 Z2197 107),Z3663,(R Z704 u94 94)⟩,⟨Z907,Z2616,Z3993,Z907⟩,⟨Z1182,(R (R Z2855 u103 103) u120 120),Z1182,Z1182⟩⟩,⟨⟨(R u65 Z428 65),Z1589,Z3324,(R u65 Z428 65)⟩,⟨Z770,(R u101 Z2307 101),Z3776,Z770⟩,⟨Z991,(R u56 Z2660 56),(R (R Z4070 u42 42) u106 106),Z991⟩,⟨Z1225,(R (R u57 Z2929 57) u58 58),Z1225,Z1225⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z1653 u92 92) u94 94),Z3452,(R Z490 u106 106)⟩,⟨(R Z810 u112 112),(R u48 Z2385 48),Z3832,(R Z810 u112 112)⟩,⟨Z1054,(R u101 Z2746 101),Z1054,Z1054⟩,⟨(R u121 Z1280 121),(R u57 Z3110 57),(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z1313 u30 30) u58 58),(R u57 Z3118 57),(R u65 Z31 65)⟩,⟨(R u107 (R u91 Z529 91) 107),Z1712,Z3512,(R u107 (R u91 Z529 91) 107)⟩,⟨(R u65 Z847 65),(R (R u48 (R Z2456 u40 40) 48) u64 64),Z3866,(R u65 Z847 65)⟩,⟨(R Z1072 u69 69),(R u56 Z2757 56),(R Z1072 u69 69),(R Z1072 u69 69)⟩⟩,⟨⟨Z181,Z1408,(R (R Z3207 u94 94) u122 122),Z181⟩,⟨Z628,Z1905,Z3615,Z628⟩,⟨Z892,Z2560,Z3945,Z892⟩,⟨(R u71 Z1158 71),Z2797,(R u71 Z1158 71),(R u71 Z1158 71)⟩⟩,⟨⟨Z334,Z1563,(R Z3263 u123 123),Z334⟩,⟨(R u71 Z736 71),(R (R u107 Z2219 107) u123 123),Z3739,(R u71 Z736 71)⟩,⟨Z917,(R Z2641 u123 123),(R (R Z4008 u42 42) u106 106),Z917⟩,⟨(R u56 Z1197 56),(R u56 (R Z2882 u40 40) 56),(R u56 Z1197 56),(R u56 Z1197 56)⟩⟩,⟨⟨Z452,(R u91 Z1598 91),Z3335,Z452⟩,⟨(R u48 Z777 48),Z2329,Z3784,(R u48 Z777 48)⟩,⟨Z1003,(R u124 Z2682 124),(R (R Z4134 u42 42) u106 106),Z1003⟩,⟨(R u57 Z1242 57),(R u121 Z2944 121),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z1338 u92 92) u122 122),(R u121 Z3138 121),(R u65 Z62 65)⟩,⟨Z546,(R (R (R Z1762 u97 97) u100 100) u106 106),Z3534,Z546⟩,⟨Z864,(R u57 Z2490 57),Z3875,Z864⟩,⟨(R Z1098 u30 30),(R u56 Z2765 56),(R Z1098 u30 30),(R Z1098 u30 30)⟩⟩,⟨⟨Z261,(R Z1469 u30 30),Z3229,Z261⟩,⟨Z652,(R u101 Z1937 101),Z3619,Z652⟩,⟨Z899,(R Z2588 u122 122),Z3958,Z899⟩,⟨(R u71 Z1167 71),Z2806,(R u71 Z1167 71),(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z366 71),Z1581,(R u124 Z3303 124),(R u71 Z366 71)⟩,⟨(R u71 Z745 71),Z2223,Z3759,(R u71 Z745 71)⟩,⟨(R u91 Z948 91),(R Z2646 u123 123),Z4019,(R u91 Z948 91)⟩,⟨Z1203,(R u57 Z2919 57),Z1203,Z1203⟩⟩,⟨⟨Z472,(R (R Z1628 u30 30) u64 64),Z3384,Z472⟩,⟨Z796,(R u48 Z2345 48),Z3824,Z796⟩,⟨(R Z1021 u92 92),(R u37 Z2710 37),Z4153,(R Z1021 u92 92)⟩,⟨(R u121 Z1268 121),(R u124 Z3095 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u91 Z1381 91),Z3158,(R u65 Z69 65)⟩,⟨Z577,(R (R u36 Z1839 36) u40 40),Z3566,Z577⟩,⟨Z875,(R u121 Z2516 121),Z3879,Z875⟩,⟨(R Z1123 u94 94),(R u56 Z2769 56),(R Z1123 u94 94),(R Z1123 u94 94)⟩⟩,⟨⟨Z289,(R Z1496 u94 94),Z3245,Z289⟩,⟨(R Z701 u94 94),(R (R (R Z2086 u33 33) u42 42) u43 43),Z3653,(R Z701 u94 94)⟩,⟨Z904,(R Z2593 u122 122),Z3981,Z904⟩,⟨(R u71 Z1174 71),(R Z2832 u39 39),(R u71 Z1174 71),(R u71 Z1174 71)⟩⟩,⟨⟨(R u65 Z415 65),(R u91 Z1585 91),Z3321,(R u65 Z415 65)⟩,⟨(R u71 Z751 71),(R u37 Z2285 37),Z3763,(R u71 Z751 71)⟩,⟨(R u91 Z961 91),(R u56 (R u36 Z2653 36) 56),Z4032,(R u91 Z961 91)⟩,⟨Z1219,(R u57 Z2925 57),Z1219,Z1219⟩⟩,⟨⟨Z483,(R (R Z1632 u30 30) u64 64),Z3434,Z483⟩,⟨(R Z807 u112 112),Z2375,Z3829,(R Z807 u112 112)⟩,⟨Z1032,(R u101 Z2738 101),Z4161,Z1032⟩,⟨(R u121 (R u91 Z1276 91) 121),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩⟩⟩,⟨⟨⟨Z141,(R (R (R u91 Z1391 91) u92 92) u123 123),(R (R Z3182 u30 30) u64 64),Z141⟩,⟨(R Z598 u92 92),(R u101 Z1891 101),Z3582,(R Z598 u92 92)⟩,⟨Z882,(R u121 Z2529 121),Z3884,Z882⟩,⟨(R Z1128 u94 94),Z2784,(R Z1128 u94 94),(R Z1128 u94 94)⟩⟩,⟨⟨(R u71 Z320 71),Z1555,(R Z3258 u123 123),(R u71 Z320 71)⟩,⟨(R u7 Z713 7),(R u107 Z2198 107),Z3665,(R u7 Z713 7)⟩,⟨Z908,Z2621,Z3994,Z908⟩,⟨(R u56 Z1189 56),(R (R Z2856 u103 103) u120 120),(R u56 Z1189 56),(R u56 Z1189 56)⟩⟩,⟨⟨Z436,(R u91 Z1590 91),Z3325,Z436⟩,⟨(R u48 Z771 48),(R u101 Z2310 101),Z3778,(R u48 Z771 48)⟩,⟨Z996,(R u36 Z2663 36),Z4073,Z996⟩,⟨(R Z1231 u120 120),(R u121 Z2939 121),(R Z1231 u120 120),(R Z1231 u120 120)⟩⟩,⟨⟨(R Z492 u106 106),(R (R Z1654 u92 92) u94 94),Z3458,(R Z492 u106 106)⟩,⟨Z811,(R u48 Z2392 48),Z3833,Z811⟩,⟨Z1058,Z2748,Z1058,Z1058⟩,⟨Z1288,(R u57 Z3111 57),Z1288,Z1288⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
