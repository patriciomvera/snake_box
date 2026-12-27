import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (lf 548869) (lf 12819226791) (lf 794711) (lf 3326235)) (node (lf 14027071633) (lf 12416524441) (lf 53332555735073) (lf 15033491552)) (node (lf 6375858207) (lf 4362584112) (lf 110016382146554406048989228) (lf 105564659515436)) (node (lf 15369314469) (lf 1925339) (lf 8187953202) (lf 125357748158536))) (node (node (lf 1237127) (lf 62126769446953) (lf 68725987057755) (lf 3342663)) (node (lf 47832447000599) (lf 1581229) (lf 1925283) (lf 105563317338136)) (node (lf 53328528777241) (lf 565315) (lf 8855504637150434525356) (lf 109963377180726)) (node (lf 8486285992611741450374) (lf 1695823) (lf 16980484317) (lf 16107823216))) (node (node (lf 24740957921293) (lf 132504104607889) (lf 121510733455517) (lf 3309933)) (node (lf 101715631349911) (lf 35738356211743) (lf 1071984270166769830) (lf 102265050841116)) (node (lf 106113677861009) (lf 56630687899719) (lf 132507192090799) (lf 117660227125306)) (node (lf 32438613270563) (lf 123709085524113) (lf 141304359002305) (lf 138552827412566))) (node (node (lf 1433759) (lf 34088551759894) (lf 69825364418591) (lf 12214255623)) (node (lf 51129237069837) (lf 140200686117047) (lf 1941739) (lf 102265856147496)) (node (lf 1351717) (lf 128106595131529) (lf 132507192107241) (lf 138551351017536)) (node (lf 8707655931444491223180) (lf 14295793812) (lf 3293443) (lf 139654889193596)))) (node (node (node (lf 1327238) (lf 26941189365801) (lf 696393) (lf 3326245)) (node (lf 1812111379) (lf 549473243359494170) (lf 141302345474209) (lf 15436144742)) (node (lf 14966595743) (lf 4362469408) (lf 132507057873069) (lf 13892943916)) (node (lf 30239321546787) (lf 7315529805) (lf 8389615675) (lf 139651399532616))) (node (node (lf 22541666164741) (lf 97318524526761) (lf 68725987057741) (lf 3293515)) (node (lf 100615985504407) (lf 16980123821) (lf 7248584740) (lf 13892780056)) (node (lf 53330676293657) (lf 55531042054213) (lf 1957999) (lf 117659958689846)) (node (lf 26391030841380) (lf 909391) (lf 69827176546366) (lf 17047347326))) (node (node (lf 112711552868493) (lf 3691405347) (lf 139103322218701) (lf 3342703)) (node (lf 828746454143238280) (lf 34638576148527) (lf 128108608430249) (lf 10469629980)) (node (lf 7084274890716363292816) (lf 1035941177416278150) (lf 140203773485287) (lf 131953878499386)) (node (lf 102815948431523) (lf 5839167571) (lf 141304224686305) (lf 131956428636256))) (node (node (lf 1187857) (lf 104465954168998) (lf 140202833862875) (lf 12886007872)) (node (lf 414348759850450956) (lf 105015911309471) (lf 1941613) (lf 11274936360)) (node (lf 24741763391493) (lf 1044945627757707400) (lf 141303419363505) (lf 14227767363)) (node (lf 4228259887) (lf 6376054807) (lf 3326217) (lf 4228259887)))) (node (node (node (lf 1409392645) (lf 62126769446959) (lf 598041) (lf 3178801)) (node (lf 10182981044251920580612) (lf 1581243) (lf 9445746397716005126304) (lf 16912539772)) (node (lf 12819095703) (lf 106115691389105) (lf 132507057823949) (lf 125355869110316)) (node (lf 88859811120685952352403462) (lf 14832771277) (lf 8255266875) (lf 14362992726))) (node (node (lf 79791760605864921497911300) (lf 132504104607919) (lf 68725718556701) (lf 3195219)) (node (lf 819742003801809030) (lf 16979959965) (lf 1062977070777794724) (lf 125354526933016)) (node (lf 106113677910169) (lf 117111747322053) (lf 69826572574767) (lf 131953610063926)) (node (lf 97318121824393) (lf 1958095) (lf 140754603065566) (lf 126458065109076))) (node (node (lf 253969) (lf 1515669) (lf 121510330736797) (lf 10200743943)) (node (lf 32437539397651) (lf 69823216672815) (lf 132506789159081) (lf 123155772080156)) (node (lf 2886000675) (lf 40136939708425) (lf 9372022478413690945710) (lf 109964048269376)) (node (lf 26941055131685) (lf 1744981) (lf 1157564759124345024) (lf 131956697071716))) (node (node (lf 5435957257) (lf 12953526455) (lf 140202833862815) (lf 1695751)) (node (lf 2214846491) (lf 140200551833775) (lf 68727060930661) (lf 123156577386536)) (node (lf 10773348923200854310916) (lf 876611) (lf 9445818464107210014928) (lf 15435874371)) (node (lf 7449468967) (lf 122609976533143) (lf 3244303) (lf 7449468967)))) (node (node (node (lf 188423) (lf 35737416605713) (lf 14967087323) (lf 3178821)) (node (lf 14295474325) (lf 2072763) (lf 1925349) (lf 92369177608216)) (node (lf 35736342749213) (lf 17248559289) (lf 132507057627309) (lf 139649520484396)) (node (lf 127005875314855) (lf 13758931085) (lf 8389607516) (lf 15302516836))) (node (node (lf 110512261243017) (lf 132503030833297) (lf 123709890978005) (lf 3244383)) (node (lf 2214797335) (lf 35738356244527) (lf 6912786470) (lf 139648178307096)) (node (lf 106113677893785) (lf 116561924391109) (lf 110621361578709332567638062) (lf 12482797626)) (node (lf 8560118009301034123428) (lf 132505178579145) (lf 1153061708313116862) (lf 123159664394326))) (node (node (lf 1433745) (lf 30239992635415) (lf 1826911) (lf 11274616839)) (node (lf 102265185861787) (lf 106115691405471) (lf 7449976939) (lf 138548935098396)) (node (lf 1351843) (lf 110514274869385) (lf 62129789829168) (lf 123158187999296)) (node (lf 486415151055323172) (lf 121510330671253) (lf 3195139) (lf 138553901154406))) (node (node (lf 10805715085) (lf 106115288719513) (lf 9371954918371161129118) (lf 14228185172)) (node (lf 4228112411) (lf 9371806279240076607646) (lf 68726792429645) (lf 138549740404776)) (node (lf 11611185315) (lf 1794253) (lf 9445818464106941382832) (lf 13893173320)) (node (lf 16040468655) (lf 14430027926) (lf 3178773) (lf 16040468655))))) (node (node (node (node (lf 286739) (lf 16040452263) (lf 712777) (lf 3178785)) (node (lf 14027202705) (lf 106115288604825) (lf 436900847076114464) (lf 15301640199)) (node (lf 10805829787) (lf 4362584096) (lf 110016824881924623630434348) (lf 11543273516)) (node (lf 15369347237) (lf 128657491869900) (lf 8523849851) (lf 126457259802696))) (node (node (lf 1368199) (lf 62125695639569) (lf 68725718605909) (lf 3195211)) (node (lf 30238650327059) (lf 1581213) (lf 128658297356450) (lf 10201096216)) (node (lf 35736342732817) (lf 581699) (lf 9298240007368015970476) (lf 12214460470)) (node (lf 8486322024707295297670) (lf 663631) (lf 140754468831452) (lf 16912449615))) (node (node (lf 24740957888517) (lf 7084346957107568115856) (lf 123709890928845) (lf 3211631)) (node (lf 6789122479188201341064) (lf 69823350956087) (lf 132506789404901) (lf 105563585773596)) (node (lf 123705863905425) (lf 98530627489893313900199942) (lf 140203907735783) (lf 123157785346106)) (node (lf 58827831877675) (lf 132505178546321) (lf 141304358904033) (lf 139652339056726))) (node (node (lf 1695903) (lf 105015777091751) (lf 105784551419033653416149022) (lf 12214919222)) (node (lf 144131132739452940) (lf 140200686117039) (lf 1958123) (lf 105564391079976)) (node (lf 24741763391523) (lf 1044949476249747652) (lf 132507192107217) (lf 139650862661696)) (node (lf 1433647) (lf 120960574849172) (lf 3350935) (lf 1433647)))) (node (node (node (lf 1409359877) (lf 35737416622125) (lf 696345) (lf 3211559)) (node (lf 1812127763) (lf 549471593488007194) (lf 1153045214564942032) (lf 16107044871)) (node (lf 10671579287) (lf 12953575609) (lf 139104127639781) (lf 116559775957036)) (node (lf 30239724216359) (lf 6241755205) (lf 8523833451) (lf 14227767375))) (node (node (lf 22541666230281) (lf 132503030849709) (lf 53332555702301) (lf 3342667)) (node (lf 118208171548823) (lf 1417373) (lf 59380406452260) (lf 116558433779736)) (node (lf 53330676293649) (lf 55531042086981) (lf 62129856929895) (lf 123157516910646)) (node (lf 22542538801160) (lf 1712335) (lf 69827176415294) (lf 117661971955796))) (node (node (lf 94568470151309) (lf 3691405331) (lf 123709890863261) (lf 3252619)) (node (lf 828750302635278472) (lf 34638576148511) (lf 132506789388489) (lf 13892812828)) (node (lf 8265006124671624773776) (lf 1035945575865442438) (lf 140203773485231) (lf 138550948364346)) (node (lf 129205167022243) (lf 6107603027) (lf 141304224686273) (lf 138553498501216))) (node (node (lf 3288473613) (lf 104465954168982) (lf 123710025195679) (lf 548871)) (node (lf 14832345243) (lf 140200551866551) (lf 68727060930667) (lf 13892911144)) (node (lf 55528357437477) (lf 1044949476249747592) (lf 132507191877809) (lf 14362001475)) (node (lf 7449485359) (lf 52232641470487) (lf 3326221) (lf 7449485359)))) (node (node (node (lf 2483200005) (lf 35737416605737) (lf 1794139) (lf 3260721)) (node (lf 10537345173) (lf 12953542829) (lf 1153045214564843680) (lf 17046683655)) (node (lf 14966579351) (lf 106115691389089) (lf 132507057823917) (lf 126455380754476)) (node (lf 96218610196643) (lf 15906513101) (lf 2072701) (lf 15033172047))) (node (node (lf 92919001391241) (lf 97318390276241) (lf 68725718491165) (lf 3244381)) (node (lf 963857191877664902) (lf 1135012671697289372) (lf 1892455) (lf 126454038577176)) (node (lf 123705863954585) (lf 125907840344261) (lf 69826438324327) (lf 138550679928886)) (node (lf 128104447402121) (lf 1712209) (lf 140754603065534) (lf 131955623329876))) (node (node (lf 9961593105864873607174) (lf 1351829) (lf 139103053717661) (lf 10201653272)) (node (lf 50031738724379) (lf 69823216672799) (lf 1080992019110461640) (lf 125354795368476)) (node (lf 3422904355) (lf 44535120437257) (lf 1974385) (lf 13893107776)) (node (lf 59926672416811) (lf 5704933445) (lf 1157564758318907584) (lf 138553766936676))) (node (node (lf 3288604689) (lf 12416639145) (lf 140202699612375) (lf 1105999)) (node (lf 2214846487) (lf 140200551833759) (lf 62129722662957) (lf 125355600674856)) (node (lf 95119098552483) (lf 876635) (lf 9445818464107210014896) (lf 16107044931)) (node (lf 7449600047) (lf 14899929286) (lf 3260687) (lf 7449600047)))) (node (node (node (lf 319495) (lf 62126769446957) (lf 14967070875) (lf 3227973)) (node (lf 1237015) (lf 12550774941) (lf 1876131) (lf 94568200896536)) (node (lf 35736342749209) (lf 12953460897) (lf 139104127590605) (lf 102266795671606)) (node (lf 100617059360931) (lf 15906611405) (lf 8389492828) (lf 15435874383))) (node (node (lf 756688309946753158) (lf 106114751733905) (lf 139103322218715) (lf 3277151)) (node (lf 144128933447761928) (lf 35738356244511) (lf 16040911047) (lf 92369446043676)) (node (lf 123705863938201) (lf 125358017413317) (lf 110621361574202983892762670) (lf 109963645616186)) (node (lf 8560118005452542083208) (lf 132506252353741) (lf 140203706269886) (lf 125358687682646))) (node (node (lf 1695889) (lf 34088551858214) (lf 69825498701911) (lf 11275395112)) (node (lf 119857371906203) (lf 140200686117051) (lf 7315742763) (lf 139648446742556)) (node (lf 11476983971) (lf 114912455614601) (lf 508967238280806448) (lf 125357211287616)) (node (lf 486413501586505740) (lf 14765695172) (lf 3227907) (lf 139653412798566))) (node (node (lf 10805715081) (lf 101717107875993) (lf 9371950412022486253726) (lf 14362001415)) (node (lf 6375596059) (lf 1581121) (lf 68726792429613) (lf 139649252048936)) (node (lf 15369281699) (lf 1925325) (lf 9445818463007429755056) (lf 116561655005256)) (node (lf 11745452199) (lf 122060220711062) (lf 3211543) (lf 11745452199))))) (node (node (node (node (lf 9518817198302440767492) (lf 16040583343) (lf 712729) (lf 3277089)) (node (lf 7674638256168252833928) (lf 1531963) (lf 123710025212113) (lf 15301927012)) (node (lf 10805829783) (lf 35738289045536) (lf 132507057873125) (lf 109962706092076)) (node (lf 1026915284316102818) (lf 5436448837) (lf 8389615723) (lf 131954818023496))) (node (node (lf 1630343) (lf 62126769446929) (lf 68725718605853) (lf 3244363)) (node (lf 47832446984211) (lf 2072769) (lf 1876069) (lf 109961363914776)) (node (lf 53330676293661) (lf 680003) (lf 9298226494919463764140) (lf 13893025846)) (node (lf 1384489) (lf 647239) (lf 2089087) (lf 16913129596))) (node (node (lf 42334217805837) (lf 8855234388183685070992) (lf 139103322218709) (lf 3285391)) (node (lf 720660063086346376) (lf 69823350956079) (lf 132506789404873) (lf 10469531676)) (node (lf 123708011454617) (lf 127008023060679) (lf 132507192058031) (lf 125356808634426)) (node (lf 10994736874783114616866) (lf 132506252353681) (lf 141304358904001) (lf 125359358771296))) (node (node (lf 1695919) (lf 105015642742935) (lf 105785658223678075989245982) (lf 12482723847)) (node (lf 414348759850500116) (lf 140200686117023) (lf 16040943787) (lf 11274838056)) (node (lf 55528088969251) (lf 936859236700815496) (lf 132507192107185) (lf 13422362691)) (node (lf 3288719403) (lf 120960574849172) (lf 3178761) (lf 3288719403)))) (node (node (node (lf 2483101701) (lf 35737416622121) (lf 794697) (lf 3326247)) (node (lf 1220629) (lf 12819325083) (lf 1013431976714698912) (lf 16107233392)) (node (lf 12819095707) (lf 12953575601) (lf 139104127639725) (lf 117659287601196)) (node (lf 56628540153895) (lf 7315628109) (lf 8523833435) (lf 14228774996))) (node (node (lf 40134926082057) (lf 106114751783081) (lf 68725987057693) (lf 3244369)) (node (lf 118209782161559) (lf 2072749) (lf 6778552356) (lf 117657945423896)) (node (lf 87046200935750735069642768) (lf 55531042021381) (lf 69826572574823) (lf 125356540198966)) (node (lf 26391030841352) (lf 1695943) (lf 69826371108926) (lf 123159530176596))) (node (node (lf 112160656195725) (lf 3959840803) (lf 139103322218653) (lf 3187075)) (node (lf 828750302635262088) (lf 69823216705591) (lf 132506789388457) (lf 116558702215196)) (node (lf 1335331) (lf 1646665) (lf 140203773452463) (lf 139650460008506)) (node (lf 1053937981860438178) (lf 5704933395) (lf 141304224555201) (lf 139653010145376))) (node (node (lf 2214731785) (lf 101167352037526) (lf 140202833862871) (lf 13422362631)) (node (lf 14832378013) (lf 140200551866543) (lf 68726792478821) (lf 116559507521576)) (node (lf 55528088969221) (lf 1044949476249731208) (lf 141303419347177) (lf 15033172035)) (node (lf 4228243499) (lf 47834326425623) (lf 3162383) (lf 4228243499)))) (node (node (node (lf 4630814725) (lf 26941055115281) (lf 6376104027) (lf 3326257)) (node (lf 117108525703317) (lf 1532077) (lf 1153045214430625952) (lf 17046757502)) (node (lf 14966841503) (lf 141300197744825) (lf 139104396091597) (lf 131952938975276)) (node (lf 100616656707747) (lf 14832738501) (lf 68727664902236) (lf 15034081376))) (node (node (lf 110511187435657) (lf 132503030833321) (lf 105180088500219139439820828) (lf 3277149)) (node (lf 963870386419851398) (lf 1564735) (lf 7382818886) (lf 131951596797976)) (node (lf 123708011454623) (lf 125908377215173) (lf 69826438291503) (lf 139650191573046)) (node (lf 128105521160329) (lf 101553310987325458780586000) (lf 140754602934462) (lf 138552693194836))) (node (node (lf 1187975) (lf 12349374612) (lf 9298167940976811278492) (lf 10469212167)) (node (lf 10404368998033204142098) (lf 106115691405495) (lf 1049465172316979368) (lf 126454307012636)) (node (lf 225203073663139875) (lf 114912455614661) (lf 62129856946225) (lf 116561118134336)) (node (lf 26941055082509) (lf 6241820741) (lf 1157563658807279808) (lf 139653278580836))) (node (node (lf 5436088337) (lf 12416639129) (lf 140202699579551) (lf 1695879)) (node (lf 4228128799) (lf 7084410014100092207262) (lf 68727060930637) (lf 126455112319016)) (node (lf 11342749859) (lf 12175328519692063703106) (lf 8892402629997261095088) (lf 16912449603)) (node (lf 11879702695) (lf 122060220711062) (lf 3293455) (lf 11879702695)))) (node (node (node (lf 581639) (lf 62125695672337) (lf 122060556427418) (lf 3211591)) (node (lf 30238247673875) (lf 16980074669) (lf 1925351) (lf 100065759117336)) (node (lf 53330676293663) (lf 17248559281) (lf 139104127393965) (lf 105565330604086)) (node (lf 127005875298467) (lf 14832738445) (lf 17249050861) (lf 15436734566))) (node (node (lf 900803498022609030) (lf 132504104607913) (lf 123709890977949) (lf 3318163)) (node (lf 88520954929301) (lf 69823350956091) (lf 15503777959) (lf 94568469331996)) (node (lf 123705863938193) (lf 125358554316997) (lf 132507192090855) (lf 13893058618)) (node (lf 8560118009301034123400) (lf 132505178579089) (lf 141304359002353) (lf 126458199326806))) (node (node (lf 1302663) (lf 34088551858198) (lf 69825498701855) (lf 11543085063)) (node (lf 1286173) (lf 106115691372719) (lf 7449960491) (lf 94569274638376)) (node (lf 1368227) (lf 128106595147913) (lf 62129789599792) (lf 126456722931776)) (node (lf 486415151055273996) (lf 120960574849172) (lf 3252619) (lf 138554572243056))) (node (node (lf 11879456905) (lf 12953526441) (lf 1843297) (lf 14362402902)) (node (lf 4228112407) (lf 35738356162593) (lf 59930162339885) (lf 100067101294636)) (node (lf 11611218085) (lf 1794255) (lf 1007699) (lf 117661166649416)) (node (lf 12819226795) (lf 5839167561) (lf 3277079) (lf 12819226795))))) (node (node (node (node (lf 1335431) (lf 1450033) (lf 794709) (lf 3195173)) (node (lf 1543675923) (lf 549473243359494186) (lf 123710025212065) (lf 15435874311)) (node (lf 12819112095) (lf 35738289045536) (lf 139104396091627) (lf 11543371820)) (node (lf 1368103) (lf 6241787981) (lf 8389615707) (lf 138551887888456))) (node (node (lf 1122313) (lf 91882494582086001678942224) (lf 68725987057749) (lf 3260747)) (node (lf 84023517438318590189256710) (lf 12953428125) (lf 7248584772) (lf 10201194520)) (node (lf 35736342700049) (lf 1613893) (lf 9298240007367613317292) (lf 116560447045686)) (node (lf 26940786663461) (lf 778319) (lf 69827176546398) (lf 17046683727))) (node (node (lf 9887797121270329483268) (lf 3959873587) (lf 123709890928797) (lf 3309935)) (node (lf 828750302635278484) (lf 69823350956063) (lf 132506789404841) (lf 109961632350236)) (node (lf 123708011454609) (lf 963883583378350214) (lf 140203907735727) (lf 126456320278586)) (node (lf 10994736881380318609451) (lf 8855378520966094717072) (lf 141304358772929) (lf 126458870415456))) (node (node (lf 927837191354318982) (lf 855785096552431766) (lf 123710025195735) (lf 12483354682)) (node (lf 414348759850500108) (lf 105015911309487) (lf 1925291) (lf 109962437656616)) (node (lf 55528357404707) (lf 8560226109437932765320) (lf 141303419363561) (lf 1695811)) (node (lf 3288719399) (lf 1761367) (lf 3227913) (lf 3288719399)))) (node (node (node (lf 4630585349) (lf 62125695688745) (lf 794649) (lf 3309867)) (node (lf 46731190509587) (lf 104466155389082) (lf 1153045214564941984) (lf 16912449543)) (node (lf 14966579355) (lf 17248559295) (lf 139104396091621) (lf 123156845821996)) (node (lf 88859811084653856798556166) (lf 14027432133) (lf 8523833403) (lf 14362001487))) (node (node (lf 79791760533807327459983364) (lf 132503030849705) (lf 68725718556749) (lf 3342673)) (node (lf 118209782210711) (lf 2072733) (lf 15906709733) (lf 123155503644696)) (node (lf 123705863954589) (lf 97926090784102505085681668) (lf 62129856897071) (lf 126456051843126)) (node (lf 26391030824968) (lf 1827023) (lf 140203773386943) (lf 125358553464916))) (node (node (lf 112161730035853) (lf 3959840787) (lf 139103053717709) (lf 3219847)) (node (lf 32437673631771) (lf 69823216705567) (lf 128108474212521) (lf 117658213859356)) (node (lf 2617548835) (lf 44535120453701) (lf 8855513644349823500462) (lf 12885450816)) (node (lf 1417261) (lf 102157552558725185994768402) (lf 141303419248833) (lf 126459138850916))) (node (node (lf 3288473609) (lf 855785096552431766) (lf 123710025162911) (lf 13422878792)) (node (lf 121506572181645) (lf 140200551866527) (lf 68726792478765) (lf 117659019165736)) (node (lf 55528357404677) (lf 630851) (lf 132507057856721) (lf 15301640259)) (node (lf 4228243495) (lf 52232641372183) (lf 3211535) (lf 4228243495)))) (node (node (node (lf 73735) (lf 62125695672361) (lf 6241869851) (lf 3350935)) (node (lf 14295441557) (lf 1532061) (lf 1892581) (lf 85772107743256)) (node (lf 1318945) (lf 141300197744817) (lf 139104396091565) (lf 138550008840236)) (node (lf 100617059377319) (lf 15906480325) (lf 8389607532) (lf 15301640271))) (node (node (lf 110512261177481) (lf 132504104607917) (lf 105181121517887267174711324) (lf 3211615)) (node (lf 1253401) (lf 35738356244535) (lf 7382818854) (lf 138548666662936)) (node (lf 88521223381137) (lf 125908377247941) (lf 110620845065368920025317422) (lf 105565599039546)) (node (lf 6789194545579406164104) (lf 123709085556937) (lf 1153061708313116862) (lf 139652204838996))) (node (node (lf 1302673) (lf 1499191) (lf 9298154428528259072156) (lf 10470088732)) (node (lf 10404369013426501148690) (lf 106115691405487) (lf 1925227) (lf 131951865233436)) (node (lf 11208532131) (lf 128106595147973) (lf 62129789829200) (lf 117660629778496)) (node (lf 59926672416805) (lf 414377900465750036) (lf 3162371) (lf 131956831289446))) (node (node (lf 5436219409) (lf 106115288719529) (lf 8265145767599913156766) (lf 14227767303)) (node (lf 6375612447) (lf 9371810785588751483038) (lf 68727060930605) (lf 131952670539816)) (node (lf 125905424130211) (lf 1695949) (lf 9445818464107209818288) (lf 17046683715)) (node (lf 12819243183) (lf 14899929238) (lf 3326223) (lf 12819243183)))) (node (node (node (lf 1122439) (lf 35737416572945) (lf 1810525) (lf 3227975)) (node (lf 30238650343447) (lf 16980074653) (lf 1892515) (lf 102264782405656)) (node (lf 35736342732825) (lf 9445602264933327044768) (lf 9298240007368016167084) (lf 12214362166)) (node (lf 6715398561535624495238) (lf 8707854109071898083468) (lf 17249050845) (lf 16107044943))) (node (node (lf 900812294115631238) (lf 132503030800529) (lf 139103053766869) (lf 3342687)) (node (lf 88520954929289) (lf 35738356211759) (lf 131407143297191) (lf 100066027552796)) (node (lf 123708011454621) (lf 1630279) (lf 140203907735787) (lf 116560715481146)) (node (lf 8560118009301034107016) (lf 132506252353737) (lf 141304359002337) (lf 131955757547606))) (node (node (lf 1433735) (lf 30239925518358) (lf 69825364451415) (lf 11543830572)) (node (lf 51129505521691) (lf 106115691372703) (lf 16040960235) (lf 100066832859176)) (node (lf 1400995) (lf 114912455598217) (lf 62129655382064) (lf 131954281152576)) (node (lf 11879686315) (lf 14765695124) (lf 3285391) (lf 139654083887216))) (node (node (lf 14026940553) (lf 12953526425) (lf 6510338081) (lf 15033171975)) (node (lf 6375596055) (lf 35738289045536) (lf 68726792233005) (lf 102266124582956)) (node (lf 125905692598437) (lf 1925327) (lf 1007667) (lf 123158724870216)) (node (lf 16040452267) (lf 712789) (lf 3326231) (lf 16040452267))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29e00c80a692530bac2dd403f803e00fa01dc01f007500f600f803c878f0eac1e340b5804202d2058c0210161068601181a08a9f0ec42a7419f8046067a0d1c02303451fae49487ea88f30ebc23c447b875e11ea23bc3af08ed15461d88550923b07fc48e4821804220824d4c5c7134f11b424745f38be6014a2ecc5d90009269622c891a934711a42da464588da0efc245422b847208ac033462388b216aa309c3750a6e188c32786428c0b184c32286049343252438c499f88b20fca4cec3ff08161ab24cdc0af04d5266613c826a932f10642da499588161ae2493c27b124d264e20586a0932302b41fa498f91f20332133c0210046099a333c73d0ccd2636205869e931700e40664989883e21e24c3c53f0b6526162c18594924b09e4492498387220e6c2bb498188121c124bfc4df0b6525f616d85b892f71024390497988c2117c4154977867e0fe24bac5290b75180e301805292e71024203877e8c0717b4326860282ff144c0bf84b092e3102c34d496f88161aa24b6c5490b6525ae1d783ab092525a6010801f1085259e1fa87908c0f193c30345f38c8a17ca4b2c3ef0971258e203896188161aba494c4071251257e28c857692bb13a44adc41f0b3525661ff870c92af13142a1857892ab037422b49538a7e14242bb480f901e1d5a4a8c41f1291253e1d883ad0981253634480089027204c49a494b8af215ec1cd84df070525262c18598928f10641f949458072032a4a1c39507220d8a4a0c2df05ba019a49fc3ff0f7d24f61ff87ba927711b41f948638476218a49cc2f105e6019a462c46d118924de05680ca926b00cc042493388121d42498c3bf08da124a497c2f3124924b61d883ab0af124ae27d84f70fa120c61358269004220c2494c3ff0f71249e134819700ce2496054826a924713dc2cd4921892e1ef2333c66700cd247e04d845907ed247627281cc9237160c2d545d78c9a175c002461b8c96186a48cc1e704b5245e01c81bc8bcf192c2f3486784ee219a48ac589122710b42cc462b8c560dd2488c2b7120d243e21f841c90db09b4135820110d924361ac83e09217065c134409f813e02742ee49098652129a059c1950165241e050825c920b14a42bb490389e2165a2f7c5ef00a524061a084b491ff066413446258c4a0dd247ec11f060523ee05683f891f3009c0d748f789e612a247ac221061123ce056826a91e302b413d826a817f02fc0db48ef89a215ea31ac19504d1189e0b481ae8bbf18d41ba85df0c4d23b604d88808593062c164825a902b04cc40a48eb815a09b2474c18d04b5239e27b87f691cb006400d825e91c706340d448e1831a06aa46fc14104760a0c18f48dd866e0f6a46dc53f11b3141c2b848d7822e0c0a46ac2c30601234e36986578cae033a468c22f00cd233e24f8008919b125c36a43f187e20d92465c2410462019a464c3c300cd231e28a8382918b02b41fb48c3868a0fca460c40f0d2d13260568880868f0d2c2648346917f160c2cb410d821a036245ec4d9094d22ee2c78286917315fc2d548b78f6617243d648b58a8e08bc2bc48b3859a0972458c34507f522be31183749127026444948ad83020952455c2ed05de019a454c5bf114f11b42da48a5859a1d8a451c095112516de2db87a885b30fe433e42d785ae0b6222dc45b0b55228627d859a913f222419e489d876e125244dc44d0276213244cc2e305ca019a44bc1bd02ae06fa44ac2eb04d5224e22983de912305dc0dd488f880e1bb2446c3950679217e42f86b0911705f411a81be9003168c24c880091130e5c1ca85a2910f143c2d148858a8616ca441c7f104a922061a283f890ff160c43ec4fb0b2d21ee21888798b12166243bc4ad0eb521d61ff875690e70b842d94871832a002216cc2d900cd21be011800890cf065c433486d820e019a435c669019d21a60ca826c90cf0b74133486587560eb41b54863845a019a430c36b06d20e3c19e485f892e1aca346c68d0011217633487f090b7107c1ef48598cb6033a32fc65f0011215e19a809707c1215635888538ca6033a428c3bf06d5213e33c878d00cd21361df8494909719a400448498cce0022423c5bf0eb1211619d83e5812e0f92421c1450195210637181450de120fe13f82810dc520f604b80c89077133c1408181037520e63e287d50f7611b42d84837847a15e241ac10f01b520ce1ca833a9063055c004482f859a16aa416c49b0f0120ae02983750bde193c311482987021152059c26904da04440594827864e0f82412c44707bd208e22283de9043042c058481f823e0c2240ec4050ef9206e17085b490330ffc3be48178862166240ac14300cd1fe617087f890270e7402745f7847a04c418f45e380a6178c2fb47f985060b9411e806700661fe2408c4fb0951203e1e48580901b04a4181480b8872110c1c14809878a1242403c16b0951201633780cf89360022021c0e901ca010c06880cf0bbb001402985d90c9e17ba2edc0050bba176a401c09b04b9200621d844907051ffe02b805905e91ff600283750bb6192c31247fb888a168a3fcc1bd037e055c0d147f78b12165a308c053044e17b432686108feb04f409780668fe7151c2d947f182ea00223f7c18d096d1fb6200840f0d591fae3d584010f591fa619a83da8fcf1ca4200872a8fcb0adc3f1c21b0601) (q (ReplayFast.packedGroup 6 0x85c471495f8492092c2ec423984720ef44af4a8b866a0f82544c2a30d812a1e2a585b2950b0ad4503460189f6201a26dc17913590356143828909b60354300862a94df088440f4a5782f21a32525c247059a23a251ec79314dd26a63e6884d0f1126363bf83450f71227624b862789362532213c98d0c4e162452b889d0ca61aac35484270812258c4ce8a3d092a123c35286b908b211bc1e08067105e1a74138894104d207d418f44278d5616243508599084e1abc51e848f0d72116450840f1857603c4181489d94ae189c2058a8514961624208840f080a1dec3d687ab113a123c4d4845908ce1edc52185a70a5a12743d84a858816295c3aa8a4b0442103c20287ad0f56123c23689f10f6d2a0e1e58580950309342c040f181e20a2229dc53b0ab929fe0f586128593091c1644a798a7e16c24eec09b13b9295e52b898d931a1cfa52fc20d058a0c0252bc62714ae1aac53c8a5e87ab0f54253432d865a05b42564a7994f21ad42e7896294f316242cb859909ee10c452e4a5f8d421a9c32886a30b12286c2cb8599084e0e3421186af14f21ad42e186b9057a297c181830109b2286410f882a94f316242cb84f110a9295e3138a5708161ecc53c85cf147d29f612388e894f31e2c3b486770b121d5450d8a1d14da165c2cc85e3071a29e43158421082a1eb42e187b714f70af448d4a798eaa16242cb84d914be1edc2e18a3e94ef0b342d445018a0229d61ba864094e7298c3e2486b90d61d6a538c6930eee20aa537c67f0eda20aa536c21f14d7049c1844a698da20aac3874a678936192a532c49b0d19298e24d89ac94c31f443e285c30fa9297e15e85a894af189c52b840b0eaa16242cb84f705421c2a2efc4110ef510d62ef843494bb0a8c15086bc94b710bc27a859494b301d42af48e591ca198252bc5530b260bec11085d50ba2102c20287ab08da12341d983010aba0ad44ba4a2b8f2e1dbc341882a8c4f28ac3134a5584361b72313c6ed08161a620b1c52b096900a60b185db0052189a0b1c163031206a2529c24704b928ae5158a518d6e102c3da4a4f82360c0a0a7c1af029e06b2526c27105c209a2524c4a1135529063d28382945728ac39f86ab148229243554a4b8f661044207877b109a1eb2524ca490f6e103c3d68405091e11b43d54a418e7e29043db8a49854a0ab43aa8a290e15291e15e8a4584420c02521c78d070529062df8a3f881e1eb2515ca2b08161a7c51f82a5055a1a84514869a947f1ae451ec963134e2672463ca37118d28ee4ff85150ebd28e61dd8490946b145c28e8a34946f143c28d8a358f420e0a463c7d10f32231a519c6d70a1e1b4a518c21704421c02515ca2b13190b4e16982d10bdd28be0b284a89457102c51586a10b9a258a515ca2b0d6a17244b14a2d824a0c0a509c24f142528ae51582bd0b1e283c2d586b308b210244ce88c30d4928ae35c85bf12c500360d4800d035905360a688ae94530af44ed4325864a091c38f4a27854a0abc3614a258b8217343e64847908e1d8a511ca210fbe17243e64a218b7e16f43e44a1f855a0abc35e4a1d82360aec1814a1b841a0ae41804a1981ea03dc2d54a1787520e9c2d34325864a160250ac32d0bb1284e1e6858086d31bac1c1403b86d20d8c03f803a94230af42d54a0f857a27d2506c49b1355282e38b8a0982f226aa503c18704d1281629685a694070af447e4a018ab20ad429485b293ff1d4c1c149fd858a0b1c2f049fb8b1e0af422d49f98252047c36849f78b1e116a4fac58f13dd27ce19384ac93e30af418049ef8a5a16a24f6c18d09710ca619484ac93d70ecc2af41c1838205524f4c0290355010610a804103b9279e38488c70e292796300863e93c71f6424f89aa93c31acc24f88ae93bf026c45949dd867e0fd24edc2130601276610b855e93af06240b181aa93ab05ac47b49d389d212a24e8c0570489273e0b581ae81cb10b409280e4939b0844275882a9397160c48d83030602166407b841508c601cc2f1863e93931e5420786a8937b26f43ca49c78ef210343ca49c5915e101432749c38e56103c34e49c18fda1ee420286ae937f1f3420087c2937b10043c849bb8d7226e62088788903b26e440e86a49373100c20886ac936f26d435784110efd26d6207840d0d4926ce175828e836b00d41e18084836706cc0da826893631bcc27886f6935f166c2cb84250866161431247f985c61fe24d6c681001126ae3488008915f194c00446798cc60022339c6790011193e33e80088c9b1a14004464b8d2a002231ec65b001118c63378008868f0eb41a346298ce6002230fc02500110d2e1d6834a86930eb41a446178cea00221a1c3a506460d0a30ac6170c29183630b860c8c13185c30446018c2e18022ffc6170bfd17ae30b85ea8bd3185c2f443758c7a0dd2029c63d00a5001631e80048beb192c30f43cf8c9e0f3a2f8c64f115d176632785d88bdb19342f643cf8c620f3a1bac62906e9014e2fa80528bdb17b402945e18be2014a002c5e10009252e496894a813f006404f46138752184a2fbc2830bed236e2de88da9167091c459483b807220ea0c8c01b0321063e00d818e879f0c941e74539875214e229bc3a90a6d14ee1d4853a88cb0e9c2324463874e118a197c321065d00c600b8030805f005c0174343803a0d0a1dac3a30769) (ReplayFast.packedGroup 6 0x169a480c4d909da1e6426584c30ef224043ce49798b320e343b38671074216ac2d489cb09b225e25afc3ab075e0c2408b848c937b090c3d083ab075e0ec42e1857716be16e24b3c31b12ce26f4375837d06fe0ddc5b28303060204941098af505561c225b2c7a9075e0ec45bb412b8256178a4fbc297169126f63d0847d12df13444e3496788fa0c6c3d083ad075e271c4de89c907ea131426884af01361e743758725058616760c682608637090c3d083ab07621d4c18d86eb09a208f42bb85cf138d0c6e3a982430f420eac1d8859d12ce1e542e7857713ee1e944b7831a93ef08dc38485cf13ee1e6427d8b6493ef1c941d884cb09861de43ce818d13ee1ea456d84030f212de615287a493ef0a445ac873c92cf1e843a9859d06fe0df41bb896705222d224b3c72512ce1ea42e28af092cf0eb41d782cd116627dc4b3459d8ea616745b8c6a916d70eb41d78b6a86370eac1d7831b092116763d084af0b9e2df22b6c3ad075e2642257c3ad075e2dfa121c243095e16742b64acd891625be5be844512dd25f649d879092cf026c4b342438ada090c2cec4e90f420df42ce8a2516e229c2496c4e9117d16763cc84e9100e1c22121c56d034a13a43d0837d00ca016c289850b0e121e942ce8753048624b45bc82130ece19c41d085c30f2a165c5ba8acd0e49167645f87a90b8a25f42ce4b81880a26f45be86a896ff26444de4b7d828a25aa5bdc2bd06052dd61be837f075e0ddc1d885890b062d2449487a896cb165c2c18b6496d31de41d683af08062da22b6c7a10ada0df45128a7109d22dc614a859d8fee1cf2043c08704bd15b637584e90f4216742b68b750f4a2dc42e18b79917e1ea25bac7a10b3a15b42e48b71938e27245b7c03910c916de10c882a8b3b1e841bf83770b3a1d4c5b782a50a4916763d0859d09d20df41bf8b710f32231c28884cd125a081c2db4b718e120dfc1bb84a50a4a0bec274829916e21c940ca86168b3b1c242ce8b7496ef0ad42dd4b7586fe0ddc2928b738936185a2dbc3af07620c0445f82b50b6d16761be837f118e0a6415284e900ca018c2ce8b710e4a09cc57882f704d12dc639e875300ca018c1d783b104ae091c15b82f50b721ea42c7828706020744254496f92de1e325b7c4cd047a24b24bec3af076225f25b6c24b013a097a5b5c40516d30fcc3c84b018f1a1024580877896cf0fcc4de4b6595e21ea25b1c795085a2bd25acc24716b12d8608b830696bf081c5aec2b50601247e48f85aa96b713c44c2445b8b06116a5acc2cd04b520a61bd8828871f0e3c1ee43938af20e4c2b94b57894a2a525aac4070e4d2d4e2d581f30b4d2d460298646969f1f54161872c969b13e455ec4290b35188659488ce8a2314442828a408bd300bc2f486208c07180c0964ab7917223a2538c5190a122902293c43f0b4502ce00380b28a3f147c1bd8526946f089455b45dd803617724bcc3a712f11e9e3d38a7090db2ca44364a3585e62af20e0c24d03811fce2e287f293cf279c512c50d1469142e2858a36908f28944234b4b8e120e0a5a4c73d07050d1e0128346869700941a54349804a0d220b1c34302c52d1e02b8033016a032a5a2c7a907052d0e1c783c6968301d4039855a967f008401283f8967b18d43264b3b82ea253259cc635115d2cde43f86b6966b09b40888268966713a42b94b3189f6129a597c2eb0b652cb6590826c9657256c1ef483390660f82594c021004609b2593c19705e209a2592c16104a92c8e1348b21804621c258fc4f7117d2c7616285350b512c6e0dc8195115d2c661cb857a962f05d44574b1582ea193a589c1750cbd2c460ba864a961f0abc35f4b0d82ea26b21b3c36716170e5c19e4b098eaa086c38546158c2a18aa583c17513551fce17187f2960b06543274b03832a26b2580c37707560eb419e836295ff00e40df4afd806e06fa57dc19d04d92be601f80ca95ef06e403e81ba9227160c4894af58d960e0a579c3ad075e0fea578c3b1075e16c2577c58509da165a576c187036d2bae55783da84df02a41374ac5884a2b12439c53f10e52ba627884a895cf27cc1ee4ae5881e1d0a571c4050e812b86066810501912b7e2de888495bb150c56d4957847a09f40dc48c9877e15e2038c95715b22322037c06f00e2157a56dc46d0b8616c2566cad715b616642cd858509fe2b3256dc42108522b0256cc5430b6204542d94ad78b0a13bc2cb4ad589e222fa569c6ff09f61d124e6c22509ea27322eec18b0312177255cc41f15712b4622387e892ef097c25c809b12ed2b3e278859a8983088446a419f8a862214260849f0402067a412c09910492b365628ac09597125c564c49b03452b1e2108ac58b0e1662561c4f50b352b061808309153a0afc095882a957f087c0958308957b04141354abb858a0b1c4154ab9864e0f8a55ac4eb15692ade10889cd10562ad62c285968307025c0c18254940f281c0d64ab381320f7a558c09704a92abe19384a6955b14b425a4aab812e0f7a554c58b0b1a20aa553c43f07bd2a962bd857103f21542551c4f30ab102ce13980b29543138c2d9483390660f7a54fc88906752a7616081fb823a0c0a0e6c1fb02b60732468c23f11a12a6e08280b095330efc1b64a97812a0f7a54ac33b07b52a4e21c8469091d2a462bf85a8951f09d41364a8d82d6))) (q (ReplayFast.packedGroup 6 0x2e7a5ccc07b173911e65d0809717522e842598b9908f22e6c200874117460aac514870c97332ea45d084b308f20abc5cc4ba9974a025c5d04ba7866a132c1b14ba584ea0a6403d829708022e8e3e089130d9d2e8613a87eb173f02b41fc80ad0c3e0574136407b815a0324063807b095d2e76200875688f302b423c4b9b88021bba5cccb4f024a2dec200874088f30fe41a483f707be0f8420c835908f204240624b97856a0c0a5cac4010d9d016e02d86cc88ff16ac23f83029727126c3274b9189320e0a5c7c6430a712e360b981b7045208cc0334b8b86060c04039820b0c052e260ba8672970f0a5c3a54b85962a0952437c83b112221ba5c1c8690ce52cb6056827b16592e060e984a896ff163c5084b7d89361f125bcc17b13592dde1808303043e180a5bac34907f52dce036860296e30d043634b6f824a2da24b7c01f12dd2dae5628ad716d218ac08c81230bc52d9e156829916ce1c3a5b4c2130611116e22d84070f552d9e51487428c4309d431049fd843e27f25b2c119024617825b1c29b0e852d8614d871896bf1cfc5a9c29b0e152d3e36789fb0d812d263e089fb0e9517e638689fb0dfd175e2eb85f896032d4c30985a695e709ec056886912992bc620387b0959b10243934a9f899210343734a3b947616d2490c9210f752966206877a948f12741c14a3b88ea019a25ec0ad07f212f41364131828204c403349f7806a03324e4c4730b61084615f8211060125e613d8978938f15c40418572937b25d42ad497d80ce1b2c4cd497996521b2c30b4891832a224209bc035026d25be01a8066826f04dc066496b88ee16ea4b3c4d914fd253e3ae849f1095250623985b49193134446449398b7e16c22efc40b0bbd249e20587aa92030bac453415b82b61f1a468c6270f9d232e227838291570f4402d806291330d8c436c3310705219605b89c0871f0e3c24a486385c20b94058451b8892146a40ac3370705202e20787ca900314fc1c1451b8a36168a3fcc40b0dd91fd656e83488f53150c26285708ea71d4c39b47a5893e2cfc004479d8ebe141c51d479988161eda3cac6cb0b6a16cc23a87918a8e019a3b3c34907e511363d6844d0d991d4e14d87008e7b125c5a7403d807a218a392c03d101501c601e80708e1300f44684383807a0e0a375c03d12811b2e01e89388ceb00f44554671807a226230bc03d124d08ae01e822a895f00f443643eb807a232a1d8c03d10010ebe01e881485af00f416b43ad807a1fe2033c03d00cd0e8601e87f486ff2a7c1ed4377893e19ca121c49f0d19056e24f89ac80cb12743ec40638f6a1b6422884411481016e229843f089e2bd201ec06500c6090c3a9803d0e4a0e8417a873d06ee0adc123825d0136163c2d58af307d61e4201ec05b0f4a00f414c873c807b00f43a9815b04e6016c3d282ad0e12086c14283ad06fe1ea457885bf0f2a049415786ca875b1cf43a9803d00ca018c2d28a0f05ee12bc3ce43ab856e0c021d0c05b05321e921bfc305056a0af41bbc6170f51090e5bc805b86fe1ea41218753075a016c2e3837712f90dfe5b9803d15aa1e621bec03910650dde1f3824317021d4a121c2430e4a2dcc3cc803d09e21d9c33883a10b2e15fc2c28587094e0ddc2cd838b057e0b0451b882b14b20c220adc15b0dd50dde01e84f104861c943b38671074209741808303094e166c079822504220e2c4154243848600f45ba890282b700f41bb872502b61d4c1108a4511aa2d920adc15b007a0a44150873d11ce1c221bbc03d10ca1d4c110815b16ea164c2a9837d06fe0eac1d78377076224043848675169224a42e883090b32045c20f849105362d8a33ac8650ea600f41d783b1148a291c15a8674920300f42b6815a90cb056c5ba803d054215b4384478d89ea1de6219859a87d70fac2c044af895e09a233ac5bb0f5115b627b859682b71e940ad875307560ebc33a87950b9a2b320adc7a502b60ad430b856d0f511aa606e80da8adb0dfc1be8377057a0a645a4415b8f4a1de4392815b007a08841d583af16d61aa42b6879107fe1e342228b6109191e86123825a8ef31e9433a87950ef21ea42df8af08ef3130401e467588fa016a30bc3af076216ea257c19d0c2d06160ac818484872dcc3cc403d96e200f433a8243019e2c02121c2430dd62dbc5b4424387620eac12187a10aea081c1d683af07e61e44201877910ca009c0d681af030e05844a7879d012e0634392831b84ea095202dc3ad075e2d9a01ec31b007a1e9402d83ab04860ec43d085c90aee081c184811712d5016e01e84af00b518fe15b8a2c895f0ab43d2405b8f42016c3d0831b0e1218fc375816b095d18fe4b787a0895f271c4e484c509a212bc3ce86eb0e4a084c471415b895e272202dc7990996271a01ec31b12ce1e5401e87250ece19c41d089bd0f52160c16188d50b5616a445f8949060613640f5838d082a2864039882a807b259c18d8b750f42090c02d83770c7e1bac26684d104e61e643bc890110fa1c240be8255055610243c68097007a013430b81b702b60782480c4cd0f3208d443e87088c7f2dd43ca87a106fa0dfc1bb8599137a1ea431f878d08622bd41558709145227da31fca5f16ea165c2cc838d083e1e543b3867107420df41bf837716be087c4bc82c70bc618fc5598af5158a20ac26c890108c6) (q (ReplayFast.packedGroup 6 0x13443848afd00cd2f460ca81b8979f11242d14bcd8276024c0664bcb81560fda5e4c34b10a12c2e01c84d1077e172454c8b0b067a0dec55243af89a200e40dd81bf03ea1c241d780ab01952a8e10d8aa2978f0ebc0654bc5953e2f0e1ff87bc97830a6439d4bbf90b6206401c83ff096627bc5dd491f8246247a5dac3ff0f810d6e0568b2904d62a3c14c8201075e0bdc065846f13220d6c5da43b18a1e17241d84bbd8f021b1c43f82ab0e092eee1a587bf10a313444284bb9869226443be49bf8d76024c4df8254962f0c8c25a48719652102435284d110e22cd43848b1703712ede2118598976b12342cf849297671b8414b86ba937f06044df4bb185662e7e049825496cf2d8c3a582ad0dfd2d8e14c8b6682af055c32f4b138d3e0a5434d496392c62b260be8b1292c7258c36e49f193f20c0a42dc5a505f6216a4e7c73304e61be24b1c1790c79232e38888a38936197a289c5130af5216e02d89628f732cd438481b68c870a6c35f45b78426273a28ec51d13fd14ee56b85b688c3186c19743d3881e258c355405b87a6025c42d805b08c21f841e980970a761f542cc859b0b1213ec2fec74d052a1c6229dc7cd081a2a2c3c4446180b61f34230840701921eda29ac2811159118602d87630f9a1bec15786db024a0ab45b4871888b7190c29d43d380b61f3409bc4070f6d016e02d80c908c20f4c3ac845b0e56016c3e587ad07fe25cc01c8281026e1b440f1c431129104de16186810cfe1e4c09b81e313950f4e22d84610e56016c3ac83d30502025c1618b9f11ae03321e9c4610f5a1d6422d805b0e560b0c14c8743048e25cc156870f0a6a1f142c7858111760f4c18081d3094d14d6123883b030e096a260c21b13e1118602d80c908c111fe0ae81ba81930a04064446188b6101c393875508c211fc3da4137812604dc570806688c3232c203875505860abc51686cc88bb12cc56443a787520e9c2d6417782ee19e202dc45b00b61cac3ac853511461f2c37882c313b602dc3c9876d0cfe1bc423c87c70b060b0c26084970f8a16a422e8ac50b2e0c044a48aef071a29fa22ec2c31236116438780b70f261db433f84790f8e125c368845d0f7211842fe8b6288bb025c22e48a380b6228c4b2c2ad0e1d228e02d87590de2116c39588818586276a29ac05b016e1e4c3b6867f08b61cac37887590f5a11e43e387eb0eb20b0c476897288f30b0c2ec853480b7016c23c88810d86244c3b0488180b62e7402d845b0e3a220416682990e6d220622d871d053222e439b47e7881a1d4223cc05b1102228c3b0809508f111764b2883280b7116c22e805b0fce100423f87c0975f1004386445d9102016c22e8bad0df1117602d888108b602dc5d7845d1762037448987d9012e0f7c1f08829072a290420c83f3068a0f325d8cbb108fe1b625d8cbb1016e117404b82c3106623b43e787d910fe0aac3894bb1892e02dc22e847f0fb12ebe3998bad812e11e202dc88108b6016c36f82c3114628b435d405b88b6220405b8bad0586117451688a30daa025c02d4bad91461afc0928b6917570ab437e4ba188021f0222ec2c30bb2117223fc583058611fa1e6c40d0f0d0f261e483cd014d2d56156870a956f0ab438a4a9181560fd253ac50714851d9e2598766911f141c4f348818fe2220444741e783ce07ac4cfca9104b5220646580b7080e22043f5491f84320c1a440c3e71102267a45cc58f123e22ca440c2c3110211644b28a58910322e412e809b110229624cfc45d0f6125961a288b101362592476c34511da259612e899f1171232e22d8b54887f12a4256832b14ea140a130c43f119504ae10f8123060d047608e812a8033006400d82608bfb0b245bb407580ea180a2ecc18d156e25942ce4535858606344748ab70b3a1fbc124824b01fe14d405385fb0bfa2e842ec45dd84b6097405285dc975305ec4a6445d858611725d2c2c3057a1c6a22ec18d11d216743f784b9049622e400c83a90a6a0c8c22e80a70bf617f44af8ba18be6087c00649bf82f618f222dcba108b609d404b807b137d2e8e04a8a8a86bb0d741a44ba188b61edc22d84070f9921be13d80c9973e03223f8c4070ea9116e22d827b0fe2007c5cf88cf10dd2e7e01c8b9b812e09540c0883290df116c3f88039069223ec3f547f188b609ec5cd80c9812e032412a80210fe12186430827b10dd2e6e22d8b2d0fd52d3e00f80c8897b134425e4b4988021eea54fc0ad11f6253e434861e8c431aec30086bc8bf3025c41944bd87860daa22fc2b513b5116e22f845b0c421f1a22dc45b08be253a22dc45b08be09d404b8af1097a1faa22dc45b1736116c22f8a9f0de9116e5d2827500f617e45a484071292107c1ef845b057a1cfa2fcc2af169e0ab40928b690bf12d9e14a871688f3216c4a4405b87a2127402d83de88bf11e4378875908be2d9c3a18093012e1b443d68a2910f61c3c15687ca96cf11e43ac845f04ea025c3d683ff0cfe1e4c3dc80ad053209ac3e582b50b062c744e5445f8de22d943dc8b9f0e86163c15e8ba1163a16ac2d48b670602117c23085330f96087c4a4843314792e8605b87930cfe0af42c78b1d0b5611845bb4b9f8de219fc3b6879305321f2c2c18b1d052e1b442cb8949071a2dac14a870e96cb09d403d49fd94be2d9418189fd061111e623c8b9d04ea) (ReplayFast.packedGroup 6 0x1bf440b8642911700e444548618d561adc15e869f10fe1a6c0f1886096c7078c35b42c7858e1e0459bc4090f5d2b3616182b50d6e1ed43998275003a0b9c5b142c785860b1c5668720858f2cdc15e82c7178b1cfc5dfc2950e150b1e1ff82c6977b2fb437042c7856a2eec54282c6977710243524b3785862a7c59b8b8710fe1cca5c3c2b5150a0ffc1634b638fb22fb437c42c7857a0ad45b182c70f812d8e34f8a850e812a7e43f87b4950b09d44794a8190da0f6a51ec383142f1284004403b866a00ea509c52d1545283627c8a3c940f09441ef49fd8d760aac36e402f852e00ba4dfc02d0b6d259e3bd89cb0f090fee1fd8821083923fe45f8949071a10544b34421884213be27f84ef0c55233626c84b4879f118c1e786368f4b0fcc3d2834890e302cc004485f904a1b523dcc8250dad1e5e27c8aba8caf087c1f7462184f600e447888ff1791090e12187d68c1b0a6c36640d5871a03522f3c3ff0992127c30f88fb0c9d13265e286f485cf278417387d907fe10243e084c90f0d10fe54281a885cf216c23e81e3087e179c24b82e68bcf0a5c466443f83c6160c42d847d058e10fc3cb8620887f160c43f843f0556160c50b86550bce1b0221fca170dfe19742f342e78e8e0af450d8bea858f078c21f81e3052e21fc017c2950d790076306801d005e217c37c402f8c1a00744e5885b058e00bc17387b9137e060412a80930cad1ee600e89cb10b60004163802f09661ee4596834b05d210245de47b98dd2196437082bd0c2d0b9e306801d05cd0b1e259858f0b060b1c3a542e989a21ee2017c2e7102e1be43a582bd005d0b9e259885b13960b1e1ff8409029e02b459688f316521b9c17382e912de2f1a0a7c6ef0efa00e45dd402f965a10245df401d803a21c452f885b08fa285c017814f03222a7c15589db0cb9053e52f82c7057a1b0404982ab04aa1bfc0b0821316d2005c0d7402f94be216c23e8295052e1af410989db16d20ad41638017140d007600e858f0b061d2c14a871713b60ad40a7401d803a205c506401d805e0074438c58f0b0614ce5c386d8803b00bc42d847d142e007429986218d061d142f3c2bd032114ce50b801b03220af43a586c10c020aac37f401d805e007421fc2970da500760d28297087e1b6200dc01d003612e221fc295052e1882017c43f0b1e160c3a5868f0f461f4c4fe85e7005e2d8a21fc9cb142e205c3ba868f0fa627f42f3832d005e2d8c3a582bd142616a42ed8533150205941e5843e805f0cb40b5821316d20ca40d78123005d183600086b70c1a21c434c460d8b06205c34b86a70ca2216c23e8191057a0a5c34f41f18b5214dc26e88ba82a3091c5ac88bb0b5207c426e81510a6e18343244a55823e29bc52a83089397102c4e54bed84e623fa273c4e702be128a4cfc0f3143215fc12e4151848e163c0a88b588a6314c40c5899e97d70e9c3438beb0e8d2a7e1d3865517d61b024e5c9cb0aa62a7a4e5c55313952fae5ee858f0b552a7e54f83010436154c1c482ad0dfe283e5078713093e197a5eec303060201cc5ee486185361a5a29dc20b0a751ee601c886f10c10e8e59487b880eb0e8c03a4427834a109a5c6c00717190e3e221838e897b00dc25e43d388fa0f4a28dc5bf0a3529c628b8a708a23143c2884be987320cea5f1c32109592f5e01981b697ab0ffc3674a9f87122a7c5e6c2c3057a2dce14c871a953f272c15e82b513c71a7c13a88f307fe1d024e5c299071126c601080af00cd1e7e11283ef82460c221c4c40b000300041c487dd0f3e26c439989e30a5a2ab42d485ad0afe116412e83ef17c61f024d8c00107121adc42fc281153e2ed23cfc6b7056a0b0c39ec73311e22ed21c4c40b07121e7c345861707121ad4000893f056a0b0c47887308c2f160c2d4885b08fa0ffc18081eb13950e261c4818e884708a4033438988160b1c16180010b4a0e2445f842309e21cf43974389858e0ad421188bf09e20e22211c94908462ad42c18a5b10b611f42968b17142e28142f8863707fe118a0c7c5830b52063c2cb460b852e1afa303c0391799099e13d82670c2d0e261ff885f04f623c413481990f79000620580010df21f7435b838914891576204878687130ad4161873304ea053e13580ad176900061c480010fae102c37b84970f3e1a2c2c1885b08fa1f4440b887f0dae1c540a7819197aa16aa0a7c2bd05361d22000c40b0712000437a84970b0626c42cb40018b060e2442d82210aba285c18084a508fa0b1c16282c30b06296c58f881704420c244a48ab50846005c0d681af029e064430586070be200040b84017802e2dca2aec2210b06205c58f85830b2e0c0427882bd0da61c4414d87448713102c2d282fb0ba2216c5eb86f90d1e1dd43d187dd044214b4507855d0ab21d2c1d98389052a0a5c38b86d916d20464091811714be2aa4502845909252f5e2c18bd70dee205c36b829705561d24514871497af2f5c58f86dd052a283c3704bd78a5a160c42d847d04422f5c50b89ef163a205c2ae82c700ea0c225f3c093018d2f9627084a297c72ab44ee825c97c30ab43824bdf842605ac4714bdd81ee180a476c8ed0f81063e2aa830082a30a1c0a8818e97b70c842534bd9805a06b25ebc017003606b25eaca5f060603dc5bb4a5794ae1c525e9c4d10e122bf40cb81b895fb)))) (q (q (ReplayFast.packedGroup 6 0x93414742b1883620d214fc76b0cf620aa127c42f03d509360af891c844f13940e641f183e615620f5c4ff0b35079e27c859a83af13c425341d1885e2b0a0d3c587176d062e30882270cd618520bbc27317a5053e5a584a10cbd03ae00e89cb14ca00040c5801c800304ac00e800101d61be434787750f46125c3ec847905ce1cca075c1e30c8603ac0a7800108fa27f40d3812b05ce1bf415586be829f000407589db0dd2196430b40eb825603ac2648ba481d7078c161860b0256007400082e710b10006000812b029e03ac38b81510ab903ae0758583029e078c0d289cb0c8611f42f3414f829e1a44067801c829f007420488050c8603ac000817703c6053a0bbc64303a204ac01c8851004a0ffc0bb801c83a304ac00e864303a204ac1ff8409165a1df20e8c27b099a00e442888910c3d05de394817705020eba0c8c4a1070503ae09582c301d606420e5c3ff08121df20c8c2b50e7903ae00081e305860af415a812b003a190c1ff8409032203ac35f88f10d9d064638d88f10e8103ae075872111e21df2075c13b0b0613341df80391532214419980250c421ca433c80eb03221232075c43d0706072c075828e8323133422c846708de169c1c187090a5214142ba412b825600744e586b503170ec4321412b8d4e194435b8617057a1a7c5b180ff852e1a5a00ec005003a1b3415780050f6a160c095801d058e190c23e80ff031e179a07fc00501fd04b643f87ae825704ac002801d0d9a19dc3c582c70c8611f40c8858f053e1cfa095c0050c86007433b878b058e11f43da85830321007600286ab058e00740968b550f5e04b414c873f02560744393412b8dda1f8c3d98b2d0f560ddc1a582e9025504b63da80ff0e16063c3d986ed02a2062c3938b2d0259054614084d1111504b63d5812b88061dea07fca9f0f5d007600287af0ed219dc3c582c713b61c2c00e80a3855a1ed200ec12b0b06165c577830314be2b1427c8119105500661408606800b001400c86d3003a1cb4163864308fa028c15880ff0e21028e002801d0e5a190c00c82c703ce1f4a00cc00500321c440f182ad0fa5006600286430d62006437989cb0fa21a141ff84090f761e0414083af00a705d43264019858e276a002c0a300a60b1c00e80050c8611f40a889cb00320e9c180830300e604b44cf857f1232180a0a8c0a300a60b1c321814f88fa03fe00c83a70606267c5c540a380a60b1c00e80051396062c0a780a300a60b1c00e80050c86075c20480ff02a213441df85c903e105465e089cb0b1e054207fc5c906020c0c48f82070416045c08c80ff077e13440f540ff874e00642598765069203fc2d5881908b20fd44ef8bc083af172437486590dca102437383bf03ad07c61808303040e045c0f5c84d0876252a0ebc3010606247c10581170232124c07f8622829f028c4e58ab7058e007400289cb0dee028c029814f13960c04181828103ae045c4b380390196026c45982990e91028e02982c7003a00140a786430002028c23e81e706061b6434787a3133e2e2c155871683cf11f40d3412d80e616a450c81eb0259069e2c18019074e246c2d486050601028e4e581e30df2028c0c5c3a700320c0418181230232079c30840a383c6028c18040ff95520cac27e84a681470a0410381d70f0e134401c88971355014e163801d000a053c4e586430e621b7c02986bf111e21844bd405383c61ccc14c871b0b1e16a40f1873305321c6c2c78bab13961cc438f86610e46169448f8301060607ac08c80530bde191c051853703e222f4127824d1429028e25981d716161c82002c64308fa216c00288bb0d7e0ac44ed86fc800b190c42d8593074e272c23e89db02562eac00c88c9000a16a42d6857f0b16163412e825b065a03fc0c585f300a618ec32084630bba0dbc2818bda800b11f4002835b0b55001600c812b074e272c2bf858b04ba096c196818b031214dc32486470bc604640518307000a069c5f1435b803204ac1d389cb14be0c0c08c85f300a617bc31d86470a6e0dc41b98463065a0d6a42dc85b11da223a032c065148123b623e88ba919311e419189ec917700641d38a5f0606267c5bb488f874e198430b873290b70e9c0f187750d1e1ccc23c87d908121e1c1ff88ec86b7257c2ee414f8d3a053c14c82ad0d3e1a6c0e8c24711760c040e88b80829f1adc32886a70c2d007642d801d058e190c464888f0b92272c2d282fb04ea0c041818207022e10244f1884d077e10ec4a584c506b60ffc0a749e38dce2cb440c488f93b6272c44789db08122f82447c3bf0b920c041818207022e2134249843b08b216b4294888f0aed2326163801d10b6272c55b89db0dee2cb44e5893e90b7007416386430d62272c35a85c905320ab434f869b0b1e16a41808a290a52081c34c81d711921a92194c4d10af1075e48481d7065118160f58bdc8bcf16a4180830303d601cc50c812d844e1814096401d90b609d4173801d0bcd216e35b86a70ca2185c163c2bd058e216c44dc2990e7d216e1638bcd058e0af415a885a90c3172444d485b8532278a264c2bd056a09d4173801d177a1322163c2c70c87169417d805b10b61aaa163c2c3056a0b1c32186b10f5e1cb400086210de60b9e13a801d05cd190e566858310c20af4321873f0b2e13ec5df46438b060b0c5c38ba510fe) (q (ReplayFast.packedGroup 6 0x18ac2f5865706120c0c19681e9008e20ac07c80e68f2323d41c787c7122a1e5a1c7c7d70f22195c562838f0f2f0a543a3438f8f9e2bbc3cd87710d0e162450d859709f220ac50e82bb071e1aca3c8c2ab0da90e3e0d28589012e1dc42cb867b09d21f6c18183010b32170c08b8207083e0e3c4268a930706135429f85728f1f1fc404c81a50f1e1d6c1f083270556185c256478f881e10343508ba30ea11e2e50b886c87330e6419e473d85c22a121b0c42d124503f61b083e0814f097c12d80fd014d19e6108878d07de0b0433c43ef956a2b143c6882b146e0fba05ec0bd15350cce222833307bd14362568710887b143438043338666111404b80990e7a16fc152843d138a111439247758eae1dae20286a08e7b111432583330e4b0f6c1988190866711f41998847144616fc04b88250d721b6c08f8309055a086c38c4333888a1fa41c0837906661fec1568520866717243fd83330a0e0e0c55385c9088a0efc245846908ce1f0c04b84050d71088e11181ac8e470b3445c451d8b1e29da286c50d0a39077e0ef828e8e0f0a5c36146e98446083c41546c98b0a13b42ca462d8c3618b2353c3c30af11a1615e867b8b06246c2d48301117e155447f412b82561aaa167c5970b320e34466850081f70b3c14480fb0b5519e656283010606046451b466b824a0c22324c2731159191e1bc83810a4119161bc83810a49190e0ca8b8c8a27133428946418b06195c56287970b2d188e27d87f68c4300845a746178eb61c040b586e28c0b0adc53e45e78e1a1796202869a8a7310143774537880a1d5a1d3c3a7156512c65778ad70e210e9e22884411722114c20f844108a20a5c1558477074d125e20786b288ef16642cd858915a50e9e3488a1714810dde04c81a504e60e9c44141e58a6e11da0e9c589050e03c4180859703ca074c30842c7828604c402d424d84e209a205cc0b905d200c437e824d0b861cc410d8825103e1afa126c0b7138500c6018855b006202e443285c3096100c617480b900620934207870e849b1c1c381865d0b861c5420887050562084412686bd15a21c4448184f1058e166c1c584a6849b047c302403185d202e4126840f0822125c15882e70cfe1e4c3b68b3f061208642f680cf0bca1f1427d84a9165605bc0b3808d0062027c05d429f87522d4429c424d816e170c23683f7104211b4412824d023e046c3dc86c90d8a195410d84f70602165c2cd829f05ce0dda126c46d06060c2415a82b704361d2412685ba853f0ad417e89bc81730a7c405829f016e270c14f80b910c90ac61608a4e81730a7c05c840f0e1e1f2410d88e706122b9414b89f881730a7c20782b1060602e44f842b1967e0ad41b785b30b6a033c2a1853f09460a5c158449793f202e605c8387852e1d0a158c15f05620a3a14fc29f05d20bec1c383fa8897125c1a58ba687f710143e04387870e0fea14fc2e908960a7c2ad84b18bce12c408f80b915c60a5c25d45e78612086c20287be853f0a7c2adc4050e19153e1238910853f0a7c2a784b10173091c15b80b904b9153e258850b856e0c0a14fc29f022e047c05b84bb088e213440e42e7857e082c180429f85ce0a7c258c4050e510b9e05b8405103a19f43a082ef05da19d43848071069612f214fcae3052e0b9c18182bf05820a7a173c069080a19f4173429f95ae0a7c27484fb09fe12ec5628a2b0302133424c84b11346205214fc5970b36161c14f84bb880a1b3a14fc40508660a7a225c38705f60fee23683f7167e24ec1fd88a70b621ffc088820500cd10f623683f7134e122c08285e687f711b445385b105da138c25d854e870f11b449d8a790e4a112c3fa42e988161ed41748a3f08160e1c39385c30c2a102c236870b0f6613dc13983a7164e25f402b85970b121cfc175892917da18d42a7891d0702142a1c3c40b0e160bec20787ad0b861ecc58484050f5613dc236838716ba16ea1c3c40b0ed219dc3c5852904220c242cb859b0ab6046c1bbc387058d0ba6205861505d2102c3da870b147e240439f858906ee240439f861710f10dde2b687b285d3102c3da870b05f6103c1748b0911ce1cfc184811f052e1b32174c40b0f5a1c9c05b87b305d21cfc12382b7120e1eac2368add14f223f418186cd022e0ddc20d8a43069210f41fd4617883e112c2ef42e988161ecc3d682e90c2b10143d542e9881611b44538adb056a0bb4177884f00aa0ba447e86cc8c1713c43d7460788e6243a302c309158a27343bc8a3688472bdc21181b88bcf02040a445dd955e0f82291c39b0a4516b61c384348b1b138c2d8458b944a279c28387148aff11cc1fb45378702128a285c9b3052e036a282c3c311dd0a36454846d1272081456e828d08f20bd420d811116e90a36199846d14f222a41c1843b051a1072281c8a908da269c0838939040a0bd21fdc47307f513f61c185070f91139628588c70a0e1f42264c4e1070511e608382f487ab0f542cd444b8b86191220dc5c312610ec61758268875f299449543a7965209cc32d43a182220fda1bbc44b14710ba61d08809087a0ba440043738a2a2bd21b8c2b113650dbe3a182b70e550d6e15b873283ff13940ff854e866714545e74307821e106c23b42c78b0e1614163429f8f1e0a7a174c3a108962022173c5c30b6a16cc2388790858f20ac51b8a6a849b) (ReplayFast.packedGroup 6 0x19c605088b28cdf017c1fc423b847624d2334c1cf0a3d001e53287d0800b001c00242c7800e0b1a211c0070845199e003887082ef001c0bb4663800e2bf229ec0070a7904c600381308cb7001c3ca403d800e00f2038c00700e1194e00387088c4f001c3754621800e1b2a305c0070ce916b600386708457001c11543eb800e0faa16bc00705ad033e00380ce875b001c1d64067800e019a2c6c4310b35154630587b28013001c00444e78a8e0b8c2dc44b38966139a0ffc4b303fd000652380008a9b230c000454989662f922a2cbed0001150e2598bb886bb12cc1ae453d919e000228dcafb0001140e4b6800089ab1ea400044d391620002263c4b3154901c60388000833f067c00044c5910a0002261cadf000112fe56c8000893f2634000449d897e00020cec19d00010d161a2800088b7151400044218a9a000220dc5490001105e29e800087eb127c0004199833200021d6c4b307590fa62638000869712cc26a4349898a00020d0c4b30341068e25981a28667150c0004305893a000216cc4b306950a362598550824712cc269405f89660d2202ec4c3000101561cb839b07b5009628385a2804700b4470402189520054253401f8b8a16d2003c025000e00841468007003e00840918097018a188413f884b022e0c1432d802300be017402a8b690606197c15b82950ccd048e09186910046009400380210ce60ffc203840b0cfa1a0432983f508b211b434a891b058619a413f89688247009400f800700420b6433983ff080e102c33e86810ca60fd42368695024619a413f884285b3009401083330cde100c16c4333882e0ccc0118007167e19f414c884909460fa44594417804a001c01089ad08020b62182c09705021882146c3f91389008e331802500420fe400389c50042008c5474123800e03ac3394017802e0c2206fc3d9019900662c48902800b19c451d4001800a000414c87d880030a343e380190daa20940004019860a1d7400c841b0de900c61738b6a803300c4000c28d0f8e00643eb8593060a1d743d8840b00021f6c2e180050d661a241ff80df0f7a050c33a88a680630694182875d0b26048c002872f01921acc08f830305861f6c14a803080330c143ae81230e5e1e6c3b886870cf200643d8828d10be1f1a1c7c1f116d10066182875d00321bd4110838e80330c143ae81230e5e1e6c3b886870cf2102c359828d0f8e1b5400c84090f050e3e182875d051a048c397879b0ee21a1c33c89cb081629141088309156a07440d382c10be201d422d428d800a0e3c002828d052e1b52146c40f085a1acc2cd84fb081a101c3e7878310ae1ec206ac5bd0b450016182875d02461cbc3a380d50fb216343e384170f62102c21080050fb616fc28187d7051a2f0a281c3050eba048c39780d50fb21f94156871288431d1c2c687c7082e0c143ae81230e5e03543ec84210fb6146c281843b1721140e2c687c7060a1d74091872f0e8e035420b84210f62140c5e14421860a10843ae45038fb20c1409187db0b7e140a20bc3050eba048c39780d5082e025c35987d902461cbc20887830f220cca20bc3050eba048c39780d5082d1636182875d02461cbc3a380d50fb21a24207840d080e1acc3c187b1012e2a9c3c583e08a6313dc4ec42d185a214c2251c58f105d120620f8aaa860b23441488747054a1f642c482a110fa1c4a0f2c43116b5048e4a6812303ca1f6c170815d0499079609182a10e260a943ec894d093621fc3e7412382461ec420586b3060a07943e388c50901125e44f83648903048c5e187b082470c143ae8689074e1b5431384970fb2048c37a8273164e2cec12a8097129a02cc0ca897d07622cd424080370c860aca24bc3050b4a07943e3833306921e0c49d84030f790c163ed875d060a10863d880eb881603aa182c75d0fb61a2418287b9012e1b5435980cf0f9e280c3a3829908421f62240c7970d650c163ae87db060a1acc13a825510de1e8c5d486f50e261f3c3008a290fb20a643a3441790461f62182c1e50f8e16b41ef41e588fa07942d2848083cb1d743ed8417060a125c57882af0daa049423e82ad0e2607945b486f483cb09d404b825512f22bcc324817500ae07942c684a2860b125c18286d5074e2bc2182c7d90eba106c37a8b3b0eba1f6413a812508361bd44a6863501e20ad410383048837189c09144178eba101c3d883a70daa1fc437a841b082e1f645d48122882f1fc423e85bd082d106e20d8275092d106e20d82548fe309cc20387b10d12220c20dc097092d105e3e386f50eba1f5c2ea82af0daa049447a40f184f606545eb897881bf0f4420583ff081203ac3de878308361f6a06ac79b0ee2022e2c482b7048e097414480f10606165c2cc808b082e037c06a47b98132024c3d8840b0d651e8e0bc894c8f2f10443c147918fb210143de82990e461d1a2d6c40b0f621a242218439147912063e3805b092d108643f838f852a1c4a0f8c4f7156a165c2cd855f0b0e12042d641ef8b3210842cb4017860206a40d780f503de005a091c7cf0246180438941238f2204943e387a30f62048c110838e82471e443e7812302321e8c3d881250f8e2b14577879b0ee21a1c180879708660e3c41584f103e11e5e2cc85890f2d1e8e43d87968f231f3c5628aef039e1e6c3b886870f221ec4218859b09f2))) (q (ReplayFast.packedGroup 6 0x159e04b8535888a0f7a27ec43b0705139e224843b0001136e23685b088b7019c1f5845b0af10d460a2849481f7163c07d40b9834a02e205fc283017d08ee26883508283050411d447d8b8a139a163c059058d05fe266817e889b1114226414b88fa052a22ac47d08a9124e23e85d28063124c018448d891a00c2248c4910061123e24780308917122c0184495892a00c20a1c1430061051e0a38030825f04bc0184133826600c209ac1350061119e2338030887710ec0184489891200c221cc439006105160a28030878b0f1401843c1878200c21dfc3bf0061121e2438030890b1214018446f88de00c2238c471006111ae235803088d311a4018446d88da00c21ddc3bb0061110e22180308893112401843b7876e00c2250c5c30061111e2238030827704ec018413d827a00c223fc5cf006111162228030887f172401844178b7e00c21d4c5c7006104fe09f8030874b17340184387882e23621b7c3f50c510d4611e847e84670e941d484b4833f2c243d9415b89420022018c03102b502c605884ac8063298c01840b191c20d444f640318f8a08cc1b7875901621bc421f80310132025c36886af023e067a1b7c2a1006108ce3e2803106de0e1c15087590d5e02c4378843f00620e9c36889f9033f0c241068233033e02c43788aef158a195c2c48695141a165a1c3c03104ea136c12a436f81621bc4395818d00620a541b78386887f10fc01881cf14d110fe3d6819f006221ec119c2950e8508a6119822900cd02fe0988197017e219a038c4f100e102c601880b1070f0a843ac40b1870e02c21d8c03312f102c605886af05020ec21b7c7430e560dbc3d043b180620aac1d843d989a22bfa1d8c743033e1b4443d87ad01621abc5868ab0816302c41558030816302c43e680310da20a545018742816300c405b8387016209cc4d681950c6a2cd43108643006e26da1c3c295006102c6368836f11f900c601886af01621d6420587ad0e1e0e1c37883a709f90e1e1c3819f0b2602c43ac80310d5e1c3c0d280cf0f8a13ec43f85970f9a162405c874304e60ec21c3c19f0e1e0e1c3e6887f14e50e3e1398254870f29cc01886af01621d640cf85930e1e13ec254816b135a1bc40ca80b8870b061c4ab430b805206b401585e0834309c412a40b181621eb40188960816302c415186d08163002424d80b103421f32058c0b10f8907361f985b900be0cca058c1cd0b8a00240cf80dd0062164c4e089b706160e141ed838708aa0ee41cd80b10b6a07342e2870f033e11d41f5857b09a2180437840b18b8a0b8417283eb016215dc2d783f6870f265c431857e870b17141ec87f3000a1c9402b84730afe206c058430b87be0f84414886d02b2265c1858254860f0e14197862d076907364d68031039a26da0f5c21708160e3a0e6c1cd0da21f240cf870f09ee165c2c48386839b0d340cf870f0f9213dc3c9876d09361f14038c4a70952166c3c689af002a10c42304031935a2df40cf870f09f600c404b87ad01261b4421881cc80631c3c0cf80310f8a13ec03840318a6a00c2038c19f039a165c0cf85890e860a5c368843100e21eb20e6c59b033d01c6595819e80b71fcc25f83eb00e100c618386d100621d640cf81cd00b616620e6c307039a1b4202dc58905221d0a018c05b0e561bc4387819f0f261db433f8031086607aa183c6f105461d6414b870f0426016c39583ab0e8507360cf841f08622aac3d641a1833e160c387887d0f89016e33a805b033e164c33a8275034209b41d880ad0fd60e9c15941a1960606840cf85930cea1d6413a870f0de210fc0b08bb0834319d413a819f0b2622541758a85015207344d983070b6a16ec2ea85670ad2151c199806703421bc458686f5806606fa0d0c70f033e06940d0860116f907360e68227070225aa33ac70f033e09d433a8255161a1bc45bc86010f8919d633a80ad0de919d613a82a30da219d416a82dd0e8604c4063819f012e21ec3d646f5812e1faa33ac27504d5181e1ca839106d911fe1418916848b02a457c41f983f209120cfc7cb033e0a943ac419f8f962594539847f0de2067c39586070dea05ac10981a90d5e061c33a8a8e8deb067c39586070d5e1b5613a80970daa095221fc213087e276a36ac1590011181e37a847f0de213f64fc8b68893f0ccc2d8419f8f96181c3e584fd0d5e102c3d6819f112627e20cfc4fd0d5e11fc37889c107ce1f943e48247056e23a412b87cb137e1bac3bf849f0f9a288c1a4819e89fb11fc37887e50f92084c123816b056e23a4142825705f61f2c02d8a21098612fc3ff825d013623e4157814b018a0944065447f961a13f41408255012e26b423f867510d111fe27e87cb0502095404b87ad0daa1d644d682ad0e1e0a643a1872b0fca1f244b984d1007211fa27ec7cb12ca13f436a87590d5e086c37a89f906111bd615787ca8dd70b0c181460785321d0a27ec6d50eb21abc3e58299055e1d0c36884fd14061f3227ec7cb135a0abc14c86af08161eb44e087cb14421f2425082610b46145430384fc8dab0a943e5460788e6181c08685b48d970984540415d82ba09a2359c39707b51a5615d811906051a4615a87e28d130d2419985b30b6215cc4e381150c1607dc31082f48d0f00cc06546818c4e0c7a33ec5ad0b690c5e141831704de00f233ac0ad0fd5) (q (ReplayFast.packedGroup 6 0x1dec1df8145092a00c420c83390dda0124300870a8673134411e894a82d31ebc024870b069a017c20187ab06721d54016816910fe1eda19cc4030f560d3402f8411081a007431c87b6859f0e4401841ff855e0a643668a030e7d067e01687af009221fc385418f8f66067c39f818f0e4e19dc3b48299052e0a443da86cd0cf21d520c7c19f0e7e1ebc024870b05320a5c14887b50eaa180437681ff056a0bac0c787b683ff1ecc2a28ad50f6e2cbc2da81ff06e1067e3d987af00921c2c279819f042e06bc3aa84c10f6e28044ed41af854a18043da419f8f660124385819f0e4e1f94473802d0ea9067e0cf86ed08021eac13983d3015a2e0a051c3d30802028a0cfc7b300921c2c0cf82a511ce1ed20cfc1af0dda1ecc3d780490e161d540cf84c10f6e0b3c355828106020adc3938545067225e20d7c7af00920ad40d78755033e0c0219cc06909e612a4253855f02c205bc183834f069a12e4091818715ed0b3e3768049103e15a417441af8f66012438582a50f6a1624279859680df13cc0b58217035e12ac2af806f001e0d4c18340a3950a1eaa024c0a305421d5415580490fae13a414a873f0d9a0d0444e855106720b3c26a434180921f5c3bd87a100921fac14a873f0fae13a419c83330b62103423484710f960f141dd8a430c42140a19cc7690d0a1eda0fdc54700cd05fe15d81fa80930a5439f82ab0d9a1fc43d9804902fe0b3e48a83be82ff01243f887b305561b3414a873f0fd616243eb84e90cee1da40bf86ed122a1a5450d8657158a16642f1838d0c56135c57787af099615ec263822b05e606ce23885b482ff08d447740498fe21ecc15586cd0fd6164c3eb84e9052a1cfc0e7877b122a05fc16786ed02fa09cc11a80490af615dc47e8529056a12dc0d9818707450b3e2c48599071a107c56286950cee1da450d86570be61d1c31d8aef09b20b3c1a087ab08c6169c33f87b682ff1f5c14a873f0b121dec2cc838d083e0aac3668ac50d2a24543f887b30fd6073c33b8769078a05fc3768a1b0cae17cc3a3863b15de136416783410f56118c2d3865b0f6d05fe1e282950e7e09cc0bf8a0311fa1edc15a8b2704d6019c51a8113091d05fe355815107760f144bc87b7003a0ce40bf4049846a1aac289801d00921eda3f8c7d70aa618342a847eb852a1cfc39382a10eaa1da40454049846a25e4206814300911f6e15a85ad11d20f1419985768faf1f5c05147d987a619fa3ebc2950f9f1fdc39f4345868a251a1d9c3b309150146028840508c51f3628b88fc84b3277412c47cb845615da3e4c135028e019a3e3c0b707a51f163da8887003a1f143de84050bbe103c3d583bf08ce122a3e2c5a30f691ef628a8a748f730f0c3da887f0f6e16b42d9436b877e0daa104c3bb078a019c52185410a0e15ca0b4c77b081a18e2016c2a50f69008e0c6802d00462f644eb81690412085404f47b1878a15da3d6c3c5006101261e28031092a11b423487ab08ae101420180490d5606d43bd47a98ac616c22e1c4d10b851e8e23685b483bf11c42d786530af1043e11482ef0b76043c0ef47a1913a1542280c38d09b214020c7c18f0f651e6e00e860d893619ca2dbc66b0ad30abc36643878eaa0e1c05b8568870f1d54095889d0f5e0e1c15e873f0b6e1c2c43f82990f6916de3aa8387057a1cfc44e87af0b6e0a743da45b78eaa0af439f86770ed2183428bcaef0c810e1e3aa8769070e19ec3da43878eaa22743d783870ef600b42db8b54870f10fc3aa83bf06920e1c2e385a30a2e276c385424580ae09123cbc0ad04f205140658795806a189c4794793812e09fc063479187762a5219ec3bf06920d1422d8363092a250c19e445b88fe051c09a845a8f1710e43f447838fd212642218439168918b61a283f3069218b23bfc44707bd05ee0bd800887df11642a641f3865e186c31240f792360c04181841501ee087c3a341f188da128453c40f5861203d427b855903e207cc1f74771860a290a185c469070508ce119830a83d708cc0f54071846601c20f7c23303dd19e61198678811708cc04541f1846607c200bc233002d1ba611986e8859f08cc16741d38466074a1f7c23307dd1906119864089df08cc277476d84661ff20c5c23303151d761198aba8a7708cc29d46118466184208ec2330239180e11986028eb308cc56042d384660b4a3a3c233105514061198500886b08cc21a437584660dd22f8c2330be118ae119862a8bc708cc2f145f3846617ca2f7c2330bdd17b611985ec8c4b08cc31245e1846617823a1c233135d027e119809e808708cc021472f87761252395c145091d1c4e03089d084b3096425c470f8fee1a7a31cc46d07e511760c085ad05c60b8413e845d15ed058e11986390c6e17d40b185f08e13061c526436f826a019a119c23306dd1bc601c814501960c7c055803c8da30f040a380308d5f09cc0ba81950c6a2cd4313803d006e06da060c0c1017a095233fc46d09150d8e1a283628ceb0d14182894710d918b61df8467068a0c1444c4629877e025c13f8145018e1254089843907d6252a2eac2811561174e21c83828b9f0eec221848a8b9b0f142d645c98fd2110c21c8b908003110c21c80008103123c040848a804b009436545c7889213f21bfc44509160efc287837e8b870efc2bd45bf88da26422b4c89d0039) (ReplayFast.packedGroup 6 0x31e08380a904ea031a1a3c275125e02a41a387b7012e09ac08380c6868f09d4054826b04ea24bc08a80a907ee0c5e1ff87c2845b0efc24640ef828600cc04280cd045a03bc24a426f87fe020a133c03906d506662008083810623ec041827b015a253a078c0f1010602b413d88eb032e066413384af00ce251408a805f1321099e01980cb8286032a078c8f1010709bc13d8009032a0ec40418b150745020e5c987bb010600240ca82670e1a0c9c3df84f3094d020e04187bf0c9e09bc58a80f081072c1413d826f0aa60c5c5c9853d024600e41a38979162a06dc041836484cf09bc13d83b1166a099a18bc64f04de25e4019827b02b109be05f87570f8609ec05b826f003a025c5c2426f817e1d5c324809701d61eaa133c6430c9d03c6078823f12f106ee0a180cc82b306540ba81ba817f00240ac80be845b204c24a41b1828a033205fc0bf045a09ec065826f017e099c13d803303621a02116c26f032e099c116426f84ce09ec289803d061a09ba116c0a904ca237c03340bf845a02fa133cb2104f60c5c0db80330c4e099a2b4c42d0b35144e13d81b7017e00cc34044ef888e2a5a273c1430266019a266c7a30b620204266848e89af0f0403344d58b6216d4266c6210c16081423c44c788da130c31087a28987050c1e08030897f086410585e0893b0efc2b844978f1e1b0a1f6c3ed05221c1a1f6ca890e6d08b61168130870f0fb42c0424985320a9439b41ed912e19320e3c2a50d41059615787dc82ab11fc0a2831e82a71b241c384f906ea18943b6860f02aa054c0c481c703da096a0aac5db02ca09240c48154870f1b2451784a7065a0cac3b64223826203320b6c16d13d100ae015822285630efc24a4209893a15d20b4cb1104120ac40b486b908161edc1c7800901321b6c08f8273172e18d2158c763041205a44dd86af0c950826104838705621d8c15186db05420a4438c874d11ce245423f87de870f0e1c3f0445d888a281a1c3c1690d720a943b1873505320abc3a683870db50d9e3f489b884130d9c10483d9854a1f82104c16904121edc1b383d908ba1ae44dd840f07be0efc21c833888bb0d9c148874d0b120a8438c856d0fbd0f661b3864b04fa094c15186db02d21ae43bb89bb0822103c20280cf0f861f5403887df09a20efc4ab83410326198a1d9c4470db50d9e3b182b186ce1f8410487b711261b6c158874d0e6a05a435c8387856e23f21b3c73505620d9c3a6436f81321dfa1b3c77701150ac614b82950db61c6414c87e10e6a05a435c811f06120ac417382190d26178c3bb8ad7158a13bc3bc87a6841326540b4c28106ce1e2401c82090f6e101c1ff87c314ce05a43f082a505321d8c3a682ad0e320dbc3ef821b06e20eac39a436f807210fc44f838482d30d9c3c48a670faa0dbc10487b705020d9c3c48039080e05a42c686da82d3024c0b4438589a20efc1b64371926e02b416384ae86df13ec278871902a21f7a1b3c20908121eda11dc43f0b45082658885d483ff17c45c741df888a168a07ac0f5060106ce22c83b2835f13bc55e419f83660faa0c7c4cd047a117418f40498c1a01220b4c13b01990126024870b0f5e063c0cf812d0f6e05a435583d3080a177c11d87aa82d305a43d7819f00921c2c0c7812d0f6e13ec30086ed07d20a042cb84a90b12058426284bf0e7e0bb432986f500cd067e0cf87b5035e1edc00e8370835f06bc3da8169031e127c15284010f5611cc3de868914b106be0cf87b502d2063c1528755003a1edc24f84690f7a168c2248770833f067c3e3818f02d21ed437681af0f6e0a943aa84e70f8906be1f484c3093e12fc23481df0ca608220cfc7b506e21ebc3da8169031e012438582fb0f8e0e1c3db849f08d21ef434489bf0ef505a60cf83d300921c2c0d78755033e1aac3d781690ef6063c0ff87b70c2a08ee1df846d091629e420f88a10f6a10ec2248a42835f08ec024870b035e1eba1a0c13508de00c2174c3bf08da1b4423e836f006108ee11d87550682063c0b4877b0dda13443d782e90af615e42748529095212dc0b0838485d3067c0b4877b031e0f4c1df423b833e0f4c11d819f0d56012437682e90682063c0b4877b077e170c3de85a108d2122a1a0c23b0dda067c35581690ef6063c02482070ca608f43aa82e90612045c094811f077e11c4226849084771edc3d780490e1613540ffc19f0d561ebc024870b10fe07fc3da419f82d21dec0c78367078608ec24b86ed033e25e43db423b898e063c0b4877b06821ebc140819f0f6e08ec3aa83d9040e2e243358b9f0d990f6601c84d107b2225c0de8161034612a42a38b328477067c3db81690ef600e4140818f09a20d9c3d780490e1608f411d802d112e164c0d185470f71135626a8754833f02dc00e819f0ea913561528a9e86cf0d9c263c4970dd90d9e0b4877b031e13441408039171206ec0c384b7097214a419f83670ae1125e024870b0f5e0d0430087b5054a1d5410985b686e30a943aa4341816e05a43bd818f00921c2c1df83410eaa00743db8371022e04cc0a18067071a2da4376438d89a222d21b8c18f02d21dec1df87af00921c2c24a841f114202dc1a08755003a1edc0c781690ef60efc018846d05b211c424a84190f6a11243de8a430a7e15dc1a9896f092d0d4e0fb8a86868300b43d7818f02d2))))) (q (q (q (ReplayFast.packedGroup 6 0x1c2c05c87010812101c382840b07fe1a6c386827f028a00bc38c83a905d211b436885ad0de20c7c0fc85b8805f02e4380804b0e16101c205869b028a0ffc38684090e0a00bc37e80fd0e2a11fc1df8341092a00c41f584670522252c19c86ff0692292c36e40fd875a053c38b404b89de02e4380804b0e2a068423f83bf07621a6c13f8097028a06c401880fd0c510ec62ad804b0e2a06841df80b90e0211fc1d883410e320fac21282b107b6122c3e4833108ce2d2c01285410e2e24b42bb442580961c540d083bf07621c6420f844512921c5a1eac3bf0f161fa4265894a834302e43808a5d054a0a442128716809702e4380804b054a1c5a025c04b0e32053e2c181a10b2d012e05c8701009617041d4871707aa1a6c0a786bd0522109648a86fe87ab02e4380804b081e0ea2025c0b90e02012c2d682e307aa02e4380850d044709fc04b803504450f5605c8701009616b40a386d1084a11b42f3404b80961e8c2d985b509c611cc43683e1012e1432025cbaf07aa2a84025442581721c0413f809713ed012e05c8701009611a421c83df091e107404c813505220362025c0b90e022d2c4368443076e0dfc1ee839f00b2026402543d5875a154c28f897f0a461fa21d6c0b9054a1c021bfc7c9091e125423884d6857f13c40eb8ab90b35041627883d4817302e41bf82970dfd02e6212865d005e1bf445187110b6e1c5c38186bd0cf20bec1d68705017210b4092840f0d360c0c18482c1057e0c5c2fb86dd00d200e42318281107a04140a540b9884a0eb438280b90cba00bc37e85b70e2e1c0c35e86790e2a0efc1d887190586182c4a443b1894211b40f885cf0762122a212c0b90cba00bc37e85b70e2e1c0c35e86790e2a0dfc37f870b081225c420380eb0e0a1c64250846d0be502e638680b907fe1c2a05cc6bd075a1c1432e802f0dfa228c2db87170e0619e438a82fb0172107c2168433084a0efc30582c305820afc38c84a10562122c08b8109061212c43a38069043e052406486dc8c17197401786fd0b6e1c5c38186790e2a10b41df841f0606045c158848d0942116448d871881731c341d687050b6e1c5c32e802f0dfa228c38887030cf2100405c8301060623f408b807302321a6c2fb820d08c61b722fbc3170c2102e632e802f0dfa228c38885b70e2e1c0c33c8715056a0b0c16082bf0e320c5c25086dd098a02e416c82670d3517ce3d185e58986182a2dbc37f05321bfa2c5c40f082d13be1d6870488c7025c140898a88a3128416a437f86fe1c5c01786fd0e06022a0dfc281007206fa1bfc02f0dfa0adc1bf863f0d7a1144229830302522a5c34d445188c60dfe228820706fe10ec224844516961c2c4b880eb0e32105c27785b70e2a162c29f83bf0aed16de228802f0dfa0adc123822106061b7408b828110062512277c9810e150dfe1bf871909de1c5421f88870b6e1c2c2f0c40b003916de2778715087e00bc37e82b7075a1c141818117056113be1bf8a0f0e310dfe1bf870b082e00bc37e82b70606045c247846d12b10dfe1bf845104421b7401786fd056e287c47e80c90d350dfe20b871509de162c23485b706fe1c2a2dbc2fb099a2562277c4170b45114601783ab0df90c5e32b859b15de2b1418b444193e60f820a7c09507be1104228814e88c7101c38543ad88c6103420f84450e2e0eb44d0446388222aac34d43ad88121c2c201870d08221a6c206834d005e1bf4381865d08da0fcc02f83ad0e2a118c1d487010cf213bc35e446388da136c210841b09ce123c22183b188722d2a1d6c46d094229e419985cf13922d2a009c5850b0e1892005c00b002606aa043c24b010d058e0b1846283f717141d6823d11be17dc0fd857285ab0efc01841a189e2232a0abc96f126d00be0ab802f0816101c1d84157805e0b541268157005e0a9438b85b705aa1c2c15186bd04e21c0c0d080970d36197c208840f03360e8c38a807109361c422dbc2d5005e09c42db871507d6266c386826b015217922dbc8a30e2200bc15282910e2e006437f42d5805e0b8438c82d50dfe189c15186bd056a163c2d58459054a0c3c38b8599122a107c04045a188fe170a289c5c508fa1f24248450d881e1a6a22ec5c510e504361038300805f144c385810d005e1044382410d8daa1a6a017c5130e161b54017810d0d36103c22e4377877e122a086c70b0d360abc14c8009081e1014222870d02ba1c940868467121d00be289870b069a1c0c38b85a104e60ddc01780cf0e2214341298009032a01c459a81770e291436067838f02c20f84193850c86ef144c38585a106ee0aca2d0c5130e1616841d386bc8b431b7438b87010a261c2c36a869b081e101438685a10f161fa424c8443169516861a68711023e103c381865d00e20c0c38a82b50f9a1c6428bc4a10f45112e1df844a81ef252428b8a5f01ed144e20385128adb1284262451392e209d438083ff08121c3438284cf91e623ac257c0c701950ec61ff84090d361c343cb8704837f133c0df43a388fe1f2418f410b82161072133c4d104cd05ee0bd825486d70ab45044347943e1b62132c2650daa1eda18bc4f90e8d0b1e30087e084cb031c2048789058e0c5a065c2650402019c4b780ca858f09d454288eb06e208044b74107858e052a063c0a904ea09ac1a380b7018e025c00e80eb0c19) (q (ReplayFast.packedGroup 6 0x1ed413f8097054200bc59280b7031a01fc123825f013623a4165825711ca2d6416481a9035607040118215004e002c2c884dd09b2030c14581db022e0384021409f8006063412389770fd901fe19184b88057103c35b400d88160122001c003048e23a40c68b59001a0f642914023842e14aa006c605031a2d64123800311d20ad43f785290b66211c1d487608007091c12b818d04be23a45ac82c90c0a1fbc2c483250322008c05b802b007e2b140a689030b2e2ad4473878d0aaa17c431581a9001a17ec30481710006029c1c384b8807f091c12f809b034a01fc3aa86c3012604ec01f80c50942009c3af81ad055628c203fc3a9009205143c9403f888e025424a83dd018a0d7c03f803e80572d6416485230f6e14bc2c4814d1206239c3ea8183005d008e0c882570b120c9412388e90596063412f8b5905921fbc05086b90a461edc01186db158a053455a802b0f1a1e9a011c44700461f7c04f83670fa9008e09f847f13520a9c011802e8143095c2c48325031a091c12f809b11d20b2c15a88e516b20b243028529014a05340ff8b6d01420f241e5802f15ae08cc295c215053d07fe35082a30d2d05362c48ac50b2e166426c843303fd0296294818d0a56239c017853b0d420ea41e585b9158a1e3423686e90d5a0034052814d0ed914ee473802f0136028401583c907962b143c6874687931d5c0d3c46d07ed064612b8589064a091c47482cb056a063412f8b59059218143f7852910f60f240c88a5b11ce00bc0d383cb05561b0a0d3c7ef0a56063435c802b15061e9a0c8c87b0b120ad412381a7005e064429182a70db5064629483cb03221d7a1e5c3a90b7211b4153824f8d2e028436741a7849e2b5c0d381fe879321ec12388e9056a1fbc294853b07920ea413f82a30b720a842698471005e0fac47386d687931fbc123860504ae23a415a82cb0b120c9429d80b7031a097c0c8875f0a56296c2c083cb079217fc31541918a520644407453b90f6091c474818d16b2148c297c2a30db5148e15b88a4830709fc0c1450f854200ba265cbdf08b70a540174091877e10fc22280970562122c553813308f5012e28781de8077024401d805f00960b6201dc639103a00ec3df42c5887e0b1444343b588862902154c40b08220aa43ab87630ea20ec43aa40918eae1d7c3a8846d03e2128c2e7843913fd00ee265803a810f0ed42f1862e8017002c04385d70121074e10d8308838f148c0e386b90a5e1e8c0e9845a8a5f0ad429741d38a460ab40e9844503be1384429852111120f6a297c1d30d6a0ab401782a50fc61a82291c417074a1ae428fc0f70d4112ce233848e88b726743554337891e020426a423b877e0d2422d41d383a61ae40e3c0f7038d074e21f81d30476171c46d848514f108ee21f823b0a2a141c1c1846909161454283838308d210fc3d441d383a610fc06a85150a0e15841c184690b61074e22285a503a50cd62e385a283a71aac35c841708121a941df899d0fb207c42e34073848e0adc18183ab00e6074a162c43b08922e4211cc239005d0646250846d0b7104ae2c18b1d058a19ea07bc12b01ee064407b812b066a224c34b812505322dec34f433581ee147c35a812b087e0a64443869f057a235c130c49505621e420c8c15b04c105f6156802e81ef1adc2c185970d6e05f40c88335064e1a64358812b0ca21a8c07b869701320f8219ac6990d62180401786510d46129c07b82ab0d2d03de27684f901ed064635b89e10256252420f819107b505f60be86b683230cd419b86a5103a017c20683f308ce2e420bec8550d4622fc27d802f02fa1a7404582950d3d05f628f86b5117e13ec0178235032205f440e41918a3e1ad445f84fb005e08d40c8817d89a205f41398b1a8323147c35a88bf09f600bc11a84e913c212940c88be902fa12cc0f0419193c21a94206805f07e6119c09583db115e110c0c8451f8a3e1adc4298ad50d61147e28f89e105321a7c15e89ee8a3f21544f085830d6e163c34f852d15460a7614e802e884b0efc21244cd88da133202dc5c500b5143620c8030841f0efc1a841f9875211a40fc41ef88161ac20d7cad703de161c0d7875882db249c356409f831a05b401584f1145e027c107852f0ab1068e44b81a289df13dc2ac44d78506134e0a283a9063d128e1df84a10915124e1618583117e246c46a89490606286427f84150a751096273803083a3086c27b82e706020c2456b81d1034e0ad416085bb0e8e14a45a043b1888a0f6c236841707e60eb61aa848a86c70ea4025434f8fe60e8a183caef0e8d08de11b802e85270a4c01741b38b0616542ab85a7083e06ca023c0470bd618aa10ec5e50b6907e6368867c839b0efc1a4836283630a9436c858912061b4a078c403081210341a68b6906120c0c10d841100be03c40d886ef0dbe18e416186fa8363017c07881b1039a18e406487aa839b073439a887f03430af40d041cd858605a20d8c2b50d3a1ab435a82c30d7211b425081cc81e30ad40d880f104e62ce20d8c6ef11f61a620d0cb730e65053e5878732804321ac2cf83df012e1a8442580210ebe103c21f40218d4200bc279814f07ea008425384f30aa616942968aad092615642ab821d069e0c1a0a7c40f108d03f620786b08173128c45984590136134a025c46d0f461b442d6402f8096) (ReplayFast.packedGroup 6 0xc2415a8207130e2bd41dd85770a52151c25a84e7067e0d1c34b40a18942028415882a8868f18e425d42ff868e103c34b804b0d9a033c369809705fe0584220435f82c22b9a17fc04b0d9a025c36186c508b60c6c17f86c0869f22fc2c185a9123610542804317843603d20ecc4030d8d06be20b81de831f2b1c55f874681e7076424f404b8a7a101c0c786c3035e012c36c840b062e1b5c10880f3044b0a6436040f38caa0adc12383ab04ba0c0c11280f30c050c5e18b84e9031e1b0c1e880eb0db6012c36c85530a0e14545198af5121210ec23484a30d8d0c5e02586d9031e1b0c1e880eb0db6105c0d7817d0b460a6421d84490d822bd43f286d703e22f520e8c0c50b8506be203818f0d860f4407586db0d7e102c34b81af0d8e017c2df83fd0d9d06be0c786c300961b641e880eb0db6105c2058697098e2f52087c3b70929012e2038bd50096063c36181af08161a5c1f382610d7e1fdc360834d07a21b1432a80eb0b36165c36d841f085e004c23684a30bea1b5c1a181d1097212d40c3818d0a521aec4b1810f050220ec02141af831e1b0c20586970d8a101c1ff84090d9e1b1c0d786c104c20bfe04586be84c309d426741af831e1b0c205869707fe1b3c1e880eb0db6101c23684090d8e087425086d709ee116a0c7c2a50db2063c0d788be841f11fc10741dd86820faa0d7c2a50db2143c27d88d2831f1b6c203818f0dae0a9436c82fb0a1e13dc0cfc7f707d9063e1d482a50db207740cf82db0b5a0b8436081470d7e162428780030d76063c43e86d2833f06bc0cf86be835f0bec0ee83ed00061aec11e84d3035d077613f81ae833f0ea413882e1033e0d3a0ecc46915e9070e17d8a26835f102c34b404b88121b1a022c20509cd01062078041008a1f8453381690df6012c3b181218faa1804287404b8816047c02587b715661b6a025c40b023e0ecc3db40458f32010415786db0242047c4238117088a012c1304041881e05a437d80410fc20c5c02286010fa901163cc80b70f0626ea020c317035e1b6c3cc81690df61ddc349843f0532012c0ef874d054a1f5427485150a0e1d8c0b58b450826084c17f804103ba076415d82b90bde01140e185f0862f0c5c191c17d0fc10c5e287876302d21bec0d786db061208345368ac50f3202dc4dd87830faa2bbc18b8a1d0bf90c5e3bb8693062e10cc3d341af86de1e6208ec21316d20b9c08e81ae8597020c39442b382460e0a156c6a508161dea0d1c1a303790aae03f86f685531b1c20186ce854f116c28787368543037c32641ef83de1eba14dc44307050a5622483688517037c004402f879600ba12cc2a9005d090e1b5802e839f073c3234021839e0082077c1cf01dd043e087802e846b1f2c0174233839e1c4a114c229005d08ae0e78644844f073c25841ff839e11da0f0c643005d076e0e786168393108c01741c1839e089a0a8c151005d06a60e78a5483232e340174185853600ba0c1ca71005d05ee0e78a3082f308ac017417392a600ba027c1cf009d05c60e7852482cb0724017414d83c200ba09fc1cf0565048e284802e81db146401740e182e600ba06fc179005d031611a802e81870aac01740a7839e0612052c7b3014a1ad400387dd080e10241ff87850f7e029c39880c30ebe09fc0a283630fbe031443d88b30dae026c5f340c585221d22061c0a50d6a1ecc003840708121e141ff87bf014e1cc403f86f707121f7c23680c3056a031447482590b3903163d98007080e10243c283ff0f7e0e243ef846d0a99030e236854d00fe1bdc4ba87ee814f09d4542879711d612bc3af40078486001c152875e800f030c0538007094a029435a87b30bc21f7c2048785127e01fc37b84c709b61cc429487ee8187101c3d940a7800e12943d984070f660e9451185e10ebd01fe12180a700fe0a643ee407f8d1a030c35a828102ea095406280c30d6a01fc36b80970b1a1eca062c0c5075e00ba062c295014d030e53287d101861f74053807f0dae1dcc062875f0816047c14a802f102203c4495816f094e1d0c2cd838b08c1031614880a681870a64053c0a7054200bc3a482a50fba188c00340a78ebe01fc36b80a7024a1d24061850b0e61030e03f86d7024a09cc06f40a7814e0a0413982510d6a1cc420587b30a6a1d7c3a481a50d16030a053c0a70f661d7c20586b501d61f7c0628a2307fe1efc041846d0f4613342d887ff0892081426a8067006204444a283c6818b1d7c20586b50e92069434587dd00e609bc39840a78ebe01fc36b8749034a1a2c06286b5023e029c15687dd00e61cc406fc68d172e0572062c75f0e920694345809710de1cc41ef8445018701cc3ee40a780fe0acc05384451446168c2708a650d661482053c75f00fe1b5c08f8b7b0e91029620587b2814311b4247409f925622fa03fc07f0d6a102c3d98099081e1dfa03fc281012601fc45687d080ff01fc09d80cd006612940b2877f0f661dcc14b874905461d7c2f0808b0fbe25e4398407f894a101c3d983e107be0df407680de808706dc0dc80390245008e38e80830dc5002e04b827f02f5000e001809f0016008c0c6824704be026c203840d08020a8c36686c70d9e0fe413f8097121a20f2005c003080e027c001800b054a008e0c68003048e097c04d860513da0cfc1fc8b9c8017245430287ef0ec2))) (q (ReplayFast.packedGroup 6 0x6a41848ad7158a0aac10c8539056a076428b801283871b9c0e180690dc20a6437c845b02761bb404b80cf0de6078e27d84a7157222820ecc75d039b13fc45f4069834e078c09281d903c61004207869900d21be40be81cd034d078e03486f902761bb422281e30dde1014555869883c704ec37680690df211140d38aab0d32104408f86e7076207665bd80128387104434c4069850a0bec0d380dd0b2604fc09d86ed0cb21b940e186ef03b2025c12880090d32104408f849b0de601c403986df06060c2415a82bb05721844135826900d2066c4d841d982761bb44c483de83870a1417d81a701ba164c09f813b0dda19643728403080a1a6406780970de601c403986df12c60c6a0d3c13b0dda0e9c002413b87a2069c075801307fe1bbc0e1800513fa2ecc15786f908161a64203840908da04ec37388e708a20aaa0e1c3d1034e03ac00983ff08161a640e1817d05321b840e6c6ef039a1b7c12382b70c7e1f9412e830308da105c155809b022e29e4247857f052907363778275150a02b415a8a2d0c7a16fc130805f0a35070e06e83ff034e0f44075801305f61be40e1813f0dde102c34c86590dca101c204846d0dce098410e86df094219e415541c388b621ec37041a78816101c0d341538e7a054a0d3c6990dc60a9415180051082069c37c81e3002506c61f58154834f0a9415183a907a20ffc377846d0062123c1c88457081207e4373416986ea183a0a9c79506e104de09d800482431d4c00240a1952e001204ac095000901063bf8004807f10ec259402f888e0012009ca67002626ec0098789081200bc00987890f6e025c2068534805f00bc3b180410d72099401f87348083004c4dc403f82d21bec3f087d5005e1d8c300803e805f05a437d81210fc1004e0b486fb0faa004c0178041058d024611d82b08083004c1528762805f143c3b140138082012c02087d5005e1edc20586b902d21bec132873500261f7c3bb86930cf20884047c3ab16cd004e01787b702d2102c35c82650e6a1bec1a687770d2605f43f0808b0e9a02445b080050862205c562859b065a15f40a984f907fe023c00987c307ae17d4193834313da0732048c02f026d01063ea81690df6084c01787b708161ae413287350c020eac3f082990e9900be0b486fb005e1ae402087df13aa00bc35c80410fbe05a437d8a6f0097030c002402f805e0c8c1328735007f1ddc04585fc805f05a437d82650e6a27543ef821302d6180447187e1055e0014335862d0121007e13e86e0800b001436b80cf01420bec0d883ec800b028417d8005144e1b62002c0cf0da6001436d80a110fe2972002c01f172a02842e280050d7600bc15a82db05c21b0435f824711d20ccc4e4803f0142171401782b505c21afc00286bb05b61b0412388e90666272417283eb0b5a0ef44c18577055213a43fb86d8805f001435d80a10b8a13142d985290fde12dc38486be800b02842e2804b0d9a00bc0ec81a70d8e261c4a08af50386018402b800483b3103400f41a781420ad416d82e10d82294c35f402f81360fdc05085c5013600bc4c3823d00961b34239847515ea070c0d3833307d20e4a0e1c4d110da0ee445a836d006e019a0d3c09b0cdd00be050823d0b8a16b41fb84730b5e00bc33780a1047a0fa41c9803f860a2bd2017c4d10d4d007e050801f0d7e00bc35d803f056a0b6c17185ad0d821f24123825d0136070c0d3824e83870a0c343403f814200bc35d823d09ae1a5c01f846d097503ce2e283bf071a0ce41bf403f8142171423e85b90f9214a419984b504461b3c16a8b70805f028406786d303861b640178601046d00be01f802f0d8100fe14880a0805f007c35f80a105f6012c12381d901e615b43f7818d0a5200fc017825e81e7076400f86bf0142171415a87db11d203b409180f283b3070c36c80cf0c021b4a0e1c1c30141007e05087f3003e11b4367804b0d9a028422e846915ea110c2e287c90562076200fc0a105c2007a111c63905d2017a083c0590445028606786d305fe1b6c050887f0db20d1c08385ab0b1e0892083c53d05fe1b6c083835f022e1b0c06786d3014221fc36c8a130dae10fc025844d08b2123a1a3c6c3019e1b4c17f86db014221fc1a386d886bf1b0c06786d305fe1b6c050887f0db20c0c1a3c2bd0449041e46080cf0da61b0c050804b081a1b1c36682ff0db621fc36c81070d7628a41124107812e0a04231803915c2041a17fc0a1019e1b4c02586cd06d20d1c20686c711421b641af84e909e60bfc36b88ab0b7a14fc2078697012e0dac268828108c600e44e38ae102950dae36180cf0da602841b4834711421b6402586cd0a7a0a64360840f0d2e1aec30286d50d7d0d7e02586cd019e1b4c0508347100e12a435d81610baa23021a3c3690142033c369853d0d86012c36688a10db211341a382ff0d9e201c25386bb064e0a641ee835f0d82025c35f854f0d2d0da620f82ff083e033c369804b15d61b321b3c38b065e07cc30d863315ae10da1afc35f0ccd0bfe05080cf0da613cc17f86d686bf025c1af831a868f18e41d8805e855316f415442ff8142033c36984e909f6035436c42a98b46141c1b940a1819e1b4c29e86c300961b1417f8a1f0db2116c57786c10fee162427484f109f2166436b841f086a10542098a110db6128405081170606) (q (ReplayFast.packedGroup 6 0x12a44508ac703b200541b340a3808e029400e801309420122023c033008e1ed410d87690cee03d2023c04700af0abc00240478066007400981d3024a06b2019c0470066001415787b50aa21fdc5af403380661bb402380a5044200740098057009219ac20b4057808e04ac3da4047803a004c02b80050092128422d8a2d039a0ad4051401181ca039c00880468147028c3934047958a2bbc5a6804680af00cc37687af003a004c3b48677009216f425087b516a61cfc3fb84f909da286c0bf818e8067046c3558057014a00740098033018606ea0e6c01d00261cfc024863f094106ee393801d0026001402484a10c7e2f1202bc11b0d560074009805700661c9a096cb350451015e3b486770186001433c817d0f6900ce13d897900ae00cc0f086728237046c09641ad882e0122096c7b5003a004c2c580488237046c095c55108b61f3a08dc049003a004c20784a0803b007408d860d0259007608d845b0039046e3da811b1135049e20780f68237046c207879a82371ed402488b7057a1f8c0be401d8e7e0af42c78599083e007405b811b11ae109a08dc01d05f601242d285930ba2154c39f82bd0ed219dc181812b024e046c3088300803b0bec024873f0b1e16642d285930ba2154c15e8769003a12941a741858942004a08ec46d002502763fb874480eb00e4141823d09a207b2036c0130f76164c151806d0e5a101c20687af0f02025c1ef83e1072a19d422a80030456251c379835703f501b639e8b4880a30a943ad402984260eac3a2829900a21f4c01482130d061dbc5b4830105ce2b5c15a82c100da14c433c81eb00e901b62d286830fa215b43f7818d053e01b40d640518fa61a0c3b7811c8053004c58f8051013a089c01440518b262b14028409d839a004a028c185000900a63e880130ede1a0c249875b0b06164c31285f1030a00144a48913083e11fc0f88b0103761164014872b0d6100a631b80130052092c04e825d00a20b4a0f8c0130ede1a0c249875b149607161488744837717c410a8a7f05a616a20c2c7d30d061dbc009849305461d6a0b9c44707c505a61ff87ae806b00d40dd41658eb208343a340f388fe0cf206dc627061a0f142bd409988ce00c2048c47f0121016e27285110fb900ee28d8630804b103c2ef805b004a10e41c180b7103a00ec009863900be0c1201dc03b0f0e254402dc631105a00945ab85de8077103c2ef8025088a033c54a4025804a1d4402d80b70f4a2072012c5df081e00ec3c0802500260a943c3887f0a1d016e20780b7103a11b4009845900b61e1c5bf8bc080b7103c05b881d08da004c237845914f61cec00485df081e00ec3c0887f06f205940c2800501b60a3c15a88fc8077110c46e4025881e0ea4012846d0076177c31c805f00b6056c1d48081091e16b43e484210b71016e20d84da8077103c1b18025816e2074012840f0752101401d82e300b60dfc22287c08077101405b881d004a103c1d48411013210e4221844507061f04287850302021efc01d80f30f7618043774099804a02dc40e8291081e0ea41bf806102d211a41ef841d013203620b4c173016e2074012816910d905ce1ed802482d3101415287c1081e0ea405b881d06fe0094208850302021efc01d83bf01e608c43dd86ef0c0205ca02dc40505221d042c480b7103a103c1d482b50b5a0b84368872908d2016c3df81011206248202dc05b01e629f4377415b88720a6a01dc81d07520bec3df80f300750406080815b002504062028411081e04020b1c36f0009056e207815b0c720d8c02f415b880a02dc148874102b600643dd415b89362712080c58313de14b445f8a0512922c5c27a84150202058a081c28705120714069816881ab10e41ef403f8e8a1eec338872c801b0a94006402588161852006c43f004a003421d8467083a0abc01f810303e1003606a843f001a035405b843f004a10ec157817d02b60efc158811709160f7c235825104a6052402c866300162da43ba415b816e207206ac0250876071c5558025087e10ec06a8013110e00740248025087e10ec2048751077e122c2338874817b02f41ef4025858a10fc0fc815b088a00920adc43f01aa004c1528553009217843ce815b066907e615281f90706145421f833483f30354009843f0a0e077c0fc87550bbe00720fcc0d5002610fc28381df0bc224ca0d7c75b0bc21eba06ac1af01aa1454185821d03f210fc28985cd0b69087606a8515035e13f206ac1af0b8e03520fcc21d03f2112406a421d8a2a07e60d7843f070611a421d833683e30a6406c41c3887611244ff41af887e14fc2d88507035e14fc0f8843f08e2070c46d857706a6194c033807d03f20c1416c8499069622341b241f98a0e03520e1c507090a03520bdc21302f61d7a0d4c4970dc5069e20f8aea82770f7c034c0990009002e03486e3054a1be400582ab0a1e0a4447386e08017070c005813b0dda103c0d481a70d31070e00580690dc604ec376847f077e06a4379844b06820fac1ea41a980d21b8c14886e1054a1be42c4887d0a1d002e03486e302761bb437384110d32002c2fc41a790ae1bca034c13b0dda06a404b81c3069a01a437082990df2116c0d386e515161bcc0eccac515ae13ec4508811086605bc0f984a6835301a437082990df2116c0d386590dca1a64207811f11fa) (ReplayFast.packedGroup 6 0x3bc07b817d00ae002c078c11f16d103be0be80ef00ae2dbc00540ef8ace05ca075c1730fa603bc37c81290f0e07dc075822d009609ec399827501e109ee11682458c7e053a116c213145219ac29940eb87a208b403787dd01d609d44408732845b08b43e0809701aa053c15e858f0b520c04294820704421f741df80eb030609d42ba87330bb20d22116c09716ca1ccc16189db08b61d2c5bf860507dd07de07786f902e61adc2078163023e280c5b48b66829f116c3a541298252104435b4129869a17e40b940f1812e01ec3e089fb0e962d9c5b7801c81df1f4c094878701e223540d289cf06120c0415e80ef0e96116c2068a130fba03ac35b811f003903c609487870fa6053c15e80ef05fa03c45b3414f825205cc0a782811735053e0b983030d6e203408f816282531f4c0b981a50252053c0fb830306120b0c15e82070e66273c3a5845b14261f7426889ab02ea2f420a7c22d10de118c0a781170dd508b609486b7003a1d2c15e8b7f13ea0c0c40684590fba045c017822c825303bc181811703ee118c03486b7025201020fbc117023e118c35b40ef856a0b0c2a2873281d7003407580970192095437c81611416084c1848117131d017602d818f03ee051423f8283047a0c7c02e81150741017605f814508fe0a0c11e831f00b6063c02e8485078a019c10285730ece0fa202ec1b107d6051423f800d00b600c42bd8577023a14a41028067051a0a4c07782f701b601743e941dd817e07720f8c05b006215dc20c827b03e107de00683370f0d07760a2824505d606c206dc1dd028a129402d82d503ee0d2c174827901b609140d842e9894a0d2c006878708fe016c17b84030a521f042b88573090a2f2c1f541f7869a0ba20eec00d065a02643da8443087207742718a4083bb003435b847f00b60efc0ee81f685d300343c380990f6a110c21c8a41001a29220fbc00d07f5026600683d101320dec1c0895500b600341df81f70ec211fc00683d105d215dc1f58341176907de1e884a502e607da174c00d094a07e40b982970ec1026602d809903ef06141df800d08160ffc35b87c1023a10940fd857703ee098a04cc3d1077e0b54252800d00b605cc3b0847f031e102c1ff86b70f82051404c87970682290417b83eb0a52260a16ac00d094a0b543da82e903e605cc3b084090f0e03cc5da42e9801a0b54252805b05d205cc3b0847f05c20c8a174c00d05aa1ed402d818505c2157216ac00d088610e403241dd83ba15da089c3c501dd016e08982f109d2107c006843901d6016c23f89850ec1016e17884e9117e0ba4178843901d6106400687b50ec2016c0a282d480b710e4178840900b603ac3a842f3801a1572174c43900920bc4274841f001a0ba2178c00d030a0bcc17881fb05fe106421c842506150bfe17885650ac20bcc1df818512950bc60c282f1022500a639680290eb50bce17f833907361dec0c283ff06521df419a84df0ac60bca19cc2ff030a009420184090d561eac0b28145023a00c42b183c50452098a191c3230f0d0cd608e80128667088c135432388121ed2174c98508161ada159c5c908720e6c19182b280b7016c21c82e880b70cd414b839b083e00342a989550666016c2fc433788061f0219ac4e9083e2614196c00d06590cce2748984865b1adc195c4110f0d0ca62ef8bba864700342708170861f09fc0aa42ff89c20bfa185c95d14a10bfe1cd85d285e707ec27382f285f31fbc0f942f78df21fbc39942f38a1a0e0a178c419002508a611f822900cd0bbe26883bf08fe20da05ac11101690bb60c2801285d711fc0a28627078a00c420c814508fe087431382df078a00c413d879711f623ac02f819d0c3d0ba61cd800d0a1e0a5c4aa800d019e08aa173c21d04d5044e1cd84c88217044c085429580b20a52172c75f001a1d82171c11d07ed0b861a4849c85b704ac01782d38e5e0ac419d42c783da0992095c09502550b161038aec80ab015454a42b9856a0992157c11d07e50aa632983288547048c11a413f83f6099206ec0dd027d052e06e814a8293037422a412f81ba0522027c0dd009d013606e804c81b3037406c4005825e001209ec13d000904e609c8004853f114c002429785460012049c09300090a562d282f6851b169417c42878b4a1742142c5a5051909ee2d2847a802716c4009426b8b6a004a132c5b30025098e2dc801284bf11c4009425b8752004a12cc41b0025094e2a58012849f0bb4009424b85de004a11fc2e5002508a61718012844f0bc4009422585e6004a111c2db00250876170801283f7151c00941f98a7e004a0f9c333002507c62d7801283db0bac00941eb8b8a004a0e6c5bd002506fe202825881b70c3c06d402187a20082023c247008d03ce31680f283770c840f9415384ea054a065c263019506b62c185a882b309cc0ac4181830206fa0c7c23d0b4100b6016816482ff08fc282405b894a016a012c411004905ce2f0801481d703ac00a4165802a1d52003c00d000d021e279821b03a62424253855f02320cac043412b82e60012061caef153a030a08dc5db097d03d62348012815f02bc23783f681cb105c00940c3969a2b1c0b240a387762c62023c2b704b500ce2038014803b0a5c0024015819e011c05287af0066007400987690146103402480150b7a1ed200ac4fb1662)))) (q (q (ReplayFast.packedGroup 6 0xefc018811d10e902ae0008ae90ebd02a6102824b00cd027e033809d849e04fa04dc09b01ee00f412f82e68137087413b890b0f9101d602d848a80db097c2124051815a0b8a020c31f032600f201fc23d07d2096c09340278a521fbc12c4015891e04cc06c400180021f4c00a8050800300543ad80010a1e0a44495809c800300543ad8297002a1d6c00086b1004e1bcc03a87810bf22cda013c0150eb600043588041028a11fc01f827f004e1cb431382df061a0f14036849502a60772036c1f10929009e00a875b00021ac40208145007e095c01387bb07fe1ebc05a8792804f00543ad80010d6201041488745004e292c07985f910f61eba020c0150eb6071448a8015052e1d6a01fc02700021ac400a875b007e0c3c4898296807f00543ad831d002a1d6c00086b1046204c411e824107d6009c13f82910e8a0a5c489803f0f76010404d80a911661cb2020c0150eb60004358823102621e4c0b4403f88de02ac2128af8804f00543ad80010d6207ac13f803f0e5a009c379823d00da08a42878113002a1d6c00086b10a1e0a44020874480db00543ad803f0e5a009c379823d00021ac4148874504fe143c0aa8041880201b201fc0150eb60004358827f043a2a144cc87bb015210040d8402983d6098c12f81b0804f00543ad81eb05221d14001805301de162412082970b2e245427487b0800300543ad802704e21cb413e86f300820ad418a8313081e040c2c185ab08b200fc3e8809f081627bc16887af02c600a43a282d7021a0004248410d8782009201fc0150eb6009c138872d0206160c02082b50b5611640d68529081e0c4c1888315021a0f1416b87450e4600fa086c49100b615da081c0150eb6009c138872d00820ad41118745048e10143dd840f04ba026c1714041808200543ad8103081e11fa081c0150eb6009c138872d04fa1bcc020810d117e13a42078025080a040c3dd410d802a1d6c0f5826500a714a417c404180820054287875a80831f4400a875b004e09f43798217125615642948041013e0992020c027002a0c643ad4029859a00a2013c0150eb6009c207825b08fe027c2874027802a1d6c2878291081e0104013805282070efc07983410fde0fac48240278e8a009401381030fde292c29484051071040e00a875b01e608b2029c0150eb60a443a285890a1e1bcc029840f002a1d6c287859302060434012412783e615e41e280ee821b00543ad818f04760bc41584103802a1d6c11e840f004a0bbc268818f0012137c44b8175006e06e410183a3050a08a207ec6af0011010620287bb081e1cb40578025002a1d6c14887450b12143c02082690c9a014c0cd83eb0745014e4958596808300543ad82b5043a189c4d286d08053091c2c1876f0fa22d642cb818909d613d4081402792561fda00ac0270082014c00a80fd0fa600a421881fe8053014c17d81af03de005420383ff0f76047401487d114c20cd413582050496139c3d6806680531a0c3b7804101fa1f4c01486790e5900a617d805303de00a43798281035e07b459e402980a6005417d81af03de009c01481ed061503f607e82990e8903f6020802705f603f43968029056e049a07ec05303de009c07e87bb01062a1422f86f281fb014c1ff8014817b0ad4135405381fa05dc358810d00a60094202840f0f760b8c157811d07b600241ab835906aa056405e848c82ef014c555410d80a6043455586b0821b08b420780fd001205d4012802701d6010458f87d1021a1cb416188fc821b02bc0bb40fd804e010437980fd01e21ac207ec02705f61bcc014845f014f025c18d8275106100d601a806680a7107c02984450fa6252402984450fa60f44013876f0d060c5c029844308720e0c222802705e21f4453081f90026099424282b5021a15da029c0fd014e1bcc140809700a5029e01382fb0052103c358809704ea01ec5a44041814e07bc35881a1081e0102053c1a1014e0a04029c05304a9029e01382fb03421bcc01480a7063504b6113826881770704134402780960a4c564832d05fe164c22d8745053e09cc1c7808d012e00243588195023e04b40db802704da026c05d41c9959209cc0048195166a0722149c2ff05420a4c19c42a180960a8419cc45b0e890a8615086b1081e10143dd86f30672107c5378a0308221f4408e8a6106ee1e0219cc87905fd0a86196809705420c6a196c2ff002a012c22d843110f21d12185ca8512790bfe0be87d28343024c03481ee8327097c1354141878615da077c2290341010e0a28281007225141fa80ab01de00f4021819300ce0f040a0804f07320e741f8848c85fb097c54840c1850200e44378463019e20f404b87d307c20c9c256816101810bc602d866885d70474135428d851a1d22174c43907690af61ad874a853f1f4c149c76f01161cb2146c7310ee6022a13dc1f9070507de12081eb063d06860f981eb04c9060610e826481ef087412d831e81df02fc0c0883b03ea2b2a050c29f014103ae075817301ee025c0774127945a0c04006821b055503de419817281df009407b40eb81d605cc07781f7034221bc09341a181d603bc0fb817304f60b0c0d0427b85f60c0c406811708c6147a09dc29f027507de0fb800d00fe0a640be84c10e8908b620287ba83ef003403f817d142614f2077c0ef01d504a6296853c81df) (q (ReplayFast.packedGroup 6 0x1407281850ec201fc2048751004e00be2188922802b059400380150ec210243a88281053221d408e833504d6081423c82f50222251200ac007000a1d3c0008593002a10243a8807100721d7c26883bf00c20e141548653014607e40b885c2802b10240138750800b00143b080e5005e287c0ef829d087a03d44878015037e1a8200ac445002900be0b2802f1325008e1ff8022805f00143b080e507fe1d5c08e833504d6011429482050386096420487510986019c17e833f096900160028007159200bc00080510d4201b43af8185013b042c29b406d89e21fdc1534051800e069401ac83f1561005e0cb812c800b00bc00080350d42005c3af8005004900d60178007000203cc09580ef00fd00be0b28007006a0614017807e806b059400380350ebe10243a883bf03a2016c09180ed017627fa01ac165005f012c00084090e9e01c2013c1a5026e024c41f898a802f13c43fb8120800f002c00b8027005e014405a802f00a2027c0138017000e03940c28a6f0fb9001e0178051013e009c003801702fa29bc3ee810b0f8200d40fc8403006201b201ac051002e009c017817d013e027453780350fb9027600b8027005e014404e80b581e2027a053c10b07f5027604f811f08b605f415e8302811f073c3924051804e001c01780170002014404781850d6a047c5b4868b0ee60c24106821f013a116c3a4408f800218040138007005e005c028808f023e029c18182b504ca07e40188024814f047c00087730d16116c3a4881f041a087c04ec589015a0c0c2cb82bb09da2b143a3408f80021a8c328845b015a1a7c32b869514362b14183406f8d46019634e808b0d3d014600083d114de0144037845a80a3006434f4031877e00c40284035806a0992028c5cf0ba6122a01ac227044a019c1e280b501ea0bb2018c0f5053601e2017c007004e005c0008051012e023c017803101ca003422281df0e620f941cb8275018e00d40534031812e03543ee8733030a00c2017c0070ace0004013800700a2023c3ee80650002023c3ee8257005e1d2c15e824711d214f2017c18500022f7c16a809d09ce00ba032c053030a025c06a8183066a1f04032817900c2100c0364065830a15dc2b983bf07760d2c032408f8aa6023c2b3809707a21ccc18d81130485023e110809707560f7c222815b0e96132c1824051800e009c00b8001012e01440c2808f02121cc418d860114ad042612b828d017b180422d408f812e0afa028c09701aa164c01882bf00a2180438f8661015a195c5628aef08b61c6c34a8a1b0e8d01463008657158a2bbc22d828d00a6014410680ad011e02f42c48325011502f639c86650e8d02b621981e68063025c01880a585160c6a047c11905820c0a028c2b9060100c613a80c701ba1aa4028400782ca001c4ce802702ca102c0038001002e00ec35a8409055a0efc0c2811d0062045c05e83028077102c02a809e800f00040b28027002e001c0728185014a2754000803b014a015411080ad04c2023c39940ad800201542ae403b814a01545da400782ca009c01d80ad000e02945da8335023a14a40fd81f305ee2644212805e817703d424540ad844202b408e8b5d04d502b600080ad154614a415c89da815b05f45da406d82fa1e1a01dc00102ca005c2188055014a00ec1df806100da166c27484fb02f208d429481fb09ce12d44b78067067e0d941cc81b480db07cc17084e90b3500ee20483ff0efa0474036872104ea02b42a1803a80db014c009405588622b3a01ac227006a0cea028c2c703da02ec14740278002009c3b080e500a205940ef844500da071c29b811d055e0f6c1d6805480db01442b3816480a3014420581c680a30034072817d02f605ac1ff8757023a0cd4022826b0386081412c84e70812238c3a8871d04ea08940ab40278002009c350840b02ca01b40c2875f09e2069c028407985620efc084812f01ea01e405a81f9070621b4076839e80db009c35080170816059403681270217047417185cf02660e0c21c810b091e0204097413383f20cd2093c0270ee902d615180b481ef07e412f8485054501b601386a1081605943af8051083e1dac3ab811d055e0f6c245808106aa2d0a013c06d004e06143af848100a1009e036809707be00040368027083e110c2e980510ebe07e407b83bf00c2180415140f78eae100c3a84051959e0002013c09701aa0144555871d08860e0c013833480db000400b816500da061407b40cb90f60a9a036c165019621d2030c06100d9032e08e81270e3a09d44758a851322212c112819d0196017a093c165024e014c19a4127802e000407bc75f15d221ec0ed82a6808b039408e8335091e01141354017802e03dc34c81630ff103de00b80010096180407b809e822701bc3ee410d8816059207bc40b01ed027e0e386b6805f061424a848f078a097c04f4005805e061415883bf000a04f4245806701ea07ec151823501da27fa081c0250d41005e00b810300ae1be2081c017026e00040818185021a0b6c0b2410d830a0bcc1df80990929040e02b804b002e1f74055c9d50001005e05b80010156012c005816b0426005a07bc16302c903ce095802f026e061416940ef864e075a06cc76501161cea05ac239070502ae000804b09f6076c055816502560c9c25540ab826e02ac0c284090ea2) (ReplayFast.packedGroup 6 0x2c002840f000a00ec01b8b6f00ae000a01dc6a1006e005c01d403d84ea2e6201dc165012e076c4138876806f05f4001402f880e007e05081648007000c003c40f0009000e005801f0032001400386b7012e000c13a801180f62e82001c0050e66000c092863f16d2053a001c0010e66025c001816b17be0f44182806315cd000e3998aab1156116c3a580030609001e00f80050002001c35186510c0200440254007800e006400080970636058440880970149001e00f8001000e02f40374007803e006404b80050002078c22d802f085a001a017c001012e078c025400790f21c6c3328739000d00462168125145a2b143648309157e2d34106874701f2004200fc0050352007c3b0402984ea025c5cc401f800a1b8c0008915017a1cda00cc165002f101c0024015880e0592003cabf0185001600382a50009001e002825b002e001c13b809a800f001400b801504b60154003801f00321ada00fc25b028a0102003c005002e005412d82290052047400f84c3000e0c8a014c229028e1f042028045013d007e01486b6803310140174015802a005c002825b003201fc11e801f0746055401b401f800a005c00c807f002a096c141801f0f9200de0fd80470076098a00fc283007e096c028805b031e017c157881c8033005c002800105220064287801f028a13c429e81010e1d007e00a8017000a096c18f8207007a097c131852909dd005600a80050452051c12d87ad002a0014114801704b6000403f84f112b6020200cc1a50032007a00ac0050452005c11f821d0446000412d811d00c2005427d80370b2e16245714037828e00f40368049009e00dc40e406d87fe01143564055800a09f400b404f828e0112023c1fb05dd00de1e08037092a0214221804e808b0a0c5a34017802e0114002825b008e09ac12d80290451011e08e83fa808b005c00a80450002001412d804709f61fdc19986e0808f047429c40298da2009200bc00504b6000400b8015008e027c3998145043a09e418f80550fba036c014405584b6087413c8145063e154c119824d150a07d43e0806700fa033404b83ff0f69014624a848f077e00ee08e881c805306c4014825f0ad61242018c1fb0301005e002825b0002011c37c809f002e015400b8015008e027c002814500021be412d8a8d006200ec002825b002e011c37c8001002a2a34018809f00c205143da855d07fe01443e0834512aa04741674017808e0014114809f002e001c3da4017808e027c002825b002d018614b800480ab1f7406d8053041e098c3c3811d066d01460a2825b06a2123c1db80f51481011e0058045802a1804000403b80760ba4247403b823a03d43e084030f0e2904221810e80630964132402f85d61f0200bc0170986157200bc11d1769005628780048027110c3974007820e17e2002c007000a005400980e503be13a40be800d00fe111410d81d3022e27ac24a4013802a001c0d28013006200bc39989cf02c600ec00b80b70cce0b8c05789b10012078401b80248063001400980b7002a001c01780450062047c0238185014d011e0e9807e808b0014009802f0096047c181825708b60af2017c013000200541e88007005e13ec0188025069a2f6c0ec403182c60052017c0b7004a0d34025801d00fe03140c28075006203dc03c401d83ae0c840384013802a001c009801d0d3a00bc1398163007703740f68b22805f09cc0e48009032a02cc59a82af03220d741fa401d8026194435186b7000200541e88005000e007418b807f030a058c085881d069a076200ec00500261adc32886a3002a001c0d281630cf201cc5894013802a001c140809706fa0f7c066815b09ce12242438253002500560028007002a0394006807f003a00bc08e869104d500be0038015003a00140b2840b038e00bc1ff82ca805f003403f87e507fe0a643a0401d82fa00560b280070002005400e8409055a00bc08e840b013e13ec082807f030a0efc4ad848a805f014400ec01502ca0014003800100760f9c08e8083003a1a3c39984090f0e00bc03f8281008e08443cf8086805f061404c8376803b001c01d83e7010604740028409003a01fc0c280a3008a00bc03a822f084900be06c8720803b0014204800700760a041f38083003a00bc023401d8e4219b43b2808b0cf2007439d4047826e024c4c5403b976a001c000804700fe061401d81ca808f0a0402a81370126262c0e5403b877e018413382a905b207ca00ac165000e000400a811d008e00ec03f80c5030a01d4194403b808e0594000803b0095011e0008007000a00541f38165010601b43998ac9050210243c3803908b6011a036c01502ca02740c2806d00fd02761f38083023a05940d2809d00fe031403a80a3008a1024390866d00e61cea051c1430f5901d61df80750b8502760b2806d80aa012a00ac01500a305b41ff8164802b059400a8bb4808f1d2c1d582c5008d0056025840900aa01fc0a88818800b00543508007000201b400280e5030a1d84051807e800b0144002809d001a077c0e780a903be138436540a9802a040a04ec06d00a2005435080010ec2028c04e875e81471d3c208807080db015c00080050ec213ec0cf4051802a0434350401580a20054003885d156101461408006808b047419a80a904d500560b28007008a09bc00a4045800e))) (q (ReplayFast.packedGroup 6 0x58c0018011175a000c00889510016003c00880030a3e0004002845b15de002450188fd0e721994320400980120fd41ef800f0022000c28f8001000a037c56280ad15de1d3c2f8861d001a1d7c45f84e908b6004c1a6801504a210143ab8343015e0f6c25c81790662057c0c3814d04d20a5402640158016003c008800d0006147c000800508b602b456280170006000457780050e9e1c741538a4b0592184c28e400d80020034008400b801e002c00880030aa6164c143800109e204a40d940118006003c00280eb000d003627880148017002c064800d0006003c28f8019002214dc001800500390046001851f000a004400ec16311fa116c5d2401180060f9c00283d10e3a058c008845b0e6d00462c182cd048e004200cc2ab0026134400281c8802f2e9447e40138006003c012851e8023160407d82890b56034406983ce801f0014287400d85560034002800301d60b9437c823708fe003c0a2828300ba2974009848f063e125408a83c500ce08040fe804d135603840dc856f0299003e00686b706560034002847f077e063c02d81830916119c1fd400782fa1d82002c0070002003c4ea8017000a004400e4017800a0d3400b84090bf21ed200bc2a5000a000c07586e3002200741a6828108122e6c0b240058002003c4ea800b000a005c00c878701fa1cca002c0170022003c00180190df21e1c00287b505221d2c2c782cd003e027c20289ef01721f0200fc14508c5001600c87870df2005c008800301d6003c00283d10aa6009c4d58b0700862ed200cc2a5002f004400180eb001e154c3b08751002e006404f840b02ca11140048021011e077a00cc00301d61c74371886f0046059200bc00301d6007c3b04011802e000c0758011005a1d8437c8733017e00aa008c019005a14f414880110e9500b61528018803f14f400882488033000c07580190dc50076208809e802f02ac007401180060b3400789f50005003e003800f000603ac17280170006000400780eb05ca007400880db003e0244012401f803a0094007800301d60b94008800d0df2000406d847f077e0ac409a87c907d6007c399827105ba0574004401f800205ac3f7852913a615da008c00f000603ac172801f002200b4012801c805b003c00682ef031e0acc11584df1501007e205801d801e000c07582e508fe000404f814504fe007400880970026033400f80db041e211200fc09706f90076001800f001a03ac172809f0002007c06d801c803f003402e801d841e157200bc2a50fb9003e017801d001d004602485cb0f69003e2078017005a007c00780110015003e007853c803f0a9435b401184fe000420382a50f6a007c04b8010801f0004200800f054a1be2016c407000603ac0b287610a3e025c0168031800610043ab82990e461cda016c03d0e39005e203802d002e0a9406486b6802f000c0758407005a00bc3b0851f0042005c3f3402f852e101c017816500d2078c000402f881e0a5c00180eb0ec200bc28f400f82d606344f688e3095a02c40d58343042a003c2f4401d9226000a00dc40f0a3d005645f8002800f000443f8002800b102c04f4003800a143c00140058a7a000400d8007000600142078297002a1ada00dc2a50005001e002840d000a001c20385f90ef5001e000801b09e6201c003401b8006000400382a5003618043ee401b83d6007400d801f8c021cca00ec1eb00a600744034007800e002a00ec4e904ca08fc11483eb0281006e0188279043a04c40fb892500cd001e00081a500360aac47b81610baa00140018007034a006c155840706c200b200dc00300720a0c05f823d03d613440d1889703f615242b9400780720a0c09c80930199000e0038003000a0066207801b0d41005e0d2883f007201fc04b8463154e2b843ce8018800f007400389b50009005627d8568800f001400b8007024a074c00a401d8006001400dc407003900560028001002e001c001801b002a00cc1a6801f005500ce1e883d2802b00040028003000e005c00d807f002a00e414084d1012e118c4378ae107be181c329814b029206f402c83c3097a08ac0d18208803701fc268834d024a073420381650a7a006c18484e9040e149c2d18573089e09ea00dc12509520c24181816f03aa082c10c8033083e10ac00d84a7065e0c9c30c83e30bda023407c80e28067049418184a902ce05bc0ea80e701d2006c5ed80f90112046a00ec0c902c900660bf814a802f005c00c800502760f4a00bc0170033001c002800100320074015401f89f620442cb859b02de161c2c2842903762cc200ec4fb080e05940348b2a80330014001801d003203041e6401d800600040038093050213ec59284a8800f05f40034017802e007a003c005081e001c0018005003a1adc01981990e6500ce122804a803b001c001800500020074019807f034a103401b84ed09f200fc35284d1006a00ec0e4869c807f01fc206803709f213b40d2804b00762b2404b815106361c8201dc125061228b40f4842d122a2a74563818b00ee01ac24180e901ce100404480d713ca119201bc037159215a401d40378ad200da01acac90075007600380050006000401a80331592103400e803b8d4601a407f838f00c900d62788033006e10b45674007800a000c00381a50d42101c0b28ac9006900de04a85dc8007) (q (ReplayFast.packedGroup 2 0x2002c001001e1c740188007000200140088915054d0036001800100360a94000802b000e00040028915001a2c4a008c00301d61d82006c40f0001002e20380008013003c0b240018002001e002804a8003003c0048165000605cc002800b000e000c0f280008017000c004817302ca001406582e48013) (ReplayFast.packedGroup 0 0x33c00280010006001c48980ea800b00140058008800b0034002800f0052))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h28 h30 h44 h52 h58 h59 h60 h64 h66 h73 h90 h94 h113
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) 60) u64 64)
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
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨(R u1 Z7 1),(R u71 Z1172 71),(R u60 (R u44 Z2229 44) 60),Z3449⟩,⟨(R u71 Z369 71),(R u90 Z1434 90),Z2450,Z3926⟩,⟨(R u7 Z725 7),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2776,Z4002⟩,⟨(R u90 Z905 90),(R u101 Z1901 101),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u185 185),Z4108⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1200,Z2332,Z3651⟩,⟨Z503,(R u94 (R u90 Z1537 90) 94),(R u121 (R u113 Z2532 113) 121),Z3945⟩,⟨Z771,(R u37 (R u1 Z1666 1) 37),Z2802,Z4038⟩,⟨Z966,Z1958,(R u94 Z3204 94),Z4125⟩⟩,⟨⟨Z261,Z1228,Z2362,Z3816⟩,⟨Z578,Z1559,(R Z2645 u123 123),Z3964⟩,⟨Z801,Z1773,Z2836,Z4057⟩,⟨Z1028,Z2055,Z3294,Z4145⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2401,Z3905⟩,⟨Z661,Z1586,(R u113 (R u101 Z2732 101) 113),Z3983⟩,⟨Z864,Z1860,Z2886,Z4077⟩,⟨Z1125,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3325,Z4167⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z1183,(R u60 (R u44 Z2237 44) 60),Z3496⟩,⟨(R u1 Z392 1),(R (R Z1470 u30 30) u157 157),Z2477,Z3930⟩,⟨(R u71 Z740 71),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2783,Z4007⟩,⟨Z919,(R u37 Z1908 37),(R u57 Z3112 57),Z4113⟩⟩,⟨⟨Z155,Z1209,Z2343,Z3668⟩,⟨Z525,(R u94 Z1541 94),(R (R (R (R Z2563 u49 49) u52 52) u58 58) u178 178),Z3950⟩,⟨Z777,Z1726,Z2806,Z4042⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),(R u37 (R u7 Z1974 7) 37),(R (R (R Z3233 u59 59) u64 64) u191 191),Z4131⟩⟩,⟨⟨Z289,(R u57 Z1250 57),Z2369,Z3825⟩,⟨(R Z596 u108 108),Z1564,Z2683,Z3969⟩,⟨Z805,(R Z1814 u97 97),Z2843,Z4061⟩,⟨Z1054,(R u57 Z2067 57),Z3304,Z4149⟩⟩,⟨⟨Z334,(R (R Z1389 u89 89) u123 123),Z2411,Z3910⟩,⟨(R (R Z678 u30 30) u142 142),Z1591,Z2753,Z3988⟩,⟨Z876,(R Z1868 u108 108),Z2894,Z4085⟩,⟨(R u7 Z1137 7),(R u44 Z2177 44),Z3359,(R u7 Z1137 7)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1191,(R u60 (R u44 Z2243 44) 60),Z3545⟩,⟨(R Z464 u26 26),(R u94 (R u90 Z1527 90) 94),Z2485,Z3936⟩,⟨(R u71 Z748 71),Z1637,Z2791,Z4011⟩,⟨Z943,(R u101 Z1933 101),(R u57 Z3123 57),Z4117⟩⟩,⟨⟨Z164,Z1217,Z2348,Z3699⟩,⟨(R Z540 u73 73),(R u94 Z1546 94),(R Z2593 u122 122),Z3954⟩,⟨Z790,Z1749,Z2815,Z4046⟩,⟨Z1002,(R u101 (R u71 Z2000 71) 101),(R (R Z3258 u123 123) u125 125),Z4135⟩⟩,⟨⟨(R u7 Z304 7),(R u94 (R u90 Z1326 90) 94),Z2373,Z3895⟩,⟨Z605,Z1571,Z2692,Z3973⟩,⟨(R u1 Z823 1),Z1822,Z2858,Z4067⟩,⟨Z1077,Z2117,(R Z3312 u124 124),Z4154⟩⟩,⟨⟨(R u7 Z341 7),(R u90 Z1421 90),Z2418,Z3918⟩,⟨(R u7 Z707 7),Z1597,Z2764,Z3992⟩,⟨(R Z889 u26 26),(R u37 Z1883 37),Z2906,Z4093⟩,⟨(R u7 Z1148 7),Z2214,Z3385,(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1196,(R u101 Z2304 101),Z3632⟩,⟨(R u90 Z485 90),(R u94 (R u90 Z1533 90) 94),(R u121 (R u113 Z2519 113) 121),Z3940⟩,⟨Z761,(R u94 Z1645 94),Z2795,Z4016⟩,⟨Z952,(R u101 Z1938 101),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z4121⟩⟩,⟨⟨Z187,Z1224,Z2356,Z3753⟩,⟨(R u44 Z553 44),Z1555,(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),Z3959⟩,⟨Z796,(R (R Z1760 u66 66) u97 97),Z2830,Z4051⟩,⟨Z1018,Z2049,(R Z3262 u123 123),Z4140⟩⟩,⟨⟨(R u71 Z321 71),Z1355,Z2382,Z3899⟩,⟨(R (R Z646 u69 69) u73 73),Z1582,(R u37 Z2703 37),Z3978⟩,⟨(R u113 (R u65 Z847 65) 113),Z1848,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4072⟩,⟨(R (R Z1098 u30 30) u150 150),Z2161,Z3319,Z4160⟩⟩,⟨⟨(R u71 Z362 71),Z1426,Z2432,Z3922⟩,⟨(R u7 Z719 7),Z1605,Z2770,Z3997⟩,⟨(R u90 Z895 90),(R u101 Z1891 101),Z2910,Z4104⟩,⟨(R u71 Z1165 71),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3412,(R u71 Z1165 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u71 Z1174 71),(R u60 (R u44 Z2231 44) 60),Z3469⟩,⟨(R u71 Z370 71),Z1437,(R (R Z2459 u64 64) u176 176),Z3927⟩,⟨(R u71 Z733 71),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2777,Z4003⟩,⟨(R u90 Z908 90),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u57 Z3106 57),Z4109⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1201,Z2335,Z3663⟩,⟨Z505,(R u94 (R u90 Z1538 90) 94),(R u113 (R Z2537 u97 97) 113),Z3946⟩,⟨Z772,(R u37 (R u1 Z1672 1) 37),Z2803,Z4039⟩,⟨Z969,(R u37 (R u7 Z1962 7) 37),(R (R Z3205 u122 122) u125 125),Z4128⟩⟩,⟨⟨Z264,Z1229,Z2366,Z3820⟩,⟨Z593,Z1560,Z2674,Z3965⟩,⟨Z802,Z1787,Z2837,Z4058⟩,⟨Z1032,Z2056,Z3298,Z4146⟩⟩,⟨⟨(R u71 Z331 71),Z1372,Z2404,Z3906⟩,⟨(R (R Z673 u30 30) u142 142),Z1588,(R u113 (R u101 Z2738 101) 113),Z3984⟩,⟨Z865,(R Z1865 u108 108),Z2888,Z4078⟩,⟨Z1129,(R (R Z2168 u105 105) u122 122),Z3328,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1184,(R u60 (R u44 Z2239 44) 60),Z3500⟩,⟨(R u1 Z398 1),(R (R Z1472 u30 30) u157 157),(R Z2482 u108 108),Z3931⟩,⟨(R u71 Z742 71),(R u94 Z1633 94),Z2784,Z4008⟩,⟨Z922,(R u37 Z1910 37),(R u57 Z3116 57),Z4114⟩⟩,⟨⟨Z158,Z1212,Z2344,Z3670⟩,⟨Z526,(R u94 (R u90 Z1543 90) 94),(R (R (R Z2564 u49 49) u52 52) u178 178),Z3951⟩,⟨Z778,Z1729,Z2807,Z4043⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),(R u101 (R u71 Z1988 71) 101),(R (R (R Z3234 u59 59) u64 64) u191 191),Z4132⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),(R u57 Z1251 57),Z2370,Z3854⟩,⟨(R Z597 u108 108),Z1565,Z2685,Z3970⟩,⟨Z808,(R Z1817 u97 97),Z2847,Z4063⟩,⟨Z1067,(R u57 Z2070 57),Z3305,Z4151⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z1390 u89 89) u123 123),Z2412,Z3911⟩,⟨(R u94 Z688 94),Z1592,Z2755,Z3989⟩,⟨Z877,(R Z1869 u108 108),Z2895,Z4087⟩,⟨(R u7 Z1139 7),Z2183,Z3380,(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1193,Z2276,Z3548⟩,⟨(R u90 Z478 90),(R u94 Z1528 94),(R Z2486 u108 108),Z3937⟩,⟨(R u71 Z749 71),Z1638,Z2792,Z4012⟩,⟨Z944,(R u101 Z1934 101),Z3158,Z4118⟩⟩,⟨⟨Z184,Z1220,Z2349,Z3745⟩,⟨(R Z541 u73 73),(R u94 Z1550 94),Z2594,Z3955⟩,⟨Z791,Z1750,Z2817,Z4048⟩,⟨Z1006,Z2011,(R (R Z3259 u123 123) u125 125),Z4136⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u94 (R u90 Z1331 90) 94),Z2374,Z3896⟩,⟨Z609,Z1572,(R Z2694 u124 124),Z3974⟩,⟨(R u1 Z828 1),Z1831,Z2859,Z4069⟩,⟨Z1080,(R u44 Z2119 44),(R Z3315 u124 124),Z4156⟩⟩,⟨⟨(R u7 Z342 7),(R u90 Z1422 90),Z2420,Z3919⟩,⟨(R u7 Z710 7),Z1598,Z2766,Z3993⟩,⟨Z891,(R u37 Z1885 37),Z2907,Z4095⟩,⟨(R u7 Z1149 7),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3386,(R u7 Z1149 7)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1197,(R u101 Z2317 101),Z3635⟩,⟨Z493,(R u94 Z1534 94),(R u121 (R u113 Z2523 113) 121),Z3941⟩,⟨Z764,(R u94 Z1646 94),Z2796,Z4034⟩,⟨Z954,(R u101 Z1939 101),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z4122⟩⟩,⟨⟨(R Z188 u66 66),Z1225,Z2358,Z3754⟩,⟨(R (R Z567 u28 28) u140 140),Z1556,(R u113 Z2632 113),Z3960⟩,⟨Z797,(R (R Z1761 u66 66) u97 97),Z2832,Z4053⟩,⟨Z1020,Z2051,(R (R Z3263 u123 123) u125 125),Z4141⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2388,Z3900⟩,⟨(R (R Z647 u69 69) u73 73),Z1583,(R u37 Z2710 37),Z3979⟩,⟨(R u65 Z849 65),Z1851,(R (R Z2883 u64 64) u184 184),Z4073⟩,⟨(R (R Z1101 u30 30) u150 150),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3321,Z4161⟩⟩,⟨⟨(R u71 Z365 71),Z1428,Z2434,Z3923⟩,⟨(R u7 Z720 7),Z1606,Z2771,Z3998⟩,⟨(R u90 Z899 90),(R u101 Z1892 101),Z2911,Z4105⟩,⟨(R u71 Z1167 71),(R (R Z2222 u105 105) u123 123),Z3424,(R u71 Z1167 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u71 Z1175 71),(R u60 (R u44 Z2233 44) 60),Z3472⟩,⟨Z386,Z1447,Z2463,Z3928⟩,⟨(R u71 Z736 71),(R (R (R Z1630 u30 30) u64 64) u160 160),Z2780,Z4005⟩,⟨(R Z913 u66 66),(R u37 Z1906 37),(R u57 Z3110 57),Z4110⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1202,Z2339,Z3665⟩,⟨Z509,(R u94 (R u90 Z1539 90) 94),Z2541,Z3948⟩,⟨Z774,(R u37 (R u1 Z1677 1) 37),Z2804,Z4040⟩,⟨Z970,(R u37 (R u7 Z1971 7) 37),Z3211,Z4129⟩⟩,⟨⟨Z267,Z1231,Z2367,Z3823⟩,⟨(R Z594 u108 108),Z1562,Z2679,Z3966⟩,⟨Z803,Z1799,Z2839,Z4059⟩,⟨(R Z1046 u5 5),Z2057,Z3299,Z4147⟩⟩,⟨⟨(R u71 Z332 71),Z1384,Z2408,Z3907⟩,⟨(R (R Z675 u30 30) u142 142),Z1589,(R u101 Z2742 101),Z3985⟩,⟨Z868,(R Z1866 u108 108),Z2889,Z4079⟩,⟨(R u7 Z1132 7),(R (R Z2169 u108 108) u122 122),Z3351,(R u7 Z1132 7)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1187,(R u60 (R u44 Z2240 44) 60),Z3506⟩,⟨Z440,(R u94 Z1476 94),(R Z2483 u108 108),Z3932⟩,⟨(R u71 Z745 71),(R u94 Z1634 94),Z2788,Z4009⟩,⟨Z926,(R u37 Z1913 37),(R u57 Z3117 57),Z4115⟩⟩,⟨⟨Z161,Z1213,Z2345,Z3691⟩,⟨Z529,(R u94 (R u90 Z1544 90) 94),(R (R (R (R Z2565 u49 49) u52 52) u58 58) u178 178),Z3952⟩,⟨Z780,Z1732,Z2811,Z4044⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),(R u101 (R u71 Z1997 71) 101),(R (R (R Z3236 u59 59) u64 64) u191 191),Z4133⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R u57 Z1253 57),Z2371,Z3866⟩,⟨(R Z598 u108 108),Z1566,Z2686,Z3971⟩,⟨Z811,Z1818,Z2850,Z4064⟩,⟨(R Z1072 u69 69),(R u57 Z2074 57),Z3306,Z4152⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z1391 u89 89) u123 123),Z2414,Z3915⟩,⟨(R u94 Z694 94),Z1594,Z2758,Z3990⟩,⟨Z880,(R Z1870 u108 108),Z2896,Z4089⟩,⟨(R u7 Z1143 7),Z2185,Z3382,(R u7 Z1143 7)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1194,(R u37 Z2278 37),Z3551⟩,⟨Z479,(R u94 (R u90 Z1531 90) 94),(R Z2487 u108 108),Z3938⟩,⟨(R u71 Z751 71),Z1639,Z2793,Z4013⟩,⟨Z945,(R u101 Z1936 101),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4119⟩⟩,⟨⟨Z185,Z1221,Z2351,Z3746⟩,⟨(R Z545 u73 73),Z1553,(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),Z3956⟩,⟨Z794,Z1752,Z2824,Z4049⟩,⟨Z1016,Z2033,(R (R Z3260 u123 123) u125 125),Z4138⟩⟩,⟨⟨(R u71 Z319 71),(R (R u90 (R Z1338 u89 89) 90) u122 122),Z2379,Z3897⟩,⟨(R Z621 u5 5),Z1580,(R Z2697 u124 124),Z3975⟩,⟨(R (R Z833 u49 49) u145 145),Z1845,Z2863,Z4070⟩,⟨Z1088,(R u44 Z2128 44),(R Z3316 u124 124),Z4157⟩⟩,⟨⟨(R u7 Z343 7),(R u90 Z1423 90),Z2427,Z3920⟩,⟨(R u7 Z713 7),Z1600,Z2767,Z3994⟩,⟨(R u90 Z892 90),(R u37 (R Z1888 u5 5) 37),Z2908,Z4099⟩,⟨(R u71 Z1161 71),(R (R Z2218 u105 105) u108 108),Z3388,(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1198,(R (R Z2325 u105 105) u125 125),Z3644⟩,⟨Z496,(R u94 Z1535 94),(R u121 (R u113 Z2525 113) 121),Z3943⟩,⟨Z768,(R u94 Z1647 94),Z2799,Z4035⟩,⟨Z958,(R u101 Z1940 101),(R u94 Z3199 94),Z4123⟩⟩,⟨⟨(R Z189 u66 66),Z1226,Z2359,Z3756⟩,⟨Z573,Z1557,(R u113 Z2636 113),Z3961⟩,⟨Z799,(R (R Z1763 u66 66) u97 97),Z2833,Z4055⟩,⟨Z1021,Z2053,Z3292,Z4142⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2392,Z3901⟩,⟨Z652,Z1584,(R u37 Z2716 37),Z3980⟩,⟨(R u113 (R u65 Z853 65) 113),Z1854,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4074⟩,⟨(R (R Z1102 u30 30) u150 150),(R (R Z2165 u105 105) u108 108),Z3322,Z4163⟩⟩,⟨⟨(R u71 Z366 71),(R u90 Z1431 90),Z2435,Z3924⟩,⟨(R u7 Z722 7),Z1614,Z2772,Z4000⟩,⟨(R u90 Z901 90),(R u101 Z1895 101),(R u57 Z2924 57),Z4106⟩,⟨(R u71 Z1169 71),(R u44 Z2225 44),Z3427,(R u71 Z1169 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1182,(R u60 (R u44 Z2235 44) 60),Z3489⟩,⟨(R u1 Z389 1),(R (R Z1469 u30 30) u157 157),Z2465,Z3929⟩,⟨(R u71 Z739 71),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2781,Z4006⟩,⟨Z917,(R u37 Z1907 37),(R u57 Z3111 57),Z4112⟩⟩,⟨⟨Z141,Z1205,Z2341,Z3666⟩,⟨Z515,(R u94 Z1540 94),(R (R (R (R Z2562 u49 49) u52 52) u58 58) u178 178),Z3949⟩,⟨Z775,Z1712,Z2805,Z4041⟩,⟨Z971,(R u37 (R u7 Z1973 7) 37),(R (R (R Z3232 u59 59) u64 64) u191 191),Z4130⟩⟩,⟨⟨(R Z270 u5 5),(R u57 Z1248 57),Z2368,Z3824⟩,⟨(R Z595 u108 108),Z1563,Z2680,Z3968⟩,⟨Z804,(R Z1813 u97 97),Z2841,Z4060⟩,⟨(R Z1047 u5 5),Z2060,Z3300,Z4148⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z1388 u89 89),Z2409,Z3908⟩,⟨(R (R Z676 u30 30) u142 142),Z1590,(R u113 (R u101 Z2745 101) 113),Z3987⟩,⟨Z871,Z1867,Z2890,Z4082⟩,⟨(R u7 Z1135 7),Z2170,Z3353,(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1189,(R u60 (R u44 Z2242 44) 60),Z3524⟩,⟨Z447,(R (R Z1499 u89 89) u125 125),(R Z2484 u108 108),Z3935⟩,⟨(R u71 Z746 71),(R u94 Z1636 94),Z2790,Z4010⟩,⟨Z940,(R u101 Z1932 101),(R u57 Z3118 57),Z4116⟩⟩,⟨⟨Z163,Z1215,Z2346,Z3696⟩,⟨Z538,(R u94 (R u90 Z1545 90) 94),(R u113 Z2568 113),Z3953⟩,⟨Z788,Z1734,Z2813,Z4045⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),(R u101 (R u71 Z1999 71) 101),Z3257,Z4134⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u57 Z1254 57),Z2372,Z3868⟩,⟨Z602,Z1569,Z2689,Z3972⟩,⟨(R u1 Z814 1),Z1819,Z2855,Z4065⟩,⟨Z1076,Z2086,Z3310,Z4153⟩⟩,⟨⟨(R u7 Z340 7),(R Z1392 u123 123),Z2415,Z3916⟩,⟨Z696,Z1595,Z2762,Z3991⟩,⟨Z883,(R u37 Z1874 37),Z2897,Z4091⟩,⟨(R u7 Z1146 7),Z2188,Z3384,(R u7 Z1146 7)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1195,(R u37 Z2285 37),Z3613⟩,⟨(R u90 Z482 90),(R u94 (R u90 Z1532 90) 94),(R u121 (R u113 Z2516 113) 121),Z3939⟩,⟨Z758,Z1641,Z2794,Z4015⟩,⟨Z948,(R u101 Z1937 101),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z4120⟩⟩,⟨⟨Z186,Z1223,Z2354,Z3752⟩,⟨Z546,Z1554,(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),Z3958⟩,⟨Z795,Z1755,Z2829,Z4050⟩,⟨Z1017,Z2048,(R Z3261 u125 125),Z4139⟩⟩,⟨⟨(R u71 Z320 71),Z1341,Z2380,Z3898⟩,⟨(R Z625 u5 5),Z1581,Z2700,Z3976⟩,⟨(R u65 Z840 65),Z1847,(R (R (R Z2880 u52 52) u64 64) u184 184),Z4071⟩,⟨Z1089,(R (R Z2142 u58 58) u170 170),Z3317,Z4158⟩⟩,⟨⟨(R u7 Z344 7),Z1425,Z2430,Z3921⟩,⟨(R u7 Z714 7),Z1603,Z2768,Z3995⟩,⟨Z894,(R u101 Z1889 101),Z2909,Z4101⟩,⟨(R u71 Z1163 71),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3390,(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z1199,Z2329,Z3645⟩,⟨Z499,(R u94 Z1536 94),(R u121 (R u113 Z2529 113) 121),Z3944⟩,⟨Z770,Z1657,Z2801,Z4036⟩,⟨Z964,Z1957,(R u94 Z3200 94),Z4124⟩⟩,⟨⟨(R Z190 u66 66),Z1227,Z2361,Z3757⟩,⟨Z577,Z1558,Z2639,Z3963⟩,⟨Z800,Z1765,Z2834,Z4056⟩,⟨Z1022,Z2054,Z3293,Z4143⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2394,Z3902⟩,⟨Z656,Z1585,(R u101 Z2729 101),Z3982⟩,⟨(R u113 (R u65 Z856 65) 113),Z1857,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4075⟩,⟨(R u94 Z1104 94),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3324,Z4164⟩⟩,⟨⟨(R u71 Z367 71),(R u90 Z1432 90),(R u44 Z2442 44),Z3925⟩,⟨(R u7 Z723 7),(R (R (R Z1627 u28 28) u30 30) u160 160),Z2773,Z4001⟩,⟨Z903,(R u101 Z1896 101),(R u57 Z2925 57),Z4107⟩,⟨(R u71 Z1171 71),(R u60 (R u44 Z2226 44) 60),Z3430,(R u71 Z1171 71)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
