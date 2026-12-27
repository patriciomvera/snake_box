import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2462517 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3178821) (lf 286725) (lf 286725)) (lf 128105521160329) (lf 117111747289221) (lf 7449960491)) (node (node (lf 918820095555379332) (lf 3473789) (lf 918820095555379332) (lf 918820095555379332)) (lf 12819243183) (lf 12396576851988690042896) (lf 15906513073)) (node (node (lf 10478164982626875818004) (lf 13087604776) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 846776247694688404) (lf 68725987057741) (lf 1153060609606910172)) (node (node (lf 55528088969251) (lf 139650862661696) (lf 55528088969251) (lf 55528088969251)) (lf 9298010295745849426076) (lf 8634112179769926238370) (lf 3244301))) (node (node (node (lf 4630618117) (lf 3342675) (lf 4630618117) (lf 4630618117)) (lf 102815948431523) (lf 128106595131529) (lf 68726792429613)) (node (node (lf 14026940553) (lf 1695751) (lf 14026940553) (lf 14026940553)) (lf 35737416572945) (lf 1745107) (lf 811059)) (node (node (lf 8117414157133615939732) (lf 109962706092076) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288703145) (lf 139103322218701) (lf 140204578824415)) (node (node (lf 99517413499043) (lf 16913031292) (lf 99517413499043) (lf 99517413499043)) (lf 140200686117039) (lf 1062977070778040484) (lf 3244315))) (node (node (node (lf 581639) (lf 3514795) (lf 581639) (lf 581639)) (lf 11068532859376786292772) (lf 1794255) (lf 15906480301)) (node (node (lf 29139004497941) (lf 13422362648) (lf 29139004497941) (lf 29139004497941)) (lf 12953460905) (lf 1827015) (lf 140754200363192)) (node (node (lf 35736342732825) (lf 13893009460) (lf 35736342732825) (lf 35736342732825)) (lf 138001528610971) (lf 12913153249393756454942) (lf 17249050873)) (node (node (lf 8412526037914533249156) (lf 15301640271) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 141300197744801) (lf 1071983720075411622) (lf 3457321))) (node (node (node (lf 109960827576452) (lf 3211631) (lf 109960827576452) (lf 109960827576452)) (lf 8707709976289488486540) (lf 14832738501) (lf 17114718383)) (node (node (lf 1269787) (lf 13087506460) (lf 1269787) (lf 1269787)) (lf 1482805) (lf 14832853203) (lf 16846119099)) (node (node (lf 123158188531856) (lf 125356808634426) (lf 123158188531856) (lf 123158188531856)) (lf 139100906021037) (lf 1153045214564941984) (lf 3285391)) (node (node (lf 1035923583082487970) (lf 125359358771296) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 1859779) (lf 128108608430249) (lf 3473717)))) (node (node (node (node (lf 9518817198302440767492) (lf 3227975) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560118005452542083208) (lf 8412634141899923931268) (lf 16846266603)) (node (node (lf 1433745) (lf 3383707) (lf 1433745) (lf 1433745)) (lf 16040452267) (lf 15101206733) (lf 1071986469257216176)) (node (node (lf 88521223397525) (lf 116559507521576) (lf 88521223397525) (lf 88521223397525)) (lf 1564857) (lf 68725718556701) (lf 1153060608667254972)) (node (node (lf 55528357437477) (lf 1695939) (lf 55528357437477) (lf 55528357437477)) (lf 35738356244511) (lf 13134568226422340206660) (lf 3244303))) (node (node (node (lf 78582687194285503361908741) (lf 3227993) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 129205167022243) (lf 1044945627757707400) (lf 13429788191944845393964)) (node (node (lf 7674638256168252833928) (lf 15435874311) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751783085) (lf 6241820755) (lf 2056403)) (node (node (lf 2214846491) (lf 123156845821996) (lf 2214846491) (lf 2214846491)) (lf 1116998273120764072) (lf 121510330736797) (lf 1153061708313116862)) (node (node (lf 95119098552453) (lf 13893173320) (lf 95119098552453) (lf 95119098552453)) (lf 1144019871287689390) (lf 1892455) (lf 3391773))) (node (node (node (lf 40133852209157) (lf 3457381) (lf 40133852209157) (lf 40133852209157)) (lf 103915728511147) (lf 1925339) (lf 139104127393965)) (node (node (lf 29139004465157) (lf 15033171992) (lf 29139004465157) (lf 29139004465157)) (lf 1466419) (lf 5704851481) (lf 8389615723)) (node (node (lf 35736342700049) (lf 126455917625396) (lf 35736342700049) (lf 35736342700049)) (lf 9224227824150620029082) (lf 17114587355) (lf 17249050817)) (node (node (lf 56627600613411) (lf 2031695) (lf 56627600613411) (lf 56627600613411)) (lf 9445602264933595545776) (lf 57731273269289) (lf 3309867))) (node (node (node (lf 24740957888517) (lf 3482023) (lf 24740957888517) (lf 24740957888517)) (lf 3288719403) (lf 14832738445) (lf 9372022478413690945710)) (node (node (lf 10404224882845128286226) (lf 116558702215196) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1387137825643986964) (lf 16846151899) (lf 208915598884972)) (node (node (lf 87650737709102135901454371) (lf 139650460008506) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139101174472885) (lf 1859683) (lf 3449251)) (node (node (lf 26940786663433) (lf 139653010145376) (lf 26940786663433) (lf 26940786663433)) (lf 55530236715013) (lf 136904835899593) (lf 3391803)))) (node (node (node (node (lf 13020446852) (lf 3244363) (lf 13020446852) (lf 13020446852)) (lf 32438747504683) (lf 15503794375) (lf 15772442795)) (node (node (lf 1187857) (lf 196615) (lf 1187857) (lf 1187857)) (lf 8781505959783715651750) (lf 123709085524113) (lf 1007735)) (node (node (lf 86322065875085) (lf 16644374568) (lf 86322065875085) (lf 86322065875085)) (lf 1564839) (lf 139103322218715) (lf 14093884496544902529118)) (node (node (lf 29140078338053) (lf 15033983072) (lf 29140078338053) (lf 29140078338053)) (lf 69823216705583) (lf 13134568226422339960868) (lf 3457297))) (node (node (node (lf 10000375941) (lf 3342685) (lf 10000375941) (lf 10000375941)) (lf 1053944578930204834) (lf 745549) (lf 139104127639781)) (node (node (lf 5570256915) (lf 10469212184) (lf 5570256915) (lf 5570256915)) (lf 12953460911) (lf 12544200348022960848916) (lf 1728691)) (node (node (lf 6375596059) (lf 138550008840236) (lf 6375596059) (lf 6375596059)) (lf 11585104751532957909018) (lf 8265136760400524181660) (lf 141304359002337)) (node (node (lf 125905424130181) (lf 126457259802696) (lf 125905424130181) (lf 125905424130181)) (lf 175926223028272) (lf 108203214755541699262988326) (lf 3244321))) (node (node (node (lf 40134926016521) (lf 3457383) (lf 40134926016521) (lf 40134926016521)) (lf 130304812884139) (lf 5436448781) (lf 69826438291503)) (node (node (lf 117108525670533) (lf 16912449560) (lf 117108525670533) (lf 117108525670533)) (lf 3959840803) (lf 1794139) (lf 17114833147)) (node (node (lf 87046201075363972919787536) (lf 105565599039546) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 106115557187765) (lf 53332690051153) (lf 141303956119745)) (node (node (lf 11342766243) (lf 17046683727) (lf 11342766243) (lf 11342766243)) (lf 9445602263833815416992) (lf 136904835916005) (lf 3522861))) (node (node (node (lf 9887797121271134789636) (lf 3252619) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 3154468903) (lf 663631) (lf 16040960177)) (node (node (lf 12483526811) (lf 16644276252) (lf 12483526811) (lf 12483526811)) (lf 99517816152213) (lf 1810525) (lf 141304224768237)) (node (node (lf 15235063971) (lf 12885549120) (lf 15235063971) (lf 15235063971)) (lf 103915996946589) (lf 7181492323) (lf 3522821)) (node (node (lf 10920940892388331929636) (lf 139653278580836) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 97926681079912863791333380) (lf 16712016041) (lf 3350935)))) (node (node (node (node (lf 2483101701) (lf 3211601) (lf 2483101701) (lf 2483101701)) (lf 10994736881380318601250) (lf 114912455614661) (lf 68726792478821)) (node (node (lf 82209907429036952849055752) (lf 12080021511) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 35737416622121) (lf 1728595) (lf 1007715)) (node (node (lf 121506840682637) (lf 102266124582956) (lf 121506840682637) (lf 121506840682637)) (lf 16711622837) (lf 139103053766813) (lf 14093884494345342271550)) (node (node (lf 88255274378863047984037892) (lf 15436636262) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115691405487) (lf 130307766132933) (lf 3424537))) (node (node (node (lf 13221666949) (lf 3318163) (lf 13221666949) (lf 13221666949)) (lf 59926403964965) (lf 1695949) (lf 15906676941)) (node (node (lf 29138736029715) (lf 12482723864) (lf 29138736029715) (lf 29138736029715)) (lf 106114751766673) (lf 120960574963860) (lf 17181909224)) (node (node (lf 35736342749213) (lf 12080144436) (lf 35736342749213) (lf 35736342749213)) (lf 105016045559979) (lf 9298167940976408625308) (lf 141304358969537)) (node (node (lf 125906229436549) (lf 14227767375) (lf 125906229436549) (lf 125906229436549)) (lf 175926222913568) (lf 1071984270166999238) (lf 3309863))) (node (node (node (lf 110510650499205) (lf 3195245) (lf 110510650499205) (lf 110510650499205)) (lf 130304812916909) (lf 7315496973) (lf 17114718443)) (node (node (lf 116558702747780) (lf 98966515908636) (lf 116558702747780) (lf 116558702747780)) (lf 12148170915) (lf 6376087579) (lf 17114816747)) (node (node (lf 123708011454609) (lf 12482895930) (lf 123708011454609) (lf 123708011454609)) (lf 103916399665325) (lf 123710025212065) (lf 3195139)) (node (node (lf 11745419427) (lf 126458065109076) (lf 11745419427) (lf 11745419427)) (lf 811075) (lf 15638257865) (lf 3326257))) (node (node (node (lf 112710479126669) (lf 3375485) (lf 112710479126669) (lf 112710479126669)) (lf 7449468967) (lf 1712335) (lf 15906709713)) (node (node (lf 15944730714125) (lf 98967321215016) (lf 15944730714125) (lf 15944730714125)) (lf 103915996881045) (lf 51133398294557) (lf 139105067049149)) (node (node (lf 15235113123) (lf 125357211287616) (lf 15235113123) (lf 15235113123)) (lf 7084401006900703232156) (lf 15369789603) (lf 3227913)) (node (node (lf 128104447402149) (lf 16913465468) (lf 128104447402149) (lf 128104447402149)) (lf 125908377215173) (lf 1925227) (lf 3473729))))) (node (node (node (node (node (lf 548869) (lf 3227973) (lf 548869) (lf 548869)) (lf 6789194545579406164104) (lf 125907840311429) (lf 109412288176133265261609002)) (node (node (lf 918828892453707908) (lf 3506557) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040468655) (lf 123709085556937) (lf 17248886961)) (node (node (lf 10478164982626875817996) (lf 109962437656616) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 846777897163456660) (lf 68725987057693) (lf 1153060609606910140)) (node (node (lf 29140078338083) (lf 13422362691) (lf 29140078338083) (lf 29140078338083)) (lf 9298023808193998979228) (lf 1876069) (lf 3326221))) (node (node (node (lf 2483200005) (lf 3391829) (lf 2483200005) (lf 2483200005)) (lf 129204227498147) (lf 1044949476249747652) (lf 59930162339885)) (node (node (lf 11879587985) (lf 14227767303) (lf 11879587985) (lf 11879587985)) (lf 11215841098488869093392) (lf 14698586323) (lf 679987)) (node (node (lf 8117414157133615939724) (lf 11543371820) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 136902151184565) (lf 123709890863261) (lf 1153061709118554334)) (node (node (lf 125905692565667) (lf 17046683715) (lf 125905692565667) (lf 125905692565667)) (lf 12819325103) (lf 1044961022799544484) (lf 3277083))) (node (node (node (lf 1122313) (lf 3375461) (lf 1122313) (lf 1122313)) (lf 11068532857727317475340) (lf 1925327) (lf 139104127590605)) (node (node (lf 46731190542357) (lf 647192) (lf 46731190542357) (lf 46731190542357)) (lf 11879653521) (lf 14899888326) (lf 140754200363192)) (node (node (lf 53328528777241) (lf 116560312827956) (lf 53328528777241) (lf 53328528777241)) (lf 138001260044443) (lf 15101321435) (lf 141304224751841)) (node (node (lf 8412526040113556504708) (lf 15302516836) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115557171377) (lf 1908841) (lf 3522857))) (node (node (node (lf 109962438189188) (lf 3285391) (lf 109962438189188) (lf 109962438189188)) (lf 8707709974640019669132) (lf 15906480325) (lf 140203773485287)) (node (node (lf 32437673631771) (lf 109961632350236) (lf 32437673631771) (lf 32437673631771)) (lf 1387137825643986964) (lf 16846135515) (lf 9372081034554964132026)) (node (node (lf 1335331) (lf 126456320278586) (lf 1335331) (lf 1335331)) (lf 139100906021021) (lf 9445746397716005126304) (lf 3293443)) (node (node (lf 1384489) (lf 126458870415456) (lf 1384489) (lf 1384489)) (lf 1613893) (lf 16712016101) (lf 3506485)))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 1335429) (lf 1335429)) (lf 8560118009301034123400) (lf 8412670172895966150788) (lf 16040943843)) (node (node (lf 1695889) (lf 3408255) (lf 1695889) (lf 1695889)) (lf 12819226791) (lf 123709085556881) (lf 1153052362329948336)) (node (node (lf 88521223397517) (lf 123156577386536) (lf 88521223397517) (lf 88521223397517)) (lf 1515687) (lf 68725718491165) (lf 2089087)) (node (node (lf 29139809902597) (lf 14227767363) (lf 29139809902597) (lf 29139809902597)) (lf 69823350956091) (lf 13134568226422340206628) (lf 3260687))) (node (node (node (lf 10000343173) (lf 3359067) (lf 10000343173) (lf 10000343173)) (lf 837765199746654370) (lf 1044949476249747592) (lf 15906726117)) (node (node (lf 1812111379) (lf 2031623) (lf 1812111379) (lf 1812111379)) (lf 11879702701) (lf 5704933445) (lf 2056371)) (node (node (lf 4228128799) (lf 125355869110316) (lf 4228128799) (lf 4228128799)) (lf 1531963) (lf 139103053717661) (lf 1148555359906676926)) (node (node (lf 125905692598437) (lf 116561655005256) (lf 125905692598437) (lf 125905692598437)) (lf 1581121) (lf 108203214782563847118798918) (lf 3440925))) (node (node (node (lf 40134925950981) (lf 3539301) (lf 40134925950981) (lf 40134925950981)) (lf 130304007577771) (lf 1053962173398220994) (lf 9298226494919463764140)) (node (node (lf 46732801187861) (lf 15301640216) (lf 46732801187861) (lf 46732801187861)) (lf 3959857203) (lf 6510157849) (lf 8389615707)) (node (node (lf 53328528744465) (lf 16644472884) (lf 53328528744465) (lf 53328528744465)) (lf 9224227824150619963546) (lf 1144037465621479630) (lf 141304224555201)) (node (node (lf 56628003282983) (lf 2031823) (lf 56628003282983) (lf 56628003282983)) (lf 9445602264933595545760) (lf 57731139051561) (lf 3391789))) (node (node (node (lf 42334217805837) (lf 3359091) (lf 42334217805837) (lf 42334217805837)) (lf 3288719399) (lf 15906480269) (lf 16040960233)) (node (node (lf 10404368998033204142098) (lf 123155772080156) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1387137825643986964) (lf 14967070875) (lf 208915598884956)) (node (node (lf 11208532131) (lf 12885450816) (lf 11208532131) (lf 11208532131)) (lf 106115557073053) (lf 6913040483) (lf 3457285)) (node (node (lf 57727649128487) (lf 126459138850916) (lf 57727649128487) (lf 57727649128487)) (lf 55531042086981) (lf 136904835899561) (lf 3440955)))) (node (node (node (node (lf 1089541) (lf 3260747) (lf 1089541) (lf 1089541)) (lf 32438613270563) (lf 1035941177416278210) (lf 16846250155)) (node (node (lf 3288473613) (lf 10469212167) (lf 3288473613) (lf 3288473613)) (lf 1450033) (lf 14027399313) (lf 974947)) (node (node (lf 121506572230805) (lf 138549740404776) (lf 121506572230805) (lf 121506572230805)) (lf 104465954128038) (lf 123709890977949) (lf 14093884496544902529086)) (node (node (lf 55528894341157) (lf 15301640259) (lf 55528894341157) (lf 55528894341157)) (lf 69823216705567) (lf 128108474425541) (lf 3358995))) (node (node (node (lf 11074117765) (lf 3211615) (lf 11074117765) (lf 11074117765)) (lf 1053944579064422562) (lf 876621) (lf 130307900350637)) (node (node (lf 10109185075051814354963) (lf 11274616856) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 106114751766697) (lf 121510330785941) (lf 137454121795762)) (node (node (lf 6375858207) (lf 139649520484396) (lf 6375858207) (lf 6375858207)) (lf 11585104751532957843482) (lf 9298167940976811344028) (lf 141304359002305)) (node (node (lf 99517413499013) (lf 16644636744) (lf 99517413499013) (lf 99517413499013)) (lf 175926223028256) (lf 108203214782563297027211302) (lf 3359011))) (node (node (node (lf 40134926082057) (lf 3539303) (lf 40134926082057) (lf 40134926082057)) (lf 130303739125901) (lf 7315497029) (lf 13503516619794991923246)) (node (node (lf 117110136348821) (lf 17046683672) (lf 117110136348821) (lf 117110136348821)) (lf 3959840787) (lf 6376104027) (lf 16980599019)) (node (node (lf 106113677893777) (lf 12482797626) (lf 106113677893777) (lf 106113677893777)) (lf 106115557187757) (lf 6510338081) (lf 17248821441)) (node (node (lf 127004935774371) (lf 17047347326) (lf 127004935774371) (lf 127004935774371)) (lf 565315) (lf 128108608659657) (lf 3359023))) (node (node (node (lf 95117487743109) (lf 3449251) (lf 95117487743109) (lf 95117487743109)) (lf 4228243499) (lf 647239) (lf 16040927441)) (node (node (lf 14631010459) (lf 138548935098396) (lf 14631010459) (lf 14631010459)) (lf 103916265447589) (lf 68725987057755) (lf 141304224768221)) (node (node (lf 11476983971) (lf 13893107776) (lf 11476983971) (lf 11476983971)) (lf 139100905971885) (lf 6913024035) (lf 3547567)) (node (node (lf 10920940888539839889416) (lf 16644882534) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 117111747322053) (lf 15638012073) (lf 3375425)))) (node (node (node (node (lf 4630585349) (lf 3342673) (lf 4630585349) (lf 4630585349)) (lf 96218878664867) (lf 128106595147973) (lf 59930565189677)) (node (node (lf 10805715085) (lf 12482723847) (lf 10805715085) (lf 10805715085)) (lf 35737416605737) (lf 6107603027) (lf 1007699)) (node (node (lf 121508719763613) (lf 105564659515436) (lf 121508719763613) (lf 121508719763613)) (lf 12953526441) (lf 123709890928845) (lf 115457101795695841518534718)) (node (node (lf 95119098552483) (lf 2031683) (lf 95119098552483) (lf 95119098552483)) (lf 140200686117051) (lf 130307766132901) (lf 3490073))) (node (node (node (lf 13221798021) (lf 3342687) (lf 13221798021) (lf 13221798021)) (lf 59926403964941) (lf 1679555) (lf 15906676909)) (node (node (lf 29139004465171) (lf 12885426200) (lf 29139004465171) (lf 29139004465171)) (lf 12953460909) (lf 117112082825364) (lf 140754200363192)) (node (node (lf 35736342749209) (lf 13087703092) (lf 35736342749209) (lf 35736342749209)) (lf 105016045559963) (lf 1826911) (lf 17249067233)) (node (node (lf 6641602578041397330052) (lf 14228774996) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691421873) (lf 1071984270166999206) (lf 3326247))) (node (node (node (lf 110512261111941) (lf 3309933) (lf 110512261111941) (lf 110512261111941)) (lf 130304812884133) (lf 14027432133) (lf 16040943791)) (node (node (lf 116560313360516) (lf 102265050841116) (lf 116560313360516) (lf 116560313360516)) (lf 1532083) (lf 6107586587) (lf 17114816731)) (node (node (lf 105563922071696) (lf 13893058618) (lf 105563922071696) (lf 105563922071696)) (lf 103916399665309) (lf 123709890896033) (lf 3227907)) (node (node (lf 127005338427555) (lf 16644735060) (lf 127005338427555) (lf 127005338427555)) (lf 1614019) (lf 15638257833) (lf 3375413))) (node (node (node (lf 112711552868493) (lf 3391869) (lf 112711552868493) (lf 112711552868493)) (lf 7449600047) (lf 1695943) (lf 15906709681)) (node (node (lf 51129237069837) (lf 102265856147496) (lf 51129237069837) (lf 51129237069837)) (lf 846777897163571364) (lf 68725718605853) (lf 141304224653533)) (node (node (lf 8338730055520019054755) (lf 126456722931776) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 9298023808194401697964) (lf 15772475619) (lf 3326217)) (node (node (lf 128105521160359) (lf 17047683198) (lf 128105521160359) (lf 128105521160359)) (lf 117111478853765) (lf 7449976939) (lf 3506497))))) (node (node (node (node (node (lf 286739) (lf 3162439) (lf 286739) (lf 286739)) (lf 8560118009301034123428) (lf 125908377182341) (lf 16040960235)) (node (node (lf 253969) (lf 3539325) (lf 253969) (lf 253969)) (lf 11745452199) (lf 14027432137) (lf 1153052362330144976)) (node (node (lf 10478164980977407000588) (lf 11274936360) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 12416606375) (lf 68725718556749) (lf 1153060609606779068)) (node (node (lf 55528894275619) (lf 13423370312) (lf 55528894275619) (lf 55528894275619)) (lf 1564735) (lf 59930162520133) (lf 3162383))) (node (node (node (lf 4630683653) (lf 3424597) (lf 4630683653) (lf 4630683653)) (lf 129205167038635) (lf 936859236700815496) (lf 68726792233005)) (node (node (lf 14027071633) (lf 15033171975) (lf 14027071633) (lf 14027071633)) (lf 11215908654132681342992) (lf 1794259) (lf 13651140118577370775602)) (node (node (lf 8117414155484147122316) (lf 13892943916) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 136901614280873) (lf 139103322218653) (lf 1153061709118554302)) (node (node (lf 125906229436579) (lf 17047249022) (lf 125906229436579) (lf 125906229436579)) (lf 17114325179) (lf 1062975421309026468) (lf 3326235))) (node (node (node (lf 22541129293829) (lf 3391845) (lf 22541129293829) (lf 22541129293829)) (lf 11068532859376786243596) (lf 1794243) (lf 139104127590573)) (node (node (lf 29138736029701) (lf 1695768) (lf 29138736029701) (lf 29138736029701)) (lf 12953460881) (lf 6510256201) (lf 2056315)) (node (node (lf 35736342732817) (lf 123157382692916) (lf 35736342732817) (lf 35736342732817)) (lf 7010609527555859234970) (lf 140202833862875) (lf 141304224751809)) (node (node (lf 8412526040113757855876) (lf 15435874383) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 141300197728417) (lf 57731273498697) (lf 3195179))) (node (node (node (lf 1155085) (lf 3309935) (lf 1155085) (lf 1155085)) (lf 8707709976289488437388) (lf 13758931085) (lf 140203773485231)) (node (node (lf 32437539397651) (lf 10469629980) (lf 32437539397651) (lf 32437539397651)) (lf 169328347856932) (lf 14832853147) (lf 2072701)) (node (node (lf 2885984291) (lf 16644522042) (lf 2885984291) (lf 2885984291)) (lf 106115557138605) (lf 1153045214564843680) (lf 3326211)) (node (node (lf 26940786663461) (lf 16644833376) (lf 26940786663461) (lf 26940786663461)) (lf 55530505183301) (lf 15638241481) (lf 3522869)))) (node (node (node (node (lf 1597573) (lf 3162443) (lf 1597573) (lf 1597573)) (lf 8560118009301034107016) (lf 1630279) (lf 16846282987)) (node (node (lf 1695919) (lf 3473791) (lf 1695919) (lf 1695919)) (lf 16040452263) (lf 14027432081) (lf 1153052362061512880)) (node (node (lf 103914654638235) (lf 125355600674856) (lf 103914654638235) (lf 103914654638235)) (lf 12819259559) (lf 105180088500219139439820828) (lf 69826975096895)) (node (node (lf 55528894308389) (lf 14228676692) (lf 55528894308389) (lf 55528894308389)) (lf 69823350956079) (lf 13134550210374361710628) (lf 3293455))) (node (node (node (lf 11074084997) (lf 3244381) (lf 11074084997) (lf 11074084997)) (lf 1053937981860438178) (lf 1044949476249731208) (lf 16980484331)) (node (node (lf 3422724115) (lf 16912449543) (lf 3422724115) (lf 3422724115)) (lf 106114751783081) (lf 6241820741) (lf 1859795)) (node (node (lf 6375612447) (lf 126455380754476) (lf 6375612447) (lf 6375612447)) (lf 34638576050203) (lf 139103053652125) (lf 141304359002361)) (node (node (lf 99517145063557) (lf 123158724870216) (lf 99517145063557) (lf 99517145063557)) (lf 35738356162593) (lf 108203214782563847118798886) (lf 3490077))) (node (node (node (lf 22541666230281) (lf 3359079) (lf 22541666230281) (lf 22541666230281)) (lf 103915460059301) (lf 1679437) (lf 1957999)) (node (node (lf 46732801122309) (lf 15435874328) (lf 46732801122309) (lf 46732801122309)) (lf 3557187619) (lf 189122443116616) (lf 8389615675)) (node (node (lf 53330676293657) (lf 138550545711156) (lf 53330676293657) (lf 53330676293657)) (lf 9224218816401005428890) (lf 1843297) (lf 17249018081)) (node (node (lf 10846892702916925472774) (lf 16912449615) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 9445602264933595480224) (lf 1621353597059530792) (lf 3440941))) (node (node (node (lf 9887797112474236461060) (lf 3391859) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 4228259887) (lf 8707854109071898083468) (lf 17248936173)) (node (node (lf 10404369013426501148690) (lf 125354795368476) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 169328347742228) (lf 14698569883) (lf 1711436586065690716)) (node (node (lf 11476967587) (lf 13087801408) (lf 11476967587) (lf 11476967587)) (lf 139101174472877) (lf 7181475939) (lf 3482023)) (node (node (lf 26940786647049) (lf 16644866148) (lf 26940786647049) (lf 26940786647049)) (lf 55531042021381) (lf 128108474212521) (lf 3506491)))) (node (node (node (node (lf 872488965) (lf 3293515) (lf 872488965) (lf 872488965)) (lf 58827831877675) (lf 1646665) (lf 9224444023324234498218)) (node (node (lf 3288473609) (lf 11274616839) (lf 3288473609) (lf 3288473609)) (lf 26941189365801) (lf 15101206673) (lf 974931)) (node (node (lf 103914386186381) (lf 139649252048936) (lf 103914386186381) (lf 103914386186381)) (lf 12953526453) (lf 139103053766869) (lf 14093884496544902398014)) (node (node (lf 55528357404677) (lf 15302418532) (lf 55528357404677) (lf 55528357404677)) (lf 11732696719070832476190) (lf 130307497681093) (lf 3375385))) (node (node (node (lf 13221601413) (lf 3244383) (lf 13221601413) (lf 13221601413)) (lf 1417261) (lf 876635) (lf 139104127639725)) (node (node (lf 1220629) (lf 11543085080) (lf 1220629) (lf 1220629)) (lf 97318390276241) (lf 117112149942421) (lf 8523800679)) (node (node (lf 1318945) (lf 102266661453876) (lf 1318945) (lf 1318945)) (lf 11585104749883086422042) (lf 9298167940976811278492) (lf 17249067257)) (node (node (lf 125906229502117) (lf 138551887888456) (lf 125906229502117) (lf 125906229502117)) (lf 1441187619047604256) (lf 128108608643271) (lf 3178789))) (node (node (node (lf 79791760605864921497911300) (lf 3211625) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 103915728511141) (lf 5167947789) (lf 13503584176538449985582)) (node (node (lf 117110136283269) (lf 92369446043676) (lf 117110136283269) (lf 117110136283269)) (lf 1482931) (lf 6241869907) (lf 16980599003)) (node (node (lf 123705863938193) (lf 13087752250) (lf 123705863938193) (lf 123705863938193)) (lf 106115557187741) (lf 12986944728738600452128) (lf 3162371)) (node (node (lf 11745435815) (lf 123159530176596) (lf 11745435815) (lf 11745435815)) (lf 581699) (lf 128108608659625) (lf 3178801))) (node (node (node (lf 112709673787525) (lf 3187075) (lf 112709673787525) (lf 112709673787525)) (lf 7449468971) (lf 778319) (lf 16040927409)) (node (node (lf 14631256219) (lf 139648446742556) (lf 14631256219) (lf 14631256219)) (lf 103916265447573) (lf 53332555816989) (lf 139105067180253)) (node (node (lf 15235080355) (lf 116561118134336) (lf 15235080355) (lf 15235080355)) (lf 139100905971869) (lf 15504023779) (lf 3178761)) (node (node (lf 10920940892388331913224) (lf 138553901154406) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 125907840344261) (lf 136904835670185) (lf 3408193)))) (node (node (node (node (lf 1409392645) (lf 3227987) (lf 1409392645) (lf 1409392645)) (lf 102816082665643) (lf 128107132035271) (lf 68726792478765)) (node (node (lf 10805715081) (lf 12885426183) (lf 10805715081) (lf 10805715081)) (lf 26941055115281) (lf 5704933395) (lf 1007667)) (node (node (lf 121508719730837) (lf 11543273516) (lf 121508719730837) (lf 121508719730837)) (lf 16711688377) (lf 139103322218709) (lf 141304358985951)) (node (node (lf 99517145063587) (lf 2031811) (lf 99517145063587) (lf 99517145063587)) (lf 12953575599) (lf 128108474179749) (lf 3522841))) (node (node (node (lf 73735) (lf 3408225) (lf 73735) (lf 73735)) (lf 59926672416781) (lf 1794253) (lf 16980484301)) (node (node (lf 46732801122323) (lf 548888) (lf 46732801122323) (lf 46732801122323)) (lf 11879686289) (lf 990909030104334484) (lf 17181909176)) (node (node (lf 53330676293663) (lf 109963242962996) (lf 53330676293663) (lf 53330676293663)) (lf 103916399648939) (lf 69825498701915) (lf 17249067201)) (node (node (lf 8412526040113757855906) (lf 15033172047) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 106115691421857) (lf 1044962122311188646) (lf 3408169))) (node (node (node (lf 110512261177481) (lf 3342701) (lf 110512261177481) (lf 110512261177481)) (lf 8707709976289488486564) (lf 14832771277) (lf 17114718439)) (node (node (lf 2214797333) (lf 105563585773596) (lf 2214797333) (lf 2214797333)) (lf 1466531) (lf 104576584825608357357961242) (lf 17114816699)) (node (node (lf 123156108116112) (lf 116560715481146) (lf 123156108116112) (lf 123156108116112)) (lf 139100906021045) (lf 1153045214564942032) (lf 3252619)) (node (node (lf 15503515811) (lf 138552693194836) (lf 15503515811) (lf 15503515811)) (lf 1630403) (lf 136904835915977) (lf 3391797))) (node (node (node (lf 95118293049477) (lf 3416479) (lf 95118293049477) (lf 95118293049477)) (lf 91277957943850287122169894) (lf 1827023) (lf 17248919761)) (node (node (lf 18143888187405) (lf 105564391079976) (lf 18143888187405) (lf 18143888187405)) (lf 846777897163571348) (lf 68725987057749) (lf 141304224522429)) (node (node (lf 1351717) (lf 16644571200) (lf 1351717) (lf 1351717)) (lf 9298023808194401697948) (lf 15504007331) (lf 3178765)) (node (node (lf 128104447402121) (lf 139654889193596) (lf 128104447402121) (lf 128104447402121)) (lf 125907571875973) (lf 7315742819) (lf 3522881))))) (node (node (node (node (node (lf 548899) (lf 3211591) (lf 548899) (lf 548899)) (lf 8560081976655523119240) (lf 7822338331541218279556) (lf 15906726115)) (node (node (lf 9961593105864873607174) (lf 3359103) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819226795) (lf 114912724066449) (lf 1153052362330144944)) (node (node (lf 10478164982626875768844) (lf 13892911144) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 1515699) (lf 51132995575837) (lf 1139548160517701820)) (node (node (lf 29140078370853) (lf 1695811) (lf 29140078370853) (lf 29140078370853)) (lf 35738356244527) (lf 59930430971941) (lf 3211535))) (node (node (node (lf 4630814725) (lf 3490133) (lf 4630814725) (lf 4630814725)) (lf 102816082649251) (lf 8560226109437932765320) (lf 13429720636300764741676)) (node (node (lf 14027202705) (lf 15301640199) (lf 14027202705) (lf 14027202705)) (lf 97318524526761) (lf 1744981) (lf 2056419)) (node (node (lf 8117414157133615890572) (lf 116559775957036) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 136902151184553) (lf 139103053717709) (lf 1153061709118423230)) (node (node (lf 99517413531813) (lf 13422420040) (lf 99517413531813) (lf 99517413531813)) (lf 17114325167) (lf 1062977070777794724) (lf 3375389))) (node (node (node (lf 22541666164741) (lf 3424613) (lf 22541666164741) (lf 22541666164741)) (lf 97318390292645) (lf 1925315) (lf 130307497500845)) (node (node (lf 46732801155093) (lf 14227767320) (lf 46732801155093) (lf 46732801155093)) (lf 7084346957107568115856) (lf 6510256153) (lf 8523849851)) (node (node (lf 53330676293661) (lf 125356405981236) (lf 53330676293661) (lf 53330676293661)) (lf 9224227824150620029098) (lf 17114603743) (lf 17249050849)) (node (node (lf 1368103) (lf 15436734566) (lf 1368103) (lf 1368103)) (lf 7121298999747529801888) (lf 57731273498665) (lf 3244331))) (node (node (node (lf 24740957921293) (lf 3342703) (lf 24740957921293) (lf 24740957921293)) (lf 1433647) (lf 15906611405) (lf 140203773452463)) (node (node (lf 50031738724379) (lf 13892812828) (lf 50031738724379) (lf 50031738724379)) (lf 169328347856916) (lf 14967070931) (lf 1711436586065690716)) (node (node (lf 2886000675) (lf 138550948364346) (lf 2886000675) (lf 2886000675)) (lf 106115557138589) (lf 1153045214430625952) (lf 3350935)) (node (node (lf 22542605918217) (lf 138553498501216) (lf 22542605918217) (lf 22542605918217)) (lf 55531042054213) (lf 15638241449) (lf 3359035)))) (node (node (node (node (lf 1597603) (lf 3195211) (lf 1597603) (lf 1597603)) (lf 1400875) (lf 12027628456416746422278) (lf 16040943787)) (node (node (lf 13825851536) (lf 3539327) (lf 13825851536) (lf 13825851536)) (lf 16040583343) (lf 15101206729) (lf 1153051262549885104)) (node (node (lf 121506840682651) (lf 126455112319016) (lf 121506840682651) (lf 121506840682651)) (lf 1564851) (lf 123709890978005) (lf 69826438225983)) (node (node (lf 55528088969221) (lf 15033172035) (lf 55528088969221) (lf 55528088969221)) (lf 69823350956063) (lf 13134568224772871192612) (lf 3326223))) (node (node (node (lf 13221568645) (lf 3277149) (lf 13221568645) (lf 13221568645)) (lf 1053944579064430763) (lf 630851) (lf 15906726061)) (node (node (lf 3422773267) (lf 17046683655) (lf 3422773267) (lf 3422773267)) (lf 11879702697) (lf 6241820693) (lf 1859763)) (node (node (lf 4228112411) (lf 16644407340) (lf 4228112411) (lf 4228112411)) (lf 11585104751532957909034) (lf 9298167940976811344076) (lf 17249067261)) (node (node (lf 125906229469349) (lf 125357748158536) (lf 125906229469349) (lf 125906229469349)) (lf 1441187619047604256) (lf 108202919607636519910162470) (lf 3522845))) (node (node (node (lf 40133852274697) (lf 3408231) (lf 40133852274697) (lf 40133852274697)) (lf 130303739125925) (lf 5436448837) (lf 69826438324327)) (node (node (lf 99516339626117) (lf 2031640) (lf 99516339626117) (lf 99516339626117)) (lf 3557187603) (lf 189122443018264) (lf 8523833403)) (node (node (lf 53330676293649) (lf 139650057355316) (lf 53330676293649) (lf 53330676293649)) (lf 9224227823600260169882) (lf 6510338141) (lf 17249018049)) (node (node (lf 10847144907794593103878) (lf 16913129596) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 9445602264933327044768) (lf 15638257893) (lf 3457325))) (node (node (node (lf 9887797121270329483268) (lf 3539315) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7449485359) (lf 1695823) (lf 16040960209)) (node (node (lf 120409073885339) (lf 126454307012636) (lf 120409073885339) (lf 120409073885339)) (lf 103915996995733) (lf 9224371956933029675162) (lf 208915598770268)) (node (node (lf 12013838499) (lf 109964048269376) (lf 12013838499) (lf 12013838499)) (lf 139101174472861) (lf 6778806307) (lf 3514795)) (node (node (lf 10920688686960707141640) (lf 138553766936676) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 97926090784102505085681668) (lf 16712016073) (lf 3277119)))) (node (node (node (node (lf 1409359877) (lf 3342667) (lf 1409359877) (lf 1409359877)) (lf 10994736874783114616866) (lf 5436416071) (lf 1941613)) (node (node (lf 5436219409) (lf 11543085063) (lf 5436219409) (lf 5436219409)) (lf 35737416622125) (lf 8265082710607389065360) (lf 974899)) (node (node (lf 103914654638229) (lf 98967589650476) (lf 103914654638229) (lf 103914654638229)) (lf 12416622761) (lf 121510733455517) (lf 14093884496544365527102)) (node (node (lf 55528894275589) (lf 15435874371) (lf 55528894275589) (lf 55528894275589)) (lf 12953575611) (lf 130307497681061) (lf 3408153))) (node (node (node (lf 11074183301) (lf 3277151) (lf 11074183301) (lf 11074183301)) (lf 59926672416811) (lf 12175328519692063703106) (lf 16980484325)) (node (node (lf 15944596496403) (lf 12080021528) (lf 15944596496403) (lf 15944596496403)) (lf 11879686313) (lf 120960574963908) (lf 141303956185273)) (node (node (lf 18144022470681) (lf 105565196386356) (lf 18144022470681) (lf 18144022470681)) (lf 94905178124557991190806554) (lf 9298154428528259072156) (lf 141304358969569)) (node (node (lf 125905692565637) (lf 139651399532616) (lf 125905692565637) (lf 125905692565637)) (lf 1441187619047604256) (lf 131407277777095) (lf 3227943))) (node (node (node (lf 92918464454789) (lf 3457387) (lf 92918464454789) (lf 92918464454789)) (lf 103915728511117) (lf 7315628109) (lf 16040943847)) (node (node (lf 98966516703364) (lf 94568469331996) (lf 98966516703364) (lf 98966516703364)) (lf 12550840499) (lf 6241869851) (lf 16980598971)) (node (node (lf 123708011454621) (lf 109963645616186) (lf 123708011454621) (lf 123708011454621)) (lf 139101174472891) (lf 123710025212113) (lf 3187075)) (node (node (lf 15503532199) (lf 125358553464916) (lf 15503532199) (lf 15503532199)) (lf 680003) (lf 16712016103) (lf 3309873))) (node (node (node (lf 95118293082253) (lf 3219847) (lf 95118293082253) (lf 95118293082253)) (lf 4228243495) (lf 909391) (lf 17248919785)) (node (node (lf 1286173) (lf 94569274638376) (lf 1286173) (lf 1286173)) (lf 101716973625493) (lf 68725718605909) (lf 139105067180221)) (node (node (lf 12013887651) (lf 123158187999296) (lf 12013887651) (lf 12013887651)) (lf 139100905906333) (lf 15772459235) (lf 3211529)) (node (node (lf 92919941079177) (lf 139653412798566) (lf 92919941079177) (lf 92919941079177)) (lf 112713432342661) (lf 9150634525732254580904) (lf 3440961)))) (node (node (node (node (lf 2483134469) (lf 3277139) (lf 2483134469) (lf 2483134469)) (lf 129204361732267) (lf 128106595147913) (lf 68726792429645)) (node (node (lf 11879456905) (lf 13422362631) (lf 11879456905) (lf 11879456905)) (lf 35737416605713) (lf 12470404363979179180050) (lf 811091)) (node (node (lf 8117288054694580748428) (lf 13087637548) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 16711622825) (lf 123709890928797) (lf 141304358887615)) (node (node (lf 125905424130211) (lf 16912449603) (lf 125905424130211) (lf 125905424130211)) (lf 17114341567) (lf 1062977070778040516) (lf 3195163))) (node (node (node (lf 319495) (lf 3490145) (lf 319495) (lf 319495)) (lf 11068262641749675245580) (lf 1925325) (lf 16980484269)) (node (node (lf 15944596496389) (lf 1597464) (lf 15944596496389) (lf 15944596496389)) (lf 106114751733905) (lf 120960574849172) (lf 16712007864)) (node (node (lf 18143888220177) (lf 12080242740) (lf 18143888220177) (lf 18143888220177)) (lf 138001394393259) (lf 69825498701855) (lf 141304358772929)) (node (node (lf 8412490009117514285188) (lf 15034081376) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 141300197744829) (lf 1071984270166769830) (lf 3424553))) (node (node (node (lf 92368641532036) (lf 3162479) (lf 92368641532036) (lf 92368641532036)) (lf 8707655931444491223180) (lf 15906513101) (lf 16040911023)) (node (node (lf 1261025489527668744) (lf 10469531676) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 12550824099) (lf 14967087323) (lf 16846250171)) (node (node (lf 123158188531868) (lf 123157785346106) (lf 123158188531868) (lf 123158188531868)) (lf 103916399599773) (lf 1013431976714698912) (lf 3260675)) (node (node (lf 15503581351) (lf 139652204838996) (lf 15503581351) (lf 15503581351)) (lf 1728707) (lf 136904835915945) (lf 3424565))) (node (node (node (lf 112711552966797) (lf 3441021) (lf 112711552966797) (lf 112711552966797)) (lf 11879702695) (lf 1958095) (lf 17248919729)) (node (node (lf 10477894764999764770828) (lf 11274838056) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 828761849185206420) (lf 53332555767837) (lf 139104127525053)) (node (node (lf 29139809902627) (lf 138551351017536) (lf 29139809902627) (lf 29139809902627)) (lf 9298023808194401632412) (lf 15772442787) (lf 3195149)) (node (lf 97318121808009) (lf 125908377247941) (lf 7315742763) (lf 3547567))))))
set_option maxRecDepth 524288 in
private def p2462517 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a943ce8bbd13d21b4c50a8aeb0d5212dc5d88401178b045c06b4bc38da21b4c4d289d315d62ddc4ef8a150d522efa3cec6d113a61b4c4d28b7713be285457586a917862efc55247738ee61e725e1c6d1177a27a45bb89df13f61aa453882f50d792f0618f86bc8f0f1e1c0434bbf88c612da5dec6d111a62ddc4ef89a513a62bac5dc83f31777132c4db4bb98da226944e98b7713be1b4c50a8bb78d5212da5dac45b0d1d2ece06982fc97631aa42b3845b096d2ebe2ee86b8975b01fc131476d8eda1f025d5c1c706252ea61928ba78bea1afa5d2c3171747075c1894b8d86e6069c5c64ba18e8a1aea5cfc31505f52e7601b80d89737288c0fa47bf90e61efa5ccc1b506012e5e2e785a0972b1d0451c4b938e8627a25c8c3b71447288c3df4811902210da5c7c14107652e3618b82fa971715ac2c44b898e8a2e1e19186bc970b010c0fa4b778da227ec5bb874313d2131c4694b778da227ec35c8b77170717bc4db4b81898e27a25bfc6d113f62df63a08a7496f717a435c4b79863e24525bbc4c911a52dd635385ed0b412dce2f9868e96e319243844b6f83a20c4a417c3ff0b49204e4178761886e1d844094b6d80fe09925b5c6a916612da6142817304652106420879a94231a9c2bb8a110e012d9e1fe85a28ed31f7c3f087690eda21fc42486ed0d32162a5b2c2cb149d2d8e5a181b1041216842d18463005e101a5b0c5750822174c2de4ae595ca1ba25afc5c30b1216442b58193031a24b42ef88f696bb162c34c86e896b70d1c1a286e101e52ba6574870308c22baa5acc5e30e9e1aea5abc14d14de1ba25aac51d097d2d4e06382ec838b0b6c1cb8348837b06f400581c496a313940794b4f86a20b5c17d4b4d810e0e543c588630fdd2d2e0d882089693028c0474b4787fe12da5a2c57507f2174c2d14b43836210142d14b418a86157259fc62d0d092cf62a184a509852cee09a83b29673128c25b4887910e22243ed42af855e023a59bc62b166b15dc2cf4b33873e16e4353872495931b445644b3187e612da597c2c50562023a596c493011d2cae0518283011d20361f8880d10ea20023abc757101a10da594c56b0b152c9e36386e8964b0b2c1758b2394761ba2590c87310fd2ba638487050c5a18f4574471989d6152a38bc7190d221c5a58fc6cf065d2c7634b869d0e292c6e34c869d1633163458bca1b05c92c564a5818d13d92096439882496271a743754b11811e1eb610e87ac961f0fe42cf4b0d893613dc2584b0b8af21682584c80f086d2c1e1ac83488f5b0e8c1a3476f8ede1eb2582c72d0e092c0e3688726960318dc4bc4aff8e622bf62a3872695f708841a64af98a562bde25084b887330e640474af586c61c12579c23f048a17fc10c4af18bde1ae2577c6ad09712bb6241856695d71b4c574c6d508952b9e26c84d70aa92b9638a8a6b10f12b8e1d0808e95c31cb435c4adf8442097256eca9d07712b6e2ba859e959b068456647a990fa1ea256cc3b915af2a741764ad5856e18fc3474ad382b6159a568c2b704192b3e23184610e012b361b982fa95971b443804ac98cba1c92563c6dd069d2b1636386210dd12b0e36686ea955f091455786e8958321a44404abf87f2168a55ec39f0e492aee1748ab99436163255bc84111052ad6140808e95671db43f04ab188f211ec21547af8ee61eba557c8810f9f21a43e742ad855a023a422c87d10892ab60ce82fa95570b6417d4aa98c7e1c0a553c4a309712a9638187090da62852551c503020d1e7e43b879e8f9721f43e54aa186d20bf254fc2b70582246a171c3af05c62a7650187f48f8b21dc3e2498d931a004254dc48f08552a664dd808e952f123c2b34a958f9a211e439884692ab25540084a93926e25343a2894a95230b043464a8f8ba21ae2361c5eb0d852a3625286b295170b5417d4a8985aa0c02543c57f0d652a1604384370f0e2a0e43b880e9503112429a4a7f86321af253ec7fd077129ee2508a7987c612ea53bc51f097129d62f186b894e714ac3824a718a3a12e2537ca2f077120fe420883e94db1fd41dc4a6b9112221a534c6d70d65299e25086b294cb14ac3834a6389461aca530c2e70fcb1dcc3f24a5f8942130a3eec7dd10fa1e5a52ec6170dd121ae35286eb10d6222443c4a5b8a121baa52cc17d0419295e43586a48eeb021c02a878510ea1dd252ac0d30601294e03b82648f1f202c3b3c0870ece1e3a528c077011d293e0c382e4949b01dc0544a4b83260b92524c153011d291e0ac808e9487178c5214a458c7606d42d04a438c761682520c18d05c928fe16586ed147b0b9c51dca0910fd209e3b78826947317c45144a3785960b9a51ac26504c205b41194a31829a28c2519ca2f076528c61d986eb145f1fd443dc87d10f528b624a856294570c6435d4a29864a1aea426c8891099289e0b88580944b17c435d4a2390e61fda510c107020201a407280e3143f0024043875910ee1e1a50ec107020201bc07287810ebb00243adc75d0eb5286e3f08a1990d2212250bc2cb05c91ff63b987fc942b1454293844a94270e7c1d28378904721f44114a118a2214842254a0f801210dc3ad88711021283628e870094170da43814a098ed21f7a503c6cd0dd1281624a82c30d19280e43e87dc8fab1e1443a87d4940305540474447888e00424ffc3f9096d) (ReplayFast.packedGroup 6 0x346334c79801e00344284c77801e003442b4c75819e2162639c8b518c61fd45018a4e98e3031c173486590ca1502637c2d903420bea636c00918d71f2410b4c698e0a1c2436986d50c920032633c00f1039319614d83b106621e4c3fa4c6385360ec2630c7050e121b4c36a8649165130ee007885e92ab003c4aa482b801e20aa5ffc4c713592fd638287090da61b543248bcb801e2632594c00f10b12c963a2874312ed287e1088a1e962306245944b098e822b1e2eb86b8934b06240fa49a18a06051c080499d920a23fc50f49998d5212e24cac4950e76159a4c8c35f14a526261108c3b001d261637084ee92db15dc359493b85b60e94563491f85be1112480c3f30906146c23648e181de1b845e54201859a0b3c3ae41fd83fa080418948bf8d5a12ea444c057015121f62b78a5690ef1394370844510eb0b7c1a648718d5212ea437c6b1097921b646a818d11d91ed64dd8221044a00344c64081806a02020ccc7550eba1ed4408861f033121a64b98225001a088442b465586be2c42225c6cd1649104e36a865487ab11ec209404188e60f54020400f801e112a006c00d089500464c8801090c72684008485f917e004242cc99d0021215e4b6801090a324ec008483993320042415c8e1002120a64ca801090432694008481f9202004240ec91f002120564c280108fe326240084445888a00421eec3dd00210f7e1ef8010887710ec00843db87b600421f0c3e100211d963f887648fb31fc43ec47bb8fe21eea3d2c7f10f491e0e3f887828ef71fc43bd4437907210da043c839010d002641c80088ebf218c3af449f90e2127a404c87110511ede43887b6900b21c440447ff90ee2c223acc8770eb11fa643b88588eff21dc3bf477190ea1dc23e9c87510bd1f4643a880480531ffc01447c38ffe1f0a3d9c7ff0fa11e3643e878c8f2721f43f4460390d2180a04cc86901311d8e43487628f2321a442844dd9112137213ec88904f905a644481688167222405946a590de1a923c6c86d0d49180e42b860289bb20ac26e449f903a127a3c4c821093d1e1640f849e886f205421b427d8fa609f20b4c7b302d102ce3c980b281331e4404c40878f1a021a3b8c785010d1dae3c4808680531dc401447638ed600a2004c76300111d7e3af80088ecb1d940044be797ee2ffa5b1c00d16c52c4616d8b10901f11dc4074ae987b62ba23bac03d0ee92ec628d8bb094230f845084bcb872e2fd23d6c5f317cd19562518bca8ca70b6c3d641cf807e073a0e6c03f0399127e1eb849e890311dc32a447188e212021f8c3d307e1150623b8652881f11d42a043ef87a60fba02ac03d00a90106020840e97db11fc5f64c59874a3162595c47f16552b3616c8acc880f0f6c203449788f2125a2a5c47d0a9510261ed8408944f0f84513458187c21602334c47f0cd1104e1ee841297d70a245f54b5182262d4238cc47d0e31317e1cf873d079d31762a3856098b710442dc434b8696021a60fc509183d316636e872a98af0b3c166818b0eb931560638a3698a713ac07a4a838a8210dc54188328eb31d640044c5180ae080a627c7e910fa222a626c22304b9312e50c859098930cc43ed87e791121f9a55ac0a31569311e2bc817a988b1a9c2dd4c438a8e123c2ae4c4192f2063447e4c3f8dc20d2252bc88914ad30f6110834698771b7c1a3475b81d600243ad87a0901f10dc329880f10ee218261cc4e309be1c9a61bc6eb186b28ec1764c338d560c4a618c5470e5530be330868a985b1cec57e4c2985b60d7c6144c2b85b630a636f8225068d309e32c8724984b22cc0c688ca98471174233868a854f0a9c15a808e85570af4155808e984318ec2d34c1f81962fca60ec6c70dd5203640684368f171d5c400434b90c61e2a1a2c34b0d560d12526c2bb02a6293260dc18d1255306627184e5069129362498a4c981b19043454bff97fe3032205c3db0815305e2ec865d0d1914de07b8536982b1964317868a982710442614c1188fe11ec2df4c0f83aa0c4a3efc6c70fbd3036346868f08ce18142254c0b8c9a1c4a604c4e109be130a603c46108ba108a602c39d011d300e5e3876905c930060c9818712192ffe1ed83dd08452ff643f86ea97f70afc1564bf9874e023a5f7cbef0b1d2fde23f84790d192fd616d8355069114e62f2859e8a6714e421e85329697016c5a54bf38fbe0b9a5efc57517bd2fc636e8afc96431a3c34282c5056211fc04747df8fbe2c843754bef87c610b25f6c5750aee19a25f5c60f04592fa6110817a97cf0b0c5f2c05d04152f8e16582ea97c31b1c38a475590ea1d54004480390e2200a3bcc8710ef12f7e32e85b897bb15f43594bdb813a00ac02f4bd9864a0c0a5ebc6cd17ab140c3754817902e10da5e9c4a109752f4617387dd8fba037a5e7c2d706b20c025e6c5ef0d7d2f2e28a84ee979312ec358830095d7185c3108aea978f1a7435086ed178721242c54bbd86b60bea5c5c5ef0d812ace1f38b8a8f832acc3e04bb98ea21af2560c1c90b610ae615c82a9011d1f563ea8086956f1b9c424cac1109121ce1b282fa8f372adc3cd479990e61e62552c6d1154a27ea575c26512652a963688b7713be26944e98aeb17720fcc4db879d0e8627a450ac4cb11a51e7636889d30da626945bb89df142a1aa425c86d1134a274c5bb89df1786)) (q (ReplayFast.packedGroup 6 0xf426c6c6211959362e2bc8a449b131d3454b47a5865e0cc42ff80eb0f4a205a62ec73718b92ee618e8bb89b0f2ee44944d8586320b5417f4d4386e2350a6c1c2d910b104de07181370201350e18c82d515160bf401b8d42946313f45184d8194de1baa6bfc753152d35f60358a849af719343424d4d937a35326bcc411135935de14d8b569abb352c6ae4d75889e20426b9c56d195935c629d8be09adf00dc2234129871204a41d94d6d819e26323c6c2d3093a1e3213cc27904de07c26b5c6cd14b504a609483309ad309bc4074d67839e07ca6b2c6590db21c8a6b1c8110ade1d726b0c89311be2a126afc29b196135766ad8a8502760e3c1d94d5b85320e341d84d598f8a1e1a6abc5d91aab15f40ee85ba90e706d44394a5394a60f1a6a9c12700fa217a6a8c2a1150934ae695832e854b1f5c152485b8c4e10dc42d4d4f866a0cbc09780ea9a9b22944c78a849a970a840a483b89a93278439d89f09027204c2864d4791d6033c0084d1b8ade346a6a2c21b0521350e0d088569a83248c44b891d1509294e5298c049a7f0c5459783d09a7b04ec1d94d3b82921daa69cc57907c134de2bc85a49a6b011c0c781f49a670fac3144d3182c61d72697c07f08d934b616a8315073e0c4a695c2d30eb934a64e7800f001a218a693c14d07652f2e4dd8bca98771b5436988c5001a30ea692c6370e01347e31b8d1e853b0a740fa4d238c7a31da690c4890ac5347e4e1863d001e00344144d1d8402204268dc1810b152e7e16a8b9e9a330b34167818b0eba32d268bc0f701b130ee46286d30daa30ea68ac1470765344e067885e9a230e2c6314d0f80fa2082686c2d5062a0bf23fdc8410ff60eca43ec3df07c21aca1f8c8170eae1d9440082d110fa0fc2685c13b07120eca684c299070e0ec2419c7490e5e2602096c833081d04ae095812d0e2933ee23b84750e210f5e1eb83d914ad33a6367853f19d1047e08f891319f6244267fc90719fd341e06781b3060534160638cd69a071d0435e4cfb91f624244598d0319f629fc47c4d038e863406263890a99f7242445980c719ee23f467d8af119f933fe006800f103d33f6264890299f71d0c396890b198e245267bc7451929047e08f89dd11a2259c4fc8cf7129a0c645e68cf299f31d3c35e4cf799ee25fc67980c715e21cd43a689fd198e279a67bc31d0e9e13245c589b499eb0c6464f4cf3899226d2678c4c713cd33863db81ce823f047c6704cef93b633b626388ce99d706dc0d1885899d30e4c38a4ce1919e276c6708ce88a730fd429c4ce9899226cc2638a9713c9339e4e587090e0a18b431e86d5165133961f1846c99c715243914ce1919e276c3a38c7a99bf13244d94cdd8e6231ee26389e497eb27cc2ba85a1176b06e40d28858823f2ed44ae88c71996250c1658741023e25d46678c7b063a170c493818716b217bc2eb89d71356276417280530ad61f6c3f087e70eda28640fa858b0526185c11b83cf0e020e14362832e823f25744a182cb118e047c4eb8bf5031a336e54e82e497eb26ec5fa89270536318c1dc8385071605343ce89df13aa1c04393862d0c7a15145e5c00d17952fd64dd8bf50c7e0ddc38088e90f3a31961c58b8e823f0eac4ae8943059626ec2f186370e121c0435386c50da61b543ce85a10b3e0e2c01d8cdb124e0de40dd8c65001e038406d8465023d336e01d81a3131933661ba870499971d0453f4ca9899626aa5dacbb519521d0466586b9192a33362f78ccc99ab280c1764cd190061e02667c31d0d7531de4b98c76999b13244b74ccb8e82332c6678ccd053617bc2648920999b031c2f18c1b16a6280c3fa87e10eda170c66681f507620534029838519a20e2c2f7895699a3306c5a987e10eda170c0fa805316ee17bc60d8b530fc21db44db8afd19a1333e0638cd50c7e1c043ce8cd70bde333a66bca370716330a66ac1410c7e1c241bb85ef19a71324471482b801a20aa60dc1871835334649489e1135a061c02985cb03e9333e2648956999b2b744b0818d15b1332e3a086b899931f040fa4add95ba28da663c38b198b28dc0a68cc3953a0eca660c8050402010417485ab0f221f8265fc18715b132d61c6838f0ed532a65da874114fe24d46548cb4997b15ac2e3858a99531ae42e185ef0bc624f44a380531952245c31f87010da61b542628c79128a32ee244856699530a6c0c48b9b195132e650c858c996f212c2c64cb5992a24da659ca7f126932c60a683b8995f190c3188c79928231e2656c1890b1532ae264893c99530ee41d8814d070a0e2c4a2894f16ee2bf2653c14d028223aa652c54b0985328e0dc8856994315d42e885a0993f17a435f4c9d898e251264dc30b0b793266646830b16c1325e18c86be95170c645454c9387c616325dac8b919261d045da88bb192b0c7435e4bb58e822ed44658c25142e1f8450c8b090d7223342e185ef0ad62304639c3e70b192ed616586370bc62dec38487010d4e1e742d0859f071600ec639840704aa2ed2649c741192329fc45b4c8f8ba21afa646c5dd0d7d322e2b585b0991305c43594955801a2552643c36d18d318fc3844b29801a2ca2630c9cb18d23182642c53d0a7e2a12641c12700fa21622b9c2130ae605a2640c04703e531fe14e8067048931f658489e298f726ec1b68bf598d22fd2633c9250c7a) (ReplayFast.packedGroup 6 0x1b6c3934e87805e102a661ccc305d93a1616e83dc9d0713244ea4e81840a027c1044e7f81e60d3273ec0cb0182231a73dc6c717a939e62ba81b1033e0f742de4b0785ae2c1a473ca0310f60b9434e86ec9057239c4154e778bbe1afa73ac4a10a3a36b2739c9cb0c62190c5944e71939618f43168b289cdf1b5c3708d2885170a1c145817a951b1b6c5464e6d834a2aaa735c00d01ad31363178c4c9cd31cf41cf83c89ccf0dc452a4e65831a0b3c05c82e89cc71b2430c86e89ac715b46b14e6197862b124b0c4fb12c138fe0c9862105ca1a743744ac995922cbc71f47558eaa20041f74e5f8b1a162c22983ee9cbb147455cc4b9096e02d41f18ab905d91ede3db876a9cb7151c2614e5984de09ac2d64e578e5e2b2272ac185032e08043ac80bb81760b9a729c2e50d421632728c1850eb9393e2e78ada9c9b06342c84e4b8a5a18f43834e498cba38ea723c6570af6316a722c2c106420812721c6570af616ea720c2b716d9305e247868c965b2cb460b4e3f982e124c5714bdf8b9e2f7a71ec67912c938ee2a3873b0e4538e6364861d0dd138de39b8bc09c6b04d41e74e3390922c9a718c08900c138be0c282e49c5b13cc28087fe9c3f0b9c70f86ea9c570c8c39c4e298e9a123c211842b005e017c04e809f1b12159426f8be69c4f137c2a54e258e9a1ae2710c0d314ed385627b8a849c23037c05b875c9be702d406f4de390f61ef251cc735147132ce2f586be92c713cc4b0c6cb0dd5255e37586e908ae13cc40848db854237ca33cc6791966236c47d831f1c21236e33c8af112ae22e44b186791bc6257457889571172014c70a89510d72178c4b0818d0942388471180b5018229dc46d4e238fba0bb2710c135028232ec46d851f14ee12dc06884089c3f02d470ec4f10971386e17682e51c3303141004e178f0e1dac3ac820101720b9a70ac679192937ee0a98c051bf5373e18f8dce9bc719e46f186b89c270c2457e4e118cf21af258dc18d0b222c6c6cb4e0f831a0bb2706c0b505d938261c6838f1509380e5358be098af1f941724969805600dc104471f8e3e0a3c1d44967887a10fc2be86e30d6525661738c5705d9254e25089fe8cf322e433c874d12be132c5e689568cf319e439a8968926b0b9c44dc0b5097119e633c8967063a254445c8319126a0c7c47d86b71136254c4ac86c71c12258409586e90dd6185c70684c70996380c4ae8b0f12ad38363a6895e825721e44428a6b0ffa1f946a58d5b1c1a062c0bf8e0f05ce1a5c100876b196a04ac1d94e0f817203743ae8e0a9c1b0bb417280c501ba0804705ccb50765382644d895312b2063470488850ffa1f9417682e5018a037410083b31a9632d2704c18d0cf2259c363889b12a6256437486eb0c32187c278874d12be131c279895d1aba128425c87f5016a3352703cd8502fa162c702c8490ddd380e2bc86ad09e213f44ae84b91bba0f82700c3e30b1137fe1b28b9e9bfb15ac6cc4b2b8d0a2cac3474dfb85720f226fcc6a70b41312e6258d269bbf377c2cf4df78ee21df40364df587d208026f9c14f077137c60be8a8a9bdf128425b4ded8af61aca33cc7410cf137ae28a84b89bd30f5465242838d1e1a1414186688cf319e44af88b909962bc44ab4cbd831a32f26efc03b080d373e2ef86ba8beb17d435c4c4b953a0b9a5afc6d50a2a1c125aac5c30d712c4606082ec92c7132c4af42ad92c6301415683c892c7054c15f83d092331b4c38146798e861af418e87430d721d0c35e8ddf0cf2373c2e885e907aa2cf233ccddf0c7e19e44ae89611bbe185c48c896310961f945aa8de892c724642e18b5f07ce255c2fa85dd11f62c444b14b5f9232170c2c88b5f031224d419288fa96ab22e40638a7d83260bb233cc31f11721d0c28e8ddf14fa1c1418c867894fb256c35486d50da612dc23189548cf323ec4b08935031a14742e18ddf0c2e256c33c86490c6a0ddc4aa88db0946030425b82ed07c6312c3f0467992c224d40c6851d0b86377c4a8874312320de414d8a7d0cf2159a53ecddf0c2e254409a811716aa0f8c2c88a7d1095377e3a1895b1bbe37ac4ae851d0e021aa436a86d3133212dc35e895505ea10045e28bb09bd7378c6f34de9863224d26f1c5ef1bc6255a6f3c7430d71379652b87da9bc7132445c4de1825e2d326efc95b0e061c2436a86d30a4225526eec405006e169a39cc7390d79376e29d8a5e9bb300e41f04ae98c6e1c0c57486a70b3d375e39687249bab1fdc1d74dd38e5a1af26e8c1a3036e111a6e7c95b0c62190c4aa4b9b97360ee26e6c31705fd372e35884b89b931e746924dc78da61aca6e2c40507b5007600e806e9b8704f41d94dc1945e1ba26dfc7370d7936f6242846c9b770a146dd4c3d85be30f26ddc17304590abe16182ae9b731d3435c85d70bde0f526dbc1a705ae0d6417d4db58202041c0978db380de1dfc3c34db194fe2532679c5ef19e51e3e2d685ab03961e3c0204daf891e10b26d6c4b7097236ae01c84089977146c65d487190e211844cc4d738c3635ca6d4c22902f5369e30686090d15369616e83da9b4719842a38a470ac9303615e848d181936861fc88bf0b45367e2a38a5e9b3b1b7c39d83a5184d29be53786ee9b3719943924d999b1a18846cbca1911021ba26caca3b05c9364e62a8d9194762b0a6c7c2bb06ca))) (q (q (ReplayFast.packedGroup 6 0x1c127afc92f0e6e24ca7aec8af0e6e22927adc9fb0e7627927acc73513e13d5e501887b1eab2c4c1734f5385ae0bf2540c43f15013d461dc83b305da0b941508cb5019303241004afb86be03bc370891f15f53d3e05a8af69b2713f46c94f4d880a21ba22fc68d08be1a1a7a5c1b51ccd3d260c882009e8f08a443a4f4585963b2a557c62103122aba7a1c62d0e113d0603e82649e7f1c5413d8710984f1b646134f3b8c42064c79d48758dbe21d279ec62b0b413cee3668be314761bb279cc6e101de0d2279bc62d0e05380e6938e030fe53cd646589c11326229c4f7890d1e6704ac3754f3185b6128452f8ca50e321b8453184df069e05e46b04f2f9d4a2bc23dac047018a037a087c98b1372228c0c6810f1e4a1ed43fa838d071e352c3b58f2b110a25763f28e1a821f06340a6898b1372228c34e86c50d9a1b2436582e512ba1f8c504876f0fee21fc6588d4b05260a6414d8927021e2a14796c61f0a021bba087c385025e0b6c79688e906be30a41a3834901de2f2c087864116d9043e110810f13193cb62818e7d0201043e10e8a99044a043c5e547b593be06341c2898b137626e44518f250fea32c46a5829305320a6c4938f2d141221fc73186e90dd6185c30f850309e623a4542838912ba0b6c36e835f069219541a380ef132208843da810f13193cb64ef818d070a26ec1768a1705ca39f44ae82c911d21b741af83490caa0d1c07782210f6a26343208b6d021f12340874f2b8d8e398c59386eb1e53187c2798a849e4f05c40ee85bd082232a2792ca0310f60bb41728e191dad3c8e189817b050e0ea2761c87d088e11143714db1831605fc3ae4da78c7218ac6944be985be15f40cd8be8934b12e47618ec0917f172c4d246739b621ae42f189ef0bae27d42b585f1122617bc1ea89b50b86063446884c913ba1af42508a5f117e0c243398da7143216341f184b70aae137c22e8ca51a521b643924da789423c8c05a84b90aae2bbe26589e6917f1ae42f889130bc627bc0c685d713ea17bc1ea89b50b862344264805306120c1c4ee84a114be22fc57787e11e46285c05a8e3d10e239ba577c4e9031a15ac3b68a1903ea32f42c682930c2e0f8c3458da7096e1c84694851b0a9522fe4f788d10992277452f84a100a6063417089f50ad61acc45f8f230eda28640fa8cbd0b1a0a4c30b83e30d1612ec25b860b09be1604694800b0a52035a45fca5f094202d406088bf15de23cc23084df0a3e34a4652860b0e493c8e3f082ec970b171c2b5818d0eda286465e858d0c2e0f8c347842d05262e12790c6410c5e34a278fc0ef02493c76112862f0cae18524c2c0ef13093c6e356859e9e3322fc2cf4f178f3a14543804eff8e763bfa6d1c47f1b4529c62508a709b5315fc6d44efb8dba1b6436d895487e30f4c1f84ed586363bea6d1c7531b4538161e98ed49bf717147024dd986d637ea642c475190935863568dd8855b0c6c156475587a61d52564c72f15912d8e4728d60933b22544ce498985be26225a5cb4b16c50cde16883369e2b0c7c35f4e798baa39e2720c6411c8138a62f78e288ae70b442b94ef3856a3bca559c5c515653a367468ab09d6317b47584e77863e39da5cbc575172d3c4e3a68af09b530b7c6d445398c7214e2633c63f18cd3a4e3a68e929c8f17647234e4f8c6e393a6b6c0d31ad9321e3a48c8692ab256c4aa4b2993962ca2737c6df1cdd02062328080866f1b3410983369a1f0d7c68781269e07274c0068f0283c305cc0f04f118e822aa23e0c7c105c9322e0e38c8a9e1f06b417f4f0d87f212ea785c6350e051b062f8874d0d813c2651d86ee9e0f143c28d800e9e0b0fa40cb858c9e07274c00788209e030c7c5d34eff8cba12541ea85650aba028c5f34efd8942276a123c56b0b8a162a087c073007600b41268247049e0d24054846d021e03ca529c36b14a53bee4e585ed011e3be615f8e8a9def015c42c4c51857e314277ac0d110b13bc61cb8ef09de706a46284ef185b60c4a777cebd040a066c42c4b4b8bda2d2a776c5151dd7128c4ff4ee98bda167a59ac3f90bda2cd25d5c2db17553b9e052846c9dcb1d1435e42099d0201841044ee385b607541d183129bb312dc6ec84b89dc30dbc29687089dbf0afc76ec05704193b6e52f8ca5087a137c6d64c8b8b8a322a76cc1ad002131ce2e2856b18e53b5e73189569dab0f941f48a0e9da71a3c747868c9da31b741d287249d5b0d6c7564ecf805e080a766c4d706613b2e0c982ea9d931a443744ec781aa217a702c4fd1c0a2aca762cec50d620bfa762c19d035a0f7a75ccb43080a3ae42bb8ec38a52145c0064ead9d5a1ba2760c4bb097211842044ebf83aa0e9c1894ebd840a00b41054ebb8c161aca5b7c2dd16dd3ae65a180d10d5a12f275bc60f069d1c7e0eb85bb0e3e0c4a75ac74117813ace35a838d0ca21c4a758c05b03620832757c4630d1d3ab63668678955b0b645564bd9819e2f626dac7af1b692f660d68bd89d571d044f34ea98a0622c2753c46308153a963a089dc9d470d9c6864ea18e9e1d044bf4e9f8e9e1cd44c04e9d8e9e25ea74dc9750e8a277274ccb2513cd3a5e1cb83c89d2b1cb435d444f889e163a749c74f12ed3a4623f847d0e453a3e30286689d1b10e423c847b1d0e108a745c05d041925961ae836912ca0e2c4be4e898a8a) (ReplayFast.packedGroup 6 0x1a5c2e8857511420b944dd8a0905361fdc43f8e8d1a4e2c9c60e8e3d070a185c27885031942167c01d89d301b62c3c25a892111c62624536c3dd1e61274e57b8f271319273e57b89d8939702d457b8f889143061c0be8b970c2e18ec5938923123a225c4508884938718ec5cb49bf9d4a2aa449349bb8d2e336c1dc49a993e626cc5b089ec930f276c478852b13f125ce4ee88f30a52145c694482b8a561454293882a928327e449786d7120f18fc38348c58d26397a450c7e50ffa1a5c69382e51a96356c1c7818b02fe385a3dbc57d0d5a104452f8ca509be358223fc5f113e511f605c80c50ec9032606482ec839f1edc0e7447b9b62080405e82e688f313c460e446f834a06e41ef408b918a2fdc4e58c67120e25046088973139611ec3a689bf029a022c23c847f17ee1adc34482930e6a274c3a089cf0d8e2a544e18987114211bc0c68f2514d911ee045847908fe1a144e585ef135211ec23e8a5f099226ea608cbf7063a272a5fbcbf70d7a272a5fbc9cb17ee2f344d44bf793961d347a8494186322502558c5e3192d2a564e5847f08f2022c2f186850e9a26fc23d847d1f162a524e3c18705d9256e29283630e1124960b683008fe30f8c25f4443836a2f3a220c5fb0873103c388425983523d02116c03104c902360698ea28117272c6cb86170882110c11689c31a3e18ec6d385e3124a078c046808b182237ec4b982c705362fdc3a689bf16ae2312116cd97045a185c22184390b060964492864b0e821fc42e185d70bde26a453f89c70312250465e884b0fca1f0c5b28e3d12b60e5c4b9829b03ea014c462495b85b61b5c2208347069e0d8c07947f18b06110c21c864b0e82078c046808b08f211fc3468ccf058d09666cb81e30c2e11ec220847f0c7e3c8412c87f10e16256c4e385d70b7215a42be8f99156205f42c181e308f611e40e08b27005a00ec43f8427108e26a42e5858a9bf71d3c6674ab1951606cc1f0495b8c2e078c4ad89a90bde3c4c46289bf1562131c4dd4ab188f6022c23c842315620fec02f495b8fe21b1c23d847d152a11e423e8ab312b6211c4df887f0e9a1b9c278855c92b713f455b8ab28fe310e44e987351d223bec4ad89c70fe239b24adc9d30e6a3a44353847b08fe175c2dc47f1951606cc0d087f084b31104790861708f210e423f825912b6274c39a8e910d1a3bec2eb85ef138e26a46fd8f51937e132c4624dfb9bf639b650d89409bf7022c23c847d06e20d940ad856492b711ec23c847d08fe256c4df874d0d1a175c2f789c713522c9c43f88471bf5256e4c388a108de11042218439164e221443f87fd0fca211c7368bf70e9e25cc4ad8941031a285c71e835f1056051c7a8495b8882110c21c837106b220ac4ad81471d1b0e2c1d94e6d88f611f42eb85ef138e26a46fdcab31529365e4838c67939631662f88f1498231104221847d087211fc36686c718b2255254aca5f137519fe14f8a848b831f9450b424f962e162a116c441011a110c107824f0c7e319c68f822f045a36ec0b681790cfe241c30b85c1138e272c54a8f8f109630447bf897298231ecc0c4829b04812a561ab835d12e6250465e8a951bf519fe75a89ca849f110c21c89cf1f2a093c32589cb088602341168dbb02da3044107867f12820c640bb8e6d06720c4a33fc5e3124a25cc30b8d970cfe1cd44e98b27110a1ecc6fd8f93120d37ee14d81870481365e046808b17ee2f041634c119efe272a127cc11049e092c5fb8dfb1b2d316662c89d29bf711ec23e8a5e9b2f18ec4e189cf0c2e26ec4e5874d137e37ec746424f939e18ec128824f1f2a304430b8d969f2f0c8c17d4d9788fa11fc62c89d30d8e270c7cb890713962a2c4a08d9719793e5e2f889ca9823273c4e38f971386110c21c864b04a2092c127861708f611fc4e585d718222fdc2dc87350ad2075c7ccc9d30d8e11ec23c8907151625040c686e910fe211c2c5858f0b960f8c21189a89f2f110c31d85cf1b763042746ce8d13513e560468443046608bc0b6817302f2092c128863b1386256c30b85c1138e272c545894114363e544834a1b831a32f450d8a169f2b17c47c9c31f04093e460c68b1719793e3e65e8a8b1281170623d847f0b813e362968519001d3e2e26388c4945f0ec45178ac49ee30c945564afb86be08847b88f6f15f53e264eb80c711953e1e4ba88bb1f0b131c4bb4f6f855619041304e339c6632f257dc35f04423dc47b7800b15f618bc0074f8393d606344a44f818fc2282450c887f16b93dfe18e8ef09efb131c4684f7b813e017a7bcc93d1eef132c4a24f75818e233a5f4c1d317d13dce36b8a72905f068c323882e942b28544db428b89420a2a43ac63310e93dc60058afb00fe01dc00786df0ca929463248635001d21d6323800e8517002c57d82df05163dac007857f06831b7c3594113896e044c25d428b8442002c57d835f05be26241a081a30af20a2c43a83ff001e18cc528826290eb15e40d184b70b4a14a4319800e86832624110800b15f60d7c7608341096e14a40898875001d0d06110835f05be002c204846308c211945d6826102e22ad409183410d652626110800b15f60d7c4c4852900fe12dc2318f6f855609827b6ca1b05d93dae1f98529096d3da61fd80d109753d9e2cf8f6580760f6a7b1c0c102822b627b0c70308ce)) (q (ReplayFast.packedGroup 6 0x14744f284cb13952a6e49a86b513e604ac4be81ef0e92393c69283ff14c31b4c36a8b28938700dc42c45418d6a24d44f9857503de129c77e86910d2e0b6c35986d70dbe1b844fc8b29168e13c42948540926b04ac35a893512f615d42e886bf193610444e149d38b761014336859e938724d4095896f0d6a25ec2ba85d10d7e326c6dc89c2939f04d45e849c3899625da49ac6b517720c7464789e3193e132c4d8486799ee27d2228c4c712e907be0f7812b0d6a219c4bd845112e9226e2638e9288a3078c264896f08a23e12433c1ef02561ad44338e9d1929219e0f7874f0bae333a418c4c917fd07be4ed8c7b03de27e4095897d0e961ad44f981e30992189c4d948198da63c2a15cc08b05711f0604585cf0ac2159c2a18489165218ac32b8b2f0d0d189e20885d91c8e123c59e8819165210ac1fb846115da0a0604e805e83df04ac4be869718e2131c4f28691183e23c40ab8a0910fe307427884c91afe26ca095c6970502189c4e4899b115604ac4ed8c7114121fdc43f8b27183a185c22b84f71aba398c30e892f13da33ac35a89f313da173c2d384c9136626a41fe81dd07b504ae095862713ca0a04348869703de13c428f85418dd623c444280c114c107be25082810a82282443f81ef1839150634b893483df189c09589e509421ad44f98281164e115c2a0889b03dd15060218053136610442ec8a9a83df1a5c17387e31082037c50487f71a96356c3f0876d0fb629ac3f386270256129c0f183ab05c20ca435a89f31156272409d81410ece20c4433850d09a210d426984d70f822c542a08717070a0e2c1d68e3d175607ba3e0c4a10d221a5c2ba8def080a0ffc42c8b2905ba077435983130dbe0e141988e3c8c4f022c140812b0d6a1a5c4e9841500a61f0425389c3138a22a44f183d509422cf46cb85831b4e315c4e78def05ce2f4401c83ff07b628240a4813b1b4a15e400787f710fe1acc2fc86df1ab62c9c60e8e3d0ece115c688885d0c4d369e35a89c31152265c4e282810d2213c47994d978d6a128417086930d2e3e0c4f582e50b96282455c887f08f1270e2eb8e25138535e6349818d1a83128455c49c38f82274c140812b0d261a4434b84a1138627840c685cb05ca2ae463eca0909e22ff24e1c12b0d2e31f450482e5149e05f44e1892898fb15d414087c1025626f44c788a50fee21fc5938c1d0c2e13c422b8ca10b3e2bdc01b83ff18fa357430e89290346004263ec08b09a20f6c0ee8e43001d1f064e9812b1d0631f43e089d300a60a0434b818d0992172c1728f811372228c4c5870d1412185c30c861f0e9a175c14987f71aba1a1c34784d10cae12245e54c7d98fa274c26489d698fb35043e0c9d30d6a1f02633c5e31c49274e09586b518ce274c4f14c678256319c63e8d29135e35063a68a8e9a53177435f8cdb8616022c2088b3d0bba16fc2de860b0afa0f840068c9987ee120c2114c7d935a32644f04c67850204ac3858697031a0b9450487f710fe2c9c60e8e630c3e2a54452898f137a35e46ae84d109ee329425089d4952b1d345634451882238a2140c12b050227e45b089e68503114409586b505022c244f187430d722a542f189ea952b1ad45848c570256278c3a186b90b861a4c34b818d05d21f8450c858d07c637bc4ec84c91529315e05a80c7139d2fde26489ac850f29c473a803908c62b3c5d880d7022e1c22140c45102560eac0f186b50e160b844f289f317ee276c77e8a71096e00e4194885901ae0b742be81dd0d660c4c36986d50dae0ea45948f23050e0a0423183ff08ca06f41bb8260982329c401c841107e6216459e8b2905ba15f46e34bf78d6a27cc09589e503c62fdc26489b308222cf43a38e471ce217642478b2908561a3c1fb8f7a97ef1ad44f9812b13ca13244d9841110331764247842288a3114440c8b6393f22d863a6867290331484288851d0d6a20644f989db1652132472389b29033206454acb0913a73c4c4d8481996121f0626489d88e1b1a5c3e081f488a304ac35a89e518fa279a095c6b50e16153426584c70256272c2288f2f1355114609584c70996153435a870b13a613c4228881909421c3240cc4490a2a25ca386cb610a5627d454a89b488a3053434b80c108a20b9c3f18a0910821fdc1dc81ed01bd114634b80c118961c34265814d05d226ec3f1829b054221043b7883f020e1554228847110321dfc3da806e96c323bc4718a95882232924e9c70b0d6a153426584c70256272c0a684a113a626c458489b493a71ad438589ff096e12e41f183f3016a335c71e8e6f13a6104464683091e61274e17086930d2e3e0c4fa89eb05d21f8450c858f0c2e1d0438049cb93e63bf44ed89b308221edc52f8ca509d2137c4c4c6b3096e12e425ac0391b4904ae26384cb05c21a4425a89c9133622ac77e89db136604ac60e84f10a0213cc4ff8b1513da3c9473187f51ab912d604584c7099605342a686b50e1612d44c484f10a0213cc28189cb14121fdc43f8e8d0772352c6ad8d271c7a0a6c1c2838f13a6398c0878d4116c62bec536caf701a229b24e9c9eb13ae26bc2088f3093971a5c17282e7031a272a4c4c6e503c61a4434b86eb1e6a22140c68c56896b131c26586b50d2212d44e28997115227644d8812b1143128460e84f113fd12d604584c7099605342a6870b05c2) (ReplayFast.packedGroup 6 0x26dc0298bd097ab1a445ea4593825626046d386b90b2637a64ef8d7989923c4c4db45938b86147c2508def1cbe369435985931af227c26d3c12b13d2131c4ef8e911b4e37a471e8cc713e22dec5dd4e91825627a45d78bba970704ac3f889fd0d221a5c5c188f501820b9c504874d10fe2f544f44b8382561fc448a8b830e9a3a4274ec51f12a53a4609586b713fa26044f484c713be369c6f48e3d198e27c431d8bbb1a722c3a045c08b1f192bee0458afa9cf3022c7b749a581162692528c08b14a121d604588749cdb022c7834a538116294a145c08b05152d260458b489cd7022c7354e5d81163ae2156c08b055937660458dd8965b022c5964a4981162922564c08b15912ba60458ae8855f022c1574d3f811634fa006c08b00190a9e04582a6801f022c0074c058116301255ac08b15692fe60458bf895c7022c57142ab81160aaa597c08b165d28460458a10948f022c5234655811619521ccc08b0731023e045808e9403022c5004de981160b6c57d887c9b4f128472f8f690a2e37a2663c14d025627444d188af0d221a5c0c68a171e4a26ec3ed8a090fea0a6415087e710fe04a437486eb1cc63ca25c1c12b170626dc3a6812b099627a25c1c12b0d6e34a44f487b7098e277a3f8c12b122a1a5c58489f70e821ae43f889e9198e27c47c88617141a277c2648b82998f04ac3228b7b141a2f764db8a158992277a3f8c12b0bde2852323c6dd05be2f722eac6470ba917860688401097d17560db84030b4d0ace0458c19001a21f2143c7f10b1d08e624a856683df06a4103802f005612fa095c1ef0d6a27cc095891104721f044d984c903de1ad44f9812b1222075c1438da704721f042ea89ed0d2e276c77e85e1056625f466388850fca3b2c72e42b383de08e44ed8efd0bc21ad44f9812b1222075c14389f91b4e1f042ea89ed0a9a266c4e486910d2e0b9c3ed8a0905661f9c3fb887f1c7a319460e8b271cc60e2c22b8ecd1025369e0f7812b12221ad44f982390f8226cc26481ef050e27e40958911063625f411c88ab13362724348869713b63bf42f082e70fb6282415987e70fee21fc71e8e8d1a163074593838b0292115c1978331076217fc26b82691509178605a80c114ee23c2159c2db13f21ad44f98a0910fe307427884b71cbe2d2c4f68ac5125e2fa442c423983de279426381ef050e27e44f28da71c7a08e44be86b513e604ac48881d70bc2276c66388850fca0acc497869705ca292c0be8e6d13d90ace0eb82b30bb63bba736cb450ba9331e77e89db0d6a27cc0eb89f9183a13c466389ed158a39762ed82c11dde24ba663c9ff0ba908e60f788ab1336272409586910d2e0534663838b1d1a031405c87f30fea1f9c501887b065e0cc41728c1d164e05942ff823909ae06626d3c1ef0d6a27cc095891103ae178414389f913ca1a4434b82db1de20c4c4be8385098e349c4ed8efd0fea3266501887b1c3d17860f789e50d6a27cc09589110e16131c2f089da969715d41ff86b30e3f1b7c3708b288bc3279426589b30bc21eda143c28703de04ac48886b513e61c7c3e08cde8bab17545a547c183ae17842088b3d0b7a15ec2be8b291932216238fc28703de31ea143c6e503de1ad44f9812b1222075c38582e10d26276c77e87c1082a39b428e84b71cbe369c42c82dd0afa1acc36986d50dae2ca41ff89ed050e1d2c38f8f230b8605f472e4da783de276c7368dab0a3a1c2c35a86e50f82105477e89f30256244417086910d2e0c6c4be87471b4e0b9c71e87db07161f9c197820f1cf21aac6928cda9cf314743a38e5f096e075c28e8859050e15f473c817a9cdf0d8c7b94e6d83de27940f789db0e161ad437284cb0f81397e25b803909712fee0458bfa9b5702d40608af911e1369e16d86d70d6615d42bd8cdb1b2f1454680c5271651336e25b84b9159e36aa5a5c5751cf22d2c10441ef82561ad466d890f063e1b0435a8cdb13c607bc26389d884170284053820a99b704ac0f78e771212336c6948cfc99b704ac0f78e771a0224220f7c12b0d6a07bc487847f1e2907be38586b5025607bc73b85d71c4a1502608ca3b164d1506265890a83df30440f785410d7e3c5466d89029823243c78089b08a8307bc35f8f150f6e240a0f7c5df0bba240a095c1ef09e230442a0812b05c22c546474d7f9c8e17642088a5f180e137c59441ef8a8204ac4f681ef0d6a27cc2538efd1afe26cc2e582e1162a2a6a6bfce470822297c25c84b700720fcc6d28859165215f4675c4e90d653046095854113da0b8458a81ef094e3bf435a870b13f21f0460885cb1535304628e89ce8f8327e42538efd13e626cc4e5851d182212da095c54103de04ac3e08ceb1abb1d3c64a4ceb8d6a1c2c4bd8979031a175c71286bf0f6e25bc2e58bff09e2323e34b87df8fbe0b9262bc57b0dbe3c725ffc4a115371a4c34b8af7096e02d41f18aba8f6f1edc2088c9a926b132c4f047c182561ad43e08ea1192a2c244bf48678a3a0a1c25b47c190ce25ea2a0c7c109e2150471e8a9b0d6a24d44f981ef0d2e2b0c44287e5146e0b94060817d11e22d1428f8bab9366273e26589e48f8307bc25389351dfa1ad44f9812b12fa1a5c4ff89b300a62eac4f284b9016a1d4c4e787c0975724d40f784a71dfa27fc576c4cb13652a6e49a81ef094e1ad438589f91536)))) (q (q (q (ReplayFast.packedGroup 6 0x1dbc50c807b0b1a11b429488f10182050c551802100de33444624b338e7a104432e85d916653d0639e84a10bca27fc1cf8c391d3a3c7435386d90a722ca274ec2c509262f9a60ac3fb07b52b26250812b0b2627ec17087330da235bc4f68b15159227cc2e38a9b157a2f1629385150cb22ca2386c8590bc314a42f046758e0a3d8428a8b28858f1cc416342e99f020b92163c6d10a8e128428e8a711cbe1c145e28560823714744a9411985d21534790859305c204ac3488697058e27e43868c71099228244d9887f0a8e3d6c247855d0aca13c43768617165617944f68621125e046436e86d90db62ca415584691846148c330837d1469046671d8afd051e196433a83a502320df40ad809b1469046608d811914691c362c982c713f22444174854d1e420b8409586930d2e3d6c74e89ed162a0b943f08a09143221fc60a89b31e6a014c2e5865d0e1a162c71d82930c2e1b6436d8f410d153a764ed8e9d1e6a15d432e85cf0b76151c18887289d3b0fe424785e5085a128474e84bb1e6700ac06b4c1593b62444349848f1e66363449785470aba146c28782ab182a2ca2799c48f12221a4c34885c30b8e27cc79986170dda163c27883e3152e12fc5ed842c9e8312245944f3587aa3cbe77e8e5a858f164c48882e91e420b843688731058e27b458a8f2f13b613244d985470e46123c32c855d0a4214445944f338cba17643424f3198c224ba797c6930d2e147450682e50c2e1f8450c858f07c62ce473842c785d23c8439886d10b26244479789db099226cc2a38afd0e460a3c24786370bca2ba42b2868f1422168412a80a3058d3cbe39886d10d221a5c28e8a0d0e0a39cc3228e890a8a104c497838501c20cec5278c491c790ba61748f298b263c9e4f28eed898e276a174c59305d224424ddc6dd1375395e007881497e7034425e49bb85b61aca174c2e90b2625f44f289f913762bb25eac2dd10b126ee0a685931156266c4e482e10d221a5c5d589ed162a3c9417289bb0fea1f6c50482a105360a643f3887f125e1bac5ea8e6309e2140427988f1150a04a471e828b10b20fec06884be9757129c348869707f23bf44ff84bb09e202d45f942e985d22eaa691c62d1a452eae2c98baa9bab1cbc69242e98b260ba44884b2d8c7a121434242e99e421284368859305c21a5c4be89e51b5635bc4f68b1505d21f843978a19165a27cc2e38cbd1536185c78e85270a561454381849316521964392868b0556284a6b7c4a107f227fc25d85270a2a2ca4739857712da169416e8d6e965b05342c982e10d2e3bb458a872f1cae0e141d382e5165a28241498dd49ddb174c2ba8b0f1dda39ca790c12b0b2627ea360c31f0d813c765fc87f18e4a198404745938b261fc435e4f178f3a29ca78ac3b31e4a1fd2783c4df0e452aa64da8aa912413bee65989e09b67131c5c947f18e6a36cc09587f09b671cd46d94de9880a36926d9cdb302562eea5c9cde9172627f26f4c72d0e6e279a6d9c5ef0d7e164e18f8592999b1f945274b838cba16ea2c9cb830d7237a418e8593199a25d22c9cb830d7237a42c98909099217bc481459397061ae46f485930bae36cc2f18efb0bde0f5470988309df71a5c4eb85ef031a0f541728efb1412053408787f707653bee4ea8e138a8e130c3548e129b672e0c35c85d70b263c1c6d985ef0ce61b442648efa9b672e0c35c85c31bd2164c349869713ba26e44518f2f13ae26ac4ec86d1031a014c7c882e50e1a185c3f187e105420a6c14c8acb0e061dbc50c892709e20ddc1b08f050b1a23a471e84530182050408381371b653c1e5c18de90b263c1c26484cb13ba27543688e129e0f2e0c5bd8de90b2626ac4da86d11df7131c70989ac8f170084073878b11893b362938c769d97147466d4eb989e212fa6f4c31f1706164c7658af107aa37a448185418942130c2a385409bd32e0c57883d51d721ae42e18de90b261284261854718fa24d44d74c7d8d221a5c0c682e518fa2ffa765cb83158d3ae65c18a749d4715044814c998d221a5c64c4e919cd6240c2e2890e9cd7172c2e389b09bd32e0c3398593170604ac17086d10d72178c6d3cda70612375a6d3c6b90da22bc432c866b0e023c5c293852b1cd6003400783df1d8135e6368837714e530066008c1b11ed331e2788af697071cd42c94b55899625ba575c4cb120528f626589b48b2704ac34b8593126628f418f8915030e293c57587e113fa1db450c831d13020a6c5aa86931b1a07d44f8805316f626da575ca3d02562bac4f4859312661a5c52787e114322e0c4ef812b1af12e0e3ce8693141a147430b86b90b8632b469289f095d70c7c0958593126604ac575831d13012bae0958915030e0a6c0a689ba947b0c7c09585931266245418e818713020a6c4dd814d0fe31d344f44593863e0c7409589150b261fc46f4812b0d72170c4c0869714ea27c40c68bff0a3e23d478980c10282369a309c61302f51fc609589e915e22eea2c9c5930d6e1d340958aa513fa260434b89e90fe223d40608a3d17a91fc609584c713be053448a82e10d221a5c3f889f1031a331c17289bb1c7a28241498afb06be1b7c370887f1e061ba403f85290bc2070457547f18d4e18ec2d081a3036e20822c9c12b1302245434b87f113fa2e0c2c988f5018205041738a0910fe2f544f48f131b4f) (ReplayFast.packedGroup 6 0x1b6436d800e807f00fc0e741ff89e22ae208cc11903fe233a709c6db0255375e162868e97872f0c3744da78db615243954d29880a06dc2d241ff83fe34a464a441d883a0f52694c74f03fd338e49786410c5e2ca2666c6390c562ca265cc6db19c5326e6d188f0993306c40cf8858991f101442b4c7d801a003c4144c458a2e3d0260bc3610e052ffe3688dd683ff04640ff88ce97fb0fec25d4a87950e2ca2053c0a70d0d2c6628d8b288b2707742de41ff83fe164c570c31f15371cd435e49d3898a2e9c460459383fe164c34acdbf0e6e36e4709459383fe1a542c98a4702321a4434b88b31192233446888cb184a171c1728c7d1412274c4634a478e6a29d22c9c11905c222cc4668a471196309457085c70b2617bc46083e7118e1b44396870b1b4e374a523c72d14e928164b68f4093a713f45fe46958bae07fc318c7350d71164e3498697163107fe08c81ff119e046473b820683ff04640ff88ce860b1f9c58f42c7828e335a0ffc30503fe046434986971166081c4688d2911821d3454788cb184a172c1728c7d058d0c160ff81190d261a5c1038d291bce23042e185d1119630945ff82e5058f231c3f083e7197107fe0ff8119158e081a0ffc119040e07fc15fc5d70d7d081e46986b5119907fe08c88d30d6a233445d88c911661d0446881ff118e13f4647817d184a0afc65041ff8232234c35a88cd11661adc3db88c103fe232c2e58c7c83ff04642508c990fea1ad446688b30d6e0b842ba8c9b03fe1acc15f8b9702fa323c2788af71bba22cc103885f03ba068c72188b51e82344437088b8857f046434b86170c762c9c45a8ccd1109081e2ba8adb0b4618ec3368d55037507fe2ba830513a63a12095c5490e4d04660ff82070232164c09589fb0e7e151c1cf831b0e4e1aac75f808f148e0afc62f41ff840e04ac2c989fb0a8e153408c86910d2e07fc4f682c713f218c44ed8c71141221fc26489b31eb617cc247855d09e21bb430b86210d1e0adc49746318c62164c6228207025627ec2a38119094e3cd452f873b0cc217cc247808f1dfe143c2ae46318b26081c09589fb0a8e153408c863113b613244d98f5b0be62812318c593188a081c09589fb0232129c79a873b055e17cc60b42c78b2607fc4f6897d1156266c4e48207025627ec2a382e10d2a1a4434b86d10e620b1c57e89db070a0e941d38bf9018e31c471e80910fb61f8c50487e70ede209c3fb8331065e13244d984910aca157409a8a0109e2148428883af11e212c45948269026e039c1f585f9150907fe2c98c45040e04ac4fd85470a9a046434b863113f22a6c4ed80c718e21f8c504882710fe3d6c0ff8cde97573a2459441ff8bce1a54348848f0aba13c425886ed07c6185c2d38daf03fe1a3a54dc4a717563cd2502c729140a2fe2318c593040e04ac4fd811905c21a5434b8731058e2a6c4ed80c718e21f8c4138f6b0c6215dc56584f1099212c44d983e31dd13dae59485111b913c8636887310e452ec62878bb0988b3c8410381190bb6075c32e8c451c753ca666f89da9d0715f46b04e699d0626b2103c2071e510ab61b782ac9b4714642968b289a0318c42d242078b26081c79089e51a02368c57681190b260c6c734873d0be61aac36c86db1d7e023c5948e9d16d539a608c831b0e7a0b0478e8e690be62af402e84930d1e3be432c842d04b60fcc3254da38b26279479082071a02368c4fc4d018b260e7c39986d1157a1c9c2a48e710cb234045654e6d8d5e075c2de8ebd1d0935be28b8b289a8b13cc0cc4c158db225b23ecc72f0e091f5e2938f72840f3c842c9897d13ca35bc5768593029a22ac4cd89c90232078c3488697175617cc4f687d9016a031405c8c1514120b94525817d030a24bc004875d056e1f5c76b88850ffa32c41d9838504da0a8c0488207011e016c42c81d50cc23512103c2070616083260ac69110fe1bac76b84f10eba12fc0b18c148fb3053408c81e30d221a5c17387e3141221043fb887f19620ecc37486eb1cc609b422b862109e6205c3ec82a3012b025406f4dab9e82168a462cbd5094223126d1cbab15d935be2c989e513f23c84368872f1e3a2bb408c82c30b261a4c34b8d6f0be6017424989ed1b561a3c2168ad505ce185c1f1892f0fc2064c50c858e8f173694333c6b30af20f6a313c4a11ed504662c9891102321e2c79086670c4d2ec628d8e6d001a0f7452f4667873e164c39f8e890a8e2bf439486d9165211746d1462782323c841cf878b1e42046439f8e890b26151c57e87290d521b64594866713b613244d986271ef5199e35485470e7e2ec47bd8667148d3dfe7a08dee9ef7130c2ae848307a92ffe28e8bfe9537148454d49898a3a12844c44f73801a003c0084f6f801e06ea7a8c00d03753d0620283ff19a3003c1ed4b33894226ea564c00f001a20e254dc64315951e2e2c989e5098e164c4f2878b15d9231642c85790d651e2e2c989db0942266c4e4812b13f6046417086930d2e105456489f91e8227b458a8b3313e6171c46286dd0db21b6c54d8e3d165213c4294844d10e223c47c882e5016a050c30c87e30fc21dbc50c8aa302021e2c2c648c58256164c4fd839f13b62b247a089ed0b8e0b8458a873d13f210543498697157a3c7439386590122124c7c882e50a922ca430b861f0c421f8c3f083f3125e)) (q (ReplayFast.packedGroup 6 0x2e46254441831a061c42d40ad9d4a3c9c056847b13ce14b41c2838b0cf211040be858712160c7c6a68efb125137e643d8e391f59353618f80c715a2010c6a688eb194e142406f8f570f2d353616d835f1852390479c8f728b0f05f4452898f137a06340c389e11252178c31d85a10d4e26447e74441818e2d4c3f188410882052404a8ad88883282443f8c1d09ee2c9c22b87db14d60e341c786c7114a26f43b38d4d10761102296c6c7114a263c4de80c71ffe401448585f1200e31545a98c710cf205f4350900912520adc29689e320160ecc1d8814902760a8c759888b111a21ec3c88b271cb2185c2c389911bf22782805c6c70fe61fd4535887b1eae1c4c59384f70a0a193c42d81971f594026803831f16a63bee0c98efaa00f1b1c3ed8a0914d61fdc43f871307660ec45938c1d04de052409d84570bf613dc6a650059ffe22944c789bd018e3ef452c892918aa2d4c33c817d031a2784801c5e30c76168435389909fff23ac6538fdf8a123f7a4c8c655057a264252cc6c70fb6282453587f710fe1c4c1d98d5b1a962c9c60e813b0f0e115c2fd84f70ffd11ee7938ea5098e02b646488d11ffe0e141c7838d08f617c418f80ad071619e2056cb6f112222f44618ee3011e0abc42f809100ae2964056447b89fa307444287fd112222f446188b311b611ea7ffc4fd0aa630727d6ca031eae0b9c27b8d1c88f702b40c5847a9d4b3c9c37282c7118e27540a68ea51f5a19e4367838b05963a343f987f50fce29ac5018b1f0e2609d43008a751316228c4eb8a37142e06140cb80b9032631b27d6c9d5029a3eb447480c120060d847ff50039f5a23a406086d7029a3c447ffc927197e3f965e089089f5b1b5c1b18fe49f3734947cd8e4e95af0a6c0c38ad7075d3e7e24d849d01d50b1e1638f270dca3aac7c9c8c91e93132457889ac9c971b9475586d71f591f566388f4916a5177e31a822504b90b1e26382c685471f54151452d8bbe075c7c942c79e4e0b1c1c586790a5a0d841b188b5116239f40a38cbf1ffd14b61c5867905b61b5c1c28891117a230c1a480e10a5a30ac72588b11cfa051c27f81010f561ea450487f51f3e3ffa725c6d71ffa03bc774452d916a14b44588e7d028e32fc803452d8716392c33c42c7a00614b41bb836111620b1c45c452da0063c9c80288b9058e22c43a08f110c7e1c242968c3a858f39f41635005a0063c9c36b8f10a0073c9c45a9003116240141b19008a00b3c9c45a9005201322e47c590079d6a22ca802cf27116a392c45890039cfa3ef47ffc8b3063e274a725c6d70e82392c38287030a323ffa800c5770b413ffe3168ee89ffb14b47fdc6490e0d3c9e79388ce9ff3134c38a4ff78f4203b25e4ca4b0c423c22237c3f9179211bc25d4e1d9c3a3072627cc4f163d3eb61b187051fee3d847d64d018aee34027fbc6e51d563cda7c2ca4b14762b126f5c4a31bd5395617f81af1f0903263c3876b1caa03227fac1830eb1154e43c888514d61ff42a98be09fe7069c181447788ee11d438b4ff18402060c1724fef908a1632713caf709760fe41ea8e2714bd0a2e145835f0d621aa425183df068e1784112800c9fdb17a45874feb828e140c7ef4fe98a2a3d027f3c3fd0b4d31a61bb8c689fcb1c147b087030a3218b45e54fe39612252223dc6c709fa1bac44287fd1ab61f943b5847b01593f863a08fe095bf068456f4fd3831e3f4a3ebc5150fad3f862f18ae8876f0a840a283b69fbf28cc60e4035806a10227eec29b145d3f6e2e489b29fb306e40084fd785ae29a27eac645182d3f4e1f6858c9d833b047e8c03b097538b671687869e471b347d7433983a22dbc2bc8f23067205ea568c5f115a1101e00684069f9f23ac7e6c5091f82221460e4faf85963eba127c69d0d32093a7e5c9ef1382229c4c98fc511d93f261b089169f8f0ecc3f987f514d6280c58e82e49c1b1f9470684ba9d9b14547664fc59cf63f0e4428fc18ffa1f947cf4fbd830e2b5c63148a993ea22a47de4fbf8c9a1c5a4cbc9dd132e3ef64428e7a932f1f943fe89b91146262c7cf48a98fca1ff44548997138a3e7e7d080bb9f3e0b3c05d4fa19ab63e841d98fa307713eee2818f569f7315ac2e38d8c9f6f0fe42f2842290e321c45944f9d82c6085a0a7cf9d1ab61b1c60e86e90a0213cc42d8a85029e3e9a2a9c55307653ed62b589ec9f1f3e3c74642a783360a9c1014fb3856a023a76cc19d1db13ec60ce81ad10ad32163898eb30c9e32127d7cde5142d3eb628c8f72982f1b5c60b41e185b60d1c189828503c13eae2968f029f5318dc2f285a09f4f0a6c1dc4f1786ee3c5a7d2c7e714ae0cc419a856d070e35666ac82169f470a8465a4fa1827205143b54f9f9b6203227cec38f1b85032606482e49f3711847ccce4f0c6e101c01d8b9694471b5c381480f901e356c51182789e7f3cfc40787109f2b223c44587e5108a394a7c7ca9d142d3e360c385cb1b33366431086a105d132fe14d8cbe9f17061c7c540cd86be38f2056c6c709fa1bac44287e510f229ac17282ed015a0b3406687590eba1e1c65a853f17c13e2e50b8a9d1a213e260ce81ad10b13e1617f81ad1d813e0e2eb8c969ef7145c2948c7893872ab417e89c305f5164e2be8592884f00b401d84269ed7034c57c4f3581aa21f277fc5271dd30034007885e839f) (ReplayFast.packedGroup 6 0x21142d881e70b193f6624785ef0e9a0ec41d98293026a2f9c6c44d3b8e9a0e141c5867906be3ce469d4fad8c2e2c9a73cc1b3179d32ae68c8cab196e022a69dcc2906be31e4244852300fe159c500821d1cf1346604588b7196f0c6447d4835827634ea21cc0c709ee30dc06384f70dd6221443f87e5104a31c45868027040102be363808b0a9a0e341c780e90a0a13dc05782a1196a38243b3864f0ae220ec68c80c70d8e10e2057c0e909ee14141c7838d0d8e02bc41a8149196a38243b38571107632dc68cc18b02fe36c41008e17093a379265bc0c70d8e022c2a6843985da1f6c5358438906b03a427b838f018e1b1c045854d07722b643f987f5031629ac501871118e2080441a840e815f03a4282864f0e1e02ba074c0c70d8e1bac7ab88850fea1f946a58c711a322d4a057c38f071a0e2c0638fcd0d8e32dc0a48e090f0e13dc24d879f0dd621e444284dd0fca03a40578c70996f0ee456c87f503163eb2205c1411fbd0656567840a805301a40ca8049005232da7ebc02b04053f3e0d78f878be60abc74581d504093a2e2f982af1d16023a7b8c81d06053c9e0e888589df7024c151496996de2162104c96904113b667388b291d5b1484380491999ce14842888b291ce22462725cac50c4221fc4238ab289db1b5c7eb8e7f09da0d326c0c1b303422162689c7470d8a1b3c71e835d19ce1c0c2888e70989701042d54bd989ee1baa5cac74d0bae28aa47dc74d0d7920767c489108f2723ec1ad88d48eeb15ac2e38cac8df722e41ac88b4823f047c0d3819d035a207208fc8f703662f62045c6fb0756129c05689450116279c08f890b172a2792045c6fb01162792192c6c70f2621ec58f82370dd1022e37d811f12161c2c1d584a7015a251419288c901161dd47ff80f7189624a416a8d130fea21ec56289e1035e0ce46a38d849a270eac25380ad0df6251404588c9023e242c3ba8fff01ee0ec414985f11db20c946c2820503a2351a3bacc4b125226f41c5838d071e257c1ae835b13ce23ac65386c70a12030c37588850ffa1dcc3d783b9020e0a7c03480df09921dd2625c3591c960e2c4af408b8df61c2c1d584a71896022c4f34c4b9a261bec08f890b0756129c056894511923ffc37989e4823f1bec4f286fb0756232425380ad128a36040f18c4b13ce0dd4475815f023d312e1d584a7015a1bec4a288c918963604725892905363ffc1d88a2f01ee1fd44f0887b1d5a185c2f18b0b1a8e3f646c24ea582921e1a725c37306e23ffc4f34d818df6279438583ab094e02b437d89451896232404589e70d8e3ffc07b8e4b0df61c2c1d584a70116279c4648c4b1ffe03dc05689451b021bec49483ab094e02b44a28e5983422a2a725c29b18c628bc3fa89e110f61ba430b85e31b022c2e0d28b0a9b03351c23d4c4b87561bec46484a7015a25141c5895f1a260d741ac835b13ce24a44758ca70d8e312a689c3ab094e02b437d89450716257c16b838517da2792625c29b0a1236025f6c319151611ec189803702d600424e9cc7511e1161e497858711e11fe616a82ff0372069476146fb8e160eac2538ced015a1fe426386fb064a274a5ecc1a1103d154e2a986ea948b06d431d8a450d12097410e8bec8df733b4056808b0ff2234445984fd17b20e141c5867905aa0c641898c1d110a1ff462588b1028e0ee414d88b506b21bea625c35b08f62a2c0b58d1297b3022c46884fd015a33b43fc8feb1162312c18c8feb17b222c2625c8d106e2307445a887b0fea318a5ecc2d505f611ec68981a1034a22d47ee88ca8ff3131c45b467f8c761a3a2c3cafb18e9022e2c3867f0ff2396404580f702be2e5408f4b9d870a0e2c33c82d50dae0d74625411f899226b407b86fb06ba1b9408f86fd0bde28aa37dc47b173a2a2a045ce590ff219fc475837501161bce7b88bd90021022e3fc867f1cb223ac1ba82d5063211ec5458d4702da05ac0b883130dca392c1d48089051e058408f86bd01161bcc37d86149cb31fe44f24d4d80560362659c2d518c33e2417f4c4b868e2e3623d8a8b006e05b443e4af585aa265a568c2d51719206663088191b45265e18b89c28ff3131c2c3479b976a2a223b2c29b117d19fe2c380ad1939161e4678741119213142a8caf1118114f60198427024e124c0b0447b85aa0c6417e40ad815a3e1a13bc2770b59053e16d8348821f1b5c57a40ad9e4e3a9405688c713aa27740a6847b070a0e2c33c814f02fa043c484831f0a7a249c0c98cb313ad14f618f8ad1008614f447480c11cf61e6c06f453d85b630a41af8e411e722f2a087c17d071619e44ee8997021e061c47489d72006249a0a7c8c713aa277423d838b0cf20e341c789b91316228c0a78909063e3b8c2a88a090fee21fc6588c1d0a0213cc29e8e390cfd14f64dc88a30a7a0a8a2a8c8c71372262c4518e1b196a14f6048808e829f277436389b91316228c4cb810f00e21f6c5048a6b0fee21fc5938c1d029e17ec2a787108133080424f8a5680e31b1c0a68e1b05da1e0465a80c51a960a8402687f30fea1fe45ab8a6b10f630744ab85011c7217ec03887110aa20262296ca0910fe3caa23dc6c71372262c4518d271c061fcc3fa853d14d6280c43d8713164e30742fd8457102e204470d852d0306064423d87648a5b1104408885b030a065c0cc847b8402))) (q (q (ReplayFast.packedGroup 6 0x46405788c70e8203f2257c7430d72170c6338119015e231c3a1851d095e03f646581e3184a2aa446188bd112215ac55c86a90e02185c65e8a1b109622e43fe87e50f6639bc1b082ed116222d405d829b18fe091465a80fd075d154e45b8119015e231c3858d031a3a154c37188c10bbb17743db46e3912222f44618d1d11923f144588119015e231c37185d10ff214a428b8ee90c56195c56d8d55080a217a3fcc575151e174408c80af118e128457b8def1cbe2ecc6d281dd1aaa1acc721866d1e82328437081a311723e2c45a46e3882a224445e88c31a3a23247e288b10d8e1b940f18119015e231c38588cb184a172c7c688b50dc613c429485170fbe3ba416587f88dc712844658ab915ee37bc72f85691766369420486b315f610f421f86e28aa7224445e88c31a3a23247e288b1023202bc4638553190a23042f489530a52145c7748d418aee18ac5874c85823202bc4638d1d0aa61c2c20a83d50942297c65284e9060e1acc26f85791ac130ee2508ca48aa7233444888bd118623247e288b10d8e078c08c88cb184a171c2b583b7116a30ec6a084f10aa530ee1d58385071622e461d8c849a3b319c08c80af118e376c36381e3118622f444888cb184a3f643a688c1158e172c7c688cd116a15ac55c84990d523c8c45c86a511620d7c57d86531766354a352c5cb0d8e04647e0884b110a1a942c58f0512c2398c30f8d1c9bb71b1c46188bd112213c428f86eb1f8622c2681c8b703c6046405788c70e161afc2e188fb057e2f3446683d50bc6232c612856b0942297c65284df1571321616d835f18523ce47744c3b95f62ecc1af86410a5201fc093885f08023b9c0b04bb381a2217a076c0ed0632233a4cccdeb0a3a1d1c738899914192e561b98d8106012aa638287090d522efc61d47f998ae22e2076c0ed119e22cc2f88c9681db03b44678d0311a103b607688cf057e23323d2c4570f491bee2e3856b0b1a212437543b78b8e37f2076c6c70dca0b5417080ed0e16231c46783b71162034c5d9835b06e222d45e688c10b9237f43fc88ca876f22f444886b50b521b1c5e688c107aa172447d88c90a062aa423d86bf0bc6232c2b58e071bfa1bac30f86fb10f222141c58a6b0ffa2f841db8c8495531ad436380d510be2ac44658dfd0dd62aa443c838b14d6376c5f04aa9916a1bec72c42078a262ca2076caa9116e1c2c467820701da0c647d744f98b8617947da85aa81db2e5446740bd871e02f406181410faa1e8465a806701fe041c27c80ec9ee3252c4888cbf125d2ab64888aad18ea3dc27ffc00d001e21f27fece7711f13fce4978587179f36045e74fc9899220527d7c8c9098a081c4678c8d1181354e5008d52805302fc0144d5395f6354a19cc19f067113b61ae84ec9e4704647914cc182323302014c3e90051354e1af8d52971b0b545c6433985ba0ce2276c2d709d936660c98d989f3f04647d749bf937e27726b1c3d91ac5343e57d8d0e92331d1c48c481986ee20625f6c2d517d92b7e1bb8ffc8bbf0d842ef482f86b22b7a3ecc6d10fb11f5e2bc882e88cb14743eb403588ca00d2752c35d1f9102f605e8e91859e0b9a72bc02100dd3856283806b020936260a283b89a67122c0544d1991e20d6c49785871fe533f6631885a9957352c70a8c1c98e3141430f86e6955302bc4674a2b8c0e1602514cac5032630d242eca010a86023c63c84950a46159a3d1c5f10e9a28ac4a4874d1b9d02be04586c1015d0b8e2f8874d14510a0e09d8ea4815f02bc04582831fb233f2141c8b3015f022c7ec808b18ce31c404580af19560a0c3a18aa90cf20b8c47187a312420ddc68c47a3935e06345a987db0fce1b3c1c582cb065e0cc444f89a7018e2b5c108813b02920d2c3d18f9f1f5e15ac58489b085c702bc655828318e226bc0c68b530fb61f9c55486790d9e0e2c165832f06621f8450c889f134e031c372814101c63624171829905421d9c42e8b09031a26c4748856b143616342ff8d32955331c404580af05061d0c37286d7021e238c0a08d8915520d844904d89850632ac0638cbe9a331b9455489210da61b545b8800d1cad32ae638893d011626740574c7189920a0a5b8c52116e126763a18a7e8507022c68c8c671182022c05784a7119630942e583e705061f8450c858d0ad612be58488cc85071d0c1768a171cfa19e4458810f8a4a043a057c08b16c2022c65580af095e33f4714841101161d3467e8b7b121a123c2f780c7120a23fc44a890f0506102c46a8d890fea280c43d8b53158a402a141c6c70e160e141c5838d071e19e44ce888514b62c9c56288d50c2e23dc6148282933b031c48288ff112a1ff43f2877318e22d4c16682cf032e08044ce8835012a0ee2257c8b3015f02bc789808a815f32ac05784ae9c4b06345a98a0914b21fdc43f838d071e03a46a58e630a0a3852057cfff0992269c4c1889f136202bc0c68e910ad62d4c3f08a59143203a4256858c815f260c44f89a71f9a238c06389af015e29647de8c5516a6248433c817d200512be655808b1c4a170c2eb85e3095e2302802c6c70fbe1bac350887f108e1632257c8cd184a232c2b583e70b1a212c42387e510fe0bb42578c1c9fff175c712808a9fbf063c3ae4cab811632ac7eccdb91c5136261d98fd9026a144c6c441e78b8e15ac3f987f5109a) (ReplayFast.packedGroup 6 0x1daa0ffcd6d05b60e14363811917e607fc2398cfb120a223418f8e770f220c4c64589c483ff12840088193047203040a084a10022064c1c6838f04ce01c602887f50f2e0ee406f804f809e0a8a028c185032e064c6a94011975a15ac2e28ab909e2401460e83e31c1a2212004c6c701da063402880710012269c4c1889f1af626b2004c70b00a201c44c583d50b5203b40c68cc31fba1284363811900a6172c0ff84cb114a23ac1a180090bae38f42788a1715ee1f6c0088a6b181635521a1c92911d6315c57d8011134901c6076818d1986128403888e3152a147c7358c85136101c6076818d1986128436381190b9601c467d88e51f2a147c1f18dee80e303b40c685cb03fe32a42a68cc30d8e0464253892d1a3a38f41658a8f0fbe0ba42b6858510263e547fc4051831a128436380ed02321c2c1c5838f071a38f41ec898b07aa16a402889a71306227c4d68f251f8a1fd40388d4b0a59014602884cb13790146250818d0b9607fc02983850686132c452805100110d0e02984cb06850f661c58e3d01da0f6454a8d3a87b30e140c686c702323e342e581ff1bb633ec491888f08da1f9458888e483ff0f4c1ec81ff2009376e029818d125a35460a080c11c4524b62e586c71f1a063454a892d112623bc2b581ff1aa13666320868e9b130f5c3ed4d7b9e4a1fd46934d779216278c18f8ba29adb1b0448142398e9a2f0447b886d08da147c1d18a010472023a6b3c185032e064c0a080c107661fd46a9ca0310f60b9c5938e6312c20b3c0cc4bf38d8223fa5d6ca950e9a2f0448742678d822252024c5c50ad632841c6838f0d8e012402782a3196a3d8c70d8d5304ce3e025cdcb9b03ea20d43de8a031c3511b61458c4880230344008434385b6172c3638f8d031a078c17088a5131e24a4475800918520d7c57d84f11e723dcc03f86410686070401d8bf308da1aa424686548687190403f835f132209945d683430526048c09a8b9a97e7070401d8bf29a7726c471986190c3e1b1c7358d991242227c4c189a7031a03b41c2838b1c7a34bc471828b125934be7b18fc1054222144b08e08998705040608cc2925b147c55c8e5f0ad620e641c8afb125932162b58ab8843703f410d894d0e162d8442e4a9985362e6a10dc21b1532251a624cafb10592ece2318b1b834208841314a6d95f612844168a6d18563dea416c51f0f4712dc72f83da8437086c07e870b105a1e8c42e8ffd12911e8e54a87a3121d20b638585a907aa262c41686c111f120b61ea870b10592aa60698ec51c41086e10d8aa9136224f407e870b152a2172554c21b15322aa44a449678942147c6f78e5f07b610246d28afb12cd2aa655480ec953303f43858a9895532a547bb4a99996e21764c58f8307a9086e2d483d501fa1c2c10d893d105b0c6447d898a843703b407e882d0302063c0be85a907aa1b1c1db870b00a6128452f898b11f60c6444c8939127e245c155874d1532236428f8def1cbe21442048bb3087e086c42e4a9989421b1c07b8a990f7322143dc86ea953305043fe87731c223e82416c5a907aa1c2c416898b89423b6a416c5a907aa1ad42e386c7076e15ac47d8319127a245c0298a5f060e14ec41688d90a3e34ec6f78be107c63fbc445482d894203dc0a084d30f7313c4352caf70a1b397c06b44d38d8e1bec60e83e3110a12ec3b98df281fb321408c80af13ba03f408c80af121204641d586c10159099e30f8d1c81fb04641d580ad015e275c0c6874d1356172c0768053131626e4451826713b2175c00484d300a203f2269cca9031a1b1c7c68927131626e408c83ab015a153407684d30bf2315c4098e3d09ae0e2c1658c49142d134e08c83ab015a15344dc898b031a172c6548d1d0d8e3e34493850d16363e5430b8619102613442698bcb15521c42286c8e909e2262c4dc88a30a9a0f8c1f486a50a1a13445e5450d902614342b68d5310591a9624486411a5d00262e5818d0fbe401460e82cd059e0fa444280090ffa1f0c3dc8d5b1acd099e08c80af1356275c65483ab015a06343a685cb00a61b1c4c589b9114615342b58e330c32354427886a51a3a099a352c98b1372228c35242679026134c1338e1b1aa61f8450c8f0484cf26e44518119075602b46ac8135106a159c1338495153135665cd8fa31f8d354e08c8e1b040237926a8c5cb031a1b1c3ef9005183a0b3416783e910f222143ac875d14d61ff47598d4b0506382a352c053031a050406086a50d462f4268ec6a305d21f7c30c84d5102532a62e583e50c3e2c6a642cc85106332a441880ec995332a44ea4d0386060bec16c8d6c99fb18846bb4ca9995203b2650c6211cc132163a68c850d6a32dc5638948990b02bc65b894281db03b44674c3b8aee3cf258cc50f16312ece01a840908c6097a5a5c7471a4917ee1508d8881771b1c08c8fc1110a223c59386eb12c21c4c22b85fb102202ec50487f719f905165a583d480a3172c1c6838f1f8213ec28588851cc635444b08a8500a205145cd4aa9891235ea547c6cf1f3d203e35486df0dc21fe67a084b68dc71b8400745538942336a257c29b0542356207ec18d0d8e04647e08885111e2c9c4b087130c3e398c40740ed81da03f462c88b281fb22dc2a988d116fa2c242578119015e231c38588cd01fa14543a08af107aa30ea07ec8cb0b8e)) (q (ReplayFast.packedGroup 6 0x25621d4c38d071e0ea465a483585b606bc18b8bbc830706440c1801087532a143ea8a3b1c71082601a800913f21b1c4e488ab133603b448886e31c7a0e2c1d484a1136a24bc10488f112ce252c08c85850596349c7468d5b13ca0a0c41a863b105a1f140ff816303461f6c5cb87e714d627cc58f87130c9e085a104c009071626cc0768053171e1fd43fb887b0f3203b40a084a1001227e460e84f1041126d61d4800913f21b8c71e8911136a03b44e48d110b0a252c47880d30fea21ec2508e1c936b002407689f90dc638f44e489111a2216144a587f70f3208d44d98053006a0eac07b814106fe2ed46f98a8892cf0b547a5495d95f60d7c6414145828a273a4acc6250c3a205a3c5c4c913b51b8e1d48009136603b44e78009006a14b616d81458942051458c84438dbe25b20a2c4a11bde051429643d988860d6406a8c2b10b21f5c3718c3c8753002402489da83df0c5c0698cb2806b00244d980ed139e0024076899b115627244fc89ed006a38f41ec81e30f16252c0f789db0e160eac1d4478b87161b1c08c85850596099c204ce8d1a160ec40a4840887530c5c1d44409854609bc1348c4f0e250ea616a89c3094232cc71080d506fe25a442c81d1075238c415343d9806a38f42a6800913f226cc48883d913da172c076838b0d8e2724455899b12962c542c282cb099232a43c88a171a3a342c6ad83b105d21f6c7cf86190fce15bc257832e87b3002401a8e3d071627b44fc80ed1fba24bc4d9805305aa07bc4ed83d907661fd43fb887b0f32307427884a1041337cc25c41ef8012012666f80ec806b00d40f1800913da27e44d989c91156266c076870b0412252c024847f11e207bc4f9888d13b6099c4b3892e84cf2b140c98a2f110a0a5c13387fd1a7907be076899b115627240f1847f11e215ac2e28409125e2bec26489db1dfa20b2038cb3b0f15012600489ed006a08244a589f913662724455899b01da0e141d6892f009227cc0eb8be910b206a403888f106be3904476407181da266c45589c9075a24bc1c6838f03c6050406084c913b601c40768f630526315c2ed8b1903dd012600480ed133622ac4e489f913da00d4104894b075a24bc1c281e30a9a26cc44689db009224d6478892d95f61c344764049875a0e341c78141018201c406081410092388a3c5cafb056e1e2c47683a3011e125403b888910b123b61af82db18523ce4594478b95f60d7c72081a910b111fe6b38cc28813064c65043ad871a0e3c5628193110a099c3fe87e50772386c41a420985b6078c00489f913660c5c1d6840913b63bf472a8db701aa24bc42c881d0c422b140e88da9041221fc58c85c30bb611fc4238def0ad63802204c3171dc603b420489f31c96102c68c4409862e078c0eb85db011e207474043ad862e0b6c00489b3070a25a444689db1dfa035472a403581da002448889ed13f226cc1d68fdd125e00d44a58b150992330c4ed8efd189223c201ac009122227b44fc80ed075a3f7449782db136622344ed8efd08ea0d641d987f510f62c9c60e861709e237bc3d1803516350eb616d8009136603b4488805313da172c4e488ab13360eac1c2838d075a0ca44a58b1506262e6c0e382a103e632d43de8a0303fd0eb61c282db001226cc076891100a627b42e589f90f1627cc44689db1dfa0eb4471892f06b2315c58c8def0f46397c01a8bb30811238e0c48a98911b1324076478b801227e416d86c7136603b41db892f06b230ac7f980f70992276c77e8b190f4608845ad45d191e2360452a43ad81da014c1d68475158a378c45f4475925e0f660a080fd91e23604733400981fa316400443438c72167a004c34307b2002407685d11c7a0e2c38584a109d20f542ba8f831ef204643c58d271c0611d42c2478b8596242c7c5878a8b0b1e4416581190d8e1fcc1eb85848f1724a4521817d03461f7c27887a289d3128452f8ca509be13a46f78e5f0f15174638582db0942199c2e885751f061acc36f86e11e822b6c25d85a30c7218ec01b8f6e8ccf128416d83d514be329426f86e11bde397c33348318dc2298a407c6e10d651ee63708f408f4b1fcc3fa8a6b140621ec38981ff0c9e255a3c8c1410182335a2c2c2cb0716046436387f30fea1f9c5358a0310f60cc45f08a37164e2b0c09884d901721e92296c80f08e7128459e896d1efd11b608c80ac87b320c41a1cc670011086e3fe87e51a9632d40ffce1b1b6202e44ac4009801203f64da80ed16c22bba05dc0d1024d002600480bb18b2243205dc0ed001226bc49a821b01fa00244e08993114e12840ff80bb11da147c4168a771bde397c05a84091f7a24ac57d8e3d19ae1d3411cc135197507fe07689c11326229c25086c705c20e141c58e3d03fe306c23688ed1f821ee20ffca95071a0e144d780531382264c45389eb07aa172452f8b9b0a760a6c1d68d591256386c23687e311da210406080de80230e3c1c68e16801303f410d80ed0e160024008898b07aa39dc751401181fa086c00484a103fe00446b641ff81fa086c0ff800909421b1c08c80ed0e1608e438a853b14be0f5473b889511fe30044b388d508ee359a11cc1930d8e03b4447888b0ffa1f9443d83b31c3e050416582391c7907fe00480ed0e160e141c58e3d05b607fc4c583d50b5239dc5758d7684cf2b1414f888512ba) (q (ReplayFast.packedGroup 6 0x21343fe8cb103ca22a44a441e58d6a171c2b585b103ca07a42694383914a263c4de894513c63f040c685c70ad611e217ac2db0942297c6528719187d02b607683ab015a02bc08c852c846f017c016802b1b4104761b180d6819b0024066810f8e822bc2066c0091e02002406685e90756043c1fc8c9f12a6128425d82f5023a0e0c31d81e79bba035a087c009019a17a411b80ed0756043c0568cf50011043e0578119192e14b2066c23700121054076870b0c22043c08c80cd139a267c45689e713de244c0a6818d0bde3e3c71e8bcd09421edc4fa856b0b8e079c498835f11e6330c7e08f63071e0e34425885305421e1c65e858d0f1e1fa4229864f0c51079e2e3856b023232fc7d3842911c602d420684bb07c6079a214c18d1f4e238c3fa8043108a324c21440cd8e16002411b8611019a17745e640cd846e03b4308810f094e11c42278905112a23fc48687a51a4e11fc133858511aa033447b47a591fe225448280ed029a0e2c1c7838d075a38f447b835f11aa134673d80c10e1e22140cb81850ffa1f943d78e171962024c551444f81da053425086c70232113c453899313823f2c4f584d10f4a349a268c9c11326229c076838b043638f4442835f183a24ac2788f4f197d113e076814d0d8e046467e818d1f1e38f438787f909a2113a3fcc92306be2392268c38d071e1b1c67e818d0e1e13443c8835f112e3c9410d87f5110a352c7954791831a23bc449856b0b8e086c23ccab9110a11e2387ce7b018230d2238c6c701da242c4c789bd13c2278c238818d0ad638cc2e383b71986187c49488eb1a3a0d7c7918e3c8dc72a747d344d191be0d7c48e4471831a26f44c788a501da0e2c1d6821b1c7a24a4442835f164e398c26888ea821f00242f7810f192e2532087c6110b6a251c47c8237128a03b444c893f001217bc3858bcd0f6e252435a810f089f349c70187f510f6153c60e410f8b8e15ac35a80ed0d8e33f40a68009082a0e2c1c7838d1c7a043c73d850310f2221443f8883109a1ff4423883f1962352c7d0878f0ece2014387881b008215542d8847103ca187c2274611846e0eac23680ed046e14b42dac0090a7f17bc64b452d993a250a286cfd90011136e5938e6309a3187c69742379e26002210ac181008e02fc06f418187de16340c082171a55043e02488d906be245a024c35b06b2235a004c0ed021e26cc4e7810f0012012448c416789420b6c53486d7068e05e43088d971ac10126076810f1366273c08780090092043c11b894b042a38f408c816713d9085608784d100120d8c10a84a1046e14742868a7089a326cc4e780ec846f03b408789b3046e273a239c6cf01c614fc58e8330846f0024087823712310c160298304846f043c0048237009301244ed8efd0a3a1e8c1a58579131101260878048846f043c004837511e2259407683ab171e1fcc53582150a3a128473a84b708b6118c3a38cbb15a61574051853b1f7e1a2a10ac0ed021e3ca2104c1931f8d059e16586cf071603b408789b3139222ac004879111e20ddc49781931f1e285c09d81490fb61f8450487e714d628643fb832f0e260ec410a8211046e021c1238864821f043c75a8008821f043c5be8008821f043c07680091d461d0c4ce88f9023202bc2398908821f0024385810f02ce2c241ea898a82cf059c08780ed075614b426480ad92860464056416799960022087c0090e82379c58485c309a216d4057847301da0824004852d00a6043c71e86cf13ae250c45189b913b2063419282cb0ad6286c54787db0fc21f9c3b68a19163e0cc40f9858d0bfe02c426d81671c0916d608c86b51fc5043e02986e50dae043c2da8119015e275c4748141060a249c1b089be8b6b13244a1452d927a26ac08c80ae89a3267400444738942219a1a5c6a90da61b543fc40ad815a250a19cc18d0b963324192c18d142d0c1614d8b91117d08260048eb501da00241c58e3d04121c2c5ce830509421b5c16d8a690aea0f54333851d08e50c1636b830502321ad44a487411f350c1605783ab1212250c0568743021e3f5447489270282030465f42099d6a1c2c5ce8209127a046405789ab0e820ce2104cb9d04121c2c19c86d709420c1419243398dae128418286b905b6262c53485b507a90c9637284cb1d550c163a18eca84131b5c1d58209023202b40578743021e379c4eb890911d2170c029814111c6249c1b08f1084131b5c10489171d4a3c42104c209029a23e44a385cb00a6238a104c8f9128e25142e580530e86238c087814111b105163638a3107660ec409d8149052e0d2c3b3883712b2103c57240358c72169a004c00913f200d44d989c901da08244da83391296051449781ab0992276c77e852d11e21b8c71e85850596349c4f2882d14ee074416e8579016a05ec173820f060a1f6a0a2c00913f20ce44a580ed006a26d410489b30bce22344ed8efd0a5a23c472e8bd5064a051471e432581da179c08c89c9115616141658d0b1a4e0ecc1d889e502920a5c192851f0696222c416883717c2067c2078c3b09a23dfa296c00913f20ce44a580ed006a26d43c88feb1c7a14b44f24339801227e401a89b5041203b438583ab035e0c5c16a82fb05fe0ce463a88f10816276c54cc0d510b1271675982a2936b00d400489b301da0e2c71e82db111a05144ed496789e6) (ReplayFast.packedGroup 6 0x5241d887db14b209a20dac011017a03b420588f10012179416a8283125e362c0da837118ea0c02141c01100120ccc05e80110012179463187f510f62c9c0c8c61701d32c2c5da8fe710b1037600880bd01da102c478800901ba252c0748911028a24bc0d5863b16ea26420a2c0ed018e00444e488ab133605143fa8a0310f63d5c3ea8e3909ee1414408414581da00444cd88ab13921b1c08c83b30762051409d8149052e10e43b540e981da031c08c8011081623c400485e5139222ac4cd8fbd14b224bc5a9863b02fa30844c883f50e3d037600880bd01da102c47880090bca3fcc41a835b1222318c3fa887b164e185c58580dc817b0044363800901da1c2c1c2838b1c7a0b4c4a580e9122202f44788191125e06ac15b863b05060d7c5b6419181da031c00889c91156266c19b8149053e0ee456c87f503223d5c2828df8866f03b41c6838f0d8e00444e488ab133632d43b384390faa256460840bd81da031c1c6838f07161b1c00889c91156266c0a08a5b0a1222143fe87e50f5e0ee408380bd1df503a607680110e1600243638385071638f4169894b0bca2724455899b1f9a23c4074892f05062bec2ea843a81d300444cd89c9115603b4074850509ee031c65f814907510b4e16d848f05a60cce48883171f9d0b4e2f280c911e2050452d88850ffa0ee4149829b125e0d6452240c986b63ce406480dd98ea1e6a064c5e50af2069429c8c3b165101c600889db01da31ec00889ed13b627e406e894b0022266c4e488ab01da04647128911018e28a4004848f0d8e1f044f980c9081623c416983b3076201c409d81491c7a27144438a3685a703b4063811900222724455899b0fea402c66a4071802224bc0388910819300444cd89c9115603b408c8e251222031c514892f056e00242f986c70e160e141c5838f071a38f406488f105060d7c614807f0c820984344821d0cd10326063814114b6142444287fd0fca1ebc1dc844f019109a615187e704d22c7a141c011070a0e2c4768e3c81bb00444fc8471001200444ed848f13da03b421489f30d6a15ac20588f1066624442f98317070638f406e892f034e0adc1b882050606074463a40dd8d8e00444e488ab133603b45628a2f052e21e4442887f0fce29ac3fe882517c20ecc0a2828309ee126c26c886b066e0b4c06e875907da2c321c1c911062e0d6c556433381da1ad4205856b0a9a004436389c91156266c00484151fba171c7f98e3d06661fcc3fa884d108a21ec3c68fd318e2307473184f7102220143ae804115810cce2e3856b01da352c6ad83b11a160ccc43c8e6307050cce0048415002222ac4e487671016010441d86b50d8e1f9c4268a6b0f1e16c45f0864f0392103c25784d9066511c6004801113b6123c4f68385071638f421489f308e2244418b8969035a3e1a238c56b0d6a004436389c91156002420a80ed0b8e0edc7f9814114b6030c43c8885109a1ff43b983b91f42201402080df03d216c2214c4110bb2164c211842b10b20fdc74343838d8e00444e488ab133603b46388caa80230024780801085eb0e341c7814d09a1044e2bc8f34802300240878010819b397c25b80ad87e63342008c0110e16002405685b5129a046405789dd179a03b42ee89f513ce05342508913019a03dc7b481e713de171c2b5818d15723e3c4b98e3d0dbe0b6c23840cd80221c2c00480ad0b6a253408c80af13ba2f3407685dd13ea279c0a684a1122622b44cf89cd019a23cc0608cbf1262044c4f785e907f2254c7138c21085205f46614113818232fc2e3856b031a383c7e08ab91ec6330c3f1884b09e20a64150838f0ede32f42c68787020e114c3bf8e56815b2d84008c0090e1614342da80ad179a177407685b50012143438580ad0942033400886271ed2079c0898905112a23fc48588f9121a0bd469382670b0a23dc71e8afb103d0bd647f8895120a03b41c2838b075a38f447b82db18563ce467f41e789423da4313895309d2145c1ee8579001e18ac7f641138012189c25084a70d8e033407681e70226349c3f987f50fce29ac501884510f611dc60e84f115ee37bc3d180b507c60bd44538993128e27ac0ff811912ae193c38942f5983a13cc28084770d8e002420a80ed19fa398c70788991272252448b8811086e171c2b58eb315f6200c3e4858d1c7a063c0c0411381ee129c363898f137a25144f189e10232063471983b70b8e15ac30f8929157234742788517151e21ac37d8f731c7a0b241f186df044a044c1a641e7894200247b486270d8e0334076870b070a0e2c71e82db05ea3ce40f3838318fa1b7c238c6b30afe21f21c1c2db1e72128467e88390b8e15ac1c1818d157213c437d83dd07c6003c0898f46870729b448b41e7870a22944c789bd128a27847b983ad185624a2008c0ed0b6a143465381e70706241444a88ff121623e448688d508fe39ec28180c10e1e3d5c4428185032e1fd43f287af002232c4227c093020d079e076850d194e16d4004870b015a128406685e912a6389c278842907661fd443d86ef0c2e079a214c385071638f416d8c190a6a18e40f3438381da143465385b5015a1284363844f0706236447588df11ca224c43687911e290e0e05684a1019a03b438583831fd60e141c58e3d05ea1034214444f93c23f2c4a34429870639ec2818879110a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x276c028800907560b54038801113b603b463d801113b603b4061814101ee014404089c91156266c004870b07561d1c2478d1312320d741b98e3d125e037405e842913e6051427885210a221bfc59481130bf20ebc3f987f514d61ea438d8101020e04dc32880e700ce35f20a2c7470aba159c56985430112028c738868b0e021b4c33440bd891e1d1c0a0853b017a15743fa86ff075e044e149829b0d1e17cc48840dd8d6a10a44f940bd8f52153406189c9133614ec2ae84f10a42144409b8101020e2ca4073806b0bf22a0a040c0ed0012004402889db070a0e2c71e80dd12960b1c0638747091e032416d80bd010223c207ec40d084902f63a380bc810302042478747129605047b18f71052617cc3478e710a222d0206ec01113b601440768965123231ea064c94b13da2c540c98911125e17cc56a40bd86c6256c79c8e7081030b6c3a3863f06c230ac5b8870918322ca2038c8f106ea246404586b513e617642088e470b26368c63a83010a7a2162028c01113f202f4076805113ca053403889c9001202044a580c907663fac2c288f101ba38f2064c01100e2002405e838b1c7a032447880dd85b6129c77e89530c4e110c6b740c9871638f416d8385002202044a580ed00a201c400480bd07f227e44f2814d094e2724455899b1f8a140c38780c11cf624440be8f57110a3bf42f687f50fca1ebc4a985a7157e044c080844308ce1a9c2bc892f01c20acc128834e810301c400480bd07f200444fc805113ca129c07680811a4e1fd443d8efd12a612ec27880d50dde2ed442c86171a6d02060768011001201c416a80bd010224444fc805113ca0e141c58e3d07b224bc14d8cb10fea21ec2f280c911e2140c0c886ee817b03b4008805113ca053403889f90d8e2724455899b13da02f44a580dd125e03f41d98feb0fea16144788f251c7a2bec58a892d07462164188808f12220c2477940fd802203b44cd88ab139227e405e894b01ba24bc038805113ca0e141c582f5126a38f205ec011017a24bc16a89f900a2279403881451fd603f20a2c011017a24bc16a807113f203b402889e5029a129c4e488ab001210541c2838b1c7a24b41ac88f115ea30ac2818e7b122221e44428efd109a1ff47d08cb1100a0a4c020814503ca052409dcd7f13e502f600889f901da01444f2814d00e21b1c0048ac519fa221448887fd062e04ec1da82930be6207405e413b802203b44fc805113ca1b1c67e8911062e00241c2838b1c7a25a477181ad1d15044e0768011139222ac4cd814101820ee4176829f030501460088051001201c42f289531a822c62040c3f90bda06bc2d18da10d4e044a028c01101da266c45589c913da27e4040894b01ba24bc08c80710d8e01440c0847f11e204ec71e8585059610220c0c051002203b44cd88ab139227b44fc8081129603744978119001201c458a8cc311e2123c28f813b1c7a0c947c787db026a29ac6b8855e8277147c4968afb07463bd4500895c80a30044076899b115627244f689f90102252c06e892f00e20e141c5838f071a38f449688f10282030409d818107723d8c02887f48303004448880ed133622ac4e480dd125e23c415b80090be6123c060814102321b1c1d582a30122024c0c08885111e307459384f10c2e1a2432687110a76056c2af41818fca1ebc17682e7020e03fc0cb82cf09f608047fb413b8022252c4f689c91156266c0768b150436221426d40dd875a099a040c01113da03744978071001202044888317034e04ea040c2d50022037449780710302174400889f900e2020471e80090a9a129c4e4899b082a03b463287f510f630744b08e630a16204440484cc830300444fc807101ba24bc0da80811c7a002425386c7139222ac4cd841501da0dc4478814118ca1fcc3fa87f70fce29ac422887b0f3230744b08e630a16204421b88030f920a0c0c0826f1ad215ac2e382148303002400889f90d8e01c425380dd125e06d40408e3d01da0dc44788c650fe629ac141864d0fea21ec5938617183a13c424782690d12092412b8901030227cc7418d570f461aa425186151651060600889f901da31943fa887b183a142c4cd89c91cc6258421b87c91022200c3fb87bf108a1fcc53587e700e2129c36388ab001210542b585c71d6634d40c042838e261c5c35a853b13e63bf46094269802227e40768c650fea21ec60e850b133627247318961086e1f2440888030fee1efc42287f314d61f9c03884a70d8e22ac00484150b86176469a89f30ad63acc0c0408180e2004406e892f036a0b544fc800901da0eac1ac8ff308ea2bd407b83b30fea21ec60e8b27091e13c430b8149105e002c0d08221057a098c02f8ad301021a0c21641b585aa00240088385071638f41ac8c2b1632052461e86a90dc212dc1f98b2882931e8c3548f35179d05161ac8c3d105e1b843208b2881bb00444fc8ac5110a1ff403880ed01ba3f741d9891102820c5c55488f081bb00444fc8ac5110a1ff403880090d8e03b41c58e3d028a244418b8aa911e2050406e83b8828b0a6c55783b900ca04d40a088f101a6147c1ad8126827717cc15b80bc81bb0a4c2f98f89017b0b5417f820501aa3c9a038c01101da276c63d801113f201c44ed80bd00222724455899b01da037471e81b51296046406381451a0a161451b82cb0276) (ReplayFast.packedGroup 6 0x13dc282825703ca09540c88349068e0a0c0b38e390ffe21842408249099212b4254801903d22fac144800b011e03640aa8994803338e43ff88070082092442a88170f7602d410780e105ae3b24374869d0d320154009800101b2073479c81110212006406f87950f2e213442285b30b9a16240598173044e08a400789a9011e122c39a85668033004c1078043002a006412187cd108e163c05982270452003c699808e8167274c4148cf51029015640b877b016a015406f87950f2e02cc3e5822c84932fb44f2422d902e1e0c507806d02c6090c6f889d282cf0b5c1378257069208d412a8283016a0d1c253888511021dcc3d980df0992010c0b381e917d60a24307800b011e036479c811102120b1c007416785ae09bc12b8347041e059c00a824882cf010c16b826f04ae0d241a3820f0322095411a80550eee1dfc3ff806d0bf21b241218dbb02fa059c301864d0e5608b42758227001e03cc047807902120b1e0548487091626b2141c2d704de095c1a3892505ae09bc12b834717d608b423d881c84df0cac3c9835b11ea28e447842698e6a1c9212bc6dd04ab24544f482e313f5092600c824282cf15b42b88167135209241288915175226da124c6f3121508b618082159a8e274c39b872483d307a471d890a83d3188471d88eb106a27820c8c98f185a268a0c1c35b11ea30b44754085870a09540c187f5010a09b41dc4183818600242638256810b0cac12a850901860e1400484c703ca095c3fa83b9010a22143d78101020e047e097809316990216004838504aa030c19584c704ae1fd41dc82930f2e0794264850905ae296c58986ef0d8a1a6434d86c9010a0a845a68215030604bc1ac810101be0d1c3d387ab03da07a4023820f0166209412484530961021628486ef0c2e060406180f706560e14253822d023e0d64583819101c204043d5882509620f4c3b088110fde1de41ca808501be099e00d805484af14243d4887b0202296c07086c5160e24cc4948f5f15f908b649788f71752248208fc35901b2047c1164255870a0024263821b0b0e01240c18a8b05ee068447d8d4684a31cdc57e424983022c4c0b48a0e84373fcc024847a842b266c4d1898304131cd457841e5915622bc4528f5d17e106d639b8bf08323187c16b8183173227c46a48bf113c1060e49989290dba30b20c0c6cb17b1059e47a88eb1c9223ba0a4c2d104262c7a0a2c05d015104b618b8f86823b0af432a411b9bbe168206ec2cb1bca28da045cff10eb900d61fa80348103032c176407199f61ffc0968f3e801301c402880110012020406e892f0c8a022c6cb857701db179458740dd802203b4004805100e2020408d89e5029a129c372823501ba252c04585151b2e261c73980c1166a3dc206ec01100a201c404084a705aa022c2938d9714c23bf44b6408b801201c44a9808180a201c425386e50022002404088f1130e022c49783771032241c3788a6107e601fc6de408b8022022c4f280ed029a01443728071094e02044c388f113da037408e894b03263e3c71e86d705b61c1c73884a3130a3ce429d838504110476008808111e201447b5807081bb00444f280ed029a01441ba8363129638f40c98f8e8117014400880710dca129c040898711e2022c48c40bd8d42163a045c00900e2014400889990e8e045c54b4081802227b403880510dca03b40a080810116252c0608cd71c7a02f406e892f1282365c615838519860aac0be85de81bb02f400889ed0102022c4a580ed0282030466b8e3d00e201440c98cc3070a059a05ec01113da0204045894b01da05040608cd71c7a0b6c038805100120d844978f71032617cc56c8293029202f46cb86fd0dfe182c34340bd894e3bf425c8e5f0239022e008805100e2129c00482d5017a24bc1b9808b0a4e365c5308efd0d6615fc79a8b948117022c48340bd85aa0044076814101ee014403884a7001202f457a8911053606241dc87f5108a05142938d9714c23bf406e4149894e3bf4534414595ea2444673814501161c1a0a2c6171ce219b425187a3096e355c1f189f30b8e164205ec2d50022014403884a700121054385896506ba0ecc71e87f30d9e29ac77e89cb0d6a1c5429d80f1082602f46cb86f901bb1acc2bf88591e6a2ff205ecdef0f460fcc5308a86810300440288071001202f43a3848f1232020450640c980ba244205ec51d01171aa45988a6080e3002400889db00e217940288637017a23c404586370e8e2844292853914c22d2a05ec0090022276c03885e500a218dc05e808b81160464074894a817b00444ed80ed0186050407b800900e21794028863707561d1c247891914221a3c3428fa90a72167c149817d04aa00ec6d280bd12960de45a986d70fc628245a5876f0fee13c428883af02022ca41c280e11d6d02f60288071001200442f286370e8e28442cf8fa900762c2c42c40818e8e39c437f8b4080e300444ed8051001203b4040807112960b1c3a3848f01922d4c50487f7017a23c42928c690ace15744978135075e044c2a18e70817b03b400889db00e2252c02882c700121d1c24780c916a628243fb87e114321f8c42087db109a031c04089ed02820ebc21489f301be15ac1498119008602f4497863f0d1e1a2c2e185f30c9a16b40f48910817b2b5c08989110c2e17cc5f740718022)) (q (ReplayFast.packedGroup 6 0x4e71e89f313f214240618141002610f4226846708c22f9c21285c30be61794206891113da044c1d787f30fea1f9c42687a910f60cbc19885af026e1bb42ff80e704e202ca089ce3d13f214244cd88ab0186050407b801307560abc089837f1b02097c1078233065e058c3f587ed108e1dbc7e98a1c84cf151c6b289f9032203dc1d582d30d521b7436d8e3d1652122426485650aba130c4d9846708222cac0ad89f3083e02440518c230c9a099a169c5471aca27e40c884a715fa38ec7248f1d074a19344f98091092a38f426485650aba26cc55a809d0136099c5948b3d081a0c3c1848311151a1eb448882d3036b19ac0da8dae85a715a44f9868f0b86179427c89ed0b02289c4278179108a097c6c6892e84cf1b3428480c30282004c21e846117ce10942f985e5081a24444f684f910a6213c3fe87af10f60ebc09b82670dda0a64073861901650b1e252854701e213ba15ec2d50d66360412f817904650abe149868f1c7a0abc51a894b125e3cec56b89ed0bce2442157c2d5052628d4497829b132e244212ac63d1d5908f6244865d0bb6117c3948685156a08f20dac5951d4e002c515419183220abc0c881b504aa0af210dc363074a0b6c10d4255898e095215ecc7b036b06d44788f1319a506d60c885471e4214940da8aca855f1cb466e427d842209f20dac6610cde28042b1419183222d8c6784191832206d2155c735098e3d2206ec6cd01b909be249808e8323064434a8cdf1296031c13787f51eae13c4141c73b188509be00983b3026a1cec24785470ac906460b3819080830b5436e83a506b60d1c545847b02da0102134c3a50625079651986e8832331ec004854d1eb6151c47882d503220e9c5fc8a01145a01d42898b290db207920c8c19115f908f6233856283cb1c8c32c8fff0a463482009c23d001207940098db313f5099e0a080c3020107962638009047a099c4a781e5047a00244fd4267847a002453f89fa84af1484124c649159508f6263800904920e1411e8b7715fe09560878bf684a32b3c3218ada84930e1411e800916ee131c57f89e4847b004c11e8009098e2e4c67986b8847b004c4fc422d8e5e339c38185191ce1089e51a8077011d086e392870518723d8438186051ffd08560e4857280af0b5402b41e98e5a29fa039c07304bd033e27f81008027033c0048013129e27ec26381e593d207360638009094e319c3a689f10d8224545ee8e0f091e38a42f784110fc22e144fb40cf819e06d62638c7b094e1cd45788e6882e7123415e8d98819f033c1c281730d8a1b7471e8c55141221fc37584f10596307c35481910e6e151c35c8e5b0e5215742db841c83231b6436d88f100322ca20c1cf570fe905ce1c28c2c819f004c4a580cf0d5236e472d40cf8026252c1c282508167266c45589c91652113454240138012004c0b9406f85561a2a00cc73b0a8e122429180188027059c0098c7a80331ca42b186611401004e00980191c7a0e241c380b3070a01bc18c8dbe80df151c2a680090db21b6c45589c9165224447ad844d09121ca4330808f01221dc43be807511e205040618d6b0a12221426487fd0ee61ebc2ae89b30772037c08384670226011c03740759402148c516401381660e1400986ab062e2e943548c7b174e0f5453f871d0985015e18b81e3165225a440e82af091a01d402b82ff0152033c0af40139c6e27241c280b30d560c5c75f8b6f03c6006471e83870db21b6c37283ab1c6e023c4b488ab1652024440e89c30026113417f80b5019e274c1bf81411ad6142411a8db5110901e62a68e371eb61b6c36c8b29062e2dbc3558ebf0466078c2a3808f00f225a439482af103a270c07b8075028a0dfc335825e80f31aac75f8b6f0db21b6c71b808f16523bdc47882af092a055403c80a883031cec3f840b3816600240b9cb81001232dc4fd40b3870a059c0598c7a828b0c5c4b4808f035a3b72059c009016503ce157814481930a4c14d80c9015102ce2a6805480330e1400c89c90166131c4de40b3801206d44e8408589d603ca024c75d01221daa020c0cf10f9006600c814d028204d41c28009010a02cc16b8049068e086c124804104a2161a059c6dd0dbe1b844f4893311ea3c0c57d85231a1e033c4104085803205340a08009070a021416b86dd11ea27ec18c831306b62a2c17e803702d62082042c23505ae0e140c183470492010402a8319062602cc042410997d61c92059c60f1b75021613481088033131c00c8509018602141c2800902e60ee40598a6f0fea188430e87a9104621ec083818114b601a4362869b032212c4264880c82e7021414d829f00321424061832b070a00240f28257032205cc0c08a5b0dde1a6c11e8959020e1dec3d584c90f32209406f8267096105ce1368509018622143d78de10201042661889e4816714143128a6e8033131c00c83b90fea21ec04282d7070a002408481830165059e39a8a7e82131b1436e86e913d227ec3108c6713e102ce1a380410492094402acf5b15f901065c689fa8033021414d829f052608d40048019098e09bc16b8385094e095c12a824906920d1c14180b516a2010400582270452036404780ef02220424007848b0152010c06f8797104621ec37586ef0d36185c67284b080832fac10a401984de09b4149823505ae0e1425384f109fa) (ReplayFast.packedGroup 6 0x1f9c3ad8785066a295c2b68c6c812b0e241c3801b122204ac4a589c9115608d451b8add0fc60a8c420809482cb1cec024407b8a9a3d6a024c01313b6244400d870b00921b445688f17021a252c4788361018238f403d89e5198a006c48880490026276c1c286d10e4e1c94250854902ca18d430786650c16023c35982b517aa01ce0d4807282cb365c1248b2880f71b4408683610e163c5c12b8a0d0c6a2ca42a280f1082501e606085030301012600d891113f204ac4a580130092050406080f7056e0eac03c89e502be140c09481811c7a0e1436e82db0e4a1c9c78e86590a922ca403d848d02e607f40544049809223c20a2c2cb0d9a0ecc3f987f50fce280c43d832f066228dc50b8ac30dd205942ff80ab09ae03140cc404980362444095894b009e38f416586cd133627244558235002601e44f2814d00920ecc3f987f50fce280c43d832f066228dc50b8ac30dd205942ff80ab018a3512027c3a502890126009891100f227940a689db0942006c15b812b1296266c4e488ab046a0e140a28e3d070e0e240d586db0db22ca429486410c4e26cc02780b5018a02e425e840108b61a2c3308859011e058c024404f85962b740278bd08357006c4888385028a38f41c483870256252c165801300f227940a689db1336272445582351e3a02441518cb115ba1fd406282591406385c71789ec828b1b7416d835f11da19040da412b8026276c57a82d5062e069c1b882ff11e202d406a814110b207445b78385054e010c3fd80de821b3c2c33a40578be606ac1fc8c208037015c39a801a80ab132c490401b80ae043435e831f0036244c36886bd063e12840878a7519b6149c28a830919fe19645ff401b8036015c35e831f11aa0c6447c80c111ee29d44868c010c423db402a410d8026015c570890881673d041a140578036244402b872f0036244402b801313b61b4408a810d14261c945e280b2821b1b4425082d5062e1acc0598d970afe3cd4630405780ae27e44788141125e004c4ed89c911561c2c1d58f5b0a0604344a580c11eae06043fa83b9053e0a5c0948b4d025e26843d5876f1412220c7aa4129958628ec51b410d95ea0b5418b837f1d7e023c36e83a505860c4c5b7814503f23cd417f40c98a8e15742b080a502b5015e47889f9002601e44f2850313b6050449783ab00ae252c0608f5703021fd41c283b90526132c4d985f30192254c4f686211e120a1a064cc390a6a11745f3407993b63cbc064810d07a9015e250870b15ea0c5c1bf86dd074a26ec03c8b6f00ae358208acf370ce9043632e85471972359411e8b288193151c1418d65163101565788903048e060c487401b8036015434a890b0e6a2bc4575409b8a52145c7b9405595c2006e009891113b624bc00d852b00aa185c03ac72f1595015600989db00aa252c09489ed00ea27940a681930a561b4404d8e3d142e1f845048a190fee1cbc380812b070a2fe41d786d10a561cbc3808e71045a32e42a4865d0cde104c4f98115021a091c06489b2825739c439786d10255026e00989db0a560d8c3ec40758026276c3688731141a1cc4368809b1ce218b4044854500e904a600989db0a5608ca02ac37515e9006e49789110e1627e40f7894b04ce27b4310819300aa006c36286dd055638f202ac1930c42004c4ed899b139222ac278851f0a52145c47389e516521fd441e814d025217e465883b317921bbc14f8297169a04bc099869d0d421a8c43c888510fe13742aa87e5108e386c6ba858e8037244449789f903de252c13389ed0326188400989db1336272402a814d050e1f845048a1910fe1ba471c86ef0d3a1a6436585010b1e20441f18803099612fc1f780b500362f42143c1930c42004c4ed8a4b1c7e0bb4350887f016a211c1434055925e27e40f7894b0326188402a82af9c7a1b34155cb23142d01561d289e50e160152133c91113f207bc4a5801313b6099c15586a70d521b1436e86db0db238f47a084bd016a3bd451b819f1412169443f8a5c84cf004c4ed891113f207bc4a584f10a52145c59482671c7a179c61d8ac302fa170444242ab9222004c12c89da84cf244400989db0bce3974133427190221b2c4ab4267894234e44dd412985961b343748b5710f2221414f82970fce1ff43f28129146e285c3c380c501723fd212cc5e71cba23120f7c01303de276a12ac4a10bea336a119c6d11ba9081e31081cd8326091a0cbc1971ca106d657d8347087608747d982588027002400989fb1702004c0048cb7039a253a079c49301e506460e4816880eb280403a82071459060e39a8ac68027060c155801283071a54009418183060eca009c0130e7631ea089c49316e5015e16a8ebf18721c9432c8057011d01e62a680550dba01e2009c01318f502ce3828acb1ce212942a484ef0e4e0cec078409b97f20602009c013032203dc0048b7704aa026c2a38d651db21444163409b9b3a0e945d54013832203dc1d585471aca099c34b86910d2604644a5809b0d521b7436d8b29099212242b2855d098626cc234846708222cac0ad841f012202240518c230c9a004a04dc2670232252c16a86930d221a5c2a38d65032203dc25383ab15fa38ec7248f1d074e0e943268091092a13242b2855d13662ad404e809b00262ca42528a8d061206d416a868f0bca0af4513837f05f5))) (q (q (ReplayFast.packedGroup 6 0x24dc4a882cb113a25c44b580f5016a06f409482e710ae14043ed8a090fce29ac43f811d12f2398c0a58c5911f904762bc8a4281eb350c49b8951059603d403f8857023a31dc25185170971047608e8125998e1f7a08ec57f02fa313452182b7188103d64a882cb10ae03d427885170a521f7c63b817d044618bc13140578302350c49b874d1d3e11b403d895105963a84068807d0bc2047418f86b711fa03d427885170fbe31dc0be818d00ae25e207ac4b901ea049208ec735179a0afc35f83d50bc6262a03dcafb06be06d442b807d00f604742948af6823b31dc43486df0c5e04741304181830206ae3a68735063206ac5e68ab110b906ae15588ba830324dc3a687351d3e11b474988bb12363a840c08bcd0bde3c0447e81870e1e23743db897b03ce25e456288491f7106063a687351176060474f891b1d4225bc23681ab12f2262c562819307aa221443f8e770fca211c47e82e50d4206620d5c4a105b6199c0d58575052e1aca0c0c29f0e82254448d8e9f1d423a4c62c88fd05560a9c49b8b65141221fc0c088a116a90aae2288e92854f2a2c0b1847a853f1d041bf837b12363a7c7508319053e25d45e68ab101a625bc4bc8d850c422b140be887f108e091c15f897a853f226c45d42978dbe1ee2143c4930d1904c61c9833102621c52141c357144509d628a8efe84cf0da45cf42598596292a124c147077102f63108ac5110a21fc3f28847017a0b920dacafb036908a6114834684670024116c9df0383004c46941bd92fa06f44bc8163126e02d40be85e305da282443f81c11d423a7c1338c1d12de13c412c89fe838306f44bc8b7b050506f6119822d02c600dc0be8583037a070414f80dd926e035c1bb80dc846708cc0cf8979050e25f2116c163126e09244bc803702fa0a5c0de81c1053e08b406b80dd92fe23f405a889d12e225ac57d88bb12a22f8c3ed8a090fce29ac43f80dd183a398c22584570295037607b897717c6282443f8119094e25c44b58c1d1cc6112c22b881309aa03742b5897b152a25f20a5c1190d8e0b2c12b8ce909e6205c3b3804d02962f4212bc391065e09d4389422d8dca035c12b822c853f260445d897d1d3e2bc44b784cb158e25dc1ea8d9e852f25f41248979050f0a1c0b18937006e02d40be88570336246c5e08ea10c4230d459342879d3e2f02124c97d02c624dc05a817d05da282443f8249050725bc133c8bb0996319c4bb424992fa3f844bf824904b227fc52384f1183a260212cc3f90d5a128c78d85390c5631da124c5e312f908ce01b8856845b14ac53987090daa29420fec03701ad05c6293834a82c700dc0be82f905e23ec417b8857034a06840b6817102c6246a0e7c1430491058e4bc885702c623f406988dd117602d444e897112d608b44bb8143046607f44a881cf12fe09262818248839f1b940e782579d4225f20fec8bb12ee23f40fe84ed12fd07f646e81430c42140c0fe86e1069a038408087ab0ede211c44187751cf625ec4c084a30c8d07f673f81fd18ee2dac5aa423390ae058c47e80b509e212cc119895110ee39fc36286d712fe1884376887f108e1dd44bd82bf12f908ce27888bb11ba25dc0a188fd113a25c44b5823304923b344bf42498c421b3437688850f5e1ecc63f8a21047b084414a82408467371c540422d91f625f20fec6df1cfd07be21e84490c95073e38487050daa348a0dfc51d176e28320dac0d110ad06ae2f1857515b618ac31c883118ed06662e58d8c830b179c33f418192f225fc48d89510c42281a0bcc1890c4233f46af86990fea21142c7407980f2034c57b41739cc638e44954079894201e20b2c2d510f901e60bc837106b614a428b852b01a601e471e82d5030a1b640b286b30afe0f840c08199122224bc4fc89f302e627b20cccfd11b090616594800d001e361451c81be80f30b540698c1500f1060616a83171e1d05e616a852914aa12840bc80d308f6216416a8a550076034c5e94179839e32220b9c6cd076d059636c8dec828b1b6c27740f5894603d2095c16b02de0c4a08fc2d5062a0c4a084c18d03e9025e0bc8085069d024e36e81091275012631f8c16803f024c024801f0e6a2bc40c1890307aa150204ac2db15f60d7c61487a30a520aca049cae1003d01ee28b8f1e80f312ec62284b880af18cc8004049803e1cd40098fe5003f0124397801e809f03dc078401f9222266c4e488ab003608d44fc812b1296007c0b289e5029a051471e804f00f223c200fc0490e16007c0a68f5a803f27e400d8911009204ac4a5801313b6266c4e488ab0e16007c35486c50dba1b6c36c8e3d16520e1c1c4807b13ca024c05a80c1018a02e44788529097a3d0420089ed00ae3b5c69888588127007c36e80951c79007e4fc801b122204ac4a5899b139222ac385816513ca025c06085031eae04a43fa83b904da007c4428b1305ce1f8c3b78aa3023e268200fc26d01821f943d782ed05ce2a8c4d082cd003e024c0978e16812f006c488816511e2013c71e8389070e27e436689e50256252c00989db133627244558095018a02e402b8ac30a0213cc12c89ed1dae358c3ae849f030a3c8a02bc0b9018a0b2c08c801313b624444cd89c9115608d443c888511061f9c3fe87e5107e0ee450b82a3012e132c4d9805713da06140b9843515ce31b419a41738ebe) (ReplayFast.packedGroup 6 0x11467b28ece88730de43a482c10c5a0df4343422582920892193c3c70dfa0f3a09cc38902720eca145cc05079d02be1e583d1058a301200dc9e50232279c00d89d505162c940578b928517006c7c989d483cf0fd42f4859e8037006c0048e990012012664a89768037279c4f48b930f3a2324024867900360a2c0f38977064e007a0f3c36d05ea11940f343279af223ac0608ca7135a014c06dc2cb17a1006e4f489e71726012433c88c9125232544bb801b01b60e3c5bd80dd13c1036e14d89ad01b629d44f041b5864e1b0a024c9e91cde10e4024839b06ae06d2024c04912ed10e61b08c1703ce18d4232404993d2232400f8e6f11d60304024828b14ea24a44d689e10536271c02985cb0fc21db4084428b841227a204ac28b012909fe1e5827f169110d61108afb1cfd059642f80798026263403c886307be0f6c004882102ca10d429580d709750596004882100f2059443140798012208442c8013131a10e442886e508760f6c222831900f236fc29a8dee887300244108013131a0f7c1f0843b07b6111422384bb01ea02d42788129087105963688164887326ec4aa4435887611142238859086a215c00980f5131910d63968c9488532cbc1e642bf8cc20e84394414b8b52052a0d5c5a9057d027e2d4809e803306ac00c42398472006220fcb830031094612880188307060c00c441d958e0062209ca95003110467cd801883c316a40f0440f9f320062205ce6d003110262c9801887e7373c00c43d98f6e00621eacc5b00310f4e56d8018876b323400c43af9c8e00621d6cb9700310ea67278018874f2f7c00c43a39aae00621cacd5500310e3e5d78018871b2c2400c438b968a00620edc1db0031077e0ef801883a7074c00c41dd83ba00621c3c41100310e0e32f801886ff198c00c437d8cae00621bdc57d0031075e0eb801886f3176c00c43778b5217da1b1c5d300310d6e2ec8018869b16fc00c43478b7600621a1c5bd00310cfe2dc8018867b197400c433b8b52160219cc57b00310cde2ba8018866716a4334432b8b520f52187c5cf00310c062eb801885c718ac34242b58e7a1c9a05ec19301790a3e31082e2836b1b743928727036a2fac0428344836b0b7c042834882970a3c33440c9830e2c4200cc9f300320ad45dc89e28033233415a89e312f6004c00489d913ee006428d850f02962b2200cc97b001227dc18082b513c60c3c064815517f23a2450081b500322b22064c2b513c625ec00489f706020322187c97b001227dc15a8c5d13c50c0615a874d13c50bf6368839f0e661c9a17cc39705b60d1a17ac36d1e150ba61bb8a64858f0e241c38e2d15850ade2bc82dd0d650ad615b897b058e0ad2173ca0910fe2f5a171cbc70ed2293a15ac2b515e227ca169ce1905d900ee01d842c858f1d3c4f942bf892602242f9868d1d1e044a15ec2cb0669026608c8098856f27cc00489f70e6a2bc415ac9b109962332151c2a303fe1daa159cbfb07a1073e0c481ce85570e4c23940bb80fa02ea153c5e91b410a7e43a8d36852f1bac4b386e88527065c70d426581723a42131c03112f9097e08c82cb0d9e295a127c1b11dbd08e62ed8e6d174507c60f88fb8822b339c08a86d31b2d08963678331163e038c0728a1e844706640f8c621156d079e3688b04837f1b6475d8724837b1cdc2a38afd1bde1b645d840ad87f602b20dac6d91b3503d6007800d07b60f7c25b40dd8536036c00982590fc228643b687db109a064c16581190ad6171c7c8858d1ae634d40f8845303960fbc40087d10fa6120462540db80a60ce202bc2e9049e1a845e1403180ae00c201cc7430e5a0372018c6bd00620c6449b403181ea22ec01889750992036a018caf112de2f0447e81bd0072254416582e50fc228642e58031158e06fa01ccbc111fa06f401881b511ba22ec06082ed00721f844b78a19099625dc63389790b9613244ba8a95037f25ec2b58a7b0b1906f60c680f4836b22ec01881b50bc6175c2f783d512de13244ba84a1134a29dc4c586591da106ae32e8ed0830305f40c98a9f0419052e2a3873b1ac904962f28ae881eb25e42f181b4813f027c04484931da500c601880db92de00e602b8af0806300c44bb84cb117500c60a5803101b6319c4bc803100ae2a5447d897b0ad6171418c8bc1126e23f40c684a11572147c06b403181ea25dc0188c6712f100c6018814b126d00c6170812512fe160c015803901ea25dc0d5896f006200dc00580b500ae06044ba80d1152a22ec4bd85c5036a17c447e818d00a60bb43f187e110821db450c81f5197a3ee414986171236099412f837d067a0cfc112858114c6037c11c8868836b015c35c4181899222ea092c0f512ee00e401b80b5024a052c0c08936835717bc6d7418180ae2f0478988bb11fa25bc0c684c905da25d43f081bf152a286430b8cbd12f5052e02b8a7e824b25e458085e30b4d03d645d805715e22d5206ec46d130101ee2f18c2080af060445d8e9f1d263a8402b88dd098e25d40d5893718b21c3c47e817d031a25e426585e318420fe44b740579d421d3474f818100ae350c49b846d00f6254462c84a1126e0b2c47e81250fbe13c407a81bd01a21e8c06e811d12f104960be818d12f2178c610811d191d03d6165812480af06046a189370e9a3a7c236807b1d263a8445d80571a86)) (q (ReplayFast.packedGroup 6 0xfd4201458193b6100e4d984c9119d06d65498937036a252a17bcb7f00120bdc133897d16fe00240b286d50da61a9c5458d850dee0da41ba85a518ee100c06c42f782ca1b543538943195e252c2d085e902e324f426488b682cb1b5436986a71e8205c42d286430dee003c006816518ee161c5cf8cae82e305c417b434b834a10ea17bc6d30daa3d042ca82f70b36003c0b288570b0e31e41b4834b0e122e1c6cb434b8e8a298217bc34b0da61b547a086a90d4e167c2d185810dea1bc425e82f70d7639ca2cac6d50da61aa401b800d0a4e12f22c9cc770b13003c006816486971b4c36a8f410d4e0d2c2cf85a3035e161c657434b8bd61b4c6cb834a81af03dc06b45878da61b547a086a909761a9c36986d51e820b842c380f70b1207f42d245898da61b547a086a90c861bd400680d70979161e369882b069516162f189da8b031b5436986a70b3e168c32186450afb003c7a84491892210922b1cdd90a7f0ae41e844e789ce33aa1ecc8b50026246a18bc73d05820f220f4c49102b2006a0cec317033a07445b78c0517f6017410141bd870e108a028c1bd134e158c02841bd93920f6429f893e80a307a40de89c9099a1cd4028457b86b6123c29e8387075e02b4211405192e201444e844b789be139c25b4575894236b22b4c4890a36150a2b3c49515c50d8e1b18337161d15862a280a50a8507a64e483d903d21af2238c51f1ac9119623284710c5a1c0220dc51d0e1107a618c893e837b272420d81bd127e15840f489d08ac3106c0de8561127d1596247868e8837106c4e881831391158e26588c28837106c49f89c90ac300245c489708abf34fc0ac8b2f0abb30141e4455b86b6156624785578a8215360ac808f165e0e0c346428f830e0a3a12bc6cf04ad04c63678130816710f40594093874a024a0dfc6e5037d0ace18d82b2857f1cf415f409b8e92026a0aec54d02b905862a681608a6b153429a45318a9a14c2297c54d0a5d125e2a6849682bf15340af454b8a9a152a299c54d0a65006e2b2801a8a8f158c00d45458ac2006a2a1c55d003515062b3801a82b3056400d453d8a86006a289c51300351446288801a8a1f143c00d452d8ab6006a24ac49500351246248801a891f123c00d45258ab2006a291c557003514862a2801a8a3f151c00d44898912006a28dc51b00351476290801a8907120c00d450d8e76006a282c51f003505560aa801a89f3149400d44f78ea6006a276c74d003513ae28e801a89d31d1c00d44d78e62006a266c751003512b639f801a82af055c00d44998e86006a245c74b003511d6597868c88e70df459f409b8e5e1d1c04d44718d521b4c36a846486870e1c1a1441b93920f661ec81bd11860e3c4d384cb0827104c00d43d988361cd43a7809a837f3a545d086bb0e8606fa0dec9c9118606f400d84710136132c4d383d90c6111c60de801b118611c426589a688e327241ec8dfa837b06f420dc9c90e6e1d4423889d0837b272464a88c3139225c400980091372274435c8dbf1b3e0cac20d8309037911c6004897087b317bc4e4409b84c608cc00489fb01360c0435f801b11a60f645dd438d85920b2c35986e11c7906fe04d8263001227f4004838d13f5026e04d8263001227ec11988d305c206fc4db85ef08e227c41fc8b3708e618e433e8f03085a128c4ff84bb0a2e3cca239c3f91fda3c642bc8ddd00f111c6131800913f606fc4db8233021e27f45e684a7134622bc46989d1003615ac238861f0c320c7c48a818d0b8e11cc13282e503fe383c34e82cd102203143aa84f30df511ce0c6814d0fc61f845048841143221fc2c6827110061ed41f7447184c600244fd81bf136e043c4fe8471031a171c02b44719e0224520dfc263082a0cac0048233037e13a44f841bf882a0cac2c1898a81bb140c0608c368137098c004801b11a6026c5dd40498012012204dc00915e227ea024cf171cde24cc06e8e3c8037006c4f284730839006e266801b14ea279200dc9e509ae026c27589e100361b940df847112be01241d286dd0e4e128457b8549091511c6238890b08ea25140c6811909ae15ac2e3801b0d9a0b2c50b87db0fc2295c50c849914f216320dfc32b1316135a04dc4ad016a13ac19589ad13c215ac238890b0b8e135c0c682ed0fc61f844208a190b1a0f8c4f288c9192a014c4bb84a10d7a262c6f783070612037c0df809b194d13ae57889e489b70d9468644d981aa39e2024c3a50dba135c04a804883c30e940f044d793aa232463d84d70bde2fda26bc9d5119231ec0098dfb12ed134e33b8a5288e311c44bb831b13ca11cc51244d186ca069c25444cd88e62792238c471119112e616a8dcc89670b5418a82fe895f179455f41d3833a074c1bc8e44895b251423a89e489530c84555448d8bda2d9a245c4bb08c214d2134c2db04d1012649489e500922322243c7bd108a3ee2024c473003629d435c89e10be20c042f7890b1f7226b442580530f8622fc14d80488903075c18d82c10f5a301411c447f88c2117421644799eca12ea239ce930e6a11ca23bc6210dcd11d60b389e900123a4c53f4473801227a2238c00908e627a200dc9e508e225dc0048b93003511ce0f1801e88e3279c4f287450037006c53f894488db18dc1d64469867a1c8a232c465019905d60ba831288af1b4c19c837d0c29) (q (ReplayFast.packedGroup 6 0xf1c6028f8700ba124c0198a4d038504ae18d83110791036604d81148143233c0ea831b0142317c26385da8143028467684f68143233c0ea84c70636176c1e78c050586337a015c0a5011d002e48882390016276c01580a1119e337c602831b0f59026603585e08057002c4ed891104720c6c25c88cf0056337a030c193157500ae5ea85f31d79002e005891104720c6c25c81d7119e00ac4fc80610132028416e8bd508a2102c193852b02ba13aa050c31b0625026618d88cf00c2026402e820306261ac416e8bd51eca00dc25d40998636026418986b117aa314401b8ec081330c6c189831b17aa3264628406193f2252c18d88ab13360e14602839f072e02444fd8e3d01361eb41568115136623c41b6892f00c227b42f3863704161a3a030c0c1059615ac0c985c505d600a42f187da8057002c4a58911047212e40eb806100560e14602839f072e028404c815909ee12542a04099925e0c6c04c850311e20dac2b1815300ee049c77a8eef0336134a04cc92f1de6024404c40a1872e0e7c18d892f180a3bcc048838509e2026671e82cb13f61b1c5ea86e5023222ac56188790fce29ac098832f04ae1c4c30080870f923e74761402b80c224bc18d83130d622f540d48203005600bc25d406180c227b418d8c990bce0812030c94b094e046418d88cf1156266c2b586211de238f416586cd00c2210c42588470fce295c3f2887f1e8a1bb406080c50172135404c87890f4211f41098d4e80c3252c0c9856b0b0608d418d81cd0b1626cc2e182051d7a0ef409581c28017207411c82d512220c6c25c820300160bfc2408c751a99002e11c89110972075c005831b0406099c69682d5119e0674778811f00c20e7405084d109520efc1b38651188e08bc17f84c109420362328c9b305aa13244ed8efd0982052c345864b0c27119c5df44c18afe184c35944b992222fec11c4481953212e211cc97d0472233a205cbd510de00dc7eb43bd863630145fd8be483af2444467823912fa12044d984cb03ad08e6004801f13f5075e1bc81d706360b0427b85eb08163af411c83bd10b2182c204820b0982006a327c5210a22151a323c0e701c616fa322c495015100ce0198888888f111c222843b0a6a03d2321c32b0c731284261463197f21c9a314c1e70a8d12362478684836306c424645a1866e168230ac0111a49184606a843a8bd70c6c16085eb09ee0f222f5c4f70bd5154e4fe8aa5082a160c24c85528c1f015c30c8a03108a21ec1728e531bea01420e0c621038111ae054868f08d6020a116c5290a2e3c0a0c7c18f190107060c98056809307044ef804901363dac4a741c1809207044194049809208b44c04049809218b43ce836f0e0508b6307852b0459183e024862d0f3a1c0212ac48f0a81012602482551229012630789fb0f3a33644a78c6912660124469425584aa0ab44c042558c1e1e746e481c113be09544fd460f8a323eaa305cc05181e023a013c4f71b1d0096013802505d9154e27585528c0713ac38045f785ba20822fac495011d17c618480aa82ab05540474441862a11022f6c52108d10b0e16181aa8bd730140ac82b28bc71f9c11245e181ca039c2ec45df8712370a261c51f0985177653f89da85730e5c1ac831505720f222edc159011d1616247857d8a7a150a2bdc5db1a4915961ab8f368a9b0d540ab83cc88c32cbc1e4445b8e9e2e2a220cb2f06a23a5a1e1c4cb118d0c7e3668a3e85ef17cc2b240ab8a3e1c9a011c02302fe11042ff82bd065e04bc055875a82db0cdc1be8c3b166e18ac36f861502da3d92171c6cd03e106f6247835b070e079c0de85410856301c74341e789ee15320dfcc3b1b5506d6251850f13fd06be25083870af6130a05bc0e5016e0402024c09b009228540b8caf1136d012604d8b7d021e27c44db8171083a014c14d8049117e23d43de80c11406271a0b8c9811d3e32520b2c2d50d6500e61be82e280231b945bf82f70bb6004401c81af0bd606d418f81be8073176c5bf801105ee00e40d28ca30072176c1918b588073059401c858502ca18dc37285db16fe004474d89750da61b545e586a70b3e2e84230845b0e120f0c347403985ee00e40d181710bb618dc17b86a70bd23d9a0b8c03905ee06dc0d18fc910bd00e617b86d50da615f40f3817102ca176c5bf8011007232542ed8b7f002200c20f3c5db0c6e1a9c0f345db96fe067c138c00912f901460288270844b0144112429780a20a5a151c05105450b1e02882c6807f014401f41cf80a2073a2ecc051141d110602884408baf01446b145d580a23e922e9c0511e4917460288ed68b9f01444ab45cd80a2385a2e0c0511bed16fe0288a8487e301441f845bd80a2216a21bc051086d16ee02887568b7301443b045b780a2205a2dac0510ecd16ce0288786810f014404345b180a220422d7c0510ed516a60288b4c8b370144510419f94c2067c0b2863719de106a2cacf7513b514e64d983f58996233a0cfc16507ea0bdc4ed836d0da61b540cf81e30afa1a9c467853919bd161e2448540833f244453082f70362067c21d441b8916106a203c15918090fd65da82f78daa1b4c2c18d1f02ca2dfc00482f707ea00e42c386d50da61a9c2d285a10e1217a4230840680731d1401c458787ea1a9c37b85e30b410fd60b286d50d4e276c7398a610b4a) (ReplayFast.packedGroup 6 0x8e41d28ed10e4e196404082750e0218f4162408180121e74469821b1162231c0408af10fc209ec46042398682232c1918c251166171c2b580090f3a233c45c8a1b064a185c3f087011432163400488d304722ffc32c8275118e0f9c2a843418012234c52388ce864f0dcc01443239d6a233a18bc6d30ac90216385808486270c4c46740938d3e12ac24e849b01262aea189c31311761264004879d11a617c46e94313893232520f3c48f06b6079a08dc5e70235008e2808022847308e446742cf89e2150a0a2c51f01e503c625280f102890b162a48ee885770cdc0b24297959a00a2037c503028e03dc03783f4851f18ec014406f8012234c3728891117a082439a8a4715c2230435c841d119622cc2e1832b0ad6128452f854914fe14ec35282290a6a04640c68ca9051e119c22e860f0052213c41e806f0aaa193420b85aa84e70aec1a983cc84b70ea42bd8fe904b509261628688847f27c4004897884030df459441a38d8e11da09dc37b0276358209ec51100db1474594403d89ee2c8200bc1a300510056007800d07b9001e6c88a1680070dec1f0400191b6061c14d80070002285c7c58a3b0005001e01e829b1962236c1d88249030e09cc00388810fc238e44e382e5002e0b3c1668b1309e6140445e85d8800f00f40c387cf047e090400a84590c3a01b43c0877d0f0622f41008d950b761b2c14b4001807a0a6c1dc813d11b60ec41248187062616cc2d787cf0f8a0004003820105ca282443f800900050c4e46d829b077204f401e818707621f8450b80090b51000e1d883b9027a00f471c80030b51001e2d987c5000e10bc2e08af28007046450b86cd059636241634001807a000c0008017002a0bb43f08a090f9e21fc5798e39058d0bf608c86cd07ae0b1a179c00906322f345dd42c3803e22ca15fc85f00f2215a159c365064631bc5c384cd05660afc0d9843b088a023429a42bf894e0c0c68182be85670d9463785331a0e0aca15fc0d5088d0ace21d84450a5d0ab6247850d0a850a9e114894a850b123c2be846484ff13ac6f7851f09ae297c20c854284f728646394277984200a212dc011082108a6101894f001224dc1148064847713f437342038e6a1af410188b7099608ea03dc07b005108ee45b823b04b5099e15d802884b7080c20a87351286190c20e424f890e1d9211dc013063a24da11cc3090d7908ae1a980288453080c26588b6841702c424f4203927a080c49b80090412253a102c503028e29ba101c93d03f30c7422d41f797d608ac142834683a313345c341cd86da00a20e1ca0910fe281a0d6c70505ea20aa0d5c0c114f906a613d827682931b3c19881490bc1029e0538496834f240c7c889ae833b1b7c16f822883370fec06a84ba832f1d242758558830b1434238418189161c220aec09b0af504b636486cb0b6104ae13f83c88227128423c40ff89ee0bda079c73d057e176c2a340d99a961732052c2d514cd02860ee837b06b60d0a04ec6dd013314340554093832e16c2042c3870a96297a030c339068101562f482a708de0bcc35f4029805224bc03088b515e20152039c0d1087501962668c9480c324bc0308d87063a24ba030c92f12360f64004892712661cd435c83010bde190a01dc28d062500ce28a86d50946336a015c515167100a649787350e9e24cc004891a8017244425c823900160754014802b0bb600cc0d381f703f206b418d84f7079e0acc6028367092a11aa019c2391222002c0ea802b005207440eb88cf006638f42f5826713f212044ed836506ce24bc4788d6b10fe211c01d89ed1daa337a01dc621156604b44d9402b80522444015800a806700a416a891104720c6c1a889c280570744467881d09023bb2014c911001608e425c81d700520e7c05089db03a2075418d8c5f0e7a0c5c52484a1011e029404e802b006617cc0898f8704b600ec0e1403392960c6c05089db0e7a0e7c18b81d518be2924250808f014a027401589ed0ad6233c47880c1023207440e389b30b8a25a40308549010a019455e864d0cb216b459488530fca00cc497809303262f8c71e403386a600ca032c6d10db21b743908b29181a0e02030c1d50636317c39e808f14920e7c18b82fd0e4e359436d86dd16520e04019cb690c8201ca015c5e7030a1a3c10686370b2e26ec1c040299222075c25c8239001602844ed81d1119e00a42f3831100560c6c4b4860b0d5e2d0a015c31b0bce093c42c402993f6252c0ea81c7063622ac4cd89ed005600cc4fc809b06de0db41ab88f1125e38f406081930d9e2f8c3ed8573005226cc0d5808e80b701a404c40298182064c5f187e114321f8c3b787db0fce0b2c2b585c5039a00a4030861b08a6178419a833104760e1471a80fe806707540e3831b00662bb427b85db06220f3a019c31b00b600cc02ec4f70bb60f3a019c05b082a27ec02e803311e1016e60283bf058500ce4fd85f30636016c1618ef9092625a41e2803280bb15ac455899b06aa0dac71e892f158a18840c9887910fe112c2b9825f108e031405c847d0b1e1e24218875480b70c6c1d580c11cf622144b4860b0fca016c164818105d500ae4a589fb13b607440ea831b0bd603644fc812b15da17cc02e88f10182050c73d88850f5e2a8c03280f3078e25a402d83fb005610b2079cc05078203ca02ec31b1492))))) (q (q (q (ReplayFast.packedGroup 6 0x7dc126415782ae01220d9c00113f5069e1928e3c8343099c1e6418b89ee176c014417f8916180a0b9c217057905c631c827f0655059e251843081b3285c0c5817f1a12342c06c411d83720d2a08ac57901d9043e26b860281d7035403c8ec68007000c19f409789ee156a03dc4f7015d012600088f080830004467403180020452011c01704710066597854c800300040208d5d006200245bc80011aba00c4004807b11a62eec6ae8023000200c4004801911ea234c11480c100f60534457810f13fa060c28187f50f2e04a42fd8b8f077209b42d48043825e037c4d081ed0f56282417640238632010200cc041063200046ae8031001201045bc80430fea21ec50180011aba00c4004804913fa08a403d88d3134622bc0ff8019149e38e434e85ce8033010403d8d5d0062000400488af134603dc02489fd0452010c3f987e70fea280c43d80230cf20c2400c402392c60b2c3668a17146e2b0c0118a06808700046ae8031001201244fe8229023201ec07b88d3029a268c4578d2707720e1413680971abe352c00c8e3d05961b3468582a30b661f6c504879f0fce21fc4b182fd140e17fc2fe833514ae02c4075401980023574021823f003200c4119800905b60d941e082851e7202ac11681b71e8201cc1ef84bc812f01046ae8031001200045bc404380f635740188001001201240208b790466002425089fd11a6025c021822902c6034c53c8178808727f44d188af0085025e1198009094227f446989a3115e1fd46af81630452349c6a58385099626dc3138f690bee02ac71e83251412025a055c365050a3ce42c4409790fe398c1634043940639940214095829a32c456c87f50172010e501887b0526010a03dcd5d012e058c11480ab00f613b40008031001208cc04a891513e2104c57885c7031a15ac4db805309422ae42828d5111e9025e2768001012a025c6ae8031047e0024119855302e1025e2098097015713b45e04097812a01ec276804100020c74018823f0012245457889b700a6093a04ac4ed14e901ee020800111a60024037c31d006101060208cf900610106000800911a62f344db84cb0081010e2e88f2d0259010627686bc8067010c0844019802e0472000c2090156059c018800103420f0c0b380310002082405584c50341000639a8a7f0e6a2f0420e80191c7a059c0188033094e0824055820305960b0c0208891118222f446885c9000201bc50b817d184a01ec08e8dc480df1b3416581190fb628243f387f710fe177c68488db1586281c2d785b50a0213cc2db85710bfe295c10583348003061c14d82e50fc228243b687f7000207d2020c73514ea00cc10180ab02ce00c439a8bc10586006471e841d041219cc26586cd029a0b2c44f8983135e069c0c683250c32174c50487f510fe352c16383b2803300cc10480ab02ce00c439a86dd074a006416d8c270e4e01045238a7f00de025404b8b32812b0e9436e809480df080c51e814d003e357c65f87f5018a02e4501884510f6293c7dc8173059a2c4c45389930a0201463ae805080831cd400c8bc10066082405581670062230453a88b30b922344465806f1f7206241db8621108e1a747c0887f149e1bbc1018041086901be1d286dd00de02544584033841202ac0b38031010200cc26581a08067082439a8b7d0da21af4250803319b60c1c1848527184e3ffa0c1c0c11f7502ae104818301560c2454d40ab8e6a0cac26186a90155068646080131355025e04b833a82cf1cd464a416386321af40b181670e6a08ca0b3c74f0061058e0b3816304f200c20b1c1a102ce11ec71581631515068618c823503420c9c14b82bf01aa06cc18142359712068617981a1088e10bc11a87a2885f0bcc0d081b302ce215a179c2f3053e2a2a179c2f305aa112c6c242f382ce0b6401882791f2d059e217800902ce0bcc469444b81aa3b0a223c1b303420f7a21acea911a110c6354829f08160f741ef442f89da29fa159c6d305e909ce7508c94805309cc0144235856600a20fbc23503ed06b60d6802888333fec01444179a5200a215cc2b90051104626d80288817136401443dd886a00a2174c2e90051025604a802887b314fc01443c798de00a217ac2f5005102ee05d802883df08d40f7411d823a00a20b9c23502e504360868028844f089c01443c59b0200a21e0d00300510efe56f8028877b2bec01443b1987a00a21c0c7d700510dee6ff802886e73744014437190e600a21b6cc8700510dae615802886cb30a401443618ca600a203bc0770051087e10f802884a7094c014424b849600a2154c2a90051020e11a808286bf18d401443598c6600a21a9c2350c9501f603e80288443088401441bb846a06ea117c235045d0986130802880ff01fc01443438c9200a2118c2350461097612e8028868308d41c043238c5e00a2162c63f00510a961b08028853f0d6401441a1834200a20d9c1b3005106de0db8028849b0934014429d86d600a2142c35f005109f61b8802884f30d94014404d809a0a720d4c84d04f20a540e581a904f9087610e8028804f009c014427b891e179434742758bba250a11cc29f005106561fb8194810f021c152421b89d612841424081919e33dc4678741010222ec004818311a50206467808119ee22ea040c8cf19220d0446580090f3a234c19188cf184a) (ReplayFast.packedGroup 6 0x17942508fb7166e05c400a417f82321b3416583d682d314146f7414b864a282443f87f70fb60b2c73188db05fa0eca093c1890ade084c1688d1b02d207ac12040a7814e1a12036c1b31eb601b4671406f824e012201cc001119e01bc00089ed0b8e00e40bf897d03f6052c0cfc4f70379052e01c80011dd901be000803900de1602074c1c3146d01be2e1806f00020e1c2048859066e0f541c383fd07a6168c337842680df05fc131806f063a327a037c17f04c600e42e189db00de33b40a584f701d2123c666815d8a7a006a0a5c48f09ee176c597827b0d1a18ac0a5820281430c5427b855e813f124c6eb406f807201bc153803913b605fc13185c30b2a0a9c46781b3013e38f40d986c7072e131c00cc4f7091e006459780490d1e142430b828f0dda28ec4e3409f919e1b1c62a8a0910fe364c27b848f165e1a3c30b8ccd0dda14f4167406f93b627e46768044807305fc2e1803900de25f405085c713da0fe459b821b04620a9c04f89f91b2e057204fc3f9085a254c0f18237036608c41fc8b370112027c199811b033e0a3c15383f9166e061c10f8b290a52012438788ce843701bc05085c713da170c01c81b3043608c61128a99041108962bc81a5157d086e1fc8b37090a2ca424782a7035627e410f827702fa086a10fc2a7030e086e46782a709460fe438780490a2e12f405a8ef505da15e45048b0f10fe3eb20d5c51502b904ee0d582a6814301bc01c85c3070e04ec1ea8383011e124c215805901422162046c08d0091083e1538b150e1e012447082ae83b705bc77a82f103f901be0bf85c300de1afa0b5c359082d00e60fd817f0b86078c00082631fb600e40ed816b000214e20b5c3d3080a168419b84f7007a1a1c13381bb02d60d1a01ec3830bea00f20edc1fb0b8600047ed8bf50073000401c8539023505660ac8644807307ec0008ccd09460a3c7ed8337136605fc13185c300721acc27384e307ea18a433787a30a8a0d1c0ed85da807307ec7ed8337007206cc2e181e30592083c10d85a302de2ed425182a7037600dc25e84f10fbd086e6f481fa841f05f40c385a3054e10146c141fb800226cc2e589ec807305fc2e1800104c63f6c4fc8749008a0ea431b825b07fe0df40538038833f124c12441978a3201220c8c2db101d061628b804882ff00240d941718a362d1a0b6c1ed15ed055608d814504ce1a1c0008b29091e12540b683cf011e160c10f829103f605520b6c14504ce123c2c180010bb6087c14881d502ab0ddc0ef408b84ca0bb4062808a828b00044be82710366233c00989db028a055408d8001030a15a45944155800209c40a8c51f036505160008271036625f42908145119e004c4ed850f05590516000811b04e206cc03681050c86276a08dc00109ee09c47ad41058002100a036c6db0bd90116000806d0626276c0228cde81f7238402440f184620a42049c0010d1e1a2c1bb8382808b011428884e90b0901b62748001008a14442bd843d043615d2025c06d0366011e0008270808b01b40d9800104e213a400080450b8639c402582c101e21a3c4d984891652298421c817f0b8a011c4f6404b800239c402285c309d22444025809313da172c4d981970379024e02285c309d200042bd819f04a213ac59480fb081d012e27480010b8e3f6c4f68b2f04f50116049804b008a012204cc393013103ee274815480cf0c241e6404b89d213e41b78f42808b024c00080450015011e316843f0aee046a022c62d0da605fc00089db01f627b402283e3166e17944d984c906250116274862d0da6282c153817f0002276c06580fb05ea061c1418e3d17c61f843f188270ede1f6c3f382cb0e061c0427889ed1156266c2fc83ab00da06cc258869f09361274022804b044a011c1c883931c2a16fa025c067020e04fc189404781c61f9c15382cb030e0004455899b044a0e4419685af02da06443ae404580d21d8c08281070096011c02280e302a2133c40487b081f713a431686d314160a9c0bf800113b6032c08c88ab133617e403681b3031a051471e86cf05962f8c3ed87e30fc21f9c4138a1902e21a7c2b5856f08ae083c197833507220e4c07380e5047212c428380fb0bc216fc022876284730f9c1f583ed07e105c612f84ab0b190556247835b08e50516274831681e7000400540f185820bda049c0011ce22ca400084e908360da415383571c7a3b840248313018203cc4ed851d06da0004274857b13da064c16582eb0fc2286407887db089a22ac4cd806d0366132404985871366097c2b581e681e7106c2748ee106d214740bf86a90d4903c62b6861b0b15026619783310422191a036c51f00da03c427480f30ace2c0a036c06d00021444738406d81e21b44036849515c60262036c0f10002061427481550bb6193c036814482ab0ac461740f18a3e1b4427480f1092a18c2078c6d1013213a40c28bf9011205c411c854702aa0e94274818504722b2c0788d2282e305c4009831282e31b442748469000205c44ed42398a22147463b423584660ee434e8dc0803313dc00c42338dc6293a069c0d3009108b639c81b2842f0004488420b8c7206ca104c4a11e190656211842b032a3a1a101c28d023d07fe1af858883eb0a7402441ed8a0a01220dcc31d0769051e0a38cbe82db15dc31b830f08da0df422b816d072a)) (q (ReplayFast.packedGroup 6 0xde55082fb006e345a11cc4f109fe06a4384423786b60a1a11ac7490c2908ce16d83570691064625181908463007c153416d81a605b203bc0770091089e1ad848c814f0c3c07680a6843f063458b8e4c842b143c553421383d605ba106c4a10c2615d20ffc16703fb05440be41e1828e05ba07bc0f70a6106fe07b853482b703dc0ad412381ee0d02041c0f70105012609180488243048402441bb84fa01220d9c513009101de03b804880fb01f402440d181a201220a9c153009106be2958048835b0d5402441ab86ea01220d4c36f0091067e1b3804880ff01fc02441838a520122077c0ef0091044608880488217042c024417f8e160cca0bec723036505d639381b282df1c940d9416b8e5206ca0b4c4ad0365059e1bf81b282c30e840d9415f873606ca0a5c39f0365051e33081b2828b19640d94141867a06ca097c73d036504a639781b2822f1b6c0d941158db206ca087c6dd0365041e0d7819e81ff07340d640dd8002339a06dc2df07b9036616080fe818b15dc0b540bb8002338a05cc2d702cd028e0008ccc813b058c1e2407385ba05d2034c62d08ad012e0008e70808713c42878e7d063d007e021801f0756012a00fc14d001206cc0218069003e0a6c0c38ad9016a004c1018af9001206cc00f804300d20124060814680a300044d940438136025402880430092030428181290122036a028c095029a026c00481b3003e0a6c6af8cbf046608d43fa80c501720b34312861d10f604ac0488050808701cc04d80430026080c04e8e3d050a0ef408380bb07b5027604d8043001206cc0098203014602ac202812b013a17e406c40a3812a053404d80090366045400f409d812a026c04e8ac30a02281c4b185830b7901ce04a83ab02be053404d804307c600240d9801f0026080c03980ab02f2037405181151c7901ce039809b0086004c1018405001206cc36c84491b4a128450240738136010c00481b30026080c039840501b102ae00089ec80e702541d5815f029a026c02180090366007c009820300e6037408780a31c7a02ac08ac091029502ae00480aa821f025404d804307c600240d9801f02f202ae7ac89ec81470b6c1de80ab08020f6a039c0dd012a0eac0b080a30112057c0a6809b008600240d9801f0026080c2508e13015a16244d28463016a01cc08b8cbf077a089a06ec09b012a00240d9801304060e141d28d271c7a1fd416586cd013a280c2508e1e81b33d0425186db056e111204ac3ab0289010e02180950026080c04e8eb91585027600481b3003e21e4442817f0ffa1f9406c8091800222aa021c0090366007c71e804301820124048814d013a13c40838d5f01ba08ca083c0130406145c2948589001206cc142821281bb1fd443d8b12813b004c1018095097d024602180c10092025400982030a0a12fa021ce3d001206cc04e800101ba00240d9801f020e1fdc65882991a4e0eac0f182e1065222ac0a68cbf1c7a004c10183a505b609a40ef81dd011e02442d4804300921c340554107801206cc00f801304060b8450484cb05da26cc0be838b162903761d580090366007c0f182e100020ca4455814d197e38f436e80db00920a140f040958002025206dc0090366007c0c187f51962349c6a582990b52010e0c187f51a4e32c43cb814d001206cc021801e812b04ac05a80090366007c0098203020e01240a0809501ba06d44d98053013a036c71e409d874a027206ec0b50256041c0248095001206cc00f82e1028e0a3c26589b30bca07f42d34095915600240d9801f05c20eac4f68b15028a0bb404a80dd0fc6282466182a105321b24365876f10fe2684796812f0b7d041e00982031dea02d400481b3003e043c71e83bd0536271c50481070fee32c2087c01304063bd445580b5001206cc00f8a3714121fdc083814d0296132c6af89ed13660a3c08a4107802605a4101409b800227e203ac521036501a600982030da201a428a800903660b1403a406980d216241a1852701361c02034c10700d238f4024808106be00240d9810f001206cc0608a3714121fdc68a83850136309a095c0011335041e15280990b12002410981b28133149c20c406985d20efc0ff405b820201a4083404d859604640008045133622ac46780c1028603243ed87e30fc21f9c10a876f0eda286402d857b13da171c2b58d731f22188c02681a90c2e166c03a870109ea06cc36280990b7d016e4cd88ab09e2365c08081070bf2016a034c0690bc100e618a812b023d00d62448eae805f083417f802f1b0500b62e1821f07f22cdc0b7857900722ca42428035085a00b421d403982de15e410f83f90b8600e42d381ab036e0f820d5c21f07f2170c01c85a7037e05bc2bc81e3037637741044039837e0a9c0d589f9051e061c30b816f0d4e233c10f83f9036a00e425b8eeb09e2239c3fa8d5f12fa0e7c15a416f8b86087c1fc8b370072078c05980ed095e2ca414786db09461acc0b782311b0606ea118c6db094600b401b842d097a19bc33e8f06843f00e42e18fdb066e107c19e83a70166128410f8b29166e30542028e84843f2a341868da6837f00e42e1821f094206fc36d8164837f2ed40df421f8d4e1abc19b85791e6a08247ed40b3887e02ca10dc5490365084e1d2836a840700044ed41eb874a06ca0dec50d036506d60da83f9091e) (ReplayFast.packedGroup 6 0x34240488d4b027216bc43f88470256346c7ef8bd710fe211c68d88850ffa04e46a588790d9a140c048812b0b1600fc5e386930d3e03942ea40a9821e0a7c20580b903d61acc1d883e080430104131801b029a004c05580a919fa0a6c0c486211abe05e434c8a6f02561fd428087cb108a04b41228199100600841f740a98026080c00f82a701a606ec04e8a88807f1b340a68b57140e079414c82a1110a21fc1c485af0f86211c68d858b0eba15ac01f818e8037006c552815b02d203c200dc15b0152006a03bcc5300ed01b6291868a808704540b3816e8073146c2c3401b82b605a4055801b03fa24444fc80390086110471e86cd076e056c0a5811f03ba017654c81130965010e0ad81fd034227e401c8151029602ac310891102d20a9c09d87e1143232f40a0805c807307f400d81a102b605a40558151029600e430b826700da010c247868b028e05142ed85410a36143c594406d84ce05a40aa40399222056c0b48039162a0a9c06082ed0fc228640a580ab197a01b4133815581ea050408b868b091205520a8c1fd119d028608080e10689006e0fe801b13b500e613c80388037056c0b488cf099226cc24781510a86028400d41a182b605a40f481b303da06840ad815702d202ac15381fd122227e412a81fb038107f6105815a83d3067c01c41b382b600044ed88cf099206cc4d941bd815626cc0fd83e7043d06860ad815702d207d40a581a0836705440ab816903d2006c2a281a3090606cc0ba8115165105b602289f882b705b40fe81bd02b507f613181f78462080a0adc1510ad207f42c9850f0a8a15840ad416d84c608d415381f702da080a11bc31311a107f608a814503f908d600f80408463004c02041d583561c12092c12f06b608dc22f812481530c6c054814b02d20c6c2ed81d5186603c2113c48f06b6089c01d855684270c6c11641c5835a0712105c169192905fe0fa831d02fd0126077807700920e64129834483ff057c0b740f182a203c203ac07501e105ae1ec840702d5075e1b48749007100de16a8315006d07160ab84288363023c0a983cc832b060c03f806e81532fec0544039829600e20bfc3d902a6099c2ae416b87920f2c15485da82bb034c68641258282068c03480f481ef0b5411840f5828204bc0b740a9829605a41e740a18bb60584050407b8326300a021c32b041500ee2338001023600ec59486090c0a010c1098e3d09e2011400089f90076028c4f680bb0d9a010c2338b290c12046c00581f103fd010e022800113f200ec05189ed0176185c2788271003226cc07a82a70326065460185cb03ad00ee000803b04e20064054403b8366138c26f811b008a00044fc8617024a00ec0ba82a703d6010c71e4027938e002a00cc045000227e427b861709e2123c01382a701ee028c2f281b509be138c27289db0b2a0c7c71e815d03d2176c1cc8b2f00f61a34363828900320d3c48886af0362247a07bc045000227e401382a70c2e13c407b84e309ca143c0f78595063e38f411581c481ef00044f6804513f2009c153848f09ee119c30b84f101762ca40c986051806170c23a40a98002143c2c040a583e2002a050c4f70a4a03dc2ed407b89be138c0ba405d82a205aa013c4f7091e00ec01385e508e9009e00a8467008a081c05081ef0a6e067a00ac03b004e0c5400a4027891e13dc23a4015891e13dc33d8015003601740f684a1004d00560da850f007605f4247846700f60c8c056800d002a0a04212407b808a02941a9402781ea066c0da846700760114292802706a6020c3048607091e13dc03d8b2f0d1a02a417786b2815313dc2478b2f079e12ec21080a9180903d607a84f705c213c40228001020a09d4287800b000227e400086c7014627b44d980bb0ad6088a07ac467008a03d40bf84490a6e027a0bfc17f061e119c0228353040d05fe18a84f7007611d427b86810a5a125414540f581ea02963038609014903d6287803b08ce01140068015001e0f841038353061e0cfa01dc03b062a18143368467047e164a01dc045000208d42338605165219b427084e306a619c433582d5057608fc02e80a102fe03d401d423f8a1e07dc2ee42358c0a119c0008207165207dc2878202840f09e405041f780020104009897c83470584047419593f226cc4f682a703462124103417d8be6123c27b8a90824b06f40be405d89ee052c1e7805d0a4a03de0a3816a81eb30141ce83bb092a05fc34640f1829605d204fc19f014101a63538117022a005419f40038e92000c55281410057052c0b740038e9208fc1ad812506ae07340158b2d013e0d6c1d18069001a00540014069867207dc034409f805604940e68357047e1d242248b2f046e023c0ef83a3073a03c2015c23f070609bc1be80f7024a0da40d4823f013e18f40ca80f51bd600ac1fd80d6832b027c31e80f7046a08fc1ad824f0329027e1c1823f06b61d2404f40f7847e011407b8515010903de09281a9047e0d6c02283871812301c07b4125847e0e1c092419588463a1c21541258e920494188830b08c1049612686d5047e1d24092824906b61c0c1a6866f03290936126823f06b61024127c387047d0936126823f06b60ebc1c3800d090a0fdc211424d8002216204fc09f011d092611f80450e922d7c04242418e920a9c1b48030847f00044d983f50089))) (q (q (ReplayFast.packedGroup 6 0x187c0384037872e13dc014813501bd00be00a806513f20734245802e806308ac1cb836b031608741b0834516a200c201ac6df01b500c635486e1019900960068009004900be2758f30804b098c032800a8043372c25a8dee803b023c10e8344802b00540108031007e000401b89db003a00bc10b81fb01560624012804b00a20244095800d0d8e1884250803509e2143c28d82230dda2f1c594856d10f221fc3f388470b220f8c1f283e909762a6416c80611c7a05241c281dd023d00d627b820d0aea161c24485db165e024a017c00106420b041bc81d315323b1425d8ec1005d00760128001006e276c00a8031007e003436380ab003a085c1bb81f109e213dc6f78575165e00d201bc105002b00c401f84f7000201344ed801503ce025c11380390a1e080200ac025006200fc000804d13b6008400a821709ee003436380ab03e213c401b404f89ee055c0f68254809b00c401f8001001a009436380ab009614240528106809700c401f809f004100fe0008271001900de12a85db062a0e7425087a300e607646198164802b00c4022802102fa036400a81ef0c0a02b46f7403180820244095800d0012098c01080ab0002009436380310a0603cc0f884c713b60c5401b8e3d06a23bc47a981dd153100de055800d158a22143d98621031231fc43f88470f5e21e453587e70a06050c09382ab016e073c05f8759047a16ca018c00d000200241318021033e00c40ae89da806303cc010800d0012098c0cf80250d8e02ac31080010476131443f89b3108e3ee41ad83870812013a012c00d0012098c01082e101360da41208749006e0374000803f0da6326a010c00d0156002413182a703260094010803100821c3c0324031801a008436380ab0c420a9c012819302560024131800b009600c4020813b0fc228243b68a1910fe1bb427884fb0a16025c02881fb00a6346c6b981f3117e16c414a8ce08063003473d80311109012e0558fb9109600c63f280c9119d0086006800904c609cc010809b054e00940558193001a002413189db00561d2400183571c7a0134005402580960a9c01880f3015618840c980910256003456288850fca1ecc0208e6501163e1405e81c104b21f1c16680250b961d542198455048a090c14a821880970004153803101e6012c006800904c633b427b80ab0c42026471e839703890266006800904c60b2c08381bc80970a9c0798031094e02ac7dc884b0fca064c2ca82ec806300340048263013606a401082730057276c3a480308043026c0228013898e0102006c0130042003404e837a8037045c10d8174801b0a9c025802b0182003400d8503028602ac009802101e6063417687e30ede0404070814b0132006c00680ab031a0b9c17640999c7a043c115814e80f3042c1a2402b8042004c015807880f7034442c402b80260c74010801303ea006c0a5812f04ce0f340a9808f028e00ac08b811501762ca434584850a7101e60fa812f04ce01e2025c0130096004c18e88ce809708b4467400d804200340b180a913f1003603d800d0026012c64a89f8801b00840098749154a073415980ff01322d7c006800f07be0f6c06b84ba80f701ec4ee8f7d003501ee101801b098e0202035ccc10b61016e0c18b28809f274c686404b8e9e1d244fc4021815602e43108041012204ac02d81890096004c00d812f028201ec71e86cd019e013c28181430dda2f1c43c888510fe1f9c3d787b3108e02dc63f8127195a073c34f80bf00421d7410885af01c60cc4081813300d613742eb404f802604bc0f4804e819f012c0a0801300b6033c0fd40b98096004c001809a80f7043c0ff404f809e004c3a7804b00360104265838f00a1013e027805b054e02e44fc801b0a0602ac310804b002601ec0fd8141019d02e602580030025013e00980ab00960a9c027800113f202e471e810f02be03d2067cb2f024902e631081c304b1016e10b804b0026002c3a783f2809702e402d8013003602ac000812f13f203cc067804b088238f2067c12f03d101e61e4807907a102e602d80a983ae004a03cc1530345016e05582a700f2016c00085c7038227e202dc079054e004c00d80ab009e000455287490b8e064c08c856b119e03240a180c10fb61f8c3f0884d0ede28646b98cad0c2e188c0a5802b0c9a16b40e4805b1c7a0d5c119803101c2033c4ed405b919e03243f1876f0182050c455899b009a016c11c89da809f004c00081a9154a1d24027814b0056051464d87090ce206c203cc2170026084c005404f954a1d240b081e0807f1c0c01f80dc8097140c1714021848603e419a40138026007600081e30015004e10b8021003a2a9400d80ab04c6007c009814d054e080c09480a901a600c41ae84a100f21c04025821b009d01e600f82a7154a12840b281290172365c0a2857f02de0e141828051033601e2069c01f054e04a453f40b9864e058c086404f809e13ba054c1ab154a04a40ea8703007f065c02540218102007610b809b0082006c05582630042007414d8621040900760098203003e006c153814d0156024409580f702c602a471e8bd7110a1ff46a581391a12132c00e803f0b86171c0a083951366007c153801300f23bf40cd401d8b661dfc5eb88850f5e140c30c861f0b7e039c081801d134100fe0a6850317ae22143d780b70ffa) (ReplayFast.packedGroup 6 0x4e03d80a2801300c401481f5002e008c01984a3030a185c00484bd1c7a02d4074400d8d4e1abc0178ffe80070004001400781120a9a001c0071366233c001878a800f003420a8007070e077c0ee8859011e011402c8490801b233c0018eec801303bc024815307320072001c00100120204006801f0006098a004c009008e27e400588cf0112004c01b802d006a00de0a5807f00ba045c07a4013801202240a58085006e004c0b48ce300860264594806b087500de467808900120214049861719c6128c0c881171c7a1acc5038bd5110a00dc05087e500ae28dc05a80c1009d0026004800304e1002602389f9001609c44678009014e00f4016c187005a021427b803b00fe02ac04f89b30946014c1c682e50fc21db40f981c7068e19bc2ab403d84e200d6042807f007a00d403e40a7801602140498617164e22143f28b651c7a064404f4009919e09c4004802b0127024c5764035806a0e547b24089919e007c4be405d810a02cc0a0812f013e029a027c4a103ea021408b818514ce12f4054804f07b6099c0bb825c808f00341148301192d0036153805d05aa011c006405d854e0b5418a8097010a128402e804d03ba05ec2608025169e022411740059a720012053c0a7000902ce0598004816305c400240ad818a0012055c1b5000902a67a68004805b00b400240a5844a0012051c209000902860db8004813f028c002409d86e6001204dc27b0009026620b8004802f005c002409786e2001202ac0550009024e1b1800480230044002409181da0012045c4af0009021e08e8004810b0cdc002407f861e0012011c023000901f61d6800480f3281400240779a6e001203ac443000901ce5da800480e33404002406f92a60012003c007135101ae1c0800480d33ac400240659bba0012030c96d0009015e2d18004809f1664002404d834a0012025c5e5000901161fe8004807f16740024037880a001201ac59f000900ce2d28004806315e4002402f8aee0012015c28f000900a61fc8004802b17a4002401382d2045c03a400d800a0cdc1878141016601a45334009800a13dc187828f04ce00f434340078b06001600680470026001c4ed831d000a3b944ee4005802a004c00389db02c608a40798005118d001e006804700120c740038041001a011c0798015006e0a9c002809a801300540068047001227e40e680130055002600a800d008e00dc15380f3119e0016055818d000a0024387800c800f00347728046800b0034023812b000a005401481af06d9001604d8041002a02ac0798029006e0014153818d000e38f40188028800b02ac0798015006e0a9c0c680350b8e015c0488015006e0a9c004850109e602ac0798035001a1ad42b586c7008207d430b8619000a00bc71e4005815616c401987db14d61f9c21b87c90b72004c00a800d0596095c002825e806b004c101803501e602ac0208015006e0a9c0c680071c7a00c600a80370012003401886170002083c05d4031802a07d4017c39706d6000401781f50062099c03d8221068a0444130403581e6002402080290996153c00a8037054e0024006809100a200d40dc820f010900d608c80090a0213cc00686c7015618642d88f3f110e00ce0c682d3148100c60198195030a2ca2017c1f502a6099c1cc808f043a01e413040058f0a001405881728053080c009c01300110096602808f03b2047a004c009004a080a004c00d0012098c00a8029005e0034004826300620e5c0148157002a07d413384f7079900c600588cf006200a40558e3d006a011415380c7146e00fc18f4045801a0024131801503ea02745cf4035919e003400482630052055c00a81f509e213244d984f704ce123c1e6854700ee3012019c06f024201fc03e80ef165200d442c402f899a05fa014c00d0012098c00a8033045601140178509001a00241318015006608ac467800b01860e5c02582a7162a13dc176818b00521f8c10e81350ede0282025c00d0012098c00a84f7057100be006800904c60054019822b005e0116266831d02d500be11589f909161b5c017839705f2176c1e6836b049604f40c04033815638f407980310a1200cc15380cb034e0c7c020803f8fb61f8430b86190c3e132450c8051001a002413184f7012204ac055818d002a099c083848f0ad6171c3458fd304be193424d806a806700540068009040e098a018c237008a0034004826313f213346798cce805f1b5c1b04025801a011c017804f002a00bc01b82a7006238f401280410156063406082ed0fc228643b687e30ede1f6c42684f7012204641d58267091e00fc278850f00762f9c34585c306b619342b585ab0b5a163420681cb07c610940258032807f123c0c6811903c6025c12a856b0b8e32f42c6861707c61a2c25f864d17b603f42d5403189ee08ac1cb816b06d60c74018818b06c20854438402f802a00bc153803784f2058c2088315078e2a62017c015005e07b40fa815709ee099c1e68397180a125403b8546805f02ac012818d03f6003401786c707560054095809100820144060805305da1f6c3f187e114121f9c53588410ede1db450c887f021207cc13580371c7a012c28584fb007e15ac12381c91e0a18642f0843718d60af201fc2cb0156063408c803e809704dc043813f089d00fe00686c701562d7473189610262)) (q (ReplayFast.packedGroup 4 0x4c00788cf09921774001800d0966002c0f1800905aa0c5404b800509422a6406a80b1004a018c597808302b1004e00484f6802300144d9400980020022006c07300073574004816d000a1604153800f119e030400484f7000a26cc0058053002204d400187dd004d000e0018009165e001419584a114be02c429e8b29001a004a008c00f001213dc37280030012001419584a114be00e429e8b2f1652003400980110246019c05740138a7a027c25080ad013a2f5406b803300f22bdc306806c801f233c00289b300121e2c00181ed02ae13dc002832b094237bc57b8a5f0042150401c807b0a7a12540478b2f03b2003c04f84c10cb600fc343401185b601d2004c539000b001467b800919de00140148011094201bc0518d9700e2076c0304005800a002627b804b091e2cbc34780190afa027a002c1f913f200240098cef0052128403780a3033600140b284e3037e1844233808700ed004e677800900de028c00982a7119e002c00b81870e1e052c025812f003606fc04f8e9d08fe019402f40178012028c025802b00ca035a009c0a30636035c1608068801307e400481570236123c2a0803b165e026a004cced13b602344fc82a70016004c0188009030e005c71e8397035a03ec037819d00b5005e50b8a0910fe1b3437486170121) (q (ReplayFast.packedGroup 1 0x132c000800300a1000626580011366028c54c8031009a022a001c001000a015400a80a501d500060018001000d001613180038012000c0e880030022) (ReplayFast.packedGroup 0 0x80950009000600281f70082)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462517 : (runProg 6 (evenMask 217) (s2462517,get4 s2462517 0) p2462517).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h56 h58 h60 h64 h75 h91 h107 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s2462517 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3632,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1016,Z1756,(R u37 Z2716 37)⟩,⟨⟨(R Z295 u69 69),Z3877,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1163 71),(R Z2034 u56 56),(R u120 Z2901 120)⟩,⟨⟨(R Z675 u30 30),Z3986,(R Z675 u30 30),(R Z675 u30 30)⟩,(R Z1339 u122 122),Z2343,(R Z3205 u122 122)⟩,⟨⟨Z868,Z4078,Z868,Z868⟩,Z1551,Z2537,Z3375⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3706,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1054,Z1860,Z2771⟩,⟨⟨(R u71 Z367 71),Z3918,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1199,(R u121 (R u107 Z2093 107) 121),(R u57 Z2927 57)⟩,⟨⟨Z701,Z4005,Z701,Z701⟩,Z1431,Z2369,Z3251⟩,⟨⟨Z895,Z4100,Z895,Z895⟩,Z1588,(R Z2589 u122 122),Z3445⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3763,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1098 u30 30),(R u101 Z1895 101),(R u120 Z2795 120)⟩,⟨⟨Z452,(R Z3948 u76 76),Z452,Z452⟩,(R u120 Z1226 120),(R u107 (R u75 Z2214 75) 107),(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z770,Z4024,Z770,Z770⟩,Z1489,(R Z2404 u43 43),(R u120 Z3301 120)⟩,⟨⟨Z914,Z4120,Z914,Z914⟩,Z1642,(R Z2646 u123 123),Z3512⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z3820,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,Z1126,(R u101 Z1936 101),(R u120 Z2841 120)⟩,⟨⟨Z599,Z3967,Z599,Z599⟩,Z1288,(R u101 Z2307 101),(R u121 Z3150 121)⟩,⟨⟨(R (R Z809 u76 76) u79 79),Z4059,(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,Z1535,(R Z2484 u108 108),Z3324⟩,⟨⟨(R Z966 u67 67),Z4147,(R Z966 u67 67),(R Z966 u67 67)⟩,(R u101 (R u65 Z1704 65) 101),Z2683,Z3568⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3645,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1020,Z1761,(R u101 Z2734 101)⟩,⟨⟨(R u71 Z321 71),Z3881,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1171 71),(R u120 Z2051 120),(R u120 Z2908 120)⟩,⟨⟨Z679,Z3990,Z679,Z679⟩,(R u91 (R u75 Z1373 75) 91),Z2348,(R Z3210 u122 122)⟩,⟨⟨Z877,Z4084,Z877,Z877⟩,Z1556,(R Z2562 u58 58),Z3385⟩⟩,⟨⟨⟨Z61,Z3727,Z61,Z61⟩,Z1067,(R Z1868 u108 108),(R Z2777 u56 56)⟩,⟨⟨Z386,Z3929,Z386,Z386⟩,Z1210,(R u44 Z2118 44),(R u121 Z2940 121)⟩,⟨⟨(R u7 Z707 7),Z4010,(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1446 u76 76),Z2373,(R Z3262 u123 123)⟩,⟨⟨Z902,Z4104,Z902,Z902⟩,(R Z1603 u79 79),Z2594,Z3452⟩⟩,⟨⟨⟨Z156,Z3780,Z156,Z156⟩,Z1104,(R u101 Z1901 101),Z2799⟩,⟨⟨Z457,(R Z3953 u76 76),Z457,Z457⟩,Z1235,(R u44 Z2238 44),(R u57 Z3110 57)⟩,⟨⟨Z775,Z4029,Z775,Z775⟩,Z1496,(R u107 Z2420 107),(R u120 Z3305 120)⟩,⟨⟨Z921,(R Z4126 u60 60),Z921,Z921⟩,Z1654,Z2657,Z3524⟩⟩,⟨⟨⟨Z264,Z3830,Z264,Z264⟩,(R u7 Z1132 7),(R u101 Z1940 101),Z2858⟩,⟨⟨(R Z620 u5 5),Z3971,(R Z620 u5 5),(R Z620 u5 5)⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2316 101),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z833,Z4064,Z833,Z833⟩,Z1539,Z2488,Z3333⟩,⟨⟨Z976,Z4152,Z976,Z976⟩,Z1728,Z2687,Z3591⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z3665,(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,Z1025,(R u107 Z1799 107),(R u101 Z2745 101)⟩,⟨⟨Z334,(R Z3895 u76 76),Z334,Z334⟩,Z1177,Z2055,(R u57 Z2919 57)⟩,⟨⟨Z683,(R Z3996 u60 60),Z683,Z683⟩,(R u91 (R u75 Z1384 75) 91),Z2358,(R Z3232 u64 64)⟩,⟨⟨Z881,Z4090,Z881,Z881⟩,Z1568,(R Z2567 u58 58),Z3395⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3749,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1074 u69 69),(R u37 Z1875 37),Z2784⟩,⟨⟨(R u1 Z405 1),(R Z3939 u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,(R u120 Z1217 120),(R Z2142 u58 58),(R u121 Z2944 121)⟩,⟨⟨(R u7 Z720 7),Z4015,(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1470 u30 30),Z2377,Z3293⟩,⟨⟨Z906,Z4109,Z906,Z906⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2618,Z3471⟩⟩,⟨⟨⟨Z160,Z3789,Z160,Z160⟩,Z1111,(R u37 Z1909 37),Z2824⟩,⟨⟨Z484,(R Z3958 u76 76),Z484,Z484⟩,(R u57 Z1253 57),Z2276,(R u121 Z3132 121)⟩,⟨⟨Z783,Z4050,Z783,Z783⟩,Z1527,Z2437,Z3309⟩,⟨⟨(R u91 Z945 91),Z4130,(R u91 Z945 91),(R u91 Z945 91)⟩,Z1658,Z2675,Z3534⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3854,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u7 Z1141 7),(R u37 (R u7 Z1962 7) 37),(R u120 Z2889 120)⟩,⟨⟨(R (R (R Z646 u69 69) u73 73) u79 79),(R Z3977 u60 60),(R (R (R Z646 u69 69) u73 73) u79 79),(R (R (R Z646 u69 69) u73 73) u79 79)⟩,Z1322,Z2329,Z3186⟩,⟨⟨(R u65 Z847 65),Z4068,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1543,(R u57 Z2499 57),Z3338⟩,⟨⟨(R Z992 u28 28),Z4157,(R Z992 u28 28),(R Z992 u28 28)⟩,Z1735,(R u120 Z2691 120),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3690,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1049 u5 5),Z1845,Z2758⟩,⟨⟨Z360,Z3903,Z360,Z360⟩,Z1187,Z2064,(R u57 Z2923 57)⟩,⟨⟨Z693,Z4001,Z693,Z693⟩,(R u91 Z1424 91),Z2365,(R Z3236 u64 64)⟩,⟨⟨Z887,Z4094,Z887,Z887⟩,Z1581,Z2579,Z3434⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1083,(R u101 Z1889 101),(R u120 Z2791 120)⟩,⟨⟨Z443,(R Z3944 u76 76),Z443,Z443⟩,Z1222,(R (R Z2166 u108 108) u122 122),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z761,Z4020,Z761,Z761⟩,Z1475,Z2381,Z3297⟩,⟨⟨Z910,Z4114,Z910,Z910⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z2641 u123 123),Z3505⟩⟩,⟨⟨⟨Z180,Z3811,Z180,Z180⟩,Z1117,(R u37 Z1915 37),(R u120 Z2834 120)⟩,⟨⟨(R (R Z488 u73 73) u76 76),Z3962,(R (R Z488 u73 73) u76 76),(R (R Z488 u73 73) u76 76)⟩,(R u121 Z1270 121),(R u37 Z2291 37),(R u121 Z3142 121)⟩,⟨⟨Z804,Z4054,Z804,Z804⟩,Z1531,Z2465,Z3319⟩,⟨⟨(R u91 Z954 91),Z4135,(R u91 Z954 91),(R u91 Z954 91)⟩,(R u37 (R u1 Z1678 1) 37),(R u120 Z2679 120),Z3551⟩⟩,⟨⟨⟨Z288,Z3873,Z288,Z288⟩,(R u7 Z1148 7),(R u101 (R u71 Z1988 71) 101),(R u120 Z2897 120)⟩,⟨⟨Z657,Z3981,Z657,Z657⟩,Z1331,Z2336,Z3194⟩,⟨⟨(R u65 Z856 65),Z4073,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1547,(R u121 Z2523 121),Z3353⟩,⟨⟨Z1000,(R Z4165 u60 60),Z1000,Z1000⟩,Z1752,Z2700,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3635,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1017,Z1757,Z2722⟩,⟨⟨(R Z298 u69 69),Z3878,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u71 Z1165 71),Z2048,(R u120 Z2903 120)⟩,⟨⟨(R Z676 u30 30),Z3987,(R Z676 u30 30),(R Z676 u30 30)⟩,(R Z1340 u122 122),Z2345,(R Z3206 u122 122)⟩,⟨⟨Z869,Z4079,Z869,Z869⟩,Z1552,Z2541,Z3380⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3708,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1056,(R Z1865 u108 108),Z2772⟩,⟨⟨(R u71 Z368 71),Z3921,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1205 u56 56),(R u121 Z2096 121),(R u57 Z2928 57)⟩,⟨⟨Z702,Z4006,Z702,Z702⟩,Z1433,Z2370,(R Z3258 u123 123)⟩,⟨⟨Z897,Z4101,Z897,Z897⟩,(R u91 Z1590 91),(R Z2591 u122 122),Z3446⟩⟩,⟨⟨⟨Z141,Z3775,Z141,Z141⟩,(R Z1101 u30 30),(R u101 Z1896 101),Z2796⟩,⟨⟨Z453,(R Z3949 u76 76),Z453,Z453⟩,(R u120 Z1227 120),(R (R (R u107 Z2217 107) u108 108) u123 123),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z771,Z4025,Z771,Z771⟩,Z1493,(R u107 Z2409 107),Z3302⟩,⟨⟨Z915,Z4121,Z915,Z915⟩,Z1643,Z2647,Z3515⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u76 76),Z3823,(R (R Z191 u67 67) u76 76),(R (R Z191 u67 67) u76 76)⟩,Z1127,(R u101 Z1937 101),Z2843⟩,⟨⟨Z602,Z3968,Z602,Z602⟩,(R (R Z1309 u28 28) u30 30),(R u101 Z2310 101),Z3155⟩,⟨⟨Z811,Z4060,Z811,Z811⟩,Z1536,Z2485,Z3325⟩,⟨⟨Z970,Z4148,Z970,Z970⟩,Z1712,(R u120 Z2684 120),Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1021,Z1763,(R u101 Z2738 101)⟩,⟨⟨(R u71 Z322 71),Z3882,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1172 71),Z2052,(R u120 Z2909 120)⟩,⟨⟨Z680,Z3992,Z680,Z680⟩,(R u91 (R u75 Z1375 75) 91),Z2349,Z3211⟩,⟨⟨Z878,Z4085,Z878,Z878⟩,Z1557,(R Z2563 u58 58),Z3386⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3733,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1070 u69 69),(R Z1869 u108 108),(R u120 Z2780 120)⟩,⟨⟨(R u1 Z392 1),(R Z3933 u60 60),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u120 Z1212 120),(R u44 Z2119 44),(R u121 Z2941 121)⟩,⟨⟨(R u7 Z713 7),Z4011,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1447,Z2374,(R Z3263 u123 123)⟩,⟨⟨Z903,Z4105,Z903,Z903⟩,Z1606,Z2615,Z3454⟩⟩,⟨⟨⟨Z157,Z3783,Z157,Z157⟩,Z1106,(R u101 (R Z1904 u69 69) 101),Z2804⟩,⟨⟨Z459,(R Z3954 u76 76),Z459,Z459⟩,(R u57 Z1242 57),(R u44 Z2241 44),(R u57 Z3111 57)⟩,⟨⟨Z776,(R Z4031 u60 60),Z776,Z776⟩,Z1497,(R Z2432 u79 79),Z3306⟩,⟨⟨Z924,(R Z4127 u60 60),Z924,Z924⟩,Z1655,Z2663,Z3528⟩⟩,⟨⟨⟨Z267,Z3833,Z267,Z267⟩,(R u7 Z1135 7),(R u101 Z1941 101),(R u120 Z2886 120)⟩,⟨⟨(R Z621 u5 5),Z3973,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1313 u30 30) u58 58),(R u101 Z2317 101),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u65 Z840 65),Z4065,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1540,(R u57 Z2490 57),Z3334⟩,⟨⟨Z977,Z4153,Z977,Z977⟩,Z1729,Z2688,Z3593⟩⟩⟩,⟨⟨⟨⟨Z35,Z3666,Z35,Z35⟩,Z1028,(R Z1814 u67 67),(R u101 Z2746 101)⟩,⟨⟨(R u7 Z337 7),Z3897,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1182,(R u120 Z2056 120),(R u57 Z2920 57)⟩,⟨⟨Z685,Z3997,Z685,Z685⟩,(R (R u91 Z1389 91) u123 123),Z2359,(R Z3233 u64 64)⟩,⟨⟨Z882,Z4091,Z882,Z882⟩,Z1569,Z2570,Z3401⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3752,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1075 u69 69),(R u37 Z1876 37),Z2786⟩,⟨⟨(R Z410 u11 11),(R Z3940 u76 76),(R Z410 u11 11),(R Z410 u11 11)⟩,Z1219,Z2150,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u7 Z725 7),Z4016,(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z1471 u30 30),Z2378,Z3294⟩,⟨⟨Z907,(R Z4111 u60 60),Z907,Z907⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2620,Z3477⟩⟩,⟨⟨⟨Z161,Z3792,Z161,Z161⟩,Z1112,(R u37 Z1911 37),(R Z2829 u56 56)⟩,⟨⟨Z485,(R Z3959 u76 76),Z485,Z485⟩,(R u57 Z1254 57),(R u37 Z2278 37),(R u121 Z3136 121)⟩,⟨⟨Z798,Z4051,Z798,Z798⟩,Z1528,(R u44 Z2442 44),(R u120 Z3310 120)⟩,⟨⟨Z947,Z4131,Z947,Z947⟩,(R u37 (R u1 Z1666 1) 37),Z2676,Z3536⟩⟩,⟨⟨⟨Z285,Z3861,Z285,Z285⟩,(R u7 Z1143 7),(R u37 (R u7 Z1971 7) 37),(R u120 Z2891 120)⟩,⟨⟨(R (R (R Z647 u69 69) u73 73) u79 79),Z3978,(R (R (R Z647 u69 69) u73 73) u79 79),(R (R (R Z647 u69 69) u73 73) u79 79)⟩,Z1325,Z2332,Z3187⟩,⟨⟨(R u65 Z849 65),Z4069,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1544,(R u57 Z2503 57),Z3339⟩,⟨⟨(R Z994 u28 28),(R Z4159 u60 60),(R Z994 u28 28),(R Z994 u28 28)⟩,Z1749,(R u120 Z2692 120),Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3696,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1050,Z1847,Z2760⟩,⟨⟨(R u71 Z362 71),Z3907,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1193,(R u57 Z2070 57),(R u57 Z2924 57)⟩,⟨⟨Z694,Z4002,Z694,Z694⟩,(R u91 Z1425 91),Z2366,Z3237⟩,⟨⟨Z891,(R Z4097 u60 60),Z891,Z891⟩,Z1583,Z2580,Z3437⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3757,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1086,(R u101 Z1890 101),(R u120 Z2792 120)⟩,⟨⟨Z446,(R Z3945 u76 76),Z446,Z446⟩,(R u120 Z1223 120),(R (R Z2167 u108 108) u122 122),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z764,Z4021,Z764,Z764⟩,Z1476,Z2382,(R u120 Z3298 120)⟩,⟨⟨Z911,Z4115,Z911,Z911⟩,Z1634,(R Z2642 u123 123),Z3506⟩⟩,⟨⟨⟨Z183,Z3816,Z183,Z183⟩,Z1120,(R u101 Z1932 101),(R u120 Z2836 120)⟩,⟨⟨(R (R Z490 u73 73) u76 76),Z3964,(R (R Z490 u73 73) u76 76),(R (R Z490 u73 73) u76 76)⟩,(R u121 (R u91 Z1274 91) 121),(R u37 Z2294 37),(R u121 Z3143 121)⟩,⟨⟨(R (R Z805 u76 76) u79 79),Z4055,(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,Z1532,Z2476,Z3321⟩,⟨⟨Z956,(R Z4137 u60 60),Z956,Z956⟩,(R u101 (R u65 Z1692 65) 101),(R u120 Z2680 120),Z3563⟩⟩,⟨⟨⟨Z289,Z3874,Z289,Z289⟩,(R u7 Z1149 7),(R u101 (R u71 Z1997 71) 101),(R u120 Z2898 120)⟩,⟨⟨Z661,Z3983,Z661,Z661⟩,(R Z1336 u122 122),Z2339,Z3198⟩,⟨⟨Z859,Z4074,Z859,Z859⟩,Z1548,(R u121 Z2525 121),Z3359⟩,⟨⟨Z1005,(R Z4166 u60 60),Z1005,Z1005⟩,Z1753,(R u37 Z2703 37),Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3642,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1018,Z1758,(R u101 Z2729 101)⟩,⟨⟨(R u7 Z304 7),Z3879,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1167 71),(R u120 Z2049 120),(R u120 Z2906 120)⟩,⟨⟨(R Z677 u30 30),Z3988,(R Z677 u30 30),(R Z677 u30 30)⟩,(R u91 Z1369 91),Z2346,(R Z3207 u122 122)⟩,⟨⟨Z873,Z4080,Z873,Z873⟩,Z1553,Z2547,Z3382⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3710,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1058,(R Z1866 u108 108),Z2773⟩,⟨⟨(R u71 Z369 71),Z3925,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1206 u56 56),(R u121 (R u107 Z2102 107) 121),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z703,Z4007,Z703,Z703⟩,Z1435,Z2371,(R Z3259 u123 123)⟩,⟨⟨Z899,Z4102,Z899,Z899⟩,(R u91 Z1592 91),(R Z2592 u122 122),Z3449⟩⟩,⟨⟨⟨Z153,Z3776,Z153,Z153⟩,(R Z1102 u30 30),(R u101 Z1898 101),Z2797⟩,⟨⟨Z454,(R Z3950 u76 76),Z454,Z454⟩,(R u120 Z1228 120),(R u44 Z2234 44),Z3105⟩,⟨⟨Z772,Z4027,Z772,Z772⟩,Z1494,Z2411,Z3303⟩,⟨⟨Z916,Z4122,Z916,Z916⟩,Z1648,Z2650,Z3519⟩⟩,⟨⟨⟨Z247,Z3824,Z247,Z247⟩,Z1128,(R u101 Z1938 101),Z2847⟩,⟨⟨Z605,Z3969,Z605,Z605⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u101 Z2311 101),Z3158⟩,⟨⟨(R u1 Z817 1),(R Z4062 u60 60),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1537,(R Z2486 u108 108),Z3327⟩,⟨⟨Z971,(R Z4150 u60 60),Z971,Z971⟩,Z1724,(R u120 Z2685 120),Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3661,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1022,Z1765,(R u101 Z2740 101)⟩,⟨⟨(R u71 Z332 71),Z3884,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1174 71),(R u120 Z2053 120),(R u120 Z2910 120)⟩,⟨⟨Z681,Z3993,Z681,Z681⟩,(R u91 Z1378 91),Z2351,Z3230⟩,⟨⟨Z879,Z4086,Z879,Z879⟩,Z1562,(R Z2565 u58 58),Z3388⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3745,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1072 u69 69),(R Z1870 u108 108),(R u120 Z2781 120)⟩,⟨⟨(R u1 Z395 1),Z3935,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1213,(R u44 Z2128 44),(R u121 Z2942 121)⟩,⟨⟨(R u7 Z714 7),Z4012,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1461,Z2375,Z3291⟩,⟨⟨Z904,Z4107,Z904,Z904⟩,Z1614,Z2616,Z3456⟩⟩,⟨⟨⟨Z158,Z3784,Z158,Z158⟩,Z1107,Z1905,Z2806⟩,⟨⟨Z460,(R Z3955 u76 76),Z460,Z460⟩,(R u57 Z1244 57),(R (R u44 (R Z2244 u43 43) 44) u60 60),(R u57 Z3112 57)⟩,⟨⟨Z777,Z4032,Z777,Z777⟩,Z1498,Z2435,(R u120 Z3307 120)⟩,⟨⟨(R Z938 u27 27),Z4128,(R Z938 u27 27),(R Z938 u27 27)⟩,Z1656,(R (R Z2672 u56 56) u60 60),Z3530⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3835,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u7 Z1137 7),Z1957,(R u120 Z2887 120)⟩,⟨⟨(R Z625 u5 5),Z3974,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u101 Z2320 101),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u65 Z843 65),Z4066,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1541,(R u57 Z2493 57),Z3335⟩,⟨⟨Z982,(R Z4155 u60 60),Z982,Z982⟩,Z1732,Z2689,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3668,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1032,Z1818,Z2748⟩,⟨⟨(R u7 Z340 7),Z3899,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1183,(R u120 Z2057 120),(R u57 Z2921 57)⟩,⟨⟨Z686,Z3998,Z686,Z686⟩,(R u91 Z1421 91),Z2361,(R Z3234 u64 64)⟩,⟨⟨Z883,Z4092,Z883,Z883⟩,(R Z1579 u27 27),Z2573,Z3432⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3753,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1076,(R u37 Z1885 37),Z2788⟩,⟨⟨Z440,(R Z3941 u76 76),Z440,Z440⟩,Z1220,Z2152,(R u57 Z3010 57)⟩,⟨⟨Z758,Z4018,Z758,Z758⟩,(R Z1472 u30 30),Z2379,(R u120 Z3295 120)⟩,⟨⟨Z908,Z4112,Z908,Z908⟩,(R (R Z1630 u30 30) u64 64),Z2623,Z3488⟩⟩,⟨⟨⟨Z164,Z3794,Z164,Z164⟩,Z1113,(R u37 Z1912 37),(R Z2830 u56 56)⟩,⟨⟨Z486,Z3960,Z486,Z486⟩,(R u121 (R u91 Z1265 91) 121),(R u37 Z2281 37),(R u121 Z3137 121)⟩,⟨⟨Z799,Z4052,Z799,Z799⟩,Z1529,(R Z2459 u64 64),Z3317⟩,⟨⟨(R u91 Z948 91),Z4133,(R u91 Z948 91),(R u91 Z948 91)⟩,(R u37 (R u1 Z1672 1) 37),Z2677,Z3545⟩⟩,⟨⟨⟨Z286,Z3866,Z286,Z286⟩,(R u7 Z1145 7),(R u37 (R u7 Z1973 7) 37),(R u120 Z2892 120)⟩,⟨⟨(R (R (R Z651 u69 69) u73 73) u79 79),Z3979,(R (R (R Z651 u69 69) u73 73) u79 79),(R (R (R Z651 u69 69) u73 73) u79 79)⟩,Z1326,Z2333,Z3192⟩,⟨⟨(R u65 Z853 65),Z4070,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1545,(R u121 Z2516 121),Z3351⟩,⟨⟨(R Z996 u28 28),Z4160,(R Z996 u28 28),(R Z996 u28 28)⟩,Z1750,Z2693,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3701,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1051,Z1850,Z2762⟩,⟨⟨(R u71 Z365 71),Z3909,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1194,(R u57 Z2074 57),(R u57 Z2925 57)⟩,⟨⟨Z697,Z4003,Z697,Z697⟩,(R u91 Z1427 91),Z2367,Z3240⟩,⟨⟨Z892,(R Z4098 u60 60),Z892,Z892⟩,(R u91 Z1584 91),Z2583,Z3439⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3759,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1092,(R u101 Z1891 101),(R u120 Z2793 120)⟩,⟨⟨Z450,(R Z3946 u76 76),Z450,Z450⟩,(R u120 Z1224 120),(R Z2168 u122 122),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z768,Z4022,Z768,Z768⟩,Z1478,Z2385,(R u120 Z3299 120)⟩,⟨⟨Z912,Z4118,Z912,Z912⟩,Z1635,(R Z2644 u123 123),Z3509⟩⟩,⟨⟨⟨Z186,Z3817,Z186,Z186⟩,Z1124,(R u101 Z1933 101),(R u120 Z2837 120)⟩,⟨⟨(R u44 Z559 44),Z3965,(R u44 Z559 44),(R u44 Z559 44)⟩,(R u121 (R u91 Z1276 91) 121),Z2299,(R u121 Z3144 121)⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z4056,(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,Z1533,(R Z2482 u108 108),Z3322⟩,⟨⟨(R u91 Z958 91),Z4138,(R u91 Z958 91),(R u91 Z958 91)⟩,(R u101 (R u65 Z1698 65) 101),Z2681,Z3564⟩⟩,⟨⟨⟨Z290,Z3875,Z290,Z290⟩,Z1151,(R u101 (R u71 Z1999 71) 101),(R u120 Z2899 120)⟩,⟨⟨Z663,Z3984,Z663,Z663⟩,(R Z1337 u122 122),Z2341,Z3200⟩,⟨⟨Z864,(R Z4076 u60 60),Z864,Z864⟩,Z1549,(R u121 Z2529 121),Z3372⟩,⟨⟨Z1006,Z4167,Z1006,Z1006⟩,Z1754,(R u37 Z2706 37),Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3644,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1019,Z1760,(R u101 Z2732 101)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3880,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1169 71),Z2050,(R u120 Z2907 120)⟩,⟨⟨(R Z678 u30 30),Z3989,(R Z678 u30 30),(R Z678 u30 30)⟩,(R u91 (R u75 Z1370 75) 91),Z2347,(R Z3209 u122 122)⟩,⟨⟨Z875,Z4082,Z875,Z875⟩,Z1555,Z2554,Z3384⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3713,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1060,Z1867,(R Z2776 u56 56)⟩,⟨⟨(R u71 Z370 71),Z3927,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1209,Z2117,(R u121 Z2939 121)⟩,⟨⟨Z704,Z4008,Z704,Z704⟩,Z1438,Z2372,(R Z3260 u123 123)⟩,⟨⟨Z901,Z4103,Z901,Z901⟩,(R u91 Z1597 91),(R Z2593 u122 122),Z3451⟩⟩,⟨⟨⟨Z155,Z3778,Z155,Z155⟩,Z1103,(R u101 Z1899 101),Z2798⟩,⟨⟨Z456,(R Z3951 u76 76),Z456,Z456⟩,Z1229,(R u44 Z2236 44),(R u57 Z3106 57)⟩,⟨⟨Z774,Z4028,Z774,Z774⟩,Z1495,(R u107 Z2414 107),(R u120 Z3304 120)⟩,⟨⟨Z917,Z4123,Z917,Z917⟩,Z1653,Z2651,Z3521⟩⟩,⟨⟨⟨Z261,Z3825,Z261,Z261⟩,Z1129,(R u101 Z1939 101),Z2850⟩,⟨⟨Z609,Z3970,Z609,Z609⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u101 Z2313 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u1 Z823 1),Z4063,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1538,(R Z2487 u108 108),Z3328⟩,⟨⟨Z973,Z4151,Z973,Z973⟩,Z1726,(R u120 Z2686 120),Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3663,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1023,(R Z1787 u43 43),(R u101 Z2742 101)⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z3886,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,(R u71 Z1175 71),(R u120 Z2054 120),(R u120 Z2911 120)⟩,⟨⟨Z682,Z3994,Z682,Z682⟩,(R u91 (R u75 Z1379 75) 91),Z2356,Z3231⟩,⟨⟨Z880,Z4089,Z880,Z880⟩,Z1563,(R Z2566 u58 58),Z3390⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3746,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1073 u69 69),(R u37 Z1874 37),(R u120 Z2783 120)⟩,⟨⟨(R u1 Z404 1),Z3937,(R u1 Z404 1),(R u1 Z404 1)⟩,(R u120 Z1215 120),(R u44 Z2130 44),(R u121 Z2943 121)⟩,⟨⟨(R u7 Z719 7),(R Z4014 u60 60),(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1469 u30 30),Z2376,(R u120 Z3292 120)⟩,⟨⟨Z905,Z4108,Z905,Z905⟩,(R (R Z1627 u28 28) u30 30),Z2617,Z3458⟩⟩,⟨⟨⟨Z159,Z3786,Z159,Z159⟩,Z1109,(R u37 Z1906 37),Z2817⟩,⟨⟨Z483,(R (R Z3957 u60 60) u76 76),Z483,Z483⟩,(R u57 Z1245 57),(R (R u44 (R Z2248 u43 43) 44) u60 60),(R u57 Z3118 57)⟩,⟨⟨Z778,Z4033,Z778,Z778⟩,Z1499,(R u44 Z2436 44),(R u120 Z3308 120)⟩,⟨⟨(R Z943 u27 27),Z4129,(R Z943 u27 27),(R Z943 u27 27)⟩,Z1657,(R u120 Z2674 120),Z3531⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3841,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u7 Z1139 7),Z1958,(R u120 Z2888 120)⟩,⟨⟨Z635,Z3975,Z635,Z635⟩,Z1320,Z2325,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u65 Z845 65),Z4067,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1542,(R u57 Z2497 57),Z3337⟩,⟨⟨(R Z991 u28 28),Z4156,(R Z991 u28 28),(R Z991 u28 28)⟩,Z1734,(R u120 Z2690 120),Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3670,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1046 u5 5),(R u44 Z1823 44),Z2753⟩,⟨⟨(R u7 Z344 7),Z3901,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1184,Z2059,(R u57 Z2922 57)⟩,⟨⟨Z690,Z3999,Z690,Z690⟩,(R u91 Z1422 91),Z2362,(R Z3235 u64 64)⟩,⟨⟨Z884,Z4093,Z884,Z884⟩,(R u91 Z1580 91),Z2574,Z3433⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3754,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1080,(R u37 (R Z1888 u5 5) 37),(R u120 Z2790 120)⟩,⟨⟨Z441,(R Z3942 u76 76),Z441,Z441⟩,(R u120 Z1221 120),(R (R Z2164 u108 108) u122 122),Z3096⟩,⟨⟨Z759,Z4019,Z759,Z759⟩,Z1473,Z2380,Z3296⟩,⟨⟨Z909,Z4113,Z909,Z909⟩,(R (R Z1631 u28 28) u64 64),Z2626,Z3501⟩⟩,⟨⟨⟨Z179,Z3806,Z179,Z179⟩,Z1116,(R u37 Z1913 37),(R u120 Z2833 120)⟩,⟨⟨(R (R Z487 u73 73) u76 76),Z3961,(R (R Z487 u73 73) u76 76),(R (R Z487 u73 73) u76 76)⟩,(R u121 Z1268 121),(R u37 Z2285 37),(R u121 Z3138 121)⟩,⟨⟨Z800,Z4053,Z800,Z800⟩,Z1530,Z2463,Z3318⟩,⟨⟨(R u91 Z952 91),Z4134,(R u91 Z952 91),(R u91 Z952 91)⟩,(R u37 (R u1 Z1677 1) 37),(R u120 Z2678 120),Z3550⟩⟩,⟨⟨⟨Z287,Z3868,Z287,Z287⟩,(R u7 Z1146 7),(R u37 (R u7 Z1974 7) 37),(R u120 Z2896 120)⟩,⟨⟨Z652,Z3980,Z652,Z652⟩,Z1328,Z2335,Z3193⟩,⟨⟨(R u65 Z854 65),Z4072,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1546,(R u121 Z2519 121),Z3352⟩,⟨⟨Z999,Z4161,Z999,Z999⟩,Z1751,Z2697,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3703,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1053,Z1854,Z2770⟩,⟨⟨(R u71 Z366 71),Z3915,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1196,(R Z2086 u43 43),(R u57 Z2926 57)⟩,⟨⟨Z700,Z4004,Z700,Z700⟩,(R u91 Z1429 91),Z2368,Z3246⟩,⟨⟨Z894,Z4099,Z894,Z894⟩,(R u91 Z1586 91),(R Z2588 u122 122),Z3443⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3762,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1097 u30 30),(R u101 Z1892 101),(R u120 Z2794 120)⟩,⟨⟨Z451,(R Z3947 u76 76),Z451,Z451⟩,Z1225,(R (R Z2169 u108 108) u122 122),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z769,Z4023,Z769,Z769⟩,Z1482,Z2392,Z3300⟩,⟨⟨Z913,Z4119,Z913,Z913⟩,Z1636,(R Z2645 u123 123),Z3510⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u76 76),Z3818,(R (R Z188 u67 67) u76 76),(R (R Z188 u67 67) u76 76)⟩,Z1125,(R u101 Z1934 101),(R u120 Z2839 120)⟩,⟨⟨(R (R Z567 u11 11) u28 28),Z3966,(R (R Z567 u11 11) u28 28),(R (R Z567 u11 11) u28 28)⟩,(R u121 Z1279 121),(R u101 Z2304 101),(R u121 Z3149 121)⟩,⟨⟨(R (R Z807 u76 76) u79 79),Z4058,(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,Z1534,(R Z2483 u108 108),Z3323⟩,⟨⟨(R u91 Z961 91),Z4139,(R u91 Z961 91),(R u91 Z961 91)⟩,(R u101 (R u65 Z1703 65) 101),Z2682,Z3566⟩⟩,⟨⟨⟨Z293,Z3876,Z293,Z293⟩,(R u71 Z1161 71),(R u101 (R u71 Z2000 71) 101),(R u120 Z2900 120)⟩,⟨⟨(R Z673 u30 30),Z3985,(R Z673 u30 30),(R Z673 u30 30)⟩,(R Z1338 u122 122),Z2342,Z3204⟩,⟨⟨Z866,Z4077,Z866,Z866⟩,Z1550,(R u121 Z2532 121),Z3373⟩,⟨Z1008,Z1755,(R u37 Z2710 37),Z3620⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462517 ok2462517)
