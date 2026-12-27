import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2295113 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 109961632350236) (lf 155653) (lf 155653)) (lf 16040583343) (lf 120960776315076) (lf 14093884496544902529118)) (node (node (lf 82209907429036952849055752) (lf 139650862661696) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 16711622809) (lf 68725718556749) (lf 3440913)) (node (node (lf 50029859659795) (lf 139654889193596) (lf 50029859659795) (lf 50029859659795)) (lf 9371810785588751483038) (lf 23891640356) (lf 3375433)) (node (lf 123705863938193) (lf 12175328519692063703106) (lf 1657386792662171728) (lf 3441009))) (node (node (node (lf 22541666164741) (lf 11274936360) (lf 22541666164741) (lf 22541666164741)) (lf 62125695639569) (lf 118761685827734) (lf 141304358969585)) (node (node (lf 46730922074131) (lf 13422608456) (lf 46730922074131) (lf 46730922074131)) (lf 11585104751532957909018) (lf 121510330736797) (lf 3277083)) (node (lf 88521223397525) (lf 9445602264933327044768) (lf 131957033337000) (lf 3342673)) (node (lf 1324083581899038726) (lf 14832771277) (lf 9445818464106941382832) (lf 3473789))) (node (node (node (lf 109962438312073) (lf 116559775957036) (lf 109962438312073) (lf 109962438312073)) (lf 132504104607913) (lf 119311307448473) (lf 9482770506746634698944)) (node (node (lf 10256524826167014998022) (lf 2031823) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12953559197) (lf 105785658223678075989245982) (lf 3162411)) (node (lf 10805829783) (lf 14228750533) (lf 68727060930605) (lf 3277151)) (node (lf 58827831877675) (lf 1712209) (lf 140754200363224) (lf 13422362631))) (node (node (node (lf 9961593105864873607174) (lf 12483084346) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819308695) (lf 14832853147) (lf 3547567)) (node (node (lf 1261025489527685128) (lf 138552827412566) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 11732417495893935505438) (lf 53332555735073) (lf 3522875)) (node (lf 35736342732825) (lf 114912455614661) (lf 62129856897071) (lf 3359079)) (node (lf 129754989985965) (lf 132505178546321) (lf 208915598884972) (lf 109961363914776)))) (node (node (node (node (lf 2483101701) (lf 117658213859356) (lf 2483101701) (lf 2483101701)) (lf 62125695688749) (lf 120960574849172) (lf 14093884494345342271550)) (node (node (lf 11879456905) (lf 14362001475) (lf 11879456905) (lf 11879456905)) (lf 12416524441) (lf 139103322218715) (lf 3211543)) (node (lf 102815008792731) (lf 175926223028272) (lf 195720318058532) (lf 3490121)) (node (lf 123708011454617) (lf 14631420108) (lf 1657386792527724592) (lf 3539313))) (node (node (node (lf 40133852274697) (lf 123156577386536) (lf 40133852274697) (lf 40133852274697)) (lf 106114751783085) (lf 136903762043093) (lf 141304358904001)) (node (node (lf 46730922074117) (lf 139651399532616) (lf 46730922074117) (lf 46730922074117)) (lf 104466222637210) (lf 9298154428528259072156) (lf 3440925)) (node (lf 8117414157133615939732) (lf 680003) (lf 7449960491) (lf 3473749)) (node (lf 26940786663433) (lf 15906611405) (lf 974899) (lf 3383707))) (node (node (node (lf 24740957888517) (lf 131952938975276) (lf 24740957888517) (lf 24740957888517)) (lf 8855301943827497320616) (lf 136904298930329) (lf 3195139)) (node (node (lf 14429659287) (lf 17047347326) (lf 14429659287) (lf 14429659287)) (lf 16980091053) (lf 123710025162911) (lf 3326251)) (node (lf 12819095707) (lf 98531217785703672605851654) (lf 68726792233005) (lf 3408225)) (node (lf 1417261) (lf 62128917192781) (lf 1153058409375531192) (lf 15033171975))) (node (node (node (lf 1433759) (lf 139650460008506) (lf 1433759) (lf 1433759)) (lf 1507478) (lf 53332555817045) (lf 3227913)) (node (node (lf 88520954929289) (lf 16644833376) (lf 88520954929289) (lf 88520954929289)) (lf 106115691405471) (lf 1585320401323032608) (lf 3408193)) (node (lf 35736342700049) (lf 128106595147913) (lf 69826438291503) (lf 3506535)) (node (lf 1062952877965025420) (lf 5704933395) (lf 208915598770268) (lf 117657945423896)))) (node (node (node (node (lf 4630618117) (lf 16644276252) (lf 4630618117) (lf 4630618117)) (lf 35737416605737) (lf 12618104422856248672326) (lf 140754603065534)) (node (node (lf 14027202705) (lf 2031683) (lf 14027202705) (lf 14027202705)) (lf 136902151184553) (lf 139103053766813) (lf 3375385)) (node (lf 119859250970779) (lf 175926222913568) (lf 13208400242012120989734) (lf 3244363)) (node (lf 8265006124671624773776) (lf 7315529805) (lf 132507192074417) (lf 3252619))) (node (node (node (lf 79791760605864921497911300) (lf 138549740404776) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 132504104607919) (lf 123709622509721) (lf 141304224686305)) (node (node (lf 117108525703317) (lf 14362992726) (lf 117108525703317) (lf 117108525703317)) (lf 12953559227) (lf 53332690034719) (lf 3227943)) (node (lf 6375612447) (lf 5704851525) (lf 68727060930667) (lf 3408215)) (node (lf 1333091880732491784) (lf 663631) (lf 1666398940255895602) (lf 3506559))) (node (node (node (lf 95118293082253) (lf 105565599039546) (lf 95118293082253) (lf 95118293082253)) (lf 3959840787) (lf 9150562459341049888920) (lf 3285391)) (node (node (lf 18143619768341) (lf 131955623329876) (lf 18143619768341) (lf 18143619768341)) (lf 1564735) (lf 8265145767599913156766) (lf 3457325)) (node (lf 14966841503) (lf 1646665) (lf 139104127393965) (lf 3514795)) (node (lf 59926403964941) (lf 62128917192721) (lf 8389615707) (lf 16912449543))) (node (node (node (lf 1187857) (lf 13893107776) (lf 1187857) (lf 1187857)) (lf 1515689) (lf 51133398294557) (lf 3244301)) (node (node (lf 7969822190145161576596) (lf 2031718) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 17114341567) (lf 9445746397716005191888) (lf 3522881)) (node (lf 87046200935750735069642768) (lf 8560226109437932765320) (lf 140203907735727) (lf 3457387)) (node (lf 4228259887) (lf 46734814781461) (lf 140754468831452) (lf 16644243480)))) (node (node (node (node (lf 188423) (lf 102265856147496) (lf 188423) (lf 188423)) (lf 62126769446957) (lf 122610110881943) (lf 141304359002361)) (node (node (lf 3422740499) (lf 13893173320) (lf 3422740499) (lf 3422740499)) (lf 34638576115739) (lf 139103322218701) (lf 3490073)) (node (lf 85837127537679366701088780) (lf 141300197744801) (lf 132506789159081) (lf 3178833)) (node (lf 2751766533) (lf 5167947789) (lf 132506789224625) (lf 3375485))) (node (node (node (lf 110512261243017) (lf 11543273516) (lf 110512261243017) (lf 110512261243017)) (lf 106114751766673) (lf 123709622493385) (lf 141303956250817)) (node (node (lf 1237015) (lf 1695846) (lf 1237015) (lf 1237015)) (lf 103916399599773) (lf 69825364451415) (lf 3424553)) (node (lf 4228112407) (lf 97926090784102505085681668) (lf 8389533805) (lf 3539287)) (node (lf 1044936280432255112) (lf 1712335) (lf 141303956185305) (lf 11274616839))) (node (node (node (lf 112161730035853) (lf 13893058618) (lf 112161730035853) (lf 112161730035853)) (lf 1540280) (lf 8255152219) (lf 3416479)) (node (node (lf 10330320810210796666888) (lf 123159664394326) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 69823350956079) (lf 1843297) (lf 3227955)) (node (lf 35736342749209) (lf 1477224663142154308) (lf 62129856929895) (lf 3424613)) (node (lf 11068532859376786292748) (lf 132506252353741) (lf 8523833403) (lf 94568200896536))) (node (node (node (lf 3288473609) (lf 12885737536) (lf 3288473609) (lf 3288473609)) (lf 12953526425) (lf 53332555767837) (lf 3244303)) (node (node (lf 1269787) (lf 138554572243056) (lf 1269787) (lf 1269787)) (lf 12819325087) (lf 9445746397715736690848) (lf 3162439)) (node (lf 123705863954585) (lf 647245) (lf 62129856946257) (lf 3309935)) (node (lf 4228243495) (lf 1531270608053633044) (lf 139104060407996) (lf 94568469331996))))) (node (node (node (node (node (lf 1161964988953313284) (lf 10469629980) (lf 1161964988953313284) (lf 1161964988953313284)) (lf 1450033) (lf 990910679573102740) (lf 14093884496544902529086)) (node (node (lf 10805715085) (lf 13422362691) (lf 10805715085) (lf 10805715085)) (lf 12953526441) (lf 68725718556701) (lf 3391763)) (node (lf 10404224882845128286226) (lf 1581121) (lf 195720318058532) (lf 3408201)) (node (lf 123708011454621) (lf 1695949) (lf 1657386792662171696) (lf 3457393))) (node (node (node (lf 40133852209157) (lf 13892911144) (lf 40133852209157) (lf 40133852209157)) (lf 62126769446929) (lf 122060220711062) (lf 141304358969569)) (node (node (lf 46731190509587) (lf 131954818023496) (lf 46731190509587) (lf 46731190509587)) (lf 11585104751532957843482) (lf 139103053717661) (lf 3326235)) (node (lf 121506572230805) (lf 9445602263833815416992) (lf 136355079848104) (lf 3375445)) (node (lf 1384489) (lf 14832738501) (lf 9445818463007429755056) (lf 3506557))) (node (node (node (lf 1155085) (lf 117659287601196) (lf 1155085) (lf 1155085)) (lf 132503030800529) (lf 136903762026649) (lf 9482770504547611443392)) (node (node (lf 10256777031044682629126) (lf 16912449615) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 16980123837) (lf 123710025195735) (lf 3195179)) (node (lf 12819112095) (lf 1630279) (lf 8389501005) (lf 3318163)) (node (lf 58827831894059) (lf 53331750395977) (lf 140754200363192) (lf 1695751))) (node (node (node (lf 1302673) (lf 131953878499386) (lf 1302673) (lf 1302673)) (lf 12752191638) (lf 14967070875) (lf 3383707)) (node (node (lf 1261025489527668744) (lf 139652339056726) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 11732696719070832476190) (lf 1585320401457348688) (lf 3277119)) (node (lf 53328528777241) (lf 128106595147973) (lf 69826572574767) (lf 3408231)) (node (lf 129754184654988) (lf 132506252353681) (lf 208915598884956) (lf 10201194520)))) (node (node (node (node (lf 4630585349) (lf 123155772080156) (lf 4630585349) (lf 4630585349)) (lf 35737416622121) (lf 1761367) (lf 141304358756543)) (node (node (lf 14026940553) (lf 15033172035) (lf 14026940553) (lf 14026940553)) (lf 16711622825) (lf 123709890977949) (lf 3227927)) (node (lf 120409073885339) (lf 175926223028256) (lf 1612353545167495238) (lf 3539273)) (node (lf 123708011454609) (lf 1679437) (lf 132507192107241) (lf 3359091))) (node (node (node (lf 40134926016521) (lf 11275124776) (lf 40134926016521) (lf 40134926016521)) (lf 132503030849709) (lf 119311441764505) (lf 141304224751857)) (node (node (lf 46731190509573) (lf 14227767375) (lf 46731190509573) (lf 46731190509573)) (lf 104466222637210) (lf 1826911) (lf 3522845)) (node (lf 8117414157133615939724) (lf 1613893) (lf 13355992209000642732074) (lf 3490133)) (node (lf 26940786647049) (lf 14832738445) (lf 1007699) (lf 3408255))) (node (node (node (lf 42334217805837) (lf 16644407340) (lf 42334217805837) (lf 42334217805837)) (lf 8855301943827497320592) (lf 136903761928345) (lf 3219847)) (node (node (lf 14429708439) (lf 117661971955796) (lf 14429708439) (lf 14429708439)) (lf 16980091037) (lf 140202833862815) (lf 3375405)) (node (lf 14966579355) (lf 98531217821735768159698950) (lf 139104396091597) (lf 3440993)) (node (lf 26941055131685) (lf 62128917192777) (lf 1153058409375531192) (lf 835591))) (node (node (node (lf 1695903) (lf 12885450816) (lf 1695903) (lf 1695903)) (lf 12752191638) (lf 68725987057755) (lf 3326217)) (node (node (lf 119307817394327) (lf 138553498501216) (lf 119307817394327) (lf 119307817394327)) (lf 140200686117051) (lf 123710025212121) (lf 3440961)) (node (lf 53328528744465) (lf 128107668906181) (lf 110620845065368920025317422) (lf 3539303)) (node (lf 1433647) (lf 6107619411) (lf 141304224653501) (lf 123155503644696)))) (node (node (node (node (lf 4630683653) (lf 138548935098396) (lf 4630683653) (lf 4630683653)) (lf 26941055115281) (lf 12618104422856248672278) (lf 140754602934462)) (node (node (lf 7674638256168252833928) (lf 16912449603) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 136902151184537) (lf 123709890928845) (lf 3408153)) (node (lf 1286173) (lf 106115691421873) (lf 13208400242012120989734) (lf 3260747)) (node (lf 8265006124671490523280) (lf 5436448781) (lf 141303419347177) (lf 3449251))) (node (node (node (lf 92919001391241) (lf 139649252048936) (lf 92919001391241) (lf 92919001391241)) (lf 106114751766697) (lf 136903762043081) (lf 141304224686273)) (node (node (lf 14295441557) (lf 15033172047) (lf 14295441557) (lf 14295441557)) (lf 12685107373) (lf 69825498701911) (lf 3326247)) (node (lf 2080595991) (lf 4899512325) (lf 8389501035) (lf 3424599)) (node (lf 101166882300040) (lf 647239) (lf 8523800679) (lf 3539327))) (node (node (node (lf 112710479126669) (lf 12482797626) (lf 112710479126669) (lf 112710479126669)) (lf 168229171781650) (lf 9150593986187708924056) (lf 3293443)) (node (node (lf 13745439023113) (lf 16644735060) (lf 13745439023113) (lf 13745439023113)) (lf 35738356244527) (lf 9371954918371161129118) (lf 3522861)) (node (lf 1318945) (lf 44535120453701) (lf 131957301805228) (lf 3539297)) (node (lf 26941055082509) (lf 101553310987325458780586000) (lf 8389615675) (lf 17046683655))) (node (node (node (lf 1140957193) (lf 116561118134336) (lf 1140957193) (lf 1140957193)) (lf 1515673) (lf 68725718605853) (lf 3326221)) (node (node (lf 7969822186296669536392) (lf 16912449638) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 140200686117039) (lf 8302034753247350751392) (lf 3547567)) (node (lf 106113677910173) (lf 8560262138234951729288) (lf 131957436039342) (lf 3506539)) (node (lf 7449485359) (lf 51132995510293) (lf 140754468831420) (lf 138548666662936)))) (node (node (node (node (lf 319495) (lf 105564391079976) (lf 319495) (lf 319495)) (lf 62125695672337) (lf 122060287959238) (lf 141304359002353)) (node (node (lf 82814444134824463330082835) (lf 116561655005256) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 67624193450027) (lf 123709890863261) (lf 3522841)) (node (lf 10478164982626875818004) (lf 141300197695649) (lf 136904835670185) (lf 3211601)) (node (lf 3020201989) (lf 7315628109) (lf 9445818464107210014928) (lf 3391869))) (node (node (node (lf 92369178460297) (lf 109962706092076) (lf 92369178460297) (lf 92369178460297)) (lf 132504104607917) (lf 136904298930389) (lf 141303956119745)) (node (node (lf 17044108140563) (lf 16107044943) (lf 17044108140563) (lf 17044108140563)) (lf 139100906021037) (lf 69825364418591) (lf 3457321)) (node (lf 6375596055) (lf 117111747322053) (lf 7584194637) (lf 3359067)) (node (lf 1044936280432255112) (lf 1695943) (lf 141303956185273) (lf 11543085063))) (node (node (node (lf 647185) (lf 116560715481146) (lf 647185) (lf 647185)) (lf 12617973908) (lf 6376087579) (lf 3449251)) (node (node (lf 10330320810210796666888) (lf 14362132566) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 69823350956063) (lf 53332690051153) (lf 3359035)) (node (lf 53328528793625) (lf 1477220814650114056) (lf 69826572574827) (lf 3457381)) (node (lf 11068532859376786243596) (lf 132505178579089) (lf 8255135803) (lf 102264782405656))) (node (node (node (lf 5435957257) (lf 131954281152576) (lf 5435957257) (lf 5435957257)) (lf 16711688377) (lf 68725987057741) (lf 3260687)) (node (node (lf 32437673631771) (lf 139654083887216) (lf 32437673631771) (lf 32437673631771)) (lf 17114325179) (lf 9445746396616225063072) (lf 3211591)) (node (lf 123708011454623) (lf 745551) (lf 62129856946225) (lf 3342703)) (node (lf 7449468967) (lf 12544200348022960848916) (lf 2089087) (lf 102265050841116))))) (node (node (node (node (node (lf 872488965) (lf 13892812828) (lf 872488965) (lf 872488965)) (lf 26941189365801) (lf 120960776315028) (lf 14093884496544902398014)) (node (node (lf 11879456909) (lf 1695811) (lf 11879456909) (lf 11879456909)) (lf 12953526425) (lf 68725718491165) (lf 3522835)) (node (lf 10404368998033204142098) (lf 35738356162593) (lf 23891312676) (lf 3424585)) (node (lf 106113677861009) (lf 1794253) (lf 13577312605488510795824) (lf 3482023))) (node (node (node (lf 40134925950981) (lf 116559507521576) (lf 40134925950981) (lf 40134925950981)) (lf 91882494582086001678942224) (lf 123709622509781) (lf 141304358969537)) (node (node (lf 15944596496389) (lf 16644636744) (lf 15944596496389) (lf 15944596496389)) (lf 105016045559963) (lf 139103053652125) (lf 3375389)) (node (lf 103914654638229) (lf 565315) (lf 7449976939) (lf 3391829)) (node (lf 26940786663461) (lf 15906480325) (lf 1007735) (lf 3539325))) (node (node (node (lf 24740957921293) (lf 123156845821996) (lf 24740957921293) (lf 24740957921293)) (lf 132504104607889) (lf 136904298930377) (lf 3162371)) (node (node (lf 10671562903) (lf 16913129596) (lf 10671562903) (lf 10671562903)) (lf 139101174472877) (lf 140202833862875) (lf 3244331)) (node (lf 14966595743) (lf 56630687899719) (lf 8389500973) (lf 3342687)) (node (lf 1342130966160048171) (lf 62127843418185) (lf 140754200232120) (lf 14227767303))) (node (node (node (lf 1433745) (lf 16644522042) (lf 1433745) (lf 1433745)) (lf 1556664) (lf 122060556427418) (lf 3178761)) (node (node (lf 84122774184073) (lf 15033221216) (lf 84122774184073) (lf 84122774184073)) (lf 12953575611) (lf 1585320401457348640) (lf 3350935)) (node (lf 35736342732817) (lf 119311039013063) (lf 69826438324327) (lf 3424615)) (node (lf 1062952877965025420) (lf 5839167571) (lf 1711436586065690716) (lf 13892780056)))) (node (node (node (node (lf 1409392645) (lf 10469818396) (lf 1409392645) (lf 1409392645)) (lf 62125695688745) (lf 47834326425623) (lf 140203773386943)) (node (node (lf 11879587985) (lf 835651) (lf 11879587985) (lf 11879587985)) (lf 16711622809) (lf 139103053766869) (lf 3277079)) (node (lf 102265185861787) (lf 1441187619047604256) (lf 1612353545167495206) (lf 3162443)) (node (lf 7084274890716363292816) (lf 5436448837) (lf 132507192107217) (lf 3391859))) (node (node (node (lf 40134926082057) (lf 131952670539816) (lf 40134926082057) (lf 40134926082057)) (lf 106114751783081) (lf 123709622509769) (lf 141304224751841)) (node (node (lf 10182728842672787832836) (lf 14228774996) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12617998490) (lf 53332690034775) (lf 3178785)) (node (lf 8117414157133615890572) (lf 46734412161093) (lf 1941613) (lf 3539285)) (node (lf 1333091880732508196) (lf 8707854109071898083468) (lf 1007667) (lf 3441023))) (node (node (node (lf 9887797112474236461060) (lf 138550008840236) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 8855301943827497287824) (lf 8265118743802991411352) (lf 3227907)) (node (node (lf 117658348617879) (lf 123159530176596) (lf 117658348617879) (lf 117658348617879)) (lf 139100905906333) (lf 140202699612375) (lf 3391789)) (node (lf 12819095703) (lf 13826064583) (lf 139104396091565) (lf 3473761)) (node (lf 26941055131661) (lf 53331750363153) (lf 8523849851) (lf 16107044871))) (node (node (node (lf 1695919) (lf 109964048269376) (lf 1695919) (lf 1695919)) (lf 1556630) (lf 53332555816989) (lf 3178765)) (node (node (lf 119307817394325) (lf 139653010145376) (lf 119307817394325) (lf 119307817394325)) (lf 12953575599) (lf 141302345490653) (lf 3473729)) (node (lf 53330676293657) (lf 8560262142083443769540) (lf 110621361578709332567638062) (lf 3359083)) (node (lf 3288719403) (lf 5839151123) (lf 141304224522429) (lf 10201382936)))) (node (node (node (node (lf 4630814725) (lf 139648446742556) (lf 4630814725) (lf 4630814725)) (lf 62125695672361) (lf 12618104419007622332438) (lf 1153061708313116862)) (node (node (lf 1543675923) (lf 17046683715) (lf 1543675923) (lf 1543675923)) (lf 136901614182553) (lf 139103322218709) (lf 3424537)) (node (lf 51129237020685) (lf 141300197744829) (lf 136905372803273) (lf 3293515)) (node (lf 24741763391493) (lf 6241755205) (lf 132507057856689) (lf 3187075))) (node (node (node (lf 110511187435657) (lf 102266124582956) (lf 110511187435657) (lf 110511187435657)) (lf 97318390276241) (lf 119311441666201) (lf 141304224555201)) (node (node (lf 14295474325) (lf 15034081376) (lf 14295474325) (lf 14295474325)) (lf 12685107357) (lf 53332690001951) (lf 3375401)) (node (lf 4228112411) (lf 5704884293) (lf 7315742765) (lf 3473751)) (node (lf 127555698294953) (lf 778319) (lf 8523800663) (lf 10200743943))) (node (node (node (lf 112711552966797) (lf 109963645616186) (lf 112711552966797) (lf 112711552966797)) (lf 12685090965) (lf 1794139) (lf 3326211)) (node (node (lf 18143619768329) (lf 138552693194836) (lf 18143619768329) (lf 18143619768329)) (lf 35738356244511) (lf 9371954918370892693662) (lf 3178801)) (node (lf 18144022470681) (lf 44535120453641) (lf 138554371571884) (lf 3375461)) (node (lf 59926672416781) (lf 101553901283135817486237712) (lf 8523833451) (lf 85772107743256))) (node (node (node (lf 5435957261) (lf 117660629778496) (lf 5435957261) (lf 5435957261)) (lf 2039993) (lf 53332555767885) (lf 3162383)) (node (node (lf 7969822190145161576584) (lf 17046683750) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 140200686117023) (lf 9445746397716005191840) (lf 3178821)) (node (lf 123705863954589) (lf 8560262142083443769480) (lf 139654017433774) (lf 3211631)) (node (lf 4228243499) (lf 1531274456545771588) (lf 140754468700348) (lf 139648178307096)))) (node (node (node (node (lf 581639) (lf 11274838056) (lf 581639) (lf 581639)) (lf 35737416572945) (lf 999917878962077846) (lf 141304359002337)) (node (node (lf 1220629) (lf 117661166649416) (lf 1220629) (lf 1220629)) (lf 67624193450011) (lf 139103322218653) (lf 3195163)) (node (lf 10478164982626875817996) (lf 9445602264933595545776) (lf 136355549880520) (lf 3244369)) (node (lf 1315075283132653572) (lf 7315496973) (lf 8892402629997261095088) (lf 3416479))) (node (node (node (lf 109961364504713) (lf 11543371820) (lf 109961364504713) (lf 109961364504713)) (lf 132503030833297) (lf 123709622493337) (lf 141303419248833)) (node (node (lf 47830433718291) (lf 16107823216) (lf 47830433718291) (lf 47830433718291)) (lf 139100906021021) (lf 105784551419033653416149022) (lf 3506473)) (node (lf 6375858207) (lf 13691846853) (lf 7584194605) (lf 3211615)) (node (lf 32438747504683) (lf 1827023) (lf 141303956054201) (lf 12482723847))) (node (node (node (lf 647199) (lf 117660227125306) (lf 647199) (lf 647199)) (lf 1507476) (lf 104576584825608357357961242) (lf 3482023)) (node (node (lf 1261025489527685140) (lf 131955757547606) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 69823216705583) (lf 53332690051105) (lf 3391803)) (node (lf 53330676293663) (lf 1477224663142154248) (lf 62129856929839) (lf 3506533)) (node (lf 130304812916909) (lf 132506252353737) (lf 2072701) (lf 105563317338136))) (node (node (node (lf 5436088337) (lf 16644571200) (lf 5436088337) (lf 5436088337)) (lf 12416524441) (lf 53332555702301) (lf 3293455)) (node (node (lf 32437539397651) (lf 16913465468) (lf 32437539397651) (lf 32437539397651)) (lf 17114325167) (lf 7315431461) (lf 3227975)) (node (lf 106113677893785) (lf 876623) (lf 62129856716849) (lf 3375473)) (node (lf 7449600047) (lf 1531274456545656852) (lf 69826975096895) (lf 105563585773596))))) (node (node (node (node (node (lf 1409359877) (lf 116558702215196) (lf 1409359877) (lf 1409359877)) (lf 35737416622125) (lf 118761551593620) (lf 14093884496544365527102)) (node (node (lf 10805715081) (lf 14227767363) (lf 10805715081) (lf 10805715081)) (lf 16711688377) (lf 123709890978005) (lf 3277077)) (node (lf 10404369013426501148690) (lf 1441187619047604256) (lf 195720318058532) (lf 3457353)) (node (lf 123705863905425) (lf 1794255) (lf 1657386792661942320) (lf 3506545))) (node (node (node (lf 22541666230281) (lf 117659019165736) (lf 22541666230281) (lf 22541666230281)) (lf 97318524526761) (lf 119311441764553) (lf 141304358904033)) (node (node (lf 46731190542357) (lf 138551887888456) (lf 46731190542357) (lf 46731190542357)) (lf 12752224443) (lf 8265136760400524181660) (lf 3391773)) (node (lf 121508719730837) (lf 581699) (lf 7315742763) (lf 3424597)) (node (lf 22542605918217) (lf 13758931085) (lf 974931) (lf 3359103))) (node (node (node (lf 42333143965709) (lf 11543560236) (lf 42333143965709) (lf 42333143965709)) (lf 7084346957107568115856) (lf 123709622395033) (lf 3187075)) (node (node (lf 118208171548823) (lf 17046683727) (lf 118208171548823) (lf 118208171548823)) (lf 12684992669) (lf 140202833862871) (lf 3309867)) (node (lf 10671579287) (lf 98530627489893313900199942) (lf 7315497005) (lf 3375457)) (node (lf 1342130966965370923) (lf 44535388905489) (lf 136904768684216) (lf 14362001415))) (node (node (node (lf 1695889) (lf 138550948364346) (lf 1695889) (lf 1695889)) (lf 12752191638) (lf 1810525) (lf 3211529)) (node (node (lf 119307280507029) (lf 131956428636256) (lf 119307280507029) (lf 119307280507029)) (lf 106115691405487) (lf 1585320401457250336) (lf 3375425)) (node (lf 53330676293661) (lf 128107668906183) (lf 69826438324271) (lf 3457383)) (node (lf 129754989961356) (lf 6107603027) (lf 1711436586065690716) (lf 116558433779736)))) (node (node (node (node (lf 2483134469) (lf 131951865233436) (lf 2483134469) (lf 2483134469)) (lf 62126769446959) (lf 52232641372183) (lf 140754603065566)) (node (node (lf 14027071633) (lf 16107044931) (lf 14027071633) (lf 14027071633)) (lf 106115288604825) (lf 121510733455517) (lf 3326231)) (node (lf 119857371906203) (lf 1441187619047604256) (lf 1612353544697462822) (lf 3195211)) (node (lf 8265006124671624773784) (lf 6241787981) (lf 132507192074449) (lf 3424627))) (node (node (node (lf 79790579942186610048679940) (lf 16644374568) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 132503030849705) (lf 136904298930391) (lf 141304224751809)) (node (node (lf 10537345173) (lf 14362001487) (lf 10537345173) (lf 10537345173)) (lf 12752216218) (lf 69825498701915) (lf 3309861)) (node (lf 4228128799) (lf 5167980613) (lf 7584194667) (lf 3359063)) (node (lf 1333091880732508168) (lf 1695823) (lf 679987) (lf 3473791))) (node (node (node (lf 9887797121270329483268) (lf 139649520484396) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8855301943827363070096) (lf 9150593986187843240088) (lf 3252619)) (node (node (lf 1253401) (lf 14227914836) (lf 1253401) (lf 1253401)) (lf 9298023808194401632412) (lf 140202699579551) (lf 3440941)) (node (lf 14966579351) (lf 14362984647) (lf 132507057627309) (lf 3490145)) (node (lf 59926403964965) (lf 62127843385361) (lf 8389615723) (lf 2031623))) (node (node (node (lf 113261375897744) (lf 12885549120) (lf 113261375897744) (lf 113261375897744)) (lf 1581241) (lf 68725718605909) (lf 3195149)) (node (node (lf 119307280490633) (lf 16107044966) (lf 119307280490633) (lf 119307280490633)) (lf 12953575583) (lf 123709890961569) (lf 3506497)) (node (lf 53330676293649) (lf 7969930299079227113608) (lf 110621361574202983892762670) (lf 3391851)) (node (lf 3288719399) (lf 1744981) (lf 139104127525053) (lf 131951596797976)))) (node (node (node (node (lf 73735) (lf 94569274638376) (lf 73735) (lf 73735)) (lf 35737416605713) (lf 12618104422856248573974) (lf 140203706269886)) (node (node (lf 1812127763) (lf 13422420040) (lf 1812127763) (lf 1812127763)) (lf 1531963) (lf 123709890928797) (lf 3473689)) (node (lf 10477894764999764770828) (lf 141300197744817) (lf 136905372803241) (lf 3342667)) (node (lf 3020234789) (lf 7315497029) (lf 141303419314353) (lf 3219847))) (node (node (node (lf 110512261177481) (lf 105564659515436) (lf 110512261177481) (lf 110512261177481)) (lf 132503030833321) (lf 136903762043033) (lf 141303956250849)) (node (node (lf 116558702772373) (lf 835663) (lf 116558702772373) (lf 116558702772373)) (lf 16980091067) (lf 69825498701855) (lf 3408169)) (node (lf 6375596059) (lf 5704818693) (lf 68726792478765) (lf 3490135)) (node (lf 127555698237576) (lf 909391) (lf 7986798679) (lf 10469212167))) (node (node (node (lf 112160656195725) (lf 12482895930) (lf 112160656195725) (lf 112160656195725)) (lf 12617973908) (lf 6376104027) (lf 3350935)) (node (node (lf 18143619751945) (lf 139652204838996) (lf 18143619751945) (lf 18143619751945)) (lf 69823350956091) (lf 9371950412022486253726) (lf 3195187)) (node (lf 35736342749213) (lf 44535120437257) (lf 1957999) (lf 3391845)) (node (lf 11068532859376786292772) (lf 101553901350691461298487312) (lf 8523833435) (lf 92369177608216))) (node (node (node (lf 2214731785) (lf 123158187999296) (lf 2214731785) (lf 2214731785)) (lf 12953526441) (lf 68725987057749) (lf 3211535)) (node (node (lf 7969822190145161560200) (lf 16644964464) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12819325103) (lf 9445746397716005126304) (lf 3227973)) (node (lf 106113677910169) (lf 8560262142083443753096) (lf 1974385) (lf 3285391)) (node (lf 7449468971) (lf 1531274456545771540) (lf 1153060608667254972) (lf 92369446043676)))) (node (node (node (node (lf 1122313) (lf 109962437656616) (lf 1122313) (lf 1122313)) (lf 62126769446953) (lf 122060287959190) (lf 141304359002305)) (node (node (lf 15944596496403) (lf 123158724870216) (lf 15944596496403) (lf 15944596496403)) (lf 11585104751532957909034) (lf 139103053717709) (lf 3244315)) (node (lf 10478164982626875768844) (lf 9445602264933595545760) (lf 136355549880488) (lf 3260753)) (node (lf 56628003282983) (lf 14027432133) (lf 9445818464107209818288) (lf 3441021))) (node (node (node (lf 109962438246537) (lf 13892943916) (lf 109962438246537) (lf 109962438246537)) (lf 106114751733905) (lf 136903762026697) (lf 9482770506747171569856)) (node (node (lf 47830836387863) (lf 2031695) (lf 47830836387863) (lf 47830836387863)) (lf 12953559213) (lf 105785658228184424664121374) (lf 3522857)) (node (lf 10805829787) (lf 14228717765) (lf 68727060930637) (lf 3244383)) (node (lf 58827026571307) (lf 1958095) (lf 136904835801273) (lf 12885426183))) (node (node (node (lf 647215) (lf 123157785346106) (lf 647215) (lf 647215)) (lf 1540244) (lf 14967087323) (lf 3514795)) (node (node (lf 1261021641035644936) (lf 16644751446) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 69823216705567) (lf 53332689952801) (lf 3440955)) (node (lf 18143888220177) (lf 1477224663142137864) (lf 69826572574823) (lf 3539301)) (node (lf 103365905588364) (lf 123709085524113) (lf 1711436586065690716) (lf 10201096216))) (node (node (node (lf 5436219409) (lf 138551351017536) (lf 5436219409) (lf 5436219409)) (lf 16711622825) (lf 68725987057693) (lf 3326223)) (node (node (lf 50031738724379) (lf 17047683198) (lf 50031738724379) (lf 50031738724379)) (lf 17114325151) (lf 23891640388) (lf 3342663)) (node (lf 106113677893777) (lf 876635) (lf 62129722499121) (lf 3408241)) (node (lf 16040468655) (lf 121510599237781) (lf 69826438225983) (lf 10469531676))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x240e23684ad09c9 0x11f61e4847d09d1 0x241624884a50711 0x215442d833107e9) (w 0x24262b88610920f 0x242e0c0817500dd 0x1b5633a87950da9 0x17ca486c5d30bc1)) (q (w 0x12542f8490f8586 0x19343c887109223 0x97a489c0030702 0x12641c44915813a) (w 0x1e7439249178912 0x123424f83889233 0x1bc633086f09237 0x13c248ec2f110d9))) (q (q (w 0x1e143ad491f87c6 0x1936327864c9243 0x3f4338864f8006 0x248e08f811b009e) (w 0x1ba4183492580e2 0xfdc39289278cb2 0x19da495c5af1253 0xc03086490f2e)) (q (w 0x12407e80fb125b 0x1a9a497c11f0236 0x1f040cf892f124e 0x24c610888971106) (w 0x14040e885ab053d 0x1d5436e811f07ee 0x198c32c86a50e46 0x6b20e8c7610ec6)))) (q (q (q (w 0xfdc39286590d6e 0x24c40e8850d0b4e 0x65c03885571256 0x1e4c37541d18422) (w 0x7460b381d08d4b 0x2294495c5170b85 0x7460e8881f04e2 0x1f84498c27304b9)) (q (w 0x22840e8809d014e 0x20ec48d889b08ce 0x21b415b88550592 0x200448b889f0586) (w 0xbfc0378899120a 0x17cc44c82d10ae2 0x24d63d487609267 0xa2c2e149378eaa))) (q (q (w 0x1bc48a81d09273 0x226417d82ff10aa 0x247416888a10ae2 0x24cc2a685ef1076) (w 0x227c482880108ce 0x226448d889b122e 0x245e086846483a3 0x245a48ec2750b85)) (q (w 0xb2c15b838905fe 0x7442f885f50a96 0x74630788990c26 0x972499c0330365) (w 0x24f6139893b8166 0x171249fc3e309ed 0x250e14089418886 0x5b423b87e11136))))) (q (q (q (q (w 0x119c0a9893f113e 0x2004485893e928b 0x226423b8483113e 0x12d4273494788ce) (w 0x1c6433b83d500c2 0x1c3438786470c96 0x1434299819f0702 0x11ac23d85b70bc2)) (q (w 0x10ec214889f113a 0x1f0449585c5103e 0x9d42bb88971106 0x197c3b0879b0e9e) (w 0x1ba437786630cb2 0x1c42e9830b0dce 0x198e21d891e8c97 0x25144a3864b1135))) (q (q (w 0x247e3ce879a8c97 0xc2c2f189458dd2 0x25263f0894782da 0x1e74374494b9282) (w 0x253e4a2830a929b 0x25264a582811291 0x198c24384930711 0x198e44c8949113e)) (q (w 0x13bc071801f0125 0x1ba418382030b8a 0x13be1f1886d0d26 0x10bc1fb83e51139) (w 0x196439285c51293 0x13be40080a709de 0x252e0c3844909f1 0x13ba4a8c5171271)))) (q (q (q (w 0x200413a84ef82c2 0x254e43683ab0936 0x1aac4a486610e59 0x10c041811f09f2) (w 0x25564a587e1014e 0x21b232fc65f0e55 0x255413a880109de 0xe24245880102c2)) (q (w 0x198c44d889912a6 0x1f8445388550ba6 0x13be43683e31296 0x207c33a820b00c1) (w 0x168c33685170c8e 0x7541ce852d009e 0x47c2f380bf000a 0x1e7c06e80e3060e))) (q (q (w 0x196c34986e90d52 0x252439287270cb2 0x10bc400889d014e 0x13c40a9808d1216) (w 0x252c3f084ef127e 0x226444b87c107c6 0x174c331889b00e2 0x13be453886d10aa)) (q (w 0x2272331c16d0615 0x2bc12e46a9886e 0x14416381e89293 0x59c10888011076) (w 0x145c40f830b0612 0xa042e185910b16 0x196437486630fc2 0x13bc44f85e30f36)))))) (q (q (q (q (q (w 0x1bc2e988a50c96 0xbec17f886d10aa 0x155c30982d105e2 0x183c45088990ae2) (w 0x13920e8c1d1114e 0x195c33f41e988fe 0x192e37f84ef80c2 0x97a33fc2b504bd)) (q (w 0x1e54332494b816a 0x199603080310cea 0x1ba4a9c78b0b61 0x120c2f14955830e) (w 0x25663d4879892af 0x1b9a4adc79d0d25 0x14b42f9495d8f52 0x25863c9873292bf))) (q (q (w 0x259620989638f5a 0x13924b3c1610621 0x1d8428649698966 0x25b605c826692d7) (w 0x1eb24b7c2d104c9 0x9a24b8c7650f26 0x1ccc20989738172 0x1e9a4bac7ad0cb6)) (q (w 0x59c18649778f52 0x11e40b384e492f3 0x1d963c9876492f7 0x1df23d3c95d0f4d) (w 0x25f6300895d92ee 0x247c3bf497f8b06 0x260e3ce87489303 0x2616272879b8f36)))) (q (q (q (w 0x1d3a4c3c4430b8d 0x2626377874f8ea2 0x2514188498b89ca 0x263e25185f4931b) (w 0x101a4c8c4970809 0x53406649938656 0x9724cac26504d2 0x1e5c387499784ea)) (q (w 0x266603083810cee 0x26762b0899b8ab2 0x267e2e284291329 0x26524d0c7a90ef9) (w 0x10a42e249a38816 0x52e0a5810e934b 0xc324d3c9770e8d 0x9d42e249a98f4e))) (q (q (w 0x112c21a88de9357 0x235c31188d2935b 0x1e4c3ac49af919a 0x76c28186cf0eb3) (w 0x26ce1ee84fa9363 0x21f24dac8ad00dd 0x234a4dbc295051e 0x172a220c44b0882)) (q (w 0xf942d849b98c5a 0x172e22585ca9377 0x9624dec94d0d4d 0x90442449bf857e) (w 0x8dc43d49c1906e 0x1d5a119c9c10466 0x260c392494d929a 0x1b324e0c4e91307))))) (q (q (q (q (w 0x1e5c34e46cd8f3a 0xfe24e1c6890d3b 0x196c3a549c587ca 0xdcc1cf83408cb7) (w 0x112c2e349c786ea 0x272e2a685f29393 0x112c4e6c51b0b8d 0x9624e8c289139f)) (q (w 0x15144d849d38586 0x275614482589363 0x1dfc4ebc79d0ead 0x276e2c4850913b3) (w 0x1b424eec22d00dd 0x1aaa368c7a10f0a 0xeec1ba46ab8cc2 0xbb413149df8772))) (q (q (w 0x278e3a887a293c3 0x27963ad87850e51 0x1842174c2e900dd 0x7c0dd49e785e2) (w 0x27ae31785c493d3 0x9f413449ed8886 0x27c621f85c693df 0x17824f9c7850f41)) (q (w 0x9aa368c1db0da2 0x16ac2f149f585e2 0x27e60a1826293ef 0x17824fdc5d30bc5) (w 0x27fe2e689fd8a8a 0x24ea500c27d036d 0x9fc2e34a038512 0x962503c43f140b)))) (q (q (q (w 0x282e3ec8a098592 0x28361d283a30be1 0x8dc0dd4a0f8682 0x13ec0a2818c9423) (w 0x119c2f84a1389e2 0x1e743534a158a5a 0x285e50488168d4f 0x99a50cc2c904bd)) (q (w 0x26843b04a1b85f6 0x287631785c29343 0x1ba50fc47709d1 0x1e6217ac2f305ea) (w 0x288e3028a2192ee 0x1012512c2d104c5 0x146c5024a278946 0x28ae168830c9453))) (q (q (w 0xa2c516c0b504b9 0x146c2228a04945f 0x28ce14582589463 0x127451ac2cb0be9) (w 0x28e624e85f4946f 0x172a51dc5150b81 0x96a51ec2950a36 0x89c0374a3f815e)) (q (w 0x29062598604844f 0x1c5a173c2e705d1 0xba634783810cae 0x187432bc4c70c25) (w 0x196439283f89487 0x1c941688926948b 0x291e165825a924f 0xab2524c6190be9))))))) (q (q (q (q (q (q (w 0x14b42f84a4b8216 0x293e15982a8949b 0x9c4528c2cb04b1 0x2956138825894a7) (w 0x160252bc70f0701 0xa0c4e94a598abe 0x2976141825894b7 0x42608482f90551)) (q (w 0x97a52fc27312e5 0x298e0578a618596 0x1e7c393c7930e4d 0x234431888cc94cb) (w 0x16a42d6860494cf 0x29a62ec829e8b5b 0x181e30485a50c0d 0x18261ad807b06b1))) (q (q (w 0x13fa535c3e50825 0x1dc1874a6d8a4a 0x18c0c94a6f80f2 0x524086418f831e) (w 0x29c62e685e08327 0x29ce11183d10b11 0x181a53ac7970c91 0xe0253bc55f0966)) (q (w 0x1ba386c6470e1a 0xe220ffc08d03fe 0x8c40374a798a96 0xe40dc4a7b848a) (w 0x8be117806e94fb 0x13c24acc9590db5 0xb0c2fa4a7f8986 0x514046806e9503)))) (q (q (q (w 0x19ec3bb86e29507 0x2a1e03082e3150b 0x1c640b8802d07a5 0x18433a86470d5a) (w 0x1f40d681b103f2 0x2a2615882588c8f 0x1cba545c461021d 0x1234204472f8f52)) (q (w 0x5b44c685e0951b 0x1d5e3ab8500951f 0x1784548c9450611 0x288e51185e09527) (w 0xd7254ac0c904d1 0x5e44aa4a978796 0x2a66352869492ab 0x2a7606e8a9b860e))) (q (q (w 0x9a413280b905a2 0x2a863a88698953f 0x19461c086510e25 0x6ca389c1950361) (w 0x11242e240e981d2 0xb40714aa38502 0x1712553c163154b 0x2aae1498aa9886e)) (q (w 0xff2556c0c904cd 0xcc44e24aaf8662 0x2ace29e85009563 0x37255ac479155d) (w 0xcc42844ab782da 0x2aee06484209573 0x26ec39187a90f15 0x1e2e1f285b707f2))))) (q (q (q (q (w 0x1ada4ddc2cb1029 0x256c3924abd93ae 0x1aec3c286968e4b 0x2afe4e08aae92b7) (w 0xe02560c1610615 0x27941fc47118e22 0x2b161e584e89587 0xd7c18786a50e09)) (q (w 0x1ae2563c3cb02da 0x2b2618786a58d4a 0x18b44764acb8362 0x2b3e3158950959b) (w 0x2a9a568c98909d1 0x1e4c35c4ad3814e 0x2b5635281b08d73 0x19d232cc6590ead))) (q (q (w 0x1d5e03087190f2a 0x171232ec65d0d75 0x196437446bb8896 0x96a56cc53d15af) (w 0x2cc12d4adb816a 0x2b7e14a894095bb 0x142a570c2931281 0x19dc0304ae3868a)) (q (w 0x1986330869a95cb 0x178234ac7930d29 0x278c34c469b8a72 0x1d6e4f9875a8d33) (w 0x58c27449f38bbe 0x2ba63ad84fe95cf 0x1b540304aeb8bc2 0x8e4114806e8dab)))) (q (q (q (w 0x2bb61a2850e8453 0x1784577c9810b11 0x145c29c88fa95e3 0x2bd63ac84fe95e7) (w 0x171257bc6391255 0x2bee31d8af9885e 0x179c57eca6507ed 0x2c06163825895ff)) (q (w 0xfda581c33109fd 0x11142e44b058b56 0x11dc1fb4b078a2a 0x2c2e2ac89129613) (w 0x112c28d803906e5 0xfe44f284fe86e7 0x2c3e1f28331161b 0x95a588c75b0a01))) (q (q (w 0x1d2c2744b138582 0x2c5e168826c962b 0x2c665848a650bc5 0x119258dc3cd06b9) (w 0x5044fc4b1d891a 0x2c7e0a0826293f3 0x17e2590c2cb1465 0x2a641884b238a5a)) (q (w 0x9d41334b2581c2 0x2ca622285c0964f 0x14543204b2b8a2a 0xe02596c5c70b8a) (w 0xa0c12b47178e2e 0x2cc623f85e2965f 0xa2c12b4b338ba6 0x278613b89e0966b)))))) (q (q (q (q (q (w 0x1cca59bc54b0be1 0x1cce272865b8cb6 0x104459cc72f0e01 0x2cf61a28b3b86b2) (w 0x112c28d803906ed 0x19a63c88668967f 0xa37bc7910ded 0x1812322c7950c8a)) (q (w 0x1e7c2ef4b418b9a 0xfac25684109687 0x2e4255841e968b 0x2d2617d8612968f) (w 0x16225a5c2f104c9 0x3141354b4d8796 0x2d3e1f2841484d7 0xfd25a8c5a707ed))) (q (q (w 0x17a25a9c5e30b56 0xc82395c72b13c6 0xee42d049e385e2 0x32407a4b55877e) (w 0xbf417f806e96af 0x277611f89dc96b3 0x2d6e17782ed00dd 0xe225aec0b90825)) (q (w 0x17a25afc5a30752 0xf941fb4b618a8a 0xfc61f8850496c7 0x25aa5b2c28f0645) (w 0x153c2cf496b8f52 0x21a4259885c96cf 0x11841544b6990be 0x19ee3bb867a96d7)))) (q (q (q (w 0x1bd2542ca8500c1 0xe1c2544b6d8e1a 0x17342f144a98706 0xef41dc84f896df) (w 0x2dce2ab858696e3 0x1ab25bac55f10c1 0x1042356c6750f2a 0x1825bbc4e306a6)) (q (w 0x12e44cc46ad8d5a 0xbec1534b798976 0xe841d4859e96f7 0x2dfe28c81b496fb) (w 0x142a5c0c0c90839 0x9923b0c7a90ec2 0x2bf42f14b8384fa 0x2e16263861695fb))) (q (q (w 0x99a5c3c45f0c25 0x32c1334b8984f2 0x1e5c36181c49717 0x1ba33bc0610cee) (w 0x12ac20d417382e6 0x1c3c3cb87748d87 0x1a7a387c3810ad6 0x193608280030c9a)) (q (w 0x8ae11e822b00dd 0x13c24a9c7a912a5 0x184a5c6c3dd085a 0x1ea436d4b8f898a) (w 0x1b8637986e08db7 0xa5c8c33106b5 0x2a1417046498c92 0x18042c1813d0442))))) (q (q (q (q (w 0x8863018583041a 0xb860018a750d11 0x178a33dc67b00c1 0x157c2864a75960a) (w 0xbc43148320950b 0x48e0918a8a9727 0x13522bac3bf0ae9 0xef426844d5877a)) (q (w 0x135e1de84d689a3 0x15ca269c3bd09a5 0xef45414573877e 0x7fe1df81fe9507) (w 0x185a545c637160d 0x640614b0785f6 0xf5e1d883d68187 0xd1a1e9c3b107a5))) (q (q (w 0x741a44347803a 0xd2e00e834a8693 0xc2017c017005d 0xc9419c4031802e) (w 0x12fe1da84be8673 0x130225ec3b50979 0xedc2b744c1876a 0x15ae1db856a8adf)) (q (w 0x15b21eac3b107a9 0x64060456d876e 0x68600d81a08183 0x1c3a332c0170cc9) (w 0x16dc59e470f876e 0x2d7e5aa8b5e967b 0xa323c3b10c8d 0x194c00146558caa)))) (q (q (q (w 0x194e33c80608007 0x18233ac67500c1 0x1a0404040618cfa 0x19e6341809a8103) (w 0x94a04dc6850135 0x1b64129467d8dae 0xe0638a838084a7 0x14aa22ec73b08b9)) (q (w 0x1dc429546818ede 0x1a163b6852a8d07 0x16c2295c7730a55 0x1e3c2d846d78f1a) (w 0x11763d4845c8b63 0x1c1a342c7a90d09 0x1e143b346d98f0a 0x1c563c287828e0f))) (q (q (w 0x1c22341c7850d05 0x1d4439b47098ea2 0x1b763ce86dc8e6f 0x1a0233cc79d0cf1) (w 0x1e7436b46818f3a 0x1c163c987048daf 0x1b4a2d8c7930b61 0x1bcc35f46d38de6)) (q (w 0x26e379809a8d7f 0x1b02379c7950df1 0x1e5433a46c18f2a 0x19be3cb866e8ceb) (w 0x295a324c7970c91 0x1e5c33e46f98f2e 0x1bf63c886fc8cfb 0x1ac2345c7910d15)))))))) (q (q (q (q (q (q (q (w 0x1e4412946b18f22 0x1c7e3bb871e84a7 0x182001c7430005 0x1d0c1c040618e86) (w 0x19ae372866a8703 0x1a3a339c6e50ce5 0x1b94351468f8dca 0x1ace37286b28d47)) (q (w 0x1952364c6e50d91 0xc9c1a346558dca 0xd261938348868f 0xd1a1a5c3270695) (w 0xecc1a443478766 0xd2e1d9834a8693 0xd3a1a6c3bb0699 0x4bc323434f8776))) (q (q (w 0x1b960cb8ad88c8f 0x1c42230c4610559 0x178423984850b9e 0x14e4416473b8bd2) (w 0xea41d284088e87 0x1d9e17d82ae8ea3 0x1d12113c235044d 0x14c44cc476d89de)) (q (w 0x59c08d476f841e 0x65c0d8477188fe 0x1dde10c85888ee7 0xd2a3c1c1971565) (w 0x21ea3c2c3b30c96 0x1ae43c0478d850e 0x8542c4478f8b12 0xf2c34a8b148f23)))) (q (q (q (w 0x1e560cb85008f27 0x1e5e16884ab0c25 0x229a3cec02d152d 0x2b4a3d4c8e10866) (w 0x1e4e0b184790f26 0xc3a52bc2110611 0x2114424816d043e 0xfcc2744a9794ae)) (q (w 0xf2c55283f386be 0x2b660b68ab3805a 0x2aca088c1110255 0x2662095c7050e9e) (w 0x1b641ad4ab38792 0x1b6434b4b158d2e 0x2c5658a80e2972b 0x2b1e016821f158d))) (q (q (w 0x2ae25cbc4330b81 0xb242fa4b998a7a 0x18bc30c88809737 0x2e7e1f483f6973b) (w 0x2e8641f8a791091 0x84e109804503b5 0x38a5d1c02d0361 0x26625d2c02702d6)) (q (w 0x17da5d3c4af096e 0xf042c44ba98a9a 0x2eb623a8ba69757 0x2740538b131025) (w 0x2ec61988504975f 0xd225d9c7050f01 0x180a5dac6530dfa 0x29025dbc5b30abe))))) (q (q (q (q (w 0x14f45054a418b6a 0x2edc3d787150b06 0x87c3fa82750abe 0x18643f687dd0fde) (w 0x29aa5dcc62f0c56 0x2eee3d8873712e6 0x1fd42ec82d71771 0x1f6c31786190fba)) (q (w 0x17dc16487d89773 0x282a5dec52d0a7a 0x2e6c3ec4a0b832e 0x276455c4bbf842a) (w 0x2f065de8a0b0b12 0x2f0e3c3874f09d1 0x1fac1e58bbf1781 0x171421987e1085e))) (q (q (w 0x59c0564bc184ea 0x2abc1fa84e907d2 0x19ec5d3868708ea 0xcc41af802b004a) (w 0xf0c5d34025896e 0x159401280ad879a 0x16cc30286030ad2 0x28aa012c5d905ae)) (q (w 0x1f54308821102ce 0xb24165858b0fb2 0x943fa85f50be2 0x963f187b50fbe) (w 0xb0c2fb85950645 0x197c3a780250fba 0x1d744bb86f10e12 0x282c28287550ebe)))) (q (q (q (w 0x2f043f787ed0662 0x10bc21987eb0fc2 0x9613a85c30b8a 0xb2c16889790fa9) (w 0x157c3fa85f50c22 0x1bc43bf85830aae 0x282c280875f13ae 0x1fbc3f68bbf177a)) (q (w 0x171426c844d0a2a 0xf0427b45958b86 0x1c2420883590956 0x14143aa875d0e5e) (w 0x16dc1a283311416 0x1fac22287e10fda 0xf9413a85c50b2a 0x274c3ee45958fd2))) (q (q (w 0x9d45dc80250b2a 0x1e9c5db40258fb6 0x176416b85958612 0x25e62ab85828d0f) (w 0x85429e83cb13b5 0x18044b1841093b7 0x2ef613a82589773 0x2a5c5dfc2751411)) (q (w 0x2b6254bc62b0c5a 0x1d3c37587050d2a 0x17645db4ad98dde 0x96c165880c9783) (w 0x239455b809d014e 0x29c4dd825a978b 0x2f044768ab7013a 0x1a5413480b9178a)))))) (q (q (q (q (q (w 0x2a5c37386eb12ee 0x25bc13a86190c5a 0x9d42e349bb84ea 0x2f160cb8842952f) (w 0xfda4ddc9bb0049 0x1e1a5e3c0a708f2 0x2f0c2c34bc98e9e 0x32c269841a9797)) (q (w 0x2f3e4ec8582979b 0x8540cb853d0a02 0x157c5de82c9106e 0x26ec5ce862f10f2) (w 0x1e1c330812a9377 0xf2c2c387890f02 0xc4437288348257 0x5b410f8bbd0592))) (q (q (w 0x18bc428862d10be 0x2f4e397869097a3 0x2f563748919178d 0x26ee01289bb17a1) (w 0x8445e8c0a7153d 0xb241658849101e 0x239c0b68275177a 0x18b431589bb10f6)) (q (w 0xc3a4ddc0250c5e 0x2b6610f816d15b2 0x2f5e0b681611015 0x2f425ecc96f0611) (w 0x37a5edc80102c2 0x974134809d0172 0x2f443ca87f897bb 0x2f6a5efc27517ae)))) (q (q (q (w 0x17c42968bdf088a 0x275c34a8bdd005a 0x17145ec86e90dd6 0x87c13a82c90596) (w 0xb5c5204bdf8bea 0x29342c44be18bb2 0x2f7e5ef802497c7 0xe74061852505d1)) (q (w 0x161c04b80fb01fe 0x46c08f80db0b12 0x1d3435586610e2a 0xb41e584e90ea6) (w 0x21dc436816308f2 0x21ac205842f0866 0x1402174c0a710de 0x65c5e38be593ca))) (q (q (w 0x21d41f288770a7a 0x2fa63308bdc97cf 0x65c1988ac31571 0x2f9c222886d0a7a) (w 0x9d42e2887507ca 0x1ff40538b9b106e 0x2142561c2c30596 0x1ff410a8ac305d2)) (q (w 0x17d416182cb106e 0x9413a8b9b0b8a 0x65c5f242e997be 0xba64dd82e89587) (w 0x1a545ee802d17b5 0x2f6e13a83110dd6 0x11e43498919155d 0x1fe45efcad3014e))))) (q (q (q (q (w 0x2f6c10888451076 0x17d416482cb17ae 0x9d42e2842f0866 0xf945ea831097cb) (w 0x212446e880f0422 0x11345eb851511ce 0x2fa43af850497ab 0x2f9e0168331032e)) (q (w 0x2f6c0b087f91002 0xd1458a4bdb84ea 0xcc40168161014e 0x20ec42187f9108e) (w 0x2f542228bdb0422 0x2f942fa82c90596 0x9413a85c50b86 0x1ca44908504962b))) (q (q (w 0x21b423c8aaf0662 0x2f56217843310ee 0x14145edc9d70e05 0xb41988be586b6) (w 0x145443a886d068a 0x29c43c819717aa 0xb2c43d88370ffa 0x17142e185f50586)) (q (w 0x9458a8b9b04ea 0x1adc4eb8504804b 0x26ec1748024962b 0xb6416d8652804b) (w 0x1b9c4bb860685d3 0x2f365e684209377 0x37a5eac5770a41 0x2f1a5f5c019002e)))) (q (q (q (w 0x2f44964bed87ca 0x10bc43a4bef817e 0x21c41c44bf190ee 0x2fd613d85c297e7) (w 0x1bdc3384bf7906e 0x2fe605c826c8ce3 0x2fee4728bed11b5 0x1340e0870d0cd9)) (q (w 0x9a25fec1db03ae 0x2f044674bff84f6 0x87c18786e712ee 0x235c468816d05ae) (w 0x18643158873119a 0xce2600c62f0c5a 0x75c28181c116da 0x14f40cb890308fa))) (q (q (w 0x10cc22288cb119a 0x2f74010802d1136 0x1b344eb86950e9e 0xc4437486eb0dde) (w 0x854439880702c2 0x221c2fa82c30596 0x210413a85c51156 0x216c3f38c011736)) (q (w 0x58451a88069207 0x6c432e86ed0622 0x2db65cd88410422 0x65c5b68a8110e5) (w 0x234428a889b005a 0x170c5cd88411206 0x1f9c42d82751802 0xb442ab86109207))))))) (q (q (q (q (q (q (w 0xb5c5604b6d8b06 0x9601289029737 0x5b447f861d11d1 0x240e52b831105ae) (w 0x300638b80bf09dd 0x1c5c27780bb0ca9 0x185c0b68a2a9807 0xd3c30e84cd11d2)) (q (w 0x155c2af837111fe 0x160c452801f0782 0x1dfc5d181b10b12 0x1d7c4eb86f10d7e) (w 0x3016478821f0a02 0x2f04603c95d0b05 0x266a604c2d70abe 0x13fc2c18a73066a))) (q (q (w 0x1a4c34b89d70e2a 0xb4c13680b9156e 0x300a4cdc2d105aa 0x160c19a85610ab2) (w 0x1c5427f8ab7174a 0x1bac37689d70d2a 0x5b44cd830f0dd2 0x302447f861d11d2)) (q (w 0x11541a08c050332 0x154450c8389013a 0x1f3c44885f90a5a 0x87c3f888c1117e) (w 0x266e47882c911a6 0x93603480630499 0x15dc28f899b10c9 0x300e2da88de9337)))) (q (q (q (w 0x266c42586e51205 0x266e3f88865043e 0xb24602c54d0bf1 0x302e29687949813) (w 0xf54061868f0e41 0x13a407d80fd0096 0x2adc5d2811b023e 0x5b4053847915a6)) (q (w 0xb2c60585f88d1f 0x1d3c5f0868f1022 0x25dc35389d70d2a 0x1b9c37486eb0dde) (w 0x302442582111206 0x18c430d88e911fe 0x1fc4469899b11ee 0x157c4bf468f90ca))) (q (q (w 0x25fe13782589207 0x1a3c43e899b8586 0x1ba44eb87948d1f 0x204410f81610622) (w 0xb2c296887d1096 0x17d42f882c30592 0x372569c68f0fe2 0x1c5c32a84ef0176)) (q (w 0x12c02481bd0382 0x11540ed81d70426 0x14b42a58389032e 0x22fc3e788910be2) (w 0x1b3434a80a71182 0x58418886e90dd6 0x21f442588110422 0x17d416182c90596))))) (q (q (q (q (w 0x234c3478ad311ee 0x1812024c8650fe2 0x11a41fb40bb85be 0x2e406e468f87ce) (w 0x3026297850095a7 0x1802605c57d0c0d 0x122606c55f0b66 0x11142e24025804a)) (q (w 0x303e5e088f28093 0x2132608cb4b1201 0x304e0cb8bbd057e 0x305605c82d1164d) (w 0x1cbc4bb8a6b181e 0x2ef2607c4b30b6a 0x305e13a8265062a 0x1c0c60cc9d71761))) (q (q (w 0xb419883cb06be 0x1a1c4794c1b914e 0x2afa60bcc1710fe 0xafc5de4abf8796) (w 0x87c426887f183b 0x2a7a60bcc17042a 0x87c0b68a9f84ea 0x308604e825c983f)) (q (w 0x307e43f8275183e 0x18943118c2391d6 0x305e3f98c171202 0xcd419b82511225) (w 0xfe43478c090dae 0x180439187550f56 0x16cc1f284b3181e 0x10cc47988e10abe)))) (q (q (q (w 0x176446188930fa2 0xb443014c099836 0xd7c55c857904ca 0x1ca44bb86d91242) (w 0xf942da83f90e46 0x229c470802d0662 0x30244758445085e 0x30262ec82751826)) (q (w 0x2f2a607cbc90b0d 0x2f2e0b184790796 0x9d45d78c090b89 0x306e05b825c9813) (w 0x305c3f98c091821 0x308a604c27511aa 0x30841fc4c11888a 0x23ac21788e107ca))) (q (q (w 0x1cb413a8c1f0662 0x3044453802d17d2 0x9d460b85c51812 0x302643387f311aa) (w 0xc8c608c2ef14f5 0x204c05c82c1164e 0x23ac270847901b6 0xff41a288e1085e)) (q (w 0x1c2432f835f06b6 0x14143af875d0cc2 0x23cc6098331005a 0x2fd42e28515114e) (w 0x9d44628baf0c72 0x2f843d3830a975f 0x5b448088e105ae 0x171c47586210866)))))) (q (q (q (q (q (w 0x305e28a8a8b0b86 0x1bac34a8c211549 0x23ac16b816d0616 0x229c31086371202) (w 0x24b260fc275182e 0x6641e6820b05aa 0xd7c188830b07d2 0x1b6437783f91762)) (q (w 0x1a5c550891913ae 0xcc401680e30d26 0x224c3e88c2102da 0x2fa43854c239186) (w 0x2384612c34506b6 0xcc461188eb085e 0xb460f85c511e6 0x2ebc43f8c17114e))) (q (q (w 0x23f460488f904ea 0x9446a87f310ce 0x2ebe19883f8804b 0x13fa604c2d71781) (w 0x16d44ba4c17949a 0x9d41f28be10966 0x307e29d871092eb 0x53418081eb0341)) (q (w 0x1bfc13282690d66 0x1c1c285850d068e 0x30242af85b30f5e 0x20cc40d83511056) (w 0x12dc3c241eb9032 0xd642738223041e 0x1b643a48c09061a 0x1ca448c89770de2)))) (q (q (q (w 0xcc41fc87230e5a 0x1e12359c3cb05ae 0xd640fb81370052 0xa84302860306be) (w 0x1b6c4bb870514d2 0x16bc2ec86e70dd6 0x86450b4c238b4e 0x1ee46118a17861a)) (q (w 0xcc41e582d702da 0x83c2938bac9847 0x2abc27f84e70446 0x275c3a7830d14d2) (w 0x1ec437886e11232 0x308c60487b30f56 0x20743dc88210662 0x16bc1e582d702da))) (q (q (w 0x96c16587f68dc3 0x1aca5d6c09d014e 0x9d45d687b90dc2 0x1864419816d12ea) (w 0x18bc40d862d1052 0x20cc4ba81eb103e 0x18b430c881b1052 0x7ae13a88190c5e)) (q (w 0xc32359ca811035 0x1ca4378871516da 0x8645e386e18e5a 0xb2c29688170fee) (w 0x20cc2fa85f10592 0x20a41f2816d12ea 0x17142198445104e 0x2f0c5f1497584ea))))) (q (q (q (q (w 0x205c3fb821908f2 0xf2c2fa82c90596 0x207c41287d702da 0x1cb43788a1696db) (w 0xf9416b833107f2 0x8643708bae942f 0x17c4164852d102e 0xf9450b88330bea)) (q (w 0x2db4414842f104e 0x20945d68975103e 0x58413a85c50fae 0x7ac3598a350fee) (w 0x7ae40c88250fae 0x209c21784791051 0x1ace1fc83fd07ca 0x1acc3948921182d))) (q (q (w 0xcc45de82cb0fee 0x170c2e28515103e 0x2eb40f5882d0c56 0x7ae41287d704ea) (w 0x1b863d787070a15 0x20ba4bac8230711 0x96012883103d6 0x7ae05080a90c91)) (q (w 0x2ee2ec84b70175 0x285e1db83b50c01 0x2db609781310c09 0x1172170c2e10185) (w 0x2eb61f38469095e 0x2ebe1f3845707ed 0x2f0e0ac813b01b9 0x2f8e10582d30611)))) (q (q (q (w 0x305e0ac82d50615 0x308e194832507f1 0x3fc2388baf08b9 0xe34274445d87ce) (w 0xfdc1ca83f8984f 0xf2423a84e2872b 0xec41da84e69853 0x2a84377830a9857)) (q (w 0xb2416587f8985b 0xe3c1c683fc985f 0xec41db85869863 0x30d6137825a9867) (w 0x30de16182cb0ff9 0x30e600c801701c1 0x1c4261dc46909c9 0x19243278ae50aba))) (q (q (w 0x298604e8a60987b 0x30fe12883e90dad 0x38a620c1670615 0x20da621c02702d2) (w 0x6c2622c215043e 0xf7427b4c47804e 0x154445e83889893 0x57c0714c4b8a9a)) (q (w 0x152c43d415f804e 0x22b41c44c4d97e6 0x314610f8308989f 0xf4a629c8c50711) (w 0x16240fd87578eae 0x9443274c558b06 0xfa405083f898af 0x14bc27e87170caa))))))))) (q (q (q (q (q (q (q (q (w 0x9bc5a54c598a76 0x15be3ba856e98b7 0x75c0ec81950099 0x317629481c4832b) (w 0x6c262fc3950e2d 0x382630c0210332 0x5a43294c6397f2 0x319e1378b1298cb)) (q (w 0xc7a389c0210e25 0x304613783231822 0x199a634c72f0829 0x142a635c0310c92) (w 0x86440b4c6d8ab2 0x2fac611899898df 0xec41db858097d7 0xca419283f49847))) (q (q (w 0xec41da84e298e3 0x120429f85de98e7 0x31de016835c98eb 0x1fe263cc1330541) (w 0x1a6a63dc2c1057e 0xb1c4224c7d923e 0xb1c4244c7f9016 0x5a41884c81901e)) (q (w 0x223c4cc4c83843a 0x159c3014c858f9a 0x32261f383f4990f 0x2052645c91f1219) (w 0x14cc2f04c8d98ce 0x324662b829e991f 0x324e19b81990a09 0xb641844c9593ae)))) (q (q (q (w 0x5b41884c978416 0x255a64dc2111933 0x7cc0d64c9d8ba6 0x1c4c62b4c9f83f6) (w 0xc8c11c82f498af 0x174c4fe4ca1863e 0x146028812c93fb 0xfd2651c211151d)) (q (w 0xff2652c79f0e4e 0x2eb2653c79f0e4e 0x87c5474ca981fe 0x26342f14a8f8ba6) (w 0x174c0b6821f1957 0x251e23b8946995b 0x16cc2c181a50a19 0x1c143cf4caf8abe))) (q (q (w 0x32ce31285c29963 0x2c2420980d109c9 0x11dc1f285b50966 0x32de23b8cac996b) (w 0x160c1e883c91339 0x58c50f499d8b12 0x55408d4cb98796 0x1e6c65c415581f6)) (q (w 0x87c4b34cb9993a 0x32ee1638bbc92cf 0x211265ec6d90e51 0x2bea65fc84315f6) (w 0x25742c34cc184f6 0x328615f8ca092bb 0x330e2a0821515e1 0xf9c2378ca50bc5))))) (q (q (q (q (w 0x29c0b08aa4998b 0x4143518716998f 0x25c14f82a10a4e 0x111427d45278542) (w 0x2ef2664c63707ba 0x1c9406f4ccb98fe 0x10bc2e04ccd87f2 0x33462a28794999f)) (q (w 0x334e11d82bf0645 0x29c2418ca71939 0x1c5c0cc8654994f 0x150c29983e907e2) (w 0x2abc5818cc507ea 0x1e7c3ac87270662 0x26621f8c4770bc6 0x33561fe868f065a))) (q (q (w 0x335e13a897301c1 0x1602547c539151d 0x180266cc5e11302 0x178266dc5b50966) (w 0x151466ec9210f42 0xa1c6694cdf99a2 0x155c2854cd38c72 0x338e29c85e899c3)) (q (w 0x160a59ccb3906b9 0x339e5388ce59302 0x1d6438a8caf0a01 0x1e643cf87a1126a) (w 0x173443085390bbe 0x21a442f8477195f 0x3282674c6250c76 0xb043fd4ca1850e)))) (q (q (q (w 0x216042811099d7 0x2d9a676c98d0bd1 0x244a1edc23d07b6 0x9a25b3c3eb07da) (w 0x2940714cef84e6 0xf6427d4cf18042 0xcf42004cf38926 0x2d8c55787a899eb)) (q (w 0x33de4b980dc8f53 0x16fc3d4872d0cc2 0x274475816308f2 0x1ea606789970fe6) (w 0x2f1a67cc64b068d 0x9ec2e24cfb8b4e 0x3745a384e499fb 0x142a67fcaa10e9e))) (q (q (w 0x192437d4b0b9616 0xcd437dcb0b068e 0x14bc4894b0b866e 0x141427f81990a76) (w 0x33fc3b4875d1616 0xf9c1f483e511c2 0x230c44987d10b4e 0x69c2bc850c9617)) (q (w 0xd3a67fc50509fe 0x33fc195836f083e 0x2382680c3c1003e 0x24d468085b7083e) (w 0x38c39489210e46 0x198406e80b909d2 0x1d2c27284ab0e5a 0x29c5858bc70e4e)))))) (q (q (q (q (q (w 0x23e4479816308f2 0x1ea45ef88a70a2a 0x2afc45347a991d6 0x20c428b851b11f2) (w 0x11e40b180a70f52 0x67c67c47a991d6 0x271255fc50d0a16 0x304c470850513ca)) (q (w 0x1c944e24b0b95f2 0x2be443f88e1198e 0x9d419880a71616 0x145c28a8831114e) (w 0x1c42585c7a90c6e 0x2be2609c3470dfa 0x19bc5724cf984ea 0x46c08f8135009e))) (q (q (w 0x148413a80489a03 0x340e0d18b0b0f52 0x331c34a86eb12cd 0x1bac4b7830e9a0b) (w 0x1bb2683c21f0d2a 0xdba684c30f0e0e 0xf0467f8d0b8656 0x1c5428585870686)) (q (w 0x1ba4376893513ae 0x3644b3801f0dce 0x29c68382690172 0x157c2d98d05114e) (w 0x24044798161043e 0x16e431d862310fe 0x23e43d48d030b76 0xd542c34cff9616)))) (q (q (q (w 0x1a5438a850b01c6 0x1b9c37586ed126a 0x157c0b080a70622 0x1e9c6044d038b66) (w 0x962686cb9b1a0f 0x34344338d0f8566 0x24046818219109a 0x16ec31d862310fe)) (q (w 0x23cc58588f90f52 0x33fc418851b114e 0x142c2bc83589a07 0x1c8c39489350db2) (w 0x16dc1a28b0f138a 0x9fc57c45798662 0x340c2bc88e11a1b 0x20c428d88a711e6))) (q (q (w 0x1ea458588f919fe 0x14541a647a9814e 0x8ba585c6370b82 0x2794284422f8486) (w 0x2be267fc331155e 0xa2c6874d038c46 0x344e214841a9a23 0x178268accbb106d)) (q (w 0x15041868d17928a 0x1c543764d198432 0x347618685891a37 0x13a68fc15d0615) (w 0x2da4272400d801a 0xc42690c85f0852 0x33843074ad595aa 0xcf2691c93519c3))))) (q (q (q (q (w 0xe8c19e4a0d941a 0x346c18843a3880a 0x349e10f8ba29a4b 0x1712694c6d90e99) (w 0x2f242c44d2b8c32 0x301c66d4bc989d2 0x38460a83069a5b 0x1af435c8aa10dd6)) (q (w 0x256c0704d2f8362 0x18424adc02d0362 0x157c4348d318c32 0x2b6409582d10aae) (w 0x1da2699c21f02da 0x216448d4d358e6e 0x34de13889949237 0x37269cc62d199d))) (q (q (w 0x17d25e9c41317a6 0x59c5e4491b9236 0x3625e4c4790796 0x10ec2e24d3b8172) (w 0xf941f789069a7b 0x331c13f88189a7f 0x29c4e2872d0cc2 0x350619882cb0ff6)) (q (w 0x21746a082810fb5 0x372667c62d199e 0x1c960b083f70e4a 0x17cc6678b2910a9) (w 0x2ca631685c30c5a 0x20642bc851710c5 0x29c3308cc710c2 0x127469f87fb0e5a)))) (q (q (q (w 0x18b457c885d08ce 0x11143ed85f110aa 0x2ca431685c50892 0x216a594c85104ea) (w 0x2ca63168b291222 0x333e13a862d1a79 0x34c27884490fb5 0xd641ad84ab0782)) (q (w 0x1cbc38484150822 0x2c3c27f87550eba 0xd142db83e50662 0x350e4f283f49a83) (w 0xcc42338d4589fe 0x21526a0c3e51a82 0x216c4308d410092 0x9d457c885d199e))) (q (q (w 0x2ca6594852d0c5a 0x33f26a3c2010ae5 0x9ec5944d498876 0x18b467e8b289a97) (w 0x353e296890e9a9b 0x2182594c62d1652 0x111442a8b291a82 0x2174667885b1a9a)) (q (w 0x2ca63168d4b15f2 0x10446a0c9190e61 0x336a6a5c3e507ee 0x1cdc3d684110b56) (w 0x353628587690eca 0x241a6a8c62f19f9 0x69c2874d539232 0x1b64383850506b6))))))) (q (q (q (q (q (q (w 0x69e398873513ae 0x25b406e47358822 0x35561a8852092db 0x142a6abc2c31779) (w 0x250c3ed4d599342 0x65c55c885b1a4e 0x1e243bf86bf13ae 0xc3a55cc3cb0b12)) (q (w 0xa0435d4d5b82da 0xb446ad87db0d77 0x155c2af88690c22 0x1d6437887810b06) (w 0x217c43087950ebe 0x355c428821f1652 0x357455c88549abb 0x214410f8b2910be))) (q (q (w 0x1bc41884ab99aae 0x357e5df88349abb 0x35864af8ab99572 0x358429e82c91069) (w 0x1bc45ec4ab99572 0x358648c83f697b3 0x161a6b1c53d0b05 0x146c49c4d658796)) (q (w 0x35a655c88191acf 0x21426b5c989061d 0x5b42c48d571a4a 0x21446b488550796) (w 0x2934594885f1aae 0x1bbc3a784e908ce 0x355c428816d0622 0x217c6b488550796)))) (q (q (q (w 0x10dc2684a4d9652 0x17c42e2815108be 0x157c434860f0c22 0xa544308b290aae) (w 0x2b8a0a8cab91032 0x10dc42e8d6d8b6e 0x24d414a88610b8a 0x216a6b7c5870efa)) (q (w 0x1dfc4a089d71606 0x35bc0a8852d0b12 0x206452687db052a 0x35a442a83cb1572) (w 0x184a0a8cb2910be 0x357a526c60f1a8e 0x355c42881510432 0x119c3918d3e82a3))) (q (q (w 0x162c28585f1126a 0x12ac5b4860f0aae 0xd141f281a70822 0x10dc40c885d0b6e) (w 0x218c2e185c51256 0xcc4594835102a2 0x250c42d4ab98502 0x170255cc8611572)) (q (w 0x21546afc5150896 0x2ae60a888631572 0x25dc20985ab1481 0x35a633186e70e5e) (w 0x34ba6b7c515172d 0x21540168211032e 0x17144a8843f1032 0x20d4697c85f02da))))) (q (q (q (q (w 0x9d4594891b0592 0x5444318ab90fb6 0x215248dcd5710a2 0x35c640c851517be) (w 0x15346b9c2c90be5 0x170c4958d709aeb 0x35c452887fa9ae3 0x216c0a8886304ea)) (q (w 0x217c55c87db1236 0xf4455941519652 0x2ace2eb86009237 0x1b8255cc48d0809) (w 0x217c42e8a77068a 0x6ca370c8690abe 0xd7c2c3801f0406 0x1ec43d787090e2a))) (q (q (w 0x1ecc37883089ae3 0x342455f4d77843e 0x342610f83d109be 0x1bc455f816f061d) (w 0x161c3be8789126a 0xd4443085b31a12 0x12cc10f87bd10ae 0x7c1ae4d09896e)) (q (w 0x32420e80f50686 0x356c18787db02a6 0x1e243c086f10e0a 0x342442a83cb1aca) (w 0x217c30384ab16d2 0x266220ec21f10d2 0x2dd420e4d098bae 0x186459488691aee)))) (q (q (q (w 0x21440a8862b10c6 0x344c483441d9aae 0xc3c2d584ab09ba 0x1bc448c8bb70c0e) (w 0x1df43c4877f12ee 0x21541e5855f0b0e 0x29644ec84fe9acb 0x35de1e5853b065e)) (q (w 0x2edc30385d5174d 0x119c2004d798abe 0xcc4271885b1af7 0x14bc6b88ba70656) (w 0x1ebc3a787150b02 0x83c6bb8d790f62 0xf2c3708d650446 0xd3442a855f0b66))) (q (q (w 0x107440c851b10c2 0x217c3de885310ae 0x18ac2e3886910c6 0x18645948d5710a2) (w 0x303c273441d82a2 0x2172370c16f0446 0xf443704c0f8192 0x10764b7841c8dc3)) (q (w 0x38a60fc52f183d 0x1984382874f07e6 0xfce3c487810f0e 0xa41f98b750b0d) (w 0xfce1e5816d0446 0x13a46b2cd2906b1 0x1e145d38475065a 0x12cc2af85630ab6)))))) (q (q (q (q (q (w 0xc3a3c2c3cb096e 0x1c026bbc2d9041e 0xd642858d79926a 0x161c10181b49afb) (w 0x6ea6bfc7050f02 0x1df42c381bb8406 0x7c0d0850d126a 0x194c3588d7f06be)) (q (w 0x1ef442b86ed1aee 0x20642d983cb02da 0x6ee00f81ba9aff 0x1b6438a835f0b0e) (w 0x218469988191afe 0xfcc3c283cb096e 0x10dc3ed816d0b72 0x10a442d8d5710a2))) (q (q (w 0x10745b4843310aa 0x18ac431861910d2 0x1ef4594885f02a2 0x216c198885710a6) (w 0x2da4219842910aa 0x54420e8b290c32 0x26642eb8cda87e7 0x216c214852f10ba)) (q (w 0x215c1af83970662 0x1e162c087bd10a6 0x1f6c07080b9164d 0x7c3c288550896) (w 0x80c10f88190372 0x181c2c382d105b6 0x19843a389770dc2 0x1d3438a874b0e0a)))) (q (q (q (w 0x139c3a986f11aee 0x1e161f284108dc3 0x10fc42e885b0b6a 0xcc442d4d338866) (w 0x1b865ba86e09aff 0x13bc17485630c0d 0x342237fc6ff0dfa 0x29dc66d82d90baa)) (q (w 0x2fc37f83490abe 0x1cbc4bb8d3314d6 0xf443de885310ae 0x216c22587db0792) (w 0x10cc42e85b5087e 0x26625bac3cb10aa 0x29dc66d82db0baa 0x214c42b8bbb0abe))) (q (q (w 0x192a53bc5b50f7a 0x34cc5358349017e 0x112c3ed87bd10ae 0x21742da843f10b6) (w 0x2ee2325c8550866 0x26641a485d50ab6 0xc3a37fc5b50dfe 0x1eb437f82db1816)) (q (w 0x11a453b864b12c2 0x1b9c3a38d7709ca 0x217442d83e516ea 0xf2442a8433087e) (w 0x215c37083cb07a2 0xba325c7bd10a6 0x87c1af83f9000e 0x1c2438a85870662))))) (q (q (q (q (w 0x1eac3d887af1232 0xf2c2ea855b19b6 0x25c081400787ca 0x1d1c3978bad14d6) (w 0x16d42eb846909c6 0x40e4c183f4805f 0x175e23a832d1852 0x158c107895d0c0d)) (q (w 0xbc37c46e185b2 0x2b94334869d000e 0xf942eb86e10ca6 0x215442e885b0796) (w 0x1f6c22584370886 0x5740b6816702de 0x214c42b83f30c96 0x21a4431885f0f7a))) (q (q (w 0x355c428862b0c32 0x54420e85b91652 0x19d4336804c800f 0xd3c219834c805f) (w 0x2e44b2860682a3 0xfce132826905a2 0x1a20ec98909cd 0x35743a9400784ea)) (q (w 0x192e1e584e68baf 0x105a334ca0d0801 0x164c2fc46e19a6a 0x11fc3fd45938bea) (w 0x3d440c817d195e 0x21a41a683690a36 0x3304312885f0842 0x9ec003886719fa)))) (q (q (q (w 0x354c38146ff886e 0x219c42d847707ca 0xafc4bf495d800e 0x25fe668883512cb) (w 0x8824c1c00710ce 0x1712506c55f0b9a 0x28344348a778c4a 0x1d543ac89770f02)) (q (w 0x1ef442b88511306 0x14e428d88190896 0xa0400388670b6e 0x267409c830c941b) (w 0x116427085ab0826 0x1e7c2f485e109b6 0x1ef442988570dd6 0xc3222cc5890b6e))) (q (q (w 0x1e9437886ab1a02 0x1fec0b3847f0bd2 0x265c5de809d058e 0x33442808835002a) (w 0x13863de885709fe 0x1d543ac872f08b1 0x162453983c909c2 0x116610f85830ac2)) (q (w 0x21a4594c55f19cd 0x87c13a80490c46 0x2dd619584fe8093 0x105a5d6c53914e1) (w 0x2da41a28cdb12c6 0x157c05c80c910ba 0x18945ff88690b66 0x54c07a4bbb89b2)))))))) (q (q (q (q (q (q (q (w 0x12cc25a8a869817 0x32be13a82689853 0x219a684c0b910ca 0x266400385250bbe) (w 0xf0c1e688650a16 0xd742d584b509b6 0x1b645a28415082e 0x1a5c3978935123e)) (q (w 0x5b407086910d26 0x16dc3de885310ae 0x260a34bc02d068a 0x21443498d3393ae) (w 0x1cc269ac19f0d2e 0x38426f84171a66 0xb41a285b71a6a 0x1a5e0cf869710a2))) (q (q (w 0x3842d584dd0bc5 0x198448f8415082e 0x1c0438587030e5e 0x1c433869706ba) (w 0x219401683450b6e 0x18e44a08d7e89bb 0x241e4a089068d2f 0x9924e4c28d1391)) (q (w 0x87c1884d338c16 0x28346074d3582da 0x2836428886117fe 0x32420f860b04cd) (w 0x206429c804897ff 0x1c433851b10c2 0x16d42af8ae28093 0x1e6449a8861181f)))) (q (q (q (w 0x14e4003886714e2 0x1c433862310d2 0x354e2e3804910aa 0x21746aec34d1575) (w 0x36061a684209aff 0x360e2d9855f0a15 0x10146c2c0b10ff5 0x105a6c3c46708fe)) (q (w 0x178c3cc872f1a12 0x361c1a285cd0b6e 0x20642e683f110b6 0x145c4348b6910aa) (w 0x214c42b86210a2a 0x217c00388670f7a 0x342642e82810b8e 0x14e42f0898108b1))) (q (q (w 0x219c506851b1032 0x7c6054a0d800e 0x10541ae84e90172 0x1e8c39787050e9e) (w 0x178c605c7990f3e 0x101a6c4c47707ca 0x13a419581671b0a 0x1e8c382874f06b2)) (q (w 0x216c6c385e30f3e 0x2eec1a288511b12 0x219c50688550796 0xa042e3885f000e) (w 0x219a506c8630b6e 0x17a25ddc0070a72 0x1c45ac4c0b9816 0x155c2b0861709de))))) (q (q (q (q (w 0x2cf46be84ab096a 0x1fec05884030656 0x119c23d847f0e2e 0x214c42b8bbb1816) (w 0x1c43388590f7a 0xf2c43485b70502 0xcc41ac4b3d868a 0xd1459e885b12ba)) (q (w 0x1fea4aec3510796 0x17a441a847f1976 0x1dfc4eb891f19a2 0x146c40c853908b2) (w 0x1894428895d10aa 0x17342e785d110d2 0x1c4338a0d0b56 0x218c14085c710be))) (q (q (w 0x138a4aec85d1a12 0x2182506c5df0f36 0x1bfc431495d92ba 0x190237fc0c90c72) (w 0x1bfc003857717fe 0x1bfe14085c712ba 0x1bfc43185151b01 0xa042e3895d0192)) (q (w 0x1d3c5bb83f48dff 0x1e7c3d1872f0e4e 0x17342da85e30f32 0x217c23b886916d2) (w 0xd724aec85d07ca 0x1c9c69f4b3d868a 0x302e04a80c097ff 0x338a5ffc47717fd)))) (q (q (q (w 0x18844318bff0f3e 0x2174225885512ba 0x110c42d8477086e 0x1c433885f0dfe) (w 0x14464b885108dff 0x157c16c819f176e 0x218c2248d5297ff 0x1bfc31d88510c6e)) (q (w 0x171c0248d7f0502 0x18dc224885110c6 0x12614086ff0c76 0x99237fca2114e1) (w 0x14e437f45bb8b76 0x16ec1688861176e 0x16ee00388670b9a 0x2c0c50f874f0eb9))) (q (q (w 0x287e29c86ff8796 0x13fc2f4832b1af5 0x192c3a489d7123e 0x287c42d841b0956) (w 0x146c42a834d0a72 0x138250fc00710ce 0x33b4539856108f6 0x275c38a85390b06)) (q (w 0x87c18886e90dda 0x5b44308a1f1032 0x16ec434862310be 0x219c02487db0b72) (w 0x10bc54b44e1800e 0x1e6c2f445bb89c2 0x215437f885a943f 0x5b454b84330852)))))) (q (q (q (q (q (w 0x1f6c29c85bb10be 0x138400388670092 0x1c674886689c3 0x10cc28d836c8b77) (w 0xd0c42a83c10656 0x360c5818a5909fe 0x1e6449a853910c2 0x1e8438a879f0eb2)) (q (w 0x17342f185bb1032 0x217c23b862510d2 0x214400388670c76 0x27322ddc85d09c2) (w 0x14e457846ff8866 0x338e6b08748939b 0x1d644bb87810441 0x157c2d989830eaa))) (q (q (w 0x1bfc40c88610a72 0x214413d87bd10ae 0x88600388670b9a 0x106c52c84ab12f9) (w 0xd3429c855f0b66 0x88442a83cb10c2 0x173431d885f0852 0x1384428862510d2)) (q (w 0x886003886710ba 0x88611085bb10b5 0x21742198515152d 0x2662270c22110c6) (w 0x320c2b282db0786 0x18045a084e7192e 0x25dc375874b08aa 0x1a4434a8bcd0956)))) (q (q (q (w 0xb405c80e10836 0xd3440c85b30842 0x215c2e3851710c2 0x5b442e87bd10a6) (w 0x1243ed863710be 0x21a42e6863910a2 0x219c11088630c42 0x9d42708855000e)) (q (w 0x38405080c28b77 0x25f60168aa510a7 0x27a4429c85301c5 0xba4345897d1032) (w 0xc44274820300fe 0x1e8c37886610e9e 0x251c2f182db0f4a 0x16e4214885b08ee))) (q (q (w 0x1ef442b82750b76 0x18dc42f816d10ba 0x18e442880490fb6 0x218c31088690b9a) (w 0x215400388670442 0x2744cb422189c2 0x1244d1822089c3 0x8861e58a588093)) (q (w 0x34842ddc79b0bc5 0x1c43388690b9a 0xc2c54c80e08f37 0x268e4bb8b4092fb) (w 0x1224c2c9850bc5 0x11dc58c404984ea 0x156c4cc49e987ca 0x173c2f04a598ac6))))) (q (q (q (q (w 0x83c3b789991633 0x2c662988b1899d3 0x2662684c51b13e1 0x1fea690c2d905b6) (w 0x2c4e04e80a71626 0x2a1a69fc27504c9 0xc4418481f902b2 0x99a543c1af1906)) (q (w 0x217a6a9c6130832 0xff442e8477085e 0x35860038867138a 0x279a577caef0bd1) (w 0x1afc54345918b22 0x10fc51d4a878de2 0x250c4d28d369477 0x35826bdc04904ea))) (q (q (w 0xcc42e28d7f89c2 0x216c581875d0cbe 0x1c43385391af6 0x12448e851b10aa) (w 0x8545774d7b84ea 0x361e23f8aee9b0b 0x35ec0248d551239 0x11644284d8990c6)) (q (w 0x1ca449087151306 0x11dc4cb809d16c6 0x217c42d886110ba 0x2154222843f0866) (w 0x35ec40c8bbb1b12 0x1714003886710c6 0x2fa222cc04904ea 0x145442a802d04ea)))) (q (q (q (w 0x11644a88819123a 0x1cb46bf49838092 0x215419885c51306 0x9d422c891d0a2a) (w 0x12ac67049838092 0x1c8c20889351777 0x11dc48381a712ba 0x217c1f283450b6e)) (q (w 0x1f6c21b844910ba 0x20642e283311306 0x218428a885512a2 0x12413a8459123a) (w 0x1372483c00710ce 0x30a427244dd92e6 0x1d3c641830b0416 0x1dac3b486f1150e))) (q (q (w 0x1e6c2fd84dd0a1e 0x20d465d87fb08fe 0xd142db816d1a5e 0x1f6c42e885f005a) (w 0x216c4a189a50876 0x219c3de8857120e 0x254440c85c5000e 0x2474430851510aa)) (q (w 0x1e6e024827508b2 0x143c3b189d712fd 0x21541a285b709ba 0x334460e883489bb) (w 0x11dc55787291242 0x2174214885b1626 0x1714003886709ba 0x145442a89511032))))))) (q (q (q (q (q (q (w 0x9d422c891d10c2 0x1e3cd88510092 0x2c4c1ad8cbd1ac1 0x217442d83450662) (w 0x1c42f8cc10876 0x254440c85c5005a 0x218413a851510aa 0x2144024891d08b2)) (q (w 0xbc459340078f36 0x2d3c20880b916d2 0xf941a285b7034e 0x112434b885b10ba) (w 0x1c3ed8941086e 0x2154430879b10a2 0x11644a885151032 0x12413a891d0b8a))) (q (q (w 0x1263838728800f 0x116625a84ad1331 0x2cea26ec6251281 0x5bc18846978662) (w 0x24641fa479b843a 0x1c423b1c7630f7b 0x178c2f0839b08d6 0x215e2e885e290ab)) (q (w 0x5f60be80b101e1 0x2542483c6231545 0x2f6c1ac495d8c42 0x18842e1497f89fe) (w 0x2a1e48f86b69307 0x2c4e5db855f180d 0x26624c8c0b51321 0x7ac06f4b3b88de)))) (q (q (q (w 0x2f6e603860296d3 0x301e30289a709c9 0x290407086610f65 0x117c5af4cbd82da) (w 0x21c0448cc909f2 0x18dc1ee83750076 0x11dc2724b5f888a 0x29da664c16d1983)) (q (w 0xcac2004a77850e 0xa4431d85c899c3 0x1dbe29f876e9a5f 0x260a6b0c7a70cc5) (w 0x19401e4d7b8a2e 0x11dc4fb8b089aff 0x29c24fbc91f1232 0x2a0c3094d898eb6))) (q (q (w 0xa4431282f5063e 0xd3211fc23f045a 0x14dc2f04d8b8a36 0x10a42024d8d8b9e) (w 0x364621485c69b1f 0x33426c9ca210c05 0xbc430a4d9593ae 0xc7458f81fe9b2f)) (q (w 0x1c620ffc2f1063e 0x5fc0b946f38de6 0x12942a585f882e7 0x7cc0f7850c82ff) (w 0x36662158aba963f 0x194a6cdc6b10ca5 0x13a4272807f027a 0x1e042c44d9d83e2))))) (q (q (q (q (w 0x191437a83389b3f 0x215e23988568c8b 0x9a26d0c61f0c25 0x119c2744da381ce) (w 0x11b425784e49b4b 0x323e2e78c8e9b4f 0x26ca6d4c2c71295 0x230453c49b38872)) (q (w 0x109424a8cf494f3 0x16d42598d4c9b57 0x40c2714d4d868a 0x36b640283888207) (w 0x26126d7c5cd1661 0x2240db4db188fe 0x120c5b14089836a 0x36d64b78bb69b67))) (q (q (w 0x181201fc03f01e9 0x70c3294db7944a 0x51c06641c38e22 0x36ee0b68aa49b73) (w 0xb0c43282d710f9 0xc941fd4dbd856e 0x146c53e4dbf8652 0x179407f876e94fb)) (q (w 0xdb22f2c2230236 0xe0c1dc83bb0682 0x25ae4b587988edf 0x1a6406d4dc18abe) (w 0xefc1de860e9b87 0x371e16382569b8b 0x177c6e0c5b31b81 0x372e23c8c069b93)))) (q (q (q (w 0x239a6e6c91916c5 0x27a26e7c8770c72 0x18e447d4dd1813a 0x16cc5424dd38c4a) (w 0x14e42e68dc89bab 0x177c2bf84e29b93 0x1eac3d8891f0e9e 0x15f42bd8a0c8aff)) (q (w 0x1734259857f19b6 0x15f667184e48af7 0x2d722bfc5390a01 0xbcc4844a0d8956) (w 0x2d7630c85c29213 0x2352671c2e50639 0x23726ebc8730c5e 0x21e26ecc8750c72))) (q (q (w 0x21ea6edc8ef0c72 0x21ea6eec6370c76 0x377e6e988810c42 0x378643d862b10fd) (w 0x378431c862f11f1 0x14e46c4857e9bc3 0x21e410c88469b13 0x21cc10c88409bc7)) (q (w 0x12cc2af83f29bcb 0x186442743f38b6e 0xf941f94de7909a 0x235431588d087e7) (w 0x23e430c88fa9bd3 0x37b637f8d369bd7 0x17346e8cdd1132d 0x23ac31588e69bdf)))))) (q (q (q (q (w 0x37ce17d82649be3 0x26a26fac2b70551 0xadc0038be105ae 0x37e62418afc9bef) (w 0x1cac1fb4dfb814e 0x96a395c0a70906 0x32ec4204dfd856a 0x339e29c8ce69bff)) (q (w 0x34be28d84451a5d 0x2c4a700c5d3000d 0x26e2701c5cd0a72 0x11e42be49b9888a) (w 0xe942d14e0582ce 0x38265328b089c0f 0x6d2705c51b0b85 0x15a43014e0d8a36))) (q (q (w 0x170a707c5b305b2 0x157c6964e118c72 0x384e4c085de9a5b 0x29c2701c96f1c05) (w 0x26842c14e158a82 0x111431185c89343 0x14e466e857e9c2f 0x1c9c6108aae99bb)) (q (w 0x386e2148d369c33 0x92a70ec2fd04c9 0x13a2125c1b50112 0x58c23f8a1f943e) (w 0xe8e1d184069c3f 0x13fc710c75b0bd1 0x101c202832b08ce 0x380670085e09c47)))) (q (q (q (w 0x38962558d130fd1 0x2d4e48c891f16a5 0x287e23f8167143d 0x11dc710ce211605) (w 0x35666ac85809c4f 0x179a714cd470c1d 0xf2c70f4e2b95d2 0x38b605385789c3f)) (q (w 0x34760b683cb1a39 0x34da717c7370eb9 0x53c0664e318816 0x12ac5264e338c26) (w 0x38de2b9860e9c6b 0xf9424180a715fd 0xc7417981729c73 0xad470041738646))) (q (q (w 0x380601e81b885e7 0x254271dc5cd0c01 0x5341324e3d8c72 0xf40db4e3f84d2) (w 0xcbc19989129c83 0x215664788549c87 0x1fb2722c2370369 0x39263fa8e478b66)) (q (w 0x392e1e6816f09d1 0x962044c0891c81 0x28845e04e41856e 0x39360538ab49443) (w 0x27060b184791382 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1823994134176776196),(3,16711630906),(6,9887797121270665052173),(18,66498742336053757865033852),(23,1582216129874555527191914881269764),(24,9740205152083120300036),(31,534850550051423522048869318800),(36,2941269),(40,66497856833787026402869393),(48,14942214005766452543494),(64,126940162754778232313184264),(66,4462669911486872426976348044763281),(68,1044945077062148248),(77,130869245464505973024653331),(86,21103644608692609157716357112402395142),(93,14093884494344469569567),(96,1252017190694215698),(97,1252047977422446610),(116,6789194545579070529687),(129,29319919527918515348176964),(132,103366643671197),(136,544759510679549847462653173900),(145,121506639339669),(149,2292184661340868942502969141887001),(165,122610177507483),(168,16711884999),(170,85837127659277656353087508),(175,10330361344806667583505),(185,633902376736042989821099376797),(190,65289853441461269392728214),(191,1139543210634739869),(199,1008911880453062808),(201,105015843979419),(202,49851485795126143728871316108232327184),(208,161631296618535),(211,103669742927466745676988457),(221,1044936279961509897),(225,65798611401359282513404559324264660998),(232,9445881516150320857160),(244,12987070831177568092189),(245,14499523684189595672582),(255,9445881515048862974136),(265,90673421170501635002310673),(272,111225861386506744732852297),(275,927838841628598430),(276,927847637990088862),(277,1085480771773636766),(279,1085480771773603998),(281,797230050293841964),(287,77078208406828955972542633),(293,72544109330920246917562537),(294,1080969475564830879),(297,218256950845458),(309,104465953972377),(368,25994340227052891329839108),(371,927847638929727632),(372,119688341966159519812812806),(377,14020646996240860422252),(378,1148531167630712976),(412,11953868503918762827780),(419,179226167279687),(420,179227241021511),(421,179227241136199),(422,1638599),(423,1753287),(441,9187383881097264046233),(448,14942340130748496445506),(458,1531270608053706772),(465,118761551626388),(489,12396644407632368042000),(490,12396716465226405969936),(491,12396716473473078755344),(493,9445818464105129156753),(504,2535603287145631859248677446295558),(505,55615273684231053514563669),(526,1445708813008764960),(544,119310501748820),(556,17614238573116594006839822204813836294),(558,1022641235645806778830951784468),(560,121510733250747),(574,12987016787980898795549),(596,1135028616361009308),(606,12913153249393756520478),(607,12913288357932669026334),(608,12913288357382577635358),(616,1008928926708973726),(617,1144037465621479582),(618,1144037465621446814),(619,1144036915530088606),(622,9408960991010028454041),(624,2039829),(631,15089787958356128956422),(648,14130737445697598570534),(659,28683330126454147512456834814838538996538088325143),(661,15790962426730303545386),(693,13503521126143666995246),(694,13503584177088541573166),(695,14462814868371346866222),(697,16108085422),(698,17047609518),(700,4169428079254438486036),(701,38388006967742994066366513),(702,29319919527918515347783700),(703,195721459277860),(712,9445881516151058997425),(713,1139543212514050236),(714,38387896287281848531796016),(726,1720444882952634419),(728,1896082521251790898),(733,194072191909980),(741,9445854489603344892057),(747,194068164771872),(754,19084130284057183171083670417880152785007272538887120281042950),(771,1720444884026638398),(772,1477220814650114065),(802,207996898847158495410928009220),(803,402910274813403923555219794054312712437766),(804,1769950938648330244),(805,12987016787982039982112),(806,222849155454322850919979466756),(807,1787965337157812228),(808,14794766178158820032578),(809,14610172612439680614406),(810,1842008532686258180),(811,1153061707440644286),(812,27985281060),(813,2892119),(814,3481897),(815,3514709),(816,3547417),(817,1441205211435089945),(818,193140408490553001469529890820),(820,9445872497405791477960),(821,3350793),(823,3219725),(824,2662669),(825,3350797),(826,14351918195407746891782),(827,262466864079281740353917550598),(828,126033542186047456325828627),(829,14794640053176776130566),(830,216057927589906),(831,12550643860),(832,15385134057108693409834),(833,15680281962288046235690),(834,15237560104519016996906),(835,4685981958109330366512),(837,3252503),(839,1531277205727518740),(842,3449113),(843,292182262238227008540933431366),(844,3121433),(845,208915598884977),(846,3219739),(849,3350811),(850,2629929),(851,3416349),(852,9187455939787927240776),(853,3547421),(854,10662569380665836568582),(856,3252519),(857,6896635824971556266464718744690708),(860,3449129),(861,140754200109209),(863,3547433),(864,3186987),(865,118761685827679),(868,3350827),(870,3416365),(872,37783433354926297895436300),(873,3547437),(874,11252865191024542220294),(875,1878068122742308914),(876,3481929),(877,3383611),(878,3416379),(880,13245293721362373328918),(882,176479199928361),(888,3547457),(889,2761031),(891,3252549),(892,14499618272979467206722),(893,32702415033070411585912528608979013335656970633220),(894,3252551),(895,1121514518205628585),(898,3449161),(899,3481959),(900,3514697),(902,14352044320389790793794),(903,277332120402588647808542720046),(904,14610298737421724516418),(905,10920688689159931633669),(906,3481969),(907,15053020595190753755202),(911,3285329),(914,227806659927735559460143415316),(915,3449173),(917,4612172453921891262489),(919,3383639),(921,1544788004811014176),(922,2393579377291956762110322255888425),(923,3514711),(925,119697676230353639839383581),(929,1080956277935153192),(935,3514721),(936,130306423758996),(939,1947311891813782304172406491709446),(940,3449189),(941,3121509),(944,1860051524672872518),(945,1616842849465811012),(946,3449191),(947,17114292378),(950,12949965645805820968966),(951,1044953875034529993),(952,85838345315541998721253396),(953,1333091881000968200),(955,13577312604387119996973),(961,195720653414441),(962,12618104422856248696902),(965,36876037919385275385397268),(966,1121528261026644032),(967,1337631218984419376),(968,13577312604387119833129),(969,34155733455309677091069977),(970,195720317870121),(971,140754601893951),(973,1441205211434917905),(974,99136086609449551411879961),(979,3137857),(980,76171514163677233965932569),(990,1878051627853299780),(1065,693330445517498974911720529928),(1066,119697676230361337695944770),(1067,208915598630941),(1153,314473646569925403548094021680),(1154,139103053660317),(1155,140204444491929),(1156,1153061708514205871),(1157,1013423177534283933),(1158,208915598770235),(1159,140754468831425),(1160,1153060608667295957),(1161,262470492037476332790507159556),(1162,1540117),(1163,8191345281054069211292),(1164,3416405),(1165,18777495616067495222860172620810403846),(1166,17181909224),(1167,3416445),(1168,3481957),(1169,3166831054731380136533392319818619277612728324),(1170,3166903197251826208489209282301500629522104324),(1171,1535832480656261152),(1172,227806659927735577603628859412),(1173,1153058409979248809),(1174,193138595101778536932424335364),(1175,3166831055063687135480226230583240020671463430),(1176,1253524),(1177,828759099802067089),(1178,3383655),(1179,2941285),(1180,140754200363177),(1181,14295695513),(1182,1745049),(1183,77380144799411771899379857),(1184,1153058408100200601),(1185,140754200207513),(1186,3121473),(1187,37783433305407044301864985),(1188,12349317273),(1189,14295728285),(1190,2924865),(1191,209461327675424),(1192,140754200436905),(1193,1860053724232826930),(1194,1013423177534283929),(1195,1711436586065502237),(1196,3121467),(1197,22064667280065436634521622),(1198,140204444623017),(1199,140754468438125),(1200,3449175),(1201,3137879),(1202,1581229),(1203,11806425149668885504025),(1204,12987079838376689066016),(1205,1715936336597016614),(1206,10331032466363766743060),(1207,1507391),(1208,3137895),(1209,1507351),(1210,119860459012136),(1211,3383679),(1212,1657456062096048176),(1213,12986944728738130567197),(1214,2398355970353002627080),(1215,486432745120645188),(1216,3121521),(1217,1148554810352271544),(1218,4612235510914550038560),(1219,1121523864859771033),(1220,2892097),(1221,1445708813008863264),(1222,209461327560736),(1223,1153060607123488925),(1224,123709555384477),(1225,118761551200325),(1226,14362804376),(1227,2039956),(1228,2150158270771006118235229424582662),(1229,2072769),(1230,500914421643817162317037273442304871612422),(1231,1153058408100200600),(1232,1616854396015837232),(1233,15237582630764162039870),(1234,1153058408234655928),(1235,3137889),(1236,1724914395571945504),(1237,17181909208),(1238,119310501748822),(1239,1157541660923265108),(1240,4611992289593348358156),(1241,77380144799410671918325920),(1242,954858789118541908),(1243,101716168220736),(1244,9335174025162698334392),(1245,1445725306757038142),(1246,2629917),(1247,12953518253),(1248,3579051200253343801369),(1249,2318615),(1250,1531271707766587412),(1251,8560262144282467025032),(1252,136904768561305),(1253,1153060609002537133),(1254,563017031214563376),(1255,1121506820483260569),(1256,136902687924377),(1257,16980123832),(1258,12617851033),(1259,3416421),(1260,3023205),(1261,34155733401263733052088356),(1262,927847637990056094),(1263,1044953874698936456),(1264,106114617516182),(1265,9445881489759491457184),(1266,2924885),(1267,140754603065537),(1268,4612235510914080219156),(1269,1139547609419489464),(1270,9335174014715190247577),(1271,11342651542),(1272,1121523864859910328),(1273,1607853794636169308),(1274,140200686059670),(1275,1878069770600488980),(1276,12349350047),(1277,208915598639163),(1278,208915598368813),(1279,208915733127213),(1280,127554691473544),(1281,14295572633),(1282,136904768684201),(1283,1121523864859910313),(1284,16980050093),(1285,9334881247194104766488),(1286,12618577332155284381778),(1287,140754468634821),(1288,8892375579808234807432),(1289,5192853998051396058752934149816464),(1290,140754467790941),(1291,1720444884832141391),(1292,16979959956),(1293,140200283406486),(1294,1139547610493231288),(1295,4612172460518827106333),(1296,14056991003448674074683),(1297,38388007008286936658591806),(1298,12349259839),(1299,1139529467276009620),(1300,136903694819497),(1301,1441256888481480736),(1302,14295695517),(1303,136903493230749),(1304,136904298799273),(1305,16711647401),(1306,140754468700317),(1307,140754468741277),(1308,1153060607928795293),(1309,1153058409979486409),(1310,1153058407294771353),(1311,103366442328217),(1312,14093884496543493054526),(1313,1148557008301646014),(1314,1878047779361161236),(1315,139100570230932),(1316,1148557009912299708),(1317,120409141239965),(1318,140754603081950),(1319,104466155413658),(1320,16980050077),(1321,16979927197),(1322,1540265),(1323,1441187619047579689),(1324,21103786620220644551435978661649580038),(1325,16980123817),(1326,12953551017),(1327,1253399),(1328,16979828757),(1329,16979828889),(1330,3121493),(1331,9482765981148183789652),(1332,11585127269531094761514),(1333,12618104422856248696854),(1334,195720519704644),(1335,1441187619047350281),(1336,208915733127276),(1337,13577312604388260847633),(1338,14021056788618216644628),(1339,140204444418241),(1340,1139547061341757658),(1341,1085480772847411358),(1342,9187383873399340474521),(1343,77379554481081765521449168),(1344,140754468700353),(1345,122607426191521),(1346,13208440778807485194278),(1347,3121449),(1348,12953542840),(1349,1121528813467541688),(1350,1139531116543770772),(1351,37783101264002722010832921),(1352,209461327675440),(1353,4612235516959917588528),(1354,14429913241),(1355,16712007896),(1356,2629913),(1357,1265547233580154912),(1358,19647332181193240051105812),(1359,9186771309073562542100),(1360,3514649),(1361,140754200305817),(1362,10330505466592283009044),(1363,84628386370159656615223316),(1364,1153058408234418329),(1365,1153058408234492057),(1366,118210252177561),(1367,1531274456545697812),(1368,1531271707766628372),(1369,14093884494345342271579),(1370,12544222866020493402132),(1371,10330613566177009647636),(1372,1139531116745236628),(1373,118761685827737),(1374,2924841),(1375,487303957775041805233237442038999193616390),(1376,1441187619047448601),(1377,187473980661801),(1378,12987016787981905764384),(1379,279803768023152512159233417241),(1380,1337604827618082848),(1381,19647332181198188591710216),(1382,9482770507296993689696),(1383,139104932995241),(1384,1445708812874547232),(1385,1261090910939324436),(1386,2398292924906760044552),(1387,21542830116),(1388,279803768465896887926399508505),(1389,117110606332061),(1390,117110606332057),(1391,1153058408100077721),(1392,1153058408100274329),(1393,13208400242012121129033),(1394,14462598659850004201478),(1395,12986944727638283100185),(1396,25569361988),(1397,68727664902212),(1398,13208400238162756575270),(1399,4612194984565083340848),(1400,4612235519711582486576),(1401,76775977073509290317160557),(1402,28253716548),(1403,1121528811319918761),(1404,1153058408905760952),(1405,1121520016703365304),(1406,4612235508165166907412),(1407,37783433354950489835978772),(1408,12349448349),(1409,195720318197833),(1410,1531291499445788692),(1411,140203706269883),(1412,12544348973407935283220),(1413,1121528813467664583),(1414,486435494503677972),(1415,486436594216673300),(1416,25569361956),(1417,38387896287284599861002288),(1418,19931889700),(1419,1228863),(1420,208915598811243),(1421,12101501001654192971784),(1422,1139532766214004890),(1423,1612353544697290799),(1424,139104932405405),(1425,139102986403949),(1426,2398292919958219440136),(1427,16711663766),(1428,4686036006805302992944),(1429,1153058409979584713),(1430,628949711471096375071395545272),(1431,106115489931412),(1432,1711436586065600541),(1433,1711436584387567645),(1434,136901815509140),(1435,1153060609002799309),(1436,1544778657552711688),(1437,170158797617887948390144828080598986915846),(1438,12101528030949210136584),(1439,9187415407943923081369),(1440,14093884498194169839678),(1441,1891580571160510556),(1442,12618104424505784590406),(1443,118761684983831),(1444,140754602934459),(1445,17114341560),(1446,13577312604388260913200),(1447,12618104419007823659030),(1448,1531289300422533140),(1449,1878069770264944708),(1450,1153054011328946352),(1451,7969961814928219381896),(1452,140201558532240),(1453,113262651236496),(1454,1148557009912398008),(1455,616566985905053828939137745048),(1456,208915598639149),(1457,1531274456680013844),(1458,77378373745322217379725465),(1459,262469585527588075255755751428),(1460,973105498821925663964343107590),(1461,995415926924345531),(1462,14093884496544901898271),(1463,208915733127260),(1464,1153045214162182304),(1465,1657456062095818800),(1466,23892369516),(1467,58492968690803916469930165103328043077),(1468,21103644603738431038246131263311314950),(1469,17114300603),(1470,9445818464106203160752),(1471,1085478023464353961),(1472,999917878962077849),(1473,12752068761),(1474,1148548761964437694),(1475,1153061707172241598),(1476,106115624018070),(1477,118210252177567),(1478,77380144799411771899830473),(1479,1153061707440677054),(1480,1477227411921223688),(1481,9408924951217289167008),(1482,2695449),(1483,1153058409375523017),(1484,13134590733973237112868),(1485,11806488200064876650521),(1486,1157564209166270528),(1487,1531274456545263635),(1488,9335119974267030994988),(1489,10920801280799883427865),(1490,10330613552982870097937),(1491,21103644608692609047026881621257224198),(1492,9445872508950931800237),(1493,1657439569421631536),(1494,208915733127281),(1495,1531276106215890964),(1496,195718774595620),(1497,3023177),(1498,252563344724350988826827685894),(1499,14093884496544566927422),(1500,314473646569911885051556675654),(1501,108208306736957833505136710),(1502,2039996),(1503,16980582573),(1504,14093884491596093177915),(1505,10330604558978157584404),(1506,963864884028973093),(1507,12544222866021097381913),(1508,279807093454676733519435530269),(1509,279807697917586540832881877017),(1510,9371954915622247915718),(1511,1607847196761096240),(1512,55613723941525838866128921),(1513,292182262238213470250569220116),(1514,128106527785073),(1515,1008892082800304153),(1516,238056615977008),(1517,314473646569925404647940931632),(1518,153943976124424),(1519,3579051196402905620505),(1520,14093884482798926438459),(1521,1441187618846269481),(1522,328801260268716040),(1523,6788784665228636135449),(1524,238056615649288),(1525,3791507817615253956627998588333557120564887568),(1526,12544222867120810336281),(1527,1764762774112797082905093928435716),(1528,9187455935386055524416),(1529,119860459208768),(1530,140754200363201),(1531,9445854489601397751852),(1532,1556503),(1533,102766959772414902783942681),(1534,27404360062709763976092039114932252269254893764612),(1535,2576168112700828883329844200726569),(1536,144294679154193265947890597661805279051782),(1537,136353804181623),(1538,1139543211641372845),(1539,314473646569853338256736239648),(1540,14093884491596093202491),(1541,1252017190694215701),(1542,14093884496544566927454),(1543,13208440776058034905161),(1544,9445818446512137928864),(1545,262470492332633250670297276482),(1546,16710623255),(1547,1441187618846138393),(1548,229253879242788),(1549,116560581853336),(1550,16711688365),(1551,14610330273065281896514),(1552,1507349),(1553,202317723697231),(1554,55614388123405430523371528),(1555,12986944727638082101280),(1556,1967628966458690805827462896943110),(1557,193520556695584),(1558,154485746286624),(1559,139100904849436),(1560,1531270607986597908),(1561,202317723459632),(1562,12953550996),(1563,139100905013276),(1564,153933775577095),(1565,12986944728738533384224),(1566,153826074712315707139986398373826980265988),(1567,15385134061505196023827),(1568,1441205211435089949),(1569,10330469437794794242065),(1570,864785694038827049),(1571,10920688686960572833809),(1572,77380144799411771899715744),(1573,1139541012483776624),(1574,9335119974268373172288),(1575,119860996178004),(1576,1441214007528112169),(1577,138553096503420),(1578,4103490942106008169787990827691293603602235398),(1579,65968943047495049810590518862055415814),(1580,462802796568922273944549333185950161879044),(1581,2089153),(1582,1342133714939117611),(1583,8276064949556450608129404316434452),(1584,1333091880732401669),(1585,1261112351416066056),(1586,980472087565787576298069237766),(1587,12953297044),(1588,15237542077474378661910),(1589,178283314408939000453610389508),(1590,13208400243661657137222),(1591,6346436628220253446184),(1592,186923151433795),(1593,193520556802127),(1594,14020088513050473832525),(1595,12101424440460527869977),(1596,94905178124557991190716439),(1597,106115556016156),(1598,229256563998833),(1599,1008910226822627356),(1600,1080967821934297116),(1601,1441187617638129681),(1602,4868055635485055811972414025482256),(1603,115457101795695841316945967),(1604,1531274456948449348),(1605,229256563884091),(1606,1144020418157330460),(1607,25502392427),(1608,8052894075869057124839230208524292),(1609,195718774333445),(1610,229253878980613),(1611,1441221704109383721),(1612,1441205211434975257),(1613,11806353092075116109849),(1614,1711436583582261277),(1615,1333126515751460900),(1616,77380661416323428918861984),(1617,309521886043776919736875819033),(1618,1715922041267961924),(1619,4612068861783069401113),(1620,1022576860345939324725442863133),(1621,4612235508163824451616),(1622,309519165554831899202425266201),(1623,2039958),(1624,3121481),(1625,1148554809747972280),(1626,7140255034235639892578951104208921),(1627,309519165554800374005033672729),(1628,309519165554800378403080085529),(1629,16711524509),(1630,2576168106353008928520021565685768),(1631,75262753542980013891698732),(1632,12987070831177568526368),(1633,4612235519709703151657),(1634,563017029738209348),(1635,84627943648315082530856985),(1636,106390084249006641368277017),(1637,1121519458960375836),(1638,25692699239097478362071048),(1639,139104932864213),(1640,195721458720809),(1641,1121528811319828640),(1642,31058091864822055346328411466469096720757271166982),(1643,1261144787009085448),(1644,4612235519711716933712),(1645,14093884496544365551703),(1646,68727664943140),(1647,68727664386089),(1648,120960776314949),(1649,9445602263834016809136),(1650,1715933587817988144),(1651,572025879736991792),(1652,4237311747681449916591401668566314033388584966),(1653,869298644414054428),(1654,4612172457769041264672),(1655,1253526),(1656,10330361346456203501573),(1657,77380144799408472895103136),(1658,990910679573168328),(1659,1261109052881182740),(1660,140754200305879),(1661,12544321951810170626073),(1662,140754200232129),(1663,3984911097821124657172),(1664,25942680003083386629978382538154258800297690316804),(1665,1148554809278390456),(1666,34155290679404314486874137),(1667,11843381714603527905339),(1668,1121513418694000809),(1669,7969930299079226622021),(1670,1153058408905760937),(1671,12550865069),(1672,136901748433065),(1673,1121518367436087494),(1674,1121501870868135980),(1675,176480005865580),(1676,37783433377453643022049312),(1677,3023169),(1678,279807093454622685925659246617),(1679,1441205211435089951),(1680,21103644591356310488466182758950109190),(1681,124831036756716160268689478),(1682,202864257794080),(1683,89464679944441726964629529),(1684,2892105),(1685,1148557009912266936),(1686,314473646385435442063679873072),(1687,1121520015763841193),(1688,1148557009912447166),(1689,141304358756536),(1690,11806425167262682259481),(1691,14362681496),(1692,1139547610493493463),(1693,10330856742414945779720),(1694,1153058408905744568),(1695,2039998),(1696,2810197),(1697,1607835650211070020),(1698,486439342995816516),(1699,16108085439),(1700,1153058408905744577),(1701,35666780080896418228256788),(1702,4685968447312595968073),(1703,140754468479085),(1704,139104932790465),(1705,9445881502955711479992),(1706,131957033074761),(1707,16980582593),(1708,35667481138247558564020294),(1709,11806353092076257017881),(1710,118761685844121),(1711,1153058409979388057),(1712,1724931987959431193),(1713,1657386792661680173),(1714,1589814653826416708),(1715,140754200109225),(1716,2576158202832952998975697859059734),(1717,1589806406750830624),(1718,1612349146651091017),(1719,1153058409979502793),(1720,948317686915812027664995786820),(1721,140754468831405),(1722,140754468872365),(1723,11806488226453558517792),(1724,2941257),(1725,1148554810351878313),(1726,35667370426242523738980420),(1727,109962908074121),(1728,118761685844118),(1729,1612358493171146822),(1730,37783101313557162728202281),(1731,37783101313559911507296285),(1732,69827377897508),(1733,136904835653801),(1734,208915598762029),(1735,1121517267924459668),(1736,1121523864994226360),(1737,14056991008397483425854),(1738,229256563367977),(1739,1153061708313116865),(1740,118211795796121),(1741,10883930309550351187974),(1742,8032705742153564073476369376608262),(1743,1891573973150990384),(1744,1148557008100139198),(1745,119309360898197),(1746,1585388571379499040),(1747,12987079838376621506589),(1748,14295605405),(1749,9335065929424987324616),(1750,119860458913820),(1751,1711437685778554909),(1752,4612235510914549547037),(1753,12544348967910376710164),(1754,14094141204472710176871),(1755,115459204850625982581620830),(1756,117658147291287),(1757,84628386370172851560062996),(1758,1139547057851195455),(1759,1531274456545648660),(1760,1715941284600668198),(1761,14056563113100126093320),(1762,17181958351),(1763,101166680875156),(1764,4686036006804967358502),(1765,2576168112700238546995334984499229),(1766,1878051627987542036),(1767,9482747973346744074304),(1768,9187041565737497583701),(1769,1157562006384918640),(1770,1612358493171146790),(1771,9482747966750479515712),(1772,9482747967849185853504),(1773,1157562000948904000),(1774,1157562008532287552),(1775,1157562001888510016),(1776,1157562001754292288),(1777,864785694039261233),(1778,7822284272946888998961),(1779,9482747944760381505580),(1780,9482747966750479745108),(1781,9482747982143776850032),(1782,1121506820483260568),(1783,9187050574586019766357),(1784,9482747973347549511776),(1785,17114292408),(1786,139100973129882),(1787,5132066180989867623318502043418656),(1788,4612235504316674449428),(1789,4612235504316674449433),(1790,102816686514324),(1791,1121512865984577580),(1792,70125077064037075755663504),(1793,6788973845004851929136),(1794,29319919496391667547873300),(1795,77380144830929271703249072),(1796,14056981987452118515732),(1797,1153058407294894249),(1798,1121506820483317929),(1799,14093884496543895527471),(1800,1121528813937238200),(1801,1661896990164615260),(1802,1711437685778685997),(1803,9408961001457536540856),(1804,1896116604367446089),(1805,1121515618522439832),(1806,17114267823),(1807,37783101313559911037378585),(1808,563009333223923785),(1809,972894627433521260),(1810,75263491475782361873563672),(1811,563009333559468105),(1812,1153061708447334591),(1813,563017030879117380),(1814,34155954825252360077680665),(1815,2924887),(1816,11342643287),(1817,9445881501304766005399),(1818,140754603081823),(1819,1153061708447334574),(1820,37783433354947741056475161),(1821,14093884498194169970782),(1822,136905372475561),(1823,1507487),(1824,16980074680),(1825,262470492037462823644113813510),(1826,1085495065894559913),(1827,83571407511576),(1828,139648178249752),(1829,12986944727637813633041),(1830,12544222866020493402137)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2295113,get4 s2295113 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2295113 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33d2727c55f1a99 0x2f34728c38508be 0x10a41a68e539a26 0x395e06789949cab) (w 0x160a72cc467155d 0x304a72dc53d0412 0x107a609c4b3095e 0x34ea1b3c42306ce)) (q (w 0xb0c12d8269013a 0xadc2fa4e5d84de 0x145c31b85c89cbf 0x398e5ce85f49cc3) (w 0x3824c9c09d1325 0x5ac1ae8b95972a 0x145c2e44e65879a 0x39a647d8ddf1ccf))) (q (q (w 0x6b23dec7bd0e05 0x2740794e6b8d7e 0xd6c1fc80b9003e 0x1cbc384865f082a) (w 0xcc428287550eba 0xfe2736c34507ca 0xd14198850f0092 0x18ac4e5404987ca)) (q (w 0x39be23383f49397 0x1bea392c4830e49 0x219237dc3e707d2 0xe9c02b4865800e) (w 0x39ce46083889ce3 0x137273ac8590711 0x37746e744dd8526 0x2e866258ba09b9f)))) (q (q (q (w 0x29f2595c6371655 0x18a44844a7d852a 0x24263198a808c53 0x3312654c5db1951) (w 0x14545af4cc58ba2 0x39de0d1802496bf 0x2d9a642c8bb1909 0x189465043298652)) (q (w 0x1916192864496cf 0x304a650c2771511 0x16dc3b04c13876a 0x2e9e1da8ba69cf3) (w 0x11725dcc5b51771 0xed45bc445d8bb6 0x240e2d9890296f3 0x11625f7c01917dd))) (q (q (w 0xec448d4459876a 0x29661db8a589237 0x2b2614c3b51851 0xc9472140ad876a) (w 0x39b62db8e6c9c87 0x16426b4c4b31ad1 0x16cc5ff45918b2e 0x36766158d9c97ff)) (q (w 0x267261ec3b71879 0x30cc62a499d9866 0x33566df8cd498ab 0x244a674c22319d1) (w 0x1941274dbf864a 0x157c1ea42498492 0xd241c686750e32 0x138c03e86530dfa))))) (q (q (q (q (w 0x4e41db801909ca 0x2ddc52081fd14d6 0x1c9c1fa87a30e9e 0x16d425984110f3e) (w 0x25dc66d872f07ca 0x11dc2e685e30f32 0x93e1938c1280fb 0x276a1a4c0291cc9)) (q (w 0x16d46b449db832e 0x1c96053872496ef 0x1792609c01b18a9 0x42c23245e58ba6) (w 0x112414a8e608217 0x35a62a78c5298ab 0x3986396891507f1 0x5c2732c7a91025))) (q (q (w 0x18ec6a441718d5a 0x352628a89f08d5b 0x2bf273dc0af1bf9 0x301a73ec48307ca) (w 0x39fe23f81670966 0x178c2a1846b1331 0x3a062e68c8f14e2 0x268e33189a30dcd)) (q (w 0x3a0e33d868d0185 0x38aa742c0950185 0x3a262a28e878662 0x1802030c0610ef1) (w 0x1b423bcc60503fa 0x276a368c545032e 0x157c5e749db8662 0xbae17582a6979f)))) (q (q (q (w 0x30f605f80bd1879 0x292a5cfc0a1173d 0x393c4194a4b8572 0xac58d4e8b905a) (w 0x23a431388f69d1b 0x188c43b4e8f91fe 0x16942f04e919102 0x212c311884e9d27)) (q (w 0x17cc1d485f49d2b 0x142274cc6191d2f 0x3a2c4154e9b8a72 0x3a2e414881f104e) (w 0x21e274ec5510711 0x21ec43688811c9e 0x1541c44e9f90ee 0x173452040559496))) (q (q (w 0x20a410f88e69d43 0x3a961a7836e9d47 0x3a9e47b853911f9 0x23ca754c55f19cd) (w 0x1540f34eab8abe 0xa0454a4ead8572 0x30341a186c29d5f 0x1b0e49a89771b06)) (q (w 0x2ef2758c2d1054d 0x3ab474e88fd0572 0x9ec5444ead9496 0x3ad63d586029d67) (w 0x3ade0cc83371d35 0x23c2525ca4b0711 0x23dc47f85cd1626 0x79c5de82030a5a)))))) (q (q (q (q (q (w 0x1545bd8ead03be 0x153c0f24ead8572 0x3ac475641e58456 0x154525810903ca) (w 0x2f3c28040558572 0x8ae4a289fe83cb 0x11dc67642b98612 0x2f3e15a8a329497)) (q (w 0xef446486190c1d 0x18b451c4ead877e 0x3ae6248810a9473 0x29c275dc28704b1) (w 0x9fc0da4ebd928a 0x3b0615b8a329d7f 0x2952091c12304b5 0xc041324ec3856e))) (q (q (w 0x17ac1388dc51d8b 0x17ae52d806d00d6 0x2952763c61b1b89 0xe0c2aa8ec30bd6) (w 0x277e01c89de8bd7 0xab22f5c5eb1045 0x37144644ec98566 0x39d458388c89d97)) (q (w 0xe0c1df85d30b9a 0x3afa766c387077a 0x230411b8ebf8a2e 0x17ae45e88230bd6) (w 0x21644388be11161 0x22b415982bf1a26 0xef428a88991606 0xb5c1854ecf8776)))) (q (q (q (w 0xacc6d6885902ce 0x21c41c38383058e 0x1d647678b550c72 0x1e943cf89770de2) (w 0xc325aaca710f32 0x2dc45bc8153043a 0xcbc689843b1162 0x2c0c27f8565115a)) (q (w 0x1d647078b410c06 0x1e943cf89770de2 0x21c416b8a710f32 0x16cc15982bf10b2) (w 0x168428a88b91132 0x17345aa88b50c6e 0xeec1dc83bd077e 0x37125aac8850f86))) (q (q (w 0x7745aa88c90c42 0x7761c38d690a5a 0x2fd25aac4771d0d 0x7745de4d698c72) (w 0x17ac45e83871896 0x16845fa824683bb 0x1b403383b9077e 0xe0c2aa862b0346)) (q (w 0x164c09182ac8b43 0x275c5814123856e 0x2ef41618ec48b27 0x168476382750246) (w 0x1ac1c181dd0aaa 0x48e2f588bd00da 0x13c20eec18916e1 0xefc6cb45a1892a))))) (q (q (q (q (w 0x48c46045eb877a 0x2dc60578c668247 0x19fa625c0b518cd 0x9cc12b467f816a) (w 0x96a743c0af1b2f 0xadc1534ec7856e 0x3b4613982589d9f 0x3b4e1dd83bd0835)) (q (w 0x2a8c45683f11169 0x22143e183af1286 0x39fa76acecd1182 0xb1c42c8dad05ae) (w 0x344c5de88b10566 0x18dc45a83f1115a 0xe1c1de83831daa 0x22143e183bb075e))) (q (q (w 0x16cc4608823117a 0x91a73fcecd1172 0xefc315859f1ae6 0x22f403680670772) (w 0x3b1276ac8c10246 0x3b16181806d00d6 0x3b1476bc2b31779 0x19c0368303048e)) (q (w 0xefc45e859f1b8a 0x1b646083b90246 0x12cc42c82d71345 0x344c5de88b10566) (w 0x39fc1f887e5115a 0x22d4464883f0b66 0x1b431b862119be 0x1f0c1dd83af077a)))) (q (q (q (w 0x3b3446088bd110a 0x2612036c8231172 0x11dc458816d0966 0x22b421987e51192) (w 0x1dbc4e48983116a 0x22f428a8a8b13e2 0x2262123c8c11d9a 0x105a036c24700da)) (q (w 0xd1439a42478172 0x1cd619883e50966 0xc0c0368ed51189 0x23244b782b880db) (w 0x18ac310883f118a 0x16742cd8203046e 0xee41df806d0a2e 0x1b64608123117a))) (q (q (w 0x243a11bcecd19bd 0x48c03688710c72 0x8dc46288bd1182 0x20fc2cd85171046) (w 0x230431c859f0476 0x21c41dc8123077e 0x772036c8bd00da 0x9d446041238892)) (q (w 0x346c2c3406d80da 0x157c10f8ce683bb 0x166e72788b8846f 0x1b22cec3f31171) (w 0x1674456459b8b36 0xfd453285de8b3b 0x3b2a3b7c3310a72 0x166e55588b10b36))))))) (q (q (q (q (q (q (w 0x111448e8bd500d9 0x2ef2442ccfd0346 0x2fa43a948bd8582 0x22c4259864b121f) (w 0xb43c988ad1a26 0xa1c1dd83bd1132 0x23240368885116a 0xe1c45e8dad0bd6)) (q (w 0x167445847938706 0x16760368433087e 0x36b42ce81630f25 0xe0c44288b5117a) (w 0x232467e8287070e 0x166c44c45eb8bd6 0x1f94091844b116a 0x972091ccfd0bd6))) (q (q (w 0xef427b8259024e 0x49412e41278772 0x49e13a812704b2 0x17fc3258275121d) (w 0xb4409586151192 0x1f940168ad902da 0x3b4c21984371132 0xef41df8d13115a)) (q (w 0x48c438821f0776 0x2d44cb412b80da 0x22d4095844d0b37 0x293446445eb824e) (w 0x15dc1de85eb0b3a 0x9d409388b500da 0x20fc7668cc28b3b 0xb2c16383cb118a)))) (q (q (q (w 0x2bc2258d971132 0x1b409388b50b3a 0x175c27441279356 0x22640b384790796) (w 0x250c22588b5115a 0xe1c6d6806d1546 0x167613a85c50706 0x226421f8bed1159)) (q (w 0x246434a8bdd005a 0x22c418886e90dd6 0x58413a85c50256 0x1b410f859d0fca) (w 0xe0c1c381271b5a 0x3b12095c12310e2 0x2ef425482b71b8a 0x4ac45a8d3d09ee))) (q (q (w 0xef413a859d031a 0x87c03580670772 0x49c036812310e2 0x173466f883e80d7) (w 0x1894464862f118a 0x3812091cc1d00d6 0x2c1a093c3e50966 0x3402095c3bd077e)) (q (w 0x59c2b0830d09c2 0x1c546d6858308fe 0xf2416386f10d56 0x6643d287a107a2) (w 0x33742f08af1107e 0x4ac42c85d319be 0x3aa44648623116a 0xebc1c383830a72))))) (q (q (q (q (w 0x21c410f806b0f86 0x1b445c8bbd0246 0xb5c4d48bc08257 0x232442c8167075f) (w 0x186415b8dad116a 0x4ac46282cb0c5a 0x21c410f8bbd1172 0x1b41c383830246)) (q (w 0x10dc5c0406b80d6 0x192a091c3bb077a 0x4ae0b6821f0bae 0x1782254c4671645) (w 0xe3c4cc459d8a82 0x17ae1638e868baf 0x17a2035c06b1181 0xd1420847938a7e))) (q (q (w 0x22164cb88c08f87 0xef468980b31a6d 0x22f603588230776 0x385c4588dd11169) (w 0xcc444c851b0dfe 0x232446088bd115a 0x221445c8c0909fe 0x25dc035882304e2)) (q (w 0x17843cf87590f32 0x22160368ecd0a72 0xef45838e031191 0x343c41f8219077e) (w 0xe1c1c188851cea 0x1b4035882304e2 0x1ac41143839172 0xc357819c80d7)))) (q (q (q (w 0x6764bb8db48007 0x183a357ca710f32 0x2d52411c8c90c4a 0x1b421988990a72) (w 0xef468988ad0b9a 0xeec1de841b0776 0x1f941958b3e910b 0xf9423b8cb507ea)) (q (w 0x393c44c806b0772 0x1d3c39b87ab1232 0x22144588cdb0f62 0x173403688b90abe) (w 0x232629c84fe917b 0x22b421f836d0656 0x1eac28d89d7117a 0x22c47278cdb1132))) (q (q (w 0xee42e6855f110a 0x1b445c806b0776 0xef41df8822910b 0x2c0a1dfc38310e2) (w 0x14e46078823926e 0x22e40368d3d115a 0x22c469788990c76 0xefc44288b515f6)) (q (w 0x1ac1c188710522 0xefe1f2876e8707 0x2cc07b80390745 0xe0e1c188c08747) (w 0x1ac1c18a5b1189 0x22f62ad8682910b 0xba2487c0b10809 0x9c450449378d62)))))) (q (q (q (q (q (w 0x27c600586649347 0x29961c18ead1189 0x83c297853b174d 0x18b42e2452f8446) (w 0xfd257dc44915b3 0xaf42f94b23865a 0x35c44028c0910b2 0x231403583311382)) (q (w 0x157c44288710706 0xef468988ad14ca 0x226403683cb0776 0x216603582750dfe) (w 0x22e24e0cd0d00d5 0x1f944e088b510b2 0x7760ee830e90b3 0x19c5e685b91c01))) (q (q (w 0x18b453285fb070e 0x1ac1c188c50dfe 0x25bc0ee40678776 0xf2c0b6883f0432) (w 0x36942fc438780da 0x20143c382cd0e9e 0x19c1018bcb0b0e 0x344c456816d070e)) (q (w 0xf2c3f283bb077a 0x22d403586ff1132 0x1b41c188c50c5a 0x221443888b90abe) (w 0x22c442c8a6500da 0x1dfa033c06b04fe 0x164e2c083878b26 0x1b42af852d0796)))) (q (q (q (w 0x21663168af8907f 0x1bfc44c883f116a 0x1ac033827f1172 0x22b45328383118a) (w 0xeec1de88b11a26 0x277a033c8b10246 0x48e035851b0896 0x19c035827f07e5)) (q (w 0x22b21ddc06d14ca 0x226428d83bb140e 0x2994035806d1c9e 0x1d8a1ddc8b900ce) (w 0x22b46c1833107ca 0x22e42338495068a 0x112409184f11132 0x299403683b9077a))) (q (q (w 0x48e1c188c50c5a 0x22647168a371009 0x18b4035806d0a36 0x48c3f28383118a) (w 0x231431685c280d7 0xeec45a806b0706 0x19e13a88b900ce 0x19c456843b0b41)) (q (w 0xef41dd88b50c5a 0x23041c188c50772 0x23c428b88ee80cf 0x3840dd830e80d7) (w 0x9a413280b905a2 0x23da036c6610de2 0x48e47e884b180a 0x128c246849f1b59))))) (q (q (q (q (w 0xe0e34580c28377 0xe3e272838f09cd 0x234c40884a311f9 0xeee2d988f08773) (w 0x23821dec6371355 0x168647e88eb085e 0x30a3f2cabd1a4d 0x201604b81051386)) (q (w 0x20fe24c84891ce5 0x16cc43c48718bea 0xc6c18c8266910b 0xc6e1a184208633) (w 0x39ca44cc53919b1 0x192a456c48d093e 0x263a458c0dd168e 0x2a2443242bd857a))) (q (q (w 0x22e62448dac916b 0x242a02ac06700a9 0x19c03748c180ce 0xb9e03382e680df) (w 0x29ea462c06712a9 0x19c17a490b80ce 0x25560338b5885eb 0xe224e0c06716b5)) (q (w 0x19c113438980ce 0x8a60338228844f 0x8ba4e1c0671821 0x19c5b3422f80ce) (w 0x8fe033823e93bf 0x3a720b9c06702e5 0x19c4ee4a6580ce 0x19e033890493bb)))) (q (q (q (w 0x23d2482c5a51661 0x219253dc8e30b6e 0x127c1c44a8980aa 0x210c2db8846957b) (w 0x5b420e830a9663 0x2d1e2db88d8883b 0x2d5641585b7104d 0x23bc5acc5b711b9)) (q (w 0x2d9e246866896b7 0x2e0645085b71139 0x2f2e40485b71019 0x2f3643a85b710f1) (w 0x233c5f6c5b71195 0x304610c8c98980b 0x34be46b861911a9 0x35c630c862311d5))) (q (q (w 0x2b366b88acd1201 0x35c631d862511d9 0x34241a68d331a25 0x12a625484e89a67) (w 0x25d26b8cd711d21 0x117c3074da58922 0x17cc2fa858b1742 0x146c4194ba18aee)) (q (w 0x7fc4f34db59152 0x279e1788d5283ff 0x15c40374d53889a 0x184c30884cf1b8b) (w 0x16dc47844cf92aa 0x12347394dd191be 0x385e41f84f09c03 0x39d624984871ce5)))))))) (q (q (q (q (q (q (q (w 0x39fe30e862711f1 0x38062fa8e971c01 0x1782748c65711bd 0xbec1364e9d9d4e) (w 0x3b1630d85f49d5b 0x3b2e24884a51ce5 0x2012766c61f03fd 0x187430748058266)) (q (w 0x3b565c78e729da7 0x17e2338c6710671 0x236a252c551094a 0x29ee53d85b30b6a) (w 0x2dba76cc53d12fd 0x362c5024edb994a 0x3b7622480c90842 0x1ba672cce50bc1))) (q (q (w 0x16dc3f64edf806a 0x1940c84ee18fd2 0x3b8e21b8aba8323 0xe22772c9551705) (w 0xcc45754ee78922 0x2e2a774c53915d7 0x212a5c5c06f12aa 0x25fa544c8111512)) (q (w 0x26344824eeb8796 0x188c473490582ce 0x2eac59f4eed8c42 0x13fc53e832b0406) (w 0x2cfe266860e94fb 0x2eae48085b511c1 0x3bbe47685b511b1 0x3bc648085b311e5)))) (q (q (q (w 0xc644e0803501e9 0x16d446e40359712 0x279c67e431991f6 0x2e262c8832093cf) (w 0x1ba779c2930b89 0x2ff20c2c18502ee 0x9f454a4bfd88de 0x300e60188fe9deb)) (q (w 0x3bde45485b51139 0x3be646b85b51195 0x2612513c0b5144d 0x169423b89470bfa) (w 0x31e429345fd82da 0x31e62e68db08a4f 0x2f82091c8ad0245 0x170a77dcc410f4e))) (q (q (w 0x1c3c3004efd8c56 0x1a9464f47798ef2 0x2092352c70f192e 0x31e277fc82700fa) (w 0x1f44534f0182ce 0x232c1f888e09e07 0x22bc4448827113a 0x27fc4204f058f8e)) (q (w 0x247c39b8a6b11aa 0x12cc5f087ab0f62 0xfc2782c5d91e0a 0x22a446b89010ba6) (w 0x1f4c44a88c71066 0x1d6c2844f079e0a 0x3c261e581028a13 0x219410889a917c1))))) (q (q (q (q (w 0x36f416482b71096 0x3c360ae84e49e17 0x3c3e2fc854d0c85 0x219e4708be110cd) (w 0xc3a787cf0f0be9 0x3c4632982e90416 0x1e125dac3b31769 0xb6c68f4f138966)) (q (w 0xe3c23486f89a3f 0x594329446989ca 0x8741744f1582ae 0x3c6677f88309e2f) (w 0x105a6d8c1671b61 0x200278dc019003a 0x5c278ec80d068a 0x8740b8407780ee))) (q (q (w 0x232a0b8c3090616 0x201a78fc8df0886 0x69a790c8110886 0x3a5c77341a78662) (w 0x239c75186869e47 0x159436b8eb49e4b 0x3ad61398e408daf 0x237c793c0c919dd)) (q (w 0x3ca478582589e53 0x9cc531881102ce 0x3ca403e88fc9e57 0x10ac4694f2b9e56) (w 0x3c2c6cb4f2d91be 0x234c79080b302ce 0x3cb2797ca631e5a 0x11ec5b74f2d9e56)))) (q (q (q (w 0x3a345a2815d1332 0x247c3848737061a 0x1ecc3d587b10de2 0x3a3616b8be10422) (w 0xad416388651096 0x3cc63e78891117e 0x15a47988db11e41 0x35341a28d970aca)) (q (w 0x234c2e688a50166 0x12cc47888fd0882 0x365e7958f2f1e5a 0x180c27485650159) (w 0x1bbc4bb874f1c1e 0x210c108830d0dce 0x11e46038ed10592 0x236c44e880902ce))) (q (q (w 0x112c21b87c71112 0x219416b85d914c6 0x59c6e540ad9d6a 0x1ec439b8f131e3a) (w 0xb5c05684b317c2 0x298c75a88650bb2 0x17341f840ad8896 0x22bc444889d1b97)) (q (w 0x112c21b88e10f8e 0xd147894f21815a 0x1ec447988a70e6e 0x39ec4328be100fa) (w 0x1ccc7894f2b84e6 0x204c1a2816708f2 0x3cac03e88f3114e 0x112c0568f210966)))))) (q (q (q (q (q (w 0x59c1088df6815b 0x298c16488071082 0x219474688409bef 0x22ac1398e7b1976) (w 0x201a746c8870f8a 0x23542e68e8d1b62 0xd142b285691bee 0x226c46784b31a9a)) (q (w 0x110c0568f1f1da2 0x2b66cb84370896 0x2f844328eb51e31 0xd1420889610f5a) (w 0x207c41284b307ca 0x10dc2258443104e 0x2b6056882b105e 0x23a26cbc93b1199))) (q (q (w 0x350c28240ad815a 0x39c6774d438662 0x2b60568df7932e 0x21d4436873510e5) (w 0x21f421b844b0886 0x2b440d887710f2 0x24ec46b40ad91fe 0x2b66fb80ac8e6b)) (q (w 0x180c7078565174d 0x3a364f780ac9bef 0x144a0dcc22f0371 0x16ac6db451383de) (w 0x9726dbc72f0822 0x39c12e4f1984fa 0x25dc6db4e8d9d1a 0x3c7e11781b29b6f)))) (q (q (q (w 0x2b6056827d1d19 0x50e0a181910601 0x265a0c8c5170371 0x303c4734e8d9b46) (w 0x89c0d94f218a2e 0x35e66bc835a844f 0x1d82795c5171df9 0x16c436f47618abe)) (q (w 0x1b7e2578c3a8b63 0x3c2a796ca9511bd 0x96c40888df02ce 0x9cc4178a63152a) (w 0x23f403e88de9e5f 0x9cc7978a9511a6 0x2bc70288109e5f 0x2a5446f84b307ca))) (q (q (w 0x3cbc04e827311a6 0x3cc63ac8cd09e5f 0x3cd64ff8f338f3e 0x3cbe43e893d1e5d) (w 0x3c541858f170621 0x28244754f17992e 0x3cbe79788e89e6f 0x181a79cc2b31099)) (q (w 0x393c4244f3b8aae 0x1a1a79ec8431076 0xfcc4074f3f843e 0x3d0e10f8e029e83) (w 0x20021bac3e106e9 0xf86406880f1c9e 0x1b8657683450dc1 0x21d27a2c3f310e9))))) (q (q (q (q (w 0x3a7e1a68e9f1576 0x36de39782471b6d 0x26a27a3c2b71779 0x2024604821f02ce) (w 0x26a616b88db11ba 0x3d264038f1d1e25 0x37a47a5c3cb1135 0x3d240b3897b09ce)) (q (w 0x29043d887370e9e 0x2aec74589a90966 0x177416b85d9069a 0xa042e2862b14c6) (w 0x3cbc0568f47000e 0xda40a180f49d17 0xa040648abb164e 0x26a44134f4d952e))) (q (q (w 0x201c7a0880c9353 0x209410f8de89e83 0x3d040b3830d12f6 0x1ecc3d886f10e9e) (w 0x3d344d484b31482 0x1c2ec82d71d16 0x18ac53185dd1e8e 0x3cbc14080ad0b8a)) (q (w 0x3a2e140893a9353 0x3a7c7a68f4510f1 0x3d1c4d48de110e6 0x1774531862b1d16) (w 0x3cbc14080ad0b8a 0x1c4b98f049353 0xa047438e7b058e 0x1f1c4448dca9e0b)))) (q (q (q (w 0x22744658827115e 0x69c7a44dcb91c2 0x201c40688011e3a 0x38643a54f458fee) (w 0x2354453847912f6 0x372c2598f451e02 0x21d26e5c2811e0a 0x372c6f088731bde)) (q (w 0x210a6e5c2810b8a 0x1734470882719be 0x24ec6e54def91c2 0x15dc28a834d1576) (w 0x2a5c2e289a90c82 0x26a67978281015a 0xd3455d8ae311b1 0x2b8e472855f113e))) (q (q (w 0x1c64286819f0ce9 0xe44571835107a6 0xc342c3816502ae 0x1ebc37887070e2a) (w 0x157c6048b130f66 0x87c3e488b311ca 0x3d1c42f82d70bb2 0x17146f88a631016)) (q (w 0x3cbc14080ad0bba 0x1c1e4d488771052 0x202c6cb84e11cf9 0x236466f88450bd6) (w 0x1734596834d1576 0x26a4414870711d6 0x1c1e0568f2f0502 0xdd24d4cf3d108d))))))) (q (q (q (q (q (q (w 0x3b2c2fa43758a32 0x372e6c585c695c7 0x6e64f780c50371 0x3c7a4f7c5171421) (w 0x284613e8cef018a 0x228a780ce4f11ed 0x3c06780889b07e6 0x11dc4068a6311e5)) (q (w 0xcc41e5810308f2 0x233c45088ef07ca 0x284446f84b31e02 0x1c1c13e834d1576) (w 0x271a508c8e9015a 0xfcc47b49c78a32 0x237c47888d304fa 0x3bd41a789c711d2))) (q (q (w 0x24ec50880ad0e0e 0x9724e3c70704fa 0x9f4508c26901ca 0x164a4e3c707138e) (w 0x23742af83cb0a7a 0x3c0646d88cb113a 0xfcc3a58e191145 0x3c16259847912f6)) (q (w 0x3c1444d8e4f1bd1 0x11e41988f089bd3 0x233c450806b07ca 0x3c042598f411bd2) (w 0x208a4d4c5171352 0x21146f88f210a7a 0x2394466889f11b2 0x17745048a631352)))) (q (q (q (w 0x145c55d8e9f0c82 0x28a454b834d0b8a 0x1c1c13e8a03138e 0x208e47f8707815a) (w 0x26a61a281a7169d 0x3c1a4e3c3c11d49 0x3cc59688690172 0x298c7578e7b0bd6)) (q (w 0x2b44768881015e 0x3ce38388230502 0x2cb26f4c9971045 0x3d41a681431e8e) (w 0xa040648abb164e 0x37c64b989a88287 0x3cc0a188e311ea 0x20cc05688230502))) (q (q (w 0xfda74fc70711ae 0x23ec427853d1586 0x22a459685151412 0x20cc6f4809d1d3e) (w 0xf9440a8479152e 0xa04079814311c6 0x235c056882311da 0x2bc4cb40f38e0e)) (q (w 0xda61b4834c8287 0x23d44548a5f1351 0xda455d88e31066 0x2b441180f3152e) (w 0x2c9a52fc70711ae 0x27407283f7124e 0x145447d821f132e 0x2aec47183e514be))))) (q (q (q (q (w 0x20540b3847906d2 0x235c4118a970286 0x20cc05688ed1102 0x213a079c0f30e0e) (w 0x28241e583451db2 0x2aec32088fb11c6 0xd342e285170662 0x23d45148a971152)) (q (w 0x235c411828101e6 0x2b638388ed015a 0x2e463440f3927a 0x1c1e198883a8287) (w 0x208e2fa8e971b49 0x295a493c33516f1 0x253c5b74a5f8de2 0x1c04e8ec69587))) (q (q (w 0xc3a634c5d91c0a 0x192a6d2c21d02ca 0x2af26f4c21f1ad6 0x1ec2744e05891a) (w 0x3a962ec88649d3f 0x37f2763c4b312f5 0x291a6fec0af051a 0x1712523c0af051a)) (q (w 0x26ec1874ed9851a 0x43a4ddc21f0abe 0x1ef41ac410f8292 0x16ac63441498662) (w 0x1ef623c8167180e 0x31a662087a71781 0x3c060b3847f1585 0x43e153810f0559)))) (q (q (q (w 0x3c161db83b50c0d 0x8646b5cd6b1589 0xc3c03f84e89e0f 0x12dc7864f0982de) (w 0x200437f88089e1b 0x14f41e587769e3f 0xa2451f88108eef 0x3c863ac8506947f)) (q (w 0x3cbe1c2848d19e9 0x344c210814f09a6 0x20226e5cdcb0dfe 0x120c40543e187c2) (w 0x371e0578dc69e83 0x212a7a2c4b70b59 0x2e458b4f499e1e 0x3d362a885f8962f))) (q (q (w 0x18ac0bf8ee70be9 0x3d3e25b8a589dcf 0x3d4623a83c909d1 0x8927a9c33507f9) (w 0x1bdc19c42258daa 0x3d5601080e28dab 0x2f5c7abc4831585 0x370c6d74f599016)) (q (w 0x180c7a786049b87 0xc433587209e9f 0x1ec618835707aa 0x19ae1fe84e901c6) (w 0x2e5a286c1f90a19 0x3cc3f84f5b8a36 0x3d7e13a825a9ebb 0x1fb43ea8c69000d)))))) (q (q (q (q (q (w 0x1fac5de82cb056e 0x34fa7b0cf5d01e6 0xb2c7af4f6385a2 0x3d747b18f609ecb) (w 0xc2410887d89ec3 0x37dc3f64f678592 0x35bc3f08e4b0786 0x1d3c60387e909d2)) (q (w 0x59c2ec8efb12ee 0x1f5400386e70dde 0x3d7c16582b71ece 0x3d8c3f587b50fbe) (w 0xb2c7734f698c56 0x1f844af8cfe9dcf 0x18ac09387e91ade 0x1145d3412788f2))) (q (q (w 0x383c08f85650096 0x1fb44bb86a70c06 0x1ef437386e90bb2 0x9547b387d9000e) (w 0x27409382c9056e 0x3d8c3da87df1ed2 0x3b9c3ea847902ce 0x2b3c3eb41278fd6)) (q (w 0x3d843f78f5d024e 0x39043ed412781e6 0xe641088d008f7b 0xc2c64b8c830022) (w 0x1bac08f83fd0622 0x1a4c34a86a71232 0x2624185495f814e 0x3d8648a8dba9dcf)))) (q (q (q (w 0x1dca7b3c663024d 0x17546434f698422 0x1c6c38c86f90cea 0xe447904c8787aa) (w 0x311c6434f21871a 0x30ac3e785771e42 0x1ae47b088910dbe 0x3c3437389770d2a)) (q (w 0x3d9c375816d09d2 0x3c846434f6b824e 0x3c342748f6b043a 0x1b7c61587cf0aee) (w 0x1a547b0889102da 0x3d9c37389770dd6 0x11a438d4f6b824e 0x139c30283d50baa))) (q (q (w 0x7dc5d344699856 0x176415186030382 0x3ae4232886501f2 0x17e47878a791096) (w 0x22442bb84690956 0x11a410e8c4688d3 0x3d847b5846708ea 0x1b6c4bb86950d72)) (q (w 0x1f3c7b386e70dd6 0x17e2623c12702da 0x844425854d1d96 0x311c3a986f1061e) (w 0x311e417812702da 0x311a75ccdf711e1 0x190c5714c4794aa 0xd5c6434ae3988e))))) (q (q (q (q (w 0x3d864d1882e988f 0x224445f8c8717be 0x1b7c42585770f9e 0x11e42748f091e1a) (w 0x7cc2894f6782da 0x23c437e867b068e 0x25c083869f0d42 0x198435580dd0232)) (q (w 0x30c4391872d126a 0x3c247b383c30726 0x1b7c7638f0d09d2 0x11e405387cf117e) (w 0x20445cd816d061e 0x1f3c4488eb88233 0x29bc5828c07066a 0x198448c80e307fa))) (q (q (w 0x5b408c87530e92 0x204423c8127014e 0x30c4623411995c6 0x1b7c78684e900f6) (w 0x1a543a783fd01c6 0x1ba437586ef1232 0x224445f816d0232 0x11e409380a70f9e)) (q (w 0x4662bb8ae31022 0x19ac38c820b0ce9 0x2c618835707aa 0xff478684e91e12) (w 0x24643a7830f01c6 0x1eac3d886f10cc2 0x5b42bb81190f66 0x49c05387cf117e)))) (q (q (q (w 0x2e571881108f2 0x5b4187821f1ec1 0x180c03d8a588233 0x1b7c78684e91ea2) (w 0x1a543a78b0501c6 0x1ba437586ef1232 0x1f3c448816d0232 0x204423c8127014e)) (q (w 0x2c47b884b15c6 0x2b1410f89f080f7 0x38c1fe8f0d1e12 0x24643a7830f1aee) (w 0x1eac3d886f10cc2 0x2c47b807b0f66 0x49c05388bf02da 0x2e571881108f2))) (q (q (w 0x1ee1ab8f4f190d 0x3c342748399008a 0xff458280e30dbe 0x246434a874f023e) (w 0x1bac37789770d4e 0x2c62086e70dd2 0x1f3c44888bf02da 0x204423c8127014e)) (q (w 0x26f408d400b95c6 0xa9c43241198622 0x2c16b82d10a27 0x19ae002802e8017) (w 0x20ba34fc27104b5 0xc9403d49bd94aa 0x38c1fe8b051862 0x246434a8c391e0a))))))))) (q (q (q (q (q (q (q (q (w 0x1b9c37486eb12ee 0x2c1203dc4e90dbe 0x301c3a489f19232 0xc3a537c4b71e1a) (w 0x2b4611183d115a2 0x1a543a78e9f01c5 0x2a571c6eb0dde 0x87454d400b977a)) (q (w 0x208a54dc16d174a 0x208e41687f70c56 0x1d3c0b68a6f00f5 0x3104571807b8dde) (w 0x11e40538a6f82da 0xb2c4088dbd174b 0x29ba623c00b024e 0x29be23c80a705ae))) (q (q (w 0xb2c62380b7132d 0x20a2005c0f30016 0x2c4744c4794aa 0x35de5df8844990f) (w 0x202c74fc2cb1779 0x239a763c00b190e 0x114025851514b2 0x55408f891d01fe)) (q (w 0x180c23385ed0232 0x1f2444585dd004a 0x1ba435386e712ee 0x5844148211060e) (w 0x2ef415b885f0bb2 0x1bac34a8aa5113e 0x35dc1088f61860e 0x35de41480a702c2)))) (q (q (q (w 0xb4416b8ecf000d 0x1a1c7a380069ecf 0x211447288e70432 0x35dc7b5c9a3159e) (w 0x3db672080069aef 0x44c0c78f671aed 0x49c0058c871d8e 0x31d47a7400b81e6)) (q (w 0x2b444bb891f095e 0x11dc37386e9180e 0x224447e8d5b0b9a 0x20bc0b687cf043e) (w 0x80c6308654824f 0xf041c8859f0e2e 0x13a42ab85250a5a 0x11dc30185df173e))) (q (q (w 0x224447e88f70b9a 0x1ae43a78f050dbe 0x1bbc4bb8919123e 0x198c37386e90dd6) (w 0x20bc093816d0f9e 0x14962e68946824f 0x49c3f84c7591fa 0x49e079800b0c7e)) (q (w 0x18fe2a18f211685 0x2d0e19885090bbd 0x18fc4cc83d50a66 0x11dc2e686df09d2) (w 0x2a2231fc4ef0e42 0x259c31f4a8985ae 0x224437487490f36 0x29c47e89f7117e))))) (q (q (q (q (w 0x1f3c16c82db1512 0x2dba31fc82f02da 0x84447e8477131a 0x1fc431f882f02da) (w 0x49e079800b024e 0x1fc231fc0551021 0x1a9c3494a8998ea 0x321e138826498eb)) (q (w 0x49c5448d7785a2 0x16ea093c0f30016 0x295a2ddc4770b9a 0x2dbc3ec891f0dd2) (w 0x1f545de87f3058e 0x1fcc23b81271e02 0x1f5c7b180f30016 0x3d52544c12701e6))) (q (q (w 0x308466a4ec78152 0x347c0f987ed0aca 0x1f843018f090612 0x25dc37887270e9e) (w 0x1e943cf87a30dfe 0x1f42f187e90f32 0x1ed454487e30516 0xfbc09380f30a4a)) (q (w 0x11dc2e685fb0606 0x2cb62198b2c9513 0xfbc0938f631511 0x3a0a544c5fb0606) (w 0xad412c4cd58032 0x1bac34a8cd69a3f 0x204c4b78ba49d07 0x2a2407987f31a3e)))) (q (q (q (w 0x17ec18183ef0016 0xf0c6fb88f29a3f 0x224c3e884e91c96 0x5b4377874f0c0a) (w 0x176433186e712ee 0x1a344294f0585ae 0x15946fb86510052 0x230c44987d111e6)) (q (w 0x11d4301860502da 0x1b7c59688a71e0a 0x1d3c4338be10176 0x1bac37789770d2a) (w 0x176416b86630dce 0x1fcc0b68d1f000e 0x2c54480f3024e 0x9d42fd830307de))) (q (q (w 0x17ec18183ef024e 0x19ec16c830c8017 0x41c08f86a103a6 0x1f541f481670ee2) (w 0xacc15a8b090fb2 0xa5c12e8259013a 0x1aac37887e30f6a 0x3c343cf87270f4a)) (q (w 0x11dc5b787a30e9e 0x7dc294870e8177 0xcb45348f4f1bee 0x1b6c58483fd0b5e) (w 0x1d3c725879f0e4e 0xb5c30184af0f46 0x2dbc3cc89770b9a 0x1c16b8b4108ee)))))) (q (q (q (q (q (w 0x265c04e868f0176 0x1c9c3a787e11c96 0x1e7c3d18b2d12ee 0x1f45b787e90f32) (w 0xc0c07987b50fbe 0x11dc2ee800b0bf6 0x2adc03f8cd48177 0x1ba434983e91932)) (q (w 0x27425989f715fa 0x9746158cc909d2 0x173416c82db0b76 0x49e4a3816d08ee) (w 0x3d7205dc5cd0176 0x2ee05d83030bf6 0x356a093c5cd024d 0x16ee54d81ab00f6))) (q (q (w 0x2ea31fc63f1095 0x1fc413a80bb824e 0x49e2fd830301e6 0x2e7c0d58cd501c1) (w 0x19843938c831932 0x2dbc3d2879f0de2 0x20bc0b6847700fa 0xb6413a88bf04e2)) (q (w 0x49c05d800b05b6 0xc4205dc1270a4a 0x1a9c375811f03a6 0x2e455b86930d2a) (w 0x2f5c4098b2708f2 0xacc15a87f3109a 0x97412c809d056e 0xb5c168800704ea)))) (q (q (q (w 0x49c76788fc824f 0x2ec168830301e6 0xb5c43285fb0016 0xad45d28812824f) (w 0x390412c87f30357 0x2ec18185fb01e6 0x282c00541d3824e 0x17ec07980bb0fe6)) (q (w 0x4940c745258606 0x2a6c03d84671cee 0x2ef44cb809d0cc6 0xc0c2fd80f307de) (w 0x74c29281270176 0x1f8456287ee80f7 0x1fa43a786ff159e 0x3bec0b384790dde))) (q (q (w 0x1f5c59087d51882 0x1a5455b41258fe6 0x198c13486eb0172 0x3cc0928997013a) (w 0x1c03d83030bf6 0x1ee05d812703a6 0x1ea092c9a70c95 0xadc0d5407b84ea)) (q (w 0x3cc03d87f08357 0x3ae20e9c3030bf6 0x13a427283251862 0x24643a58b0507fa) (w 0x1a44349869512ee 0x5b43e785bb01c6 0x11a440845259536 0x25dc34a874f154a))))) (q (q (q (q (w 0x1b9c37586ef0db6 0x1f3c2fa86430cc6 0x11e42338a9b02da 0x97c04e852508ea) (w 0xc0c2fd80bb11fa 0x2c093807b03a6 0xb2c5d288108017 0x49c05d88fd0016)) (q (w 0x212a005c1d300f6 0x149641784699346 0x2e03d800b1379 0xb2c4328a6f1021) (w 0x74c47e800b0356 0x2e05d812700f6 0x5b405384790231 0x2ee13f896e80f7))) (q (q (w 0x46610884831955 0x2c093cbbd11d1 0x2f5c2e681188357 0xad447588451016) (w 0x217c0d582b70566 0x3cc00587eb05ae 0x23aa08cc3030bf6 0x74e16482c71eb2)) (q (w 0xae22ddc16915c9 0x74c422868f8422 0x3cc3f581190356 0x214e2fd83030016) (w 0x63c5eb80a71ec1 0x214c47582cb1016 0x74c42282110346 0x1fac1f781190356)))) (q (q (q (w 0x2c18185fb01e6 0x217a08cc00b11d2 0x74e15981d305ae 0x178c3d2866112d9) (w 0x2f5c2e68483014e 0xad413888eb1016 0xb4416b885f056e 0x3afc47348539052)) (q (w 0x211418482030432 0x464414885303a6 0x2c0d580f30fd6 0x211411585fb0606) (w 0x3cc3f581ab03a6 0x23a400585fb0606 0x3dac47441ab8016 0x6ac47581191052))) (q (q (w 0xacc3ec400b8016 0xadc79c41198fb6 0x206415a87f68357 0x65c29e81e483a7) (w 0x8ae29c8b0283cb 0x2be43f089a90fd1 0x2de240cc6371516 0x2472429c3e51646)) (q (w 0x18b456c844517aa 0x25cc40c485f8016 0x1f5c42f87ef1033 0x178a42fc7ed0016) (w 0xf943e1486788de 0xc9e193850a92db 0x26a63cf87591605 0x282e4088dc71095))))))) (q (q (q (q (q (q (w 0x214e2418da510a5 0x6e251fc2c7147d 0x229447b80390a32 0x27fc6e3883a8073) (w 0x1c1404041b99002 0xf1c196802b0c12 0x1be433d8f15008e 0x1594344868d0d16)) (q (w 0x383c25c84bb0182 0x25dc6db84150c06 0xae1a283e50e5e 0x1c8c0d089771c1d) (w 0x97404e8ab10092 0x2063188e16808f 0x17d42f9848914f1 0x18c42ec8865056e))) (q (q (w 0xf1e19a83f48183 0x1a362418ca512ad 0x2a264078a6f8662 0x142254dc6370a41) (w 0x14264ff8545032e 0x2740578e7d1019 0x236c47985cd132e 0x23c454a844915b2)) (q (w 0xfea5d2c00b1647 0x1c9c5a08da5124e 0x1e943cf89770de2 0x203424189570f32) (w 0x1f2c2e6809d015e 0x158c4cb83e5111a 0x87c29c8bdb0ab6 0x236c4508a8b11de)))) (q (q (q (w 0x1734005882b11e2 0x3dc0628ede924f 0x3c622388c501e2 0x3de2e38a9b0b89) (w 0x18246058a450e05 0xf9437c8b790d12 0x358a344c4bb0972 0x14f41c348c58432)) (q (w 0x15144d44387918a 0xf943464a4593fe 0x2c0c0e785049537 0x1a362e6868c839f) (w 0xfd240cc8190fd9 0x12642f84115822a 0x2f6e53c8e7317ab 0x1b744eb81cf053d))) (q (q (w 0x2be44ca41cf8662 0x50e0a182688dbb 0x302e1a28ab10e46 0xb2c1f780cf016d) (w 0x32ae12e863110e2 0x33263f78f430fd9 0x11243eb8d1f8fe6 0x3696005835101ee)) (q (w 0x32122cac21f0b29 0xfec25c8565066a 0x1c9c2d68e0f0c06 0x254c0ab816512ee) (w 0xf9456187990f3e 0x203c46e848312ae 0x173449385950b9a 0x32160d58bbc924f))))) (q (q (q (q (w 0x87c34381e5000e 0xb4449388f911e6 0x347c0578eaf04ca 0x2eda493cda5013a) (w 0x6844bb86b105d2 0x83c24187991b92 0x380c3fb89570446 0x20b441580af0b9a)) (q (w 0x1f5c3dc88211062 0x682493c997124e 0x25144ab4937926e 0x32126d2c9671a3f) (w 0x1a1c0038f4303ca 0x337c4244c85843e 0x3d5a6fbced71b6f 0x32ec6db4e0382c2))) (q (q (w 0x1c16b8e03101e 0x321447c85cd1bee 0x251470a4c85924e 0x1c42382d714ae) (w 0x20345de82b5058e 0x23bc2e68da59b4a 0x249e4938c8511e6 0x20b42e687430d5d)) (q (w 0x1a6634c80dc990b 0x249c4188c851055 0xc2c0988170924f 0x2c0440b4131992e) (w 0x9c016875682e3 0x249e13a89268eaf 0x5c06b8c310ead 0x1d5e19284fe81af)))) (q (q (q (w 0x584241895f198d 0x2f7634a8bdc92bf 0x2c561988b151a4d 0x2062618c15918c9) (w 0x2c31b8aa304ea 0x1a644ab4819924e 0x105234cc161014e 0x20344008f1d034e)) (q (w 0x2c044044c6587ca 0x3192642c2751bde 0x37c4423497392e6 0x9d419885091602) (w 0x337c580883a98cb 0x319613a85cd18ca 0x295c6dbcbdd0dd5 0x9d463289729bdf))) (q (q (w 0x18dc13a8af9190a 0x3196701800b124e 0xd7c5b78c8f0bad 0x1e646418c17192e) (w 0x175e01686e70e02 0x319640c8f6318c9 0x320c5728bef16d1 0x2d7a5b4c6f10cc2)) (q (w 0x3194585c4451616 0x2064067800b124e 0x2d7e0cc864e9033 0x320c64b867d15c9) (w 0x103c5a0467d8de2 0x319638587b306b6 0x1b1415181f718b9 0x2a8a362c64f0c9a)))))) (q (q (q (q (q (w 0x5c43fb4c5d8c6e 0x209c1988a451536 0x173431b827515f2 0x3174585800b103e) (w 0x5c6493800b1032 0xecc1db83b51771 0x249a40cc8af07ca 0x168254dc00b18ba)) (q (w 0x9d447985c5184a 0xcc4016863709b2 0x13642d083bc9773 0x2c2c5dc88a68b43) (w 0x5c454d87f31062 0x217a0b8c00b124e 0x5c43168aa304ea 0x12241c4485f8016))) (q (q (w 0x303c1a28d78924f 0x2ee6290891c9537 0x331c54cca991735 0x12642a885f6984b) (w 0x22e645c85f48bef 0x2ac42828cf91789 0x331c349891913ae 0x2f16198862d014e)) (q (w 0x2f143fc827517cd 0x2f165de82cb0592 0x65c3b98c190d6d 0x5c25f3c02d0422) (w 0x2a7a5e2c00b178a 0x20ec0b080a70422 0x2ef416582c91002 0x2a7e42f8171178a)))) (q (q (q (w 0x2f164248f3f108d 0x111456cc27515b1 0x5c454f800b1833 0x17d42448974953f) (w 0x154a15dc2bb0bee 0xadc2fbc5f31d2e 0x25c460742bb8576 0x209c4158c85976e)) (q (w 0x20b4222842f103e 0xaec00382d70bb2 0x5c454f8ad90c5a 0x2e465742bb8016) (w 0x1cb433080dd1af3 0xcc40b080a70d66 0x28e61658a388d67 0x33c58586b3103d))) (q (q (w 0xaec51c87f710be 0x2b6454f800b02e2 0x1f620b8c00b02e2 0xaee3f987e1148a) (w 0x17344ab85391351 0x1ace2af8387109a 0x1acc4098a450ff1 0x20ec10c8ea88d67)) (q (w 0x2c8c359c6b3114e 0x228c522884890bf 0xaec73d885f11f2 0xaee5188d110516) (w 0x238242fc69b0fe5 0x321458185391dba 0x247c42f89d705ae 0x26a62ec8c090f56))))) (q (q (q (q (w 0x26a44538c9d0371 0x5c4145800b10be 0x30243d5891f0bb2 0x6e60b8800b1462) (w 0xa2c0058b230fd9 0xc220dcc1b902e2 0x5940ab8e0f044a 0x1e9456189770de2)) (q (w 0x203c64e84830f32 0x23bc52288491b8e 0x1fbc2248a291146 0x6e447c87cd1176) (w 0xaec00385d905ae 0x5c414581a30016 0x2f3c51886b28373 0x3ba445042bb9a22))) (q (q (w 0x28c447985cd0d67 0x2c0440942bb8576 0x2e6c462869b109a 0x1ebc378891f0e2a) (w 0x157c60487b30f56 0x217e00385d90516 0x80c7748e0d1141 0x1a6c3d286f10612)) (q (w 0xb5c2ec81710516 0x5c442f88f3000e 0x6e40b8800b0576 0x291451888a28577) (w 0x212442fc1710016 0x28ca4d4c1711a22 0xb5c701885f1902 0xaec47c89a9000e)))) (q (q (q (w 0x6820dcc1710372 0x6c49b42bb8d62 0x24d44bb8a850c06 0x1e64111820f0762) (w 0x17345388ea919b2 0x16ea107c55f0a72 0x302447945bb82b2 0x18dc4a8485f92ee)) (q (w 0x26a60058171126f 0x6e20a1c3450285 0xf9460541b99352 0x268c1c388429353) (w 0x26a21c3c8dd0abe 0x9fc1c38a8589c2 0x17647b6438782e2 0x20ec10c853d1626))) (q (q (w 0xe1c45189a30176 0x2c0b8827f1462 0x26e628d89b8870f 0x18b40b88d0d070d) (w 0x18b44a843878016 0x2c0dc8171070e 0xc2457a86ea870f 0x2ec6f188470a7a)) (q (w 0x5c447783031346 0x26e445040bb8662 0x254405d4a9f8516 0x18b40b88387153e) (w 0x20ba05dc00b0372 0x83a0b8c8f7046e 0x6e62af8ce7043e 0x28920b8c0bb02e1)))))))) (q (q (q (q (q (q (q (w 0x289613983878192 0x23f254fca9511c1 0x177a0b8c0bb02e2 0x23f2561c4810a86) (w 0x2cec5b74af58176 0x2ec4784b139906 0x5c03b417182e2 0x2c8e1388dc680ef)) (q (w 0x204259dc2891749 0x2a4470a4a3f947e 0x83c4784a918432 0x5c60b881a30176) (w 0x2fae5e18baf17d5 0x23da605c27104b9 0x5c657a80bb02e2 0x2bd60b080a701b9))) (q (q (w 0xc42686cdbd1da1 0x34343f84de382ca 0xf4a6f8c1710176 0x37de2c185870722) (w 0x2822706c0bb0fe1 0x385e4258e1584e6 0x392e7068eb502e1 0xcf2531ca631021)) (q (w 0x10bc1de4eb5874e 0x3ae615981e0877b 0xdd2576c5b715d9 0x745da4375806e) (w 0x25b62db896c976b 0x122166c2cd0949 0x16d478940498b6e 0x3afe16b8efa894b)))) (q (q (q (w 0x1b82438c63110e1 0x1cc33546e18b6e 0x372e2148dca8cd7 0x2e823b0c5b30ec1) (w 0x16cc36b4ba18c36 0x5ae0b58ae28daf 0x1bea01ac2790069 0x5c33546fb8b4e)) (q (w 0x1b5e2ea86d68cd7 0x792568c16f15a1 0xf9437d4ae3842a 0x38341398ba48df7) (w 0x21942ec8df10b2a 0x2ec41785771c96 0x165405d84688b2b 0x5c46f883090432))) (q (q (w 0x302459d44698aee 0x11a4373897710ca 0x38342bb8e4b0b2a 0x16562af88c488d3) (w 0xfea51fca3f1095 0x266425e833507ca 0x2cee5d784ef0e8a 0x14ee19a853b09fd)) (q (w 0x245408b80f90559 0x11615b8165008a 0x29ea156ce4708d1 0x16cc2fd88f11d5e) (w 0x35aa156c2ad08d2 0x3bc2234c47902ce 0x16cc2d285fb1b4a 0x2e96156857702e2))))) (q (q (q (q (w 0x29ec41586ff0d65 0x16cc2d285fb1de2 0x2e9413a857702e2 0x15dc0b885b311e2) (w 0x1e0c504884682e3 0x23946ad86e913ae 0xb5c10f8a7b10b2 0x9d42d98f4710ca)) (q (w 0xab40b885fb0176 0x2e9676781708d67 0x35ae16b886505a2 0xfe427f83e718b1) (w 0x1a4c0cc891913ae 0x29c1988cc7162a 0x1b9c2078760962b 0x29c1878a9d1376))) (q (q (w 0x26ee156821f02c2 0x237c4dd81e50c7d 0x1acc4788d6b043e 0xd1c3798df69377) (w 0x1b9c37687610e2a 0x87c0b08b15061e 0x79431f855f055a 0x22443e784d9043e)) (q (w 0xbdc0378071117e 0x26ec2058ba505f2 0x1acc4788d6b0016 0x794343886483cb) (w 0xeec359821f11e2 0x216453d41e58d66 0x211c78388a08d67 0x20344d186ff08f2)))) (q (q (q (w 0x2f5c13a882b11ca 0x3d9c3598a7b1d3e 0x17ec05d82750b66 0x1ace0f28171055a) (w 0x1bce16b8ec310c9 0x23c45e08e4110c9 0x26ee216834c8ec3 0x1b9c4bb82710ec1)) (q (w 0x268c4258219061e 0x294440881610de6 0x5c40f2882f04e2 0x3ac20b8c2ad0d66) (w 0x9c413341e5856e 0x4cc04b8cd4855b 0x212c1598ed08d67 0x9cc53780388de7))) (q (q (w 0x3344417476187ca 0x2ab446f81710ec2 0x1d6416886f304e6 0x23f42e689570f3e) (w 0xb5c43287f11a1a 0x39ec4084a6f8176 0x1fc41398a6f153b 0x29be16b88650176)) (q (w 0xb44723827304c9 0x297c4174a6f94de 0x2a744ab87610f4a 0x9cc55688df0de6) (w 0x297e2e680bb02e2 0x2cec452809d01e1 0x1814707856510a6 0x25dc37887270c06)))))) (q (q (q (q (q (w 0x1e643d2879f105e 0x120c4ab876102ae 0x1f3c26c81711eae 0x173413988bf1122) (w 0x3c9c46f88f100e2 0xbdc17c806f0016 0x2a7405d87f114be 0x2ec3f88a6f04e6)) (q (w 0x23f415b887081e3 0x5c447b800b01e2 0x150c27f40f18176 0x15945bc833505ef) (w 0x1d6430186051c1e 0x5943cc879f12ee 0x22443e78f5712ae 0x282a17cc0bb11e2))) (q (q (w 0x136409886e91b2a 0x1fc413988bf0f9e 0x295c5054131905e 0x4c430287b30de2) (w 0x1fc4139800b105e 0x176405d88fd05f2 0x291451f413190ca 0x29bc17c81310072)) (q (w 0x17643f8827302e2 0x2ec47e80f110ca 0x4c605d87f11e52 0x1f3c0158251039d) (w 0x1fc413988bf1122 0x1b9c10888df0bb2 0x2ec4178a570dd2 0xf7422380808057)))) (q (q (q (w 0x1814255802b114a 0x20bc52b86e712ee 0x1fc40b888f70016 0x11a015c5d90176) (w 0xc2c1038f150d62 0x2ec45f87cf0612 0xe6c29a8688808f 0x13fc5a78e0f07ea)) (q (w 0x1cbc4bb891913ae 0x1f3c02386e70dd2 0xf942ec88bf1122 0x11e05d8331068a) (w 0x11c302896312d9 0x237c01581a30072 0x17643f8827302e2 0x385c54a80bb11e2))) (q (q (w 0x3c4432813114c6 0x2ec3f88a6f04e6 0xe62458e728057 0x12f453483e50b61) (w 0x18142b5837f0a52 0x14546ae40478c06 0x392453d8437152e 0x16cc0b885fb11de)) (q (w 0xac2d988f10056 0x7400d850e8057 0x20631b8d3c803b 0x3892078c1191779) (w 0xb5c4bb8b411482 0x337c2f180f10f32 0x1fac23f85b30b9a 0x33246a4834d0102))))) (q (q (q (q (w 0xb1c66f87d881e3 0x1fc407887d515b6 0x3c62e6802b0fce 0x4660598f4311a1) (w 0x4c611b8d0f1091 0x219479f899711ed 0x3c408c8f350262 0x24ec46941198056)) (q (w 0x3cc08c8c5d0263 0x17ec18185b301e2 0x4663f680f18056 0x3c4015893b119d) (w 0x393c3f040f18232 0x466214843f0fd2 0x1f540b383af0f79 0x1fac10f8119144e))) (q (q (w 0x18ac4cf4119999e 0x1fcc3f681190fde 0xac07887e70fe2 0x2bec49d88d48233) (w 0x17ec18185b301e6 0x73c74588ce839f 0x4c408c80f10056 0x83a078c02b0232)) (q (w 0x1fbc3f681198b66 0x1f5c70d8a970a2e 0x1fb472787e88263 0x333c3f787eb1b96) (w 0x1f8409887f3159e 0x1f9c3f887d71a12 0x4c6078802b0bf6 0x3cc62a811911a1)))) (q (q (q (w 0xc0c41288cf0b66 0x4c4078893b0bf6 0x16cc05641cf8056 0x17ec46a8afb119e) (w 0xac18181cf1d16 0x280c41740ad8262 0x3c409880ad11a6 0xb244e5402b8056)) (q (w 0x6c41ab8588815b 0x275c35c87150a06 0x65c37486eb0dda 0x253428140f18a7a) (w 0x4c60cb853d14ae 0x2ae43188a791221 0x9d413987f0839f 0x504066402b8056))) (q (q (w 0x128424783888283 0x8de15d8710841f 0xbe6108821d0ced 0x14c429f83cf16f1) (w 0x1eb42c18587181a 0x173449a87650efa 0x144430143578abe 0xe6e10e8de286ff)) (q (w 0x78a1e7cc8511e1 0x122e75a833d074a 0x17ec77c81710631 0x1adc48f8a708633) (w 0x2344247c5391a4e 0x2ec44d88d5104a 0x14e43f285008943 0x5c444d88d5104a))))))) (q (q (w 0x128625085b311de 0x32ec4038d1712cd 0x17340cb85391082 0x144646a882511a2) (w 0x65c4248cbb1511 0x23e445185a50b4e 0x14440b880bb105a 0x2a6407144a18942)) (q (w 0x265c159809d10ca 0x201c0158161177a 0x2104298ccbb0a23 0x20942e6802d19be) (w 0x226c46a802b0176 0x2be453d453f8176 0x14fc2b5c63704ea 0x128601584a10bf6))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,19948899517284195091136516),(3,16711630906),(5,1008876143438897217),(6,9887797121270665052173),(14,196820501061639),(18,66498742336053757865033852),(21,8523358232),(23,1582216129874555527191914881269764),(24,9740205152083120300036),(26,9482599341920093413526),(28,1117016417478738077),(31,534850550051423522048869318800),(34,85843068087348835903578129),(35,2341927092129665468142213754907180109665398107397041799198),(36,3800421139085892304916),(40,66497856833787026402869393),(42,12550774941),(48,13540261456164526620678),(51,16980353181),(53,128104446951526),(54,130874780091289053924950041),(55,11678236816),(59,237708063293524588113074257929),(61,29319587364907654114918425),(62,572025878663061589),(64,1121528813467639992),(66,4462669911486872426976348044763281),(68,1044945077062148248),(77,130869245464505973024653331),(86,139104932995245),(93,1121466134123159617),(96,9335169526510872682619),(97,1252047977422446610),(107,462799971472631115473171297037757012189193),(116,6789194545579070529687),(120,11843318642214821011497),(121,1144037463540572278),(123,9187491977384194146472),(129,29319919527918515348176964),(132,103366643671197),(133,999920078253678749),(135,119859385426076),(136,544759510679549847462653173900),(138,102761830983068565259853837),(140,4686036006804967137320),(145,76473708635055938283110444),(146,14130714920552032182304),(147,15033925728),(149,34155733495842075348115481),(152,4169270441171308879913),(160,117658549944471),(161,124828379808510974121099337),(164,3394583760616230035526),(165,122610177507483),(168,16711884999),(170,85837127659277656353087508),(175,10330361344806667583505),(181,11843246595064599838737),(184,69826572361793),(185,77380661164111953577509021),(190,65289853441461269392728214),(191,1139543210634739869),(194,106114550341785),(199,1008911880453062808),(200,9187564017383965442184),(201,105015843979419),(202,49851485795126143728871316108232327184),(206,15237839337042702377063),(208,161631296618535),(211,103669742927473342948098089),(213,103916399198252),(220,4686036009554417606721),(221,139103053717532),(225,65798611401359282513404559324264660998),(231,76473708761177074989441172),(232,9445881516150320857160),(233,851272692442398748),(238,34156213048133198765490208),(242,16980074559),(244,12987070831177568092189),(245,14499523684189595672582),(255,1153061705292939448),(263,14832803997),(265,90673421170501635002310673),(272,111225861386506744732852297),(274,2271823009066154195719340926566406),(275,828757450534666376),(276,106114751766686),(277,1603350194404630601),(279,132503030800542),(281,797230050293841964),(283,262470492037476332792386486311),(287,9408960980014576574633),(291,12618253054838561235014),(292,1080969475564863656),(293,72544109330920246917562537),(294,1080969475564830879),(295,38387305919409498479984711),(297,218256950845458),(309,104465953972377),(342,12752068758),(348,4686035980413936468013),(349,218256145448999),(350,1153060607123480733),(358,139101979648157),(368,25994340227052891329839108),(371,106115691405456),(372,119688341966159519812812806),(373,140200686092475),(377,14020646996240860422252),(378,140200686117008),(379,195721458982980),(380,2150128556280058141107465635479558),(396,8855401042257598406721),(397,118761685434439),(403,1612353545167495235),(404,32039744327098153717252100),(412,11953868503918762827780),(419,179226167279687),(420,3578997151557035933713),(421,179227241136199),(422,1638599),(423,1753287),(427,488666582928481725111275500489221328977926),(435,1049460773398061206),(436,15637995657),(441,9187383881097264046233),(442,8892303531561723437201),(447,314473646569911889998217986086),(448,14942340130748496445506),(449,1787976333079535634),(451,118209849270335),(452,1786060),(455,1585320401457225760),(458,1531270608053706772),(461,1441187617638162449),(465,7969952807729568678041),(471,38387564200831634362466336),(476,1117014211944939548),(477,16644038775),(478,136905372737751),(479,37783433377468488107073609),(483,1531274456545771597),(487,74958086838603013843132478),(489,12396644407632368042000),(490,12396716465226405969936),(491,12396716473473078755344),(493,9445818464105129156753),(496,72543445284146994075148316),(504,2535603287145631859248677446295558),(505,55615273684231053514563669),(526,3579091732649453535257),(544,119310501748820),(556,2150175607069896720337866078683142),(558,124834135071054884078067732),(560,121510733250747),(564,279803768465896887926399565853),(574,12987016787980898795549),(581,109964384665773),(583,314474553079642506154123493401),(592,623997043734092375468022947905),(594,12618144956902162473030),(596,106394807025325324246843424),(606,12913153249393756520478),(607,12913288357932669026334),(608,12913288357382577635358),(615,1153061708514386064),(616,1008928926708973726),(617,1144037465621479582),(618,1144037465621446814),(619,1144036915530088606),(622,1148554808472903833),(624,2039829),(631,15089787958356128956422),(644,572025876716560425),(646,13208400242012120932399),(648,616558219015835033116023988232),(649,12752224314),(658,139104864272424),(659,3501383072076922303766703468608220092350824471),(661,15790962426730303545386),(663,2576145827059448320510625625546758),(664,75263454469690479136481288),(669,195720653742157),(671,623997043254422968761108578369),(693,1144051210724843639),(694,13503584177088541573166),(695,14462814868371346866222),(697,16108085422),(698,17047609518),(700,4169428079254438486036),(701,38388006967742994066366513),(702,29319919527918515347783700),(703,195721459277860),(712,1148550411768570033),(713,4169459615996702228553),(714,13577375657532225757229),(717,16711852189),(718,1711436586065731629),(720,9298280541963080925270),(726,1720444882952634419),(733,118477608307068424572575750),(741,9445854489603344892057),(747,37635083428746995695944892880552227493268779376646),(754,2329605747565473735624486010010651455923950755715811016710),(757,11611119769),(763,1153060608935428268),(766,38388006994764591360647193),(771,1720444884026638398),(772,1477220814650114065),(788,140203907358895),(799,136351991562268),(802,25390246441303524050518020),(803,402910274813403923555219794054312712437766),(804,1769950938648330244),(805,12987016787982039982112),(806,222849155454322850919979466756),(807,1787965337157812228),(808,14794766178158820032578),(809,14610172612439680614406),(810,1842008532686258180),(811,1153061707440644286),(812,27985281060),(813,2892119),(814,3481897),(815,3514709),(816,3547417),(817,1441205211435089945),(818,193140408490553001469529890820),(820,9445872497405791477960),(821,23576857594766550171230217),(823,3219725),(824,9924726655810712150020),(825,3350797),(826,14351918195407746891782),(828,126033542186047456325828627),(829,14794640053176776130566),(830,589390162583687403079290697484247461150726),(831,14295720093),(832,15385134057108693409834),(833,15680281962288046235690),(834,15237560104519016996906),(835,4685981958109330366512),(837,3252503),(838,4686035991410395086877),(839,4686035980413936443433),(842,3449113),(843,292182262238227008540933431366),(844,37783433251352851240919062),(845,208915598884977),(846,3219739),(847,12617851028),(849,3350811),(850,172882053839387668386208027966777283911716),(851,3416349),(852,9187455939787927240776),(853,3547421),(854,136904298897601),(855,55615273738284695477387367),(856,3252519),(857,3173191286739557343248),(860,3449129),(861,140754200109209),(863,3547433),(864,3186987),(865,124829560836994051875938407),(866,28683330129176406204400762841341102392188816375812),(868,3350827),(870,3416365),(872,4612235483973226405900),(873,3547437),(874,14647093138680357363716),(875,4685954936512707018802),(876,3481929),(877,3383611),(878,1153058408905506968),(879,12987079838376621940768),(880,3800452665382795526166),(882,176479199928361),(888,3547457),(889,136351992455212),(891,3252549),(892,14499618272979467206722),(893,487303126865523005687146563822530865446916),(894,3252551),(895,1121514518205628585),(898,3449161),(899,900814489178906668),(900,3514697),(902,14352044320389790793794),(903,277332120402588647808542720046),(904,14610298737421724516418),(905,10920688689159931633669),(906,3481969),(907,15053020595190753755202),(911,3285329),(914,37782068178780597851987990),(915,3449173),(917,4612172453921891262489),(919,3383639),(921,1544788004811014176),(922,1144015470690549844),(923,3514711),(925,119697676230353639839383581),(929,1080956277935153192),(935,3514721),(936,130306423758996),(939,23891640387),(940,3449189),(941,3121509),(945,1616842849465811012),(947,17114292378),(950,12949965645805820968966),(951,37783433377468487972831305),(952,85838345315541998721253396),(953,1333091881000968200),(955,13577312598339336282157),(956,519972560624373217060128007931353023217730),(961,195720653414441),(962,12618104422856248696902),(965,36876037919385275385397268),(966,1121528261026644032),(967,1337631218984419376),(968,13577312604387119833129),(969,1711436585461579853),(970,195720317870121),(971,140754601893951),(973,1441205211434917905),(974,99136086609449551411879961),(979,3137857),(980,76171514163677233965932569),(993,103367511472574634396368969),(1026,405371247342608407),(1036,963840147433627727),(1041,76473745415943099095777308),(1055,139104865755357),(1066,119697676230361337695944770),(1067,208915598630941),(1068,1139547610023649464),(1071,124830888606248941883236411),(1074,1523770),(1075,1711436586065551445),(1080,1139547061341659324),(1090,105561640067136),(1100,563017031214809168),(1110,139104865722581),(1112,58491711424080401778975830913793073172),(1114,12953518138),(1116,77380587521259643176452124),(1118,128453054356550356233445418),(1120,123706736386205),(1122,1657386792661819437),(1124,195721459277892),(1153,38387896287284599861264432),(1154,4612222000113721409565),(1155,140204444491929),(1156,139104395952321),(1157,132504104607902),(1158,208915598770235),(1159,990910679572783257),(1160,1153060608667295957),(1161,262470492037476332790507159556),(1162,1540117),(1163,8191345281054069211292),(1164,3416405),(1165,2292174757820739162940200003551238),(1166,17181909224),(1167,3416445),(1168,3481957),(1169,3166831054731380136533392319818619277612728324),(1170,3166903197251826208489209282301500629522104324),(1171,139103322218700),(1172,227806659927735577603628859412),(1173,1153058409979248809),(1174,193138595101778536932424335364),(1175,3166831055063687135480226230583240020671463430),(1176,1253524),(1177,828759099802067089),(1178,3383655),(1179,136905372737705),(1180,140754200363177),(1181,14295695513),(1182,1745049),(1183,77380144799411771899379857),(1184,1153058408100200601),(1185,140754200207513),(1186,3121473),(1187,37783433305407044301864985),(1188,12349317273),(1189,14295728285),(1190,2924865),(1191,209461327675424),(1192,140754200436905),(1193,1860053724232826930),(1194,17114325136),(1195,1711436586065502237),(1196,3121467),(1197,22064667280065436634521622),(1198,140204444623017),(1199,21104029944759379366665453769427460102),(1200,3449175),(1202,1581229),(1203,11806425149668885504025),(1204,12987079838376689066016),(1205,1715936336597016614),(1206,12618036868861838139465),(1207,1507391),(1208,3137895),(1209,495231632057770006489556394012),(1210,119860459012136),(1211,3383679),(1212,1657456062096048176),(1213,12986944728738130567197),(1214,2398355970353002627080),(1215,486432745120645188),(1216,3121521),(1217,1148554810352271544),(1218,4612235510914550038560),(1219,1121523864859771033),(1220,2892097),(1221,1445708813008863264),(1222,209461327560736),(1223,1153060607123488925),(1224,123709555384477),(1225,118761550553109),(1226,14362804376),(1227,2039956),(1228,2150158270771006118235229424582662),(1229,2072769),(1230,61146779985817524696903957444972232710),(1231,1153058408100200600),(1232,1616854396015837232),(1233,16979959977),(1234,1153058408234655928),(1235,3137889),(1236,55614941597792933570486292),(1237,17181909208),(1238,119310501748822),(1239,1157541660923265108),(1240,4611992289593348358156),(1241,77380144799410671918325920),(1242,954858789118541908),(1243,101716168220736),(1244,9335174021312796885161),(1245,123709622509767),(1246,16644538408),(1247,12953518253),(1248,12953575568),(1249,1153054008711544992),(1250,1531271707766587412),(1251,7969957320676856627281),(1252,136904768561305),(1253,1139547611097170093),(1254,563017031214563376),(1255,1121506820483260569),(1256,136902687924377),(1257,16980123832),(1258,12617851033),(1259,3416421),(1260,3023205),(1261,4169401056556357099561),(1262,106114751733918),(1263,1148554807130562720),(1264,106114617516182),(1265,9445881489759491457184),(1266,2924885),(1267,9445881520547897548984),(1268,4612235510914080219156),(1269,1139547609419489464),(1270,9335174014715190247577),(1271,9187564017384233967752),(1272,1878068670753316884),(1273,1607853794636169308),(1274,140200686059670),(1275,1878069770600488980),(1276,12349350047),(1277,208915598639163),(1278,208915598368813),(1279,208915733127213),(1280,127554691473544),(1281,14295572633),(1282,136904768684201),(1283,1121523864859910313),(1284,16980050093),(1286,12618577332155284381778),(1287,140754468634821),(1288,12349284489),(1289,5192853998051396058752934149816464),(1290,140754467790941),(1291,1720444884832141391),(1292,16979959956),(1293,140200283406486),(1294,1139547610493231288),(1295,4612172460518827106333),(1296,14056991003448674074683),(1297,38388007008286936658591806),(1298,14429659199),(1299,139102718173341),(1300,136903694819497),(1301,1441256888481480736),(1302,14295695517),(1303,136903493230749),(1304,136904298799273),(1305,16711647401),(1306,140754468700317),(1307,140754468741277),(1308,139104932864157),(1309,1153058409979486409),(1310,1153058407294771353),(1313,1148557008301646014),(1314,572025877857640493),(1315,139104932307097),(1316,1148557009912299708),(1317,37782916796572980434305056),(1318,140754603081950),(1319,104466155413658),(1320,16980050077),(1321,16979927197),(1322,1540265),(1323,1441187619047579689),(1324,2576145827663652890332513010057222),(1325,16980123817),(1326,12953551017),(1328,16979828757),(1329,139104865165340),(1330,139104127500461),(1331,9482765981148183789652),(1333,12618104422856248696854),(1334,195720519704644),(1336,208915733127276),(1337,13577312604388260847633),(1338,14021056788618216644628),(1339,140204444418241),(1340,1139547061341757658),(1341,17047404663),(1342,911231472499369449473763582060),(1343,77379554481081765521449168),(1344,140754468700353),(1345,122607426191521),(1346,75262421204311177958170697),(1347,3121449),(1349,1121528813467541688),(1350,1139531116543770772),(1351,37783101264002722010832921),(1352,4686036006802416975917),(1353,4612235516959917588528),(1354,14429913241),(1355,16712007896),(1357,38387564200843729930059784),(1359,1135008271435792470),(1360,3514649),(1361,140754200305817),(1362,10330505466592283009044),(1363,84628386370159656615223316),(1364,1153058408234418329),(1365,1153058408234492057),(1366,118210252177561),(1367,1531274456545697812),(1368,1531271707766628372),(1369,14093884494345342271579),(1370,12544222866020493402132),(1371,10330613566177009647636),(1372,1139531116745236628),(1373,118761685827737),(1374,139103053758677),(1375,487303957775041805233237442038999193616390),(1376,1441187619047448601),(1377,1711436586065502285),(1378,12987016787981905764384),(1379,279803768023152512159233417241),(1380,1337604827618082848),(1381,19647332181198188591710216),(1382,1157562001888608352),(1383,139104932995241),(1384,4169401060404111065105),(1385,1261090910939324436),(1386,2398292924906760044552),(1387,21542830116),(1388,139104932864216),(1389,117110606332061),(1390,117110606332057),(1391,1153058408100077721),(1392,1153058408100274329),(1393,572019281995604009),(1394,14462598659850004201478),(1395,12986944727638283100185),(1396,25569361988),(1397,563017030879060041),(1398,1612345297286537254),(1399,4612194984565083340848),(1400,4612235519711582486576),(1401,76775977073509290317160557),(1402,10330559522981749661718),(1403,1121528811319918761),(1404,1153058408905760952),(1405,1139547610023395481),(1406,4612235508165166907412),(1407,37783433354950489835978772),(1408,12349448349),(1409,195720318197833),(1410,1531291499445788692),(1411,140203706269883),(1412,12544348973407935283220),(1413,9187564039926101377176),(1414,486435494503677972),(1415,486436594216673300),(1416,25569361956),(1417,2329632686146474547021604254328815697084375814663957585926),(1419,516119),(1420,208915598811243),(1421,12101501001654192971784),(1422,1139532766214004890),(1423,1612353544697290799),(1424,139104932405405),(1425,95119098486937),(1426,2398292919958219440136),(1427,16711663766),(1428,4686036006805302992944),(1429,136905372737737),(1430,628949711471096374521639731384),(1431,106115489931412),(1432,117659287871532),(1433,1711436584387567645),(1434,136901815509140),(1435,1153060609002799309),(1436,1544778657552711688),(1438,12101528030949210136584),(1439,1153061708313092311),(1440,14093884498194169839678),(1441,37783433354950489835905060),(1442,12618104424505784590406),(1443,1008923972261961824),(1444,140754602934459),(1445,17114341560),(1446,13577312604388260913200),(1447,12618104419007823659030),(1448,1531289300422533140),(1449,1878069770264944708),(1450,117659019436072),(1451,7969961814928219381896),(1452,1080981566299963495),(1453,131955757604976),(1454,1148557009912398008),(1455,14647012054643261980678),(1456,208915598639149),(1457,1531274456680013844),(1458,77378373745322217379725465),(1459,9445872496856035664072),(1460,39552858258392662370871838046714489189071526608900),(1461,995415926924345531),(1462,14093884496544901898271),(1463,208915733127260),(1464,12953297049),(1465,1657456062095818800),(1466,23892369516),(1467,38386973832963681820024854),(1469,17114300603),(1470,9445818464106203160752),(1471,1085478023464353961),(1472,117661166919752),(1473,12752068761),(1474,1148548761964437694),(1475,1153061707172241598),(1476,633902378027495221715044597920),(1477,1148536114828918928),(1478,77380144799411771899830473),(1479,1153061707440677054),(1480,1477227411921223688),(1481,9408924951217289167008),(1482,1481701871268839432),(1483,1153058409375523017),(1484,13134590733973237112868),(1485,11806488200064876650521),(1486,1157564209166270528),(1487,1531274456545304595),(1488,9408979020804385112108),(1489,10920801280799883427865),(1491,2576128492272046993798200480104454),(1492,9445872508950931800237),(1493,1144052858179518583),(1494,208915733127281),(1495,1531276106215890964),(1496,195718774595620),(1497,3023177),(1498,3763460089245669244944),(1499,14093884496544566927422),(1500,1153058409912271016),(1501,108208306736957833505136710),(1502,2039996),(1503,16980582573),(1504,14093884491596093177915),(1505,10330604558978157584404),(1506,72541895428831997331865641),(1507,12544222866021097381913),(1508,279807093454676733519435530269),(1509,117658214129692),(1510,117660630048832),(1511,136901748400285),(1512,55613723941525838866128921),(1513,292182262238213470250569220116),(1514,1153060608667295949),(1515,1008892082800304153),(1516,238056615977008),(1517,9445872512800632086746),(1518,231459545882632),(1519,3579051196402905620505),(1520,14093884482798926438459),(1521,1441187618846269481),(1522,328801260268716040),(1523,3136275291040569958425),(1524,238056615649288),(1525,3791507817615355368676016846771254045834379280),(1526,963886876476629076),(1527,215425143324316050159313223684),(1528,9187455935386055524416),(1529,119860459208768),(1530,140754200363201),(1531,9445854489601397751852),(1532,1556503),(1533,102766959772414902783942681),(1534,1839088195010028960161074107965155197638063948340117241860),(1535,314473646385412905921453350953),(1536,144294679154193265947890597661805279051782),(1537,139654621479031),(1538,117661972226132),(1539,314473646569853338256736239648),(1540,14093884491596093202491),(1541,1384596),(1542,14093884496544566927454),(1543,13208440776058034905161),(1544,11806425167262682292249),(1545,61146779985815408301875306058614030352),(1546,16710623255),(1547,1441187618846138393),(1548,139104932864201),(1549,116560581853336),(1550,16711688365),(1551,14610330273065281896514),(1552,1507349),(1553,202317723697231),(1554,314462462345670801870058397721),(1555,12986944727638082101280),(1556,240189082819596848264240037894),(1557,193520556695584),(1558,154485746286624),(1559,139100904849436),(1560,119686534126683053747281926),(1561,202317723459632),(1562,12953550996),(1563,139100905013276),(1564,153933775577095),(1565,12986944728738533384224),(1566,153826074712337990060693512703525806718980),(1567,15385134061505196023827),(1568,1441205211435089949),(1569,10330469437794794242065),(1570,864785694038827049),(1571,123157919563816),(1572,77380144799411771899715744),(1573,14295769245),(1574,9335119974268373172288),(1575,119860996178004),(1576,1441214007528112169),(1577,138553096503420),(1579,65968943047495049810590518862055415814),(1581,2089153),(1583,8276064949556450608129404316434452),(1584,1333091880732401669),(1585,1261112351416066056),(1586,71780887947925797242035391827303129096),(1587,12953297044),(1588,314470925933356867184874709021),(1589,178283314408939000453610389508),(1590,13208400243661657137222),(1591,6346436628220253446184),(1592,186923151433795),(1593,193520556802127),(1594,2335001),(1595,12101424440460527869977),(1596,4686035998008269864989),(1597,106115556016156),(1598,229256563998833),(1599,1008910226822627356),(1600,1080967821934297116),(1601,1441187617638129681),(1602,38387896287281850008281150),(1603,1556649),(1604,1531274456948449348),(1605,229256563884091),(1606,1144020418157330460),(1607,25502392427),(1608,8052894075869057124839230208524292),(1609,195718774333445),(1610,229253878980613),(1611,1441221704109383721),(1612,1441205211434975257),(1613,11806353092075116109849),(1614,1711436583582261277),(1615,1333126515751460900),(1616,12953542825),(1617,309521886043776919736875819033),(1618,1715922041267961924),(1619,4612068861783069401113),(1620,124826276785104381853261853),(1621,76473708761177072840908825),(1622,309519165554831899202425266201),(1623,2039958),(1624,3121481),(1625,1148554809747972280),(1626,7140255034235639892578951104208921),(1627,309519165554800374005033672729),(1628,309519165554800378403080085529),(1629,16711524509),(1630,2576168106353008928520021565685768),(1631,75262753542980013891698732),(1632,12987070831177568526368),(1633,4612235519709703151657),(1634,68725584339012),(1637,1121519458960375836),(1638,25692699239097478362071048),(1639,139104932864213),(1640,195721458720809),(1641,1121528811319828640),(1643,1261144787009085448),(1644,4612235519711716933712),(1645,14093884496544365551703),(1646,68727664943140),(1647,68727664386089),(1648,120960776314949),(1649,9445602263834016809136),(1650,4612235519711716933680),(1651,572025879736991792),(1652,517249969199395741771411336494911381028870),(1653,869298644414054428),(1654,4612172457769041264672),(1655,1253526),(1656,10330361346456203501573),(1657,77380144799408472895103136),(1658,990910679573168328),(1659,1261109052881182740),(1660,140754200305879),(1661,12544321951810170626073),(1662,140754200232129),(1663,3984911097821124657172),(1664,25942680003083386629978382538154258800297690316804),(1665,1148554809278390456),(1666,34155290679404314486874137),(1667,11843381714603527905339),(1668,1121513418694000809),(1669,7969930299079226622021),(1671,12550865069),(1672,136901748433065),(1673,1121518367436087494),(1674,1121501870868135980),(1675,176480005865580),(1676,37783433377453643022049312),(1677,3023169),(1678,279807093454622685925659246617),(1679,1445724208050642973),(1680,21103644591356310488466182758950109190),(1681,124831036756716160268689478),(1682,202864257794080),(1683,89464679944441726964629529),(1684,2892105),(1685,1148557009912266936),(1686,314473646385435442063679873072),(1687,9482747966750614061140),(1688,1148557009912447166),(1689,77682892871232035357130921),(1690,11806425167262682259481),(1691,14362681496),(1692,1139547610493493463),(1693,10330856742414945779720),(1694,1153058408905744568),(1695,2039998),(1696,2810197),(1697,414377900465791012),(1698,486439342995816516),(1699,16108085439),(1700,1121528812662235320),(1701,35666780080896418228256788),(1702,4685968447312595968073),(1703,140754468479085),(1704,139104932790465),(1705,5192928275662715912691003730362520),(1706,131957033074761),(1707,16980582593),(1708,35667481138247558564020294),(1709,11806353092076257017881),(1711,1153058409979388057),(1712,1724931987959431193),(1713,1657386792661680173),(1714,1589814653826416708),(1715,140754200109225),(1716,136905372795073),(1718,1612349146651091017),(1719,1153058409979502793),(1720,1157562001888378944),(1721,140754468831405),(1722,140754468872365),(1723,1384511),(1724,2039831),(1725,1148554810351878313),(1726,35667370426242523738980420),(1727,109962908074121),(1728,118761685844118),(1729,1612358493171146822),(1730,37783101313557162728202281),(1731,37783101313559911507296285),(1732,69827377897508),(1733,136904835653801),(1734,208915598762029),(1735,1121517267924459668),(1736,1121523864994226360),(1737,14056991008397483425854),(1738,229256563367977),(1739,1008907481869189204),(1740,118211795796121),(1741,10883930309550351187974),(1742,980554900165229981190756499462),(1743,1891573973150990384),(1744,1148557008100139198),(1745,119309360898197),(1747,12987079838376621506589),(1748,14295605405),(1749,9335065929424987324616),(1750,119860458913820),(1751,1711437685778554909),(1752,4612235510914549817373),(1753,12544348967910376710164),(1754,9372067513853228417064),(1755,176483964493832),(1756,117658147291287),(1757,84628386370172851560062996),(1758,1139547057851195455),(1759,262470492037476334439774601220),(1760,1715941284600668198),(1761,2576175533991215336803635157958664),(1762,1148550412170936464),(1763,101166680875161),(1764,4686036006804967358502),(1765,628950013702551278179738648745),(1766,1878051627987542036),(1767,1157562000948854848),(1768,16644751479),(1769,1157562006384918640),(1770,1612358493171146790),(1771,9482747966750479515712),(1772,9482747967849185853504),(1773,1157562000948904000),(1774,1157562008532287552),(1775,1157562001888510016),(1776,1157562001754292288),(1778,7822284272946888998961),(1779,9482747944760381505580),(1780,279803768797938281253171437600),(1781,9482747982143776850032),(1782,1121506820483260568),(1783,55612986058250442938458120),(1785,17114292408),(1786,139100973129882),(1788,4612235504316674449428),(1789,4612235504316674449433),(1790,136901748301977),(1791,1121512865984577580),(1792,1153060609472503996),(1793,38388006841624610300207129),(1794,16980353237),(1795,77380144830929271703249072),(1796,14056981987452118515732),(1797,1153058407294894249),(1799,14093884496543895527471),(1800,1121528813937238200),(1801,1661896990164615260),(1802,16979959961),(1803,139104865165356),(1804,1896116604367446089),(1806,17114267823),(1807,37783101313559911037378585),(1808,563009333223923785),(1809,972894627433521260),(1811,563009333559468105),(1812,1153061708447334591),(1813,563017030879117380),(1814,34155954825252360077680665),(1815,2924887),(1816,11342643287),(1817,9445881501304766005399),(1818,140754603081823),(1819,1153061708447334574),(1820,37783433354947741056475161),(1821,14093884498194169970782),(1822,136905372475561),(1823,1507487),(1824,16980074680),(1825,32039854985041848588976134),(1826,1085495065894559913),(1830,12544222866020493402137),(1831,4685981958111478079561),(1832,1004423127924121800),(1833,628948803854358431068067528902),(1834,9372067508911399936200),(1835,14362804249),(1836,1531345375045689364),(1837,1657386792661671981),(1838,10331316198088093409288),(1839,140754468700347),(1840,1945658398821990468),(1841,9335174018563144925248),(1842,76171514163694828769681433),(1843,9445854494552153850025),(1844,628948803559066385406032216128),(1845,1950085029682266148),(1846,534845713204154156849660764196),(1847,1531345375045763140),(1848,108312365498509),(1849,16644784332),(1850,136354543149269),(1851,66498742336049359281422377),(1852,1860047126156468294),(1854,4612235505416387403796),(1855,1157565307067269232),(1856,63140905975317496875534738511374712838),(1857,1445792371731275784),(1858,1252047977422446613),(1859,12617752729),(1860,4612235508165166833709),(1861,16711852185),(1862,136903761789081),(1863,1157561452132696160),(1864,9445881519998812799062),(1865,208915598860396),(1866,1157548810836099116),(1867,140754468577468),(1868,1148557009912176828),(1869,1603350194404491300),(1870,14020660539480905588858),(1871,16980582557),(1872,14093884498192760496190),(1873,8855446054062535483441),(1874,12483289211),(1875,138555110064237),(1876,572025879736934448),(1877,1134976933408153711),(1878,17114292374),(1879,16711868569),(1880,12617998399),(1881,16711688379),(1882,13423386765),(1883,13134644792562733621253),(1884,129754922877101),(1885,16711688380),(1886,176480140107884),(1887,4685909891719199416349),(1888,139104932552873),(1890,1148557009375428796),(1891,10330559509787811454981),(1892,12550774938),(1893,139104865722525),(1894,1148557006153941176),(1895,16980099259),(1897,1148557009174143198),(1898,9445881519998812913854),(1899,16711639213),(1900,140754200232089),(1901,4686035995258887225412),(1903,905319193217540233),(1904,117657945694232),(1905,136903627686041),(1906,140199075192976),(1907,194068164886560),(1908,563017031214604361),(1909,4169450602749328146500),(1910,1157565308677783648),(1911,1144037465016688736),(1912,139654889177207),(1913,1153058408301600921),(1914,14429790361),(1915,1144031966519025736),(1918,1139547611097530552),(1919,64685353525544478472675368),(1920,4686035998006323953693),(1921,76169705905361606656303176),(1925,5132063705109789052557952245112864),(1927,628950013665657792779689361581),(1928,65803276476886850673504582458736246790),(1930,119686534126683053747314694),(1931,980545229865414659284123492358),(1932,11342651540),(1933,1540295950055694343),(1935,75262421434023895944986652),(1937,1153060607660359837),(1938,594278924901558973735740383291),(1939,1761433),(1941,1139547611097137321),(1942,136351791128662),(1943,1139531116745236680),(1944,231455586623529),(1945,209465354068009),(1946,69827377340457),(1947,1008907483211595872),(1949,1720506457818644542),(1950,594275903767804233058056151084),(1951,4685981958109330366505),(1952,8264843975289668870229),(1954,14093884482797248602143),(1955,16980582587),(1956,628950013665657792779689361452),(1957,7822320269307241201745),(1958,1139531665762648237),(1960,12987016787981436035104),(1961,1531274456545730580),(1965,1153058408234557609),(1967,16711647380),(1969,2039871),(1970,139104932307092),(1971,1139547603445751871),(1972,1333101226849804296)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2295113 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x235446881b9119d 0x5c403541b98176 0x10bc14585c7119e 0x12840dc85b30632) (w 0x14c2250c4a1126e 0xac44d8825005a 0x16c62a28ca28a63 0x14c62d885311081)) (q (w 0x20e43dd883d07e1 0x16941988509108a 0x20ec2d8889e8cef 0x3d7a33bc5a50cee) (w 0xfd404e847718fe 0x1cb2344c5a707f2 0xcc4346868917d2 0x72413a85a7005a))) (q (q (w 0x1a242fe889e8d13 0x11dc76d46778cee 0x19dc40f88290662 0x16cc479802b0b4e) (w 0x209429888cc8cef 0x1694015867711aa 0x1e92298c4a10a7e 0x1b614589ff00da)) (q (w 0x27bc65d801f0a21 0x2ec145806d1082 0x23340b685170056 0xac05d81b911aa) (w 0x2392036c5310942 0x16cc47985b30bfa 0xac03685b3119e 0xfac208406d8942)))) (q (q (q (w 0x150c69041b988ae 0x3da208cc8f10ae 0x9d456d44a184ea 0x6400d86e08a23) (w 0x14fe2148e528a63 0x1a4c48f84110bc1 0x25f459280e1043a 0x259a208c1610b9a)) (q (w 0x36c233bc5391d7a 0x10ec07b46898966 0x1a3613a899481ef 0x1d8601586e1819e) (w 0x10a4250c1a30941 0x1b43b085fb1caa 0x1a262e686888ecb 0x21223ddc991101d))) (q (q (w 0xc344ff82030916 0x1ecc3d586f1123e 0x100413282d11682 0x9d44d2808109da) (w 0x12ac21485fb0a7e 0x1eea245c34d1a26 0x9d4245808102c2 0x16cc08c834d0a7e)) (q (w 0x2ba2040c4290bf6 0x14e42008a710656 0x344c4d288ef09da 0x20ac1a6827f126e) (w 0x17ec0408e550852 0x1d94036802b0ec2 0x122e1638a328103 0x360a3b0c2b515b5))))) (q (q (q (q (w 0x173410f8bff06ae 0x34a41ae4357868a 0x11ac399476589ce 0x2fc65e4733968a) (w 0xf343998d211332 0x15942b487650786 0x16d42e683451a9a 0xf0e01684b302da)) (q (w 0x1f0a399c0cf1a6d 0x3dc03647bb8e5e 0x2dda07bc2750346 0xac69f82d11af2) (w 0x1f961088ad48f7b 0x3dc47587bd11c1 0x1ccc01540f78102 0x20407b88310f7b))) (q (q (w 0x80c0f1884c81ef 0x1bc438a830d118a 0x181c1d287b30f5e 0x10041688eb5067a) (w 0x157c25584ed04ca 0x20c46c588f31a26 0x23e440981610942 0x2a5c4d285a11322)) (q (w 0x102c2fd82751caa 0x264c1ad41e38852 0xb434a87051b76 0x2040f180f68943) (w 0xf0a036c06d0056 0x1d92040c4b30a62 0x198a07bc3b10766 0x395c01541e38dd2)))) (q (q (q (w 0x16cc47743c384fe 0x1d82298c1710176 0xef45d545a184ea 0x17ec0b880bb11f2) (w 0x1c2c33e8952877b 0xd6c05f80bd0e02 0x17341a281a7169e 0x23c41f28331005a)) (q (w 0x23f445f87cf0056 0x17ec60188df052e 0x17fc123826c8c0f 0xd1439789350a16) (w 0x1c641eb424785a2 0x5a463143d78cea 0xd6c1ae832f07ae 0xb412386910e02))) (q (q (w 0xb6416d82d1068a 0xac2fd8c03117e 0x237c3e7889106ae 0x17fe6d48810848f) (w 0x1c66425867d82c2 0x1bc405e8e4318c9 0x1d96016830b12fa 0x22fc3e7802b0e32)) (q (w 0x173466f860711a6 0xd1449a850b0aca 0x300c4bb8b410972 0x23f426c82470bf6) (w 0x214e03688df114a 0x2fc105821d07ad 0xf5a49bc0e1061e 0x24dc0ac8169192e)))))) (q (q (q (q (q (w 0x1c041ad835d065e 0x91c42986910dce 0x1f3c4488357068a 0xb426c88fd117e) (w 0x1b4452802b11be 0x2dbc0dc8d20848f 0xd74381891f191e 0x6e616c82db07ae)) (q (w 0x150c1ad8cb10bc1 0x87c0dc4357865e 0xb41ab8c830622 0x1a5463148538b9a) (w 0xb442989378dd6 0x65c247485385a2 0xd5c0b487190372 0x22fc3e7889110a6))) (q (q (w 0x300c01684d90b9a 0x6e601588df0bf6 0xac33b867f1021 0x10341298952891f) (w 0x84431f8411017a 0x2244641831105d2 0xa5c2e688bf0f9e 0x215c31f42538056)) (q (w 0x150c207877905d3 0x27fc6478a7101c2 0x1ba4375891f0d2a 0xac2e6889104a6) (w 0x2a1c3b9425392ee 0xb4182871913fe 0x94c0dc43058056 0x17ec601802d0e5e)))) (q (q (q (w 0xc14247802b11be 0x150c1748d208373 0x320c4ff8c8f14e2 0xac0dc86e70f32) (w 0x6e645f87cf1122 0x323c53884fd0d49 0x103c48f8c6506ae 0x25f424786e90de2)) (q (w 0xac01688910616 0x2d0425c85cd0c06 0x1e9c46f85fb1806 0xac34787190616) (w 0x181c46982470372 0x20bc03688a511fa 0xacc15341b980da 0x173466f884b048f))) (q (q (w 0x18fa129c06d11fa 0xac198895f0a12 0x1f92174c8bf0f9e 0x94c4174305832e) (w 0x79a129c2d100da 0x14b423384011d6a 0x1ba448f8a7116de 0x109438c82b30616)) (q (w 0x6e445282e911a6 0xac129868f1096 0x6e6036882f11fa 0x159427f832f046d) (w 0x12e44788e0f15da 0x25dc3ac8b410c06 0x27fc3cc879f126a 0x300c687884b0a8a))))) (q (q (q (q (w 0x22fc44885fb11be 0x1b447e85cd114a 0x18fa11bc2710346 0x94e0158a451c06) (w 0x39d43ac8b750801 0x212c2a289ff0f3e 0x94c46984251a1e 0x22941388d77046e)) (q (w 0x6e60dc806d11fa 0x1bc4632813b0979 0x1cf42dd830b12fa 0x2d042a185330df2) (w 0x17342d98aeb1c1e 0x8de1988cc5005a 0xc2c4be86f118c9 0x29b458942e985ae))) (q (q (w 0x1bc44eb891f192e 0xf041af870b0e06 0x1204174815309e6 0x3b6c25584bb08ce) (w 0x11441f28b410c06 0x33c2fd88df1806 0xfbc01682d70b9a 0x224466285d712ee)) (q (w 0x23f445f83310f9e 0xba6015806d114a 0x2b0c64780991225 0x201448f8c950542) (w 0x266185897d0dd2 0xd2c2b383570ca1 0x1cfc3a086fd0cf6 0x17345a08603097a)))) (q (q (q (w 0x4a404e8ccc8697 0x3b6c07c880508ce 0xd2c2d485a70542 0x2640a9815902d2) (w 0x25dc11b82e90816 0x331416385d70db6 0x224461283311022 0x13642e688bf0f9e)) (q (w 0x1a3c42588a5005a 0x219416b88fd0056 0x1d9204cc06d0372 0x2d046478b6f08ae) (w 0x1b9c3748977123e 0x237c60182d70616 0x22fc3e7802b0bf6 0x36405c8d808253))) (q (q (w 0x4a42128405013a 0x247c34a8b6f08ce 0x19f418586e90dd6 0x2294016809911a6) (w 0x23f4015868f1096 0x1b40dc886505ae 0x1b1204cc06d105e 0x27fc25d80a10152)) (q (w 0x247c5a08603138a 0x1ba436d89771232 0xdfa11bc5cd0dce 0xd14112856903de) (w 0x23c40b885cd148a 0x305c185830902d2 0x17ec46f8c03046e 0xb5c45f87cf1122))))))) (q (q (q (q (q (q (w 0xcc46538cc50346 0x1b447e88a50056 0x12f404e8bc283df 0x1944163874104ae) (w 0x27fc5618c8f1096 0x25dc48f86951682 0xac37386e90dd6 0xba62e688bf1122)) (q (w 0x8947078971163d 0x23c40b885cd148a 0x305c185830902d2 0xb5c45f87cf05d2) (w 0x329c4088cc50346 0x23f4452802b0662 0x7bc205827100da 0x89a0f7c06d0776))) (q (q (w 0x99471f83011afe 0x9642128991059e 0xd2e3de809885d3 0xc0c1a5827105d1) (w 0x7bc46980cf0bf6 0x6e4432809909b2 0x23c204cc06d0056 0x22fc44888df0102)) (q (w 0x23f404c88e9114a 0x382040c06d0056 0x1e943308dbb1d0a 0x1e6c7888e810d16) (w 0xb6416d802d02da 0xb44016816d126e 0x7be6d4884a8373 0x22fc3e788910371)))) (q (q (q (w 0x6e6205802b105e 0x2040dc8f010c7d 0x173441785b1114a 0xac47e809911d2) (w 0x3d14061408180da 0x150c23580950a4e 0x29c45b78dbb0d16 0x25dc48f869510aa)) (q (w 0x1b9c37486eb0db6 0x3c04331897d0816 0x20443282d70252 0x23f42e688bf1122) (w 0xb404c88e902da 0x1b4452802b105e 0x1d8204acd770103 0x204412988d304e2))) (q (q (w 0x23f445280951e02 0x204036809911d2 0x17344a3802a812b 0x4a61388a2c8187) (w 0x30c4698f011022 0x23f404a886505ae 0x204036809911d2 0x11bc1f38afc80db)) (q (w 0x19845fc80de8103 0x152429b8716812b 0x3b1c05086548133 0x12f451140c3954a) (w 0x19ec27787410132 0xc240ac8169040e 0x37e2e689470616 0x23420dccdb904d9))))) (q (q (q (q (w 0x9fc42c425392a2 0xba613f8dca85b7 0x192a1a5cf6700d9 0x321446743578cb6) (w 0xc6405d88cb11a2 0x2efc420437f8bb2 0x20944038161060a 0x2ec412802d1472)) (q (w 0xdfe2fd837f0ad6 0xc6618c80bb11a1 0x10361088ac90ee5 0x17ec77b80bb1135) (w 0xb46bc8cbc8823 0x2ec41288cb119a 0x115e2ec85fb14f6 0x123e77780bb1199))) (q (q (w 0xdfe208837f08ad 0x211a22bc2c91751 0x333c1bf44bb8422 0x14266db830e89e7) (w 0x3a8c46e8ebf101d 0x3a0c1874527843e 0xb45eb85270a6f 0x144616585108a4f)) (q (w 0x149e279837f0a4e 0x12cc5f0816d0249 0x149c413882d1052 0xffc7af412589e6) (w 0x9d42e282c908ae 0x3afc42145278c56 0x84429388450ff2 0xb45eb82750a12)))) (q (q (q (w 0x15a6165898e8a4f 0x3002293c5270c56 0x35345a284170aca 0xc34103882b068a) (w 0x139c1c78817079a 0x1bc439b874f08ae 0x301c3d987b108ce 0x16d40b684b317c2)) (q (w 0x1ee440e88271052 0x49431585271042 0x4961bf85d909e6 0x227c75f85111001) (w 0xdfc092889d199e 0xdfe6b08be0824b 0xac7a3812510c9 0x203a092c34b00da))) (q (q (w 0x23744738ebf0a22 0x226c0b888a2879b 0x1b42908d3889e7 0x29cc52c4511824a) (w 0x13f438a84b7095e 0x2b2c6f481dd065e 0x5b41e58ac70dda 0x1f1444388cd1ab6)) (q (w 0x7760168171043e 0x398404e86611549 0x2ec19885a71ebe 0x77447388d102da) (w 0x309440782cb09e6 0x77627981dd11a2 0x289c5eb821f0a6d 0x1282293c02d0852)))))) (q (q (q (q (q (w 0x25f437580b90636 0x149c473880f1882 0x10a45138bd7005a 0x200463488a08637) (w 0x289c18d889f1146 0x3d1c43281dd0852 0x4941a5806d0a22 0x9d442c41dd8056)) (q (w 0x128603681250637 0x12ee13a84bb0a11 0x226c05d85b31141 0x9d450484ba8a13) (w 0x2ec2d988e502da 0xc1442044bb805a 0x272c42045118592 0x23340b68511081a))) (q (q (w 0xac284802d0976 0x12840ee834b00da 0x12ee13a89a48943 0x77431581250942) (w 0x16cc41541dd80da 0x33841ac44a18176 0x106c562834308ce 0x1bbc25587050e9e)) (q (w 0xf2c560841d0dd6 0x207c414816d105a 0xd0e2148a270fee 0x20941a1862b0975) (w 0xd2c092831b0942 0x4960ee802b00da 0x21942ec8c8504a5 0x2ec46588cf1c82)))) (q (q (q (w 0x18b457c841114f6 0xa2c1a5806d0bf6 0x14bc2c341dd824a 0x1d3c38a864b0442) (w 0x157c5db87b10f5e 0x23440b688cf0796 0x14c43e28887119a 0x13cc76088650bb2)) (q (w 0x1b401581dd159e 0x17d20eec1250696 0xf0c092431b87fe 0x236c68386628687) (w 0xb6c174434b91b2 0x17ec09281dd0686 0x2f9c425412580da 0x2c47b88710592))) (q (q (w 0x1b401588d302e2 0x776092882f114a 0x23c4607855f1341 0x17e447b852d043e) (w 0x20bc46f82b710e2 0x300c0ee8495114a 0xb6e03685fb024a 0x229446f83cf11ed)) (q (w 0x21942ec82d7024a 0x58420642e985b6 0x115c165884b1022 0xba43188871005a) (w 0x125416d886505ae 0x774452802b105e 0x1b42fd81251806 0x20bc09588a485b7))))) (q (q (q (q (w 0x37d2095c02b024a 0xac06782d10372 0x103409141b980da 0x4ac01685dd0372) (w 0x17ec60181dd0966 0x5b446f8f0b114a 0xb6c474806d0056 0x3d22091c125105e)) (q (w 0xb5c75f840d0772 0xc0c785812310ca 0x20bc01688df0bba 0x300c0ee83ef114a) (w 0x23a40b6806d0bf6 0x1ef4015812505b6 0x4ae10c83ae8247 0x1aca0dcc2d706fd))) (q (q (w 0x16bc14f82a1037a 0x2bd407183f90052 0x22fc4698331014e 0x1764091840b114a) (w 0x1b9c36d812502c2 0x1bac34a86e91232 0x23c20eec02b1582 0x2b0437389771782)) (q (w 0xadc4328dbd0056 0x49403682cb1022 0x12ac79d859e85b7 0x33cc50984f1011a) (w 0xe9416d88f70c62 0x10946d58401073e 0x1b9c4bb81dd092a 0xac06783031582)))) (q (q (q (w 0xadc4328dbd0246 0xb2c40882c91096 0x1032046c12500da 0xe942fc41dd805a) (w 0x109424a84011b56 0x23dc0b888d30246 0x494046806d10e2 0x97404e8cf6811b)) (q (w 0x1bac417869504e2 0x23a40b68c4103ba 0x36f401588a5011a 0xb2c40882c91096) (w 0xa82091c12500da 0x176407d84b70b5a 0xba61dd800a85b7 0xd0e092808d11a6))) (q (q (w 0x212c1bfc8ad1e1d 0x20bc452802d060a 0x48c1a188e902da 0xac0368125011a) (w 0x48c52a83030bf6 0x209433b88d080db 0x28a4595853111aa 0x23603684450056)) (q (w 0xad45958531100d 0x1fe2046c08d00da 0x232091c2b50566 0x380c1de408d856e) (w 0x2a2c1458b0a824b 0xe7e63e86e88687 0x4945cd88d511a2 0x14c2092c5d905ae)))))))) (q (q (q (q (q (q (q (w 0xac067806d0686 0xb1c5488840875f 0xebc46a880711a2 0xac0678343024a) (w 0x23443282d700da 0x236036844515b2 0x247c4ff8eab1189 0xc4437687150dd2)) (q (w 0x337c41641258432 0x49447c85cd1462 0xac067806d0686 0x19dc5188816824b) (w 0x58409281ab1092 0xac067806d0686 0x3aa440641258566 0x48c409880f0432))) (q (q (w 0x1b41a182b5024a 0x140a092c02b019e 0x264416743af832e 0x1b422283030392) (w 0xe7c5cd43bb824a 0x205a1dec5d90056 0xc221e1c7f7058e 0xef41e1821f073e)) (q (w 0xe7a1dec5d905ae 0x28a41de43cf8bb2 0x1b9a1dec06d088a 0xb1c4098b9b10be) (w 0x219401583bd109a 0x32421dec3bb024a 0x7167078cf1038a 0x223c2ec82d711de)))) (q (q (q (w 0x25dc36d81610f9a 0x2e6c37586950dce 0x1b24518882d0056 0x215c2a187170e22) (w 0x1ba448f8c8f0bc2 0x223c45d8c811736 0x17641dd83bd11f2 0x1b41a1812510ca)) (q (w 0x236046802b019e 0x49679f8c6f0d0d 0x2360368c190119 0x3bba1ddc43f1355) (w 0xef62fd80bb0bfa 0x6e4344812310c9 0x233441288cb0b62 0x23401585cd077a))) (q (q (w 0x23545d580ba8823 0x1b421984110bf6 0x190428a8a970823 0x23403685fb0606) (w 0x107420889aa883b 0x104421f8a968823 0x23418186410a2a 0x1b220ec06d0bf6)) (q (w 0x104620e84110776 0x219415a8689100d 0xef446588cd0372 0x2ea1dec08d0056) (w 0x10762fd88d51de2 0x146c1de8433152d 0x146c503806d0822 0x10721dec06d0822))))) (q (q (q (q (w 0x104428d83bd140e 0x128441243bd80da 0x10762fd848e8823 0x246405d80a716a1) (w 0x1ba4465880908ce 0x63c33181b91cee 0xadc1658f6710ca 0x33c1de85dd0606)) (q (w 0x1044046841d0056 0x104610c882c8177 0x4941a581b911c9 0x3d9c4328515079a) (w 0xac15b82c9152e 0x2ec21f83bd011a 0x6e443240bb80da 0x10740b882b71196))) (q (q (w 0x9fc77e843f0632 0x146c1de808d1452 0x2ee036802b0176 0x49628a8f2511c9) (w 0x17b412a8d8f1ced 0x20a40928b970b8e 0x1b405d84330bba 0xb2c0c782b710ca)) (q (w 0x23401580cf077a 0x4ac41541258606 0x1812095c817105a 0x1b9c47789770b66) (w 0x4ac5e286630262 0xcac1b18d130956 0x14542f680250802 0x10cc2ee8a971356)))) (q (q (q (w 0x2f5c164806d0176 0xac06782cb031e 0x176416b8303011a 0x4941de82b710ca) (w 0x1b405d84331452 0xcec1c4408d977a 0x37ec66f863e8177 0xac2e682d710ca)) (q (w 0x49604688df07ca 0x22440158ac31625 0x173404688bf0f9e 0x323c25c8dbe8257) (w 0x30fc7308b411586 0x1bc44bb891f192a 0xf942e686e70dd2 0xd2e0f58afc8633))) (q (q (w 0x1c5c64785651b25 0x2b941a5846f0902 0x320c64b8c1709de 0x22fc3e788910632) (w 0xb1c46f83e50b9a 0x380c408868f1096 0x2342fd8c030056 0x193c19b89c48633)) (q (w 0x1c9c5a780bd01a2 0xef63cc879f0e5e 0xef45618c8f1625 0xc2c60b8653176a) (w 0xd440158c83192e 0x22fc3e7889100da 0x23460188df0b9a 0x13f464f43bd8bf6)))))) (q (q (q (q (q (w 0x323c25c82370e1e 0x2d043018ac314e2 0x1bac4bb891f0d72 0xc641de86e70dd2) (w 0x5c42e687cf1122 0x300c0158e0311be 0x18fc43285fb011a 0x2340158e030d1e)) (q (w 0x7ac62f4125824a 0x8de1f282a30382 0x11c36b848117d5 0x4141288b9f0142) (w 0x1a743a2877b046e 0x305c25c85bb09de 0x19843938b410616 0x85c36d89770de2))) (q (q (w 0x81c3cc87a50f3e 0x212c16b89ff0572 0x96415a82c710ca 0x20bc1388dfb1022) (w 0x22fc3e78891024a 0xac26c81710b9a 0x23460188df07ca 0x11e04688fd0bf6)) (q (w 0xd1c06c81a90a1d 0x3c5c08d86fd0d66 0x19843558c830622 0x1e643d289350de2) (w 0x5844ab80a70906 0xd440158cdf0c7e 0x173445f87cf00da 0x20ba050c5b3011a)))) (q (q (q (w 0x23c40508105990e 0xb4416b82d910ca 0x286205808d11a6 0x12f417c845b0545) (w 0x25dc55f8b410aca 0x16cc2e686db126a 0x1f3c45f84ef0e8a 0x4960368351011a)) (q (w 0x4943cc8c8f0255 0x320c64b8309182e 0x11bc48941258056 0x324c5618b6f191e) (w 0x1ba44eb891f187e 0x1a3c31f8865024a 0x173445f87cf1122 0x16cc70184d9011a))) (q (q (w 0xf9c1a541258056 0xc2c06f85bb08de 0xae410387a50de2 0x1f3c448802b13fe) (w 0x37e2e6808d117e 0x9c406f8e451095 0x16cc092882f0a32 0x234c0b888f711e2)) (q (w 0x284036840b011a 0x23446988fd008e 0x11c04682e8808f 0x2dfa023c08d11a6) (w 0xc34050c8f70406 0x146472240df9a32 0xad4096412591ee 0x58440880b5092e))))) (q (q (q (q (w 0x1b44188804302a6 0x284188412b8422 0x204447881610232 0x4ac41782711322) (w 0x173401582d710ca 0x1bc4023806d0872 0x23447e89ff0f4a 0x4664c888108143)) (q (w 0xac050830b02c2 0x1bc403680470872 0x23447e89ff0f4a 0xb5c12388648143) (w 0x165c1bb412b85a2 0x79c01d8a131ce2 0x119c2968eb9047a 0x23dc5b78a7107ba))) (q (q (w 0x20bc3748677123e 0x1c6452a81130616 0x33c18182b30c7e 0x23f403684390056) (w 0x234050884b0256 0x714478403b808e 0x121438883810d8e 0x1a545b78857191e)) (q (w 0x1bac36d8977123e 0x5845cd86e70dd2 0x22fc3e788910056 0x4ac01d88650b9a) (w 0x23447e80a11096 0x11c03684390232 0xf3c09241a9811a 0x9c416388111736)))) (q (q (q (w 0x21940d4882f14aa 0x23f4036802b0076 0xee04680a11096 0x17342d88d77105d) (w 0xac47e803b11d2 0x1bc413880df011a 0x27fc2d887a5105e 0x23a40b685cd00da)) (q (w 0x23447e802b0076 0x284095884a8143 0x3c042ff40df811a 0xec474804701be) (w 0x234050884b11fa 0x28643882e88077 0x234c0b888f71b7a 0x23c206fc03b011a))) (q (q (w 0x11c419b8dbf0aca 0x2d8c4e280bd072a 0x237c601860307ca 0x1f3c2fd842d0182) (w 0x24644bb80a7117e 0x23a467d800a824b 0x246434a80dd024a 0xc2c37386e90dd6)) (q (w 0x1b40158161014e 0x2340b888f70076 0x204416580a08017 0x23dc01d80df0016) (w 0x2e04688d302e2 0x6f429a85670d01 0x3b1c05e8bef1b7e 0xe5422e8af51886))))))) (q (q (q (q (q (q (w 0x1bac48c869507f2 0x84418386e70dd2 0x23445f87cf1122 0xac053816107ca) (w 0x20bc1388caa8143 0x219442588110142 0x21c415b82c90596 0x23dc01d802b0182)) (q (w 0x17c2050c08d02e2 0x18c427884c314f2 0xf7405088df107e 0x5c447b800b01be) (w 0x1b4046803b11a6 0x2e04688d305d2 0x18c453c85ef14fd 0xb5c6de85128143))) (q (q (w 0x30601d808d05a2 0x23c206fc2b70bf1 0x1b9c4bb808d1812 0xac0b080c1061e) (w 0x20bc6708130824b 0x2192095c2b714aa 0x10e424a812b024a 0x304036803b0016)) (q (w 0x157c4784125811a 0xb242fc852d0b06 0x1bb438a81251096 0x12540158161061e) (w 0x234060803b0016 0x87c10c85248183 0xec04680c1024b 0x4ae01b882e8183)))) (q (q (q (w 0x95415b830104c5 0x33401d85fb0606 0x514032802b019e 0x26cc50984f10142) (w 0x18c41ee88711222 0x10e406088f7039e 0x1b40678303092a 0x44c046803b0016)) (q (w 0xb2470040a18056 0x165447840c19096 0xac60886ed0e2a 0x30404688e911ee) (w 0x2342fd83030c86 0x1802060c03b0016 0x14b42ea81d70a52 0x119c38d80df0df2))) (q (q (w 0x369c1c784e507aa 0x1b343a7804509ce 0x1ba437789770d4e 0x8440cb83110dce) (w 0x219415b8a55105e 0x237c60184b31d7e 0x1b41a885fb084e 0x2c04688bf1122)) (q (w 0x15dc01581610076 0x100419d8e72808b 0x43458e88ad0263 0x1814255841f0196) (w 0x25dc46f88f10b66 0x219437385d90372 0xac6de82b70616 0x23a401d800b00da))))) (q (q (q (q (w 0xcac28141a9811a 0x17e42968401038b 0xc4437489d7115a 0x29544178211032e) (w 0xec00580450352 0x23a401581610226 0xdfa022c0c1011a 0xc0c022884b0592)) (q (w 0x23401d800b0bf6 0x10e408c80458142 0x286036808d0016 0x1352060c2cb0075) (w 0x29e455c810b084e 0xaf408480df0c86 0x109c51340df816a 0x37c43281b911be))) (q (q (w 0x1b401585fb0606 0x177400583ef0772 0x28406088e90076 0x2e04680451022) (w 0x2ab2015c211105d 0xad4404404584e6 0x152c1c4406d90ba 0x2860cb8504811b)) (q (w 0x24a060c46f1911 0x173446140df806e 0x17444334109942e 0x46624087928217) (w 0x6a61688123054d 0x31c42e783970ca1 0x24642f185e916a6 0x195a0dcc91f0216)))) (q (q (q (w 0xe544cc41cf8c46 0x1d2466040818102 0x48c5de41e793ee 0x38c03c867a846f) (w 0x1b8c0dc86931872 0x6e624180a705c6 0x8f634c85ab0e49 0x1e4002839d1a01)) (q (w 0x198435580e3023e 0x255c2f48b050e5a 0x8f400c8483014e 0x141cc8d00848f) (w 0x38c08f83fd00f2 0x1e7c33086ab0e4e 0x120c05382470f4a 0x255a00cc23d0032))) (q (q (w 0x1ba448c891f160a 0x29c00c82478622 0x3a5432b40198906 0x293c42788451086) (w 0x120c353811b01f2 0x6600c81a884c7 0x24644fb8b6304c5 0xae624180a70016)) (q (w 0x1ba400c81f10621 0x6616881a90572 0x209a0d4c2b5054d 0x204215cc8df12ba) (w 0xad440a880f12ba 0x17a20e9c29703a6 0x74c75842bd8a92 0x84410c82d78016)))))) (q (q (q (q (q (w 0x3a3c74842d98032 0x335c016880085c7 0x203c40588110686 0xad475842e9819e) (w 0xc44375869505d2 0x262174c2d705b2 0x292c5cf8c710caa 0x30e476382e908ee)) (q (w 0x1bac34a891905ae 0xc44374891f0216 0x204204cc01905b2 0x1b440a880b039e) (w 0x237a036c297056a 0xa9a16bc8e9170a 0x1b6168800b00da 0x2e430984ab14d5))) (q (q (w 0x202c4088b270c46 0x1b475882b5102a 0x2642a08a4b1d26 0x1b9c374872f123e) (w 0xb4400582d90622 0x4e40dc40198032 0xa5c00581f1047a 0x120c05382470032)) (q (w 0x1c7c35040198032 0x75c007804c80db 0xe641fa400f83b2 0x65c0eb40998902) (w 0x204209cc7a50da6 0xb4475882b51a7e 0xaf200cc01902c2 0x1f1c4cc41b98902)))) (q (q (q (w 0x118c0a541f19112 0x26c2123c2af0297 0x16946a542af832e 0x200c05384831bf2) (w 0x73c45783e50352 0x2c46383b50766 0x200c05381e6857b 0xaf4459816d0352)) (q (w 0xb4400c83b5117e 0x126c02981108033 0x15c4460806f1ce6 0x102c4bc82d68223) (w 0xaf669b882e8353 0x174c0e081eb0101 0x76404c800e8103 0x5a42dd866f0102))) (q (q (w 0x1e7c39387a50da6 0x15ca007c5d30bc2 0x3392040c2711c3a 0xb8c2ab85410432) (w 0x212c26c840b05ae 0x84409580928133 0x8bc06f412b8406 0x37c66f882e81bf)) (q (w 0x126c02984fb08a2 0x2304739806f07b2 0x18445c785710996 0x136474788f70c26) (w 0x1784007898c80a7 0xf9402985410432 0x33c425809911be 0x22442e9800b07de))))) (q (q (q (q (w 0x3e08988bf0f9e 0x3a9c2f089810351 0x4141718627043e 0x1774005840b0cae) (w 0x132c088405389b2 0x23dc3098611171e 0x3a9a04cc4d91d1e 0x2da206fc5770bba)) (q (w 0x2bc406b80950152 0x1bc4188879f0e4e 0x37c10f85e10f4a 0x14c46f8099057a) (w 0x33c26c800f058e 0x224443285d30016 0x24b2007c8bf0f9e 0x321c417879b1d8e))) (q (q (w 0x1bc43308727173e 0x11dc2f187a50f3e 0x174c00788e902da 0x22fc3e7889110ca) (w 0x259c040882e801f 0x136417182d70aee 0x130403a876c80a7 0x14c47481e709d2)) (q (w 0x47c08d8b6301fe 0x1bc435587270e9e 0x120c3d2879f0f46 0x20440b080a7193a) (w 0x2c3e788bf001e 0x10644d5400f90ca 0x3a029cb270c26 0xb5416982d11a7e)))) (q (q (q (w 0x332007c01910ca 0x66265826d019e 0x2c040cd3f11fd 0x35e54288e2812b) (w 0x3e168800f0129 0x184c30884cb1b89 0x1e1445740958c4e 0x126c49f40df8766)) (q (w 0x9d468141059182 0x13dc2b888c08223 0x153c42541a98c2a 0x76610182110b3e) (w 0x207c5aa8a851055 0x1d7a0f3c275104e 0x7ae66881971cd6 0x6a61ec849b0351))) (q (q (w 0x22a447a8af901ad 0x33c1a1856b0c6e 0x145c2d140d784ea 0xe2c4cc422f845e) (w 0x22443e788bf1ce6 0x7c645781f085af 0x25b216cc0b91d59 0x3872171cab11a82)) (q (w 0xed406f42e984fe 0xbe6002866481bf 0x48c10c854119d9 0x2e46dc823d0552) (w 0x8f6067827f04ce 0x3b12154c53919d9 0x217415b8e97124e 0x39fc32b88e111ba))))))))) (q (q (q (q (q (q (q (q (w 0x133403384a68603 0x3a5c5b58388861f 0x217430d82b71d8a 0x3a5c187431991c2) (w 0x186c15b86130bea 0xc3c00788fc861f 0x14a187c2d107de 0xc64432830f0c42)) (q (w 0x46a187c00f05a2 0x3b3c431431988f2 0x3c180830f11f2 0x3b3c470430185a2) (w 0x195c30e88fc861f 0x3c168830f039e 0x1ec07c8766839f 0x6ac15a82191026))) (q (q (w 0x3c16888eb054e 0x219418081cf03ca 0xb4469f88fc80f7 0x126c475400f801e) (w 0x186402940f99026 0x1a4c353892e8357 0x29c13680b915ea 0xb2423388111096)) (q (w 0x29e42f985f10596 0x133c3098071099a 0x1f3c47b816d0c36 0x6ac47488bf1122) (w 0x2bd440841cf9486 0xab413880b914a2 0x119c51a881083cb 0x184c25584e512f6)))) (q (q (q (w 0xc060cb81ac855b 0x9b405c891501b9 0x1bac34a816d0596 0x290c47481251932) (w 0x57c359430f8356 0x29c23c8af50236 0x794417830f1022 0x1ba437586a70d2a)) (q (w 0x23a445f8c9902da 0x290c0e781ab024a 0x3b145c3838882bf 0x57a0bfc61b02fe) (w 0x3c03d82d105a6 0x57e165817e80f7 0x237a0bfc54b17a9 0x1ee168807b1a7e))) (q (q (w 0x184c2558bf917a5 0x5840538bd28357 0x184c6e888110956 0x102c30d8d3f02be) (w 0x34fc47b415f87ca 0xb4413680b902be 0x2bd463a831882bf 0x28d20e7c16d014e)) (q (w 0x1e042c241e59d96 0x32644c482ac861f 0x7960f2881102c2 0x132c156c0cd04d9) (w 0x49430981e511d2 0x33c168840b1a7e 0x298440841e582be 0x1a5458b8af501ba))))) (q (q (q (q (w 0x23a40b68c990dd6 0x34fc09281e50c3a 0x28d20afc2d102be 0xe220f2c2cb1e46) (w 0xba42b9433b9d2e 0x34ac28d844c85d3 0x3a1a5c27f16ba 0x29ca007c07b02be)) (q (w 0x119203dc3d10952 0x945328121099a 0x13a2090c0670bf2 0x15442f8415f87a2) (w 0x1cc359437f8932 0x1aac57a811b023e 0x38c05381610cc2 0x202039c0a70cc2))) (q (q (w 0x3e005800f05a2 0x20647e89f711d1 0x56408c810b19d1 0x13d208cc30b0612) (w 0xe21c0cc4908a2 0xe6460893f020a 0xc24374891f1d39 0x2192082c8f7043e)) (q (w 0x23a44a385d316f6 0x15dc04c438f801e 0x41600781048133 0x76618481d91ce5) (w 0x14b423380850b3d 0x1ba448f85e10bc6 0xf8c262860d03b2 0xbf44aa88c10072)))) (q (q (q (w 0x174c4de809905fe 0x174c082862710ca 0x2c1c78b7b10ca 0x21640889bd001e) (w 0x23f204cc4c71c51 0x253c2f04085810a 0xe63138038820b 0x23dc10c85411525)) (q (w 0x237c2638b8b0072 0x9c470e8e311022 0xb1c42580cf105e 0x21942e9894711d2) (w 0x7660078811056a 0x30c0a9893f099d 0x23dc7478b8d114a 0x178c38b854108ce))) (q (q (w 0x42c6c681b90bc2 0x1ba4375891f0d2a 0x2c46f84c714ae 0x23a43e78891117e) (w 0x30e00785d3128e 0x764061840b0031 0x251c47482c71096 0x204415a88650ba6)) (q (w 0x6a47394019801e 0x23a43138b8f0032 0xad443285d3128e 0x179a00cc00f1022) (w 0x247c34a8ec717fa 0xc1c37486eb0d9a 0x30e10885d3001e 0xb5c01783370181)))))) (q (q (q (q (q (w 0x1c9c0e081bd03b6 0x1e943cf81390da6 0x65c2a287cf117e 0x65479886ce8183) (w 0x16ec4cc866f0382 0x4e60ac85450422 0x94428383370c99 0x1b6c3ac829f0546)) (q (w 0x6f40eb86cb0d9e 0x3042f3846f0272 0x15140cb80c302b2 0x1f3c44888bf0716) (w 0x3c2e980710422 0x255401c84c50712 0x251c474801905fa 0x212c0ec800f0ba6))) (q (q (w 0x204415a8865058e 0x150468b8a568033 0x174c0ec801911ee 0xad416388651096) (w 0x21447e800f1022 0xe651988268033 0x27462389f703c5 0x3c01c8f5f0222)) (q (w 0x28c4774889c8073 0x44415c882711ba 0xc244a282f2810b 0x239c060c2190a82) (w 0x31fc414895d0187 0x21942e98947010a 0xe60078039056a 0x25744c1851503cd)))) (q (q (q (w 0x2d6c542408584ea 0x102c13a88a311de 0x20ec5988a848273 0x4e40608195908e) (w 0x1114163840b04ea 0x3c04286231356 0x4e601c840b177a 0x21409c80c318fd)) (q (w 0xad443285d3128e 0x3c01c840b177a 0x3b9c56240398032 0x4444058bd708ee) (w 0xa2c00788091e3e 0x2002042c95d101e 0x16dc1458a31150a 0xbec11e40c3901a))) (q (q (w 0x11dc4a385d3000e 0x102c061880b17ae 0x1fdc4ae880f010a 0xe600c800f0072) (w 0x174c52b85451a2d 0x30e5ca835a810b 0x1d7a09cc2b516f5 0x210c0d4ccd117d2)) (q (w 0x227401682751976 0x6520dcc9ab088a 0x119c27b419584ea 0x12ac06883c116c6) (w 0xd144b6841506ba 0x7660a983e50b6e 0x1d7c1988545075d 0x30c20f1c02d17d2))))) (q (q (q (q (w 0x67c4a986bf18ae 0x33440f587550ebe 0x220c44b87c11142 0xf942e981e31702) (w 0x365437441e38422 0x8440f1830703cf 0x111413a8cbb032a 0x219400781b91356)) (q (w 0x65608886230272 0x332a029c2fb00a5 0x251c44f802d0352 0x113402988650ba6) (w 0x18844c189ab0a2a 0x9d400783ef019e 0x251c042884480a7 0x4e443285d31976))) (q (q (w 0x25ca042c195001e 0x111440482751796 0x21408886231356 0x15040918f5e832b) (w 0x27dc676809d0247 0x174c374821f000e 0x11dc4a3830b101e 0x6544058bd700a6)) (q (w 0x640078039010a 0x2c0c4a683088073 0x28c445380538a7a 0x257447c8219001e) (w 0x9d4580884d1062 0x21601c88130032 0x1c546f68777114d 0x2144758c110dda)))) (q (q (q (w 0x33c418895d11f2 0x6413a8b01109a 0x37ba042c0391026 0x26ac22288a7005a) (w 0x65613a800f0c46 0xc1a0d4c5151305 0x3c108816d0dca 0xb445381a911f2)) (q (w 0xc1c375869519ae 0x8440ca88eb02da 0x9d4580884d010a 0x3c00c80391026) (w 0xd7419683d68033 0x2834136403986b6 0x24a042c2fb0c26 0x67c01c40418082))) (q (q (w 0x65635b8703035e 0x105425f80d1175d 0x1c043a2872f12da 0xd141f2803909de) (w 0x1c240ec40398b6e 0x6bc35a86bd0e5e 0x65448c8039033e 0xb426c800b02b2)) (q (w 0x2ce406f4039868a 0xb41a280390762 0x30bc206821102d2 0x20244068bcb177a) (w 0x1fdc400802d0222 0x33c2bb895d0686 0x187451b87b7001e 0x30bc74c88b88073))))))) (q (q (q (q (q (q (w 0x86402940df8c3a 0x37c56c84451002 0x28dc4088039101e 0xe600c800f0c3a) (w 0x3740908c3d11bd 0x115412f809d00aa 0x17e429685830712 0x224416585dd019e)) (q (w 0x3b2c16681a30f9e 0x3d4403d87831096 0x1a5438a874f1d8e 0x1bac37686ef13ae) (w 0x5b4092830b0dd2 0x186c47488f7137a 0x3c1f781e50c32 0x14e00c82cb0072))) (q (q (w 0xb42068c2f1741 0x24743fb81a91002 0x3c7a03dc95d04ea 0x293206fc28b0eee) (w 0x17d474b84a708be 0xd2c20580de8243 0x38d427240df9016 0x30bc06f802508ce)) (q (w 0x1c543a78121056e 0x203c18586ed0dde 0x642ee83ef00f6 0x204418180cf031e) (w 0x1864007880b17ae 0x6401c80531022 0x9623a8f528033 0x107a01ccd1f0615)))) (q (q (q (w 0xe0c0e140539376 0x24641fb8b9f07ce 0x1a5414f815515ea 0x1ba437586db0d4e) (w 0x120c053800f0dce 0xd9c1a6407b8ba6 0x131c48b40df8846 0x47c1ce85e68243)) (q (w 0x1ba403d86a7123e 0x174c24180a702c2 0x37c1308c1a80f7 0x44c1f780cf0b46) (w 0x7b414f41258406 0x1e643d286db00e6 0xc1c092852d0bce 0x1f3c0b0800f00f6))) (q (q (w 0x102c2418891117e 0x23f443285d300e2 0x2e4029842280f7 0x6403d85af0e4a) (w 0x195c17d84c711fa 0x1c92029c4cf07c6 0x23f446f83e505b2 0x1ee47b80530032)) (q (w 0x174c57f81d51245 0x1f3c1c5807b10ca 0xc1c03c83e51122 0x38c002800f0de2) (w 0x1cb4355811f0cc2 0x120c05388df16c6 0x14c00c816111fa 0xbec76a407b91ee))))) (q (q (q (q (w 0x7541ce8922824b 0x49443285d315fe 0xf9444887cf00f6 0x3c378830700f2) (w 0x47c33080e3000a 0x237c5b1872d0d56 0x120c05388f700a6 0x14e00c816111fa)) (q (w 0xbfc5ed84890241 0x1e60bf81251486 0x13c42288a0f06e1 0x25542c5858d010e) (w 0x2e3c2f883810c1e 0xfbc0678489098a 0x14c5ed8079069e 0x14e00c811311ee))) (q (q (w 0x290a03cc9550129 0xbec748407b8132 0x174c48c886516c6 0x120c18580390dd2) (w 0x29c0b0800f11fa 0x21c2bb807a810f 0x6aa03dc01900a6 0x374400c80a702c2)) (q (w 0x25603d88df07ca 0x1e0c071833718d5 0x24644eb8695138a 0x2f4c37486eb017a) (w 0x15e410c84ab060e 0xdfc2b9884b0c1e 0x15dc0538161001e 0x1f3c00c8053010e)))) (q (q (q (w 0xf946e888f11122 0x1c417e807b11be 0x39ca03dc09512aa 0x15dc03d8e37098a) (w 0x14e04a82fd00a6 0x3c04086e91881 0x64a03dc8e9014e 0x13342328613054a)) (q (w 0x21e2fa85f114f2 0xb24643802b1095 0x129c2f98b7d0c1a 0x44c1f784cd14f2) (w 0x64029807b11ee 0x14ac4cc402b8406 0x212c10381d5039a 0x2c1407f80958592))) (q (q (w 0x246418c811f02aa 0x38c3498aa10d4e 0xe841d58093003e 0x1f3c05381610716) (w 0x1c423c8891117e 0xd942d140998406 0x107c21180df08a6 0xff41cc809481bf)) (q (w 0x1a9c48c811f160a 0x73c3498aa101f6 0x115406f80b915ea 0xfbc2f980991ce6) (w 0x33c0c780a702c2 0x224445f87cf0606 0x133c03888e908f2 0x155c1018113010e)))))) (q (q (q (q (q (w 0x184c17d88650c1e 0x25600c805300f6 0x393445280590255 0x212c10380730e5a) (w 0x2542a6854b0b1a 0x63c0b0802b0c1e 0x11e445f8303019e 0x21c267840b11d2)) (q (w 0x44c029807b11ee 0x44170402b8032 0xff457a8133012e 0x246434a8319023e) (w 0xc1c37486eb0d4e 0x584007840b0056 0x11e444887cf014e 0x4600c805311d2))) (q (q (w 0x47c58180bf05f1 0x1aac4908af501c6 0x85c39687290cc2 0x212c5b18211040e) (w 0x5842f8852d0a9a 0x23a423c88bf014e 0xae00c805300f6 0xb2442582110579)) (q (w 0x14c03d80cf0be6 0x229202cc0110032 0x1ca41ba89211606 0x8445b18955105e) (w 0x153453c884b170e 0x29c01580590a5a 0x6403d88e908f2 0xfbc067844f11ee)))) (q (q (q (w 0x441a788df00a6 0xc1c6e686e88057 0x3c00888df0056 0x23a423c80a702c2) (w 0x25ea008c01900a6 0xc2c377874f1c6a 0x3c47480110aee 0x4600c805302c2)) (q (w 0xae30d86270101 0x21942a082fb04c5 0x120c64e85e916c6 0x2c26c861d11fa) (w 0xac47b891f1232 0x3c0b0830b0dd2 0x9c41344053814e 0x7244914059905e))) (q (q (w 0x255443280930492 0x1640d1826d05f6 0x7c44887cf0606 0x1a9c08f80050086) (w 0x13a41e0830b0dd2 0x11f423c816b0172 0x63c4748af501c6 0x1a543a788f700a6)) (q (w 0x1ba437586ef0056 0x3c18180cf0616 0x4405381610226 0x27c437440118032) (w 0xae241830b0072 0x32bc69f82ff0199 0x440888039819e 0xc1c4a68b0280a7))))) (q (q (q (q (w 0x29c6d940598a7a 0x2114164833a80e7 0x1ec10c805880f7 0xc2a02cc89f11ce) (w 0x3414473407b9316 0x3cda040c89f1052 0xcc442283fd0906 0x29c44f88290422)) (q (w 0x183c2c78040812b 0x11e408f8043099e 0x1bac1838203012a 0x1a4c34a86a71232) (w 0x32bc05c841915ea 0x3c4d5891d04ea 0x33c0c780a702c2 0x254418180190226))) (q (q (w 0x14c00886211ade 0x293426680588083 0x1bfc01588eb159a 0x640538161001e) (w 0x4413a80410016 0x120c154402b80a6 0x10cc54b8d2b0f52 0x239c01580811d46)) (q (w 0x104029801902c2 0x2ada015c01104ea 0xac65780b9185a 0x640538161001e) (w 0x4600880390022 0x1d64378879f0231 0x35a00cc00f0ebe 0x1a7a015c0110016)))) (q (q (q (w 0x274053886903a6 0x1ba44a389f70ba6 0x9fc795830b1202 0x5b42bb800f0346) (w 0x4447f802b11da 0x32ec42740398016 0xb45ef840d102a 0x5b40078d6f1152)) (q (w 0x2c008802b11da 0x1a540168cd68083 0xc2c59686eb1152 0xc0c13a80410c56) (w 0xac476816d001e 0xe4419800b0022 0xe6005801111fe 0x24744d585150899))) (q (q (w 0x21a415a8f5e8083 0x2f1c2e9809d102a 0x1ba44a3891913ee 0x104315830b1202) (w 0x5b400783ef019e 0x238c1f2802b11da 0x23fc01c80110016 0x36d2015c0110016)) (q (w 0xe60d18af31606 0x174c241823710d1 0x14e43c1869b0bd2 0x20cc62886e9123e) (w 0x2a5c56680190072 0x231c3e9800f19f2 0x136401588fb112a 0x4400588ff085e)))))))) (q (q (q (q (w 0x28c411588a88073 0x225446387d30032 0x2c47f802b11f6 0x38b447a40198022) (w 0x28dc4dc88151152 0xa2c00c8901159a 0x136401588fb11fe 0x44005803911c6)) (q (w 0x2ef429c82f28033 0x246448f8073102a 0x23fc0078c510dd2 0x64419803911c6) (w 0x44005802b11f6 0x341460c88a88073 0x24045668a37102a 0x23fc00c88330072))) (q (q (w 0x2c26c802b11f6 0x2bcc49c40198022 0x177423b86410bd2 0x2c00888ed0606) (w 0x6fc2ae86848073 0x19bc37c804f0a6a 0x1401886650cce 0x2b445628b0508b6)) (q (w 0x47c4bd80e31786 0x231c05384790632 0x1b9c0058011112a 0x1a5437489190d4e) (w 0x1bbc3a78f510dd6 0x160b6800f0616 0x24040028b211029 0x247c47f81a30072)))) (w 0x23ec007830b0dd2 0x64476816d0056 0x2c00b0022 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,19948899517284195091136516),(2,92914437333017),(3,16711630906),(5,1040449),(6,9887797121270665052173),(7,46733606772761),(8,140193437327385),(12,123700762910745),(14,196820501061639),(18,1531277205324800020),(21,132496855932953),(23,1582216129874555527191914881269764),(26,9482599341920093413526),(29,16912474177),(31,534850550051423522048869318800),(32,77380440019375644399534232),(34,14429962393),(35,138552693219393),(36,3800421139085892304916),(40,66497856833787026402869393),(42,12550774941),(48,13540261456164526620678),(51,16980353181),(53,128104446951526),(54,2760987),(55,11678236816),(57,12544348967910376710169),(59,237708063293524588113074257929),(60,140203907621008),(61,3579091739246523301920),(62,572025878663061589),(66,103372603458537250964037714),(67,633902378470284659868776980636),(68,1044945077062148248),(70,139104396091610),(77,130869245464505973024653331),(80,195717633515561),(86,139104932995245),(93,119861063262405),(96,616551267101936819353258803245),(97,22065479058399670300753928),(116,6789194545579070529687),(120,11843318642214821011497),(121,1144037463540572278),(123,3579091732100234346504),(124,9298154421375527026716),(129,29319919527918515348176964),(130,4612235516959917588512),(132,1720513604644421711),(133,208915598630997),(135,119859385426076),(136,140204444491991),(138,102761830983068565259853837),(145,75262532019895705409527836),(147,15033925728),(148,14295572637),(152,9150575972339223797961),(156,17114292381),(160,117658549944471),(161,124828379808510974121099337),(164,3394583760616230035526),(165,14966554779),(168,16711884999),(170,85837127659277656353087508),(175,12987016787981905428497),(184,69826572361793),(185,77380661164111953577509021),(190,65289853441461269392728214),(194,106114550341785),(199,1008911880453062808),(200,9187564017383965442184),(206,15237839337042702377063),(208,161631296618535),(211,103669742927473342948098089),(212,1148554810352017592),(221,139103053717532),(226,195726291075108),(232,9445881516150320857160),(238,22065294563944483340419097),(243,176480005234729),(244,12987070831177568092189),(247,136353737318444),(248,529870376669163829950157144080),(255,1153061705292939448),(263,14832803997),(265,90673421170501635002310673),(272,111225861386506744732852297),(274,2271823009066154195719340926566406),(275,828757450534666376),(276,106114751766686),(277,1603350194404630601),(279,77380440019382241066295454),(281,797230050293841964),(287,9408960980014576574633),(291,122608298713244),(292,1080969475564863656),(293,72544109330920246917562537),(294,1080969475564830879),(295,38387305919409498479984711),(297,9445854478606080540756),(309,104465953972377),(340,4612194975767178117152),(342,117660496150680),(343,4611992289593348399116),(349,218256145448999),(365,945881095376780156388046528541),(369,3800452665383601119252),(371,106115691405456),(372,1148554810285220009),(373,140200686092475),(377,14020646996240860422252),(378,140200686117008),(379,195721458982980),(384,1333091881000968230),(386,292758717542432776),(391,15495773989154304163888),(396,85837312243812533516058644),(397,9445872495756322504853),(403,1612353545167495235),(404,32039744327098153717252100),(412,11953868503918762827780),(419,179226167279687),(420,3578997151557035933713),(421,631425893781122038179713851544),(422,1638599),(423,1753287),(427,12654975394655268053024),(436,15637995657),(441,9187383881097264046233),(451,118209849270335),(452,1786060),(461,1441187617638162449),(463,176480005865585),(465,7969952807729568678041),(477,140754200207561),(479,37783433377468488107073609),(481,851272691502874652),(483,1531274456545771597),(489,12396644407632368042000),(490,12396716465226405969936),(491,2271867584580155762065474714730502),(493,9445818464105129156753),(496,72543445284146994075148316),(504,2535603287145631859248677446295558),(505,55615273684231053514563669),(520,8855193795855399624744),(544,119310501748820),(556,2150175607069896720337866078683142),(560,121510733250747),(564,279803768465896887926399565853),(581,136900808876189),(594,12618144956902162473030),(605,140754200223957),(608,12913288357382577635358),(616,1008928926708973726),(617,1144037465621479582),(619,1144036915530088606),(622,1148554808472903833),(624,2039829),(631,15089787958356128956422),(646,13208400242012120932399),(669,195720653742157),(671,76775977033002188277350598),(692,140754468642973),(694,13503584177088541573166),(695,14462814868371346866222),(697,16108085422),(698,17047609518),(700,4169428079254438486036),(701,38388006967742994066366513),(702,29319919527918515347783700),(703,195721459277860),(712,1148550411768570033),(713,4169459615996702228553),(717,16711852189),(718,1711436586065731629),(720,136903493378205),(728,37783433305396047843237913),(741,9445854489603344892057),(754,2329605747565473735624486010010651455923950755715811016710),(757,11611119769),(763,1153060608935428268),(772,1477220814650114065),(788,140203907358895),(802,25390246441303524050518020),(803,402910274813403923555219794054312712437766),(804,1769950938648330244),(805,12987016787982039982112),(807,1787965337157812228),(809,14610172612439680614406),(812,27985281060),(814,3481897),(815,3514709),(816,3547417),(817,1441205211435089945),(818,193140408490553001469529890820),(820,9445872497405791477960),(821,23576857594766550171230217),(823,3219725),(824,9924726655810712150020),(825,3350797),(826,14351918195407746891782),(828,126033542186047456325828627),(831,14295720093),(833,15680281962288046235690),(838,16711860376),(842,3449113),(843,292182262238227008540933431366),(845,208915598884977),(849,3350811),(851,3416349),(852,9187455939787927240776),(853,3547421),(854,136904298897601),(855,55615273738284695477387367),(856,3252519),(860,3449129),(861,140754200109209),(863,3547433),(864,3186987),(865,124829560836994051875938407),(870,3416365),(873,3547437),(874,14647093138680357363716),(876,3481929),(877,3383611),(878,1153058408905506968),(879,12987079838376621940768),(880,16711860249),(888,3547457),(889,136351992455212),(891,3252549),(892,14499618272979467206722),(893,487303126865523005687146563822530865446916),(894,3252551),(895,1121514518205628585),(898,3449161),(899,900814489178906668),(900,3514697),(902,14352044320389790793794),(904,14610298737421724516418),(905,10920688689159931633669),(906,3481969),(907,15053020595190753755202),(915,3449173),(917,4612172453921891262489),(919,3383639),(921,14362681369),(922,1144015470690549844),(923,3514711),(925,119697676230353639839383581),(929,1080956277935153192),(935,3514721),(936,130306423758996),(939,23891640387),(940,3449189),(941,3121509),(944,117110539223197),(945,1616842849465811012),(947,17114292378),(951,37783433377468487972831305),(952,85838345315541998721253396),(953,1333091881000968200),(955,13577312598339336282157),(961,195720653414441),(962,12618104422856248696902),(965,36876037919385275385397268),(966,1121528261026644032),(967,1337631218984419376),(968,13577312604387119833129),(970,195720317870121),(971,140754601893951),(974,99136086609449551411879961),(980,76171514163677233965932569),(989,124825944770734302247403593),(993,103367511472574634396368969),(1036,963840147433627727),(1041,76473745415943099095777308),(1074,1523770),(1090,105561640067136),(1100,563017031214809168),(1110,139104865722581),(1112,58491711424080401778975830913793073172),(1114,12953518138),(1118,128453054356550356233445418),(1122,1657386792661819437),(1124,195721459277892),(1153,38387896287284599861264432),(1154,4612222000113721409565),(1155,140204444491929),(1156,139104395952321),(1157,132504104607902),(1158,208915598770235),(1159,990910679572783257),(1161,262470492037476332790507159556),(1163,8191345281054069211292),(1164,3416405),(1165,2292174757820739162940200003551238),(1166,17181909224),(1167,3416445),(1168,3481957),(1169,3166831054731380136533392319818619277612728324),(1170,3166903197251826208489209282301500629522104324),(1172,227806659927735577603628859412),(1173,1153058409979248809),(1175,3166831055063687135480226230583240020671463430),(1176,1253524),(1177,828759099802067089),(1178,3383655),(1180,140754200363177),(1181,14295695513),(1182,1745049),(1184,1153058408100200601),(1185,140754200207513),(1186,3121473),(1188,12349317273),(1189,14295728285),(1192,140754200436905),(1193,1860053724232826930),(1194,17114325136),(1196,3121467),(1197,22064667280065436634521622),(1198,140204444623017),(1200,3449175),(1202,1581229),(1203,11806425149668885504025),(1204,12987079838376689066016),(1205,1715936336597016614),(1206,12618036868861838139465),(1207,1507391),(1210,119860459012136),(1211,3383679),(1213,12986944728738130567197),(1215,486432745120645188),(1217,1148554810352271544),(1218,4612235510914550038560),(1219,1121523864859771033),(1224,123709555384477),(1226,14362804376),(1227,2039956),(1228,2150158270771006118235229424582662),(1229,2072769),(1230,61146779985817524696903957444972232710),(1231,1153058408100200600),(1233,16979959977),(1234,1153058408234655928),(1235,3137889),(1236,55614941597792933570486292),(1237,17181909208),(1238,119310501748822),(1239,1157541660923265108),(1240,4611992289593348358156),(1242,954858789118541908),(1243,101716168220736),(1247,12953518253),(1248,12953575568),(1249,1153054008711544992),(1251,7969957320676856627281),(1252,136904768561305),(1253,1139547611097170093),(1254,563017031214563376),(1255,1121506820483260569),(1256,136902687924377),(1257,16980123832),(1258,12617851033),(1259,3416421),(1260,3023205),(1261,4169401056556357099561),(1262,106114751733918),(1263,1148554807130562720),(1264,106114617516182),(1265,9445881489759491457184),(1266,2924885),(1267,9445881520547897548984),(1268,4612235510914080219156),(1269,1139547609419489464),(1270,9335174014715190247577),(1271,9187564017384233967752),(1273,1607853794636169308),(1274,140200686059670),(1275,1878069770600488980),(1276,12349350047),(1277,208915598639163),(1278,208915598368813),(1279,208915733127213),(1280,127554691473544),(1281,14295572633),(1282,136904768684201),(1284,16980050093),(1287,140754468634821),(1288,12349284489),(1290,140754467790941),(1292,16979959956),(1293,140200283406486),(1294,1139547610493231288),(1295,4612172460518827106333),(1296,14056991003448674074683),(1298,14429659199),(1300,136903694819497),(1301,1441256888481480736),(1303,136903493230749),(1304,136904298799273),(1305,16711647401),(1306,140754468700317),(1309,1153058409979486409),(1310,1153058407294771353),(1315,139104932307097),(1316,1148557009912299708),(1317,37782916796572980434305056),(1318,140754603081950),(1321,16979927197),(1322,1540265),(1323,1441187619047579689),(1325,16980123817),(1326,12953551017),(1329,139104865165340),(1331,9482765981148183789652),(1333,12618104422856248696854),(1336,208915733127276),(1337,13577312604388260847633),(1338,14021056788618216644628),(1339,140204444418241),(1342,911231472499369449473763582060),(1344,140754468700353),(1345,122607426191521),(1346,75262421204311177958170697),(1349,1121528813467541688),(1350,1139531116543770772),(1351,37783101264002722010832921),(1354,14429913241),(1355,16712007896),(1357,38387564200843729930059784),(1359,1135008271435792470),(1361,140754200305817),(1363,84628386370159656615223316),(1364,1153058408234418329),(1365,1153058408234492057),(1367,1531274456545697812),(1368,1531271707766628372),(1369,14093884494345342271579),(1370,12544222866020493402132),(1373,118761685827737),(1374,139103053758677),(1375,487303957775041805233237442038999193616390),(1376,1441187619047448601),(1378,12987016787981905764384),(1382,1157562001888608352),(1383,139104932995241),(1385,1261090910939324436),(1386,2398292924906760044552),(1387,21542830116),(1389,117110606332061),(1390,117110606332057),(1391,1153058408100077721),(1392,1153058408100274329),(1393,572019281995604009),(1394,14462598659850004201478),(1395,12986944727638283100185),(1396,25569361988),(1399,4612194984565083340848),(1400,4612235519711582486576),(1401,76775977073509290317160557),(1403,1121528811319918761),(1404,1153058408905760952),(1405,1139547610023395481),(1406,4612235508165166907412),(1407,37783433354950489835978772),(1409,195720318197833),(1410,1531291499445788692),(1411,140203706269883),(1412,12544348973407935283220),(1414,486435494503677972),(1415,486436594216673300),(1416,25569361956),(1420,208915598811243),(1421,12101501001654192971784),(1423,1612353544697290799),(1424,139104932405405),(1425,95119098486937),(1427,16711663766),(1428,4686036006805302992944),(1430,628949711471096374521639731384),(1431,106115489931412),(1432,117659287871532),(1433,1711436584387567645),(1434,136901815509140),(1435,1153060609002799309),(1438,12101528030949210136584),(1439,1153061708313092311),(1441,37783433354950489835905060),(1442,12618104424505784590406),(1443,1008923972261961824),(1444,140754602934459),(1445,17114341560),(1446,13577312604388260913200),(1447,12618104419007823659030),(1449,1878069770264944708),(1451,7969961814928219381896),(1452,1080981566299963495),(1454,1148557009912398008),(1455,14647012054643261980678),(1456,208915598639149),(1457,1531274456680013844),(1458,77378373745322217379725465),(1459,9445872496856035664072),(1462,14093884496544901898271),(1463,208915733127260),(1464,12953297049),(1465,1657456062095818800),(1473,12752068761),(1476,633902378027495221715044597920),(1480,1477227411921223688),(1481,9408924951217289167008),(1484,13134590733973237112868),(1486,1157564209166270528),(1487,1531274456545304595),(1489,10920801280799883427865),(1491,2576128492272046993798200480104454),(1494,208915733127281),(1496,195718774595620),(1497,3023177),(1499,14093884496544566927422),(1500,1153058409912271016),(1501,108208306736957833505136710),(1502,2039996),(1503,16980582573),(1507,12544222866021097381913),(1508,279807093454676733519435530269),(1509,117658214129692),(1510,117660630048832),(1511,136901748400285),(1512,55613723941525838866128921),(1515,1008892082800304153),(1516,238056615977008),(1518,231459545882632),(1519,3579051196402905620505),(1521,1441187618846269481),(1522,328801260268716040),(1526,963886876476629076),(1527,215425143324316050159313223684),(1528,9187455935386055524416),(1529,119860459208768),(1530,140754200363201),(1531,9445854489601397751852),(1533,102766959772414902783942681),(1538,117661972226132),(1541,1384596),(1542,14093884496544566927454),(1543,13208440776058034905161),(1544,11806425167262682292249),(1545,61146779985815408301875306058614030352),(1546,16710623255),(1547,1441187618846138393),(1550,16711688365),(1551,14610330273065281896514),(1552,1507349),(1553,202317723697231),(1555,12986944727638082101280),(1556,240189082819596848264240037894),(1557,193520556695584),(1558,154485746286624),(1561,202317723459632),(1562,12953550996),(1563,139100905013276),(1565,12986944728738533384224),(1570,864785694038827049),(1573,14295769245),(1574,9335119974268373172288),(1575,119860996178004),(1576,1441214007528112169),(1577,138553096503420),(1581,2089153),(1584,1333091880732401669),(1585,1261112351416066056),(1587,12953297044),(1590,13208400243661657137222),(1593,193520556802127),(1595,12101424440460527869977),(1596,4686035998008269864989),(1597,106115556016156),(1599,1008910226822627356),(1601,1441187617638129681),(1605,229256563884091),(1606,1144020418157330460),(1609,195718774333445),(1612,1441205211434975257),(1613,11806353092075116109849),(1614,1711436583582261277),(1616,12953542825),(1618,1715922041267961924),(1620,124826276785104381853261853),(1622,309519165554831899202425266201),(1623,2039958),(1625,1148554809747972280),(1626,7140255034235639892578951104208921),(1627,309519165554800374005033672729),(1628,309519165554800378403080085529),(1629,16711524509),(1631,75262753542980013891698732),(1632,12987070831177568526368),(1633,4612235519709703151657),(1640,195721458720809),(1641,1121528811319828640),(1644,4612235519711716933712),(1645,14093884496544365551703),(1646,68727664943140),(1647,68727664386089),(1649,9445602263834016809136),(1650,4612235519711716933680),(1651,572025879736991792),(1653,869298644414054428),(1654,4612172457769041264672),(1655,1253526),(1658,990910679573168328),(1662,140754200232129),(1663,3984911097821124657172),(1668,1121513418694000809),(1669,7969930299079226622021),(1671,12550865069),(1672,136901748433065),(1673,1121518367436087494),(1674,1121501870868135980),(1677,3023169),(1678,279807093454622685925659246617),(1681,124831036756716160268689478),(1682,202864257794080),(1683,89464679944441726964629529),(1685,1148557009912266936),(1686,314473646385435442063679873072),(1687,9482747966750614061140),(1688,1148557009912447166),(1689,77682892871232035357130921),(1690,11806425167262682259481),(1691,14362681496),(1693,10330856742414945779720),(1694,1153058408905744568),(1695,2039998),(1697,414377900465791012),(1698,486439342995816516),(1699,16108085439),(1700,1121528812662235320),(1703,140754468479085),(1704,139104932790465),(1705,5192928275662715912691003730362520),(1706,131957033074761),(1707,16980582593),(1708,35667481138247558564020294),(1711,1153058409979388057),(1713,1657386792661680173),(1714,1589814653826416708),(1715,140754200109225),(1716,136905372795073),(1718,1612349146651091017),(1719,1153058409979502793),(1720,1157562001888378944),(1721,140754468831405),(1722,140754468872365),(1723,1384511),(1724,2039831),(1725,1148554810351878313),(1726,35667370426242523738980420),(1729,1612358493171146822),(1730,37783101313557162728202281),(1731,37783101313559911507296285),(1732,69827377897508),(1733,136904835653801),(1736,1121523864994226360),(1738,229256563367977),(1739,1008907481869189204),(1740,118211795796121),(1741,10883930309550351187974),(1742,980554900165229981190756499462),(1743,1891573973150990384),(1744,1148557008100139198),(1745,119309360898197),(1748,14295605405),(1750,119860458913820),(1751,1711437685778554909),(1752,4612235510914549817373),(1754,9372067513853228417064),(1757,84628386370172851560062996),(1759,262470492037476334439774601220),(1760,1715941284600668198),(1761,2576175533991215336803635157958664),(1763,101166680875161),(1764,4686036006804967358502),(1767,1157562000948854848),(1769,1157562006384918640),(1770,1612358493171146790),(1771,9482747966750479515712),(1772,9482747967849185853504),(1773,1157562000948904000),(1774,1157562008532287552),(1775,1157562001888510016),(1776,1157562001754292288),(1778,7822284272946888998961),(1779,9482747944760381505580),(1781,9482747982143776850032),(1782,1121506820483260568),(1785,17114292408),(1790,136901748301977),(1791,1121512865984577580),(1792,1153060609472503996),(1794,16980353237),(1795,77380144830929271703249072),(1796,14056981987452118515732),(1797,1153058407294894249),(1800,1121528813937238200),(1801,1661896990164615260),(1802,16979959961),(1803,139104865165356),(1804,1896116604367446089),(1806,17114267823),(1807,37783101313559911037378585),(1808,563009333223923785),(1809,972894627433521260),(1811,563009333559468105),(1813,563017030879117380),(1815,2924887),(1817,9445881501304766005399),(1819,1153061708447334574),(1820,37783433354947741056475161),(1821,14093884498194169970782),(1822,136905372475561),(1823,1507487),(1825,32039854985041848588976134),(1830,12544222866020493402137),(1831,4685981958111478079561),(1832,1004423127924121800),(1834,9372067508911399936200),(1836,1531345375045689364),(1837,1657386792661671981),(1838,10331316198088093409288),(1839,140754468700347),(1841,9335174018563144925248),(1842,76171514163694828769681433),(1843,9445854494552153850025),(1844,628948803559066385406032216128),(1846,534845713204154156849660764196),(1847,1531345375045763140),(1849,16644784332),(1851,66498742336049359281422377),(1852,1860047126156468294),(1854,4612235505416387403796),(1859,12617752729),(1860,4612235508165166833709),(1861,16711852185),(1862,136903761789081),(1863,1157561452132696160),(1867,140754468577468),(1868,1148557009912176828),(1869,1603350194404491300),(1871,16980582557),(1872,14093884498192760496190),(1873,8855446054062535483441),(1874,12483289211),(1875,138555110064237),(1876,572025879736934448),(1879,16711868569),(1881,16711688379),(1883,13134644792562733621253),(1885,16711688380),(1892,12550774938),(1894,1148557006153941176),(1897,1148557009174143198),(1899,16711639213),(1900,140754200232089),(1903,905319193217540233),(1904,117657945694232),(1905,136903627686041),(1906,140199075192976),(1909,4169450602749328146500),(1910,1157565308677783648),(1913,1153058408301600921),(1914,14429790361),(1919,64685353525544478472675368),(1921,76169705905361606656303176),(1930,119686534126683053747314694),(1932,11342651540),(1933,1540295950055694343),(1935,75262421434023895944986652),(1939,1761433),(1941,1139547611097137321),(1942,136351791128662),(1943,1139531116745236680),(1945,209465354068009),(1946,69827377340457),(1950,594275903767804233058056151084),(1952,8264843975289668870229),(1957,7822320269307241201745),(1958,1139531665762648237),(1960,12987016787981436035104),(1965,1153058408234557609),(1967,16711647380),(1969,2039871),(1970,139104932307092),(1972,1333101226849804296)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2295113 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21a404e80a70245 0x11dc65b89f719da 0x5b418586e911fe 0x87c007801911da) (w 0xac47d80051066 0x2052007c0110016 0x240413a8e9f17a2 0x87c0b688ff001e)) (q (w 0xac47d80051066 0x44005801911da 0x3e3118d3c800b 0x28d42518b211049) (w 0x1409488d28023 0xae1aa83d48033 0x30200cc019105d 0x9fc4688bbd12de))) (q (q (w 0x23546bd8019000a 0x28bc00c827f000a 0x346c3bb40318032 0x151446a40399822) (w 0x142cd882480a7 0x205a018c0190062 0x322c3744059945e 0xb4417d830b10ca)) (q (w 0x6402c88408103 0x42018c031000a 0x1400c80310c32 0x30444a285e88023) (w 0xe446640198a82 0x3d6c44d828b15f2 0x37cc1674031800a 0xe61818a5504e2)))) (q (q (q (w 0x3b4a02cc8ad010d 0x9c470e84c70ae6 0x15cc59f4087905e 0x22c445288ad0262) (w 0x1a5400288d302c2 0x3044377874f0dd6 0x38744088c2111ee 0x1ddc452409584e2)) (q (w 0x1c5404a8099884e 0x21c4748c110dda 0x234c01c805911ee 0x212c008882f000a) (w 0x22941b1841a80b3 0x994458860b0496 0x23dc2008405013a 0x17b404c82711c3a))) (q (q (w 0x234c425830314aa 0x23dc30e88e9000a 0x1a5438a874f0c36 0x304437586ed0dde) (w 0x187430d88e911ee 0x212c417803900b2 0xe6008881102c2 0xe601c8733105d)) (q (w 0xc6002803104a5 0x1401c88251082 0x6623f801880b3 0x18844d7808791a2) (w 0xe42fd88d500b2 0x4400288071082 0x16430c803080b3 0x144208039104a))))) (q (q (q (q (w 0x9fc04082648063 0x210446a805300b3 0x2094008880702c2 0x105a029c0050072) (w 0x9a476980b90956 0x1cbc49a850b0aae 0x34fc16883070dce 0x28c410c889b068a)) (q (w 0x33c029834b04a6 0x201c0b0884104fe 0xc460288cb119e 0x140088039104a) (w 0x26bc0438d2e8063 0x210440380310c42 0xe400885fb000a 0x14e24689748063))) (q (q (w 0x21e01c84bb0061 0x1b8204ac5391c3d 0x34ca043c039010e 0xc4043899504fe) (w 0xc601c827f019e 0x20c441480191059 0x188401887f7102e 0xe404386190c46)) (q (w 0x8c06140118022 0x30b406c40198666 0x2e41688227003e 0x58413482651c7e) (w 0xb1c12e8811013a 0x20bc0088a5504e2 0xe62a88e728063 0x162043c5e50621)))) (q (q (q (w 0x1664ae88d10a72 0x1a9c48f86eb010d 0x2e406e86930d2a 0x58416882d5164e) (w 0x201c0b08058810f 0xc400880051976 0x16600288d5104a 0x219204cc47f1589)) (q (w 0x34cc4d240c18ba6 0x33c13f899504fe 0x42061c03100b2 0x26aa06bc0311dae) (w 0xc421480df8c42 0xf0c56d40e380b2 0x13a08cc11304ea 0x36427f80090732))) (q (q (w 0x265c04e8cdd023e 0x2c9c41480b908fe 0x88c572866f0222 0x2b04040831105a6) (w 0x305c08c87f702c2 0x1bc433086ab0eb2 0x1d0c34d87a50f3e 0x440e480e3105a)) (q (w 0x1ee4410803100b2 0x20c406b88650ba6 0x29433240098186 0x2e40438ac501c2) (w 0xb4c03f8b27044a 0x198c64c84e905a2 0x12d437886610e9e 0x2ccc4c287a50f46)))))) (q (q (q (q (q (w 0x1fdc4148bd708fe 0x72413a8119001e 0x208402c80310022 0x21942e987b9103a) (w 0x24413883101ae 0x268c00840098186 0xc6c59a40598012 0x186414582c91a56)) (q (w 0x3a6402985f480ff 0x16441282c90c32 0x1400880310012 0xedc030856c8013) (w 0xc621289908023 0x104202cc26f04c9 0xb2c4a540618422 0x6044aa826c8103))) (q (q (w 0x212c2e985b111d2 0x50433f8da910ca 0x312c43e8271105e 0x9d413987f111fa) (w 0x16c40f740878102 0x23a406bc8650ba6 0x20bc04380310cfe 0x23f4625887d04e2)) (q (w 0x20413a82730fe2 0x20bc33f80d68063 0x23f4625887d04e2 0x20447482730fe2) (w 0xb1c028408784ea 0x1d7c35f877280a3 0x10e44528507005a 0x8440cb8545080a)))) (q (q (q (w 0x83c05a80511096 0x21f43f88271105e 0x9d447e82731896 0xc4043832b0102) (w 0x1a6c14d886480a3 0x1e7c15a8a5703ae 0x1d6409686f10da6 0xabc74d80430ebe)) (q (w 0x23dc0f7821f032e 0x21c02880791d4e 0x83c05a832b0062 0x21f447e8271105e) (w 0x102404082751896 0x2d412e820f016a 0x20dc0cb881a8063 0x1462a285008087))) (q (q (w 0x21fc41b89fd10a1 0x212c317883680f3 0x85418040818016 0x35e4f28ab0810f) (w 0x75a06cc3850aa9 0x24bc071c1bd040a 0x1e9435586d30426 0x11fc2a285d30bce)) (q (w 0x10a4200411182c6 0x4863ac87828233 0x180a091c3850aa5 0x49616e829f03ee) (w 0x1912094c4431a55 0x143fa412b81fa 0x19e2096c00b11ae 0x59c188413184a2))))) (q (q (q (q (w 0x5ae13f89a48267 0x105a0bfc5451685 0x9d46f941938966 0x67e1468258832b) (w 0x6ae48c891f14e9 0x21d420f81510845 0x12ac34980a715a6 0x5460b1874903d2)) (q (w 0x21f20d7c6f70e39 0x120c0d5807302a2 0x15040154151814e 0x25c02780db082a) (w 0x1cf408384c10002 0x1be433986a30e36 0x16942d585cf0e2e 0x178c09b80750726))) (q (q (w 0x32746d7810b0bd2 0x1aac3cf8319023e 0x7a40a8872d0e4e 0x1cc4349874909d2) (w 0x29c437886b0356 0x177a000c1630906 0x17a2015c5cf0a66 0x37f43fe40978a82)) (q (w 0x17a42e9847f10a2 0x241c43b40db8bc2 0x36e53880db1102 0x2dbc085c53915d1) (w 0x21fc24185c51bba 0x241c224888115f6 0x2bc3fe8331051a 0x2f345428874826f)))) (q (q (q (w 0x377c76c843710f2 0xa3406d8daf0a72 0x18240fd845882a3 0xb8c29a85470a16) (w 0x2f340248b03068a 0x34ac21b887510f2 0xcc43df886b1102 0x221407941b9906e)) (q (w 0x21fc50481b90bf6 0x1b64490879f02a2 0x1c8c3948727126a 0x1ff409b8877156a) (w 0x265c146809d015e 0x2bec079413790da 0xa3469588810b66 0x54609b88790896))) (q (q (w 0x157c5d681a512d5 0x21ec2d98d891d52 0xa344838a8b1102 0x16cc07941b990f2) (w 0x3abc43a40f39102 0x174c12e809d13d2 0x334441b8d0f10a2 0x14e406d879f0eb2)) (q (w 0x21dc07981a910f6 0x21e40a8887f0372 0xa3409b89d11036 0x3ce1e58cc281b7) (w 0x36e06d8e8b10e5 0x4de6e7807d1bbd 0x1e643d862b00f1 0x1c9c43684e1155d))))))) (q (q (q (q (q (q (w 0x1e443a879f165a 0x373c6ee8477026e 0x18ac13a8de10c42 0x166c439407990f6) (w 0x21ec31582cf00f2 0x58c63c4079977a 0x54615a87fc826f 0x37844398bbd0002)) (q (w 0x36c3ee80791b9e 0x6fe72a88748373 0x27fc3d1874f12d2 0x35243fe847f02c6) (w 0x378413a81b90b42 0x1e441b8ddf1b9e 0x21ec31080db0fba 0x6fa03cccbb1bba))) (q (q (w 0x9d46a489850966 0x21cc0b1847f0b9a 0x377c03c87fd0002 0x36c3ee8de11b9e) (w 0x1e66ee887b0c42 0x33fa0dcc2811551 0x1454021886d0a8a 0x6fe41b84770a2e)) (q (w 0x1e45de82550db9 0x250c34641c381b6 0x73603c84bb00f2 0x30dc32f8e590be9) (w 0x6fc282887f0eba 0x2f7c05b8cbb0086 0x1f7448e89511036 0x27403c887b0372)))) (q (q (q (w 0x21cc19881c310ee 0x36c0204043839a 0x734021807910f6 0x1d2c4b440418386) (w 0x6fe28a891c8087 0x1e443d804110da 0xd145f24041932e 0xa040648a1a80f3)) (q (w 0x76c1cc85028387 0xa4c57b41cd8a8e 0x390c17b41cf91a2 0x74e1f683eb0652) (w 0x2e40be8daf101d 0x7562d983450326 0x228a0ecc4431451 0x247c39b81d903aa))) (q (q (w 0x39a475087ab0f62 0xc0c221829309ba 0x31c72884d283ab 0x1bfc6c584210836) (w 0x373c0ea8dd91b22 0x376c31c8de11bba 0x73c22184dd15be 0x2aea063c2930606)) (q (w 0x203a0e7c34d0886 0x2e4431817d1666 0x247c39b81931d66 0x3a841a287ab0f62) (w 0x23bc2d981cf1bb2 0x137447d84430526 0x23e41818dcf1146 0xa4c4f682931282))))) (q (q (q (q (w 0x239c6e78d3c82fb 0x95a0c9c2930606 0x1eaa0e7c849057e 0xb0c47c8ea11b2a) (w 0x73c0c984dd11f6 0x2cc61a82930166 0xd20c9c8dd105a 0xa4c0c989a50192)) (q (w 0xd6468817d0886 0x5f6668854513e5 0xc820c9c63915c1 0x14542e541cf9382) (w 0x2c9c0758b8883ab 0x29dc31c829305e2 0x210466888d481d7 0x18e41918cd30586))) (q (q (w 0xa4c075898283b3 0x5dc31c89c281d7 0x78e1228231136a 0x78c1618f3511a9) (w 0x210441280eb11ae 0x3b47af41e38476 0xa4c31c82c30646 0x764076899683cb)) (q (w 0x235475087ab13ae 0x10dc46688cb03ca 0x235c0f18ed91546 0xa4c31c882501d6) (w 0xd606380350326 0xd02063c47f012d 0x70445e40ed874e 0x10443e41938bb2)))) (q (q (q (w 0x4bc0fc807683b3 0x1bc418481ad0362 0x243f640778d7e 0x145431085c0825f) (w 0x2c00488f483c7 0x7a6312861283cb 0x7ae15089590bc1 0x2bc46780050fd9)) (q (w 0x24cc77241ed816a 0x255413241ef84fa 0x9f40f7823503ef 0x11fc0b382a8840b) (w 0x83e1c3830c840f 0x1e944f486f111b6 0x85e0b38b330ba6 0x233c10b8df310c1))) (q (q (w 0x7b4406809d0166 0x1864479827504ba 0x85e00588f511e2 0x1864477820711e5) (w 0x203400588f50c42 0x23c413a825d03da 0x2f74375831083db 0x1fb409788a1005a)) (q (w 0x2c47a8443087e 0x4be0b382750b8a 0x2b1403580a11055 0x1ca439389210e96) (w 0x211c5ae833107ea 0x59c22588a10592 0xf94523880d08f2 0x23d4695843711b6)))))) (q (q (q (q (q (w 0x21e400287ed0016 0x42c2f4406b84ea 0x23bc050c3310a72 0x11dc4e88d7b1142) (w 0x112c10b89aa8217 0x14e457783cb1142 0x42c4158477043e 0x2c47a80050fda)) (q (w 0x214430420784ea 0x2d4c2d285d30e62 0x236c19883f107ca 0x18840d481b91142) (w 0x42c415820711de 0x1fb403588f308ee 0x22dc44687cb000a 0x21e400588f504ea))) (q (q (w 0x87c0f6812e80d7 0x2c47a8031101a 0x2b0460a80e0810b 0x2ccc3d286f10cc2) (w 0xb442382b310c2 0x28ec09788a10422 0x1fb404288ef0c42 0xc440681671d16)) (q (w 0x20ac479800b11ea 0x11fc2e9817c810b 0x4be79980c68217 0x2184406810b108d) (w 0x21e415882c1057e 0x216479882b010a 0x7b647a800b10f1 0x21e2103c0310582)))) (q (q (q (w 0x2544778af703ca 0x34244508a030fda 0x9d447980850346 0x267a042c207101a) (w 0x23d40f2c6190252 0x21416188790016 0x3a24450408584ea 0x85e6b48515040f)) (q (w 0x112c2198bfb0fd9 0x88c07988a08447 0x23bc063879f0e4e 0x20ac23c84d9042e) (w 0x89616f82da81e7 0x1b6c4bb8ca91236 0x33942b187990ab6 0x327410a85411986))) (q (q (w 0x26ac53b8ddb11ea 0x22343e5882b01e6 0x81a079c5d30606 0xefc46d42079452) (w 0x228465c87ed086e 0x1e7c39382070446 0x3cc57b88ef018e 0x23cc42385d308f2)) (q (w 0xb0c15f8861101a 0x233c03582b10582 0x1ae13a84d9010a 0x85c57f854111dd) (w 0x23cc42385d30906 0xac416182bf10c2 0x1405383e510f2 0x112421787ed11b6))))) (q (q (q (q (w 0x23ba042c06b11ca 0x18dc47a887902e2 0x21e2079c6230c76 0x214002880d0582) (w 0x3cc55185c50fda 0x21603588e504ea 0x233c356800f03d9 0x9d403588e5010a)) (q (w 0x24c2007c27504b2 0x3c478406b815e 0x21629681c4801f 0x3ce20487510679) (w 0x962088c1970221 0x71613781718582 0x2772021c7270085 0x7b6191831f05de))) (q (q (w 0x1482103c47915cd 0x85e76c85c30896 0x2e62111c4330b89 0x10fc53b40d781ae) (w 0x8de10a87128463 0x177a11dc5410f21 0x17c211ec5d108d6 0x52c3b3424b8c36)) (q (w 0x98e215840484c3 0x361214dc43f1aa1 0x8e417342a38a82 0x2d5a11cc323063e) (w 0xcc0fb42a5886a 0x59c04c42af84fa 0x11ec37c856e8133 0x8f458c8a710bd2)))) (q (q (q (w 0xaf623b89fa8573 0x36820f4c2f103d1 0x15cc30a42cd85e2 0xb66100857485af) (w 0xaaa16dc5d30b39 0x52e17d86130296 0x9aa155c75b0d35 0x351216ec9dd0626)) (q (w 0x38aa170c33108ee 0xcc429c82e10b56 0x2db427242e188ee 0x14e446842e7896e) (w 0x4de259813685df 0x108202ac055021d 0x43e2148d911b16 0x2c0a014c0291635))) (q (q (w 0xd142db8b4f1c5e 0x2c00488fa85ef 0xa4414a887b0fde 0x2c6ee42f98346) (w 0x362c4d288fb0a7e 0x377a180c2f91b22 0xc042fd86190186 0x26940d18d990fde)) (q (w 0x30e17c8d911b16 0xc06115875b1759 0xa3c18b826b13b9 0xc8c12289c084d7) (w 0x612122c279063e 0xbb6122831d05da 0xa3c0c280e913c1 0xb540ab830a81d3)))))))) (q (q (q (q (q (q (q (w 0xc2e3198b36851f 0x143f58e1511d5 0x266c4754313919a 0xbb40bb890a862f) (w 0xc6e0cb8b9885db 0x3a641c4848d0625 0x23ac47682c91492 0x23a418b88770016)) (q (w 0x12ac3dd87548627 0x3c5a38a4d1606 0x236422583e5113e 0x1fac1468aa91db2) (w 0x2b3447688cd000a 0x23a418b88770016 0x239c18988450a7a 0xcb60d180088647))) (q (q (w 0xcee0ee8c1512b5 0x2f5c4d5843f113e 0xcb441481970ad2 0x86419189430fd6) (w 0x23ac4738313108a 0x21dc0058acd11da 0x267a189c8e9062e 0x33c00288cd04ea)) (q (w 0xc5c43b800b159a 0x162c307432391d2 0x1e1423384ab0496 0xd141f28d43034e) (w 0x2364466889f168e 0x4a40ea8b5d001e 0xc8c3f5828d1552 0x2b44148845032e)))) (q (q (q (w 0x23ac4768313159e 0xc5c43b800b159a 0x365435b40ad91d2 0xc5e00588ec8627) (w 0x13fc39d8c610da9 0x12144eb891f0d72 0x259c67686e90dd6 0x2f5c1a8821f0a72)) (q (w 0x2a5c01885211016 0x2b444588b30aee 0x21dc196882907de 0x3bb44d5432394ee) (w 0x373c4d543238646 0xcf619188ed0016 0x30340d0813d1b35 0x24d44bb8dd5176e))) (q (q (w 0x211410d82090f32 0x28cc15f8ea914e2 0x17343e488b31052 0x2b429c800b10ee) (w 0x2b8c4df88448683 0x21dc143833d0682 0x3c19188ed0016 0xc8c21486e08647)) (q (w 0xcf62418e888647 0x32cc312851b1aa5 0x21dc14380cf14ee 0x20a419188cd000a) (w 0x2bdc18088e68683 0x1443b80ad113e 0x28ca180c8ed119a 0x3aec43b43438582))))) (q (q (q (q (w 0x38e42a288448697 0x1bfc46c834b057e 0xd0c40582870602 0xc8c466800510ee) (w 0xd0447680ad0b9a 0x3acc43243019052 0x120c0be43418ba6 0xafc40588450687)) (q (w 0xd04093834b8582 0x23340028877015a 0x2b2093c3010646 0x3bb418b43018696) (w 0xbcc7a043179b9e 0x250c54288cc85e7 0x2aa444f88d9168e 0xa34473831703aa))) (q (q (w 0x17a20eac1270fd6 0x1d643cf82f385e6 0x2b429c889f1606 0xbcc056432383aa) (w 0x3c5407f811a85e7 0x2d1a1a5c64f1226 0x3f44a981eb144a 0x1c2e9834b04a2)) (q (w 0x1bec1598483013a 0x31fc2ac856104ba 0x33442c18335108a 0x1d6438a8eb709fe) (w 0x1e7c3d089350d56 0x3a8c17987990f4a 0x1f2444588b310ee 0x68c09387eb051a)))) (q (q (q (w 0x75405685390aee 0x23b20eac32306a2 0x75453b83010b9a 0x1fac05683230896) (w 0x1fac1468d97024e 0x388444f41d5824e 0x1fac05689d10a72 0x202c24188cd024e)) (q (w 0x2cc46680ad015e 0xa340ea882904ba 0x2542056c1270fd6 0x20a405688e7062e) (w 0x2b72056c00f03aa 0x2b412c41d5851a 0x2b609387eb051a 0x49e10883130ee5))) (q (q (w 0xf4a0f5c2c114a9 0x6be1c68339035e 0x26fa056c0ad11d1 0x7ec15d42f38506) (w 0x31b4287850b0e22 0xc0631289e28577 0x2342189c39f12cd 0xedc28543179bca)) (q (w 0x188451d43238766 0xd5600288aa8697 0x1c041b2c9350645 0xecc1d8802d06ba) (w 0xd9c4a187e286cf 0xdd655e866886e3 0xecc1d883311af9 0x2c437437f876e)))))) (q (q (q (q (q (w 0x22fc311863b118e 0xe0e29c8d588703 0xecc1d885171176 0xdfc4554385876e) (w 0x25dc0844387912e 0x31cc3128747118e 0x1774002847710de 0x21ba1c5c381015a)) (q (w 0x5b41c7c8c70c4a 0x1eb46158109072b 0x2b439789610e8e 0xf9434b41098702) (w 0xe7622280ac872f 0x1d2c71d83951855 0xedc380870512ee 0xe061c080ad076a))) (q (q (w 0x1f8a1cac21f1865 0x10e4056435586aa 0xe8631a80ac873f 0x2b21d3c6230159) (w 0x60c05643ab8c5a 0xebe21d80ac8307 0x2b21dcc42f0159 0x187405643bd8c76)) (q (w 0xf0e31880ac877f 0x2b21e6c4490159 0x10f405643cf892a 0xf9e31b80ac87a7) (w 0x2b21fcc63d0159 0x1274056440989d6 0x6060c080ac881b 0x2b2208c4970159)))) (q (q (q (w 0x1264056441d8c4e 0x108e24980ac8843 0x2b21ecc3d90159 0x131c056442789da) (w 0x10b626280ac8857 0x2b2217c4cb0159 0xf7405644358992 0xf7e1ef80ac87bb)) (q (w 0x2b21f1c3e30159 0x10c40564439888e 0x109621280ac8863 0x2b20c4c1890159) (w 0x1224056443b890e 0x111626180ac887b 0x2b20bdc17b0159 0x5d4056417982f2))) (q (q (w 0x62e0c580ac82eb 0x2b20c3c1870159 0x13c4056444789f6 0x113e27a80ac8893) (w 0x2b2228c4f70159 0x136426840ad89f2 0x115e26c84d288a7 0x11320c7c4d9031d)) (q (w 0x1364253444d89b2 0x117626c864088b7 0xc020f6c27703d9 0x16dc3e1430184f6) (w 0x9e613c82ec88d7 0x1a32176c385001d 0x176409243858886 0x85e1468216824b))))) (q (q (q (q (w 0x50a238c5b71351 0x10f41c441438b6e 0x111a23dc42108eb 0x17d223ec4390312) (w 0x11ec5404481879e 0x17d474b8474890b 0x242c4e0831c88eb 0x121e4e1817b0316)) (q (w 0xe5a244c3af1355 0xe5e1da83b30762 0x168a1b2c5b706c9 0xebc1aa448f87ba) (w 0x22fc1d589ab079a 0xa1c1d085c486ab 0xebc1c343a190de 0x3c2db83a1073a))) (q (q (w 0xe861e689aa870f 0x22fc4578355070d 0xed41d9878486ab 0x22fc315891c870f) (w 0x225c1b888208927 0x22ac24985150a2e 0xc8c3b48737070e 0x18ac00788af0b6e)) (q (w 0x119c5404371917e 0x2c43784e30c5e 0xed41d88b5d118e 0xd541b28747117e) (w 0x22fc13a800f115e 0x22ac14d88be8927 0xc8c3b48737070e 0xa6e457800f0b6e)))) (q (q (q (w 0x148414d839510dd 0x124c1b888bb1042 0x16dc19189350efa 0x7fa14dc00f115e) (w 0x20f43bb886f0586 0x393c463861900fe 0x22fc28d828b112e 0x1df424983711176)) (q (w 0x1cdc1c388ab126a 0x16dc1aa83230ed2 0x1fe14d88af001e 0x2aa444b8c770fc5) (w 0x1fc1d983b10446 0x353c43741ff8c32 0x22ac198800512fe 0xec455489a50fc6))) (q (q (w 0x18ac6b788970766 0xa6e45f827500fe 0x231c2c38bb303fd 0xedc1d8800b043e) (w 0x22fc14d88bb04ea 0x2874111852083ff 0x9d40ff886f0c5e 0x208403f88bf0536)) (q (w 0xcb455487e283ff 0x2c14588c70c32 0x1fe0ff807f117e 0x7fc03f8a5b10dd) (w 0x7fe1dc85c480ff 0xeac4d5429b850e 0x113c04784488647 0xd5621d8388811f))))))) (q (q (q (q (q (q (w 0xedc1d983b10705 0x22fa1b8c07f1186 0x108c22443878912 0xd54224439587b2) (w 0x434175818c86ab 0x2cc05a8255027e 0x113c202808f08ca 0xec463413f8876)) (q (w 0x22fc1de83a710de 0xe1e1c382eb80fe 0x8c446385b3001d 0x16dc0074493917e) (w 0x24140188802892b 0x231c1a588bb043e 0x2084249886f0076 0xe1c03f88c31452))) (q (q (w 0x22ea01dc8bf087e 0x3c1b882751a92 0x22fa01dc03b117e 0xec444c434b84ea) (w 0x169403f88c3076e 0x16dc25d81f0876f 0x3c2d988c70c42 0x17402d83b71176)) (q (w 0xdf41bd837900be 0xa1c4d2405b917e 0xd740b6838110de 0xed41d983b101ee) (w 0x22fc1c3807f1186 0x225c016803b112e 0x281202ec05b0076 0x1f8c02e882105da)))) (q (q (q (w 0x10a402d807f1186 0x3594639405d917e 0x98c20384670656 0xecc1d8805d0166) (w 0x10a401d8897070e 0x3a2c45f405d917e 0x20841b3800e80bf 0x22fc03f88c305da)) (q (w 0x1f8c01d889700b6 0xd943a340f780be 0xd7406a8c2b001e 0x105c46183810762) (w 0xd2c07b85c30212 0x22fc03f805f0fc6 0xec44b805d115e 0xed41d9805b070e))) (q (q (w 0x22ac1bf800e8077 0x12541cb405b8076 0xdc202ec03b1156 0x145400788bb0b6e) (w 0x9d411188af123a 0x16947098c2280bf 0x3c45d83710a72 0x17c17584770a2a)) (q (w 0xec455807f1186 0x1440c838e81ef 0x27242e387e30866 0x9d401d88ab0b4a) (w 0x1f8a084c0f700be 0x3dc084838b1392 0x22ac03f88c300be 0xcc4081405f8076))))) (q (q (q (q (w 0x22ac1da83b108ee 0x225c03f88c30076 0x22ba01dc5a700be 0xbac2e283b900ba) (w 0x17c44b82750076 0x17c02d88968077 0xdc0d9403b8076 0x99471f89c113ba)) (q (w 0xec45f403784e2 0x8b454182d68077 0x187c18e831f0482 0x161a02dc2830586) (w 0x20da02ec5610412 0x1fc202fc7d9000a 0x17c65d8005015e 0x2ef443e407f815e))) (q (q (w 0x2bc02f807f058e 0x3de13c824480ff 0x1c42081c03b0ca5 0xec33a41098076) (w 0x82601d8ae483e3 0x1be2122c03b09dd 0xec38642638076 0xa0e01d8dbe84f3)) (q (w 0xfc216bc03b1331 0xec55f42eb8076 0xc7e01d8bee85db 0xba194c03b0651) (w 0xec721402f8076 0xd9601d86fa8697 0xf5a1b3c03b0cd5 0xec48943718076)))) (q (q (q (w 0x44601d811086f3 0x74a1bdc03b183d 0xec15c41d38076 0x1de01d80768573) (w 0x171201dc03b0575 0x193c08142bb879a 0x8c1f684b506fb 0x1cdc59e8415082e)) (q (w 0x8e1a283cb0e12 0x1f9c46989af0741 0x1adc10f8ba30016 0x234c4d782ba86ff) (w 0x1bdc0844047808e 0xb0c59741098672 0x24042a28e268703 0x38821c3c3e70c56))) (q (q (w 0x14f45e48acd0906 0xe1e1c388fb0432 0x1cd41c389491029 0xebc67e43879152) (w 0x3f404f811a8717 0xb040c189c2871f 0x2cc142825c8307 0xec621e8c4e872f)) (q (w 0x123a1d9c2cb100d 0x153c62743b58a32 0xf5e21083b0876f 0x242c037818b0601) (w 0x7a631481e9085e 0x29da180c63913cd 0x14540f48301089a 0xd41688b8883d3)))))) (q (q (q (q (q (w 0x15dc31481e9030a 0x9ec659827b0c72 0x210466f88d4806b 0x17645de82bf0586) (w 0x145c4128eb310b6 0xd601a88d71ad2 0x299c2fa8e970761 0xacc231805483d3)) (q (w 0x5ec0c5806e8603 0xc061808ec88763 0x2d221f8c00b10e5 0xc0c1f843018602) (w 0xc0618083f191ae 0x8e418e89f90451 0x21cc17282b304de 0x36c421642398602))) (q (q (w 0x2c46b860f0956 0x247443988070b16 0xedc46980351976 0xb9611c885b0ba6) (w 0x146c3f38d351049 0x234c04c889b0882 0xcb44b388248603 0x201c18080470fce)) (q (w 0x32ec48e82751356 0x1e9437888d30bba 0xc062f087a30e9e 0x216c2e982e511a2) (w 0x3a172c3f10472 0x259443943b7833a 0x3aec46942e585ca 0x23545df88d287e3)))) (q (q (q (w 0xafc0f042e585ca 0x23542e9830083c3 0xb946b9823910b6 0x11c0b087e68603) (w 0x27407e8771022e 0x19b44cb8649009e 0x7c41048199065e 0xe6c5f1850109fe)) (q (w 0x1bc43558759051e 0x226c2f087a50f3e 0x23441298515104a 0x247413a88070602) (w 0x7243e288871976 0x234c6b988d50ba6 0x13e11c885b05ca 0x13c08bcc1d10e5))) (q (q (w 0x2c08b404f91a6 0x13e469804f11ae 0xc7208bc42b0835 0x5ec0c5822905ea) (w 0x35cc17788d48317 0x1e62114c04f0a5a 0xd1459984ab1a46 0x11c4658bed1b62)) (q (w 0x21cc00588d71552 0x94e46a85d3006a 0xd140a1801903a5 0x1bac33183b91196) (w 0x1a44349869513ae 0x58401680b901c2 0x3d8c12987e7195e 0x1454007889b0a66))))) (q (q (q (q (w 0x247413a89ab100e 0x257441287c51976 0x2c46b8d7311aa 0x8e442d804f0a5a) (w 0x234c114803510e6 0x3f407f83788033 0x50e571800e809f 0x201a0a5c1130295)) (q (w 0x2c46b814b0272 0x20940f389668297 0x8a600588d7065a 0x11c2208f4b143d) (w 0x8a43f3828d1db2 0xadc15a88d5100e 0x2104468853d0296 0x192a023c8d30032))) (q (q (w 0xecc0b3830d0f2e 0x6442088d70432 0x1d3c16d88d50bee 0x1dfc3c386f1123e) (w 0x110444d87770f12 0x644208ed9079a 0x216c469800b11a2 0x404150414b808e)) (q (w 0x9e40f882d10bb6 0x155c12886f51a62 0x7040de86450672 0x75c0e68503118a) (w 0x1b6c36689d70e2a 0x1bb407880270042 0x326418286e70dd2 0x65c10c853d02da)))) (q (q (q (w 0x4061ce89aa81e3 0xba114cf6311a5 0x7740b4816102b2 0x140c0de83330452) (w 0x275c0eb81db039a 0x226c69386b70d9a 0x1f1444380f10202 0x11c42d82190a7a)) (q (w 0x234400c8841032e 0x235c469832d104a 0xbe0a587e70016 0x3654080837f1135) (w 0x65c01788d5151e 0x52c3f3832d104a 0x2c46b804710b6 0x234c00c884111a2))) (q (q (w 0x27d41788e32805f 0xa6c53b83cd050e 0x11e017887311a6 0x3c60e9845908d5) (w 0x25440382c102e5 0x3c44658aa90fce 0x15640cd84ff065e 0x1cbc3ac800f0afe)) (q (w 0x1e7c0f982030436 0xb6c66c8af10f32 0x221c44d80470796 0xd04468853d0f8a) (w 0x234c0178873050e 0x3372023c0191082 0x11c28d8825032e 0xd0446880191082))))))))) (q (q (q (q (q (q (q (q (w 0xbc43982871966 0x3acc42d404791a6 0xbc43988d3008e 0xbc7598872808f) (w 0x93c0d7410191a6 0x66c10d8353071a 0x303427f819319b2 0x157c6c48b291b06)) (q (w 0x24d44bb8759001e 0xb6c3cc879f0f42 0x235c2e6810110b6 0x2104468853d008e) (w 0xb0c1f840478032 0xbc439804711aa 0x146c1ce85c8805f 0x4060df802e808f))) (q (q (w 0x52e0b68d7912b5 0x32bc0b080b912b5 0x52c0f482cb100e 0x334446a88250fce) (w 0xb47b486b713ae 0x15dc3f381011136 0x25744128211032e 0xd4439800b11ae)) (q (w 0x6600c8841005e 0xbe1468e8d1db1 0x3da00cc8d30032 0x27e448541018586) (w 0x9bc15889c319c6 0x5660c0806e8297 0x248428181af0b11 0xf3c2f841698e2a)))) (q (q (q (w 0x120c2a28e208327 0x2054480884f037f 0x235c5b882c3057e 0x275450189d11152) (w 0xd1429e8eea83a7 0x3c47183cd11f6 0xe1c5548ed912a2 0x274445483310512)) (q (w 0x74c4408a0311ae 0x171c077825c83a7 0x28447d89ef0a2e 0xb2440a89010906) (w 0x27540e9884f1646 0x235c14489d11152 0x7ec1b840a19406 0x28447f40ef8276))) (q (q (w 0x4ee1e185f08143 0x342a0e9c4790bd1 0x36d42e141e987be 0x28404a87f48407) (w 0x17141d781a30406 0x20544a888fb0516 0xffc1c0420383d6 0x171410189011502)) (q (w 0x1cc47142038516 0x1fd468486ff11ae 0x22a447f82710142 0x15043cf8e1f0e4e) (w 0x8a605087f5018e 0x23ec47f8dd312a1 0x8a44b2884e8473 0x2bcc71c42298472))))) (q (q (q (q (w 0x170c101801911c6 0x8a447f8d710536 0x9c405087f50ba6 0x80e43488151102) (w 0x80a114c99b1101 0x220411489011942 0x21a20f5c88103d6 0x8642e9884f1a22)) (q (w 0x1bc43cf830d0d36 0xcac464875f0eb2 0x23ec22e84270802 0x10a4168841b0a2e) (w 0x9941a68089134a 0xc0c47f8d091a6e 0x20540b085dd04e2 0x1446b8c0b016a))) (q (q (w 0x2260f580a10fea 0x86429e8d1d1599 0x23ec45489a505a2 0x2b3c6848d3704ca) (w 0x7ac00288d711fe 0x213c13880a10fea 0x28604489011346 0x1a540f5c4e11b75)) (q (w 0x20cc10881330dd6 0x166c40a42038142 0xa346e342038406 0x5b40b387f5102a) (w 0x8e61468a108453 0x3d40648e7d11c5 0x2cc2e988d70472 0x9744348815013a)))) (q (q (q (w 0x171415982c7159a 0x54c14683cd04b2 0x36a440a40c98452 0x3243fa812d02c2) (w 0x1fd414683868193 0x213c4ed88d70406 0x23ec5ce83510592 0x349c3fa40f58c56)) (q (w 0x235c3c481d50d7e 0x80e4ed8777032e 0x7aa114c21f1a49 0x103c47141eb8cc2) (w 0x13f4233811912b6 0xd7c56284e70656 0x7ac38587530f3a 0x1fd401682290b12))) (q (q (w 0x32410f83cb03aa 0x4b2064c203109e 0x2e7407a80c9033e 0x522064c62b11f6) (w 0x20ca07ac3e5068a 0x2b34064819f8142 0x62419040c99202 0xb2c47c41eb87f2)) (q (w 0xadc16188508407 0x61611681848473 0x542116cceb10a1 0x1f520a8c22d0562) (w 0x8b63f387db0ec2 0x93e1cf83dd088d 0x184a042c0850be1 0x5e4037425392aa)))))) (q (q (q (q (q (w 0x109408b4179830e 0x48e0e48122822f 0x6cc0748033039d 0x120c0d541cf84fa) (w 0x9e622f845284e3 0xb9629c847f0bd1 0xbbe468880711aa 0x6cc01989c11705)) (q (w 0x3a2135c27d04d6 0xb740e740e9830a 0x9ac07481ed04fa 0x228c02488d081d3) (w 0x26b435488a48093 0x73e1f08814830b 0x7b60f782431dc9 0x238a0dbc51d036d))) (q (q (w 0x90e07488750016 0x90c77280331401 0xf341d38ed884d7 0x18c13e822685bb) (w 0x280c46542278066 0x1ddc16e42f59606 0x14f417a87590f02 0x3a443a82271086)) (q (w 0xd3c1b9889d0486 0x9ac46f851711ba 0x13fa113c2431dca 0x9ae29c85d30556) (w 0x4a45ae836b067d 0x237413588e11a56 0x217446f832b0322 0x89c1578e3f1be6)))) (q (q (q (w 0x64677a827d0486 0xde2113cca50579 0x28c256874f184e 0x27a46d887a30026) (w 0xf940b382bd044e 0x2764462401388f2 0x33ba051c53d0a02 0x37f440a40c5818a)) (q (w 0x24342f488650906 0x2b3422c897a844f 0x76c10982270096 0x1584369874f0f3e) (w 0x1d7c3ae87590ab2 0x1e0c0cb853d0146 0x89e10f88950fa6 0x174c19589c715e1))) (q (q (w 0x2404432826b0a72 0x89c4278a090566 0x97405780e5102a 0x3b640078273177a) (w 0x145447d821f0896 0x9cc13488e31392 0x2a544198e8b11ae 0x8ac47d422784e6)) (q (w 0x1e7c175875907ce 0xacc4328c9d0ba6 0x213c2f58259102a 0x1f4c13983870192) (w 0x89c01788a9112a 0x3264198e8b11ae 0x21f4005820511fd 0x6da102c82f01d2))))) (q (q (q (q (w 0x280c46941b78aee 0xdbc1958b0c844f 0x24478c809d01ce 0x14f40db826903de) (w 0x23fc772803304fa 0x21f411383e50016 0x102c1a7884b01d2 0xce102882f0322)) (q (w 0x23fa048c3c1061d 0x3a443e800b03da 0xce417803311ee 0x1fc4005800911fd) (w 0x38fa0c8c87d0066 0x6444ee882f04ee 0x51c23241b7905e 0x10940b18dc2828f))) (q (q (w 0x15541d483a50802 0x302c04e82d90b3e 0x173428e833d11a6 0x212c45288fd11fe) (w 0x297418a82c11022 0xf405c808b05e6 0xdc02c82691a6e 0x266c0da8c5b0fe2)) (q (w 0xcc13b81b3003e 0x7e0c8882f036e 0xb6a019c5451c71 0x37045d640379442) (w 0x213c0058836807b 0x22e310863900b3 0x2e6005832d109d 0x5240c8ca1512fd)))) (q (q (q (w 0xd141f283cb109a 0x212442183cd05c2 0xa546bd8aa90b8a 0x20ec56f88410e0e) (w 0x1620a4c00f147a 0x172402cc3a7077a 0x29f20d9c84b079a 0x1e7c3d087590e2a)) (q (w 0x14e423b883b0bd2 0x261c424884105c2 0x2c42781490c42 0x213442582950366) (w 0x6d631281488367 0x6cc0dbc0e9106d 0x2040058bf68367 0xa540d98b5d109e))) (q (q (w 0x2c0db41b39096 0x2c450f87f8836f 0x14e471141ed906e 0x7b41708841040b) (w 0xf2c29c82e11082 0x6d41d38de70b72 0x20ec0db884f0292 0x6cc28b851b1092)) (q (w 0x22c42541499096 0x21340408de68117 0x110c10240819096 0x20404588490166) (w 0x212c4a187d91096 0xe843ec41b38fb2 0x69c25241b59096 0x20ec42183451662))))))) (q (q (q (q (q (q (w 0x142c26d8762836f 0x12ac30785571afa 0x213c38381a712da 0x20ec5988345036e) (w 0x210c1f28ed90896 0x2b120d3c2811552 0x69c00741b782ce 0x212c0a48817036a)) (q (w 0x69e0d988410fb2 0x1e943788a2b0089 0x20d415282bd02a6 0x171c77181c306d2) (w 0x38220dac2810896 0x11dc4cb85e9013a 0x210c1f281ed8a72 0x6d63ec821f036a))) (q (q (w 0x21040da82e11075 0x21240a488170366 0x1774045830308ba 0x1f6442581a70102) (w 0x15fc0d28582836b 0x1c54007855f1baa 0x1e7c3d089350eb2 0x205c29c85df0f32)) (q (w 0x11dc04588490292 0x17343ec81b31082 0x6d441b8625109e 0x1640d380811096) (w 0x122202cc84b034e 0x17c420884f074e 0x20dc0058059019e 0x16442e141499096)))) (q (q (q (w 0xc0c5fb41a79726 0x6ce4258149077a 0x1fe442080a708e1 0x20ec4d58183075e) (w 0xa1c00781b30a2a 0x212c0a483bd00b2 0x9ec42541b39092 0x6d64258149197e)) (q (w 0x6d2102c2911ccd 0x9ec0a441b38366 0x31ec7af41b59096 0x3c2bc809d014e) (w 0xe7441d814900b2 0xee442183af1082 0xef42e281b31096 0x5260da884b0292))) (q (q (w 0x6ce4d589a50709 0x6d6420884b04ea 0x177404080cf00be 0x20ea040c0591336) (w 0x212c00288410776 0x8a45a6422780b2 0x5b4040884d0a72 0x2e440b821f0292)) (q (w 0x2b6a113c22700b2 0x58c114c7f918f6 0x21040a48059158a 0x89c41b884b050e) (w 0x8ac23f82288457 0x20442681491082 0x212c1138837050e 0x1c143a582e10453))))) (q (q (q (q (w 0xf2c040884d06be 0x8ae02c802d0292 0x2d342c0820d0571 0x1c1438a8b3d0a72) (w 0x1d2c3a68843123e 0x210411489a50e92 0x20442688390e0e 0xb40a483cb06a2)) (q (w 0x89c41b828700b2 0x31ea106c22b1096 0x21341138837012a 0x8a602c81490102) (w 0x8fc0b98e1f0ff1 0x3c79e884f0452 0x14e41708841134a 0xd4410688170522))) (q (q (w 0x21340a480591096 0x89c41b85770102 0x8365fb884a82e7 0x212c114cc7b1779) (w 0x212a115c227106e 0x8fe0b9883b0446 0x213429c83e50e55 0x34b2121c0590102)) (q (w 0x1712134c5cd0af6 0x8ac1218841087e 0x20ec425823f1086 0x89c41b827b02e6) (w 0x254442441739096 0x17a113c84b02e6 0x212c02c80cf0452 0x34ec6574229836a)))) (q (q (q (w 0x29c726872d0cc2 0x20ec016822902c6 0x1640da81491ade 0x205c0b988491096) (w 0x113467e4227844e 0x212c113820d0a2a 0xfbc0b988490292 0x33c0da805f000a)) (q (w 0xedc3cc417380b2 0x21240a484770bc6 0x213c2e6827b0116 0x21340b9884b0c4a) (w 0x6946e441b58102 0x205c2af8ce71b12 0x2044268d09001e 0x212c0b9808b1092))) (q (q (w 0x69404a883a834b 0x52402c87f908fe 0x22c4248081109a 0x5cc312884f04f6) (w 0x312c42581b51082 0x1fe20d2c1b51082 0x14e4676803108fe 0x5b4040845d109a)) (q (w 0x33c02f88410292 0x5cc0458849188a 0x20dc02c80b9102e 0x9540794059834a) (w 0xefc2408193132a 0x1094200405f879e 0x22e1fc83b48103 0x2e634d86c30f31)))))) (q (q (q (q (q (w 0x40a076c0ed06ed 0x5bc0af40f38d62 0x57e26d85808293 0x367a0b7c78f1745) (w 0xf2c10a853d0242 0x5660ba815882e7 0x443ba84b104c5 0x142c0fd8ba70ada)) (q (w 0x682008c01d0a1e 0x7f428641a583f2 0x7f62578ab2836b 0xb5a106c2b70901) (w 0x11ac20b83eb017e 0x6ec2fa4227868a 0x8ae1d785c48453 0xd14198819101e9))) (q (q (w 0x17cc162805881eb 0x20520c8c52d0a7a 0x1d3c65987d5196a 0x146c4e8872f0e4e) (w 0x3c7c3cc879f0f46 0x11dc17085df1002 0x8fe29c8291100e 0x90e4b78037001d)) (q (w 0x174636802901e1 0xf2c1a2819b065e 0x2f2c66e880909fe 0x3c4d288010faa) (w 0x2054312823109ba 0x1c143ac87150486 0x1e7c3d0872f126a 0x96463d869b0f32)))) (q (q (q (w 0xa443ff87b7047e 0x204c2e985391022 0x11bc01d405d94b6 0x25fc3b78935078a) (w 0xcc458183e50eaa 0x2f2c1a2822b100e 0xa6c00788011012 0x174c02e83bd008e)) (q (w 0xa4452d88130a72 0xee0d187ff1022 0x8aa02ec0f30341 0x65c0bf40f1877a) (w 0x33b20bfc5cd08ee 0x326a0cdc47f02ce 0x53c01f41a183ce 0xc2a0bbc06302ee))) (q (q (w 0x23c12941e7893e 0x90e29c8b4c847f 0x31b458f8459044d 0x2d2a13bc5b7068a) (w 0x2eec4b6427d84f6 0x16dc1a2872f126a 0xa9623b85de8503 0x1122155c3b90b81)) (q (w 0x10ac1df841b06c2 0x36b2157c3cf0802 0x3e215ccc53081a 0x1f7207cc2b90842) (w 0xe6449242b981b6 0x47c27f89550332 0x265c04e826519ba 0x1d643d286ab04ea))))) (q (q (q (q (w 0x14e42e985df0f3e 0x7246d487fd02c6 0x36c3ee886b0f7e 0x104233857708ba) (w 0x15215ecc1d10fe 0x10202ac2b308c2 0xb16684886d012a 0xa2c162848b0ff9)) (q (w 0x15400382bd1036 0x307443f80db0fba 0xb16145893a857b 0x174c29c8d770209) (w 0x1fbc3ea81670fe6 0x1884196848b058a 0x41615e8055000e 0x5400180fd0235))) (q (q (w 0x1e941358cdd0d56 0x2740b385d30d36 0x1c0e48467132e 0x20c43dc881d00aa) (w 0x414310882d0fee 0x243eb4003857a 0xc16381d50013 0x1f52001c105057a)) (q (w 0x87c29c819b1d16 0x5474587f2802b 0x5474587ee802b 0xc400182bd0c42) (w 0x4162338cac802b 0x3f44ce864f06f5 0x2740aa811b01fe 0x87c6308997001e)))) (q (q (q (w 0x1ba435388930fa2 0x1bb438a86eb0d72 0x5b4233881312ce 0x25bc3314105820a) (w 0x178c3d286f104ea 0x540828deb0ba6 0x15400380030062 0xaf400584670c42)) (q (w 0x27455388a88007 0x198413a89971a92 0x20cc2e985e30f4a 0x3642003c00b0142) (w 0x14e413440159b16 0x416074899480ab 0x11f2001c00300b1 0x2c020426987ba))) (q (q (w 0xd446842bd91f6 0x96e0a8825a858b 0xf4425984b705d9 0x160216cc55f0796) (w 0x1fd20f9c58903e6 0x1f5a06fc00b01be 0x1f84188821f1452 0x1e8c378874f0132)) (q (w 0x1f740b382e50f4a 0x26406f87ee8133 0x9fc3eb40998fba 0x37e29c8ced043e) (w 0x264214868d0fe1 0xe2204cc3030fe2 0x282402c42e58846 0xbce50c805885db)))))))) (q (q (q (q (q (q (w 0x1f5217ac3db00b1 0xc062338479146a 0x1f52185c47b0495 0x1f7411580310132) (w 0xee204cc27505e2 0x1f9c65780cd05d6 0x174c13a85c50132 0xbfc3da87df0fe6)) (q (w 0x2663eb82fb0fb6 0x6f407d80ab06f9 0xfa414f82a107fa 0x1b6c32f85af0b56) (w 0x2ec43aa875d1a86 0x38143ea87e70662 0x92c0cb846700ce 0x1f5c04c8d7500b2))) (q (q (w 0xb443da87df045e 0x1c417d87db05fe 0x183a033c58f12aa 0x152c2c58389085a) (w 0x26623d83c30496 0x10b41e1858d0c1d 0x1d52055c54b0712 0x1f9c07dcb030502)) (q (w 0xaac1d787e10fd2 0x2ac22487f1073a 0x10b4007852d0132 0xf0c09d854b0712) (w 0x12143ee409988f6 0xf0c04c87f50016 0x11ec1d58a808133 0xeac1dc89aa8157)))) (q (q (q (w 0x1fa407d800e8277 0xeac3fa853d0276 0x1fbc05587dd0016 0x9d469540998132) (w 0x1fd404c87e1073a 0x26605587dd0016 0xeac04c84890fcd 0xb2423d8a488133)) (q (w 0x2ac3ee800b0fea 0x1f7204cc09900b2 0x17c2055c7f50016 0x2643f8413b88f6) (w 0x8be29e87908133 0x358a14fc2c30fb9 0x6442c942a1842a 0x393c3f484290fce))) (q (q (w 0x146c2af87e10796 0x18bc4f58bf5001e 0x1fbc04c800b0fba 0x6463f8827f1e56) (w 0x34c202dc2f100b5 0x3cac0c887f505d2 0x1ea155c7f104fe 0x294c18087d502ce)) (q (w 0x16c3ee816b0fce 0x12ac04c87f50c32 0xb443f8827f132a 0xbf471b81910556) (w 0x6443fa86190556 0x16e3f8827f1e56 0x1e0c03dc2c900b1 0x104a0c8c77f13ae))))) (q (q (q (q (w 0xf2439784591af2 0x1d542b0855914e6 0x1e0c150853d045e 0x1f7c0c882c900b2) (w 0x1f5c3f880990f6a 0x1f9c1f28ee100b6 0x10fc12c829f0fd2 0x1fbc02d85210866)) (q (w 0x9d43f885c50b86 0x9e42f8405b8fe2 0x2c9c2c58419029e 0x26ac48e8d310c26) (w 0x8be1c2844c8323 0x1064307858b00cd 0x1f840c8822f195e 0x1fd448e89ab0a2a))) (q (q (w 0x16c3f880990016 0x16c6ab87dc80b7 0x18bc055405b8fe2 0x16c00740678c32) (w 0x116a02dc7f100ce 0x1c82033ca811d2e 0x156448d40ab848a 0x91602d87f28323)) (q (w 0x228a0efc1df00b1 0x1cc46e86ff156a 0x1443d83bd1bc2 0xa7e3f780a705f2) (w 0xa7c393879f1b5d 0x378443d83bd1ba6 0xa7e47b87ef000a 0x1fba155c2f902e1)))) (q (q (q (w 0x1bfc06142c981d2 0x1ce420a40c385f2 0x3f404f83ed0136 0xbe4082409b84a2) (w 0x359a061c2c50186 0x33c155880f053e 0x8cc0f040fd8186 0x2c0c296854500b2)) (q (w 0x228c72687291242 0xaac407830301fa 0x3f66ab88f90186 0x142c30480ef06b1) (w 0x24d436c8543082a 0x1c8c3948b0f0e5e 0x12417183450662 0x2d6445183e516c6))) (q (q (w 0x3f414d804711ba 0x1f346ab88f90906 0x3c05383ef05f2 0x33c155880f053e) (w 0x39ba024c2c90186 0x14b414085f10e46 0x23741f280fb0662 0x28f455488d11146)) (q (w 0x23e46f58129001e 0xcb43f7800b05f2 0x30e024887b057a 0x3be1fa82810e45) (w 0xf341f2833108ee 0x2aa42e288a311ba 0x1fbc17c800f147a 0x12443d82bd065a)))))) (q (q (q (q (w 0xe4400840fd8186 0x18241ac8b030056 0x1b64490879f12da 0x1ca4393872f126a) (w 0x11dc19883f50e46 0x223c451834507ca 0xe9c46e8b590186 0x3b8c02482bd01fa)) (q (w 0xcb43f789cf069a 0x12415e82f910f6 0x3a2c4684011801e 0xaf419687ef0022) (w 0x23dc008c04910f6 0x12668780588057 0x21ea061c96500b1 0x2ef447b40fd98b6))) (q (q (w 0x203c0198058820b 0x1fbc08282c1057e 0xa6c46e8cfd079a 0x23ec15e85cd077a) (w 0x3f2082c8f711a2 0x234416e87ef000a 0x30a207ec8f7020a 0xc3410981d703ea)) (q (w 0x1bc4369874f12f6 0x70c3d287a311ba 0x65c16781d3052e 0x1f340e480610a8a) (w 0x1fbc47c802b105a 0x21ec4078167000a 0x1c44aa8044820b 0xcd44f4892311ba)))) (w 0x1aac4cb84ff013a 0x1f342e98c930f4a 0x1d64015882d111e 0x11623b8b330f3e)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,58033051464416525168123929),(1,636378258511966424875196489772),(2,5704785945),(3,345768261901630399104631821988187483643929),(4,1148510274157289512),(5,1040449),(6,9887797121270665052173),(7,102),(8,136905305170032),(9,170161456337580556350720335869321115049990),(10,9187446939738585890985),(12,17181605972),(14,196820501061639),(15,2031656),(17,39187828548726293427420721648271456447670037643270),(18,1531277205324800020),(20,12101501001654193037329),(21,16107511920),(23,17181909145),(24,17114505373),(25,37783433260371046685712409),(26,1121528812595060820),(27,38388006967746290587754541),(28,1139547061073166509),(29,7121204406558403289116),(30,572025879736934438),(31,534850550051423522048869318800),(32,136902083477568),(33,12581251468755078930464),(34,23295459114434978586551191329084522749977321275421),(35,9445854472559773687904),(36,12550864940),(39,262466260354309242285340016644),(40,195721458720804),(41,9335047913926361940008),(42,38388006967746292936835159),(44,1409068),(45,16979787800),(46,1697280620208863707142),(47,77078356016821338589298784),(48,1080956273908129837),(51,633901772715940611417508642913),(53,1286297),(54,2760987),(55,11678236816),(57,12544348967910376710169),(59,8782521062515531727418118790938648),(60,3800421132488486977544),(61,16980090924),(62,572025878663061589),(63,864777450117832748),(64,990910129817288800),(66,13135234841088794075172),(67,1333127615128870950),(68,139649319157885),(69,72846488400313838470504544),(70,139104396091610),(71,9445732885817342435424),(72,15496206336367933620272),(74,4612194978516493901849),(75,1711436585461579821),(76,139098422247448),(77,292180145990736261702691766291),(80,17047036030),(81,508967235394838564),(85,1517738365204692998),(86,9445732883617782431840),(92,65289926931167550882324583),(93,119861063262405),(96,12483272827),(97,1581100),(98,1302681),(99,14020088508101597437981),(100,9372067478120912896065),(107,34155364520428203168530452),(108,138554371694764),(109,136902083813440),(111,5050778075067594866596254063001624),(113,90673421233555328924459044),(116,12953395353),(117,1148554810351952025),(118,70125667485965818361127048),(119,5192928239088097620316861017694276),(120,1121513418157129824),(121,1328587180855132166),(122,77380586971756160294191177),(123,1153054008711544985),(124,995415372738592796),(125,77380660781259249496531017),(126,1080980467190988896),(128,1153060609002578073),(129,1783450743219552262),(130,347129889992138718146174400982803184001069),(132,262470492258837264976979705860),(133,4612122900029856096285),(135,9187446939737579135126),(136,20771154991296783228054250430444765190),(138,102761830983068565259853837),(139,1148536116775272544),(140,1121517267924459716),(144,231454781317161),(145,131957301927981),(146,115464000900497403604779055),(147,562985690569449480),(148,9408979025201089413273),(149,1703910595355922362887173583192068),(150,139652205051969),(151,4612194978514614951965),(152,126033542226579852972163091),(153,1441205211434975261),(155,4686035998007800078361),(156,17114292381),(157,140754468831328),(159,633902377326455909165225680992),(160,117658549944471),(161,69826572034089),(163,999920078253449367),(164,12987016787981905698833),(165,140753663172795),(168,103908144267292),(170,85837127659277656353087508),(172,95668317429856),(175,111225344864161881580626013),(180,70617529455782934191462836542262870020),(181,1153058408234655913),(183,279807092827433378072276271129),(184,12953518237),(185,508960089106128937),(186,88521357631584),(187,552186546895105717958692036761),(188,95668317397088),(189,106113677910112),(190,563017029804990505),(191,38388006895678801683259433),(192,88521223315552),(193,1153054008711290976),(194,119307279974472),(195,88520954880096),(196,106113677860960),(197,633902376256405123706752606304),(199,864779649611399265),(200,18777597042972909904876085382566100998),(201,1153060608667197536),(202,17114800315),(205,4612172460517820334109),(206,15237839337042702377063),(207,17046683688),(208,4612122903328390979609),(210,161632437469223),(211,77380661416342670372438176),(212,1148554810352017592),(213,1878069770264944660),(215,29017319088586640263872516),(217,140754200207544),(218,1612353544697405487),(219,106389641527147772022104093),(220,140754200223897),(221,139103053717532),(223,562996687564808221),(226,1581213),(230,13135432902703831162916),(231,76775644946564615068459036),(232,9445881516150320857160),(234,136903493386393),(236,12885819456),(238,22065294563944483340419097),(239,103365905317932),(241,1148554810352140489),(242,1148557009912242360),(243,1139543211171750081),(244,65289410742100056613847109),(245,72844901930778955745534048),(246,9187041560789695242322),(247,140199545086105),(248,1751925545827958790),(249,1657386792527724591),(251,17114267792),(254,14093884494345342296155),(255,1153058408234418272),(257,1080967824954851440),(258,9445854494552153923753),(259,12986944723789992402969),(260,1765436344710070278),(262,1153060607123480672),(263,96721998497868477521854496),(265,90673421170501635002310673),(267,1153058409912008857),(272,111225861386506744732852297),(273,1153058408234557624),(274,115464000900485858732531741),(275,31240913386211602475054680489399876459901076242438),(276,1153060607123488796),(277,1153058408100200544),(278,6789086412451856220184),(279,9187455947487663292513),(280,1148554808472969409),(283,10920981423135710715909),(284,139100905013306),(285,13577366650331427348521),(286,1711436585126076507),(287,9445881505704826306656),(289,13577366650332568428592),(290,10201563160),(291,122608298713244),(292,1080969475564863656),(293,1148557009375559900),(294,1080969475564830879),(295,77380144776888824685133920),(297,140754602934416),(301,828743699592069148),(304,140202699350172),(305,1769972933713297474),(308,77380144776882227078439008),(309,68727060594747),(312,1878069769794723860),(315,32704912716532647157683723110492196377626209812486),(316,1004424227301081185),(318,17114800321),(321,32039854976032446888329220),(327,1441187618846138397),(333,1153058408234492000),(336,1657386792661655593),(337,4612194975768184725545),(338,14020088513050138386517),(340,4612194975767178117152),(342,117660496150680),(343,77078356025829638228484192),(348,136902083084312),(349,1153058406153789536),(350,1144051210657464432),(354,1121512868400726100),(358,140204712902849),(363,262470491963644309505084358662),(364,59485528969582654300809245979098554374),(365,1711436585461309485),(366,140204443902048),(368,563012082338537545),(370,121510666346592),(371,945892580172179116144766713887),(373,309521885637894511319193034758),(374,16980049964),(375,114857251103383390482341972),(377,16979755052),(378,9445818464105128927276),(379,3984960638517342969878),(386,292758717542432776),(389,1148557009375559776),(393,37783433377453641612632089),(395,8855392024066247000113),(396,85837312243812533516058644),(397,13134590733973237112873),(399,26296571754015242508697604),(401,139104932790368),(403,1612353545167495235),(404,3911101602428839051268),(406,140199074471961),(412,11953868503918762827780),(413,5050500750201817259936326684508185),(414,4612235504316070600733),(417,4612235504314191519773),(419,179226167279687),(420,3578997151557035933713),(421,3911115107729693360134),(422,1638599),(423,1753287),(426,77379443782599625682813024),(427,12654975394655268053024),(434,59485244978701538780160248880436396036),(435,2804112281281264459785),(440,277327586008310771481005129734),(442,9445872496306279850184),(444,32039854976030797620887556),(449,37783285803525795109011526),(452,1786060),(453,1153058408100274272),(455,85837127659278206108901395),(458,77380144785897674012991584),(459,14295769241),(462,136903761928288),(463,119311307448416),(464,140754199715936),(465,7969952807729568678041),(467,141304358969440),(469,141304224751712),(471,136903762026592),(472,106114550341728),(475,1860087809697595505),(476,136903762042976),(477,140754200207561),(478,141303955857504),(479,141304359002208),(481,141304224686176),(483,1531274456545771597),(486,136903761535072),(489,119311307055200),(490,12396716465226405969936),(491,1139532215987470420),(492,132505178579040),(494,132505178546272),(495,114912455172192),(497,132505178087520),(499,141303956250720),(505,55615273684231053514563669),(508,141303418986592),(516,122610379333728),(520,121510330343520),(526,141304358903904),(528,139103053652064),(530,119311441764448),(533,140202699579488),(534,140202699612256),(535,140202699120736),(536,119311441272928),(538,122609976205408),(540,119310501748832),(541,121510733455456),(542,139103053766752),(546,122610245099616),(547,9445723876418527690848),(548,9445732885817342951520),(550,8006850814871858249825),(551,9445732885817342558304),(552,9445732885816805687392),(555,1144036915529629793),(556,2150175607069896720337866078683142),(557,8154442781860312612961),(558,9482770506746634436705),(564,279803768465896887926399565853),(570,140754468438112),(573,16980353120),(576,1153060607123488864),(579,9445818439364976771168),(580,140754200207456),(605,140754200223957),(619,1144036915530088606),(622,1148554808472903833),(669,195720653742157),(697,16108085422),(700,4169428079254438486036),(702,29319919527918515347783700),(703,195721459277860),(713,4169459615996702228553),(763,1153060608935428268),(802,25390246441303524050518020),(803,402910274813403923555219794054312712437766),(804,1769950938648330244),(805,12987016787982039982112),(812,27985281060),(814,3481897),(815,3514709),(816,3547417),(823,3219725),(824,9924726655810712150020),(833,15680281962288046235690),(838,16711860376),(842,3449113),(845,208915598884977),(851,3416349),(853,3547421),(855,55615273738284695477387367),(860,3449129),(861,140754200109209),(864,3186987),(865,124829560836994051875938407),(870,3416365),(873,3547437),(876,3481929),(877,3383611),(879,12987079838376621940768),(888,3547457),(889,136351992455212),(894,3252551),(895,1121514518205628585),(900,3514697),(905,10920688689159931633669),(906,3481969),(915,3449173),(919,3383639),(935,3514721),(939,23891640387),(940,3449189),(952,85838345315541998721253396),(955,13577312598339336282157),(961,195720653414441),(965,36876037919385275385397268),(966,1121528261026644032),(970,195720317870121),(980,76171514163677233965932569),(1041,76473745415943099095777308),(1074,1523770),(1110,139104865722581),(1114,12953518138),(1124,195721459277892),(1153,38387896287284599861264432),(1156,139104395952321),(1157,132504104607902),(1158,208915598770235),(1159,990910679572783257),(1163,8191345281054069211292),(1166,17181909224),(1167,3416445),(1169,3166831054731380136533392319818619277612728324),(1172,227806659927735577603628859412),(1173,1153058409979248809),(1176,1253524),(1178,3383655),(1180,140754200363177),(1182,1745049),(1185,140754200207513),(1189,14295728285),(1192,140754200436905),(1194,17114325136),(1198,140204444623017),(1203,11806425149668885504025),(1206,12618036868861838139465),(1211,3383679),(1213,12986944728738130567197),(1215,486432745120645188),(1226,14362804376),(1227,2039956),(1229,2072769),(1230,61146779985817524696903957444972232710),(1234,1153058408234655928),(1235,3137889),(1237,17181909208),(1240,4611992289593348358156),(1243,101716168220736),(1247,12953518253),(1248,12953575568),(1249,1153054008711544992),(1253,1139547611097170093),(1254,563017031214563376),(1255,1121506820483260569),(1256,136902687924377),(1257,16980123832),(1259,3416421),(1261,4169401056556357099561),(1263,1148554807130562720),(1267,9445881520547897548984),(1268,4612235510914080219156),(1269,1139547609419489464),(1274,140200686059670),(1279,208915733127213),(1281,14295572633),(1287,140754468634821),(1300,136903694819497),(1301,1441256888481480736),(1305,16711647401),(1317,37782916796572980434305056),(1322,1540265),(1325,16980123817),(1329,139104865165340),(1333,12618104422856248696854),(1336,208915733127276),(1337,13577312604388260847633),(1339,140204444418241),(1344,140754468700353),(1350,1139531116543770772),(1351,37783101264002722010832921),(1354,14429913241),(1355,16712007896),(1357,38387564200843729930059784),(1359,1135008271435792470),(1364,1153058408234418329),(1365,1153058408234492057),(1368,1531271707766628372),(1370,12544222866020493402132),(1378,12987016787981905764384),(1386,2398292924906760044552),(1387,21542830116),(1393,572019281995604009),(1399,4612194984565083340848),(1406,4612235508165166907412),(1409,195720318197833),(1410,1531291499445788692),(1411,140203706269883),(1412,12544348973407935283220),(1416,25569361956),(1433,1711436584387567645),(1438,12101528030949210136584),(1442,12618104424505784590406),(1454,1148557009912398008),(1455,14647012054643261980678),(1456,208915598639149),(1457,1531274456680013844),(1458,77378373745322217379725465),(1459,9445872496856035664072),(1464,12953297049),(1465,1657456062095818800),(1480,1477227411921223688),(1486,1157564209166270528),(1487,1531274456545304595),(1491,2576128492272046993798200480104454),(1496,195718774595620),(1499,14093884496544566927422),(1500,1153058409912271016),(1502,2039996),(1507,12544222866021097381913),(1508,279807093454676733519435530269),(1510,117660630048832),(1511,136901748400285),(1516,238056615977008),(1521,1441187618846269481),(1528,9187455935386055524416),(1529,119860459208768),(1541,1384596),(1542,14093884496544566927454),(1543,13208440776058034905161),(1545,61146779985815408301875306058614030352),(1562,12953550996),(1563,139100905013276),(1565,12986944728738533384224),(1573,14295769245),(1574,9335119974268373172288),(1576,1441214007528112169),(1581,2089153),(1584,1333091880732401669),(1585,1261112351416066056),(1587,12953297044),(1590,13208400243661657137222),(1601,1441187617638129681),(1606,1144020418157330460),(1613,11806353092075116109849),(1614,1711436583582261277),(1616,12953542825),(1632,12987070831177568526368),(1640,195721458720809),(1644,4612235519711716933712),(1645,14093884496544365551703),(1646,68727664943140),(1647,68727664386089),(1655,1253526),(1658,990910679573168328),(1662,140754200232129),(1663,3984911097821124657172),(1668,1121513418694000809),(1673,1121518367436087494),(1674,1121501870868135980),(1683,89464679944441726964629529),(1685,1148557009912266936),(1687,9482747966750614061140),(1690,11806425167262682259481),(1691,14362681496),(1695,2039998),(1697,414377900465791012),(1699,16108085439),(1700,1121528812662235320),(1706,131957033074761),(1707,16980582593),(1708,35667481138247558564020294),(1711,1153058409979388057),(1715,140754200109225),(1716,136905372795073),(1718,1612349146651091017),(1720,1157562001888378944),(1731,37783101313559911507296285),(1738,229256563367977),(1742,980554900165229981190756499462),(1745,119309360898197),(1748,14295605405),(1764,4686036006804967358502),(1770,1612358493171146790),(1771,9482747966750479515712),(1776,1157562001754292288),(1781,9482747982143776850032),(1782,1121506820483260568),(1785,17114292408),(1791,1121512865984577580),(1792,1153060609472503996),(1795,77380144830929271703249072),(1797,1153058407294894249),(1800,1121528813937238200),(1803,139104865165356),(1804,1896116604367446089),(1807,37783101313559911037378585),(1820,37783433354947741056475161),(1822,136905372475561),(1831,4685981958111478079561),(1837,1657386792661671981),(1838,10331316198088093409288),(1839,140754468700347),(1841,9335174018563144925248),(1842,76171514163694828769681433),(1846,534845713204154156849660764196),(1851,66498742336049359281422377),(1852,1860047126156468294),(1859,12617752729),(1860,4612235508165166833709),(1863,1157561452132696160),(1867,140754468577468),(1874,12483289211),(1876,572025879736934448),(1885,16711688380),(1894,1148557006153941176),(1900,140754200232089),(1903,905319193217540233),(1906,140199075192976),(1913,1153058408301600921),(1919,64685353525544478472675368),(1921,76169705905361606656303176),(1933,1540295950055694343),(1939,1761433),(1941,1139547611097137321),(1942,136351791128662),(1943,1139531116745236680),(1945,209465354068009),(1946,69827377340457),(1958,1139531665762648237),(1960,12987016787981436035104),(1970,139104932307092),(1972,1333101226849804296)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2295113 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x223c3e6801311b9 0x1142998a950ba6 0x41402c82b310ca 0x2ef400287ef051a) (w 0x203c0b388f711f2 0x234447c80fd10f6 0x21ec00287ef00d6 0x20b2009cc5b11a2)) (q (w 0x173423b802b02fa 0x4164df8058808b 0xaf447b8287008a 0x23e407e801311f6) (w 0x162009c8f711a2 0xb1c02c4045857e 0x74e11a80588387 0x1620f0c2b300b1))) (q (q (w 0x72416741f58a9e 0x8d60e485548467 0x162128c9df00b1 0x72412442819b52) (w 0xa5e4e580588493 0x36201cc03900b1 0x72418b40d98392 0xaae7a68058853f)) (q (w 0x17da02cc18b00b1 0xac10b418b8392 0x17ec6ab82bc8393 0x350a159c8f711f2) (w 0x228c4078479032e 0x23741f28ed90896 0x20b447b828d1552 0x80c74342bf8056)))) (q (q (q (w 0x80c15f82ec8407 0xacc6f588f9051a 0xb0c766420391ee 0x1fbc002887b0f1a) (w 0x23e415988fb0406 0xebc202420391ee 0x21ca15fc411016a 0x2e44ca42c7825a)) (q (w 0xaf416383af001e 0x9d42e683e7077a 0x1e642e683b68173 0x34543fe80b9193a) (w 0x220406d887f04ea 0xf9c1de82bd0756 0xfbc064812c8173 0xeac00589010112))) (q (q (w 0xc4c40a42c98172 0x235c05982bf0fea 0x22441985d30592 0x265c05c800b1202) (w 0xf9c1de82bd0756 0x2e602488648113 0x11d2044c2750112 0xf3409642bf80f6)) (q (w 0x412164c22b0b8a 0x14e471c42cf84ea 0xebc3fe88750032 0x17344d58d150772) (w 0x10415c82bf10fe 0x22413a82c91102 0x1641284089859e 0x2241d38287008a))))) (q (q (q (q (w 0x21d471c87fc80b3 0xcbc1b84251800a 0x10b409f42bf817e 0xf9419880ee827f) (w 0x1fa43f0800f01df 0x9d42e283b9073a 0x143f987d50906 0x70c03d83a70032)) (q (w 0x2241d383a1177a 0xee429c825085c7 0x1ec43f85d30082 0x2ef40e181e110ca) (w 0xae404483a70032 0xe9c4d5805905c6 0x2241d384890112 0x22610f82a880b3))) (q (q (w 0x94620285bd04b9 0xc12880b30d19 0xd32128c0590c32 0x2a5c3058d1306c6) (w 0x10a408c827504ca 0x16430c800304a2 0x2ef2001c2750366 0x1c15e411980f6)) (q (w 0x2844198303151e 0x3243fa847f0016 0x7840e18865102a 0x28408c8901177a) (w 0xe02c800b0006 0x46c27f83990255 0x6643558759023e 0x1a6c66e87a50f3e)))) (q (q (q (w 0x1041f783510a72 0x1e04e85d30f7e 0x1ec43f809500b1 0x70c3fe82b90082) (w 0x4660018bbd008a 0x171c28d80071035 0xae40b181e110ca 0x1640e187fd08fe)) (q (w 0x21b412a807b10fe 0xc5de80450232 0xc08c886d087e 0xe4cb8bbd008a) (w 0x70c43f80010ff9 0x59c06f400780f6 0x46656b8d3481bf 0x248a064c00b0191))) (q (q (w 0xd940f6412b82ce 0x1a6c1708799126a 0x9ac19b80590ba6 0x83a0ccc04910ca) (w 0x6643db87c702ce 0x1d5c3d286f1015e 0x1644f4853b0a72 0x1e7c4cb809d0eb2)) (q (w 0x12443285d30d36 0x1ee409587f68333 0x9ac19b8199043e 0x1d5c29d8a73001e) (w 0x2bc04e805908ee 0x1e943558539132e 0x1e8438a879f0eb2 0x12443285d30d36)))))) (q (q (q (q (q (w 0xb4c0c8800e8257 0x4d407f8aef0b06 0x11fc3b8821f061a 0x221c403882502ce) (w 0x1aac38a812b0f8a 0x1a6c3d287a10de2 0x27400180590a72 0x21942e98997015e)) (q (w 0x6dc404412b8092 0x6ac4f48749113a 0x4ac009413588ee 0xb3c15c80c90c42) (w 0x1e2a095c0cf0006 0x248c0078337053a 0x46c7a881490532 0x1bc4355874b061a))) (q (q (w 0xf941fb872d0e4e 0x1f44449809d153e 0x4c10f816708f2 0xae443280c90c42) (w 0x204c41880c30092 0xc02c812b11aa 0x46e4cb80af019e 0x18bc30c80c90571)) (q (w 0x7ba08dc0cf0236 0x2c0508ee503a6 0x33c08d82cf0572 0x21cc0038bbc8237) (w 0x4ae00180590572 0xc0028dff016d 0x1fc05b4149932e 0x189409581490fce)))) (q (q (q (w 0x4ae08d89970006 0x4ac09682cf0571 0x2d8a0a4c11b0006 0x1c12c40438086) (w 0x4b40a48105058e 0xc02c811b0256 0x2c1409a400784ea 0xa345548ed90896)) (q (w 0x382c3eb410588ee 0x1c9c08280df0fc2 0xb8404485e90f3e 0x59c23b80050a72) (w 0x644cb807f013a 0x37e02c8003000e 0xf9402480c115f9 0x1f541468aa91012))) (q (q (w 0x11dc0028997013a 0xc003801900b2 0x2e62e980b88183 0x265c03f80df0181) (w 0x37e00180070032 0x1c00c80050489 0xbb206fc0df0006 0x368c76c4105851a)) (q (w 0x1c4cb80df051a 0x229c23c80ee81bf 0x164409890111c2 0x1c00580030032) (w 0x327470c879e81df 0x16423b804910ca 0x12600180070032 0x12ac02481d11151))))) (q (q (q (q (w 0x304138874912f6 0x414009800f01de 0xa345548ed90896 0x644cb809d00b2) (w 0x1260058003000e 0x6a43f080b905d5 0x1ed4001801900b2 0x1c4a887d70fbe)) (q (w 0x1fbc09687f304ea 0x265c03f80df0092 0xc0038019000a 0x16403d829680b3) (w 0x1406f80490fde 0x1c00c899700fe 0x36c05b40498006 0x64024899700fe))) (q (q (w 0xe1678003000e 0x20b2003c1630085 0x5040d3402b8056 0x279a021c27b13ea) (w 0x10a024c62104f6 0x350a021c0490c42 0x25b41e6835909b6 0xcc41a28e6d07ca)) (q (w 0x1d7438487550e5e 0x3ac02140499762 0x1260cb80488087 0x6202cc39d03c5) (w 0x1f8403fc0050912 0xe842bb80430082 0x4fc04640b78c42 0x6411583af0326)))) (q (q (q (w 0x10c0208099000a 0x2e631083a10aee 0x10c020807f0fe5 0x2e431083a10aee) (w 0x1407d87e880ff 0x8ac1dc80190a8a 0x1fc13a800f0b8a 0x188400183a1016e)) (q (w 0x1fe2bb80430082 0x2de3f080051135 0x24a02cc05900fd 0x9d40d4407f81da) (w 0x1fcc00288d48127 0x10a45b383748173 0x26aa060c0930c42 0x24c02c80c1045e))) (q (q (w 0x1400c40938c42 0x104310805b0126 0x962049c5770086 0xc13a80310466) (w 0x3060ca80930086 0x143eb8f330005 0x24c06080b912ba 0x2d8402185770082)) (q (w 0x30405c84770006 0x15dc02080590126 0x188406080190086 0x1660dc88e08087) (w 0xbe310802f0085 0x10e14680490005 0x5fc07b82c300b1 0x104001804311c6))))))) (q (q (q (q (q (q (w 0x15dc0d1802f0192 0x3dc1618f028087 0x10402188a9030a 0x32422584370032) (w 0xbc2bb8ed91286 0x32402040438346 0xbc2bb80430c72 0x2c0cf40438346)) (q (w 0x10c01785770082 0x3bfc16188308093 0x3dc4a181b91066 0x12431c802f01d2) (w 0x322021c00f0086 0x15dc020800b0142 0x5dc0564049805e 0x1660c4890b0b32))) (q (q (w 0xfe031814d007d 0x111c22f8aab09ad 0xfc01783e3015a 0x8142e4805903d6) (w 0x357c02482930312 0x270402183cd07ce 0x8142e4805903d6 0xf346af80490526)) (q (w 0x28201fc04307ce 0xa021c02f0016 0x10c419802d1ed2 0x22a43fa86eb0d72) (w 0x2c01f812d1a92 0x8445154049805e 0x1660b680031a7e 0x16401783e70591)))) (q (q (q (w 0xbc005803f0fea 0x10c41940498092 0x10e017800b0092 0x3992024c03f1329) (w 0x26942e180351aae 0x10431c81130092 0x397202cc5770086 0x18e416189c302a6)) (q (w 0x24e2bb80430082 0x198404981c51025 0x269401a8bb10ebe 0x10c020802d0c72) (w 0x24e00181970aee 0x204c4d58c4b0899 0xd4402c80931aae 0x10c0208639007e))) (q (q (w 0x355c3d440598aee 0x355c45340939ad2 0x18e42e185150183 0x1642bb80430082) (w 0x37e28a85c280b3 0x16601f80590489 0xfc3f98f2b0fad 0x24c41140eb80b2)) (q (w 0x10402c80eb0586 0x3ae79585770086 0x18e4075892b1061 0x1642bb80430082) (w 0x1644a8883081d7 0x15dc02180410c72 0x10c71e804081db 0x79c02040ef8aee))))) (q (q (q (q (w 0x242207bc5770086 0xd407780f700a6 0x3b42bb80430082 0x204a029c05901d6) (w 0x14c6ab86390306 0x1662bb80430082 0xb1401f80930489 0x10c0208053075e)) (q (w 0x18e467e80590aee 0x14e2bb80430082 0x10c020863919f9 0xcc00140598aee) (w 0x1641d782c500a6 0x1f842bb80430082 0x14c45485cd007e 0x60c400889d005e))) (q (q (w 0x15dc02180410c72 0x16611580348067 0x10431c81ff0065 0x2aa019c5770086) (w 0x47c03a83d5024a 0x81c2d785a702aa 0xb145e380a7004a 0x1aac393874f134a)) (q (w 0x1e8c44e86db12ee 0x4dc3cc87a50f3e 0x11fc0b187c11666 0xf5403681068127) (w 0xc6408f84b700ea 0x2e7c66082070dbe 0x1d3c16280a7004a 0x1e8c4d286ab0e4e)))) (q (q (q (w 0x178c44e87a50f3e 0x11fc0b185cd026e 0x28cc40f40258126 0x27fc3cf875919a2) (w 0x9440080030582 0x1f8401788a90066 0x10c0208639007e 0x18e406f80530aee)) (q (w 0x962bb80430082 0x1b6401683451721 0x8143948833001e 0xcc41f2844d07ea) (w 0xd4431c83ef08ee 0x14c2bb80430082 0x238c012803f0fea 0x42c4324033805e))) (q (q (w 0xc625814b102a 0xcc01a8e3d1066 0x10c02080530c72 0x3232019c02f0aee) (w 0x65c67f809d014e 0x145c41980030a8a 0xbc01f87f5004a 0xcc4d282c508ee)) (q (w 0x15dc02180410c72 0x10431c85c300a6 0x102019c5770086 0x1b62bb80431c22) (w 0xa6c0cb807911c5 0x3c419802d0006 0xb14198806d0a2e 0xbc3fa80330456)))))) (q (q (q (q (q (w 0x10c0208639007e 0x2022017c0250aee 0xb41ad83450306 0xcc0c187f68067) (w 0x2c0c3ae8709067a 0x18e4001829b0a8a 0x17342bb80430082 0x3c28b8053005e)) (q (w 0x18e42e180250662 0x1642bb80430082 0x15dc02180410c72 0x11dc74480028067) (w 0xbc01985cd004a 0x2694024403380a6 0x10431c8033006a 0x1f5a019c5770086))) (q (q (w 0x17340128e3d05d6 0x1f7c3da8053005e 0x12431c89a5058a 0xfc2bb80430082) (w 0x18e402481ff0066 0x962bb80430082 0x92017c02d024d 0x111405d402584ea)) (q (w 0xd603d84808067 0x82402581c104c5 0x76c0eb82d505a6 0x1bc436983070426) (w 0xec65087fa807f 0xaea01dc025101e 0xcb43ea8043874e 0xec3fe800b102a)))) (q (q (q (w 0x2aa407a88088093 0xf2c17088130c32 0x2002025c025101e 0x1f54403804b139e) (w 0x1240058815065a 0x1f54501803b0ffa 0x1ff40058815065a 0x205201dc00f0076)) (q (w 0x1f543fe832d0016 0xee01d82950522 0x12629c81970231 0x203c1d38ae31029) (w 0x247401d87f7004a 0x8541a882430a42 0x3c2bf87590f02 0xec3fb8003032e))) (q (q (w 0x3aea025c025101e 0x326c16d87fd02a2 0x171410b839d0faa 0x1e7c3af86f104ea) (w 0x20040cb857f0eb2 0xec3fb80030096 0x2c1a025c025101e 0x24342ab87fb04c2)) (q (w 0x12c31287fd0146 0x1d643cf8ae3102a 0x1fdc0cb800f0afe 0x203c00185410076) (w 0x2c3fe404b804a 0x204c3178619102a 0xec6aa40538096 0x9d4025881316ba))))) (q (q (q (q (w 0x9f43fe4059804a 0x10fc3ea8807000a 0x34ac02c88010896 0x166025881304ea) (w 0x170c2e2839d0a41 0x9d4029803b004a 0x73c21f89ea80db 0x12c4098275134a)) (q (w 0x1b400587fd00a6 0x12e0128059102a 0x148411183f31011 0x1b402588070b86) (w 0x14c0078059102a 0x94407803b04ea 0x12b461d403b9022 0x177421e80f88097))) (q (q (w 0x1094157834c80a7 0xef414d4059822e 0x284668883280db 0x31c3cf87590006) (w 0x1d6001802511f6 0x7542f9812300cd 0x1d448082c3173a 0x44c00180250606)) (q (w 0x1d61de83a080cf 0x1d40338b710075 0xa1c0b8803a80cf 0x2402049c8ff00f3) (w 0x9447d862f025e 0x2ae05088330006 0x37e012812f11f5 0x24c06f8d571201)))) (q (q (q (w 0x23fc00180a11066 0x11b40aa81c68127 0x42436081f1013e 0x7ec29486f50c8a) (w 0xa840eb82130672 0x31840e68503010e 0x140cb853d0eee 0x1ba44eb86cd0d4e)) (q (w 0x1bb438a86eb0d72 0x1f4c06fc2150266 0x9447d8003112a 0x2204050883311fe) (w 0x3d9448040eb8126 0x3ac01d80b50092 0x20cc0498881025a 0x9447d80030142))) (q (q (w 0xc8a024c0cf11fe 0xe4c4d84093875e 0x1c4c11d8647035e 0x314418889671a4e) (w 0x1ba435b877f1906 0x4b404989011b2a 0x33c10a87d3000a 0x20cc00181970092)) (q (w 0x23fc01288fb0142 0x29c633803a8127 0x235c45480d7013a 0x171411588e3073a) (w 0x22046b8828700da 0x9447d81970126 0x23fc00180a11066 0x32406d40498092)))))))) (q (q (q (q (q (q (q (w 0x23fc02487f500ce 0xa0401d40498142 0x24e012801e80cf 0xea050c4110075) (w 0x119c23f84030162 0x23242ef832b0163 0x8843bf89d7123e 0x3672064c5390b9a)) (q (w 0x26741a384df0dfa 0x18045db81fd0b02 0x1d3c02a82e70a16 0x6c49a89770e2a) (w 0x37243cc87a10f46 0xcac19280b10bbe 0x14e42af85b30b9a 0x57c2ef401b8192))) (q (q (w 0x25dc3cf87810c02 0x6c27f87550eb2 0x157c2d985cd0a72 0x5600a8d128037) (w 0x24d438a82d90b0d 0x157c2d987990f42 0x11fc487803a80ab 0x6c00740b188ce)) (q (w 0x5f4001401b8092 0x1734058801b0056 0x209200dc0250092 0x117400180e91e6a) (w 0x12400d85dd004a 0x2c77988728037 0x6c4a1801b0092 0x6c1de8ef28037)))) (q (q (q (w 0x12400580da8037 0x3cd4001401b8036 0x3a441240b18092 0x6c22188730162) (w 0x6200dc0490016 0x6c024800b1bae 0x2c1cb82b88037 0x393c47040b1819e)) (q (w 0x2c400d40c9914e 0x154481401b8092 0x8542e68541054a 0x3c571883080ab) (w 0x164a058c00313a2 0xf2c00780e98abe 0xc29e80b1114e 0x1e6414683b68163))) (q (q (w 0x14f405885cd054a 0x33c15c80750006 0x1d600d80490016 0x33c14689d30571) (w 0x1d602480750016 0xfbc009862f0391 0x9403a887b0036 0xe2200dc0490016)) (q (w 0x186435d4075885a 0x2c00280490fae 0x2c641282c31036 0x2dca075c4770bd1) (w 0xb443a686110e2a 0x11e41e58469158a 0x1f5c30c83a102ce 0x207c00280610092))))) (q (q (q (q (w 0x2c440d800b0076 0xc1f782c30596 0x2c641780250056 0x20bc01282e10055) (w 0x29da076c0b11062 0x2aa077c01b0896 0x88c0078a770d86 0x1f5c03988270866)) (q (w 0xec43285d301de 0x1e6414382c10562 0x11dc2f4879f0e4e 0x20c4001802b0a82) (w 0x207c41780250162 0x91c30b40ab81da 0x59c119830d05a2 0x17a43d286f10226))) (q (q (w 0x184418802b0a82 0x2c02480250006 0xea076c82f1036 0x155c076806b80d6) (w 0x1403087d70b06 0x1e8438a80ab1036 0x20c42a084770bd2 0xc012802b0162)) (q (w 0xb743eb4061905e 0x20bc00580050092 0x3b6021801a8157 0x1e7c39380730fae) (w 0x209c24185d30bce 0xac4036803b10ca 0x2ac40d82870582 0x2c4418854100c2)))) (q (q (q (w 0x20bc01280030056 0x1ce507836c80c3 0x122055c93d0fad 0x387c3eb40b198b6) (w 0x12426e86250456 0x3c207ac0250056 0x17ec00d87d71c3e 0xa1c030882501ea)) (q (w 0x20c42a082c10076 0xc012802b0586 0xb7c07940f1905e 0xdc0d281f90436) (w 0x3c3dc803d1d52 0x8c402480250056 0x20c443280f1103e 0x18441282c30562))) (q (q (w 0x2201bc82f0006 0x2c024882f051a 0x8ca004c0371036 0x18441280311be6) (w 0x206c00580490006 0x242ee882f006e 0xc40f288308063 0x206c00580490012)) (q (w 0x184412882f006e 0x962018cbbd0013 0x252c01d40378012 0x186018882e807b) (w 0x21f205ac0b50075 0x10845f940f18016 0xe7c02f40f3887a 0x1661e1801900b2)))))) (q (q (q (q (q (w 0xf4c0c383d708a1 0x1664aa83c300b2 0x2640c3847b08a1 0x25541e18059000a) (w 0x17c448b8c4c80b3 0xf0c07980630aee 0x3cc228815905f6 0xf0c4aa806500b2)) (q (w 0x94a02cc3c30c26 0x1661e1805907c6 0x23402c84090495 0x8fa02cc059085a) (w 0xf0c1c4842d087a 0x17e2a5805980b2 0x19640d80051049 0x17c02c84210495))) (q (q (w 0xc2c2a58075059a 0x17e0c48b6480b3 0xe242a583c30275 0x3ce01280f080eb) (w 0x10f454080590092 0x3a3a02cc3c300ea 0x942bb83f901e2 0x3d605c887e80eb)) (q (w 0x40207bc4910075 0x9bc13340f98c66 0x9bc1fc848681f7 0x9cc4f48f2c8203) (w 0x174c05988d3013a 0x23f449886f310ca 0x7a445241059c2e 0x39c1f28ab107f6)))) (q (q (q (w 0x33bc46f834f01ca 0x234c04e8273152a 0x7dc3cf87270166 0x3c40248c9d04e6) (w 0xec05988d30906 0x1bcc4328931015e 0x30c0828e1711fa 0x365437483088167)) (q (w 0xbc43e40e58422 0x9041fc805e805f 0x39e215804880bf 0x122078c41d0091) (w 0xc469410585f6 0x1ddc32c877e820f 0x4e417741098a7a 0x1d642e9879f10ca))) (q (q (w 0x234429e879519be 0x1241d38619004a 0x234c00580191a5e 0x273c3f3410b820e) (w 0x42c412832d0516 0x42e469800b0092 0x20941778bcf10c9 0x27340cb891f0ba6)) (q (w 0x1ddc1e581090efe 0x18641d3810b1136 0x234414f80191a5e 0xc0c08388d3004a) (w 0xea083c00b0092 0x1d41344109856a 0x45e1ec8e068217 0xaaa08cc3bf0091))))) (q (q (q (q (w 0x94447411b893e 0x943f7411f9122 0x31840b441258fe2 0x197410f8d351a4e) (w 0x10d420f41279906 0x10b402440cb8196 0x1f3c01287cc8257 0x229401288a2825b)) (q (w 0x10e14a8042825f 0x4209ac10710e5 0x137400d4011804a 0x4e61628134826f) (w 0x375a059c0030165 0x4a400d4107820e 0x6e021801a8253 0x22a021c0251c01))) (q (q (w 0x14000408b8482 0x26e05e809a8003 0x12209dcf1b044d 0x186c024413f8c32) (w 0x53630680488293 0x1220a9c5710091 0xbfc0244155899a 0x57e17e804882b3)) (q (w 0x1220b8c3a70091 0x18440244177885e 0x60e309804882ff 0x1220c2c60f0091) (w 0x17ec26b40498c2e 0x6462fd8456830f 0xea057c0af0075 0xb2c01d41938582)))) (q (q (q (w 0x6060c0803a832b 0x43201dc1750075 0x44c02b410d8226 0x5d6089818e80af) (w 0x116a0c6c1130319 0x44c119418f8226 0x66629e82f68227 0xc02089db10d9)) (q (w 0x1041988a9a833f 0xee443a82b9005a 0x67e40d886d033e 0x67c0d2c521152d) (w 0x17340ce419f804a 0x1d541e583ab10fe 0x26ac29e8b030b26 0xa2c020855f0006))) (q (q (w 0x303c1108bf0833b 0x1d543ac89350f02 0x674020853d1606 0x6760cf886d0006) (w 0x15e40cc80d306b5 0x1d743848331068a 0x7fa069c53d1606 0x30dc12b41999ae2)) (q (w 0x9d40cc82e110fe 0xae4053809d0082 0x21fc61b8e62833f 0xff455a82e108ce) (w 0x197c13a819f0332 0x2c0c069875d10ea 0xc020853d0662 0x6760ce82b910da))))))) (q (q (q (q (q (q (w 0x67e0c28d470305 0x6741ce8d711355 0xc5718040834f 0x28a440d41a7834e) (w 0x69e0ce839d034e 0x5d473b85ed1355 0x15443f8195056e 0x1efc2198a291036)) (q (w 0x67400180db07de 0x1565de81a70082 0x176427289a719b5 0x65411c847902c6) (w 0x21d4259807d10fe 0x1042af8bbd00aa 0x15f202ac2b9034e 0x69c0b1847907ca))) (q (q (w 0x67a03ec2b9014e 0x2e740ca807d0956 0x1a0a03ec055004a 0x5d614181c10ab2) (w 0x1e7c3938477078d 0x21d41f2854101d6 0x12b40688a6a8353 0x2a40d481750096)) (q (w 0x174c5848b9f07ea 0x54439787270e9e 0x1e643cf87a10f46 0x150423b80eb0002) (w 0x1043df807d10fe 0x2f3415c81a70006 0x26aa000c87507ca 0x1e52025c19d0866)))) (q (q (q (w 0x1504075879f0eb2 0x206c0258b9d10fe 0x10400084331452 0x1540d3819d0006) (w 0xa9a000c00f177a 0x9fc0cc404b820a 0x1f64db812880ab 0x43c0a78f2f0321)) (q (w 0x21b47278875002a 0x4d4020827f1452 0x9fc2e240158002 0x16fc4ca40a9973a) (w 0x2a45ce807d02d6 0x2e7449c8001026a 0x41dd813480fb 0x2e7403e8bb9173a))) (q (q (w 0x393c244407d804a 0x10400784bb10ea 0x2a603e8001026a 0x4d405483bb10d9) (w 0x2b8c40d40a98002 0x4d421f80031452 0x3c03e80410002 0x540d240d190da)) (q (w 0x3c72788750852 0x2a41d580d106a2 0x409a8041004a 0x1d1c325401580fa) (w 0x116416b872f02b6 0x232411e832f04ee 0x1d7463685390486 0x21ac3b487a30f0e))))) (q (q (q (q (w 0x5443f84430fba 0x10fc4368345179a 0xebc21488750082 0x8c3df8001026a) (w 0xd245e6886b0f7e 0x21b42148875068a 0x110c3ee8041087e 0x8e0008135075e)) (q (w 0x39e43be853903e5 0x5443f80230ac2 0xd1402083af0796 0x10a443a843f10da) (w 0xe0a011c001026a 0xf2c00a887f0ac2 0xd140208bcd075e 0x10a443a843f10da))) (q (q (w 0x4ea03ec001026a 0x2cf422c80d506ae 0xa61a283cb0052 0x1c043978b4506f1) (w 0xcbc19985590052 0xf2c29c897f1ab2 0x8c03e80bd068a 0x110c3ee886b0f7e)) (q (w 0x2f341d7801510fe 0x21d421f886d0082 0x3c00081350852 0x31c05a825a8047) (w 0x9d44d58d7105b6 0x334457187590f3e 0x409a8041001e 0xc011801510fe)))) (q (q (q (w 0x1542e686ae8053 0x97405a8d37012a 0x9d40078a2910da 0xae42a080291036) (w 0x4d402080db0006 0x8c00a887f0002 0x5608282648003 0xd6a011c10502fd)) (q (w 0x39c20f4029868a 0x2145464041884a 0x53c0a34055891a 0x216057825680fb) (w 0x21204ac1930201 0x3c40c240858326 0x494002887c8153 0x40205ec0250aee))) (q (q (w 0xea402c8235008a 0x3460738184808b 0x97a06ac15f02fd 0x6542fa40db8212) (w 0x4060f0804a81d7 0x4161d781711355 0x63a084c3cb02dd 0x2a042f98e970246)) (q (w 0x18bc1618003004a 0x48e05a8c34821f 0x11a09dc39d19f9 0x3b20a3c3bd0522) (w 0x1dc18840ed851a 0x1d7c02840778de2 0x1460cb821100ee 0x3aa000c00110f9)))))) (q (q (q (q (q (w 0x1fc2029c11900a6 0x1de00080050006 0x1dc0a7c0670269 0x54c06a415180d6) (w 0xee01d818100de 0x14204cc0990fe5 0x41447b4153800a 0x1e943d086f1024e)) (q (w 0x49e2a28197121a 0x2d409380db10c9 0x5440a9813500a2 0xbc45240518002) (w 0xec127402f804a 0x49409a80a1005e 0x1442bb8075017a 0x23f2017c15100d6))) (q (q (w 0x14c01780b9020a 0xf2017c06b0002 0xbc3eb80650012 0xbd41c4400980d6) (w 0x113c047818c805f 0xe541c4843b00fa 0xee0738041084a 0xe2405d81f50759)) (q (w 0x5140c6812b0106 0x304a020c24f07ba 0x1d640d681cd0636 0x1e7c35b877f0da6) (w 0x36540b281570f4a 0x65c2418089012e 0x52028c5450422 0x5f42e9886504e6)))) (q (q (q (w 0x4d400480b30906 0xf9408a80d680a7 0xf0405640658662 0x155c100858502f2) (w 0x39c21880d10306 0x1e040ed806511be 0x1d743ac86d30cbe 0x14f40cb831b0ebe)) (q (w 0xf7c28f807e80cb 0x3540bc8edf00de 0x1ca035c43901da 0x147c1a787590122) (w 0x31403585570f06 0x16447b853d0422 0x229421c80b301da 0x84402c88f700ca))) (q (q (w 0x92479380ed0166 0x2405988fd00b2 0x14c07681350002 0x2cc02888fc80a7) (w 0x464078801301da 0x4d4000800900a6 0x2d84090879e80a3 0x1404c80770906)) (q (w 0x4d40028051024a 0x23da028c0010012 0x24f4028405380b2 0x21942ab802280cb) (w 0x247c38a890d0b06 0x1fc44b386e90dda 0x8e29c8489043e 0x3654486810110c9))))) (q (q (q (q (w 0x1fc44b386e9123e 0x8e29c802302e2 0x2b2035c1711d1d 0x9b4066814102ee) (w 0x35b4452839f07ba 0x1ce46f88f700d6 0x10203ac02d18c5 0x60c020c12b05ca)) (q (w 0x1dac3308075114a 0x5840bf855700e6 0x1ac47b803b024a 0x4ac05440758006) (w 0x57c0ac806f005e 0x1de1ca8354805f 0x5346b688a5073e 0xf8c49a802f0aae))) (q (q (w 0x57c183806f0dce 0x58403a82d102b2 0x23dc01d88df024a 0x5fa03ac00300d6) (w 0xafc1ae402f805e 0xb41a2802901c2 0xf74020807680fb 0x1c2403e4041873e)) (q (w 0x8743b587690cc2 0x229403a8d6d0416 0x3c01785570082 0xc47b803b11be) (w 0x4940b0812d00a2 0x1ac004800100ca 0x10624488f6805f 0xb440bf855700e5)))) (q (q (q (w 0x1d7c49a86f1060e 0xec0078cd10eaa 0xbc1088041004a 0x8c092816100d6) (w 0x24000805100ca 0x840b486ec8047 0xc141888027005a 0x3a3c29e8211032e)) (q (w 0x46401a402f82e2 0x4c201ac00311fa 0x13c194831f013e 0x8dc0de81c10c8a) (w 0x1ae40eb81cd0a06 0x1bac03886cd13ae 0xc1c0ee806f0dd2 0x3540bf82d102b2))) (q (q (w 0x14f4108819702c2 0x1f3c44880d111be 0x80407382ac8077 0xec2b9819f00d2) (w 0x219424483ef0aee 0x122447e8053041a 0xd401780350132 0x2640b0805107de)) (q (w 0x2400080650046 0x2441780310013 0x8e00a81128013 0x6e0d1801b003d) (w 0xcc4135801510c9 0x49413f8047016e 0x1404c81a3003e 0x7a00ac1350036))))))))) (q (q (q (q (q (q (q (w 0x540b8801b8346 0x7a00ac0090002 0x5400481a3020a 0x560118a548013) (w 0x8e00180b30fe1 0x76a004c0b10011 0x6c436981f906ce 0x1e940ae83c9010e)) (q (w 0x2240cd82a30d6e 0x11dc6ca80e516c2 0x87c01181970a7a 0x1e941398bd8805f) (w 0x11dc0178b61024a 0x265a017c0230422 0x1d7c3788133015e 0x23f401280130f06))) (q (q (w 0x8c108802f01ea 0xbe00081350012 0xbc3eb8273006d 0xc63cf80c6805f) (w 0x8b201ac93d005d 0x1e542e987590062 0x4942a2827519be 0xd41f780230fe2)) (q (w 0x1fca018c02f0012 0xbc0558031006a 0x684002814e805f 0xc601780010012) (w 0x47c5af8b111665 0x4b4641828f0206 0xe3c3788be30112 0x11fc59987a50d56)))) (q (q (q (w 0x343b8403582da 0x150c16b80ff023a 0x1e94355847f0a66 0xd4104866f1666) (w 0x1bc4641828f17c6 0x4044328b330f4a 0x5b4044812d023e 0x66a006c00908fe)) (q (w 0xc400682110a8a 0x3601780090002 0xc6067806701e9 0x140c0e686710099) (w 0x8436689d703b6 0x34d456a86e9004e 0x23e429e81090043 0x8440b68005004a))) (q (q (w 0x2401888fd032e 0x9e006802f10fe 0xc6006800311f9 0xd647c802511f9) (w 0x224c013803101be 0x24006887f0fa2 0x23da006c061005e 0xf2013c13f0292)) (q (w 0x6540c5402f80f6 0x298c3f840318aee 0x340118031027e 0x23410181348063) (w 0x3ac2f980f70376 0xde0ca85dd004e 0xc600680090062 0xb4402484ab12f5))))) (q (q (q (q (w 0x155c378874f061a 0x1e0c051875f0eba 0x59c0cb8211026a 0x400480230062) (w 0xee006805b127a 0x24c4168809d1251 0x11e40b382790306 0xfc3af403d8012)) (q (w 0x23422a8795007f 0x397c2f888650a5a 0x84446f83e5007a 0x940048167032e) (w 0x80c0628273152a 0xc400485dd026a 0x4b408f80010046 0x3401d8027024a))) (q (q (w 0x8e01d8125127a 0x2672018c0031159 0x1a5438a80dd017e 0x2744b386eb0dda) (w 0x14b401c845505e6 0x5b400780310bf2 0xbc03d821f0012 0x22440028135001a)) (q (w 0x8c00080030f9e 0x93402b81de8077 0x12c232810d00c6 0xc42fc803902aa) (w 0xbc08d803b11be 0x4d4006807b0006 0x42bb8023000a 0x5b40028020805f)))) (q (q (q (w 0x14f410f81970212 0xc9428140218002 0x1ba400b89d701be 0x14f40108133060a) (w 0x5b410f802f032e 0x5e01180010012 0x8603d80031c01 0x26ac21f833b025d)) (q (w 0x65c108800902da 0x152017c0270042 0x11544ca8255007e 0x22b42f8852d011a) (w 0x219401081970422 0x432010c043056e 0x5540c1846502b2 0x8445685f1011a))) (q (q (w 0xbc47b8043056e 0x47c0968027006e 0x140b68135002e 0x33c00680090002) (w 0x6a002c0610046 0xc00f400d8022 0x4a2001c0050346 0x2bc6054017852a)) (q (w 0x37b405b4021800a 0xa2c09a80f505c2 0x8c05a825c8047 0x2400f828b0042) (w 0x8600080050346 0x68c0108011003d 0x5c00f4011800a 0x140ca8a54802f)))))) (q (q (q (q (q (w 0x5c09a40118022 0x860068004802f 0x140d189d1003d 0x9e5e488a48047) (w 0x171460582891b45 0x440048027027e 0x86429e80050512 0x5c01180030042)) (q (w 0x359a00bc0050346 0x140d1801f027e 0xfbc5e480b68043 0x4fc0b58d36804f) (w 0x840138135003e 0x5c006853d0432 0xc00480050346 0x292c07a40178022))) (q (q (w 0xa2c684402187de 0x8640108135003e 0x68c011800d0a7a 0x240b38003000a) (w 0x361a010c0170022 0x8e45288fd0796 0x864011828b0029 0x5c010800d0a7a)) (q (w 0x440018009000a 0x7a001c0b10002 0xef41c5400584f6 0x2c07c81d88013) (w 0x337c00f400d8006 0x9400680350b9a 0x1774101400d8006 0x23dc09b80130272)))) (q (q (q (w 0xc00581d9001a 0x7644cd8034801b 0xa92008c0030016 0x442e685451e66) (w 0x234a00ac0930006 0x7640c980150246 0x5600180250016 0x29432480e30411)) (q (w 0x58c112838f0222 0x1e644bb86db08fe 0x15140cb82130d56 0xc4ff87a50da6) (w 0x54049826f116a 0xc00581d90022 0x34092812d023e 0x37841148018801b))) (q (q (w 0x64c47b80350406 0x48c009401583b2 0x7640c980150bba 0x4e00680030016) (w 0x5600682b30005 0x542e6847f02f9 0xc006802b0026 0x5ec0408186801b)) (q (w 0x36412784490176 0xf740458045073e 0x341fc80590006 0x5607980028027) (w 0x5e08580450115 0x17c0c981bf0021 0x5e0068017025e 0x5c46983d30745))))) (q (q (q (q (w 0xa140068189004a 0xc2e68342802f 0x5c042801100c2 0xe5c4694017850a) (w 0x5401287f1002e 0x3404a8014802f 0x120c0be801e8043 0xc00885cd0042)) (q (w 0xcc0404023804a 0x9e1ee839f0892 0x167c066820101f5 0x242c013818701b2) (w 0x93c224817b0762 0x17342ee817d08ce 0xfe400b80cf0006 0x4c030839f07ba))) (q (q (w 0x54012802311a6 0x6a009c011001a 0x242c08b401b804a 0x10940408cf50196) (w 0x15941a5402787f2 0xd140148d6d0136 0x1c24432802711be 0x119c239814b126a)) (q (w 0x33440be87550eba 0x6c0308523005a 0x5c00185cd0b66 0x4b4006801507f2) (w 0x8c4698013025e 0x3c0088021004a 0x400488f68027 0x3407e80030016)))) (q (q (q (w 0x7a004c0130022 0x3600180090286 0xc00580790001 0x1e645384011801a) (w 0x4e00480030a7a 0x238423c80a7000d 0x1bfc08788d50fe6 0x400280ef00c2)) (q (w 0xc00680110016 0x141de813a800b 0x34001800b0002 0x1e0838018800b) (w 0xc00481430009 0x1845d38146800b 0x86c0e5838d0d06 0x33641938e5b09fe))) (q (q (w 0x33747548c0d003a 0x14f42af85b319a2 0x24d4006800b0002 0x1e7c3ac879912ee) (w 0x2434d87a10e2a 0x1400780030b9a 0x10fc5148060800b 0x22002c005001a)) (q (w 0x14007800315c6 0x14f40748002800b 0x241e5800f0012 0x5652d88a68023) (w 0x400280070022 0xc030800d0016 0x5e52d80c88023 0x10a43618ca11d49))))))) (q (q (q (w 0x14f411080170efa 0x18400880150012 0x2c0008005001a 0x302008c00f0006) (w 0xc0058001000a 0x355c4704005801a 0x1b4003800501a6 0x4400780ed0132)) (q (w 0x34001800b0002 0x441de822b0012 0x2c000800d050e 0x86c02e40078006) (w 0x30340da813d1d52 0x25dc00e8dd5176e 0x3c2d98013126a 0xc00480070b9a))) (q (q (w 0x1c0b98004800f 0x3b44ca40058012 0x4002828700da 0x3cd400680030016) (w 0x2002c003000e 0x1400180c30016 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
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
  intro h26 h28 h30 h44 h50 h52 h58 h60 h64 h81 h90 h91 h105 h122 h123 h125
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u17 := (R u81 Z811 81)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u82 := (R u113 (R u81 (R u65 Z847 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z853 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z856 65) 81) 113)
  have u49 := (R u113 Z2488 113)
  have u115 := (R u121 (R u113 (R u81 Z2529 81) 113) 121)
  have u117 := (R u121 (R u113 (R u81 Z2532 81) 113) 121)
  have good : Claims4 f s2295113 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3968,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u71 Z1175 71),(R (R Z2164 u105 105) u122 122),(R Z3232 u64 64)⟩,⟨⟨Z360,Z4078,Z360,Z360⟩,(R u91 Z1430 91),Z2346,Z3394⟩,⟨⟨Z612,Z4167,Z612,Z612⟩,Z1603,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3652⟩,⟨Z799,(R u37 (R Z1888 u5 5) 37),(R (R Z2880 u52 52) u64 64),Z3828⟩⟩,⟨⟨⟨Z155,Z3988,Z155,Z155⟩,Z1201,(R (R Z2220 u105 105) u123 123),Z3295⟩,⟨⟨Z444,(R Z4109 u115 115),Z444,Z444⟩,(R Z1470 u30 30),Z2373,Z3446⟩,⟨Z679,Z1657,(R (R Z2696 u114 114) u115 115),Z3696⟩,⟨(R (R Z938 u17 17) u27 27),(R u101 Z1933 101),Z2910,Z3877⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4008,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z1226,Z2264,Z3314⟩,⟨⟨(R Z514 u27 27),(R Z4127 u60 60),(R Z514 u27 27),(R Z514 u27 27)⟩,(R u90 Z1538 90),Z2408,Z3517⟩,⟨(R u71 Z736 71),(R (R (R Z1763 u66 66) u97 97) u114 114),Z2768,Z3754⟩,⟨Z1032,Z2011,(R (R Z3099 u122 122) u123 123),Z3915⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4060 u115 115),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u91 Z1373 91),(R u101 Z2311 101),Z3339⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4145,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R Z1574 u27 27),Z2450,Z3596⟩,⟨Z770,Z1845,Z2813,Z3784⟩,⟨(R (R Z1124 u82 82) u85 85),Z2056,(R (R (R Z3180 u30 30) u58 58) u64 64),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3972,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1186,(R (R Z2168 u105 105) u122 122),(R Z3236 u64 64)⟩,⟨⟨(R u71 Z366 71),Z4087,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u90 Z1434 90),Z2358,Z3424⟩,⟨Z628,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3658⟩,⟨Z803,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z2885 u52 52) u64 64),Z3832⟩⟩,⟨⟨⟨Z159,Z3992,Z159,Z159⟩,Z1210,Z2252,Z3299⟩,⟨⟨Z455,Z4113,Z455,Z455⟩,(R (R Z1496 u89 89) u125 125),Z2380,Z3454⟩,⟨Z701,(R u37 (R u1 Z1677 1) 37),(R u37 Z2716 37),Z3712⟩,⟨Z976,(R u101 Z1939 101),(R u57 Z2922 57),Z3881⟩⟩,⟨⟨⟨Z264,Z4013,Z264,Z264⟩,Z1230,Z2268,Z3319⟩,⟨⟨(R u91 Z529 91),Z4131,(R u91 Z529 91),(R u91 Z529 91)⟩,(R u90 Z1544 90),Z2415,Z3525⟩,⟨(R u71 Z745 71),Z1788,Z2773,Z3759⟩,⟨Z1076,Z2025,(R Z3103 u123 123),Z3925⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4064,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123),Z2330,Z3353⟩,⟨⟨Z577,(R Z4150 u60 60),Z577,Z577⟩,Z1582,(R (R Z2461 u44 44) u64 64),Z3615⟩,⟨Z775,Z1854,Z2824,Z3791⟩,⟨(R Z1128 u82 82),(R u57 Z2074 57),(R (R (R Z3184 u30 30) u58 58) u64 64),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z3977 u60 60),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1193,(R Z2191 u44 44),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u71 Z370 71),(R Z4097 u60 60),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1438,Z2365,Z3432⟩,⟨(R (R Z651 u69 69) u73 73),(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z2619 u52 52),Z3665⟩,⟨Z808,(R u37 Z1908 37),Z2892,Z3854⟩⟩,⟨⟨⟨Z164,Z3997,Z164,Z164⟩,Z1217,Z2256,Z3304⟩,⟨⟨Z479,Z4117,Z479,Z479⟩,(R u90 Z1527 90),Z2386,Z3501⟩,⟨(R u7 Z714 7),(R u50 Z1726 50),Z2755,Z3718⟩,⟨(R (R Z996 u28 28) u52 52),(R u37 (R u7 Z1962 7) 37),(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3885⟩⟩,⟨⟨⟨Z287,Z4050,Z287,Z287⟩,(R u57 Z1254 57),Z2273,Z3324⟩,⟨⟨Z547,Z4136,Z547,Z547⟩,Z1553,Z2430,Z3531⟩,⟨(R u71 Z751 71),Z1818,Z2799,Z3763⟩,⟨Z1086,Z2031,(R u57 Z3111 57),Z3935⟩⟩,⟨⟨⟨Z334,Z4069,Z334,Z334⟩,(R u91 (R u90 Z1422 90) 91),Z2336,Z3375⟩,⟨⟨Z595,(R (R Z4159 u60 60) u115 115),Z595,Z595⟩,(R u91 Z1586 91),Z2482,Z3619⟩,⟨Z780,Z1867,Z2841,Z3806⟩,⟨(R u7 Z1137 7),Z2126,(R (R Z3205 u122 122) u125 125),(R Z3957 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3983,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1197,Z2203,Z3291⟩,⟨⟨(R u1 Z401 1),Z4104,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1459,Z2369,Z3437⟩,⟨Z674,Z1642,Z2692,Z3689⟩,⟨(R u50 Z880 50),(R u37 Z1912 37),Z2904,Z3873⟩⟩,⟨⟨⟨Z187,Z4003,Z187,Z187⟩,Z1222,Z2260,Z3308⟩,⟨⟨Z493,(R Z4123 u115 115),Z493,Z493⟩,Z1534,Z2394,Z3510⟩,⟨(R u7 Z722 7),Z1734,(R u50 Z2764 50),Z3724⟩,⟨(R Z1021 u83 83),(R u101 (R u71 Z1988 71) 101),Z3095,Z3899⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4055,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R (R u90 (R (R Z1336 u82 82) u89 89) 90) u122 122),(R u37 Z2284 37),Z3331⟩,⟨⟨(R Z567 u28 28),Z4140,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1562,Z2435,Z3557⟩,⟨Z764,(R (R Z1839 u44 44) u52 52),Z2807,Z3778⟩,⟨(R Z1100 u30 30),Z2051,(R u57 Z3118 57),Z3941⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z4074 u115 115),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u91 Z1426 91),Z2342,Z3385⟩,⟨⟨Z599,Z4163,Z599,Z599⟩,(R u91 Z1591 91),Z2486,Z3642⟩,⟨Z791,(R u37 Z1873 37),Z2862,Z3824⟩,⟨(R u7 Z1146 7),(R (R Z2141 u44 44) u58 58),(R (R Z3209 u122 122) u125 125),Z3961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3969,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,Z1182,(R Z2165 u105 105),(R Z3233 u64 64)⟩,⟨⟨(R u71 Z362 71),Z4079,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u90 Z1431 90),Z2348,Z3403⟩,⟨(R Z620 u5 5),Z1606,(R (R u50 (R Z2564 u49 49) 50) u52 52),Z3653⟩,⟨Z800,(R u101 Z1889 101),(R (R Z2881 u52 52) u64 64),Z3829⟩⟩,⟨⟨⟨Z156,Z3989,Z156,Z156⟩,Z1202,(R (R Z2222 u105 105) u123 123),Z3296⟩,⟨⟨Z447,Z4110,Z447,Z447⟩,(R Z1471 u30 30),Z2374,Z3449⟩,⟨Z685,Z1658,(R (R Z2697 u114 114) u115 115),Z3707⟩,⟨Z970,(R u101 Z1936 101),Z2911,Z3878⟩⟩,⟨⟨⟨Z247,Z4009,Z247,Z247⟩,Z1227,Z2265,Z3315⟩,⟨⟨(R Z519 u27 27),Z4128,(R Z519 u27 27),(R Z519 u27 27)⟩,(R u90 Z1539 90),Z2409,Z3519⟩,⟨(R u71 Z739 71),Z1765,(R u50 Z2770 50),Z3756⟩,⟨Z1038,Z2022,(R (R Z3100 u122 122) u123 123),Z3918⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4061,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u91 (R (R Z1388 u83 83) u89 89) 91),(R u101 Z2317 101),Z3341⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4146,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R Z1579 u27 27),(R (R Z2456 u44 44) u64 64),Z3610⟩,⟨Z771,Z1847,Z2815,Z3786⟩,⟨(R (R Z1125 u82 82) u85 85),Z2057,(R (R (R Z3181 u30 30) u58 58) u64 64),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3973,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1187,Z2170,Z3247⟩,⟨⟨(R u71 Z367 71),Z4089,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u90 Z1435 90),Z2359,Z3425⟩,⟨Z635,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z2615 u49 49) u52 52),Z3660⟩,⟨Z804,Z1905,Z2886,Z3833⟩⟩,⟨⟨⟨Z160,(R Z3994 u115 115),Z160,Z160⟩,Z1212,Z2253,Z3301⟩,⟨⟨Z458,Z4114,Z458,Z458⟩,(R (R Z1497 u85 85) u125 125),Z2382,Z3458⟩,⟨Z702,Z1712,(R Z2722 u49 49),Z3713⟩,⟨Z982,(R u101 Z1940 101),(R u57 Z2924 57),Z3882⟩⟩,⟨⟨⟨Z267,(R Z4014 u60 60),Z267,Z267⟩,Z1232,Z2269,Z3320⟩,⟨⟨(R u91 Z538 91),Z4132,(R u91 Z538 91),(R u91 Z538 91)⟩,(R u90 Z1545 90),Z2418,Z3527⟩,⟨(R u71 Z746 71),Z1791,Z2793,Z3760⟩,⟨Z1077,Z2028,(R Z3104 u122 122),(R Z3929 u115 115)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4065,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R u91 (R Z1392 u83 83) 91) u123 123),Z2332,Z3359⟩,⟨⟨Z579,Z4151,Z579,Z579⟩,Z1583,Z2462,Z3616⟩,⟨Z776,Z1858,Z2829,Z3792⟩,⟨Z1129,(R u57 Z2076 57),Z3199,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3978,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1194,(R Z2193 u44 44),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z386,Z4099,Z386,Z386⟩,Z1439,Z2366,Z3433⟩,⟨Z652,Z1634,(R Z2620 u49 49),Z3666⟩,⟨Z810,(R u37 Z1909 37),Z2896,Z3861⟩⟩,⟨⟨⟨Z184,Z3998,Z184,Z184⟩,Z1219,Z2257,Z3305⟩,⟨⟨(R u90 Z482 90),Z4118,(R u90 Z482 90),(R u90 Z482 90)⟩,(R u90 Z1531 90),Z2388,Z3506⟩,⟨(R u7 Z716 7),(R u50 Z1728 50),(R u50 Z2758 50),Z3719⟩,⟨(R (R Z1017 u82 82) u83 83),(R u37 (R u7 Z1971 7) 37),(R u57 Z3010 57),Z3886⟩⟩,⟨⟨⟨Z288,Z4051,Z288,Z288⟩,(R (R (R Z1256 u17 17) u26 26) u27 27),Z2275,Z3325⟩,⟨⟨Z548,(R Z4137 u60 60),Z548,Z548⟩,Z1555,Z2432,Z3534⟩,⟨Z758,Z1819,(R (R Z2802 u114 114) u117 117),Z3764⟩,⟨Z1088,Z2033,(R u57 Z3112 57),Z3937⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4070,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u91 (R u90 Z1423 90) 91),Z2339,Z3380⟩,⟨⟨Z596,(R Z4160 u115 115),Z596,Z596⟩,Z1588,Z2483,Z3620⟩,⟨Z787,Z1868,(R (R Z2855 u115 115) u117 117),Z3808⟩,⟨(R u7 Z1139 7),Z2135,(R (R Z3206 u122 122) u125 125),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3984,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1198,(R (R Z2217 u105 105) u123 123),Z3292⟩,⟨⟨Z410,Z4105,Z410,Z410⟩,Z1462,Z2370,Z3439⟩,⟨(R Z675 u30 30),Z1651,Z2693,Z3690⟩,⟨(R u50 Z883 50),(R u37 Z1913 37),Z2906,Z3874⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4005,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,Z1223,Z2261,Z3309⟩,⟨⟨Z494,Z4124,Z494,Z494⟩,Z1535,Z2401,Z3512⟩,⟨(R u7 Z723 7),Z1749,(R u50 Z2765 50),Z3733⟩,⟨(R Z1022 u82 82),(R u101 (R u71 Z1997 71) 101),Z3096,Z3901⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4056,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R u90 (R Z1337 u89 89) 90) u122 122),(R u37 Z2291 37),Z3333⟩,⟨⟨(R Z568 u44 44),(R Z4142 u115 115),(R Z568 u44 44),(R Z568 u44 44)⟩,Z1563,Z2437,Z3589⟩,⟨Z765,(R (R Z1842 u44 44) u52 52),Z2808,Z3780⟩,⟨(R Z1102 u30 30),Z2053,(R u57 Z3124 57),Z3944⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4075,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u91 Z1427 91),Z2343,Z3386⟩,⟨⟨Z602,Z4164,Z602,Z602⟩,(R u91 Z1592 91),Z2487,Z3644⟩,⟨Z794,(R u37 Z1879 37),Z2863,Z3825⟩,⟨(R u7 Z1148 7),(R Z2142 u58 58),Z3211,Z3964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3970,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1183,(R (R Z2166 u105 105) u122 122),(R Z3234 u64 64)⟩,⟨⟨(R u71 Z363 71),Z4082,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u90 Z1432 90),Z2349,Z3410⟩,⟨(R Z621 u5 5),Z1614,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3654⟩,⟨Z801,(R u101 Z1891 101),(R Z2882 u52 52),Z3830⟩⟩,⟨⟨⟨Z157,Z3990,Z157,Z157⟩,Z1205,Z2250,Z3297⟩,⟨⟨Z451,(R Z4111 u60 60),Z451,Z451⟩,Z1476,Z2375,Z3451⟩,⟨Z690,(R u37 (R u1 Z1666 1) 37),(R u37 Z2703 37),Z3708⟩,⟨Z971,(R u101 Z1937 101),(R u57 Z2919 57),Z3879⟩⟩,⟨⟨⟨Z261,Z4010,Z261,Z261⟩,Z1228,Z2266,Z3317⟩,⟨⟨(R u91 Z525 91),Z4129,(R u91 Z525 91),(R u91 Z525 91)⟩,Z1541,Z2411,Z3521⟩,⟨(R u71 Z740 71),Z1773,(R u50 Z2771 50),Z3757⟩,⟨(R (R Z1046 u5 5) u17 17),Z2023,(R (R Z3101 u122 122) u123 123),Z3921⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4062 u60 60),(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123),(R (R Z2325 u105 105) u125 125),Z3351⟩,⟨⟨Z574,(R Z4148 u115 115),Z574,Z574⟩,(R u91 Z1580 91),(R (R Z2458 u44 44) u64 64),Z3613⟩,⟨Z772,Z1849,Z2817,Z3787⟩,⟨(R Z1126 u85 85),(R u57 Z2067 57),(R (R Z3182 u30 30) u64 64),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z3975 u115 115),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1189,Z2185,Z3257⟩,⟨⟨(R u71 Z368 71),(R Z4093 u115 115),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u90 Z1436 90),Z2361,Z3427⟩,⟨(R (R Z646 u69 69) u73 73),(R (R Z1630 u30 30) u64 64),(R (R Z2616 u49 49) u52 52),Z3661⟩,⟨Z805,(R u37 Z1906 37),Z2888,Z3835⟩⟩,⟨⟨⟨Z161,Z3995,Z161,Z161⟩,Z1213,Z2254,Z3302⟩,⟨⟨(R Z461 u26 26),Z4115,(R Z461 u26 26),(R Z461 u26 26)⟩,(R (R (R Z1498 u85 85) u89 89) u125 125),Z2383,Z3469⟩,⟨Z704,Z1723,Z2753,Z3715⟩,⟨(R (R Z992 u28 28) u52 52),Z1957,(R u57 Z2925 57),Z3883⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4015,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1233,Z2271,Z3321⟩,⟨⟨(R (R Z541 u67 67) u73 73),Z4133,(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,Z1546,Z2420,Z3528⟩,⟨(R u71 Z748 71),(R (R (R Z1814 u67 67) u97 97) u115 115),Z2794,Z3761⟩,⟨Z1079,Z2029,(R u57 Z3106 57),Z3931⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4067,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123),Z2333,Z3372⟩,⟨⟨Z585,Z4152,Z585,Z585⟩,(R u91 Z1584 91),Z2464,Z3617⟩,⟨Z777,Z1865,Z2830,Z3801⟩,⟨(R u7 Z1132 7),(R u57 Z2080 57),Z3200,(R Z3955 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3979,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1195,(R Z2194 u44 44),(R Z3262 u123 123)⟩,⟨⟨(R u1 Z389 1),Z4101,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1440,Z2367,Z3434⟩,⟨Z670,Z1636,Z2690,Z3668⟩,⟨Z876,(R u37 Z1910 37),Z2898,Z3866⟩⟩,⟨⟨⟨Z185,Z4001,Z185,Z185⟩,Z1220,Z2258,Z3306⟩,⟨⟨(R u90 Z485 90),Z4119,(R u90 Z485 90),(R u90 Z485 90)⟩,(R u90 Z1532 90),Z2389,Z3508⟩,⟨(R u7 Z719 7),(R u50 Z1729 50),(R u50 Z2760 50),Z3721⟩,⟨(R (R Z1018 u82 82) u83 83),(R u37 (R u7 Z1973 7) 37),(R u57 Z3011 57),Z3895⟩⟩,⟨⟨⟨Z293,Z4053,Z293,Z293⟩,(R u90 Z1326 90),Z2276,Z3327⟩,⟨⟨Z551,Z4138,Z551,Z551⟩,Z1556,Z2433,Z3545⟩,⟨Z759,Z1825,(R (R Z2804 u114 114) u117 117),Z3775⟩,⟨Z1092,Z2034,(R u57 Z3116 57),Z3939⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4071,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u91 (R u90 Z1424 90) 91),Z2340,Z3382⟩,⟨⟨Z597,(R Z4161 u115 115),Z597,Z597⟩,Z1589,Z2484,Z3632⟩,⟨Z788,Z1869,(R (R Z2858 u115 115) u117 117),Z3820⟩,⟨(R u7 Z1143 7),(R (R Z2138 u44 44) u58 58),(R (R Z3207 u122 122) u125 125),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3985,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1199,(R Z2218 u105 105),Z3293⟩,⟨⟨Z440,Z4106,Z440,Z440⟩,Z1463,Z2371,Z3443⟩,⟨(R Z676 u30 30),Z1654,(R (R Z2694 u114 114) u115 115),Z3691⟩,⟨(R (R Z885 u17 17) u26 26),(R u37 Z1915 37),Z2908,Z3875⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4006,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z1224,Z2262,Z3310⟩,⟨⟨Z497,Z4125,Z497,Z497⟩,Z1536,Z2404,Z3514⟩,⟨(R u7 Z725 7),(R (R (R Z1761 u66 66) u97 97) u114 114),(R u50 Z2766 50),Z3752⟩,⟨Z1025,(R u101 (R u71 Z1999 71) 101),Z3097,Z3907⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4057,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R u90 (R (R Z1338 u82 82) u89 89) 90) u122 122),Z2299,Z3335⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4143,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1568,Z2439,Z3591⟩,⟨Z768,(R (R Z1843 u44 44) u52 52),Z2810,Z3782⟩,⟨Z1117,Z2054,Z3158,Z3945⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z4076 u60 60),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u91 Z1428 91),Z2344,Z3388⟩,⟨⟨Z605,(R Z4165 u60 60),Z605,Z605⟩,(R u91 Z1597 91),(R u50 Z2560 50),Z3645⟩,⟨Z796,(R u37 Z1880 37),Z2869,Z3826⟩,⟨(R u7 Z1149 7),(R (R Z2143 u44 44) u58 58),Z3230,Z3965⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z3971,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1184,(R (R Z2167 u105 105) u122 122),(R Z3235 u64 64)⟩,⟨⟨(R u71 Z365 71),Z4085,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u90 Z1433 90),Z2356,Z3417⟩,⟨(R Z625 u5 5),(R (R Z1627 u28 28) u30 30),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3656⟩,⟨Z802,(R u101 Z1895 101),(R (R Z2884 u52 52) u64 64),Z3831⟩⟩,⟨⟨⟨Z158,Z3991,Z158,Z158⟩,Z1209,Z2251,Z3298⟩,⟨⟨Z453,Z4112,Z453,Z453⟩,(R (R (R Z1495 u85 85) u89 89) u125 125),Z2377,Z3452⟩,⟨Z697,(R u37 (R u1 Z1672 1) 37),(R u37 Z2710 37),Z3710⟩,⟨Z973,(R u101 Z1938 101),(R u57 Z2921 57),Z3880⟩⟩,⟨⟨⟨Z262,(R Z4012 u115 115),Z262,Z262⟩,Z1229,Z2267,Z3318⟩,⟨⟨Z526,Z4130,Z526,Z526⟩,(R u90 Z1543 90),Z2414,Z3524⟩,⟨(R u71 Z742 71),Z1787,(R u50 Z2772 50),Z3758⟩,⟨(R (R Z1049 u5 5) u17 17),Z2024,(R (R Z3102 u122 122) u123 123),Z3923⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4063,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2329,Z3352⟩,⟨⟨Z576,Z4149,Z576,Z576⟩,Z1581,(R (R Z2460 u44 44) u64 64),Z3614⟩,⟨Z774,Z1852,Z2821,Z3789⟩,⟨(R (R Z1127 u82 82) u85 85),(R u57 Z2070 57),(R (R Z3183 u30 30) u58 58),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3976,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1191,Z2188,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u71 Z369 71),Z4095,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1437,Z2362,Z3430⟩,⟨(R (R Z647 u69 69) u73 73),(R (R Z1631 u28 28) u64 64),(R (R Z2618 u49 49) u52 52),Z3663⟩,⟨Z807,(R u37 Z1907 37),Z2891,Z3837⟩⟩,⟨⟨⟨Z162,(R Z3996 u60 60),Z162,Z162⟩,Z1215,Z2255,Z3303⟩,⟨⟨(R u90 Z478 90),Z4116,(R u90 Z478 90),(R u90 Z478 90)⟩,(R (R (R Z1499 u85 85) u89 89) u125 125),Z2385,Z3495⟩,⟨(R u7 Z713 7),(R u50 Z1724 50),(R u50 Z2754 50),Z3716⟩,⟨(R (R Z995 u28 28) u52 52),Z1958,(R u57 Z2928 57),Z3884⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4016,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1234,Z2272,Z3322⟩,⟨⟨Z546,(R Z4135 u115 115),Z546,Z546⟩,Z1550,Z2427,Z3530⟩,⟨(R u71 Z749 71),(R (R (R Z1817 u67 67) u97 97) u115 115),Z2795,Z3762⟩,⟨Z1083,Z2030,(R u57 Z3110 57),(R Z3933 u60 60)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4068,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R u91 (R u90 Z1421 90) 91),Z2335,Z3373⟩,⟨⟨Z587,(R Z4158 u115 115),Z587,Z587⟩,(R u91 Z1585 91),Z2474,Z3618⟩,⟨Z778,Z1866,Z2832,Z3803⟩,⟨(R u7 Z1135 7),Z2117,Z3204,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3980,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1196,(R Z2195 u44 44),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u1 Z398 1),Z4103,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1447,Z2368,Z3436⟩,⟨(R Z673 u30 30),Z1641,Z2691,Z3670⟩,⟨(R u50 Z877 50),(R u37 Z1911 37),Z2903,Z3868⟩⟩,⟨⟨⟨Z186,Z4002,Z186,Z186⟩,Z1221,Z2259,Z3307⟩,⟨⟨(R (R Z488 u66 66) u73 73),(R Z4122 u115 115),(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,(R u90 Z1533 90),Z2392,Z3509⟩,⟨(R u7 Z720 7),(R u50 Z1732 50),Z2762,Z3722⟩,⟨(R (R Z1020 u82 82) u83 83),(R u37 (R u7 Z1974 7) 37),(R u57 Z3013 57),Z3897⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4054,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u90 (R (R Z1335 u82 82) u89 89) 90),(R u37 Z2278 37),Z3328⟩,⟨⟨Z557,Z4139,Z557,Z557⟩,Z1557,Z2434,Z3555⟩,⟨Z761,Z1831,Z2806,Z3776⟩,⟨(R Z1098 u30 30),Z2035,(R u57 Z3117 57),Z3940⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4072,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u91 Z1425 91),Z2341,Z3384⟩,⟨⟨Z598,(R Z4162 u60 60),Z598,Z598⟩,(R u91 Z1590 91),Z2485,Z3635⟩,⟨Z790,Z1870,Z2859,Z3823⟩,⟨(R u7 Z1145 7),(R (R Z2140 u44 44) u58 58),(R Z3208 u125 125),Z3960⟩⟩⟩,⟨⟨⟨⟨Z141,Z3987,Z141,Z141⟩,Z1200,(R (R Z2219 u105 105) u123 123),Z3294⟩,⟨⟨Z441,Z4107,Z441,Z441⟩,(R Z1469 u30 30),Z2372,Z3445⟩,⟨(R Z678 u30 30),Z1655,(R (R Z2695 u114 114) u115 115),Z3692⟩,⟨Z924,(R u101 Z1932 101),Z2909,Z3876⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4007,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1225,Z2263,Z3313⟩,⟨⟨Z500,(R Z4126 u60 60),Z500,Z500⟩,(R u90 Z1537 90),Z2406,Z3515⟩,⟨(R u71 Z733 71),(R (R (R Z1762 u66 66) u97 97) u114 114),Z2767,Z3753⟩,⟨Z1027,(R u101 (R u71 Z2000 71) 101),Z3098,Z3909⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4058,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R u90 (R (R Z1339 u82 82) u89 89) 90) u122 122),(R u101 Z2304 101),Z3337⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4144 u60 60),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1569,Z2444,Z3593⟩,⟨Z769,(R (R Z1844 u44 44) u52 52),Z2811,Z3783⟩,⟨(R (R Z1123 u82 82) u85 85),Z2055,(R (R Z3179 u58 58) u64 64),Z3946⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4077,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u91 Z1429 91),Z2345,Z3390⟩,⟨⟨Z609,(R Z4166 u60 60),Z609,Z609⟩,(R u91 Z1598 91),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3651⟩,⟨Z798,(R u37 Z1885 37),Z2875,Z3827⟩,⟨(R u71 Z1165 71),Z2156,Z3231,Z3966⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
