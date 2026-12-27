import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2472822 : Store4 := (node (node (node (node (node (lf 2113570) (lf 62126769446959) (lf 8389369947) (lf 3244383)) (node (lf 10805715081) (lf 139101174472877) (lf 129757943210148) (lf 102266124582956)) (node (lf 106113677910169) (lf 117111478853765) (lf 132507057823949) (lf 123158724870216)) (node (lf 26391030824968) (lf 14832738445) (lf 8389492828) (lf 26391030824968))) (node (node (lf 882795696314450053) (lf 132503030849709) (lf 53332690034719) (lf 11275395112)) (node (lf 118208171548823) (lf 69823216705583) (lf 132506789404901) (lf 109963377180726)) (node (lf 11476983971) (lf 8486430125394151096454) (lf 69826572574767) (lf 16107044943)) (node (lf 10994736874783114616866) (lf 62128917192777) (lf 3285391) (lf 10994736874783114616866))) (node (node (lf 110511187435657) (lf 483379) (lf 9371954918371161129118) (lf 17046757502)) (node (lf 270363) (lf 105015911309487) (lf 7315742763) (lf 117660227125306)) (node (lf 125905692598437) (lf 1044945627757707400) (lf 9372022478413690945710) (lf 131955757547606)) (node (lf 103915728511117) (lf 6107619411) (lf 3227927) (lf 103915728511117))) (node (node (lf 1695889) (lf 101167352037526) (lf 6913040483) (lf 94569274638376)) (node (lf 6375858207) (lf 106115557105825) (lf 68727060930637) (lf 131954281152576)) (node (lf 100617059377319) (lf 1925315) (lf 679987) (lf 139654889193596)) (node (lf 11879702699) (lf 122060220711062) (lf 3178821) (lf 11879702699)))) (node (node (node (lf 1597573) (lf 35737416605713) (lf 123709890978005) (lf 3195245)) (node (lf 14027071633) (lf 35738356244535) (lf 1062977070777794724) (lf 11543371820)) (node (lf 123705863905425) (lf 125907840311429) (lf 132507057627309) (lf 138551887888456)) (node (lf 97318121824393) (lf 663631) (lf 69826438225983) (lf 97318121824393))) (node (node (lf 1630343) (lf 106114751766697) (lf 69825364451415) (lf 12886007872)) (node (lf 7896026205551422750854) (lf 96111964126363120197550110) (lf 132506789404841) (lf 117659958689846)) (node (lf 3020202019) (lf 40136939708425) (lf 110621361578709332567638062) (lf 17046683727)) (node (lf 129204227498147) (lf 101553310987325458780586000) (lf 3178761) (lf 129204227498147))) (node (node (lf 7379454313395251101828) (lf 409636) (lf 436900847076180000) (lf 12483493946)) (node (lf 761889) (lf 140200551833759) (lf 1941739) (lf 131953878499386)) (node (lf 1026913085091496068) (lf 876621) (lf 62129789829200) (lf 126458870415456)) (node (lf 8707709976289488437388) (lf 1745092) (lf 3178789) (lf 8707709976289488437388))) (node (node (lf 1695903) (lf 106115288719513) (lf 6913024035) (lf 13087604776)) (node (lf 12819095707) (lf 869299194305052832) (lf 68726792429613) (lf 1736899)) (node (lf 127005338427555) (lf 7315529805) (lf 2072795) (lf 127005338427555)) (node (lf 12819226795) (lf 53332287348809) (lf 3227975) (lf 12819226795)))) (node (node (node (lf 1597587) (lf 62126769446953) (lf 139103322218709) (lf 3244399)) (node (lf 1237015) (lf 35738356211759) (lf 60480052543526) (lf 123156845821996)) (node (lf 1008911880453079184) (lf 8412670172895966150788) (lf 139104127393965) (lf 14362001487)) (node (lf 6789194545579406164104) (lf 1712335) (lf 140203773386943) (lf 6789194545579406164104))) (node (node (lf 145140366835721) (lf 132504104607917) (lf 123710025195735) (lf 1695879)) (node (lf 101165808427158) (lf 106115691405495) (lf 128108474212521) (lf 138550679928886)) (node (lf 55528357437477) (lf 396356904081195016) (lf 132507192090799) (lf 15302557796)) (node (lf 1053944579064422562) (lf 132505178579145) (lf 3178765) (lf 1053944579064422562))) (node (node (lf 112161729912964) (lf 34638307581975) (lf 123710025212065) (lf 1245263)) (node (lf 2214846487) (lf 35738356162593) (lf 68727060930667) (lf 109964048269376)) (node (lf 56628540153895) (lf 1486246157188972620) (lf 1085498367919587536) (lf 126459138850916)) (node (lf 4228259887) (lf 52232641470487) (lf 3309863) (lf 4228259887))) (node (node (lf 2214731785) (lf 1531963) (lf 59930162274341) (lf 14228455464)) (node (lf 1318945) (lf 1630403) (lf 110016824868412175078228012) (lf 15436636262)) (node (lf 8486322024707295297670) (lf 7315628109) (lf 2089147) (lf 8486322024707295297670)) (node (lf 16040583343) (lf 6376104027) (lf 3260747) (lf 16040583343)))) (node (node (node (lf 13221568645) (lf 91882494582086001678942224) (lf 1135028616763703500) (lf 3252619)) (node (lf 87421443301523) (lf 69823350956063) (lf 130857454854310) (lf 139649520484396)) (node (lf 6644080675) (lf 1468229558850879559) (lf 62129856929895) (lf 15301640271)) (node (lf 8560118009301034123400) (lf 1712209) (lf 3219847) (lf 8560118009301034123400))) (node (node (lf 92919001325701) (lf 132503030800529) (lf 123710025162911) (lf 15301927012)) (node (lf 1269787) (lf 106115691372703) (lf 1080992019110232232) (lf 109963645616186)) (node (lf 95119098552483) (lf 128106595131529) (lf 140203773485287) (lf 17047388286)) (node (lf 26941055082509) (lf 132505178546321) (lf 3260687) (lf 26941055082509))) (node (node (lf 1216014783430770704) (lf 105015642742935) (lf 123709958095008) (lf 15302066276)) (node (lf 4228112411) (lf 4362469408) (lf 68726792478765) (lf 117660629778496)) (node (lf 10847144907794660253730) (lf 1925325) (lf 1085498367650955440) (lf 138553901154406)) (node (lf 7449468971) (lf 423386749323591702) (lf 3326257) (lf 7449468971))) (node (node (lf 5436088337) (lf 32438948806682) (lf 59380406452260) (lf 131952670539816)) (node (lf 4362346513) (lf 178127595208773) (lf 139104127639781) (lf 13422420040)) (node (lf 26940786647049) (lf 14832738501) (lf 8389492828) (lf 26940786647049)) (node (lf 35737416622125) (lf 1794203) (lf 3211601) (lf 35737416622125))))) (node (node (node (node (lf 1106053) (lf 35737416605737) (lf 6510321741) (lf 3277151)) (node (lf 11879456905) (lf 105565801365676) (lf 1062977070777794724) (lf 105564659515436)) (node (lf 123705863954585) (lf 125907571875973) (lf 132507057823917) (lf 125357748158536)) (node (lf 97318121824421) (lf 15906480269) (lf 139104127525053) (lf 97318121824421))) (node (node (lf 1122439) (lf 106114751783081) (lf 69825498701911) (lf 11543830572)) (node (lf 118209782161559) (lf 69823216705567) (lf 128108608659657) (lf 12214460470)) (node (lf 93469629776035) (lf 8486466157489704943750) (lf 69826438324327) (lf 16107823216)) (node (lf 96218878664867) (lf 53331750363153) (lf 3293443) (lf 96218878664867))) (node (node (lf 110512261177481) (lf 417827) (lf 9371950412022486253726) (lf 11275534376)) (node (lf 6241394715) (lf 105015911309471) (lf 7449960547) (lf 123157785346106)) (node (lf 125905424130181) (lf 1044949476249747592) (lf 1974385) (lf 138552827412566)) (node (lf 8707709976289488486564) (lf 185823505596499) (lf 3277079) (lf 8707709976289488486564))) (node (node (lf 1302663) (lf 855785096552431766) (lf 7181475939) (lf 100066832859176)) (node (lf 10805829783) (lf 7121298999747529801888) (lf 68727060930605) (lf 138551351017536)) (node (lf 127005338443943) (lf 1053962173398220994) (lf 6577340466) (lf 127005338443943)) (node (lf 11879702695) (lf 14899929238) (lf 3227973) (lf 11879702695)))) (node (node (node (lf 1204359) (lf 62126769446957) (lf 139103322218715) (lf 3309933)) (node (lf 14027202705) (lf 35738356244527) (lf 1892455) (lf 13892943916)) (node (lf 123708011454617) (lf 125908377182341) (lf 139104127590605) (lf 139651399532616)) (node (lf 101716168335497) (lf 647239) (lf 8523726942) (lf 101716168335497))) (node (node (lf 1122313) (lf 97318390276241) (lf 52232909938719) (lf 1597575)) (node (lf 88520954929289) (lf 96114251527134608856825886) (lf 128108608430249) (lf 123157516910646)) (node (lf 55528357404707) (lf 44535120453641) (lf 110621361574202983892762670) (lf 17047347326)) (node (lf 129205167038635) (lf 101553901283135817486237712) (lf 3211529) (lf 129205167038635))) (node (node (lf 1207006484530069517) (lf 1499191) (lf 436900846807679008) (lf 12886147136)) (node (lf 50579682574348) (lf 9371810785588751483038) (lf 1958123) (lf 138550948364346)) (node (lf 1026915284114751620) (lf 745551) (lf 62129789829168) (lf 131956428636256)) (node (lf 1433647) (lf 14765695172) (lf 3227941) (lf 1433647))) (node (node (lf 1695919) (lf 101717107875993) (lf 1876069) (lf 109962437656616)) (node (lf 12819095703) (lf 869299194036617376) (lf 59930162339885) (lf 14362894422)) (node (lf 127005875298467) (lf 5436448781) (lf 2072763) (lf 127005875298467)) (node (lf 16040452267) (lf 6510288983) (lf 3342663) (lf 16040452267)))) (node (node (node (lf 1597603) (lf 62125695639569) (lf 139103322218701) (lf 3285391)) (node (lf 47832447049751) (lf 35738356211743) (lf 56631426072614) (lf 125355869110316)) (node (lf 1335331) (lf 1630279) (lf 9298240007368015970476) (lf 14362992726)) (node (lf 8560118009301034123428) (lf 1695943) (lf 140203706269886) (lf 8560118009301034123428))) (node (node (lf 84122371432581) (lf 132503030833297) (lf 140202833862875) (lf 1736839)) (node (lf 101165338640520) (lf 106115691405487) (lf 132506789159081) (lf 139650191573046)) (node (lf 6778331173) (lf 396360752573235208) (lf 140203907735783) (lf 15436775526)) (node (lf 1417261) (lf 132506252353741) (lf 3162383) (lf 1417261))) (node (node (lf 647185) (lf 34088551858214) (lf 123710025113761) (lf 1695896)) (node (lf 4228128799) (lf 4362584112) (lf 62129722712109) (lf 12885549120)) (node (lf 56628540137507) (lf 1695949) (lf 1085498367919587504) (lf 131956697071716)) (node (lf 7449485359) (lf 47834326425623) (lf 3309867) (lf 7449485359))) (node (node (lf 3288473609) (lf 34088820293674) (lf 59380406698052) (lf 117659019165736)) (node (lf 4362346527) (lf 1613893) (lf 132507057873125) (lf 16107724912)) (node (lf 1384489) (lf 14027432133) (lf 1925307) (lf 1384489)) (node (lf 8781505959783715651750) (lf 6241869907) (lf 3293515) (lf 8781505959783715651750)))) (node (node (node (lf 11074117765) (lf 91882494649641645491191824) (lf 1826911) (lf 3187075)) (node (lf 100615582834835) (lf 34638576148527) (lf 1071984270166769830) (lf 102266795671606)) (node (lf 3422871587) (lf 1468229559387799623) (lf 69826572574827) (lf 15302516836)) (node (lf 8560118009301034107016) (lf 53331750395977) (lf 3227907) (lf 8560118009301034107016))) (node (node (lf 110511187370117) (lf 132504104607889) (lf 140202833862815) (lf 15436144742)) (node (lf 3959676955) (lf 140200686117047) (lf 1925227) (lf 12482895930)) (node (lf 125905424130211) (lf 1044949476249747652) (lf 140203773452463) (lf 123159664394326)) (node (lf 59926672416805) (lf 132506252353681) (lf 3293455) (lf 59926672416805))) (node (node (lf 1187975) (lf 855785096552431766) (lf 1013431976714698912) (lf 16107372656)) (node (lf 6375596059) (lf 106115691421873) (lf 68727060930661) (lf 123158187999296)) (node (lf 96218610196643) (lf 1794255) (lf 1085497268139327664) (lf 139653412798566)) (node (lf 4228243495) (lf 396364601467912214) (lf 3244351) (lf 4228243495))) (node (node (lf 5436219409) (lf 106115557187757) (lf 130307766132933) (lf 138549740404776)) (node (lf 6509830161) (lf 117111747322053) (lf 130307900350637) (lf 13893173320)) (node (lf 26391030841380) (lf 15906480325) (lf 1024108) (lf 26391030841380)) (node (lf 62125695688749) (lf 1810525) (lf 3244369) (lf 62125695688749))))) (node (node (node (node (lf 1204357) (lf 26941055115281) (lf 8389402717) (lf 3318163)) (node (lf 14026940553) (lf 138551150198956) (lf 127558718357668) (lf 13087637548)) (node (lf 123708011454623) (lf 125908377247941) (lf 139104396091597) (lf 126457259802696)) (node (lf 92919941079177) (lf 8707854109071898083468) (lf 139104060407996) (lf 92919941079177))) (node (node (lf 1237127) (lf 132503030849705) (lf 53332690001951) (lf 12214919222)) (node (lf 100615985488019) (lf 69823216672815) (lf 128108608659625) (lf 13893025846)) (node (lf 1351717) (lf 1646665) (lf 69826438291503) (lf 16912449615)) (node (lf 102816082665643) (lf 62127843385361) (lf 3326211) (lf 102816082665643))) (node (node (lf 110512261243017) (lf 3959873587) (lf 1843297) (lf 11543969836)) (node (lf 761883) (lf 140200551866551) (lf 7449960491) (lf 125356808634426)) (node (lf 125905692565637) (lf 1044949476249731208) (lf 62129856946225) (lf 139652339056726)) (node (lf 8707655931444491223180) (lf 14765695172) (lf 3326231) (lf 8707655931444491223180))) (node (node (lf 1433735) (lf 104465886920854) (lf 6778806307) (lf 102265856147496)) (node (lf 12819112095) (lf 869299194305118384) (lf 62129722466349) (lf 139650862661696)) (node (lf 127005875314855) (lf 5436448837) (lf 2089213) (lf 127005875314855)) (node (lf 12819243183) (lf 14430027926) (lf 3342661) (lf 12819243183)))) (node (node (node (lf 1335431) (lf 62125695672337) (lf 139103053766869) (lf 3162479)) (node (lf 7674638256168252833928) (lf 35738356244511) (lf 61029808365639) (lf 14228488236)) (node (lf 123708011454609) (lf 7822338331541218279556) (lf 139104127590573) (lf 1736783)) (node (lf 97318121808009) (lf 778319) (lf 8523726910) (lf 97318121808009))) (node (node (lf 40134926016521) (lf 132503030833321) (lf 69825364418591) (lf 13422878792)) (node (lf 828750302635278472) (lf 96114251527134608588390430) (lf 132506789388489) (lf 125356540198966)) (node (lf 6778298403) (lf 396360752573235268) (lf 132507192090855) (lf 14363033686)) (node (lf 102816082649251) (lf 101553901350691461298487312) (lf 3227913) (lf 102816082649251))) (node (node (lf 95117487743109) (lf 34638307680279) (lf 436899747296051232) (lf 1597592)) (node (lf 1302559) (lf 9371806279240076607646) (lf 1941613) (lf 139650460008506)) (node (lf 1368103) (lf 876623) (lf 62129789599792) (lf 138553498501216)) (node (lf 3288719403) (lf 14765695172) (lf 3211559) (lf 3288719403))) (node (node (lf 927837191354318982) (lf 106115288604825) (lf 59930162520101) (lf 11274936360)) (node (lf 14966579351) (lf 869298094524989600) (lf 68726792233005) (lf 15033983072)) (node (lf 127005875364007) (lf 6241755205) (lf 2089195) (lf 127005875364007)) (node (lf 12819226791) (lf 5973401673) (lf 3195211) (lf 12819226791)))) (node (node (node (lf 873787397950718084) (lf 62126769446929) (lf 139103053717709) (lf 3309935)) (node (lf 152835740385303) (lf 69823350956087) (lf 60480052314150) (lf 131952938975276)) (node (lf 2617548835) (lf 56630687899719) (lf 9298226494919463764140) (lf 15033172047)) (node (lf 8560081976655523119240) (lf 1827023) (lf 3162371) (lf 8560081976655523119240))) (node (node (lf 92918464454789) (lf 106114751733905) (lf 123710025195679) (lf 14362402902)) (node (lf 828750302635278472) (lf 106115691405471) (lf 1080992019110461640) (lf 105565599039546)) (node (lf 6778363941) (lf 396360752573218824) (lf 132507192058031) (lf 16107864176)) (node (lf 26941055131685) (lf 132505178579089) (lf 3211535) (lf 26941055131685))) (node (node (lf 647199) (lf 34088551858198) (lf 123709958095056) (lf 1736856)) (node (lf 6375612447) (lf 4362584096) (lf 68726792478821) (lf 13893107776)) (node (lf 56628540203047) (lf 1679555) (lf 8892402629997261095088) (lf 138553766936676)) (node (lf 3154468903) (lf 52232641372183) (lf 3178801) (lf 3154468903))) (node (node (lf 5435957257) (lf 34088820293658) (lf 59380406698020) (lf 123156577386536)) (node (lf 6509830175) (lf 55530505183301) (lf 139104396091627) (lf 16913031292)) (node (lf 26940786663461) (lf 14832771277) (lf 1794235) (lf 26940786663461)) (node (lf 1450033) (lf 6241869851) (lf 3342667) (lf 1450033)))) (node (node (node (lf 13221601413) (lf 97318524526761) (lf 53332690034775) (lf 3219847)) (node (lf 118207768879251) (lf 34638576148511) (lf 127558852591782) (lf 105565330604086)) (node (lf 11208532131) (lf 127008023060679) (lf 69826572574823) (lf 15435874383)) (node (lf 1400875) (lf 62127843418185) (lf 3252619) (lf 1400875))) (node (node (lf 110512261111941) (lf 7084346957107568115856) (lf 140202699579551) (lf 16107233392)) (node (lf 1270064576834289691) (lf 140200686117039) (lf 7449976939) (lf 13893058618)) (node (lf 125905692565667) (lf 936859236700815496) (lf 8855513644349823500462) (lf 125358687682646)) (node (lf 216197523944275980) (lf 8265082710607389065360) (lf 3326223) (lf 216197523944275980))) (node (node (lf 1302673) (lf 104465954168998) (lf 123709957996704) (lf 16912679036)) (node (lf 4228112407) (lf 106115691421857) (lf 62129722662989) (lf 125357211287616)) (node (lf 100616656707747) (lf 1925327) (lf 811091) (lf 138554572243056)) (node (lf 7449468967) (lf 423386749323493398) (lf 3277119) (lf 7449468967))) (node (node (lf 10805715085) (lf 139101174472891) (lf 128108474179749) (lf 139649252048936)) (node (lf 6510092321) (lf 125907840344261) (lf 139104127639725) (lf 14228717640)) (node (lf 22542538801160) (lf 13758931085) (lf 1024092) (lf 22542538801160)) (node (lf 35737416622121) (lf 68725987057755) (lf 3342673) (lf 35737416622121))))) (node (node (node (node (lf 1335429) (lf 62125695672361) (lf 8389369933) (lf 3178861)) (node (lf 11879587985) (lf 1564735) (lf 129757741613220) (lf 109962706092076)) (node (lf 106113677861009) (lf 117111747289221) (lf 139104396091565) (lf 131954818023496)) (node (lf 128104447402149) (lf 1695823) (lf 2089087) (lf 128104447402149))) (node (node (lf 1368199) (lf 132504104607919) (lf 69825498701855) (lf 12483354682)) (node (lf 118209782145171) (lf 69823216672799) (lf 132506789404873) (lf 14228570166)) (node (lf 2751766563) (lf 44535120453701) (lf 110620845065368920025317422) (lf 16913129596)) (node (lf 102815948431523) (lf 62128917192721) (lf 3350935) (lf 102815948431523))) (node (node (lf 7379382255801213173892) (lf 417829) (lf 436900847076180048) (lf 12215058486)) (node (lf 270349) (lf 140200551833775) (lf 16040960235) (lf 126456320278586)) (node (lf 774711505958748292) (lf 647245) (lf 62129856716849) (lf 125359358771296)) (node (lf 8707709976289488486540) (lf 1802453) (lf 3277083) (lf 8707709976289488486540))) (node (node (lf 1433759) (lf 106115288719529) (lf 7181492323) (lf 105564391079976)) (node (lf 14966595743) (lf 869299194305118368) (lf 68726792429645) (lf 13423370312)) (node (lf 100617059360931) (lf 6241787981) (lf 2072811) (lf 100617059360931)) (node (lf 11745452199) (lf 122060220711062) (lf 3211591) (lf 11745452199)))) (node (node (node (lf 1335443) (lf 35737416572945) (lf 123709890928845) (lf 3211631)) (node (lf 10335994003) (lf 69823350956091) (lf 60480052543558) (lf 117659287601196)) (node (lf 1008894837821472912) (lf 8412634141899923931268) (lf 130307497500845) (lf 1736911)) (node (lf 128104984289445) (lf 909391) (lf 8523595838) (lf 128104984289445))) (node (node (lf 145138219352073) (lf 106114751766673) (lf 105784551419033653416149022) (lf 1105999)) (node (lf 87971199107208) (lf 96114251522628260181950494) (lf 132506789388457) (lf 131953610063926)) (node (lf 3020234789) (lf 360328107062231048) (lf 140203907735787) (lf 15034122336)) (node (lf 1053944579064430763) (lf 123709085556937) (lf 3326217) (lf 1053944579064430763))) (node (node (lf 112159850864772) (lf 30239992635415) (lf 123710025212113) (lf 13423018056)) (node (lf 2214846491) (lf 1581121) (lf 62129722712165) (lf 13087801408)) (node (lf 30239724216359) (lf 876635) (lf 62129655382064) (lf 139653010145376)) (node (lf 3288719399) (lf 1761367) (lf 3227943) (lf 3288719399))) (node (node (lf 1187857) (lf 101717040758936) (lf 55531981545509) (lf 13892911144)) (node (lf 14966841503) (lf 1614019) (lf 110016382146554406048989228) (lf 15302418532)) (node (lf 6715398561535624495238) (lf 7315497029) (lf 2089179) (lf 6715398561535624495238)) (node (lf 16040452263) (lf 6510288969) (lf 3244363) (lf 16040452263)))) (node (node (node (lf 11074084997) (lf 91880723694654925561987088) (lf 1008927827197329612) (lf 3342703)) (node (lf 152837887868951) (lf 69823350956079) (lf 130857454854342) (lf 138550008840236)) (node (lf 2885984291) (lf 1468220762757857351) (lf 1957999) (lf 15034081376)) (node (lf 8560118005452542083208) (lf 1958095) (lf 3195139) (lf 8560118005452542083208))) (node (node (lf 110510650499205) (lf 132504104607913) (lf 140202833862871) (lf 15033491552)) (node (lf 101165808427144) (lf 106115691372719) (lf 1049465172316979368) (lf 13087752250)) (node (lf 10773348923201055662114) (lf 110514274869385) (lf 140203907735727) (lf 16913170556)) (node (lf 59926403964965) (lf 132506252353737) (lf 3244303) (lf 59926403964965))) (node (node (lf 647215) (lf 30239925518358) (lf 1013431976714698912) (lf 14362542166)) (node (lf 2080595991) (lf 35738289045536) (lf 59930565189677) (lf 14228652096)) (node (lf 10846928735012546469922) (lf 1794253) (lf 1085498367919390896) (lf 139653278580836)) (node (lf 4228243499) (lf 423386749323591750) (lf 3309873) (lf 4228243499))) (node (node (lf 3288604689) (lf 34088820228122) (lf 55531914428452) (lf 125355600674856)) (node (lf 53330676293663) (lf 178125984563269) (lf 132507057873069) (lf 17047249022)) (node (lf 22542605918217) (lf 15906513101) (lf 2072701) (lf 22542605918217)) (node (lf 26941189365801) (lf 14967087323) (lf 3178833) (lf 26941189365801)))) (node (node (node (lf 13221798021) (lf 106114751783085) (lf 69825498701915) (lf 1245319)) (node (lf 100615985504407) (lf 69823216705591) (lf 130857387475110) (lf 13087719478)) (node (lf 11476967587) (lf 7896134315035445444742) (lf 62129856897071) (lf 15436734566)) (node (lf 58827831877675) (lf 62128917192781) (lf 3260675) (lf 58827831877675))) (node (node (lf 92919001391241) (lf 450611) (lf 8265145767599913156766) (lf 16912539772)) (node (lf 102815008776339) (lf 140200686117023) (lf 7315742819) (lf 14228602938)) (node (lf 95119098552453) (lf 8560226109437932765320) (lf 9372026984762365821102) (lf 126458199326806)) (node (lf 130304812884139) (lf 8855378520966094717072) (lf 3211543) (lf 130304812884139))) (node (node (lf 1433745) (lf 104465954168982) (lf 123709823778976) (lf 17046896766)) (node (lf 6375596055) (lf 106115557171361) (lf 62129722662957) (lf 126456722931776)) (node (lf 127004935774371) (lf 1794243) (lf 811059) (lf 139654083887216)) (node (lf 7449600047) (lf 14899929286) (lf 3350935) (lf 7449600047))) (node (node (lf 11879456909) (lf 139100906021037) (lf 129757943210180) (lf 100067101294636)) (node (lf 53330676293649) (lf 125908377215173) (lf 139104396091621) (lf 117661166649416)) (node (lf 26391030841352) (lf 15906611405) (lf 8389492828) (lf 26391030841352)) (node (lf 62125695688745) (lf 6510321755) (lf 3277139) (lf 62125695688745))))))
set_option maxRecDepth 524288 in
private def p2472822 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x181402c40018c0a00022cfc6130b3d173e30c85ce8b9718642e545c18c3217022f4c6190bd117ce30e88028b77187430445b38c3616ca2dbc61b0c190f0e2ff83c286a317cc1a840598b7601622d9c5b300b1168e2db80588003168c000459f8b3e000241ec3e911691fc613587f08ff3002441e4527871e149a3ebc2ef0ff10c463eb8310902b12cc441480f85e220523f7c245101d1f3625787ee8f2f099c3e64529871e14a21d5c389075514ae1c7852a885f0e3421743a987120ea21d6c38907590c36177830c8093008c02440478046011a1dfc391077d0ef61c883bc8153009405441e783ce1e5a29ec3970a7905be013816e82e3009c0b84441872a1102187c2ef061d14fe1cb853e88870e54221443f872a10fa191c2f106450c7e178831e8a830e5c2a0432185e20c823e9c39507221f4a468c51d119f118424848cd863a125a434c31d10d116e62dc80588b2f00042cb85be919700d40c847d388ae1c5a043c0870fa523262af84748b2b000409b85950c3617222f6c233044201b20d4c1a90245149e1a885270bda187430748c7807e02da462c37f0702071a461c16104b9230605183e0917f01b4012802704b51dde35e8776917b011405b48bb8c8604cc32c48b986ea0dfc2ab48b7885a10a43db48b5888e0c9c1eb44838a06120a459c5170aa522c602f805d059922be1ca839108b9177615585dd00b116e630985b8915b0e9c109854c915704cc34948a9847e1e52453c6c30d9a108c36048a58a12155a451c28705d1228629784f70aad227e13682ec913b08fc3c844838282120a3f8c25f04ba027c3f8489b850e226628b858c912f03ac036489587ee0f7a449c37906ea0cea448c2b9056e01b2447c135025e19da3e5c23f0f350b2611a87ca858f0b1c164806c911b028c05a488b807e0232444c39707221562417c03d105d221e11b82ea8eef189c03646b78ae21adc3bb48858122106c1f1488384722206021819890ff0bdc43ec5e110f7186c2ca80008bc718642f14879839e152a43bc045033116b630c85ac90eb14cc24b47cf84ce1f3a439c22905c921c6202857c8beb17d41a8486f847e095a436c25f03160992435c3a306651f46130825f03da1f42434c0450681219e23384690ef9219618a849290c708bc10f806c90c30f5419945d5842e175402c485f8a2e155a2dac5b500b120b618a87fb88c2123a3c2c5650e56159c37b87390f0a20b43fd485d84060b6242dc5650e72159c37b872b0f0a0f1a42cc1330f11215e0b2825c90ab03f416c485386fa121a428c4a10901213e1d0844c814f029c13045ef8bde0d42426c21105b1212e051825e90930a1c12e484785021612422c0a304d6097a421c4a50901210605581908be312cc2ad45a182ba09720d8c3510b4217c20a7c14f0536094a090c1e7024206c241fc2410f3520f64148143032e1204242837b00320c323d2c1030f4920ee05182609073138c2bd483782a205ea41ac15102f91fe63fc83790ff520ce083823504da0baa157c059055e17762dc86130bb920c626d857a905f050c0cb482d860a0f12415c2ff09461212414c14306161212413c0a107c5209627a852d0aa1208e29684969043027c036481f81e20b5240ec22500d900ee01d83010681206e29981650931206611d822700d9205e05187e28b2f18742cb4815864612ac18f47f98b0a13d428287f890270cc403a832c902314dc1128558901f0a7c12a480d8a46162a405c3fb079520260f68198900f0bfc23f48058a3a1522401c5ed06a10ad614f86e485670acc15a48018846163a3ffc2c504bd1ff60b082c104b51fee2b387f98ad20d8a3fbc2bd057e01b23fac199023a066a3f9c2b104bd1fc60b0806c8fdf08b40a0819a8fdb04ec0cb47eb8a1a12023f4c4ff09011f9e11685070ab51f960b281968fc70c741f247e189d215ea3efc2ff09091f760ae82608fb7118423b47d9802a1f5e17782f106810ad615a806c8f9f05843e747d582ba096a3e9c1e50fa3039403647cf856e096a3e6c22302c206623e5c22300d90c461a1834106e60c423e4c10b015d1f1e3e38229045a1b823e3c683046e1a52374c6e900291f161db83428f871adc31380148f831b7408587468f7f08dc2a947bd8cd61c0c25787068f77142c24383790b091ee614f858e8f6f01641a885b50c3a17b23dac2f307911ece20883c68f630a5416947af81fa11223d6c4a509311eae0a884908f5313342bd47a7824a066a3d2c10900d91e8e080806c8f4312442af82568b7b17ac2d3c0590b4e16f23cfc40508911e7609282488c0f119c23486068f3704bc12446078af609242be812f06e2000427785950c36181a3ccc13504911e5e09081708f2b05441294793847e094a3c8c1330491047e0e481c7023e06c2061c2750afa030c16a478f88c2167609884748b3700042ce859a8f1b04d43c5c46108e91e2612082488f0f08fc1244785881a10541b14783850e1e0607e82d48eff0eec11c85588efb0d442fa85a58002169c2d2477b80b208642eac5b30c3617523bcc0590b6a16662cc859700011dde2b6856f06c51dd6254816503310d861b080148ee7054424887718abe094a3b7c1550a3e12423b6c39f080611323b5c3ff083a11223b4c76907d60fbc37f47698e760fb438047678e5a0fac397476585fe0f123b1c20b05a5) (ReplayFast.packedGroup 6 0xe7c23086c708c6157c35d893704921844092813308da192433285490a9e011428b81d303ea085446685a30a560654360842d12ed07064e086cb08c21b1c35e87e70382209442741c193821b2c16785050826156c2c2828303820e123f3c9c10ad21b2a1cfc39913821b2c23086c708c6157c35d8937049204cc3f386bf0c9219944e186b9095601141a1831d0d820f1c20886c301fa0e7c1f5894e9387270436586bf0fce0e843d986c28fcf1b241cc87e69383157c124846d0af51f9e23086c70abe0924099813508da199434084a90fce15ec36549bf825a16624dec2490abe11da4dcc133137126ee096859a937304d410c49b78a5a12624dac503028212024d9c07300ea153a1c2c3850d7d26c649c83d6935f13642bd49ad8bde04542cd49ab862a0f724d4c9990af90c36118850308fe12042ad814506e60c324d3c151134b0a543c949a1847e268416943fd87fa15f24d1c57d0af60dc41fe85ee9343094c4a6c17504911ade4a686b6933f083c4cec0ff05b1266e49f852893330fec1e34997919209224cac4d50bdd264e044833c932310a447c498f852e0a643db498d89a215ea37ac6f50af5262e290851b0f6d26261d08804930f053424a497b92f61a024c2c51f0a99260e18a83329303170404a47fb8a3a1fea416c51d105925fe1fd857c92fb108c21282ae92f704f40a287c292f30e84225497782ca1a6c14a858e91ff133c47f497585ea0cb24b9c02b066525c604883e080330f2400c80b292df0c041e448d7874e235a4b6c55d091d25ae18a848e92d30e842a6496789be152a441c8830d01257e35e895f09ea14142b4884e92cb1a04140895d0d7d258e11a82ec92c30c54360495d92be220c27e895c92bf16142b3895d8d7a10344ae448986f212224aec415109d1fa625787e892b70a4c4acc0f705a9255e12b82530b3e03742e1809692ab03c405b481d847220724a9c23f052a09524a8c3170bd217ba4a7c76b0bdd25361e4882186f20f1a0b6c2691122097412f816d1041250e26b894292970f043be48a581460f921dac5ef0856168a119c233076a22924a4c43707bd251e211858a928b07bc0b744c38986158a14ec29d0536168a4a1c4630b39250606880df0891033e14680cf05a924fe0ee81d302f5033e0678274927b074c293493b88c611ca0a7c245029d24e62ae8492926f11942cd493583fa0a5c1694933894e24c60b58498925f049c2cc460b848a1e52277c29f0b19086e2eb821a86a313bc1a8860a925b0aec12f492b87120e34223492987120e3c2a449278e321eda492c181022a05fa491c36f0a9d248614e8254923f1c9c0098009002218c248ec28f12370844169463d8e1e18f245ac5690ace194c00488b491b7245c46d49198a0e144448a491789fe142c48ac72300260024008801491b71d4c38d85050026002446d49098a0e2422489c69509fe1a4a488c20704221a0a45ac6530ace15a445a490f81f61132486c24104e9242e1c4838f0a9924262868752920f0e241c6844a920b07f414582d281ab034c06a858e92070e3c1c6858a91ef109c47b4901854214842c646058cde181247fc4dd0bdd23f6147858e8c0b002400980110c0923ee14788e891eb0a0447a43ab8756112a47cc51d0b1523de151858e8c7b002431e48f585da0b9c15c886291b31b5446c48ab825e22aa479c2970532168a478c6a500260024008861c91df0a3c169439b87460e6c46f48ed85e623ae189832c91d314742c643198b4617a418c48e782a223962308492909f002442748e38502220a470c2810a0e161246fc41f084e1eda46ec68b0d2a1414469c00911a5236e008860c91b3004c00880090c352356016877891071af446a888291af0e7c3db45d3898a068600085d3034123562c285670ad2144400448d38022004c2ff48bf84060b4a45ac013002218b2441c5850ace15a4288884f802600443e1463d802618f2301c603085d16f61c585bd0635203e105854e90071214240837b06191bde38a87788deb080426887b68de7053412b8091031702bc0c580b08de3193404880ae8ddf08ac10e88be8ddb069c09c815d024519a604d8669015a1ff401f806c8dd70ac413d826905c6218c04f825e8dd308a413682e28d3f1a7c38b46e78df60fbc38b46cf8e9e0fac3a2469f87d61c4a1d7c64f07da195a1c2c2fb075e103c1c246858486166a1e1c41f084617d40d883c30b4a11942b14669813202fc047464d847e095231ec0110c4518ee17783ca803b007402745c990f6166c2e485ef09ce04da31cc3ef109d005631e80148c6718dc34246318c7e19a2316c61f0c991876312861c8c3718a430d46238c661ba230cc6350c31184e31d86128c1b18e430646098c821822302c6210c0917fe31185fe8bbf18b42ef462b8726203a1b1c63106c50bc601482f083cf009c0f3432387260c8a18fc393063d0c861c9832086370e2c18d431987160c6218bc38b062d0d8e31583628027004c1b1400980120d8a008c01106c5005637980148d0b1bb400a46698dea0052326c64d0029187634f80148c371b3c00a46198dd60052309c6f10029183637780148c131bdc00a46058cd200522ffc6850029177e373801486bf0d7c00a42f185e200521aac35500290bbe17780148bb3177c2ec45c58bbe17122d7c5df0b5d0d46302835080b3)) (q (ReplayFast.packedGroup 6 0xe5c24d43c3871a0f0a37ac2150de925de483897687370e341cd497d871a25f24a8c38f1315235e1c488d6876b0e341da48b7871a22da334c26b0cd1237e1c688de92330e344a840a580160292417c4a113691f464ca87d08ff320bc3fc4627894a189a023c267008d245e0ff8984919708ac465403d896200f2453c4b1114d237646e891389fa2462484c4f9122d234e4848912909f1a2c469459f8d7a213a1bec5730b3d00761be801c8c5700a4315432380520c8a190c029064127be16982d9051603fc2d149ed81e202c24f5c30b079127a6040804893cf0a2416a49e5862a0fa41d0832c925f24bc12449e385fe0f224f0c31512db25b41ed49d982ca27624efc2b104b9232e09f88ca92a3108c20f8950905f12c441749dd85fe12c423f49db8616121a4ecc4a50939275e13e82e6808f1e5c0b08223008e005c0c9431f80520c7a023c05f008e1e5a4eac6c7008e065a4e9c161058209724e8c135139f137c3c54873850221ca4e6c51d128d272e0af849893930e8c07f844c938f0e8c22549c588c221924e1c26101d609724dcc3c9078e0de41874995804a009c13049658326005c0cc4035845600d449cc13f03350cfe49c83da807b00f4181833e926f04a42cd48e3852e14942c648a7807a214e0a1819a907b1b64105868e904b0ac417240a59122029403647e5898e1502052c0a504bd0b46022819a839b03fc1688273022e07343bc47d789fe1f5c24347a58a5a127a3d1c16b04c11b1e0c98083032d189e0a1813b05e212722cfc56b0aea247a1c1c38310a511960978662883b08fc3cc439f87fe107c2244385829a0642123c3a1088d07063f286cb070a0fec0e086b5048e0e7c1244247870a1afc1fd855f083a091c23b441d8fca1b2c1fd81c10d6a0e7e09a88e30d010e16324859f03821ad435e8627126e1a6c20e86c7073e00fc4488384873f189c35e81c10d6a167c49b869b083a1b1c0b287a508ca1b0c13688250f461ae43ba81910d9204941d086390492111c078839f111a0aec45347a584da08d4111889100da098e04f82628f47059413686bd0c4e12ac0228797033208d43d187a4883b070435a86bf0fca1b2c20e883d0d01257604d80b2883b122c23286c3126e1a6c31386bb026a1e2c3ed824906de135c2b0824310fe166c19285ef0642107445286c0926f070435a87e50d9608fc124813512c920f6140895c904b0fbc1f586b913821b02408c4db0b011f9623288710d851e9635e8627046a088c03686ef813e02c2232c6bb08ca1b2c378812d0ddd1006200857c8de3092412186ef8afa166c2bd8401080e26522cfc59f0cc91ade1ff841f088d167e14186bf02661ed423b441d883a20f2123c2f30799070635f8247126e0494099866503821b1c2558649008a167c36180fd0a8e1a6c35e82d5052a1adc366459f926e04b409281330cca070436382470956192402285470d3604d4340859f103e1bc22a3c26b0fc9070649b81350d0204cc332812d024a091c0e086bb0a8e1b0c377859f0c911bbe41282d28b3f011435e8627050e167c34d826b1022064410e86ef0f4a26e2408c26b0d7a189c0b087a5016d167e02286bd0c4e1aec11f8293052a0a44366859b0b4603e416c81f5042a1b241db84b3032a20443d286f28a8f24dc09a8681026619940968125048e070435d80fd05aa0b640e881f50c9201142a383eb0d82270434d823f12b6166c2cf85a30b86085404b86c904ae12cc0a681949383011413580a30165151e02280fd05b207d416a81d10d7627044e289c30d3609ac0c8814d092212cc364851d0a8e0abc070844a938703f416c82d503a2270a4e2c6bb033609ac34d89c392b61de24e0c04503ea03f410a807b0d9211342598405032a1b2c0a68507116722cc24849b984d6027c05a496184d61dd24a7c0b701c602ca49bc247064a0704124824310f6178423b847505ef0dbc17b424783821ae4123893707de253a49bc961048e0704124847704860bcc2cd86bf0d7624dc36180fd05aa202c4bbc1d1089a112403d80e10b45258612381c110aa253e361847705e61afc49bc3cd07f610442be86ca848f1ae40e08627026604b4123848b064224dc35d82d905a603cc07c8649129e1a6c45286c1062a123c24981df02ae173c2d1494f8b360b6416980f301f20a442d14937825a070449b86bb07da0fbc36086c30c9222944a4869b0d9a0a5441249378d7e04b400085990bae174449b807b00e61ed419a4937838211bc09681330d7616d44dc80f3104a0a6407082930d9a25e40ab86c3092625244b0482585aa03cc07c877908df074c0e78490848f04cc332812d024a1aec363846f03ea091c000859f0b36166432485d10b86209416a80f301f216d410081cf0d921e4c254869b02ca09ac0c948258d8e19940e8815903a20a1c32486270d760e1434d82950526095c36685a3012e08541e786c9063e12a443a446f88de1b2c3f3c2d9019215f2237c8550d8611963d986be873f08fc34d838582ca0cbe135825c8383157c2308465073e070435c8283049211bc2cc85e70b560cbc01780f900e60b62197c335065e0fb418d41c188c21b1c0e084ab050619920e0c9c10d96157c0e086c301fa0a0c33282d505b209240fa81250c9201140cd826b0d360a542b286cc8507157c3c841c185061b241db81c08507) (ReplayFast.packedGroup 6 0x24f2442c5670ad20c12431c1330e61218629984a9093118ae24f862b09312076254853309351fc620a87f090330b1413247f9860a12123fbc0090022004c30c47f18022002400986328faf202c2be430586160c141b187d38022004c17746138022004c00486128fa30c04177472b8a66129c2a847278026177a38fc14d0e2f0a1c12d416f823a05ba389c88f11561982030c0611109020e030808285930184164470f80c21f5a052c061014905b6030816c8df7018440e46eb80c223d2004c0610011004603080108cd3018433446d580c2218a009c06100251af603086ea8d4b0184448408780c2021a163c061058d194e03087f68bdb01843f8459d80c217b21f0c0610fa10e56030881885670184159406d80c201b21c9c503100d0e4625286270ff227521b3c085011606621aec8d30d2e140c3ae435b88920d9c2254353851e0b52030c0610daa0d4c1ae87270aca15ac395828f0d790d4e38780610daa0d7439382d501e203f438b84110fa50b5e2f48316840b01d42a6406b81fe085416c406186ba1c9c0308a0c80d30e9c487406180c201ac0348587040a1c4c16b82cd06b6028c32942d780c2081414382b10d4a19343898395072625c2102ca1300c20a1c400871680c30d741a9806106fa1af2030c65307221a9416b820504da1934048871f0162018410280450df600ac0488393072a03c408587170b3a0f841d0897910c21c4a38fc20504da02ca1c8c06106ba1c9c2b2872b040a099c477871f11f2194c1ae87270aca1cac1c880a313e5250e133825c91df215c102466f824a1e1a102c2050cdd235618a83d6915f04543bc459f93ee11e63428248872f04943c4438789c2101c2c04205840a0d762be83fb078e1c3a1adc393072a0f9a16bc395072e0a1c14f8a08840b1c9c1ae835b06a611e410286a5047e0b5c36a83870e560a7c2cf858f0ca60e463898423115e1c5a1c3c5650e4d08161c386bd05ae1b5439380610aca1cac329826911aa1c4c1c88717040a108c400828705420a8c12f809107b2251c1e0851b11ae112c064844687230e4432948d587260e544604457874e03ec225439185ae22bc36a43878ad61c9a16bc72705ae1594395806104220b6407c8299052e0e1c47985b50d0a24ba16bc72711aa01841088391072a1c3c208845701e20b5a46ac0610e2e1c8e10888548d3f02441ee459d87260e541ef869e8303026c1304061830201843918391072e15420c0c59d03021c9c1c88061072e1c8c2ab81f506b60d741a985650e5623bc23c47b185121e0238dc07b0f6d073612088f70f120a3c16981cd05a91a2e01885ad0b4508f6104899c8303167411e81810d150816102865283031c8c1c389430fc21cac38d84af095a19bc37d8935025e1e6c101824305a6060414c88d4847b16742be823d12861cac2bd87b10d4a11140d9840106e21c8c1c38a0504921a1430085ef097a280c2c6858b053210ba502c3710e460e4c1c38653114a1c4c501888991120d423d8c38712861cac14a87b10b1e16342bd857d05aa12f40e9837107e2035403b87b6940712fc25e84d50e3612b425086fb12d61c7a4a1c0610e460e441ca83970aae164c46fc1f514091676030872307220e5c36a859d0cde08dc2ab478f87a6124a373c1330de1167e1c9839512e209522cec6d50ca622bc2ce823d0e4d1676391839100c20e5c2ab82310d160d6c1ae8353107e11e62b5859e847b21c438b4205872628620fbc2b105cd01861ad84cd142a08f438d80610daa0814345813103ed0816507872283ef1c6c2668393072e080c3c5871f143605ea030c71b0e46018411e84cd06b60d741c883951416237450b8a030e561e3c38f84a70e1e281c09886fb07260e5c38b86e71286167423c855d05ea127c0a6817b02fa07dc102832911be194c1eb88a50e25285e38d86a50aca1cac50e8a170e1d28760988393072a0e5c38b878b0e3e129c2ce84790df61b9c2af855d093e28740a6871312e2095a50bc411142d2876211880107b20f5c128832902f9286e0a6849e942f0e441ca845494070e541cb8a02931710142bc4061847a1c8c50b80610e3613341c883970ab207d4118868b0262262c50d871e93171c6c3458131131605340bd4a1b8f161c6a50cc8a50d3d281e208845480c31c8c1ad823d140e05cc0304a17899a0d6c50ac9090af61c9a509c653115f042c4574a11826605f211ec723047a283e1ad8a0792261ea44da4a038576164a444c5f5025a169211ec66f0d161c8c1c8839711121b5411b8a030ab21c6c254823c91131c8c50384cd06b60d74444871b11b615ec4fa48898d1613341ae835308d614544448a0d8aca1caa444c1350f161c7c254816511121a940fa87b0847b08f438f4a078d16281c505c7a90e4d28262c9872a940f1c8c503871f06b60d7446d823d899a1e32030c06b00c20e441cb823d0ab1281e254898a940b0a1c1694a03895e08dc4444a01848a2802442c9c313a601b22cbc8850b1d02562cb809490d700b44354a01853e094a4ffc40d082a23c24fec049015d27ee2ac83770aa506de1208279049206dc2bd49f98b1e077c2c5461580b2185249fc125127d225e27984808107008c17682e703ca020c44b49f7824e166a4fac50109e6247a4f9c26904bd27c629b8552936b142427b891e8cd3002c334498b8726))) (q (q (ReplayFast.packedGroup 6 0x4440448343067a28f4180869904e218221b2c75b0e160c84452874501fa0fbc16a831510aa290404883db0ac215741e3824909260fec08a859b12ed033610c867d0dca03343a7872901fa0eac36782d9133e07f416a859f12ee168c2028364875703f439480a3102e1c2c1f183ef10aa106c4cf81fd05aa167c3cf85a306cb1d8414683318ad61b32066c2190dca19f406686cf0e8a0864372874f0e520cc419280fd05b20b54426859f133e07f44bb85fb0b46100c21283aa819b19f43a7872901460f8c07e82d905aa167c10781fd0b46033414684410aea1b32198c2190dca1d3c3ad87290e160c841f788a50e8a0c5443580fd05b20b542cf81fd0b46109406e83dc8607086439c427182ba28ea10cc27104320c0c39f833102ca1b6c13589550ea10cc60b2863704d600e401f82610136027c319806d144a1682181c2190e2a09c413583650e9a0cc439782a906461da402283030e8e15ec27484db0d221d2c37884b3045a1e9a198c6db0c6e09c413581730af61cbc19880450e0a028c04d809f0646175c181874b09b61d1a198c7490e2a1c041908331114a1cea1b2c2190e921b6c31b827104d61b0c39782a906460d943b446c38e921b6c31b871504e209ac0b9872f05521cec19183310e020d96382809b013e175c3a588fb0ad61b0a198c24b062a1a7c38e84290dbe00ac198833306ca219c24784930a4626b236fc69f062a1b7c048896d0b12255416a46df8e3e207a10cc27104d6086436f873f143d1b7e314827104d61b7c15483230db2108c1f5869f0da21b5c382809b013e175c47c86e08d3f0c5434f42198ece08622a3c165094a189c2a3476784e2059413580fd0ea3212416a473f82ca09ac05188a5014e1f7445582f08baf011425986fb00761d421adc04506070bfc258834085af008c059421984e209ac18182190bae0d6c4ca82d68e0b011413580b285af0c8c022826b05ae1cfc21183eb01fa0b5422582870732168412f833d01361f4216bc32504d6118438283eb0e2203f416a828704ba17b40a6806f09260b5c479470588c21c123a8c7f50fb11c161358a1701fa215416a846f050e09742f6814d00de12442c48a3286b71cb421187330ece1a7c1c5835a8baf0aa4138430384e209ac4ca821905520c8c18187510e320d6c39e4303808a09ac25887ed06860d0418187d9013602d404483e0855309ac154421984e209ac4ca8321114a175c135817308461da410c45d784d61cfc388876910aa03f40fa82d5146a0a1c2c485ed00de00fc2eb88f28433086404887828d3f1a7c38242718cea1dac13886df0cce24d450e8a2b14621ad441f868311ee0904369859f0492049409986dd1056143424386d110a20bcc370893f0742168c0168334945715ac5184a1d87d60fbc36c88170da124d636b876b926a19b40e6876b0cc924d652380fd0f020b6450b8935051e083c35d859f0b45286e386835284e309c433ac6db0cea1c541a9c59f126a286416a8a1b05b10cee17f84ad06750aa605180b3016202041f0427186a6199c36b827105510cde21183d885531ad447b82410da6122c19b86d908460fac4a385230492287409380fb0b4a0e7c515427184e20d4c33386d70da6122c12583370db20fac211859f0bb627e440089470552148c07a839f14910cde0518336949b12b44034a27848620361b7887e86a7203451380a306a5289e406848b144e0cdc1a9c0fd06a61aec1ad86c0866f0f9419083e3078e0f241fb83370882039c057480d948e1dae2b588710cf50d6e07e842307d60b6450b82d508960d6c3b5880c949701ec2254a4986b617ba523c56b01fa0b5416c820f10e21c942cf88f2948b083c2d14a438c1e14a2520c31504d6092c07e82d5050e096c0a684930aba11a41eb83db084a025251fc115092528f625984b10ebe27443ab4a3b8272064410e822b00d928e645b88f8946f05840c8471f850e16244c3825a8e3b09242af824311c6124c38dc5990b9a055a382c3d70aba163c38f84928baf11e40928191029a1244234859a84331c6c38e87050e7e03f416c83d9142e0b544e389790ac20a5c47980590492175c49b82188e3728d41ec83dd07820e2c2c7858b11c603f414c852305b2112c1ad871a946b1bfc07e89c71469203614b807b101a1eda51ac2d505320a5c519c35b120e169c1cf858b0a4617d240fc81f015928c643886e2945f21c439b4a2d884a0f72515c35b0be901060118040945313fc25684808f071e0c12f4a278f020a3c35f4a2583e218aa50fca1f0db1288e1a98a21818209d250fc1651092200250ec59f13f2168a4e3c0fb138d24fe48082a10dc2163449f88509437083c4794a1981e603e42d14a178532256218cc38b0631285607e885c90c305340fa817a8a4f27e4293858a8eff10dc29984a910c21dfc2c981ed104e01b2409c331102600ba00cc0a3114a00641784a13882a281600480131409218e4318248941f03c431c4a0d807201144dc4a0b861605142434a09820e04040364a0781461fca3f5c1410fd52816008862c940702c405b80a1007e01b24eac29104020b4a306c0090022004c306499d8df61dd249ec5510116154a487c16b093923d64ca82c70bd91fb60ae87ec91df0c141e4487d90fa0be2019c033016d0106020806c91a709ac0b28260915700e40594891897a) (ReplayFast.packedGroup 6 0x28ac0568801021618da132c625001a09a423b40cf801a11dc1328625019e188413582d6819f0904011862f004a02bc07880cf120a032a40cc8190c490996312806500c6016c1328776903300a400688a508ed09960068477004a009c40c8641001a002c00182650562186c130862f04d62892515c00d08ed28961a986208e670a7c3994a1f81d602c24f8c26d04fa26841738235056507de13481f6936b166c50c441188221612110c22113e11de6147875984821cce08b8788866f0fac19b46138e6626d43ac8779082a184a464c799026a137c4644a1d87f613342c04a13807e1d2a123c3a10d6e091c21184030896271c07a89510b15262e022826d03351f9617682e7045e0aca274c4e9131517c613689a087730ee402f84b30ab21f942f84a0790661d2a412c27d1049214e01c885291b7057446d49f5848209e2387c2810e1d10661fb84188c2715a42b38612937f0bb417382b9059126e6135815d0e771cec3a540c38512091406149b58afa0fec3bcc3c70e651b3e1f985628d670a54359442582a20c543678865092a1094234877103be1de24d8c0450956065a2dcc1ff042616e24d6c09d07c91de6435877893430bb417281070565265608382ec8343012405b409784ae094c06e8096822f24fc139858d098a045c0d047d3927e0a7c50082730b1a04542e946f593aa0e1c33a829312a919d64c68401070e1edc37a87008c771a6c12442fb86020bec3e9436386c6004c00480110c7505de0bb867492e300b4109817e8b2f0a7c2cb47df8ae61f7a2bcc4d50af1219e2c7858d05a615ec2a2886692db108c1ee47dd8af615f41b887dd06a1036e151827501b6163a4b3c56b0c911f462068a128a3314643e8495588020b4c16a80f30de9254e1208798928b0bcc09289bc927f0a8413981d90b1924d628784fb00211d3e0ae874e83d712bc0f5481b8952206a16bc02505ad244e01180390c75182e144860a90d3080c43440df81be1932487c1091412007230ac38f0c2a14a2484c70910561d6247ac5010ab5237627d84808fe30c143f8481d82ca207246dc13b0325233e08a8594915f244c46e84f50d2917c61dc85f09123021c04081988d3708fc120869a9107242446d84f50ea5175e162825c87570a2435843038e221eda0adc15b024503e61818a1b0e62175c386804b05a60b5407c80f307561dea2ebc7310e1a04d416982d508f207e450c45b18ae6247a23bc00b000618b2181c287052a1a9c32a87310e1a0a5c14c830308ee1cd444185b10bad220e38686550dfa0d4c338826b108a02f442b872d01f21ccc1f682d9062a17f223bc71f01790c0e2c382cf06050a0e099828308ed21a6105867890cf15ec2be837107e22242424c4ed09b217d2407c5b30bee0eb23f8c50108fd1f7e2ba83048fbb12f43e8c467091d1f160a688d08b2f165c3f747a787e21e7e1e083d68f0712c43ef420f841e1c023b5c51d091d1da6250885108fe243c00fc01f05dd16c61358045108a215c2d84767807202da3adc50511691d46255886886ef0dd41bb85848b5f26542d74061932a01823a7c00d14751d2e13588f48e9309a4503439389420e4a1b2c41106c90d76235835c8e8f141c4da473f89fe27d239dc03f03211c9e2a5854d06d20ea238fc2150e0303e416c46b392a60b54359878680970b4c16a82150402012a37bc5cf02ad1b7e00880090e4d1b6e28888f08d6703440d545b1864616c2355c20b12cd17f603d85c780e60cca2d8c4b30f8907ae281855a823f23141c088b903d6047a2d7c9c30df606421b5c56b11050cf60ed8490866316bc2fe4303803a195211ec41f0b1d02264fb8786803b00743a7808910e21d82044c089003a1acc372823d05120cc211ec7810e9d06e60948599047a16d20d5c2d305aa1e4c03b81cf115d032e16c859f1489012e07980bc803b007436d80890d560a543c389a505a60b5408a81cf01e601dc37b401d803a28c400e833d078e103420a856711b10076044801d0e021b7a00ec7010606022400e80fd0f020a6414b811104fe19fc35182d90412082c2d180bd0d5e11e435681250fd10076044833d00960fbc350878105320a5c08880fd07920f1c17f89ff0d5a1a8c16c81f5017a01bc10a8209003a1abc33f84f50356071a05ec5b50b4626fc23c404b81fa1a8c16a82d9039a0a6414b839f133211344bb807b08f216e42d985c70b6202f4065836b0372012a38ec1f505a51c5626f83a1101d0cf636b8701067919d608a815886070c0c33a46cf87d20c544d8424788460fa412346918b2e1932181c6cf14621b3c18186d901121a7438a880086071a4404486cf0cce1a741818715853e15ac35a430381121a741e783c707920fec18186d105fe227436e430387de1e1c09385990c9a16fc181470588460fac22446df90e21ac2367c0890d9e1c0433146cf81121b3c36f4701852a1e0236fc6a306a51b3e14a89a08d8713d431e46918bae1b5a189c151092a1e8418989708cfb054446745fb82a228022ebca1b0ce10eae0e9858c86230c4400f834086cb10343f8433d81121a9a181c941012d09c624e8497023b04744a2421980ee292a088c295051e1a6a066c9b9003e0f22044c219019a09ac372874f01fa02240b28750811308643728303019a1d3c3ad836505520c8c022826b0c8202cc05b894f0136)) (q (ReplayFast.packedGroup 6 0x18cc202892b0c671b4c39083890df20edc1c7838b0e4a240c39487a90c651c4608580b08da724a41c486f9071e0e2c392834d06960d1c02b805500a6133426d89270d77127440346a3863a0f7a344c3b70ab519b60368395096a1562326c10b08bd0d5e1ab87f08c5f09b442045f184d2208a296c26d1091122608387e28007099c001448380be1f0a222c4af0905043e222810e882f111420b43bd888a0ef2220c445088110fe222843e88bb1174397445b88b61cba22cc4590e5d115622a872e88bf117c397410982121cba086c10d0e5d040e081872e820b0414397443188621cba205c40b0e5d1026204872e8217042c39743bb87761cba229c4530e5d0ede1db872e88a31144397444f889e1cba21cc4390e5d10ee21d872e886b10d4397443388661cba21bc4370e5d0ece1d9872e881f103c397441388261cba208c37f09110e3613e82370be10e2e2b286a286430c7419043898e1a0e24266892907190e2629686d3071a0e2c39783890cda0e3c49484110e32128c27f847f0d12138c44287248823137c26d86890e4a0a04208452d871a0e2c39783890cda0e3c494890b099a082c344870d09fe1c6426d87b30e4913fe0a08612871b0e2c39783890cda0c941c78721094a240c394838d063e14b21c6c62f0ca10e2e1f784fe87130c941c583890ca21aec1968347071a0e2c481872909fe1cbc32683d70ac20924099812710f91aee328832507de0fb4397864d0d47240c394464d8e2210dc1f1809101461a8c11f864d04ae0a1c35d8721129a242a35dc437112113fe1c68389088e0324483438f868e0e2c1c4883508c211a4487872f071e1be41f7887d06590e3e38689030e5220d42308719071e0e2417f84ff0e4215242668487024a1e242b886ba89ff293426684ff0af61c92487c83508c21c6448789e30e19243e41a89030e5215741c680270df2234c4a48710826f04dc12448e783ea2152469c3ed11a920d61c5838f091d06b613d81ac87630ec431943298fb620d419488e6845708ac10e806c90831e940b088410f9d2336135889a80cb08fc3c3806504a9226e04d87fe85a312cc168489187be164c01382649117078c0b74879820e05b23bbc26b0eee18d4022831e902b059413388150c461aca3a6c1df0a511cbe39789a90e9921de13688769047208c43ac1010729215e18e89ac88ef129423b4851826a1f6a27cc4f913b9212608388c689eb129411b84f5094e154a421c6230b3902d63d280b48e9b1d3439788378ace0d92290c2a50a4221e43c9482f9382009c452436586ca0f1a415c46101e602f4145846f05a5075e2b3836481e70a3407982d4837b075c0de4823902e0b9415b87a4903b09f42f8481b8c460baa40cc2bb140d205e13482e705da08ec3114813850e024432647e58a3a0c544c3871689df147427747b984d61aca3d1c26b02ca1e8a0d5c09f00d9019603281aa8d1705ac299889b04b901ce0a8823f04ae22a406e883714220744039868a835b1f243dc81010d79056e0d6815a8fc708d44454003800626fa3ecc00313e11f2600187e48be3000c2f847c38006243a17dc00305f5007e001801e8f73000c4d047ad800622423a8c0030ea11e960018a088df7000c5014635800618d2317c0030c5d0b2600182c882db000c0b646eb80061bea36ac0030dd51af600186d485df000c17746a580061f621aac00306a9194e00186bc8c47000c35240878006021a163c003058d17b600186528b3b000c2f64427800616721cac00307290ace00182b280db000c03643f581460d8e13480b086c30c5440941b78af615f40db83f510910d7e21380d508910076001862d059e0d541af83610b0e0074311844506ca0d8a38bc51d13c2024438b88e8891712940b283208773122c1dc46139086184a3d1c9b10c251dfe40d86128eef2074309477592c2184a3b4c8230c251d463b486128e57272c30946b390ae184a320c9d90c25151e2a3861284e309c4309463f8f46184a31bc7ad0c2518d64ce86128c671cac309462f8efe184a315c7510c2518a646986128c4f18ac30943938726184a1c8c3910c25189640b86128c431e94309461f8c4e184a2a0c82f0c2514f646686128a7726dc309453990a2184a0b6c16d0c2514d649986128a6724c4309452d90ea184a25cc82b0c2512de3f1861282d305a4309416382c6184a0afc15f0c2505ae0b58612863b0c7430944b58a6a184a255c53b0c2512a629c8612894f14b4309416582ca184a252c4a90c25128e2528612894312ac309449f891612da24ec4a30c25126e253861283cf122c0f34499891614f20b8c48b02e1125e24f861288ef126c30943238932184a190c49d0c250b5e24b861284cb14cc30940d189160c8a031c48b0a8100a624584b4804f122c19040258eea184a011c4a10c25003624584b8801708dc257855a8007008c03180270c5e0034001800b0d6615c430440238c5200a401180250f92187a032c0d105a9018e006800300161f0c01380290046003400180250016187c05780f10216279c30d405b82f601cc0be4029805218d40068003001618cc13286410846018c02d8065004e1ee43bb88710ad618fa132c00d0006002c319856510e218fa014c029004a0f92067c28f0482288a013c0cf0c5220643128027004a099412d82870576190431a8023004a) (q (ReplayFast.packedGroup 6 0x13fc01384010232045443284910e821c843d783de8fe308fc3a987f10eba092438cc7190af51fc62f7878f8ad61b223bfc15f0641100e048886e87af075c1e642a5852a219a126c3b70aa1089e4388807047e0fac3f48801054a0a9c14f829508461b8c36582270f1e09ec1248697024a1e6409781290b361d5433d82e10f06271c38442278fd2200414a86e30fe208fc1f582a5054e108c07887a50892112c1ff839904920494201875d044e1dfc12683d70cf609b41688709062a2194128896c8eff1d741138125096a1fe433d8133025e1d541ae877e8ff3089c13684a502c6064a201c423074e100a3c7c7e910020a5437188070fe208fc1f582870ff20924092878f05ce09b433d81330eaa091c484478f824a1d743c7867b026604bc3aa835d0a711fe63f48801052a1b8c3fc87f0900f1fa451747f9850e2734126875d0cf61e3e136878e8fe321c43f4865c8fdf17a417e478f846e0b8a3bfc0230aa9123611187a4849b200421183eb0499111e3bf84488807251c28d895111ae100c223424d82a20f5c2468561049a0f62246c78f04ad0f5e211855d091a0f5a3c7c78f0ac5123624689468fd3200414f856b0382035c362477f80f2111a3bec10b05d51cee14a8064887b099c001843d020a0b24172460384ce08dc21e82e4836306c430147298402261226dc2b305d1014e2bd87e109b6135427380530a151c6627384d509b6014e20080528c53077438d44bf897e12f44b543e1911a028c24183e08a8f12940b2853a8a130d8c5214389826a26f216fc95b133e0b840fe829105a5083e44e86a681871afc10780c305be1ce41c4867101861cd4146c78904220b4c14689050e3e0ec64fb82e0871319541c4828705121ee4353438985a61e240fa812500ca1a9c0b2826b0e750b7e35f8389051e03e403286a711320b7a110c6290136151a061c0c30442073439c42218bde1a9c3bf8671044220fc346422184ca09043be82210a062164398422187620884011886281871b0c39b87190e72099406186a70fd220fc346877d086614242b683b30c79142628487290ef91fa63bf86708e331b0c39b82cf0e320a3c33880c30d4e163428b82df01f11b0e2bb85650d861ce2394c43b084d17be1448064841f17bc35f8241041e288416a420f8caa1e240798241051e0a2414587390d4e1ca4037820f0e9619c2394c125017a0d1c398892f0b3219c409484af0d1a08b439445ef8d7e1cd447d87390bde159439b45ef8d7e1cd42bd857d06e217ba37ac6f505a51f8e23f83730aa11f76082843908b90ee611c83b88f5f106c21b83ef0f5d1f261f684230d3d1f0e0a889c4887b188c086800284430994110893d00da10f418f82d687630ec42b7856d0c791dee14689588bdf03cc2f8828b0bdd0396072877a8f770c7444a4427884e155a3dbc105021a01b2361c73701ae03e2282c5050d851ece02f83bc8a13142427b863c8f0b0eec22e477d8b260b1c2b682330ade18f23bdc1e900d91cbe0a6897303211a2625986888e5309ac509819a8e4b09ec3e482e5021a0aca390c371097a0d4238cca1b0dad102e2058413003919b608681050cd91c3644b87f88df310243b246f585b2034c271854b03be17c236dc4fd0db51bc6207840911e11b9e2cd82e08da7145c16b405380a6222233ac0530dcd019602980648ca3014c415407380a601ca319c0530de918ae02989b4836f014c0db442580a610922dcc0530b7117d602988fe8be7014c3ee45f180a619d22f7c05312a91776029877c8bab014c407404b80a6012a2e4c053131d02f602980bc8373014c0dc45b580a61dea065c05301950d4e0298352839b014c0e645b380a628622d3c0530ba9168e02989ee8a17014c37844b980a6268a1c7c05312950e2e02985dc853b014c14e438380a623ca1bcc0530f6d0d4602983508363014c0d8436380a617ca1aac0530be90d3602985a6868f014c2da405980a60162184c0530b650bf602985ee85c3014c2d142af80a6172208bc053055d035e06b8125068e15ac08b41478766117a08bc1170491003e002800f028d029e3208165014e0c7a16fc1650c6d035e1a385690ace18f41a3856b01ae045e12086be81af142c243830906e60e0c08b83470f0a15ac06b86bf0caa1224421835481af0d34285848706120bf42408117068e1e142b285670ad61eec32a86bf06e6035c24182dd05be0b843d2819d0d4e05b412e800d03de155a06bc6bf01ae0d560ce86a681af09a41b1809f01360bbc05b80d70092048c02f81ae81af05ac12c800d072a0baa04ac0d7012906763f7829f1402024413a8273029a02e40ce8123011e0d521a6c50b090e0de44238117868e1b5c1a683470f0a15ac35f867104821e24147883f022d0e2635f8671123a1cd21a6c34d068e1b5a1a6c7e9068e1e142b485670ad618f435f87350a1623ec309401d91b20044009800900390d2e20a83ca868f159c2b488ee860717c440b424f8abe093c249411d8abe093c43240578a3e07ec2a6405380a61c3202ac10500d9014e08e871907161c9402983890e41014e1a6805300ae01541a3834b0c661b4c1f5830307de1be41c7849b0a7a240c13287288713136c494411d87121be417f838f09721274319834d06960d1c02b805500a61b4c1f583030ca20c8429e862b0c4a0472369c38b0e4a) (ReplayFast.packedGroup 6 0x2b612085710d8101fe509807f018e02ac13580b701e2042416c806d006a20f203fc26b0dd6061430c8039032202dc0b087f080fb0084135809b00fa1d2c03f804d0d9a1e2404d80ab04d6092c0b9882f011e1d14043814d022a096c38d80e903960b2a043c865138a11a42ca407f80fa1d2c04d826b00fe1b34026c04d011d01fe03e874b12a61e243ab81290b4a06dc06b876080fb026c135803f0165008601080ab0da2026c135807d0e161d2c12f803f050e207a03ec09b011e02e405586d104d6161c03e86b90cd2120c026407d851e2432026c0bf0ffa01b2010c0210df900d610e8a36804302b43858a13009a1c1c0108125006a177c09d81390e06273c3434035828604fc0818702804302b4385804d04d601fc0ae85df0e9600d4185802100fa02da01ac70700521c0c01a88c90d0d01fe135819100fe177c2d08087016d01fe026826b032e00a40c880ad0e160c2c010807f0e9502b605586d1009a1c1c1358587105e1bfc05685df007223ec35c80b7090601840b089cd0b6502b605586d1105e1bfc28e88fb0d721bb4343876304160a5c2a682d90a960da403c84d31471013605586d102e6150c05687bd016a01342ef81850e16048406c81190e1106164dc82390e95048605586d10fc21a1c11686ed13721ae43bc870a809b02d405586d10a8605cc05687bd009a1c2c06c8119037a1c2208cc56b0ef21ae2026c26b0072044c343822d03220584059868708c2027c036804d00420bcc23984cd038a15c42b6812082271e641218135132e13ac43f8388816b02b42a181730f7a02d42ef813f0207036434340b5824a044c3c5880d0fb502b613580ad007e08e40cd87f5033204942ef814d02861c0c230878b099a22ca056c26b015a02d404f8103016102d605680ab0da209ac375806d02c2064c0cc8965024a02d42ef870302721d2c343870b01f21f843ed870905e60f5a056c0ab0da202b4381826b11ce036434381170bbe057409c8192822f00e449c40d9826a0e241248a270f1502b605586d104d602b42ef88e710a502d6056826b007200fc2ef809b016a04940c2825b011e03a403682c10f121ae205ac039015a177c04d808f10da00fc13580b501d2064c0b0806c816b09ac3758189138502b6135815d0276048c46d81e10dd608b404f825b0586225c0d740ab84d602d408c80ad031a02ac08b40b581b21e5c13580b5013e0b24036819904b220ca0c3c2b904c5036606c8187020e210a0c3c26b117903660dc826b05ba036405a881901461ce439687c90c5d036616e85fd0dce063c06c88190c1103660dc8027114a0f0c0568113027204ec014854310321a643ab818701b21b320c3c0ad030e09ac4ef40d983720b3c12581730482118418a89c5091e07740ab85cf0bb61844294819f04e627d406c82ac878720643a2418f8dce17f40dc8027114a0b7405681250f1e1864089813902761a3c014873d0fc21d0c1c686c10482063c1f7893f11ee1f6c3c582f509ae0f0c2cd89c705c11e3e135878f0c5d063e08580ad031e09ac3be88c70c451e3e0dc826b0f911b9e0568143019918be08580b685bb02b42fe862f0bbe050c16e462f815a04ec16e45fd813602d216ec0ad030e09ac0c082dd0bbe1684296862285bb02b40c3826b037200a4181825d0c460b7401940b584d61f3c05a4119815a09ac0c2803f0c46096a056c26b0bfa18bc05681190bfa09ac01f8189103518be08c81610c5d04662fe800304d6046416482db04c518be04f8259106601b22fec48d0c5d11e61f68385862a0cfa17bc03f070906e60dc803f02d906e6135816d020e02da08cc26b032218bc08bc03f1035031e39a88170eba20dc40b875d018e196c17b811702321abc07e88550f02074423c81730962128c383882f07de1d043c783150bfa16d208bc8550372045c3c041b98cb61b9c06382f7094612c438383ef0f1e07e435781b90f0d045e32d86e7018e0bdc25184b10e0e0fbc3c787af041207e4125826b105e1d043e48117126e1e223c7c95b01ee1abc16a882f01ba03844d587408dcf19e4434899f10ba1e6c45f812f02f603dc12181db0dcd0bde40b875d01fa21543c081d105ee11e633c80cb0ef61e3a17bc0c7102e1d7417b87eb0d290bde17b8707106a11e41f7885503ea1e0407e8735041204a42cd88070f5e25dc1c186c912b60fec3af86af119a26e41358913033520d60b98781050e21540e8878704921abc2af8243108a1ee438d88650e8111e642a80c7024a05040a1813b0f0e1e2423c8695002a1abc36487af119a285c3af42f7818e278c39a40c78ea620d420e86af0f32090c2af813501fa21543c080c710ba074414385a50cb61c6c2f288450f720e2423a8741138a0bda41ac8170eba1e3c3a9878110aa074408c86af039a03cc42c865b0ebe16d433c806f0e9520ae0a189da86df0dbc1b4832c902f25fc40b48238802177240bc3c70e691c6608485b3820601b2110c04513820d6c0688220837b1c6428540c78cf221a445f885d025e167c06381bd0b65203e4bf8764900f1e243bd81290b361ebc2d147f1821201b23d7c20903f20b8208cc7350f0e04642f786c882331fc423587af0cf2165408c8115134a1d7a3d7c59f00ca0a4414985b30195046608c856b0eb904663f8846b02e616542bd81250f061c1c2358695099a))))) (q (q (q (ReplayFast.packedGroup 6 0xa9c47441ed89a6139448c858a830b058c0c84175874a153a0a1c48d0fb100f601e868c822b058c43b40bf8f7602fa074c5430f8e12cc2a9403d878e0fec0ba8115007a26a40748696807b00f433f823f0d0e09240a183c70e2626a434b803d0cfe08fc0c2868307f6075c3e986810c8a28341c6826d0d2a283c05b41439352050a0dcc23f0af6135427382490afa26ec23686cf05f9061634681b90309078620483c6839b1dbc0aa82910ee1072e018817e837b012c38f89d5052602f20dcc1b90ad61a020dcc03d0bde19fa0dbc3a10a92074c19989b302f200bc2d48309012628b20d7c4cd08f61b4c2a4419f88e624ec230852a832f22bc2c241898836234a046c107047602320bac57d0d2d040e2a5819f0a9102d61ca88a280e316fc1098175068e025c0498256807b01c405a803d05621a0414387590d31022e0b284a1011502d60c480b50d2e00f40cb81030d2a00f40d783950c8a00f408086ee835f00f441286810482092406b8712816b00f405a857b00e21a640c4868d0cc206bc33a8692835f1a5426681af101e11ac3438027036e1a3c4528644836f0fb418a84bf06de0d44214879e835f008c29c847f024a1e243ef8680833f01ec2d341898d1a01c40c48698832f09a43224189807a061406b869303121c4c133818f8d661f1412e41898ad61e24340418593521a5a0aec38701a5040e05a803c81a710042cf898d05f901c6346856f0ada159434b80710d260c143eb4071807a159434b86450cea02ac330403d807a040c038815d0d060d4c069415d8d261a040a1857d0af610042038351098203144fa414381ae1a5a038c03d0d062444038891b02fe076c492862b109901c6341803d06a601c434080d38ae21a62038c683007a2134038891b01a624141d887888277167c1704103807a1a0c33a8353022a1a5a01ec03d0c8901e62cc85e70b9a0c5c026c48f092607740ab403d8206198413580790d2604ec0ae8143007a013434c889b0e9617fc11c8852809b01e43498661009a1a1c110868c809b050c330813b02c2057408180790d260464012826b0f921c643468669105217fa01ec13b029a198401283cf020601e4349811901a21a5401e86990a3a23e4346849507aa0d6c026403d8cc204ec0ae814d004a0f3c08180790d260464068826b11361d2c3ff85ff012200f4026414382760534330810300f21a4c08c802504d612c42578687009a1a541f680910ffe1f9434c413b8cc2040c03c86930232009413585d70d3204ec25884af0d0e1a541f68716827701e43498661020609ac0c08061007e1b1c3f681430bfd046613584a302ca0604030861f0d8d01e6330826b0d060464343804500f2059425087b911be066203cc66102321a1c022846b004a0f3c13586830496034409d869901f206140c484b30d2a234428e818d024a04b40c881f505b20b4c2a68079052e1bdc1c1418d849226f451389968313065c4a28340830b0114135895d004a0f3c068814d02ba23442ff8695096600ea09dc661004a0f3c06881190d0e0114135810311360b143a585a10bfe01fc34641198cc200941f6826b0206092c0c2855f0ac2090c2cd813b02ca046413080611386175c0928091007e18d434c899707b21a5421485f4830b1984012824b04920494096811908c204ee4e281218c5225aa08cc66104d6040c34181650f720184143803f0e3a0642081c68d0d0209043308645004a0f3c08c8697037a1a4c1108687063e1904081824882331a043418837039a04562b286988207233c04340ef851602f2074c5670ad20bec1a5884e81b312843bf40bf863a12dc1ef80ed088102e60a8886e816b02ac32240ad8146229401383e3109620ec1f081ed01de010202ac0ad00aa0baa056c10d05d5022e13382b90c460b24440408181b60b8203fc301132600ca03ec22d05a1017618f8496809b009423c8020807304244634025855200e4135802502ba284c2eb86c1009a0e5c2d7404d80fa1cf4026802502ba022c02e868e809b00940ae808b0d1e00e413589c300fa1cf405586d90eee02d43a0402580fa1cf401c826b004a0134056405d93a21d02026c165009a01fc02e82ef06021cb202ec03904d60172012c03904d6009402ec74b007e2572012c68f00fe00e41358a13003e0bbc0128191119608ac1638262804b1a3c01c8a13004a1d042b881650d8201f439e80ab0db2194410a87010ca1009601c80ab0db209ac116802505a2017203fc07f01021d0425284b3009902b62eb80ac816b189c28b86aa815b254c360408b807209ac0c08a130e96270c465874f0c31020603e873d007220c42b2874280ff01fc02680390e9600fc13581650f721eb405b407f80721d2c022826b00fe05941b3834480ff0114068834080fb01f4110872c80fb0c7c320804d807202ac02e86d8807b229c045803c807302ac36c8745019e1b041358039013619a40598081009900e63a280cf0d8209ac03e809f00fe186401c80b70906274c036407f819e1b04055826b0dda1a3c03f82d905aa07d441e820903f20a6406380bd0e7a12bc46d407f81e209ac05b807f007e01b203fc26b13a501f6135807d0faa0a1c4f682d480fb22ac30c405d905e02b42c3807d0e961cb412481250ae21b04509826b00de017403f88070ca221c4347873d0e861d3c286882b0c31) (ReplayFast.packedGroup 6 0x16a4018420582fa152c2a684e106560ea419881ca82fb084c102414b82a2016403ac17f03fe1dcc3d080dd04260b844fb817c80b301d40688059019305443d58469047e255a039c3b7095a156a02cc0590f9600f202cc14b042e086c02c40499416012202cc10f00b6054403980c90da2042c10b867d0e06140c0d9817310de22a404880dd050e01644fb827b14161ae414e806f13f903263b982930191086e02d8151076e0cec43788a90cfa0374143821b01930a442be80c90195086e02d810f0dba1f0410d827b0eae17ec362421b876e1b7416182310812103c450860c8297085c3d584610295085e39a815100e619f43a9805b0e0e0bfc37c87cb0f0e00f40928487040313ec287891482971cc40a8807300b61bf41db84ad068600ac0be817f025e07d4165407581a2016c0a880750e861d740398709076e19f43aa833b0e6d01d603a856b0d9217ec42d407582a2216c4d380751402052c2b586c0829701cc2b586b880eb01d406b867d0db901d602d810f0586075c2b585fb0d7d01ce18a849480e304cc039405b82a2016c1f587ab0abe0fbc24a83170bd6171404b405b80e21eac234859b05bd01660bd805b03a20162038c14b0f56119c234855f02a21dcc33e824913ee16642df8097084a12e42df8097044e0924092879b007a01c41ae8075040215943ae420184021c24526873684031c3c51486d080eb1d84372870f0ebd01c603a81d100e1052e33e814b10e21d520c7c56b0d89052e2b2814a80eb25a40bf854b0a9a01d41b481cb09e216ec2d5416185021e6c01e414b8cfa1d5c3f4858b0e7a106c189405980b2086a087c10f113a1962087c10f0cba0574087846b0cba08fc30387aa821f19f4193407b88c214743fd876f02360c5c03d85eb0bd217642fa85490a960e9c10b40e78086039c01e80d70cb2191c2b58649048a1e62079c511050208c408f88e081cf22d428885670696211a071c2dd0c95010e0218654814b20fc324404392ce035c02188bb0f11010e06b80f30c96099c071864f0086188c2d080e702c202944b7862c81cf188c4a1404381c6193c079864b04ce08d402180e702ca12840cc40e781e6192c2b280e30c9e039c32d865f0cb2099c4748287031d039e1dc881481c703cc325856b0c92159432f80db0cb2099c1f782010cb608dc071806f01ce059427a84a50fa225940c9868b11c2052a073c0db11ee05cc32580e7050e08f42c7858d0a4a148c1cd82e106f216b417a802f0669039e06d88f710e60bac01e80f1073e09043c68263127e0d1a071c237064a099c31182eb0d66043c01387c901c6039c1f386568403159432f80db01e6192c2b586490cb20fbc47b8901040200f41a284dd099e0d34037825b029a23440b2434d87421adc1bc425b84520a04133862304b60b8c071810e868b0e8413381730a9e169c0378623031d080606d83a109be26242a4854f0a36083412386b70b7a0d344ba835482eb168c10082e08117022c35940db868a0d6c1a7865b06ce15ac2c280d710b619241408659007a137c120893f01b6254c3c4883f0cb2049409486550c861e0c2cc864f068e08340ba436781ae15ac32c88b50c9214444a9803c86b7192c079c2dd10b503be07980ee869f159432f82dd0c960d14470803d01ae19641a7827d12a619221a7c3450eb61612089c04d02250d2e3e88654868b075c32a433d804614043f14233846600f2193c0d70cb10a5e471829710cd0b7616e83018cba15f41fd83c70ca90b762b582dc85f70a642f842dd819e1922168c31510d50b2e2ad829b8a0600f20eac29b0f26075413b4141896205044c542c785f20cb213dc23104f60ba2161c3b70c9904f6336855b08b610d41ca4013827a00f2004c0130012004417842c1828200f2042c55913f6017e1de836700be0214156c7f502e10aa62ae88d2851f27e4223834685171b5401e40a7814e05941c84255846200f20f2c27b007906ee13681bb0f4a0af411182e481d70b9c17688b101d6079403641f9850200f20ddc2e705da0afc164412b84f60a04365411d88c2080c0fc828b025606ec239846107da27140908315091e0a3c1548255098604741ed42558ac20f442cd825505260b82154c31507da0f742cd809305c10a3e17a83ed071e166c1da88d485171f6c14581f904060c541f6878b066600bc26b82f50b5616b413183b507822352145c04d04160bd41d685f70b6e17e40fc831508c2123c3c585d509ae098c294842b0532163a00ec5670ad2007442d42758ce62294321426389ae13ac1b1404d809a1e02130c025114a19ca026c85503f203f41f7885d10a20bd438a8461009a09d450b895b01c2112c19388e5091e09843c584d706c6183c3a6426182561c6a026c3ef08c20984026826284eb214442a81f904120b8417a837909ae1e2c095859a84c70c9c247426184c6113208dc41f0b1501361f78275069e118414585cf04c218542c482950892112c1f983270ac6239408d804c84c30fbc230842104c2112422583f3064e158c08d88e4851718441c1852884eb27241d1826387e2112a130c0e10526112c193804c83b7077c19e415783b6055a12cc41b07bd08e649785bf012d08ae14e8792844302c44f480b2843b03d407d82e080bb05ac29a805c83db090414f827480f7147418b85eb03da20142a5807b069a)) (q (ReplayFast.packedGroup 6 0x29e14c80a6823b082408e4167848a070a03fc26b02cd00de01b807e8247004c091408b84ce022a079c35901e507ae0be81ea85f711ac1cd403d853600f20c3c269030d060e0c1888a85db030c36b4299804a19041e7831e83b307642e9429788660322144c35906ad0856234849083870a24129401b8386006c0274211926e1eba07cc5710191030e07c80c9059e15c4061420382fa129408b40f981f20eb416e821108d60e9c14b857d042a080c1a5828705320d4c33885b500de1672101c3a70af615f41b88297040613641048671004a22dc2c7840105d908563f383a684230e9c2bd873b052e1a9c10882fb05a508461d384e109a2084410a85450ce2162c45b8024875b1cec35343a98ad61cda1d3c6c30e6d0e9621b80c881d70b3c3e080ab04da06ec1d285870eaa1f640758710874b02ac356826d059e21c43e0839f0ea615ec2718711102608e21cfc23706c906ee0dd80c88167100c05940bb868a0e8405d82f909ca153a1cec3cb0e610c9e31182db0776156a09ec47f096a129c3db8305081204f41dd806d086a11620b7c88b064e05ba1cdc8830e7e1d721c9c7a90a710e463a182270d610e2600e8708870709a4019816c86f308fc39943758afa266437e436f88d228fa1b4c27d09b50d9e33880ab0d4d036e3c481c0803b15a406b85650192036c00e840b078e0d9a00ec35900390d9e07c86d681b7159c06d43658216227a1a7c2370d110b8e23184d708e9036e1718413028e042c06d42e386ca18f2061c0c30dad088e136822305c5088604d822085db1724276857a84ef0e543be420d8812181206ac4610915010602080d512f1080626e85dc83f707fc0fc82ec836b1844170852b115902ee0fd820d036a0a741a380bb04ed06ae0f382008347274c0b3c719016e02c401f81aa8247059c0d1812281930d3c064435b8ad607421aac39d0a990d3e2be83fb078e1ce20e8c8590381073e03c854b039e07443c9434d8a42169c2a741af85e623ac0d7434b8af616342c783f10e410d161d083ef0669082e10586f486870a6c29c414183fe05021a0c3b305690cee08582288673049c1218248866309a40fc828b0f4a0adc10d82e4865721e411443278f66155202ac3b311e9011e11b84af04ce011c02a4317853611fa0d0c00503410c4e01286a88113022417042ad881e0f1a0ccc2ad03310c360418678861312bc44b42df848a25044904201809e071201ec201007903ce079803c8283050401e427b84f600f208bc117007904ae095803c806b00d401e407d80fa00f208fc11f00790b2e36d803c856b109c01e42af8e4a00f20d9ca0b0079003e0d9800e852313fc01e4285872600f2141c935007906a60d4803c83d707ac01e428191ba00f213fc4450079098e2a0803c84b71d1c01e425790e600f211ec30d007908e6374803c846b1af401e423191c200f2117c6ed007908b6462803c8453194c01e421f8f9a00f20d1c1a30079086e10f803c80a306cc02842178366144a0dfc1bf0079084e27e803c840f13ec01e4205836614520d3c1a7007907fe114803c838b071401e41c7838e00f20f6c50f00790776288803c8387070c01e41c9839200f20e5c1b3050906b627b803c834b141c01e417f84fe00f209fc13f007904e609c803c828b051401e417d845a00f2063c22f0079020e40b875d0cb6031c37080d9010505860d6803c810705a40418160818b21c43ae40838d92020c438875d0aca1d7c14f88010d221d02041c16902c205a439a865b021609b431788370eba1c4429686c901060a1411482eb0bda1d7c2be80c503d905a606386e082c31abc055865a8287117422c8375077d0406136806702021bea06fc1a5007903660a1881c805306440c98045005101e60ee81df0f25010607080de80770fbc35086a7008200ec35889e30d5a1f84202850b0af21604200812d055d00ee020866300761a9c1f583ef0d420f1c4ff84f90d5a01e405fc7b50fb501e6230812d00f1010635383ef0d4200ec1e482f305fe1ab409987da80771a9c1f586a907de1a84323831d096e215c050896f0c3a00ec02081690642125c19c84ab017e0f3201dc64707d61aa435383ef0d4200ec33180d9093a1ab4087c1330319036632383eb0d521a9c1f786a10076198c18e834105e60bfc14186ac8077215c18e80450942036401d86a4815b0094339866b0146189449680ac816b1a74012866680eb106c21c80b50b1d0126024887100ea05443c4813300b20fac2128565015f1cdc3aa89e30e1101d60a88a0100ea1d843c4813301ae1d5a024c0750092016e06d865c809301d40a8824504ae02443ca8a010c1600c428b804900b615943714049907e00f43c48133050e09140a88173021603242c9843b0d7a0ba40b087370eaa167c14e80af00de00ac0bf82130eba0d7452680488193216c3b0407580620544500814f02ba10042bd857d097a101c284405b85120ad202cc23f047100c601883cf019100c602c815100ea016402d8151006212540be854d0656072c1988726806319f40188059042205e408786e301ae1b72087c059040e00f4018810f0f1204aa087c10f00b6042c0fa88a30ee5052e3a180d70e7900c602c805b02a21dcc3d584950f42157c06e814b040a16e42e18031062a025a018c77302a21e8406e817d092a016c10281ff0612) (q (ReplayFast.packedGroup 6 0x96c14b84548433216c37141f78ece0c3c1e6400384ce07dc02b800303fe084607c81ca83ef0aec13388c30f6d07c6162825c83d314b411641e3855225aa0edc269060609dc0e5809f0fe50756134877c81bf037c3aa89a90e6106ee05183b8822b0b1408a825d012205341c2411d894a04720cec0650f0e0a4c10840df81be1b742bb803710b503ae263853c81bf075407580df0cb207540ce81db037503ae0ce80eb03b7160c1e3873081d70754075865883ab19640ea867703c609f40ed41e38cee07543e586ad04d207a408387a50c460b940f1825c83d307dc0edc83f0d8907560ce821303ba15a4306419d8ace1cc42b586c5048215a4306841510b616140fc865904920e74092888f060e02ac0ce86ac838f0e544ca417b82f6117a0d0c35708b5063e22d8a1d0aad047613289fb021d04360868962822b0b1412f401b8036071a088c10b08b9043e13280ec809b197423081db064a009c1f7804d0cf60a1c08789c5062a053419786b105261e1c4dd82e110aa0e8c2e3410f8e8619ec01286b105260f7c20d80fd07de0b644bc82190b6903061d586ca817b09a40b68107018e015a05dc23b05d50186055883f0cf5015e15d82ea805f1c24017806100ad00be384802f00af1b8c07e8110805f1ac438481730cba015c3658789017a254c09485a510f6166c2cc85e50b52044405d80fb005d02f611f811101ea03ec06081d5017a0b842ca85c108d2054c432809680af1c24358823f0742043c02b82490252166c10e81118e6e266431c410f84da0582054c1150f4901de32e8755006e1b8c055826d0d6208fc3cc82490fa6058436540618156197201bc0c301521d5432e80cf0d961cec35883530cf6009413583cf00c2043c23080d1006a08242c4896a806b09ac384818d008a049409a895d006a08bc318894f006e01b2030c65d0e761ac41a9867b04d6009406786cb05aa0b4c078807700c211842378111117a1c22088c11d105a082421685b480c30b4c0fa82cf04d60594030803f0eea012c0b4410f850e0a543dc86b0815302a4088810f0e060b3c071878106a60a1c14a86770d5a09ac01287c90d65043e2b5810e822320dc06140a9818602a441b410f819e0702054c2dd0ad602a406786c481530c9405480cf021e1992054c0a9004a108c47e81c0815304443c0408d8f76023201cc10b04da08dc1758205069e00e450f80a880730404055810b04da08dc1758205069e00e422783bb00da07c42a984a5004e0f7a01cc277072a042c00e820508ba156c2ab83a50a2e07c403682cd055e00e414f813100461d52054c10b072a0bac00e817b0152063c358417b840a11742ab83f707620d5a054c24b02160eec0bd80b1034202a20bdc395040a042c17583bb00da07c42a9801d03d20ecc257876702f6013c33781c482f710743aa4131856e042c235820502f604c424f82fb060609a419386ef04ed0bee235849f003a1c2433d82050d620a7c3e185170e8615442a9844f104e0e52098c32502610ade00e865c849b0c9c1754131803a19ec098818c82f7007439b801d081e102448f828f003a103c204891f094e081417d86e302f619ec25287be82f70074102840f0812247c25382fb0dc609340bd81f50aae0eec32e87cb0d6209a4311877c82f704c400e817b029a197431082b7063d0dde3e586b0830f09a40c3827685f7007417d836986a619ea17dc01d081e102448f84a7094a151c35882950e3a0af61028552856f22740e887490d610916122866680a3072c02882b3077612220d3c7b7057a069a004c00905b50816102801d0a86287415b82fa86b30d2c14786de840b00741028a1d0e6d081620484cd07f608142bf825a840b00741bf84c904090b6e1d283de834f11440d387b6856f102439b429f8cf600c4358406383e2018c0cc803f045b0afc15e806c839312940b28192834f0e6c064418f82160aec31182b9077611741fb83f5076105fe31182b705b60eec031855881db0d2c14780ec81e7005c42d40a5814a190a076c00905ad023625b80ed0d45005e00b808d0ad608c40fc856701e610344af8241140a0c0c39989fe811b035c046883f031e05262b581c0811b023406b8677003a035c06fc65901b202ac36286ad044e0a7c348873c811b04d420e808d04fa036a046c08d0cc60c0c021408d81ce0364055863a802f15a400b801d06b2035c39883cb082e08c200bc0d70c7a1cc428283cb01e605fc1188255045a0ddc1c0855b034e037c0e484a50292005c32a808d0f4a0da21e5c41d0d4e010c05583030ce209f40e843c18dc2007437143bf84ca11da1dcc3a507c5093624d824c848b0bb41dc83c10dc20efc36e80230a7211fc09287df04890efe1df83c38cea1b8a1e0c4cd077e15ec37143bf81ae0f021dcc3b9077e0f061ad86dc877f035c1dcc15d0dc509163c486b4827f0f94076c0ed077104e609c813f0c3506b60d682b4833b09140ce42cd8b0e0b321dcc5870881018e2c38062876b161c29f43b18b0e110a064c59301910eb621d80c8874f12a406442bf857e032215ec2bd01910aee15d80c8873714dc064435f8a5e0322132c26501910d5e2c880c8858b0b14064434b8ade0322147c56d019108861af828e826f08fc09b420987da1a7a056c2690159047e1ac811e83870fb43f24005800a0882023c0ab008d) (ReplayFast.packedGroup 6 0x19d439b80bb0ca903ee01c80fb04ee1cda07dc0a100ce00e433881ff03f20d9432a40f78a2e0ad2075c26d03fe08e414382b305ee1e4a072c10b015609a4145867a810f07fc04340a185da00e6050803901ca000401b86e306b6037a074c2b304f5039607280a1814200e2072c0eb0072037c0e8806701d203940858147003a09ec15983bb08be10242d840eb81ca00e406f80671062074419d856b113a1ac2074c75d03f2075c2b4819681cb00e412e80de8167090c2ee405387121c1a01cc00101be00e405980530cce20c401b40b781361c42029c0df0166019c05b80530cf502de0fc81d70ad204842c240b3807202cc06f8831000200dc41b86e2816700e406f88310002019c03b81f9087a075c2b4856b06d6161434d863b0fa60b2a01cc277061a00740008037078219ec15b810b04da00e40a382c303ed027e4388093861a019c39b82ed0ce2006c32a4057912a04fc1ef401b84aa09b40fc81a50035005e0338001012609b405586b10d42005c12b80450966015a049c00100ce1b8c36880b5034a108c07485170b15006e118838d023e095c0fd810701ca006a033c0df1192019a03ec53d01d60c840f783b480cf06ec03e806700b501f60dd8067000200dc1e0807d01261d7441b8734812f0c343e586ae8127042c06f801d0262117c1dd80930c46076a049c01d06ee19ea03ec083073e08dc136801d03961df40be82b280e30c64170898112d9019e00080df026a1e641718997048613ac03880670bb901c61f7818c80d709b403e40678b32107c1ff822080bb0c0c0ed82b103950136099832900e100d6026805d00ce024c064400184ee0002004c22d05cd000606f823b006a027c05b885b01be002432e80f7025a049433d865d01561ac411f826d03fe0b3c0b086cb00d6021c38483ef0b32179c2df811d0eba00041d0809706361cba043c4a1131501ae33d865d04da04b409280ab0d6208fc0ff80b3005e1c2418685990b7e01ac0a68087012d01ae136806b03fe064401f822d05d61e941cd81f3037e155c1de837311720f32059c0450322053405940f790b600d433d80ab01ab1e1c35840cd874e0c8a05bc7370caa037c05b8035013e02ee198820e816f00d404f867104da07ec12b8107045902a60668a0d020202dc16481850f49027e06a80de81270d2c425843e80fb011425088bd129e0b24054406b80d60b9443a82e680d70afc0e3822c80bb0e6c026c26905761e9405d809f00d900d6004804d01be00d4274821880af20240cc404d806a015c00480df10b601343f0865c809b04d43f08113083a1ac413581650f1207c4365403590b600d2000c24107d61e1c09689bb000218442e8805d039e01340ac886f04a6024c14e810301f6067c3b6887e80bb133c26e846d071e158a026c3a1039e153c2a48159036e14ac43783d30985012e1358165030204e43d1403582f6015c0b9800901be09dc32e82ed006a020c02586b104d6009402e804d0e120634092807c809b1184026896b05aa0b4c0e980ff01ee16d202ec025079e09ac132805d02ca080c0c0863080971ec407c86ca806b19740de86b1004a0f3c0ba806b0ca2034402580350d9505d6035826b02ca07c436581750f11012e1d0872907d203f402581a700d625f422541a7848201ac12481758ef626ec0ba417b81be014c371412183ba084a02bc85b00ae09dc33d405780ae0bb400480df026606341f78791137a1a1417980fd10aa1e04405897680af037c1e186668013216c004827702f6069c02b865d0216048202bc1a702f6002402b827703fe0bac085865c834f002402b8277045a05f6296805a82f709dc004805704da1972082c02705b60eba063c3bb052e0d5c11981ad11e1015e004817d00ae031c02d81550d61031e0dd805782fa0024082805700b6031c35841058cc6190c063c2bb04d2042c077405782fa002406f80570c8e0aec418865b018e04143db817b034e0e6c064834b051e114c1e28a0506f60ad2063c0df00120aec418865b04f6074202bc00901be06e4418810b0266072410680c908b208441348057051e031c10d8255093205b2108c6af06be1bc2106c10b075a08d417482eb03ca09a431d41c98d4e1cd412a81d483730aec41881b90d5d05f60be841d01bd06ee3f080de83730afc1ca816682fb037c0be889d0cf505f600480df02fa08bc321883102160c3412a8167028e06e4064845906be08320dcc147052e068e1478604828f103c0a3416782160afc0b3822c82fb08bc338417b821619520b3c3bb02120e940bd4155821609a415d812184220b9a077c057046a027e04f89f28013216c00480db84ee1972004c0df0012035607c89530381002613e825b0012037c0b982770d6209ac01281bb01de020c0be821d0e120c7c06a80db024a04b40e4812110c903be135804b0e3e03bc0d186ca8013037c20e827d04b6037c0dc81bd010608740aa82db0012009c13241558e1206f4041823f04961d0c18f8787025a169430b80f90d9603040b3814d077e11840aa896b04be09ca0dcc1b901bd04260848784843b05f41db821d0d1109f613b821884b7096c13b885b0cf509de02980de8427084c302425f898a14a212ec67500b5096e06f823b8266036e07c80da845f227406f40a18cea037a004c28f074a0d2c1f1825b001202841a0421d840a)))) (q (q (ReplayFast.packedGroup 6 0x15843cd401180520004055800f0cf605b4037800506560044365875d120209042cf8080801f00a400f800f0f520004085838304d202dc055801b0af6138c1868015107e05ac4ef86c8801f1ea400080050156058418f8839001e1d042bd842309b213b41fe8526801f046c0078112803f1ea40148001000a00440b0831f02ea0cac1348871016e02bc022400180ae010c000865d003e20e432d8265004605bc076401f8cba007c3d48643016201ea00fc00100ae059409a8181019a0d2c0d2400180ae010c000401b804604f400f811a8003015c073865d01c6006c41c865b0af61334000401b81c60104321801b00f7057432d40018082008c09e8001003f01ec299800f003d02c6011818d00f604943c4810f0c91011603882ef024605ac02240af872e02ea02bc0ad00ad0266092809880af015c32e4099826a065a02bc577035a015a026c04d0105023609a801902620b5a02bc057005200640d440578052063432d805700fb05743214057826a00fe1a580f280270514009818104e20bc4081807b051e035a014c029007e1ac439d86e2807f00a4438803f00ae01f40f0808d107205a2046c023033e23c429d84a703060af41e3407d80ae00fc34e820b034e05a202bc03f0d3a15ec1a984cd02f6198a01fc66f007e1ea403b403f826a0a94122402981a626a43588029007e015c09280d480af1ac402b81350f9619ea02bc1e1021608fc03b809b00fa035c263879b0cf609b4379872b0162064c3188099059100fe358823f0f3a00a40f083790d9615cc48f80d7015d00a61138743011a1c241f78057005219bc01f408d811a0f1a01fc23f0f3619ec136803e8053089c3a180290e120fbc2cb86cb035e015e3ae83a1078e0f244768056835f008c0cf837c826304d4098809b098e208410b419b82ba198a0afc57b09c61f2c18640f3813603cc06b403f846e008c053809b0326066c3fc815f007e1e94177806d013202c2059c57b09da136405940d381a619720cbc131032e026a069c0d3035b04943c3864681a7034c43881a7035320e432d41a7823608141e340d381a61972059c249080202ca069c1a7035215f4203865b01a6190a0d4c7a902f5069e32e88710035069606b8a05015f022c0384017802e02ba000c3930001067e1448000827b04f4000419985320002005c00b0001065e0d7800083230c24000418d868600020c2c3170001015602a8000808f011c0004123824600020a2c14500010606160800082830504000414b802e052a0bec017058d05ee148800080e701cc0004175836600020b7c33d000100f601e80008027004c0004119823200020b0c6bb0001056600b8720829b1c34000414990a6000209fc9e3000104de00b813682731044000413589460002099c637000104c63098000825b127400041218eca000208fc2850001008e0118000823b098c000411b8a720002089c7510001043e3ef800082070a0c00040ff802e17ca07dc1eb000103ce140800081e309fc00040df9006000206dc9eb0001035e1828000817f0d7400040bb92f6000205ac23d000102b606b80008153005c1a840a790520002051c21f000102862798000813f081c000409b890a0002049c4ad0001023e00b82f8811707b4000408788fa000203ec30b000101ee23f800080ef12040004071890e0002033c29b00010136257800080970bfc000404583520ed424b40118002008c144828505360c7c3a887690136023c1fc8010808300040458267014d00e60008023053609941a1828902de0c8a01bc001090e0a3c182402980021aec24e828500f9006e00080230536095409e8552803300040118289021d005e2358001802e00e40008871006d005e06f80db002e0bb400d836700320ea40e8401b802e00e400080df044e006400d804d0126234428e807b02a6046c4c484cf0401006e11f80df0f22005c0008039044e1cb406d867100361bf41f78039002e0bb406d80190e6e03cc39a8001044e1cb4338801b0dfa0e8406f80410d6e02842fa85e906360cb4238878680370bb40338045010e0c7425083108033005c01c80df080a19d4408809e802f036c01c800101be019c00d824b0032012c01485770ad6074433380b504d61f244e686e10f8e005a025c01901b6006c12580390002037c03380290ad6074433380b502ca012c1e783eb08461b4418f858b0a2e11dc12386e0805300e443880ba8033006c06d806700320cc401480d101be02ac01c806700e221c433d81d1045203c44cc80fa80e3037c13086750e8500a606f83cf114a1d2401381d1064a02b200cc0db003602ac12580390002037c033832b03a2070413b867b01e60014186867307d6108c40082a10546091c22b800100e200e2002c0ab04d2189405180050c7e006200dc01b0d3a09dc371856b01fe1ad200dc0df003604cc0e8850b00521ac41e3857313fd00a6117801b81b6000406f806700ee040c33181ff04da006c18680a911a205340148125017d02a601c8001007609b403586a1048e02a4354410380ee037c0a480ff800208fc033873280ef00e4000887100ee19ea073c8710cb9036e00080e301ce036a050c0390742000411380670a920d3428d80a081f700e438280008177000401b86e2814326cc01c83a107de037c199834506360bd43f7403981be00e403380a101f6) (ReplayFast.packedGroup 6 0x22642a9402b8002042c056802b0082000428e800f006a011633583ed062a23a44f0849504a2198c13487e4806b003c01a83ed06e900d600080ab0a3a003c47c8429131a0e1c17e85e30b5a172c047803506c21a82015c0ad061a00ac33d8001001e0c34015866b062a0fb42be87a701fd00ae000825500ce013407d80ab04da060408b8055077606ac0c940078012016c0158839000d00ae0038005061a190c004804d046e00ac02d857b099a154c28b858b0852191c00fc57b09da26bc00f8786800f190c004805b00020014003851d11f210a44c6838705fa172c01a86470002003c1e783af04ce1f943274035800204dc0a98214800b000400480050a8600fc08580350ce60c4c27786c1008a057c06c8742808b06040f280ea806b00d4022867104da011441c810b06ce000427788e90d7e1cdc14389d6808b000441c800f004e229405686b10cf6000413680db021608fc4748249050e049437d83c70e22088c0eb809d0396056c31840358002042c05680350083039433d86b1030213bc09580eb0d9500d601a8001021602ac4d480410d4e079427786be8053000428e858d11f210044c68387005101060008239050e23a201fc655015a26a432e400580120014016830d003a00cc33d8035935219c2019c01d009a00fa016c30d00120074180402b801e011c301800102fe0284193402981c206c2002c00100120c340338255000e042c0028673009a0604055826d0aa600a417540058002042c186800f004e00ac13a800503ca03a403a81088057000412a8067009a02ac136855305d6132c031400780020c3412a8009001e009c00383af0c8601340c0805507be06442188a04800f002418680330c86000412a8067009a03c407d81810aa60154179839907760cd401580a3032a099c0f381ef02e20714003804e80530644031401f82521772004c0ad0002002401a801f001e009c014802d008203e400083ef074221c433d86cb0f12049c43d88a50bc21d0c18a89e5130605f40bc8922805b00a401a864302ba1972014c001005200d2004c0ad006a007c167802d008221c400086b1053e19ec28f800900010106007870902ba19aa004c151009202e44548971001100d6056801f01ce010406282bb04d200d2020c01f00820004167830d0d5e00c405c88a900920ce406e81df0b36176c15540418002007c073800f008221c438486b10cf60fbc11f815101f21b2c3ca859f00b20b4414e4043800227dc018861100f214a2020c001001e09b40268237008202141cd87a480830004007826d009a08dc175808506be018a01cc04d030201da01bc00111aa15744b5401f815a007a019c00f0c9d007e00f80e70002003c1348027114a21c438487c90e85007e056801f0002003c43887090d620a7c33d83ef0a4a22a42c482a7138e022200fca2f003e00b60008029801e21c4017401f81ce020c0268001046e09b400788710d620e443c38125078e14b40808193027201b402f81ef0ab1003e056800f003d008e085826905760554077400f801e008c01488390282150c00c4023800200a401680d10e6a008c16183b70126224c20c8110805b008c39a82c3076e1f74102839500e500a64bf8120802f012c00b402390e2007e09f8736802f024c0c2400f827e1952004c0dd07150006056800105da002400b8001001e1cdc000801f00ba00ca00fc0ab0002006408582690046019c12a824d0605005e0568001002e00a439b80010186091400c802d0046007c05a402d8002006409680c3048a007c0164019803219c2014c0010e6e00041768017006e04d400080390caa00a401fc26d046e01541cf877d0292014201cc1ff030204d4000865504da045c06f4037800201ac32a403390721cd200fc01f0d4d00b61db825500ce156a014c15f0d4d007e11f879b0ce100660ae8734802f02b400740138d4e0de435f400f800228ba004c655000302b400040058d36198c399866480030004004800f000a03e400c824502d226a433d828d0d9500060028009001e000407c8015000a000407c801910720c34008c83f0d9100060048005017a0002004c005002200cc00c80090026091400b86b10182019200bc245041605a2009c0090066004c358801f0dc5004e00280170012004400c80830026082c34e4013803200043c38013024a1c6409881630265004e09a80a7000204fc00c8787024a04c4046809b02661cac18f82ef013a062a004c005002e00cc00880090026005600a867a80130004085826d03960434004401f8bde1b2a00bc011000a007c3588019047e005c3cd867a802f1d7400b83ef07420264124401f80220014009c0191072025a008c005000226a4358801100521b2c2f786e30216006c00f80370026021c1e440298aea00a400fc08b013e247a008c9a9000a00cc365801f0eba1ac4008813f0e1219ec1f78339047e09240a7859f125e16942e685e5005a0d14047834906da0b7c0da402d829e00b40bb822a8067001407c40298aea15cc06b8071024a1e1c15688f0803f047408f803880370a5c2048458802304d40c0803e801f000409f8198800b0014014800113521b8c06786cb02320da2002c001005209a4055800f02da19ec0838011000a02dc019863102d6277c00ac83f0d95001600080ab0cf600143a1826900c21b2c3f98091066e)) (q (ReplayFast.packedGroup 5 0x442a18015001a20e400a819b0a86042c11f80190492006c09280f2802b07a413680138a86042c007883305d60b241d681428023042c007800700260044350866308ca007c00a86a8803f0004007802705b5005600086af0d4e1e6c0a3801b0abe167c478896b0c2212ec4cd4011800e004c3e5830d0f96042c00840138216004c15f822d046a005435780c7077600a40c740158002004c15f8235050e22a40b3830c80270004007810b0026005435086af04aa007c28b802908360e940f186a880531a9c1088458803f019c0648557052e0ecc14788f0802b00040a880310a2e032414b83a5075a00f400a870700161d0200ac2b507660d64005828f0fed004e003810b061a0046338801b028e068a003c10b009a09b40418007110d002e000831507da0cfc127825310ca0a1c2ae81890191000e004805b001200142bb8011000601f400540118002002c0078009000a009c1c3898d05b6193c32386570f0e0c541b7882280170024002802d0022004c005865a802705cc07c80a480170004007800b06720d2c1258027007a03e432786550c920b6c12087890cae049418a8013083600dc1ee81d9012a09e2009c2bb01920d7c06b807080230024002802d02e609bc00887cb0c8d0046000800f004e196c12a82af0c76193c323804305b6054423388650cad002e0828000800f08dc11683bb0016156410281a0800b0024002801f00260004003851d02e6003c01380ad0e120a7c13481c30b16052c20d88c0800f001c00a875d0ad6004200ac01d025e05cc00a87cb0d620ac40ea8861030d001e056875d04aa02b40858029000e1ac2014c001009222a409588a28027007c002800902ba00ac000800f0af610042be80130e0e167c0ac80ff0c0216342c5831501c210ba009c57b099a042c12a80290026001e00381d4802715f41fd83c7002500a612a827b01d20a1c1dd885f0b19007e004805b000a0574002802b0002003c00f857b0afa10041b880a9097e193a00fc0090052001400f802b825e02ca00fc001001e009c20086570af615f40ac82590b15001e03382870572188c2c683bb01ed00160008009001e0014003801f0a3a00ac022801f001e02ac01983ed0e1215ac01a4033800209b4055851d0216003c01980d9006a0c544c889e10ed623a428c849508d20a1c128815705d617340fa835506c500d600086a109de1ae2019c0010a3a1c24358831513c223a41288494805700240028007003e20e4015401f80560c3400e801f006619ea00fc001061a00ac085800f006a19ac1f683150afa0fec3d3801f0cc609a4104841b08b100d6026823704da1df4143857b099a) (q (ReplayFast.packedGroup 4 0x3c00483c7081e25fc48f86b1004a09ac0e1828e801f000409f80270016001c00281cd0f0e003c384873b00ca0b6c1498743062a0dbc2cc871f068d003e0058633000f001c006c9a90cf5001e001803f000a05a40f0804d000e04941e383c907f6035c3c3857d0d6201fc11285310579002e0058005106d001e0018169009a001a005c00313521b8a003c00503c20532002c007001a1c8c0008003000e003409f80050da20e8448b83c707f618e403480f50275001e006800b142a000c0058169001a005c07e82d905aa07f400380ad007e000407e802710e21c24065895b01c2037435888a513561d0a006c0ad00020034438867b027e00ba006c0ad007e0004006800b10e219ec09f80270e120fbc42a819d0d62098413587c9022a201c365400d815a21c405f80390cf5002e0018871015a1b8a004c03f000200843504007807e00041f783eb004e1bfc452803b02a20162002c00307de1b42001c009000a000c00380ad0045001e0008009000a003c013800d000e004416d800a8023003405686b08017003c05680010e120a7c33d87430a2e0544005400780120014001800d03d209b40098001001e009c029800700220054358801d0d5d005600081510062145c00582db0e8600743a04011861a007433d400d800200240018005001e) (ReplayFast.packedGroup 1 0x400182ec800302b4000800503c2002c1e3840f12fe0d4c147891e800302b4006803f0002001c00281e1027e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472822 : (runProg 6 (evenMask 217) (s2472822,get4 s2472822 0) p2472822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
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
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h10 h14 h26 h28 h30 h33 h52 h58 h59 h60 h64 h108 h122 h125 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u9 := (R u26 (R u14 (R u10 Z446 10) 14) 26)
  have u12 := (R u26 (R u14 (R u10 Z452 10) 14) 26)
  have u2 := (R u26 (R u14 (R u10 Z457 10) 14) 26)
  have u42 := (R u26 (R u14 (R u10 Z459 10) 14) 26)
  have u78 := (R u14 Z652 14)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) 60) u64 64)
  have u61 := (R u125 Z3105 125)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2472822 := ⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33),Z1191,(R u14 Z2339 14),Z3753⟩,⟨(R u71 Z365 71),Z1541,(R (R Z2589 u113 113) u122 122),Z4001⟩,⟨Z790,Z1753,Z2791,Z4107⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),(R u101 Z1940 101),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R (R (R Z996 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R Z87 u74 74),Z1212,Z2386,Z3900⟩,⟨Z526,Z1568,Z2674,Z4038⟩,⟨(R u65 Z849 65),Z1814,Z2815,Z4124⟩,⟨(R Z1046 u5 5),Z2028,Z3324,(R Z1046 u5 5)⟩⟩,⟨⟨Z185,(R u57 (R u26 Z1242 26) 57),Z2432,Z3938⟩,⟨(R u14 (R u10 Z653 10) 14),Z1590,(R u37 Z2710 37),Z4057⟩,⟨Z903,(R Z1868 u108 108),Z2858,Z4143⟩,⟨Z1116,(R u57 Z2076 57),Z3425,Z1116⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z1391 u89 89) u123 123),(R u57 Z2490 57),Z3980⟩,⟨(R u7 Z725 7),Z1646,Z2767,Z4075⟩,⟨Z948,(R u101 Z1899 101),(R u57 Z2928 57),Z4167⟩,⟨(R u71 Z1158 71),(R (R Z2218 u105 105) u108 108),Z3632,(R u71 Z1158 71)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1196,Z2356,Z3811⟩,⟨(R u71 Z369 71),Z1554,(R Z2593 u122 122),Z4006⟩,⟨Z802,Z1757,Z2795,Z4112⟩,⟨Z1002,(R u37 (R u7 Z1962 7) 37),Z3231,Z1002⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1219,Z2394,Z3910⟩,⟨Z545,Z1574,Z2680,Z4042⟩,⟨(R u26 Z869 26),Z1822,Z2830,Z4130⟩,⟨Z1056,Z2033,Z3351,Z1056⟩⟩,⟨⟨Z190,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R (R Z2458 u64 64) u176 176),(R Z3944 u12 12)⟩,⟨(R u14 (R u10 Z665 10) 14),Z1598,(R u125 (R u101 Z2734 101) 125),Z4061⟩,⟨(R Z914 u90 90),(R u37 Z1876 37),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4148⟩,⟨Z1128,(R (R (R (R Z2167 u74 74) u105 105) u108 108) u122 122),Z3488,Z1128⟩⟩,⟨⟨(R u71 Z331 71),Z1426,(R u57 Z2503 57),Z3986⟩,⟨(R u71 Z745 71),(R Z1656 u128 128),Z2771,(R Z4086 u42 42)⟩,⟨Z956,(R u37 Z1908 37),(R u125 (R u121 Z3137 121) 125),Z956⟩,⟨(R u71 Z1169 71),Z2228,Z3645,(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1200,Z2367,Z3821⟩,⟨Z493,Z1558,(R (R (R Z2616 u52 52) u59 59) u179 179),Z4010⟩,⟨(R Z808 u78 78),Z1763,Z2799,Z4116⟩,⟨Z1017,(R u101 (R u71 Z1988 71) 101),Z3257,Z1017⟩⟩,⟨⟨(R (R (R Z163 u2 2) u3 3) u12 12),Z1223,Z2409,Z3920⟩,⟨(R (R Z595 u74 74) u108 108),Z1580,Z2689,Z4048⟩,⟨Z877,(R (R Z1842 u52 52) u164 164),Z2836,(R Z4134 u42 42)⟩,⟨(R Z1075 u69 69),Z2049,Z3372,(R Z1075 u69 69)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1358,Z2465,(R Z3949 u12 12)⟩,⟨(R u7 Z710 7),Z1614,Z2755,Z4067⟩,⟨Z926,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R Z2906 u128 128),Z4153⟩,⟨(R u7 Z1137 7),Z2183,Z3505,(R u7 Z1137 7)⟩⟩,⟨⟨(R u7 Z339 7),Z1447,Z2560,(R Z3990 u42 42)⟩,⟨Z758,(R u101 (R u65 Z1698 65) 101),Z2778,Z4094⟩,⟨Z969,(R u37 Z1913 37),(R u125 (R u121 Z3144 121) 125),Z969⟩,⟨(R u71 Z1175 71),(R u37 Z2278 37),Z3666,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1205,(R Z2380 u78 78),Z3854⟩,⟨Z520,Z1563,(R (R Z2642 u113 113) u123 123),Z4016⟩,⟨(R u1 Z821 1),(R (R Z1788 u3 3) u33 33),Z2807,Z4120⟩,⟨Z1021,Z2011,Z3320,Z1021⟩⟩,⟨⟨Z181,Z1227,Z2415,Z3928⟩,⟨Z599,Z1585,(R Z2698 u124 124),Z4053⟩,⟨Z891,Z1860,Z2843,(R Z4139 u42 42)⟩,⟨Z1088,Z2056,Z3386,Z1088⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1384,(R (R Z2484 u108 108) u128 128),(R Z3954 u12 12)⟩,⟨(R u7 Z719 7),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2762,Z4071⟩,⟨(R Z940 u3 3),(R u101 Z1892 101),(R Z2910 u128 128),Z4160⟩,⟨(R u7 Z1145 7),(R (R Z2193 u59 59) u171 171),Z3551,(R u7 Z1145 7)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3995⟩,⟨(R u14 Z772 14),(R (R (R Z1737 u2 2) u33 33) u42 42),Z2784,Z4103⟩,⟨Z982,(R u101 Z1936 101),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z982⟩,⟨Z1184,(R u125 (R u101 Z2322 101) 125),Z3690,Z1184⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1193,(R u14 Z2344 14),Z3754⟩,⟨(R u71 Z366 71),(R (R Z1547 u78 78) u90 90),(R Z2590 u113 113),Z4002⟩,⟨Z791,Z1754,Z2792,Z4108⟩,⟨Z997,(R u101 Z1941 101),Z3204,Z997⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1213,Z2388,Z3902⟩,⟨Z529,Z1569,Z2676,Z4039⟩,⟨(R (R Z859 u89 89) u113 113),Z1817,Z2817,Z4125⟩,⟨Z1050,Z2029,Z3325,Z1050⟩⟩,⟨⟨Z186,(R u57 (R u26 Z1244 26) 57),Z2434,(R Z3940 u12 12)⟩,⟨(R u14 Z656 14),Z1591,(R u37 Z2712 37),Z4058⟩,⟨Z906,(R Z1869 u108 108),Z2859,Z4145⟩,⟨Z1124,(R (R (R Z2086 u9 9) u33 33) u42 42),Z3427,Z1124⟩⟩,⟨⟨(R u71 Z327 71),(R Z1392 u123 123),(R u57 Z2493 57),Z3982⟩,⟨(R u71 Z736 71),Z1653,Z2768,Z4077⟩,⟨Z950,(R u101 (R Z1904 u69 69) 101),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z950⟩,⟨(R u71 Z1161 71),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3635,(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1197,Z2358,Z3816⟩,⟨(R u71 Z370 71),Z1555,Z2594,Z4007⟩,⟨Z803,Z1758,Z2796,Z4113⟩,⟨Z1004,(R u37 (R u7 Z1971 7) 37),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z1004⟩⟩,⟨⟨Z141,Z1220,Z2395,Z3914⟩,⟨Z577,Z1577,Z2683,Z4043⟩,⟨Z871,Z1825,Z2832,Z4131⟩,⟨Z1058,Z2034,Z3352,Z1058⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z1341,(R (R Z2460 u64 64) u176 176),(R Z3945 u12 12)⟩,⟨(R (R (R u14 Z676 14) u30 30) u142 142),Z1603,(R u125 (R u101 Z2740 101) 125),Z4063⟩,⟨(R Z915 u90 90),(R u37 Z1879 37),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4149⟩,⟨Z1129,(R (R (R Z2168 u74 74) u105 105) u122 122),Z3491,Z1129⟩⟩,⟨⟨(R u71 Z332 71),Z1428,Z2541,Z3987⟩,⟨(R u71 Z748 71),(R Z1657 u128 128),Z2772,Z4088⟩,⟨Z958,(R u37 Z1909 37),(R u125 (R u121 Z3138 121) 125),Z958⟩,⟨(R u71 Z1171 71),(R u60 Z2229 60),Z3651,(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1201,Z2369,Z3823⟩,⟨Z512,Z1559,(R (R (R Z2618 u52 52) u59 59) u179 179),Z4011⟩,⟨Z811,Z1765,Z2803,Z4117⟩,⟨Z1018,(R u101 (R u71 Z1997 71) 101),(R (R Z3262 u123 123) u128 128),Z1018⟩⟩,⟨⟨Z178,Z1224,Z2411,(R Z3922 u42 42)⟩,⟨(R (R Z596 u74 74) u108 108),Z1581,Z2692,Z4049⟩,⟨(R u26 Z879 26),(R (R Z1843 u52 52) u164 164),Z2837,(R Z4135 u42 42)⟩,⟨Z1076,Z2051,Z3382,Z1076⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2470,(R Z3950 u12 12)⟩,⟨(R u7 Z713 7),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2757,Z4068⟩,⟨Z932,(R u101 Z1889 101),(R Z2907 u128 128),Z4154⟩,⟨(R u7 Z1139 7),Z2185,Z3524,(R u7 Z1139 7)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3991⟩,⟨(R u14 Z761 14),Z1712,Z2780,Z4096⟩,⟨Z970,(R u101 Z1932 101),(R u125 (R u121 Z3149 121) 125),Z970⟩,⟨Z1177,(R u37 Z2281 37),Z3668,Z1177⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1206,Z2382,Z3866⟩,⟨Z522,Z1564,(R Z2643 u113 113),Z4034⟩,⟨(R u1 Z825 1),(R (R Z1791 u3 3) u33 33),Z2808,Z4121⟩,⟨Z1022,Z2022,Z3321,Z1022⟩⟩,⟨⟨Z182,Z1228,Z2418,Z3930⟩,⟨(R u14 Z602 14),Z1586,Z2700,Z4054⟩,⟨Z894,(R Z1865 u108 108),Z2850,Z4140⟩,⟨Z1089,Z2057,Z3388,Z1089⟩⟩,⟨⟨(R u71 Z319 71),(R Z1388 u89 89),(R Z2485 u128 128),(R Z3956 u12 12)⟩,⟨(R u7 Z720 7),Z1634,Z2764,Z4072⟩,⟨Z944,(R u101 Z1895 101),(R Z2911 u128 128),Z4161⟩,⟨(R u7 Z1146 7),(R (R Z2194 u59 59) u171 171),Z3609,(R u7 Z1146 7)⟩⟩,⟨⟨(R u7 Z344 7),Z1528,Z2579,Z3997⟩,⟨(R u14 Z773 14),Z1749,Z2786,Z4104⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),(R u101 Z1937 101),(R (R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64) u190 190),(R (R (R Z992 u28 28) u52 52) u148 148)⟩,⟨Z1186,Z2329,Z3691,Z1186⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1194,(R u14 Z2345 14),Z3756⟩,⟨(R u71 Z367 71),(R (R Z1551 u78 78) u90 90),(R (R Z2591 u113 113) u122 122),Z4004⟩,⟨Z794,Z1755,Z2793,Z4109⟩,⟨Z999,Z1957,(R (R Z3210 u122 122) u128 128),Z999⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1215,Z2389,Z3906⟩,⟨Z531,Z1571,Z2677,Z4040⟩,⟨Z864,Z1818,Z2824,Z4128⟩,⟨Z1051,Z2030,Z3327,Z1051⟩⟩,⟨⟨Z187,(R u57 Z1248 57),Z2435,(R Z3941 u12 12)⟩,⟨(R u14 (R u10 Z659 10) 14),Z1592,(R u37 Z2716 37),Z4059⟩,⟨Z909,(R Z1870 u108 108),Z2863,Z4146⟩,⟨Z1125,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3430,Z1125⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z1393 u89 89) u123 123),(R u57 Z2497 57),Z3983⟩,⟨(R u71 Z739 71),(R Z1654 u128 128),Z2769,Z4078⟩,⟨Z952,(R u37 Z1906 37),(R u125 (R u121 Z3132 121) 125),Z952⟩,⟨(R u71 Z1163 71),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3641,(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1198,Z2361,Z3818⟩,⟨Z386,Z1556,Z2606,(R Z4008 u42 42)⟩,⟨Z804,Z1760,Z2797,(R Z4114 u42 42)⟩,⟨Z1008,(R u37 (R u7 Z1973 7) 37),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z1008⟩⟩,⟨⟨Z160,Z1221,Z2401,Z3916⟩,⟨(R Z593 u74 74),Z1578,Z2685,Z4044⟩,⟨(R u26 Z873 26),(R (R Z1839 u52 52) u164 164),Z2833,(R Z4132 u42 42)⟩,⟨Z1060,Z2035,Z3353,Z1060⟩⟩,⟨⟨Z285,Z1353,(R (R Z2461 u64 64) u176 176),(R Z3947 u12 12)⟩,⟨Z705,Z1605,Z2753,Z4064⟩,⟨Z917,(R u37 Z1880 37),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4151⟩,⟨(R u7 Z1132 7),(R (R (R Z2169 u74 74) u108 108) u122 122),Z3500,(R u7 Z1132 7)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1437,Z2548,Z3988⟩,⟨(R u71 Z749 71),(R Z1658 u128 128),Z2773,Z4090⟩,⟨Z961,(R u37 Z1910 37),(R u125 (R u121 Z3142 121) 125),Z961⟩,⟨(R u71 Z1172 71),(R u60 Z2231 60),Z3663,(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1202,Z2372,Z3824⟩,⟨(R (R (R Z514 u3 3) u9 9) u12 12),Z1560,(R (R (R Z2619 u52 52) u59 59) u179 179),Z4013⟩,⟨(R u1 Z814 1),Z1773,Z2804,Z4118⟩,⟨Z1019,(R u101 (R u71 Z1999 71) 101),Z3317,Z1019⟩⟩,⟨⟨Z179,Z1225,Z2412,Z3924⟩,⟨(R Z597 u108 108),Z1582,(R Z2694 u124 124),Z4050⟩,⟨(R u26 Z882 26),(R (R Z1844 u52 52) u164 164),Z2839,(R Z4136 u42 42)⟩,⟨Z1077,Z2053,Z3384,Z1077⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R Z2482 u108 108) u128 128),(R (R Z3951 u12 12) u42 42)⟩,⟨(R u7 Z714 7),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2758,Z4069⟩,⟨Z935,(R u101 Z1890 101),Z2908,Z4156⟩,⟨(R u7 Z1141 7),Z2188,Z3545,(R u7 Z1141 7)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3992⟩,⟨(R u14 Z762 14),Z1724,Z2781,Z4100⟩,⟨Z971,(R u101 Z1933 101),(R u125 (R u121 Z3150 121) 125),Z971⟩,⟨Z1182,(R u37 Z2285 37),Z3670,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1209,Z2383,Z3868⟩,⟨Z523,Z1565,(R (R Z2644 u113 113) u123 123),Z4035⟩,⟨(R u65 Z840 65),Z1799,Z2811,Z4122⟩,⟨Z1023,Z2023,Z3322,Z1023⟩⟩,⟨⟨Z183,Z1229,Z2427,Z3932⟩,⟨(R (R Z625 u5 5) u9 9),Z1588,(R u37 Z2703 37),Z4055⟩,⟨Z897,(R Z1866 u108 108),Z2855,Z4141⟩,⟨(R (R Z1097 u30 30) u150 150),Z2059,Z3390,(R (R Z1097 u30 30) u150 150)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1389 u89 89) u123 123),(R (R Z2486 u108 108) u128 128),(R Z3958 u12 12)⟩,⟨(R u7 Z722 7),Z1635,Z2765,Z4073⟩,⟨Z945,(R u101 Z1896 101),(R u57 Z2926 57),Z4163⟩,⟨(R u7 Z1148 7),(R (R Z2195 u59 59) u171 171),Z3610,(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z362 71),Z1530,Z2583,Z3998⟩,⟨(R u14 Z774 14),Z1750,Z2788,(R Z4105 u42 42)⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),(R u101 Z1938 101),(R (R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64) u190 190),(R (R (R Z994 u28 28) u52 52) u148 148)⟩,⟨Z1187,Z2332,Z3696,Z1187⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1195,(R u14 Z2349 14),Z3810⟩,⟨(R u71 Z368 71),Z1553,(R (R Z2592 u113 113) u122 122),Z4005⟩,⟨Z801,Z1756,Z2794,Z4110⟩,⟨Z1000,Z1958,Z3211,Z1000⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1217,Z2392,Z3908⟩,⟨Z535,Z1572,Z2679,(R Z4041 u42 42)⟩,⟨(R u26 Z866 26),Z1819,Z2829,Z4129⟩,⟨Z1054,Z2031,Z3328,Z1054⟩⟩,⟨⟨Z189,(R u26 (R u10 Z1296 10) 26),(R (R Z2456 u64 64) u176 176),(R Z3943 u12 12)⟩,⟨(R u14 (R u10 Z663 10) 14),Z1597,(R u101 Z2729 101),Z4060⟩,⟨(R Z911 u90 90),(R u37 Z1873 37),Z2869,Z4147⟩,⟨Z1126,(R (R (R (R Z2166 u74 74) u105 105) u108 108) u122 122),Z3446,Z1126⟩⟩,⟨⟨(R u71 Z330 71),Z1425,(R u57 Z2499 57),Z3984⟩,⟨(R u71 Z740 71),(R Z1655 u128 128),Z2770,Z4080⟩,⟨Z954,(R u37 Z1907 37),(R u125 (R u121 Z3136 121) 125),Z954⟩,⟨(R u71 Z1167 71),(R (R Z2222 u105 105) u123 123),Z3644,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1199,Z2366,Z3820⟩,⟨(R (R (R Z436 u74 74) u89 89) u105 105),Z1557,(R (R (R Z2615 u52 52) u59 59) u179 179),Z4009⟩,⟨(R Z806 u78 78),Z1761,Z2798,(R Z4115 u42 42)⟩,⟨Z1009,(R u37 (R u7 Z1974 7) 37),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z1009⟩⟩,⟨⟨(R (R (R Z162 u2 2) u3 3) u12 12),Z1222,Z2404,Z3919⟩,⟨(R (R Z594 u74 74) u108 108),Z1579,Z2686,Z4046⟩,⟨(R u26 Z875 26),(R (R Z1841 u52 52) u164 164),Z2834,(R Z4133 u42 42)⟩,⟨(R Z1073 u69 69),Z2048,Z3359,(R Z1073 u69 69)⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z1355,Z2463,(R Z3948 u12 12)⟩,⟨(R u7 Z707 7),Z1606,Z2754,Z4066⟩,⟨Z922,(R u37 Z1885 37),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4152⟩,⟨(R u7 Z1135 7),Z2170,Z3501,(R u7 Z1135 7)⟩⟩,⟨⟨Z334,(R (R Z1444 u90 90) u124 124),Z2551,Z3989⟩,⟨(R u71 Z751 71),(R u101 (R u65 Z1692 65) 101),Z2776,Z4092⟩,⟨Z964,(R u37 Z1911 37),(R u125 (R u121 Z3143 121) 125),Z964⟩,⟨(R u71 Z1174 71),(R u60 Z2240 60),Z3665,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1203,(R Z2377 u78 78),Z3825⟩,⟨(R (R (R Z515 u3 3) u9 9) u12 12),Z1562,(R (R Z2641 u113 113) u123 123),Z4015⟩,⟨(R u1 Z817 1),(R (R Z1787 u3 3) u33 33),Z2806,Z4119⟩,⟨Z1020,(R u101 (R u71 Z2000 71) 101),Z3319,Z1020⟩⟩,⟨⟨Z180,Z1226,Z2414,Z3926⟩,⟨(R (R Z598 u74 74) u108 108),Z1584,(R Z2697 u124 124),Z4052⟩,⟨(R Z887 u2 2),Z1848,Z2841,(R Z4138 u42 42)⟩,⟨Z1083,Z2054,Z3385,Z1083⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2483 u108 108),(R Z3952 u12 12)⟩,⟨(R u7 Z716 7),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2760,(R Z4070 u42 42)⟩,⟨(R Z938 u3 3),(R u101 Z1891 101),(R Z2909 u128 128),Z4157⟩,⟨(R u7 Z1143 7),(R (R Z2191 u59 59) u171 171),Z3550,(R u7 Z1143 7)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3993⟩,⟨Z768,(R (R (R Z1734 u2 2) u33 33) u42 42),Z2783,Z4102⟩,⟨Z973,(R u101 Z1934 101),Z3158,Z973⟩,⟨Z1183,(R u101 Z2304 101),Z3689,Z1183⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1210,Z2385,(R Z3896 u12 12)⟩,⟨Z525,Z1566,(R (R Z2646 u113 113) u123 123),Z4037⟩,⟨(R u65 Z843 65),Z1813,Z2813,Z4123⟩,⟨Z1032,Z2025,Z3323,Z1032⟩⟩,⟨⟨Z184,(R u57 (R u26 Z1239 26) 57),Z2430,Z3936⟩,⟨Z637,Z1589,(R u37 Z2706 37),(R Z4056 u42 42)⟩,⟨Z902,Z1867,Z2856,Z4142⟩,⟨Z1111,Z2060,Z3424,Z1111⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1390 u89 89) u123 123),(R (R Z2487 u108 108) u128 128),(R Z3959 u12 12)⟩,⟨(R u7 Z723 7),Z1644,Z2766,Z4074⟩,⟨Z947,(R u101 Z1898 101),(R u57 Z2927 57),Z4164⟩,⟨(R u7 Z1149 7),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3613,(R u7 Z1149 7)⟩⟩,⟨⟨(R u71 Z363 71),Z1535,(R (R Z2588 u113 113) u122 122),Z4000⟩,⟨Z778,Z1752,Z2790,Z4106⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),(R u101 Z1939 101),(R (R (R (R Z3183 u30 30) u58 58) u61 61) u190 190),(R (R (R Z995 u28 28) u52 52) u148 148)⟩,⟨Z1189,(R u14 Z2333 14),Z3703,Z1189⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472822 ok2472822)
