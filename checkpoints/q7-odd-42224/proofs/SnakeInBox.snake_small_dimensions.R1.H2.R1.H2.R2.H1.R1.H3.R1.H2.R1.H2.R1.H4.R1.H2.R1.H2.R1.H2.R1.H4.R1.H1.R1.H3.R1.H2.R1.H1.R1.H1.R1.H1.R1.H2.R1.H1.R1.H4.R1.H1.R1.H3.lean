import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2296097 : Store4 := (node (node (node (node (node (lf 141839281831942) (lf 104466222637210) (lf 3285391) (lf 141839281831942)) (node (lf 10182981046451145187346) (lf 128106595147913) (lf 14228185172) (lf 10182981046451145187346)) (node (lf 35736342749209) (lf 118761685827734) (lf 123156845821996) (lf 35736342749209)) (node (lf 846773498580123788) (lf 1925283) (lf 17046683727) (lf 846773498580123788))) (node (node (lf 9740205143287027277830) (lf 1564735) (lf 3244315) (lf 9740205143287027277830)) (node (lf 963857191877664902) (lf 761933) (lf 102264782405656) (lf 963857191877664902)) (node (lf 106113677893785) (lf 123709622395033) (lf 12483739706) (lf 106113677893785)) (node (lf 16040452263) (lf 1957999) (lf 17047683198) (lf 16040452263))) (node (node (lf 647199) (lf 105015911309487) (lf 3244363) (lf 647199)) (node (lf 1269787) (lf 5436448841) (lf 109961632350236) (lf 1269787)) (node (lf 368681) (lf 6510321693) (lf 117660227125306) (lf 368681)) (node (lf 97318524526761) (lf 974899) (lf 97318524526761) (lf 97318524526761))) (node (node (lf 10805715081) (lf 869299194305052832) (lf 11543085063) (lf 10805715081)) (node (lf 1302559) (lf 50583239802900) (lf 13892911144) (lf 1302559)) (node (lf 127555161366694) (lf 123710025162911) (lf 116561655005256) (lf 127555161366694)) (node (lf 1540277) (lf 69826371108926) (lf 1540277) (lf 1540277)))) (node (node (node (lf 73735) (lf 106115557187765) (lf 3178761) (lf 73735)) (node (lf 117110136348821) (lf 1044953874766045320) (lf 15033491552) (lf 117110136348821)) (node (lf 53328528777241) (lf 119311441764505) (lf 12215287860) (lf 53328528777241)) (node (lf 1433647) (lf 64878098825254) (lf 126458065109076) (lf 1433647))) (node (node (lf 110512261177481) (lf 69823350956079) (lf 3309863) (lf 110512261177481)) (node (lf 17593863946260) (lf 14832738445) (lf 116558433779736) (lf 17593863946260)) (node (lf 123705863905425) (lf 6107586587) (lf 1695926) (lf 123705863905425)) (node (lf 35737416622121) (lf 7449927727) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 1433745) (lf 140200551833759) (lf 3318163) (lf 1433745)) (node (lf 10404368998033204142098) (lf 5436416017) (lf 117658213859356) (lf 10404368998033204142098)) (node (lf 10846892702916925472774) (lf 123709890928845) (lf 139650460008506) (lf 10846892702916925472774)) (node (lf 97318390276241) (lf 8523800663) (lf 97318390276241) (lf 97318390276241))) (node (node (lf 7674638256168252833928) (lf 178126521466952) (lf 1490951) (lf 7674638256168252833928)) (node (lf 4228112411) (lf 14497259668) (lf 126455112319016) (lf 4228112411)) (node (lf 127555161366664) (lf 53332690051153) (lf 16644636744) (lf 127555161366664)) (node (lf 104465886920854) (lf 17114800353) (lf 104465886920854) (lf 104465886920854)))) (node (node (node (lf 1122439) (lf 103916399665309) (lf 3244301) (lf 1122439)) (node (lf 47830433718291) (lf 1486246157188972620) (lf 2031751) (lf 47830433718291)) (node (lf 53328528744465) (lf 119311441666201) (lf 12080242740) (lf 53328528744465)) (node (lf 7449468971) (lf 136904835915945) (lf 126458199326806) (lf 7449468971))) (node (node (lf 1207006484530069517) (lf 11732417495893935505438) (lf 3178801) (lf 1207006484530069517)) (node (lf 88520954929301) (lf 647239) (lf 16644243480) (lf 88520954929301)) (node (lf 11476983971) (lf 14967070875) (lf 15436529766) (lf 11476983971)) (node (lf 3288703017) (lf 1144045712696787118) (lf 3288703017) (lf 3288703017))) (node (node (lf 1187857) (lf 4362584112) (lf 3187075) (lf 1187857)) (node (lf 1286173) (lf 1008921229322191048) (lf 139648446742556) (lf 1286173)) (node (lf 127005875314855) (lf 53332690034775) (lf 116561118134336) (lf 127005875314855)) (node (lf 3557187619) (lf 16712007896) (lf 3557187619) (lf 3557187619))) (node (node (lf 29138736029715) (lf 12027736546106405347334) (lf 12885426183) (lf 29138736029715)) (node (lf 10671579287) (lf 531476438915366982) (lf 12215222316) (lf 10671579287)) (node (lf 10994736874783114616866) (lf 53332622934048) (lf 14362001487) (lf 10994736874783114616866)) (node (lf 104465886920854) (lf 17047683296) (lf 104465886920854) (lf 104465886920854)))) (node (node (node (lf 1122313) (lf 106115557073053) (lf 3260687) (lf 1122313)) (node (lf 118208171548823) (lf 1925327) (lf 92369177608216) (lf 118208171548823)) (node (lf 106113677910173) (lf 123709622493337) (lf 123157382692916) (lf 106113677910173)) (node (lf 16040468655) (lf 7449960491) (lf 16644833376) (lf 16040468655))) (node (node (lf 139271) (lf 106115691405471) (lf 3227975) (lf 139271)) (node (lf 972865490711134356) (lf 1695943) (lf 98966515908636) (lf 972865490711134356)) (node (lf 335907) (lf 6241869909) (lf 109963645616186) (lf 335907)) (node (lf 4362477609) (lf 7382630448) (lf 4362477609) (lf 4362477609))) (node (node (lf 3288604689) (lf 4362469408) (lf 10469212167) (lf 3288604689)) (node (lf 6936696433977169445004) (lf 6107619411) (lf 102265856147496) (lf 6936696433977169445004)) (node (lf 1384489) (lf 69825498701855) (lf 16644571200) (lf 1384489)) (node (lf 1482805) (lf 69826438225983) (lf 1482805) (lf 1482805))) (node (node (lf 29139004497941) (lf 1035945575865442438) (lf 1695751) (lf 29139004497941)) (node (lf 14966579351) (lf 119311441649815) (lf 11543371820) (lf 14966579351)) (node (lf 1053937981860438178) (lf 15101321437) (lf 15435874383) (lf 1053937981860438178)) (node (lf 34088820293658) (lf 3187075) (lf 34088820293658) (lf 34088820293658))))) (node (node (node (node (lf 1335431) (lf 855787295844155546) (lf 3293443) (lf 1335431)) (node (lf 99516339658901) (lf 1044953874766045382) (lf 14362001415) (lf 99516339658901)) (node (lf 53328528793625) (lf 123709622509781) (lf 126455380754476) (lf 53328528793625)) (node (lf 1062952877965025450) (lf 1892455) (lf 17047347326) (lf 1062952877965025450))) (node (node (lf 9740205152083120300038) (lf 35738356244527) (lf 3178785) (lf 9740205152083120300038)) (node (lf 1253401) (lf 630797) (lf 105563317338136) (lf 1253401)) (node (lf 123705863938201) (lf 136904298930329) (lf 12886392896) (lf 123705863938201)) (node (lf 16040583343) (lf 7449960551) (lf 16040583343) (lf 16040583343))) (node (node (lf 647215) (lf 105015911309471) (lf 3260747) (lf 647215)) (node (lf 32437673631771) (lf 6510223437) (lf 10469629980) (lf 32437673631771)) (node (lf 434217) (lf 6241820701) (lf 123157785346106) (lf 434217)) (node (lf 106114751783085) (lf 679987) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 11879456905) (lf 630857) (lf 11543830572) (lf 11879456905)) (node (lf 2214846491) (lf 14765719765) (lf 116559507521576) (lf 2214846491)) (node (lf 1044931881915957384) (lf 8265145767599913156766) (lf 117661166649416) (lf 1044931881915957384)) (node (lf 12617949332) (lf 17114718399) (lf 12617949332) (lf 12617949332)))) (node (node (node (lf 188423) (lf 106115557187757) (lf 3227913) (lf 188423)) (node (lf 98966516727957) (lf 647245) (lf 15435874311) (lf 98966516727957)) (node (lf 35736342732817) (lf 136904298930391) (lf 102266661453876) (lf 35736342732817)) (node (lf 3288719399) (lf 128108608413863) (lf 16644735060) (lf 3288719399))) (node (node (lf 110512261243017) (lf 69823350956063) (lf 3326247) (lf 110512261243017)) (node (lf 13745371906056) (lf 15906480269) (lf 117657945423896) (lf 13745371906056)) (node (lf 1335331) (lf 423388948615282714) (lf 14228570196) (lf 1335331)) (node (lf 3288719401) (lf 8523735087) (lf 3288719401) (lf 3288719401))) (node (node (lf 1695889) (lf 9371810785588751483038) (lf 3285391) (lf 1695889)) (node (lf 102815008792731) (lf 6510223377) (lf 123155772080156) (lf 102815008792731)) (node (lf 10847144907794593103878) (lf 123709890928797) (lf 109964048269376) (lf 10847144907794593103878)) (node (lf 106114751766673) (lf 7986798679) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 1812111379) (lf 1630279) (lf 1491079) (lf 1812111379)) (node (lf 4228112407) (lf 14765695124) (lf 16644374568) (lf 4228112407)) (node (lf 32438613270563) (lf 53332689952801) (lf 139651399532616) (lf 32438613270563)) (node (lf 12752183462) (lf 17114800321) (lf 12752183462) (lf 12752183462)))) (node (node (node (lf 1237127) (lf 103916399599773) (lf 3162383) (lf 1237127)) (node (lf 47830836387863) (lf 1695949) (lf 17046683655) (lf 47830836387863)) (node (lf 53330676293657) (lf 136903762043033) (lf 13893009460) (lf 53330676293657)) (node (lf 4228243495) (lf 128108608430249) (lf 16644751446) (lf 4228243495))) (node (node (lf 95118293082253) (lf 11732696719070832476190) (lf 3277119) (lf 95118293082253)) (node (lf 84122774184073) (lf 778319) (lf 139648178307096) (lf 84122774184073)) (node (lf 1368227) (lf 1810525) (lf 2031798) (lf 1368227)) (node (lf 4362477613) (lf 7449747505) (lf 4362477613) (lf 4362477613))) (node (node (lf 3288473613) (lf 4362584096) (lf 3219847) (lf 3288473613)) (node (lf 144131132739452940) (lf 5839167571) (lf 94569274638376) (lf 144131132739452940)) (node (lf 100617059360931) (lf 69825498701915) (lf 117660629778496) (lf 100617059360931)) (node (lf 3557187603) (lf 2089087) (lf 3557187603) (lf 3557187603))) (node (node (lf 46730922074131) (lf 12027736550504854511622) (lf 12886007872) (lf 46730922074131)) (node (lf 12819095707) (lf 531476438915366934) (lf 102266124582956) (lf 12819095707)) (node (lf 102816082665643) (lf 436900847076114464) (lf 14362992726) (lf 102816082665643)) (node (lf 104465886920854) (lf 17047486656) (lf 104465886920854) (lf 104465886920854)))) (node (node (node (lf 22541666230281) (lf 103915996946589) (lf 3178773) (lf 22541666230281)) (node (lf 118209782161559) (lf 1925339) (lf 94568200896536) (lf 118209782161559)) (node (lf 106113677910169) (lf 136903762026697) (lf 126455917625396) (lf 106113677910169)) (node (lf 11745452199) (lf 7382851626) (lf 139653010145376) (lf 11745452199))) (node (node (lf 253969) (lf 106115691372719) (lf 3342663) (lf 253969)) (node (lf 972861642219094152) (lf 1827023) (lf 12215091228) (lf 972861642219094152)) (node (lf 368675) (lf 6510321749) (lf 12482895930) (lf 368675)) (node (lf 3288670225) (lf 7382630448) (lf 3288670225) (lf 3288670225))) (node (node (lf 5436088337) (lf 12953575601) (lf 10470088732) (lf 5436088337)) (node (lf 8117288054694580748428) (lf 5839151123) (lf 105564391079976) (lf 8117288054694580748428)) (node (lf 3288670247) (lf 69825364451415) (lf 139650862661696) (lf 3288670247)) (node (lf 3557187605) (lf 69826908110942) (lf 3557187605) (lf 3557187605))) (node (node (lf 46731190542357) (lf 1646665) (lf 1105999) (lf 46731190542357)) (node (lf 14966841503) (lf 122060287959238) (lf 13892943916) (lf 14966841503)) (node (lf 1417261) (lf 8302034753247350751392) (lf 15436734566) (lf 1417261)) (node (lf 32438948806682) (lf 3195139) (lf 32438948806682) (lf 32438948806682))))) (node (node (node (node (lf 1327238) (lf 103366643761306) (lf 3326211) (lf 1327238)) (node (lf 117108525703317) (lf 972891882211819656) (lf 14362402902) (lf 117108525703317)) (node (lf 53330676293663) (lf 119311441764553) (lf 16644407340) (lf 53330676293663)) (node (lf 1062952877763674252) (lf 64878568857670) (lf 117661971955796) (lf 1062952877763674252))) (node (node (lf 92919001391241) (lf 35738356244511) (lf 3211559) (lf 92919001391241)) (node (lf 18143619768341) (lf 14832771277) (lf 109961363914776) (lf 18143619768341)) (node (lf 106113677893777) (lf 136903761928345) (lf 13423263816) (lf 106113677893777)) (node (lf 1450033) (lf 8523735147) (lf 1450033) (lf 1450033))) (node (node (lf 9961593105864873607174) (lf 140200551866551) (lf 3342667) (lf 9961593105864873607174)) (node (lf 32437539397651) (lf 6510223433) (lf 13892812828) (lf 32437539397651)) (node (lf 434221) (lf 6241755165) (lf 126456320278586) (lf 434221)) (node (lf 106114751783081) (lf 7919517746) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 11879587985) (lf 696393) (lf 12080021511) (lf 11879587985)) (node (lf 4228128799) (lf 120960776315028) (lf 117659019165736) (lf 4228128799)) (node (lf 127554691580040) (lf 9371954918371161129118) (lf 123158724870216) (lf 127554691580040)) (node (lf 1482900) (lf 17114587327) (lf 1482900) (lf 1482900)))) (node (node (node (lf 319495) (lf 106115557187741) (lf 3178765) (lf 319495)) (node (lf 116558702772373) (lf 745551) (lf 15436144742) (lf 116558702772373)) (node (lf 53330676293661) (lf 123709622509721) (lf 105565196386356) (lf 53330676293661)) (node (lf 4228259887) (lf 1071984270166769830) (lf 139652204838996) (lf 4228259887))) (node (node (lf 900803498022609030) (lf 69823216705583) (lf 3195179) (lf 900803498022609030)) (node (lf 17593863946248) (lf 1695823) (lf 123155503644696) (lf 17593863946248)) (node (lf 319523) (lf 14967087323) (lf 14362787926) (lf 319523)) (node (lf 4362477615) (lf 69826438324327) (lf 4362477615) (lf 4362477615))) (node (node (lf 1433759) (lf 1581121) (lf 3252619) (lf 1433759)) (node (lf 120409073885339) (lf 101553310987325458780586000) (lf 126454307012636) (lf 120409073885339)) (node (lf 100616656707747) (lf 1008927827197264028) (lf 12885549120) (lf 100616656707747)) (node (lf 106114751733905) (lf 1684415537855905878) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 5570207763) (lf 56630687899719) (lf 12482723847) (lf 5570207763)) (node (lf 6375858207) (lf 1761367) (lf 139649252048936) (lf 6375858207)) (node (lf 58827831877675) (lf 53332622934096) (lf 14227767375) (lf 58827831877675)) (node (lf 12752183446) (lf 17114603713) (lf 12752183446) (lf 12752183446)))) (node (node (node (lf 1368199) (lf 106115557138605) (lf 3211535) (lf 1368199)) (node (lf 10256777031044682629126) (lf 1925325) (lf 17046757502) (lf 10256777031044682629126)) (node (lf 53330676293649) (lf 123709622493385) (lf 116560312827956) (lf 53330676293649)) (node (lf 7449600047) (lf 136904835670185) (lf 139652339056726) (lf 7449600047))) (node (node (lf 112711552966797) (lf 106115691405495) (lf 3350935) (lf 112711552966797)) (node (lf 119307280507029) (lf 909391) (lf 92369446043676) (lf 119307280507029)) (node (lf 1400995) (lf 53332555817045) (lf 17047142526) (lf 1400995)) (node (lf 3288702993) (lf 901200) (lf 3288702993) (lf 3288702993))) (node (node (lf 3288473609) (lf 35738289045536) (lf 10200743943) (lf 3288473609)) (node (lf 414348759850500116) (lf 6107603027) (lf 98967321215016) (lf 414348759850500116)) (node (lf 127005875298467) (lf 69825498701911) (lf 123158187999296) (lf 127005875298467)) (node (lf 3959840803) (lf 69826975227967) (lf 3959840803) (lf 3959840803))) (node (node (lf 29139004465171) (lf 963883583378350214) (lf 13422362631) (lf 29139004465171)) (node (lf 14966579355) (lf 531472590289027094) (lf 105564659515436) (lf 14966579355)) (node (lf 102815948431523) (lf 53332622835744) (lf 15033172047) (lf 102815948431523)) (node (lf 1531963) (lf 16644833472) (lf 1531963) (lf 1531963)))) (node (node (node (lf 40133852274697) (lf 864795044787683500) (lf 3277079) (lf 40133852274697)) (node (lf 118209782210711) (lf 128657491869900) (lf 98966247473176) (lf 118209782210711)) (node (lf 123705863954585) (lf 136903762026649) (lf 16644472884) (lf 123705863954585)) (node (lf 16040452267) (lf 16040943787) (lf 16644882534) (lf 16040452267))) (node (node (lf 647185) (lf 106115691372703) (lf 3162443) (lf 647185)) (node (lf 972865490711134344) (lf 1958095) (lf 102265050841116) (lf 972865490711134344)) (node (lf 434211) (lf 53332555767837) (lf 13893058618) (lf 434211)) (node (lf 4362477585) (lf 655408) (lf 4362477585) (lf 4362477585))) (node (node (lf 5436219409) (lf 12953575585) (lf 11274616839) (lf 5436219409)) (node (lf 8117414157133615939724) (lf 1744981) (lf 109962437656616) (lf 8117414157133615939724)) (node (lf 26391030841352) (lf 69825364418591) (lf 13422420040) (lf 26391030841352)) (node (lf 3557179412) (lf 69826908110910) (lf 3557179412) (lf 3557179412))) (node (node (lf 46732801155093) (lf 5436416071) (lf 1695879) (lf 46732801155093)) (node (lf 1318945) (lf 999917878962077846) (lf 116559775957036) (lf 1318945)) (node (lf 3288703019) (lf 1925351) (lf 2031695) (lf 3288703019)) (node (lf 855787295844155546) (lf 3227907) (lf 855787295844155546) (lf 855787295844155546))))) (node (node (node (node (lf 1105927) (lf 104466155389082) (lf 3350935) (lf 1105927)) (node (lf 117110136316053) (lf 1044953874296258696) (lf 15033171975) (lf 117110136316053)) (node (lf 35736342732825) (lf 136903762043093) (lf 139649520484396) (lf 35736342732825)) (node (lf 1062952877965025420) (lf 64878568857638) (lf 123159530176596) (lf 1062952877965025420))) (node (node (lf 110511187435657) (lf 69823350956091) (lf 3227943) (lf 110511187435657)) (node (lf 144128933447761928) (lf 15906611405) (lf 13892780056) (lf 144128933447761928)) (node (lf 106113677861009) (lf 6376087579) (lf 1491023) (lf 106113677861009)) (node (lf 3288719405) (lf 8523735143) (lf 3288719405) (lf 3288719405))) (node (node (lf 1302673) (lf 140200551833775) (lf 3178833) (lf 1302673)) (node (lf 50031738724379) (lf 53331750363153) (lf 116558702215196) (lf 50031738724379)) (node (lf 1368103) (lf 123709890978005) (lf 16644522042) (lf 1368103)) (node (lf 106114751766697) (lf 8523800679) (lf 106114751766697) (lf 106114751766697))) (node (node (lf 14027202705) (lf 696397) (lf 12080701492) (lf 14027202705)) (node (lf 6375612447) (lf 120960776315028) (lf 123156577386536) (lf 6375612447)) (node (lf 1044931881915957384) (lf 1843297) (lf 126457259802696) (lf 1044931881915957384)) (node (lf 12617949332) (lf 140203706269886) (lf 12617949332) (lf 12617949332)))) (node (node (node (lf 581639) (lf 103916399665325) (lf 3195149) (lf 581639)) (node (lf 1237015) (lf 876623) (lf 2031623) (lf 1237015)) (node (lf 35736342700049) (lf 136903762043081) (lf 109963242962996) (lf 35736342700049)) (node (lf 7449485359) (lf 136904835915977) (lf 123159664394326) (lf 7449485359))) (node (node (lf 1207006483456327693) (lf 69823216705567) (lf 3309867) (lf 1207006483456327693)) (node (lf 17593863929864) (lf 663631) (lf 126454038577176) (lf 17593863929864)) (node (lf 352291) (lf 14832853147) (lf 15033876576) (lf 352291)) (node (lf 35737416605737) (lf 1076488969238724782) (lf 35737416605737) (lf 35737416605737))) (node (node (lf 927837191354318982) (lf 35738356162593) (lf 3342711) (lf 927837191354318982)) (node (lf 119857371906203) (lf 123709085524113) (lf 16644276252) (lf 119857371906203)) (node (lf 100617059377319) (lf 1826911) (lf 13893107776) (lf 100617059377319)) (node (lf 3959857203) (lf 16712016089) (lf 3959857203) (lf 3959857203))) (node (node (lf 1220629) (lf 12027664488512367419398) (lf 12483354682) (lf 1220629)) (node (lf 12819112095) (lf 65427317907479) (lf 98967589650476) (lf 12819112095)) (node (lf 58827831894059) (lf 436900847076114464) (lf 14228774996) (lf 58827831894059)) (node (lf 12282282134) (lf 16711950529) (lf 12282282134) (lf 12282282134)))) (node (node (node (lf 1630343) (lf 106115557138589) (lf 3244303) (lf 1630343)) (node (lf 100615985504407) (lf 1794255) (lf 85772107743256) (lf 100615985504407)) (node (lf 87045020344130017658339344) (lf 136904298930389) (lf 117659824472116) (lf 87045020344130017658339344)) (node (lf 12819243183) (lf 128108541313192) (lf 126458870415456) (lf 12819243183))) (node (node (lf 112160656195725) (lf 106115691405487) (lf 3178821) (lf 112160656195725)) (node (lf 119307280490633) (lf 1712335) (lf 94568469331996) (lf 119307280490633)) (node (lf 3557105699) (lf 6510321755) (lf 105565599039546) (lf 3557105699)) (node (lf 35737416572945) (lf 901168) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 5435957257) (lf 35738289045536) (lf 10201653272) (lf 5435957257)) (node (lf 414348759850450956) (lf 5704933395) (lf 12215189544) (lf 414348759850450956)) (node (lf 8486322024707295297670) (lf 53332690001951) (lf 126456722931776) (lf 8486322024707295297670)) (node (lf 3959840787) (lf 69826975096895) (lf 3959840787) (lf 3959840787))) (node (node (lf 46732801122323) (lf 1035941177416278150) (lf 13422878792) (lf 46732801122323)) (node (lf 12819095703) (lf 531476438915268630) (lf 109962706092076) (lf 12819095703)) (node (lf 129205167038635) (lf 53332488618016) (lf 15034081376) (lf 129205167038635)) (node (lf 34088820293674) (lf 3162371) (lf 34088820293674) (lf 34088820293674)))) (node (node (node (lf 40134926082057) (lf 864795044787617948) (lf 3195163) (lf 40134926082057)) (node (lf 819742003801809030) (lf 663629) (lf 12215058456) (lf 819742003801809030)) (node (lf 88521223381137) (lf 136904298930377) (lf 139650057355316) (lf 88521223381137)) (node (lf 12819226791) (lf 15906717900) (lf 139653412798566) (lf 12819226791))) (node (node (lf 385031) (lf 140200686117047) (lf 3195211) (lf 385031)) (node (lf 972865490711117960) (lf 1712209) (lf 105563585773596) (lf 972865490711117960)) (node (lf 3557138473) (lf 6510321741) (lf 116560715481146) (lf 3557138473)) (node (lf 91880723694654925561987088) (lf 974931) (lf 91880723694654925561987088) (lf 91880723694654925561987088))) (node (node (lf 10805715085) (lf 12953559217) (lf 11275395112) (lf 10805715085)) (node (lf 8117414157133615890572) (lf 5704933397) (lf 11274936360) (lf 8117414157133615890572)) (node (lf 96768366002312) (lf 140202833862871) (lf 13893173320) (lf 96768366002312)) (node (lf 12617949332) (lf 69826907979838) (lf 12617949332) (lf 12617949332))) (node (node (lf 46732801187861) (lf 43985364631560) (lf 14227767303) (lf 46732801187861)) (node (lf 35736342749213) (lf 122060287959190) (lf 117659287601196) (lf 35736342749213)) (node (lf 26391299309580) (lf 1892515) (lf 2031823) (lf 26391299309580)) (node (lf 104466222637226) (lf 3252619) (lf 104466222637226) (lf 104466222637226))))))
set_option maxRecDepth 524288 in
private def p2296097 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x31c19540e3844a094c07181f88db306bc30741a9835208a41284137882a04dc1fd46d7836e043c12c46d58996086c28046d3874a0f72230c4f908c210fa368c3a307091b3e0878044888f04b40ae4171873205c2166c44705991b360dc82508d97023c0f646c9836206e427a46c7821a094a19ac33506e11b16005800901590eee15782b507751b0e148840503aa0f12360c2af05660dd2150c2a105c11afe080822504a51af60d4822304a10cae16a833506a60caa35dc0e501ce0f7a35cc2b505660f6a353c3590d4d1ade11683ab07b91ad611386888d670c7c34546b1828e07aa357c40f02951ab61d383c707b51aae04780a88d530e941db46a7845e0f7a352c3c90b251a8e1bf84908d43089c30f46938b2e1a4c2c842f985f207ba349c2d30d251a7e00580090155027604e83008d3b08a411580448d37089c347469982ba051c0f281ef00de023c055469783d607bc07b80a08d2b044c08384ca813b02741b282fa8d2701ec19e82e08d23089c128468f879217d2346c30f0d170e3c1e84689878e0e9c1ee4687857e0ef2342c35306b210fa341c3a1076d1a0616b82e08cff01f40ee467d895e0dfc22b467b858610fa217c001085e05c233cc1af04a119de1a0810d01a919d626f85aa848305340f781eb012e090402780250c0b07240af4243838e0982101c245040d07f606582430405072e12281fe8387082c0e181cb046e07f40274481865e081223dc143096911de244800488af115c002445b88d60012229c4810009113e2428004889b116c0024449892a001221cc45f000910d623b800488570ae4302442788f6001220dc017000904c600a813084f30ae413c4275857209d213bc2b904ed0ac623e800484e70ac41394271856209c2137c2b104dd105e21a842a80031124000440f889a109a204c44d08710fee22983fa8807114c20743cd889e0f32022c41700890006201800087630024204414b801a052a0a4c00d0291008e0048022804300240104273801e09ca138c00f04e109be007826e859b0abc166409580160252168c24507cd00b6008802c83370adc16840a18026028204fc013013d04c60cd8130875f0af41d7436585760d921cec2bd07610d8e15d8362833b06741ce4419883201120ddc1d303a20ff20d5c3dd076e06ac1ed83b701da06ec20d82308ce701f42d743fb87f60002338c3b5077a0e940dd843e8cdf0d3c1f34197818207e2032c065032d19b61a782fa8c5b18b40ee466b86be0f9a2fbc4730cad0bf604d82fc83d3004c00a81e888a3050c24c4423842617da209c35d06b610fa13ec36d04fa0bc208bc045022e104c22884228cd301fc0ee436181320d8417e444b874e0e1a20dc41b0089106622584188ccf150c2a483550a8105de109817703fd199616982e08cc70af415c838c8cc31234002465f865a0bea32ec221011e07c232dc23d0476013a32cc015002e0e322edc1cd0bb5195e15581ea8cab091c124804e8ca7026c05e464984921922328c2d305e9193e00980048c9b0b141de464b83d6053c0278649812e07b2323c09b0c8b05440f74643878207721cec39d02f119060ba8180805300a40b3463f85b20d4417840df8066047c06f43f788a20fdc000463d811e0bd2205c44d08151116192839500560a22148c445052118ee10781e68c7307b429a42c7858e09fa2f0c1ef03da067c2f041df842e077a31bc325072a18d601582868c670e8c203463186760b82317c21b03c118b61e182e08c5705342e041fd819607f2314c1cb0386013a2d3c1bf0b4e011220ac4150089189e1368384888f01142238451082518960a881ea8c4701bc1704621858a0dda220c4410521187e08382528c3b026c180461b86260f4230cc1b904b1185e11081ea8c2b026c0f64443829a07aa200c2910802110a309c1470711184604d81ee8c1f044c12c460d846a0802305c20903c1182602282330837106422584328103000404083f708a2106a21ec37f00090fe61fc843d0521181e0de82cb0779181613c839304e9180e16982f28c030f041ef45ff82861472091c121024615520d0c1a10332059a2fec17503fd17de2fb804f0196090c10045f782e617da2fdc3a7076917e610782008bef09040ff423982ea081211bc237047117d61aa83de8be7070402745f1872a17be18f83d08bdb08840f645eb86760dda2f4c24503d9179e1c0829c8bcb08fc0f645e386360f42155c14d000900de0c08183055600da11cc239009d065e0cb85e181de013a2efc14d03dd17760e2814f02cd176e0e2804e8bb30c942ebc39507a1175619283d08ba70d0406b441f88a6107a248c4910009174623380048b9f0ccc171446388c60012216c4530859173623980048b9711bc00245c98b0e16341f4858a8b8f0c94188859281eb03d406745c587520e8c21fc04505221054229843e8b870a6c1a645c183d607bc07b80a08b7f0d2c17345bd863a0f422ddc10704b116e60a881eb071a0df40d183b08b6f00640564409808a008c2098451081116d604481e68b6708440f3415786820dc2098c13102ad16c618985628b5f073c0ee45ad8226094a2d5c001008a0fec22984148b5301441ffc0d701aa00c4062841107fb00041ff83fc880f000414883fd089a1102202c001080e10122d3c41308a210c22d2c53904ca14fa2d1c1b304a1) (q (ReplayFast.packedGroup 6 0x1d8e0a684908ec3069c1db4701858a0db41da8377074a0eac08887008027004c00b8300890b1214315844e8ebf054434b4275802e09d23aec48d0c5619822eec049005a17723adc23503d51d6638b8307072209dc37c872301390be617c83d08eaf110c22b475584c6101a3a9c1ef01ee07aa3a8c11903dd1d3e162820c8e9b0d0408683768557004c00a81ee841b04241a08376839b07ac08cc015055503c611a820d03da07ac0a78119039a013c078860c8e970e9c372474985a61bfa3a3c62f09f91cfe39f81e48e8b154c0d984fe8e8715440d984fc8233083408c82608e830d641ef473f80de1c3a39ec3c708951cee1ca802b02d11cd633d83b30735028607880a082df11040b780448cb30e2c13b45c186861992031c16100c605920d0c151034207ac1c883d10b82068e0d187388b8305441c885410cb209d419285c083430e441e882f90e6a068439cc1510e6f0df40f583e307390be60a882f90a811cd6008843c898b131414e441387920f741d283ab077a0b04164841307bd07c610d85b4838b07340e2865b009e025c0f8430981360c24180443786a209f2134c3f7086e09a2399c09701791cc60c6837706e2017407680448e5f103c022472d831e062c1c3471f827a06ec1fd807503b91c6e09e83fc824b0d2c1754119824a0464027405780aa015c1de4717860e0f42381c30705cd184e187802c8bdf012401645a586760dc229fc307013d02ae055853b80e60fea29cc0890b7d06a60d485208a170e441e841b7836e1c0a250c22b08df105402283fb037601c40ee446d86760a0e03e862c83e7184c0f741a988de150c1f78537035214e438d846f0a8606a42f7853883531c7c237854307de14dc0f984a10372007c0d486990a1506a6237854307de14dc1f48549050607cc250846d0a7606e400f86cd0dae06a4223822b082a16ac1fd8071015511be29f853708de1692384c229045610fa29fc717067614fc0f984a102260a0c236853b04b206e40de84d90e121c5438685388e2f07cc250811304b206f438b472b858a0db2394c26d0e4f0f2c1c4471f88de136238ac3950bc51c26129871504b111be384846e8e2f0a0c0f984a108da14ec089825304b20dc438ac1ad0e411c461d583a5087d1c3e16986308ddb09341f9465d84a6197405641678032059a375c2c50bf511be0f9828305da11bc2e0454187220e3225ec06f03c90a0e25e82830a7d12f62a084bd0a6e0fac2a483ef0a860c1c1e886eb0a720b1437683910bf61512376c541097a0c1c1e886eb0e1e0e5a375c5370dd2169638a84d88507150425e853707de150c2d284d905061ba432685388dd30c3c2eb42838a8212f429b83eb0a92169426c81a50ce2151438582650bf609ac29c82bf061e0e541414671872205440b045a58a821bb41e8830f0dd512f625e83d1061e0c1c2d2461986160f4225ec1f309420f3c25e854907d2150c08986710dd2186426c46e988de0e5429c827705f6172e1a7870c897b12f411086cd09b20e443448544897b09341e983f30e3611bc25e8277071607aa25ec1eb03e612841e783d3049a0fcc38d872b011e14e4132853f05f60de4173806f0b96053426c801f015507ce25e83ef064614dc1e8871b0e5a12f41f7853706460f4438d853907d215240f986270a89199e114868883e712f41f4854907920fbc29b832307a21c6c29c846d0a760e4426c81b9076e0ef41d583a505920b0420983df044208ac21f82d905e6023c0f985ca897b12f418e853f064a1baa25ec3d1097a199c39383f28ce30e3c1c8853909b213ce16284f28ccf026c18087290dd112f61e884bd0a8a0e3c1c8853909b2150c162854108da14ec1da83bd031e06e429b83eb0a92199c347870d06da039419f83370ce113ce0dc83bc897b15041e583d10a8613cc29c82c50e2209b429b87170a7e1cbc1bb810d097a0ba238bc33b05a60bd413f8377011e006438f44f38e2e0e5427984d88e5f0ccc1a082e7097b021425e470b878e1c2a396c54101361cae180846f04ee1ca61c581ee8c4f0f241d386268e371acc1ca85450e361362393c09b0e4b0bfc1f281ec8e470cb417146cb8d960bca390c35506ae182238fc0fd01791c461f587110a920e9c04d86e50a811c7604381e48e3706e41f485490e330e9c1db44f383720edc1d483bd0c0e0b0c236853b028213cc0a1850b03ca0784037821b097a04341a086f504a91c5e1ca84d90a6e1c560a084f30286142c389c21503c11c461c186e90a820f2c1f783eb0a92199c1d383da8dd30c4c23783eb0602152413b83950dd213620f9c15503e51c3e1bf85ca8e1b0b141ba409f86020bec07c809e8e170e9c1c24709829a172a383c1bd04b11c1611481ad04ad1c0e08a82588e03098c342467b859619ea358c6b1070d041608282528dff01ec1a182e08dfb06cc12a46fb8c5e13d237cc30705f51bde10781e08deb035406b80e90062100c20a46f3810a0b9a378c2d905b6101a2d5c093012216aa377c21709791bb61f585490dd21bae13285388dd30e3c0ad85448dcf088435846e587920d541ed46e383620ef2370c2d306760b8436f807d0a3d16ee0dc85ba8bd70b2c08885ea8b8b0ef41db82cb0586171236fc33b05a60f241aa863105e602941b8415b874e0f1c1db815b070d1b76287838f0a351b6e0dc860e8657) (ReplayFast.packedGroup 6 0xb0e2858151058519be1f783eb0b35176e2ed878c8b97172c37c45db8f160fac2dc878b0bb6044c0a184dd058a0ed41d082530e1a0884337479188da16323c7c3cb0b29176e2ed878d8f160fa42f1c14309cd176e1df85290bc60f3c3c583eb0b720f0430985da8f1702743c3c14309d9178e04e85e30b1a0fac2ed85508f0306cc307476f8b120f2c2c246558caa14c239fc5530796155a39bc33305c91cb62b383cb0ac51c0e0a184e907961392331c5970cb70f2c2c74655879614b2325c1450c53050c269461383ba179e03782e881c70f040ee807100f2149c23484bb028a04f430784f107f606f40d6841501c6151c22dc04b08b5176e36d85da8bc302741df87770a5215422edc46d09c516e60a184da8b07012c21c457f81da1c32065c4490097012c0654035809600d22bdc04b0bb5071602581c481e3012c0784577809618a2120c04b04810a76025829c8ae7012c32d456f809619522afc04b0c9514f602585e08847012c2114237809608da289c04b0b71013e025804e8527012c0658004813b0a4c289809d079214b4183852b061e1cd2289c09d07920f1c29e8591060e144a29ec09d02860f24051853d06161d7c272453d8abe14f41c8809d07a6028c2b7830f04fa05441f985dd0e6d15be03e83c9077e18c42c7455f8146027429e815107920b0c2c28587061e09f42b083a10a9f0b141da453d813a050c1e483bf09ca139c18384e30a5301f431842c3860e1a5a04ec09d078e0b0c289c2b90b110b0e1e383c902860b0c346809d0a1613ee27184e184ca137223cc53105330dfc22d409d813a050c26b83c7079213ec161409d89c20f1c1e4814305860f4c23c827b053209dc37c832d06f2027214cc4e102860f04285851306960a6425a45138a160f1c0a1847909c20ccc0a184df08ba1c0427344fb8a620e4438b44e1878e050c1e482c30e0601bc321447988f2129e274847d8e2a159a23cc3d1088b0e441c784dc858713942858590857b133c15dc2b70a8d097612e81ec857301f432142b78096032c24842ad82aa124214cc07903b90a5e1bf847685270f1c3b3425f8b221c0c2c441fd872216f20e5c40f0d39070e09e846e816f0484121404b8afe012c0e5857a8097012c28981c30a9e02dc1f58582816f070c1618479055a0f1c1d38719076a051402e872d0d5a1a2407685a6809707f40e1854f00960e441ca857b0abe02dc2c183a7076a0b141f78576816f070c1f5854e8097070c2a781fd07de15dc1f5858307a2012c0f081e504be0a4c0b4868f016e184c2b9429383fa11f411086570a51072e0fe82b9057a072c2a041c3838614a20fec2c309c1070e2f381c305320a5c14981fd0ede1bdc27d81b3057a0aec16887190b050ac60d983b683fb0b0c27081c3056e07f42bd86b50b0615fc158856f04ca157c37483e90ae61cfc2bb42b18586138415c82bb0df2021c31582b0856f07940e1c5e70afe198c0e183e90aed070e28981c30a7a073c071813d08f20ab430382b7094e183c21bc1ad08dd0ade28981c30a7a181c2d7806f039e038c16184e108f20ae415682b7057611142af8265058a098c2b783bd076a1be418e81ad074615cc172843f07960ccc21b4663838614f42c182270f01070e0e18787044214a42c186630af61e261e383a70d61198e331857e8f0f070c3c04663858613840a883910cc51e0629485830586138415c82bd0d1215ec0a885410afd131610d84c485870b0c2bf414b8e5e052a262c08303c50b0e16181430a2512f618982fc858707f42bd81e10f02153c0dc8479055a0a5c14c82930e32160c1f4857702820ef427d82cb0586086c26283b7068204341d48255097a1bd20e1c2bb057a070a3c0c713028213ea3bdc3a70cdb06e41db45b3811216ca0efc08903bd17ce11382528bcf15ec0fec37f0561072e0a8852883870b442944185828e18420c0c1450a01037638b85e304e9033618f830b04e9032e1bf803480cb03ac0544035842619b4109803502ea01940fe85f30396000c0f087810d9a0602032c0cd0426000c0ba80350ef6190403281c30be6061406580dc8387135c10981e102861422066c0cd0bcd0606109818103861e160a1850c8f07050c28d470b8792145a06ec2a701b919b611085fc84d71c2c356826b0cd906660cc839c8d5f1abc34e45f3800619040e485f286f70d2c1bd478189da1a24274428985120a141c782788eff06e426a477d8372139a01ac0cd006a179a3bdc2130bf91de6189832504e91dde2ad83e90aa91dd629a877387d214ba2e1c51f07d2146211cc2950b85033610980cd047101ce03986808e6b0994292441d87be06541ed42f9819a080204ac419083a0252178c2ab08790b1e04185b2803b007416342418006090213ec39105f109c619d86e505a60f241aa82f104fa1a3c0ca860301d60ad4005837106da016c0228409074e09c20d5c6b903551716157873487770eec2e2443785b210da398c6c10e611c8615987208e230ad4388467b855e19ea2d5c00b0b551a1615986848ee30f2c1c2467588ba19d22f0c2ab0bc118ae001862a8edf14f414e476d8afe0a7232cc0150cb110ae00b842a84f3005c13c4277802e09da2a3c1a90a8d0456128825904460454022476b85aa0b5c202843b052209bc3684769888612423b3c6a30b391d960ff81750921))) (q (ReplayFast.packedGroup 6 0xeac02d810b0816160a1cbc7b104f60e5c19184990f7b1dec25747bb8c56124230ec2210ed11706191850a872f0e5c1e8443586fe10d220dc76708360c8c285859103ca01bc04185c10999106e04d841b061a1872289c1510a160c2c34b40cd8722142c06685128f73136410884b48f6f043c20a47b583c214623d9c2dd01191ec61e986ec812b002c04a44638886118a3d7c2270526151a3d6c04b08ad1eae04681e286eb0dd425a47a9825612423d3c46d09451e960c983868ca31944265407783a601da3d1c31d05cd032e065850680db01b41e247a1837a1c7e20a871f00890f8626086e9099101de03b81dc856701741bb4205856a0acc1f041ff86aa1caa067c1ff019e0812340c71107b903ce03b8680819f03cc067479f871e17523cec4ef009617422c1c02102b90dd62c184d280b301641ba479b844e1482140c28104ed1e6604181e48d7b0afc14441378d7a04da3cbc5890f2b09942b3479384ca152a20dc5df08351e2e04382e88ef31454132850e806b00d43304061813602ec05c80610a790dd602e83748edf057c0e081c9009d1db61208476884b0fec21281488ea3026c3a8472d83ca01bc318470b84221a6c2a346a58b260c742c246a3839e0f12008c0110f150cf619e807f0cc9042e07f810b0089196632885428cab1404328c04b08ed184e005800f0ca2120a2fbc04b08a516de0428452855b026c15681ee87af0d541eb4199871a0df40cc41a382a21de41c881a287af04340ab43c182260cec2d683d706e10a662c683c90b09058e26883c90991052e35285a0824f005c385851e813b00340a54017813a005c2588299024e058c2ce83c70b4214cc12ec23f0c29049e00b86a28237049c08d804e802f0a6404e83eb0782038c092865d0626026c180801704ee07b412e8573004e02f21e0c09d05320fac1e085f706260c1c2db45f7879a0c9418e849507921614132856287830f0414c45b789521a34294c26509490f061e083d10d1a0e4429485db01360c0432c861087830fac28585b707921e1a14cc3c1053214ca1e0c2990bee1cb404e849f0caa0c4c1e0876d0a4a0994309852a8edb1ba432a472d8bee0a6439647598e360112396c391013a127c2de852b0e6a0e4404e85d5093d1c0e08682588bef0a642edc14309ad0a6604e8299096217dc2ed809b0ec607ba0b7c3c103f207dc06280c701860ff40b745f78532129a1a4c3490ed9176e351816281bf084c06f42998532176c2fb87590bee02741e08703072a0f3c25282650c2612a2381c09d0e2e12a431ac2650dd212922fbc703013a17dc31a8325063a1cb4132876e8e4b0aac2b7855e8c6b1c0c04e85f7078218d41ca872d04ca184c3b7463584f216f43b782650c6a1cb2381c39102a2059403180110ade07aa2edc29907d20a642ed87030e4a14a23c7c3130c391c9604d83130e4917de25583cb095d176e2dc85f70a520e3c1e785db0286139c26e82c50e9a12d43c6c08505d11dde01387768f17009c0274777823e02fa2fbc5f70a5216f42ed45f78baa14a214cc5f70532197629a83c70a61191e29a83c90a5917de04e85f70cba168425883c70792167432385928e6f0c4c285466386461cda32ec09d0cba198c3acc3130e6f026c18083d10cdf0e441ca82768cc702740d080e28cbb04941c88151079a142c3bc81a3871a068c0f545f78bee129e25384ea8c87155c1bf85cc8bef1e1c1e385f70c67050c27445f78a520f242db838b0d1a176e0a184fa87170e2c38b45b782861392294c09d08a10f3625983c909550ae6189809b07a20ae4180438b86120ae61c5861081bf037c21141258f1a0f1c1e4859081c712cc1e384ae813b038c04e82b90b150276071809d078207740378079024a133a182c4430cc10a5e14b859681e303b4304409d81c6166404e85da802b03c400a875a813b038c2fb809d0a5214cc11f876882c7164c1e5859c813b038c04e859d0ab21664089848f0afa190c037807102c615a41628621067e0cdc09e86330769058e0b1830505d1027607185590b32058c1c182ed01c6123c04e83cd0c8601c409e840482c7038c2c98113091e15f40b18569058a190c038813d077a0ff40d681bd008a0d5c386416381c614a41e5859d0a660544089857d0726183c0d281ad037a04f40b185ab0b6d17de04e80e30b4117860aa86968bb711b42c5452981c614a427545cb86fe10e22bfc37f0adb004c002452981c6129e0ec85fe892b1634242c2650ad50b0e2b5839509d9059e337877681c7027407181670a6a0fac29140e382ce02743ba80e302cf176c24a83eb02ce17841f580a30e2a0b0c13b873f0df20f942fb4167813a0f0424281670cfe17220b3c5db090a044c236856d08fe059c3b786e90ac20b142bf416782260e440a8860f034a059c32e44858146176c24a82c307d20f042428663060e184a242c5db090a0f3c089871501460b0c13b8159094e14a42e582c50796044c24185710aff0ef409e81bd035a094c2bf846e8a5309dc396830105d2023c03780a8894f0f0425382c503ba0ddc0378736890b14a41e580a30bb61c5c24245298e2e028c2ed82c30eb912562ed809d01460efc3c5855b07de19bc24a85290b19125624a87150eb11e363c7859e8f1702741e0878b0cfe16323c5c24d07820fcc18b86128eb31d642ca83cb0b3e) (q (ReplayFast.packedGroup 6 0x3bc13283c10ac90c2e36c84fd01de1584271801f068d0a6618c8397078e0a64185850b004216221cbc0e70a56039c1e9824d019a18f42c44319863203ba1a4c0e70a2a158407780e709c6007c0a084fd068f18bc26380ef020e079403780ae8633008428a84e3028213f431785bb098d0a661e9802105310ac61a3834881df0ac407783970bfe13ac18c8532872f0ac4077851d028a14142ff84eb0ad212c41cb857d091e14cc1ec85290b26151c11384e086330ac4258802b072e03bc28e83d3049a0fcc18c8491029a106c00181450a09106e08e873287b30c2404d864504ed0f3611486ae872f0ac4163c0210b150ae620d8440856303bc15c83cd05620b1c0fe83970a620f3415c81fd07a609341f98579091617c433185670b2213841108304872f005c21a42c781de0ae41e683d90562114427482c708ba137c1e9824d07e60e2c35984e509ba1384110839689c3005c1ef841306ba0d6c0de82630d0111460a182b087b303bc15c83cd05620b0600b863c85630f4c12683f3058205640e582b0858314241e985bd0efe1c6428d86dd0716049c28b851108ca0edc1de8413074a0f6416082c904421c2416c86ca879b0ae422883cc88af13f42fb84c688a3005c07383d3049a0fcc22885c1088d114600b80e70b1211440ac81ca88a3005c07384478286138a1e6c0ef05e3008428a42b981de0ae204fc66f013d0ae61e682b905e2126215cc49d002e039c2548307079a126415c849e87ab1d1424d43cd893a056422842ad83e2133a077c0ef055a14ca163c4d7039607f429842ad855a0b1c1dfc08706c30c7417442c7804203bc29542ad893e03be01082c701de008416382ad0e3a138c0d181cb0b110b1e1568021095212c424c82c705e3072c28584ae83970f1c0e542c7860e0ae63158456855b0ab43bd80210e3a0bc42c442ad8ef619f2077c71d0b15038e007800d0711018637b85048043018405183d3049a008400b83c701c61474284851b01de13540b1c51307e503be0dc80ef024b1a442a340ef81c6008400b80610b7612e407785a30f39038e01083d3049a038c32e86470a66049426b83910c320fca092c0e303720ab43cd825081c700841e3876700420f241e9824d01c6049406684e50d1a1382092c0e300420f1c1e9812509d21ba43ca40e38042018407182ad0a8e089c2dd81630d1a0ae4260862f0b4613da15cc061003e111a0b1c547044e0f241e981630b4618bc27f42ad8b56018407785bb0b461bdc25b40ef80420f5433640e380c200841e385bb0f7901860718021078e005c1e980610a3a14cc15c82ac80c3038c01083c7002e0f4c0308509024e0b1c0dc861504420942030c02107a6018432e86470d1a1cd2030c0e300420f1c1e9806101dd038e01083d304ca038a0d1c1a30a150b1e00b851d09aa146c39b8126855b0ab4077c24d05e2049430a809b0c220c4c0cf83d104960fcc0778361050202f215cc061055b052c156859c80c30b1c030816305721332030c2f1077e04941a183130c460182066c0cd07e5038e07183cd09621a3425247458f5a125a36bc2d3077e1daa001c0030edd1ad610b81e086c30c341b0469d804a057a0f4c1d303b9008601081e88d330704027455f8afa123c35a45298482124212bc10f037a095a010c0210442056407385330c4a072c2ce41e981ce1a243b3409d83d2157a010c02101ce13aa011c02301590086010852901ce1ec41b3857d013a15f43e0402181ce13ac073857d091e06e41de853304a20964110805b03d61a740a3840b004117b604d85ec8a53039c294463d874e0edc0dc81ca8a531dec27541f384da18f40f942b1893a170428d40e78562039a166c1010f6d039e294869901460b343d886b90e8a0f741ef82530756039c36b4745814608a411586d78dae1acc28987348daf122c28d86b58cfe04f40dd846f0d9e1c1a34cc435059914a616684350a51112e13285d70acd10d60ac81cb874e1c641da81bd035a0abc22583dd001a04b40e5441b881e0522158c41b059a1ec41588699059a1ec413285f1086a159a34cc6b503510ac615885f107a609942b380cd0a490ac637b85ab0d321ba41d3824d0e320ac43a28749096d16ae10881e088370b343d8841b03521ad4294c2cd0f6214a419185d70a161e52294c7b1095e1acc294441b8be21bdc2d585290a161a6420d85308d33099427b81b30e3116ae1918528888f06e434c40ab8dae111c20a85ab015502a6083807b01511b3e08086ce8f87057435883bc813b0f741d581b90f620d9c12b8139077a040408786b1013a057200dc15d077a099c00d47c183721b5c115822902720ef4358815d001a1aba358c009053e006a1cbc1eb02aa10e2010c15d04ca0082166c3970f620b343598734859b0bc41cb401b8036007c1664397872e1ac426b47bf8c5e134a358c3970ef614c21cbc3970d6213a2250c4d509d20e9c26f845d076e04f40de81ad09421a22358c3a70d1208843584397872e1dec2dd87830f7b13340f08211043606a42818583844e19e21cbc3970f7a135422e84df09d21c6409e81bd035a160c22541cb839605223dec3970ef61e0a1cbc1e5072e117426f84e90e3210e40de81ad02561cf42c1c149081e1a743444397872e1ef4041858303d608843664583828e1dec2458579099a06e41db83bd04b2) (ReplayFast.packedGroup 6 0x1824078c195076d001e00384690cae1172017c02f02fd015602a825881df1664335859280ab06cc02a40a98d8a03c42d24055804207d4077400b84b202a4005834300f602bc06b805505461bd2077c0ef015203ac00f825900f608cc21986c5015e015420c40ef831a0962066c0cd054210fa010c29903c1007e0778021003e16640898253004203bc247857d02aa14740a28505003e1664113812705790556010853300420554282801f0b3208a40b186c70559058e010815502c614120aac02101de007c2cc811303961bf200fc02101de007c28e81450a0a055430f84cf056e151c07780210afa0944129848f028a06b4166842d02e10556010801f0a3a051428282270a8e0adc01080ef091e15f415884ce803f08a4010801f0a0a08ac0aa80ee845700840b1c221044e058c2a3401f804214cc010801f04520c5407781cb04a6041c29c84ce83970084110814109d618940e5859c84530084163421d8ed213aa0eac2e1078a075429d4127845208ac089821c8043007c01085f10f6100861e986ed003e008434682c080431ec407783d30042049c15c814309be117427282b1096a0c2c1ef83dd04ae0d741d581c28617117c0a287af09a50b0607780210572050c25040218042078210ec079027a11bc30780530ba500861e986ed003e17c40104171839e005c0b84021804203bc00b81d9049a0b042a3821d044e073c0bd814309be117435f825104ae06b420a842d02e307dc1ee813d02e10b060a184df08ba0ac425a8213028a134a158c1070c3e0964382822b0f41008601082b10573007c2f8846701de13543bf85bb04a212e43d7814109dd0ac615c82b10a8e007c18f85d7044e0b0436682f1896a086c26942c18d4203ba15cc2b1003e0c7c126817b0a72087a158c01f063e0844158829903661c6434584cc8563083c077801f020e08142dd85f109a508160d9825880430bc41028547044e03bc3508021098e086c2d184fc8533084410784b6840b081417882110042131a102c01f063e03bc2eb80210b76138a061c0c306b218040fc4163841e1d92066c33905aa0b8200fc01f019a14ca0a5c08903c90336077801f019a16640898253040a007c07780cd0b32044c0b185f30a8d033600f8533003e03bc247857d0296151c06682c10a3a0a642c580a307a6093415882b88583089c2f986bf04a2043c0d681c28573007c06680ef01461eea158c1e1060614e410f8769092205343a9824b0bde000a066c01f09d617fc00f814b0a8e089c07786790a0a0a642c580cd04a50a6600f827f84ca15a20a5c01f0a66007c3b3801f02c6052c160851c8297007c2b48205029609942c5830309220e0415882e28297056400f85690afa03bc05183d30b26052c37b850507be0f741ad827f0ebe167213fc6670e520eb409d82630571081600f861c82c7007c275801f0ad209940b1858a82ab055412941638bfe03bc2dd85b3099d055628280cd820e0ab202cc2ab0249007e066801f00b20554183801707be0d3c37c857f04ed05560a180ef060e0c2c183813d0631016600f80ef00b214940a2813d02aa08142964155845608a43cd852708d211ac278829309760b2438f405982aa007c077827f053215742b1856506aa058c110822b045207b404781130c1e02b402c83b0853303bc09e8299040a16b42c7429981de005c35c8299045208ac11081cb0692044c1aa86c50c1e016423742998442139431282988693139c3128596868f110c23b427f82aa007c066831704fe0c2e26e850b0396159a13fc30b01de04f41a38205802e0b2410283dd07be09441d583b306ba11bc004c00f001209fa1a3c13d01de0c5c18cc2290456005c0e586b9059211bc245850b08b90b260de82c907790c2e18b84e50a160a660e5859082c7005c2fa41558286007a092c62b0009039e183804b0ad9007e06680ef003e049407380a30a7e09dc183850b09ad039e092801f019a072c07384d7062e142c29840e78a12039c0aa83d30c8e14b42fa852e82ab1e6c2d984ba824b007c06680ef024a0f4c12683f30146055428985ca82ab0c1c13b86f906f20b8a092c01f019a03bc1e981cb024a05540b182990a2e049c28c84d506aa054430b83de8533068427384e5096a16d434d87b882c7146c2c884cd0b2e1c2c2da415582aa068427383d709c905562c883d70b2d049605181250a26178421c412581461d74274401f803e143c06680ef07a609340aa8307024a0fca0aac0ef0ac605542b283d7061613020aac317024b16ec29c84c0803f03bc06683d3049a007c0aa812507e5057604482e8824b0c1c2dd812482ab0f4c32385bb02aa050429685090a5e12ec2788355011218ec3cd83de82ab16ec18b81258a1214e425d40e78a5a0f5c297401f81de039c066801f060e16ec092857f0a350496066830707a609341f98539037205040f084b7041e049200fc0e7019a058c0778299003e055409c851108ca05643bf8413077a0b241e6815c82ab03bc05181e501121a5c226815509990c2e1e485b50422151c11386790bea1b5214cc517099216d4108821b0a8e160c27f41638b7603ba073c3c70c79033607780a3019a005c073814309c6072c2c4852b07a609340b140cd85320f4c126830b078e00842c480cd0a550c2e1cb829985320d243bc80ef0632138c18585868633)))) (q (q (ReplayFast.packedGroup 6 0x139c08986f709aa0a4c25a80cb04a500ee26b80138016028401d80530026006438a80a30c56151c04a81130b5e01c403c825302261b041108223044a189405380ab001e0034393848a8157044c06440a7890615c42b182c90eb1025600c83e908ed004e005803b00260062029c0950077028402980a70a8e00ec05484690a4e14bc296811303ba094c03c80710446089406440a987d20062053c0a903ea014c00c83d307d21a5429784690a4e12ec296815704a609641ab80a68153116c01e4053814200641f480530a8e14bc089846904a61afc12c82230a4e06f40e140538032002c1f480a1007a039c34a852f04a612ec12c84690a4e014a050c0190016028c05480a0813f0c1c04f40a18032002c01e83e90a1218bc38a852f09761d3c292409f813e1c5a005c00b0032001c27183e90b0e044c129822100c7110c229401b8682188200cc0a10036028401e84eb0a66006428e80070b1602ac0838101099e0adc2a385af00de029403180cd0b25018e26782b70a8e16bc03884cf056e151c0e781f7002e123c0318421025e0ff2066c34b06060b92055c253014300f4275853300321474003858b0afa123c05080fd020e0404089824f099e166415b854704461b3c166841f0b5e01c41fe80cd0b26073c00b80aa819b0c0c1af868706f5032e12c8053831a01e40ee85d30cee074402980e908dd028601e84eb014214ca053c1ad037a1822050c0190a3a028403c85af0a8e0f4c00c851d02f607d4247857d00f209640ee81ad037a07440e9860907ee03a420680d501a60d1401840a18032147426780a100e2029a064c1cf002e09640de841508de107c055c12f078a07ec16c80c8814f133c2be848f056e151c12c8223044a06f43ac40a1856e02aa00cc1e104360794267806f020e12440a685df0ea6023c0018019014d018e26782b70a8e07e40648329064e0bca020c0630d32058201ec04107d200f4269878109cd00f6020803d01460284054c0590027068438a8277060e1be400983e50cad02861e9800709fa1e042e440418082133c08382050a0902562f482450886193a032c74f09ed01060328007007a010426984fd07d21404089871509ee052c27780a10e2e13fc04a862503d6140c0a387288143005c269871509ee0fa428082c509f20e4428180a109fe09b431f83b507520e8c1318291082e04f40a48726814319bc37c83e508c5019603280a10c961352050c0070296138a04ac22104a5019601e85a304420732020c5050082051428e4041800e052c2c5403d807a1e04278403d8ee614ca005c52b000f002c00386ec8017001c00f803d001613b201ec007003e16842f88484804719bc18040078046041c00382528077073c2904023804600ec01e846d090e15d4003825304a206b436781bb0cfd00f600385ad0a3100ee01183e90a3a133c00385a30a0a19cc15d402f848a07aa011c023000e07842d683e90b461b52011c1e1000e133c10d85a30a09006e2d6859880171b34003c01f000e002c28f8673003e002c003851f0a9200f4141834309a2006c276813f0195006e110801a8017002c03e85af008200f4005801700460b4c01d846d090e12242ba82ed0442150c066828303120d0c265806509ce04fc28081770846084c02382f9053a0d8c01783e680cb028c03284430bd20f9c05080f9040608041b18213053605e2032c0a3088617a405086ff0406080426582130339002e01182d30082001c28884650a32044c19d800b044608941b886db0c4217ac1d88415015a0bbc0ea40238082008c236803d04420d1c2f1402f808211b414183430996151c14a8655008211b42438575005e00f4110801f03660964080860903120ebc09f83830691008e00380410a320cec08984650a22002c11182250db6183c30380730e62188404a840b0045002e00380410a321194288800a80830fa4020801700ca0b4c01d848f0afa00bc054818d01e100ee076803a80cb0fa4110836700ca03ba066c673003e00bc30440ab8b5e151a054c01f0ce61822032c04100fa010c1d0855f00ab06341db404381ca0192020c00707d2147201ec007007a1424236852e807b0d9c00f87750a6500ee07582f2805f043c383401b88861122005c113003e183c0c6800b007602a2005c33b0226007c30482b30c1d001e00382210a8e088c112800b0dda007c29a85a103d6051c2c084930a8e006c2ca82d30dfe13443178507007a13b40d7802e807b073429a401b86ce007c2c08619003606e43e1401b803e0994161400b800e151c1128223044200f41f4800b008207ac0a386db037215d4243801a8083010416e80a303c2079410d808c808300f41f482dd049a028c020821f0f5501060e684e70f7e044c19d837103660d3c34183e68017088c1f485270a5e044c12c81b309e2002c31784ba807b14cc2be848f007a166419d80730ed213ac0db80450f520ff201ec5330afa123c0518367007a164c02081b9077a1ac4055403d86ce08740dc803c805f096408782cd0806010c0bf82a3005d010e0b6816b0a760332020c7bb09d500f6176868301dd001e0038221051e0a341458043008200f415a82af00aa118407a85f909860304083807b0686035207ac2110bfa109a02ac1b30771008619880f4800f0154083802102820154127810f020207d4110801f000e) (q (ReplayFast.packedGroup 6 0xf442c383130b1e0b4c1e24185804a1c920c0c1810a32052e06285988217032c1e840c583c211dc070814b095a031427381e5010e161c0a584ad0bb20612062c14b095a031438e8586818b06440c2827b08ee0564095814b095a121c2ba85550efa05041db82670a021b541d183a903ca1b5c107834300de06a4297810b03ae03141e281f90bda196a085c3fd080e042c06380d48297052c2c380070aaa061c0c44191842a0504280418989ce052c2c380070aaa1ad426581890dd21d242c741898b0e0616132856482970a5c0a5859b003e15540c2818782821c4c2804185803e1554243857503c2085438c8501036a069c09d873d0d121ab40a480ed0e5d052e1f5855502fe139c0a585bb0995060e00f859b02ff056400541798f1204920bbc659099503fe11280ff04a505ce04b804e80470c1c0118716819f071c320403582ea012c0674021806a0082020c035008105c601a8292826300d4098416f806a15ea0b5c035038905a601a857682c700d42b9415d806a15ba027c035009d055e18e80b882ab0d6435d8370800b00d400240198f3e00620a8c1a3003104fe3388018826f066400c413587060a02098c43d003104be2f08018824f0e0c39f41258c4a0062090c38b0031046e2228018822707f400c410f8a160062081c7390031040613e801881eb068400c40f18d1a0062073c541003103861bf801881bf054400c40d387220062066c3930031032e1c7801881930e3400c40c386fa006205dc38304f101ae1c18276806b0aac235402f80d616ba00cc59d01a6043c05d84af0b3a006418e83250f2d0066061851b003215140e785af00de030c28d8017078a0b7c17485888033006428180c3028a146a00cc019017612bc1b3803507e6039c2984019806a030c28d80bb095e0d9c1f983d30aae00bc19986070b3a03242b382c5077a0ed40d281ad074205a400c81dd00de0ddc07e83cf017d0066061851b0af2122c0dd8531008a091405482d101c20cb400c4035817612bc06581c7041600bc1b3848d030e00d40c182a9069a05cc197811b0c1a090c098869d046d032e0178367054e00d411c839e8177032c06685890b3a0fac2cf80bb0636175c08740bb805e0ccc13b85670e5607fc1a786f90b2100be08780bb095e030c28d859d01be0fac2cf802f08da097c2c4848b08fa1b941aa81ff0e1a0cfc19b811102061c4206fc0bb095e032e06585568177167401780bb0f46162205dc59d0176030c28d802f0a62037c19280f1099a01fc07a40f1891a04843bb80b90ae6025c3308113009d037e29880bb0b3a0cec13b8567058a0db41f5834f0b3e09c425e8590817714c4092859d005e037c27482650ace0c941ca80bb0136040206fc0c30a36155c19d81250b3a00bc2bc848d091606e40938567058a1b8c2818621021a133406f80f10a89049e19280bf01fa0962092c0c30a360d9c1f980e70c6503c63668077044a03c2089c15303d5043e061878309d1032606187830191006e086801a81cf123401280e6820f0c44329410184f20a1a07ac33b018618b428d40cd818611b428d402f805e151403780c30b5e146a065c6db019500be06685030a6219841b380f5005e13a207ac0c3027e146a017c14d005e1d6c1f940cd806a030c045866101861e0c06640f1836e04da061c53101861672077c13303d5030e0f080c301a7165c1f783e901e9030e1b380ef0b12034c1048217042a151426685030186112c07887948187122c27483eb0b3e06c437183b707560e94195867b045e030a078c325061e1a4c25740ef891a03bc38e80f1060e049207ac59f003e155a078c71d095e1c542b3874f02ba1332077c4e901de155c10a81410a0503be274814b099a06e438140d38aae001c25780ef09d206e406940ef8bb21e52069c1e501a6133403780870b120434387859101d717b412a40e78ade0c12072c14d0d3a1c92069c0890106162400384ae819b13a412085308197007c005859e8193167c27483950baa002c25740ad80e207a2055c0170d45023e16d82d90ea901ae04781f703f20f741cc812f00d610ba054c09b0bd1029e10884be810302041df8550810311c42a6879304f617643cf84db0aae02042aa83f3028204e427a82670dee131436b8537097e029c1e281d703ca148c202806f08761c3c1378553030a0e22053c47308e21534291873f0c2a08842b7805102dd02063cf855707d2056c2ad407b8e9215640848157069e01ec355855305fe0c3c3c9406d80da0202050c01f0b1a001c2594095818a09a2047c22d03ee06441ee4053860e0b8a01ec73d0dce1a22001c14d000500ee0a084da804304a408d83f280330f9c1f48362802704d401082068017004c00584d500a6151c00c84b500f216ba00cc0130016135405084e500a6151c05484e7022616bc12980710446089408980d108ba137c064400b8076004c05084e500a6151c26f800b003200f40bd809507d212d4273869506820dc41ab85ad0c1e0ddc110822300ba07b40478621076202b2050c01300a6151c22e84df0032002c01e817b060e1afc05084b5020e187c12c8223037a105438f840309aa0fa4273834103ca01bc06b82a30061028635f845d09be025426a85af00de01c409e85bf07fa139c08a8607086d025606882f10b69014e009845d09be117c00c803d07d2) (ReplayFast.packedGroup 6 0x56402e8023074e0f1c1ee86b701c608bc066402381f2067c28f8017039e04f41e2814b092606442c687150ad601ac3a782c509660ed418e83a305c6023c2ca80230df2197c04c40f982b2017412680d10292052c00b81cf027a0f140718191030a163438a806b0ad60b141da83a3011e165401186f9060e03e439181288293147c01e820680bb06841d381450d121c6439e83b508ca064c117813b00ba04bc0a441a1828a147a0cfc4cf0296133c0d0819f035608840bc84ba83571a2434780d30e2e13220d0c4c704ca13041f085d907d6125c36f84d0833f0fac268419184ca099c0eb4185878e038c35383a70d6e03320b7c4e509320c24271415b86a60f6a0abc1950f4905360c98148826b019c299412f881e0112066c3b7019a0ed2096c011020d042e0d583b7076a0634066c05d03a902b6056812d034102f611181e880cb019427840b58636042a032c06509ea02d405e84d30d92183c06640658a0a04bc27e806503be13bc09a87150c5104d609784fd00ca077c27780cd0a0a0fac28384f7058a050c1de83b509a606941d3813e80cb141409784fd07d6141c06680b5096e0194282831b0e2a042c0ad84d2825f14141f58507019a09c427f826509ee00f407840b58a0a02d4282813509ea0fac283849b029a13f409784d304ca13dc192815b021504d6282849b025e134c0a684fd09e204d413284f6826b126c0dc813509fe0b4c3968156826b0c941e880cb0f1e04d408380fd01d5058e086862082af050c277414d893614141b0808709de192c097c505025e0e5427b814d0a0e0fac06783cf058a099427e815704ca0ba427e415789ea02143a684b6829b007c27a809d09e104be28285bd09fa09942ec84f6819b141405ac0cf029602d205ec01f02fe141a05ac507003e13d204dc2ed0c4e04ba033c4eb0ec6019c3b381eb044208fc34485a080cf1564033809b096100a606f80cd024a08f40b1816f0051026e00f800b0b41019e04d84eb0ece03ec17680bb0a0a02742ac80bd003e1684392802504fe051428e84910bbe039403381e5016a0a1205ec09d0ab214142c5871d028a057a04dc4eb092202742ac801f0b4206140a686050e49008638e858d090a011c126802101361854308819f017a013c0ce80008043011c276815703da07bc0cf80bd0042013a0abc1b9064a079405986bd0779011e02380970c92007c2d0853d0322163404381568323192400f85a1008e025c29e8485017b0c940fe80bc82bf057c00f85c30a39060e00f851e82bf14740af831d0e2a143c162874d0f1a12e20afc5d10a3a145400f851f0e4a009407d82ed04ca143c1928395050e02ec07040fb8ea2057a015c16502be026c0c88611029e037c0c1853d009e00ac07d806b05f9060e01280010179059630a815f83061c940af8593085618dc2b1816509fe051413285170e3a16120b2c025008e05920afc44f03061c94012815e830702742a9801f0b2905ae0c8818282cb000c227415f829a059208cc5c70b6215a2015c02b031202f204ec11902d6057c01281630139084638d8730841704ac002411d80020474027411780b6045c1b840a784160824053420b8dde14da02dc37100b60db2103c509040b1ad425d41fd83ca03d427680b30d9a088431c40f58a6a08140fe84b3000e1634002824d0b4203d438a862b00d60c1c17d819d03020b8a102c55b0d6a134410281670b4108160fe84b30e9e15ac2d081fd09661c54374858d0e921652101c0d905cd061e0c382848403041c04d80210a7907f62d0871d0bb21252031c0630a55041611281048133026409441fb804e058c30a41f7828213b20fac26d05ea0bdc16d835707fa011205bc0b70eb1023e05b808e83e702dc20341e9816e1c7a08bc0b7022d075e05b86d683ab02dc2d34115816e04520e9c0b70e01074605b86f0839b02dc21f41cb816e1b0a0e2c0b707f1070e05b8400838302dc20a41bb816e1102022c0b7008906de05b8608834f020c31781a6835f001c24f41a78936001c27a418383060bf20d1c3cb03e50686006842480430124010419d86ce0fca0cdc36707e106661b383f4832f0d9c0cd412986ce0d92000c1290001047608e800083230c340004189864200020c3c2cf0001060e1af800083030de40004177869600020a8c3230001052e1f7800082470fb400040d9862e0002067c3e90001031618f8000816f0ad415783b48117034c3c3407981be1a5a02fc0430e8100de068808a8003052c28c80010bc500be0e481c1009d00062cc8001018a0f4c0b340018b36000426580370a8606040ac817b090e017c28c81cf0cd2161c017822d0b5e01e403a84ad027a109439e81130b3100be0e78017005d017e0c080c50e26155201bc181018a15541058477019e00040e38175006e017c06285550302082c0e38261046a14ba000c18101a205dc0c080c50aaa08643da80b7095a121c056813d000210a42cc813d002e06040628555038e05640b386b7029214bc39e813e816f060406285550432034409184c5016e1464328854301b201bc2d740d98442060410c80d90066058c29740d9839e065c06c40c5830612b406281810eda14ba062c52f0b32060c25681510a86031428c81cf002e15d42438187072a19bc2b2878f0b1e04f413683c50da2023a0c3c0c50a32073c00b84ad0b7a))) (q (q (ReplayFast.packedGroup 6 0x9940a1811a814307ec100408582960054011808500a6004400f84710a4616e400a80170046007c0b180fb074e1ab434482d301560d740854085802a008c02981450021014e00f80a300ba052c010805300320f1c1d385fb0d5a1a24071815702b60edc0be83590b89014e010827104ca04641e880530282046a029c03d0a49008e00a8023064a0c7418985610d4a189c0984023802a007c0118551002a007c040850d0286007c040850d002e11c426d8113074e1ab4344814502ae03b40664023829606740298057033a014c011854709c6050c30580108047014c0ce80230022008402b814109c5015e04e852a8047067402b81d90046043a02bc44700a7021402980150146015c05a878b002202840908275028613740ff816e814302143c5808b8bb60042042c0150226015e37583a7078e014c39e800d0e9605541c283db0d12056c1da83bb04de0dac204873080a70ccc1a082e5009b0214063404b82ba031a020c11100ae02ba015c04b018d0056015819d0056042429a84ed013a12cc026856b058a010407a820d018e00542a480230056042429a84ed013a12cc07a851f08da163402080df011604fc06e8136809b010401581090a6a13b404e84b301ea147c38a87908083066c015c5a101ea147c08484ed0a6a014c25981510056058c050806f017201340a7814501ea147c2768017092604f40ed804102ca0b0a05cc11d017e02e4012817282cb09b413183c50da207420b1c151021d028607a851f021213b429a81450b5e15240c7844880a7042427685350146052c2ad80a101b21c54087856b00d6014c051814b0ab6028406c85e680a703d428f815f0346165437c818100a5057e1e181dc826706c4326410981ea050c28f40ef81de031a07ec141004103d607285a081d71ad406340e5804203d40fb40c7818e133a06ac3510669031e06a80110042031c0a084b481ab11ec063c0c7033e12fc00f80d50e2a13440bf849709820b1406b800501ca12ea06bc1a5077903560cf84bf003e13440bf8497098e09942ec84c0818f067c25f801f019e134204ac33d06e9023625280070ac100d622a846902ca1172010c1e5004200d404680a101fe0252046c03503ca00841f580c7011a05ec254408d83ca008400387470119031e0f28021012b1bec046408f8a4606bc295403583ca00840bb80a3010600d407f805d003e03d42ec808f0a5612ec292833b02c5023e392815f01ca001201ac1e50106028c037802102ee03fc02e808f0a5611a425d84d7067604340dc80350a8e095433b8163044a031c29283bb0031023e00280350a8e0794041806f004205dc047847f098e138c0868677037213cc12a80e9018e0ef41db8561044603f400c408f806a151c09581e5010601bc0bb833b04ce181c04a801901aa06e422e808f096903560f2806f02ee1c3c133808301aa1164241810d01d503560bb82650256075c396409582ee099419d81e5010601bc23a84c1011f04341ff403582e20782010c1e500420784083808f0a9617340958177025212fc1a0805d021205c401a8546811f00840f08107025212fc02e874f02ed00d6037847105ba09ec06b80d505460252010c177003e00d407a8535004212cc00f80f50db613b201ac177006a014c0bb803505d6001409982e3010e0224126817706361a5c0c884970682023a0c8c191001505de06781768323127c2dd84ba82f7069c046417783ca05ec00f80f509da06442c6808702ee12cc2dd84d0832305ec00f80f505ba0284010877482f707940a5855b0102148c37d87b3029605ec06c800501c204cc135869682f702842a8417782ee0224101406582f61d0a017c02f00c9000e001806480830104032404b809601920b4c16900c9063e1208064830b19040324033806601920c1c1c700c905d60bd821e82e3083c032415f839201920aec21900c9052610980648253086c0324107842a019207fc71300c903f61d1867a817b03fc05e40f9877a063c1da40ef82e2019201ac03500c9025e1388635095500d601a80970db607c404b803503721c0c38e84968137002c24c4097806a025c005871d0931025e01a817f03e21c7424b810d04a6127c1108756806b1c4c04084a3006a06a404b84db013607c425f409b8e2a1d3c2a54035841e00140ba84810069025e3898333033a0204251847102f607c425f81090a4604e40f2806f000a03bc06b815d054616a2047c05d092e058c252405d8102128a02dc41d00b60702008c05d093a0044047831d012d0176008805d012f099428a405d8a12017428f80970a2e0044051809b0ba1025e183808e80230044287830f0a2e0c6c28a80f9093a0314370805d812e127402e8097093a099407cc50f064a004202ec515063a017204bc3eb0a1a001c28a808f0636143c04b80d8811f023c008805d093a025c28683eb0a3e119413285150b9e074a04bc24d033a05fc04b405d80221424047805d07d614340af80978efe193202ec011011e099428a82c50a3e0174090851706aa0db419983410de612e2047c14b019e060c286405d8dd6004602e850d003e147c28780cf0a12175c26a877f0db60ef424e82bf011e0884123824904aa004407e81070511023e287861503d607b41448097011d02660ae81ea811f17440a9801080bb14241e886dd07d600f428f4023849a) (ReplayFast.packedGroup 6 0x23c132808d0dd20162007c013001b000c005c145017d000e001800d002a002c0ac80bf004204d2006c007002a000c0188023017e00341a0810d0e0606b40de86c7001e115425881e90e2a03b401784a4801f0d043638703037a06b40d2810d027a0b740ac801b006e019c07d871508ea02f40f4872101d20dcc14f867700ea09a2006c023017e000c003801500620b740068455009e0f542a3400d8006001c00a8031004602fc09e82dd002e00ac2a38049001e00342478389022500ae026802b06c21242018c023017e056401286070066043403f833d04ce174c01884110d8e01dc11080350e3500ce0128023017e03bc0198546806f056409a873b0a49000e00380030331005600a805d006e136a02ec015004e1b6c003405b804214ca00ac047000a011c26a8027000e126400a84eb00b616f41a0860708ba135c00b87030d8e06b411080bd036e03b403781eb058a0ecc0a383870235016e00a804709d6126418e804d05d1013e09e8049802e073c03681dc802b00540138025008e12640338007000a004402784d9028a0122027c0770c0e1174082813d0e3619d40d6806280930014008804f012a1392023c143008e02fa00ac015000a011e0a08022802b02fc04584a6800f0054003404580a6127a011c021000212c2003c00702b2016c09a4007800e13ac00384db000a004400580230931001e0038027008a016c2dd84b0808b00ec0a08000800f001c04284da806f002c00284d4800f050401b803b000e0094044809b03cd001e0138007096200f6010803b828602fa01bc037017e0004011814109d500de01184a68067073c00b83c505be057a017c2c506dd00b604481e2804f1564001c643004e000c2eb84db007a1e12001c03d0a1a16e4291802700760094174806b007a14340a2803b004a00f42e685df088603dc0178003016600dc315802d0df2012401980690106011c0c2403d804e00ec012805d01fa136c08780450bae152c17480890e9e00f40b3404581fa136c01380810bae152c01d8025013e154c087805d05d20224313874f02cd009e013803b004a036418d830704ea018402284da80c300ec01280d90636050c05f80b90041011629180df024a021c03280e6804f00ec01283070aa60c6c2a5826d01b20c74251847100c2024c0488073003a009c02240738076009418d854b01b20b141d483b480c300ec01283070aa60c6c2a5826d00c20ea43b840618076009406c831d09460c6c2a583070aa609b400e812708e2082c0fa403b807601842dc850c80c31e4c01d850d00c217643d34061818a175a01dc64303c21e4c0108061061e175c01d40618aa60b4c093805d01460084238833b00c2029c318807304ce02a406a8351014a180a054c1cb02da0e8c1cd40a38f26031407e85d709b5026e09480c6806700cc063409987a6066a043c3d30339020e1e9824a80f70f4c1ce401582460052034c3e5002901961f1801480c7041408a4061800e01ea028c09d0bb9008e0678022809f02a4011400180420002012c0250aa1002e00f80150286002a023c149018d009600f8015049a00942c58065019e011c3268560808f162c00f8015008e138c0bf85d90951011e0a080258b1600840088047095200942b081430bb2138a012c04f0b160084008801f002a011c25480cf0286138c02880610a5609ec12287250492151c0128003039e07e400d80c1018e16dc08f803300d2036c152819680c3162c01080110286018c271404f8b16008400880470952007c00a814309c6033c02785d90ac2153c00f80150b160084008814309c608842ec8561058a0f9c1a7806f067e0cdc0ca858b004200440a184e3044211fc0308547044a0b240e6852b07460492037c3bd049e0dca030c34108ad014616280d6809f162c00f8015019e011c25480210022050c27183a10a9e17642b04047803e0054051858b02fe008400881430135009e10583fc800314cc07f805103ca020c24880c7010e162c1a180af0ab2005402380e10922013c0008049010e162c03780610312009c09680bb030d0186035866502d6164a028c1e5019a021c2c5805100c2005413880990b25018608386490bca08fc0b480b104c101460f28083092201842a380c7010e162c1a1812b00de123c0578559002a011c086804f00a2099c1ff40cd83ca021c13f858a819714ac2968749093d02fe008851c817304cc2a540af803e1562044c089018d00160f0800509c61c7405784db003e026c00a40af89d6008400284e30412151c05784dd07d6005405a845d0e7a1c6409d8689029a064c0da822f025d02be2758217018e02841e9802309321d3c0a540a187d6005204cc25d014100162758005010a052c26d408589d6007c02dc0cf00290016275802100b6136c00381b309320edc1d0800500271e64063400589d6136c00f8015004206cc068810d02ea095411083e70026001202dc26509ba13ac10b80c700a612643a484e5061e03c41f5826b01c9014e1f58022809f013c0a980988047008c00a801f00a6004400b808500b60e9c0a2814301c61ab434485fb076e0d64055c1570596075202dc015010a008c132833b00a6004400b80ab015e0f44065811b08ea158c09c835501e605541fd805a815f005c00f80a30232184c0aa8355067a107408b40ab802a008c02980110c36)) (q (ReplayFast.packedGroup 5 0xe9c1a0800e802b000c005806700a6005405a849909ba00243a780048027000c0058019017e04c400981430036000a00cc00700b5002600180090015005638a80148013001c07f80bf028600140018019049a001c033800101fe004400b801d00120e9c007c6890bf6038c1db8155015500260028003001e001c12680b502aa002416284dd030604fa004c005000e0ddc07c83bd022207540048474803b007400183a700461ab200ec01900ce001c07f8011002e000c00e83a507b6008e002836907690076002800f0032019c00080b5067e0cdc0e2801d086200141268007007200fc23a81bf0c9900760028337067e06ec033800701fe004400e80710e350076002833f066e070c21980670006001c07f8011002e00741ef841d0b5e09340218230803b06ec2048067000a000405a800306aa0d641b4827301f2073400e811b0e2e158a00cc007001e006407f80bf000611e400dc73d0e32062c05640198032001c0258143005a02fa007c131001e0014001800d095212c402384990e2a1bac252400f80a6003a00cc00d0a55005606f80d300a2037406480c300f5004e0228532801b001c006803d001f001404c8002801b0b7400080058006002c003800501fe02fa002c1430009002e00f8026800b000c00f8027029604d2000c0030002002c002845d09c6126405f807d002e18c409e826705aa0b5c02f804103e619d4369818d0d51002e0008003003e009c0038183026a008405f800b0a560034007813e801b002c2b080290016158400183a70dd20032007c2c50035002e00b8003012e01f4318826705aa0b5c34f805f00821c4405b805507b900060018007000202fc00584eb08ba138c19d84fb003217ec1d386890d5a0edc1b580f30421002e001801f004e003c013809d000e060c1328036800f05040038003003e009c0a5800300160014003801f004e004c00a805300460b14375810f060e01e424f820d0409008e001852502f2088434786890ac60c1c0874015801600140038003003e009c00a82c504ca14ac00d80d3024a037c12d8160803717ec00140158006002c0028007003e009c00985610a4a027425281790dbe088411d85630d12040c0804013800e004c00a80b4802705040038003003e009c00a80190026002c00280290dd2032a00ac003000e007c01383a7078e1c6435680e3076a1d840da817d053e0e6c342814a8027000c00f802701d6002a006c6e50b09001e0a081348007000c00380ff00760032007c05709c5001e0018141000d00360018007814204d2001c027001a001c00181b30e050036013801502b2003409a800f002602240f24013804a) (ReplayFast.packedGroup 1 0x3800d0006162c0108011000a050c0004003800e000c005801301fe02fc0a180070006002c07f80bf002e007c0048005002a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296097 : (runProg 5 (evenMask 217) (s2296097,get4 s2296097 0) p2296097).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h28 h30 h44 h50 h52 h56 h58 h61 h62 h64 h66 h73 h92 h113 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u54 := (R u62 (R u56 (R u50 Z2764 50) 56) 62)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u126 := (R u62 Z3158 62)
  have u190 := (R (R u62 (R (R (R (R Z3180 u30 30) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have u34 := (R (R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u54 54) u58 58) u178 178)
  have u18 := (R (R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u54 54) u58 58) u178 178)
  have u60 := (R (R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64) u188 188)
  have u2 := (R u34 (R u18 (R u1 Z45 1) 18) 34)
  have u82 := (R u18 Z864 18)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have u98 := (R u34 Z1712 34)
  have good : Claims4 f s2296097 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33),(R (R Z1496 u89 89) u125 125),Z3324,(R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33)⟩,⟨(R Z462 u2 2),Z1854,Z3922,(R Z462 u2 2)⟩,⟨Z764,(R (R Z2220 u105 105) u123 123),Z4010,Z764⟩,⟨(R Z1123 u82 82),(R u121 (R u113 Z2532 113) 121),Z4130,(R Z1123 u82 82)⟩⟩,⟨⟨(R Z163 u2 2),Z1553,Z3445,(R Z163 u2 2)⟩,⟨(R Z541 u73 73),(R u37 (R u34 Z1910 34) 37),Z3944,(R Z541 u73 73)⟩,⟨Z796,Z2267,(R Z4034 u27 27),Z796⟩,⟨(R u71 Z1174 71),Z2806,(R Z4166 u60 60),(R u71 Z1174 71)⟩⟩,⟨⟨(R u7 Z315 7),Z1590,Z3665,(R u7 Z315 7)⟩,⟨Z599,(R u56 Z2023 56),Z3968,Z599⟩,⟨(R u50 (R u18 Z877 18) 50),(R u62 Z2345 62),Z4057,(R u50 (R u18 Z877 18) 50)⟩,⟨Z1209,(R u57 Z2922 57),Z1209,Z1209⟩⟩,⟨⟨(R u71 Z365 71),(R Z1653 u92 92),Z3901,(R u71 Z365 71)⟩,⟨Z705,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3989,Z705⟩,⟨(R (R Z1018 u82 82) u92 92),Z2415,Z4105,(R (R Z1018 u82 82) u92 92)⟩,⟨(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122),(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122),(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1527,Z3351,(R u7 (R u1 Z89 1) 7)⟩,⟨Z485,(R Z1870 u98 98),Z3926,Z485⟩,⟨Z771,Z2253,(R Z4017 u27 27),Z771⟩,⟨Z1129,(R (R (R Z2618 u49 49) u52 52) u179 179),Z4135,Z1129⟩⟩,⟨⟨Z186,Z1562,Z3505,Z186⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u101 Z1940 101),Z3951,(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨Z802,(R u37 Z2294 37),(R Z4040 u27 27),Z802⟩,⟨Z1187,(R u56 Z2813 56),Z1187,Z1187⟩⟩,⟨⟨(R u71 Z321 71),Z1598,Z3756,(R u71 Z321 71)⟩,⟨(R Z621 u5 5),(R u56 Z2030 56),Z3972,(R Z621 u5 5)⟩,⟨(R Z938 u27 27),Z2366,Z4064,(R Z938 u27 27)⟩,⟨Z1220,(R u57 Z3011 57),Z1220,Z1220⟩⟩,⟨⟨Z386,(R u34 (R (R Z1734 u2 2) u33 33) 34),(R Z3905 u27 27),Z386⟩,⟨(R u7 Z719 7),(R (R (R Z2167 u98 98) u105 105) u122 122),Z3994,(R u7 Z719 7)⟩,⟨(R (R Z1022 u82 82) u92 92),Z2437,(R Z4111 u60 60),(R (R Z1022 u82 82) u92 92)⟩,⟨(R (R Z1388 u89 89) u92 92),(R u128 Z3296 128),(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z1532,Z3375,(R u71 (R u65 Z115 65) 71)⟩,⟨Z497,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R Z3934 u60 60),Z497⟩,⟨Z776,Z2258,Z4023,Z776⟩,⟨(R u7 Z1145 7),Z2682,Z4142,(R u7 Z1145 7)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),(R Z1574 u27 27),Z3545,(R (R Z270 u2 2) u5 5)⟩,⟨Z573,(R u37 (R u7 Z1971 7) 37),(R Z3957 u60 60),Z573⟩,⟨(R u65 Z849 65),(R u101 Z2317 101),(R Z4045 u27 27),(R u65 Z849 65)⟩,⟨(R u56 Z1195 56),(R Z2856 u120 120),(R u56 Z1195 56),(R u56 Z1195 56)⟩⟩,⟨⟨Z334,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z3866,Z334⟩,⟨Z652,(R Z2058 u120 120),Z3979,Z652⟩,⟨Z952,Z2383,Z4070,Z952⟩,⟨(R u57 Z1244 57),(R (R (R Z3102 u92 92) u122 122) u123 123),(R u57 Z1244 57),(R u57 Z1244 57)⟩⟩,⟨⟨Z443,(R Z1788 u33 33),Z3909,Z443⟩,⟨(R u71 Z742 71),(R (R Z2191 u44 44) u171 171),(R Z4000 u27 27),(R u71 Z742 71)⟩,⟨(R Z1046 u5 5),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4116,(R Z1046 u5 5)⟩,⟨(R (R Z1392 u92 92) u123 123),(R u128 (R (R Z3311 u120 120) u126 126) 128),(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩⟩⟩,⟨⟨⟨Z141,Z1540,Z3386,Z141⟩,⟨Z526,(R u101 Z1896 101),Z3940,Z526⟩,⟨Z787,Z2262,Z4027,Z787⟩,⟨(R u71 Z1165 71),(R u37 Z2716 37),(R Z4150 u60 60),(R u71 Z1165 71)⟩⟩,⟨⟨(R u7 Z303 7),Z1582,Z3645,(R u7 Z303 7)⟩,⟨(R Z595 u92 92),(R u101 (R u71 Z1997 71) 101),Z3962,(R Z595 u92 92)⟩,⟨(R u50 (R u18 Z868 18) 50),(R u62 Z2335 62),Z4053,(R u50 (R u18 Z868 18) 50)⟩,⟨(R u56 Z1200 56),(R (R (R u56 (R Z2883 u54 54) 56) u64 64) u184 184),(R u56 Z1200 56),(R u56 Z1200 56)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z3897,(R u7 Z342 7)⟩,⟨Z699,(R u57 Z2076 57),Z3983,Z699⟩,⟨Z970,Z2392,(R Z4076 u60 60),Z970⟩,⟨Z1288,Z3231,Z1288,Z1288⟩⟩,⟨⟨Z452,(R Z1817 u97 97),Z3918,Z452⟩,⟨(R u71 Z749 71),Z2205,Z4006,(R u71 Z749 71)⟩,⟨(R Z1072 u69 69),(R u128 Z2464 128),Z4122,(R Z1072 u69 69)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z3318,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1497 u125 125),Z3325,(R u65 Z26 65)⟩,⟨Z478,(R Z1865 u98 98),Z3923,Z478⟩,⟨Z765,Z2250,Z4012,Z765⟩,⟨(R Z1124 u82 82),Z2594,Z4131,(R Z1124 u82 82)⟩⟩,⟨⟨(R Z164 u2 2),Z1555,Z3469,(R Z164 u2 2)⟩,⟨Z546,(R u37 (R u34 Z1912 34) 37),Z3945,Z546⟩,⟨Z797,Z2268,(R Z4035 u27 27),Z797⟩,⟨(R u71 Z1175 71),(R u56 Z2807 56),(R u71 Z1175 71),(R u71 Z1175 71)⟩⟩,⟨⟨(R u7 Z316 7),Z1591,Z3666,(R u7 Z316 7)⟩,⟨Z602,(R u56 Z2025 56),Z3969,Z602⟩,⟨(R u50 (R u18 Z879 18) 50),(R u62 Z2348 62),Z4058,(R u50 (R u18 Z879 18) 50)⟩,⟨Z1210,(R u57 Z2928 57),Z1210,Z1210⟩⟩,⟨⟨(R u71 Z366 71),(R u50 (R u34 Z1724 34) 50),Z3902,(R u71 Z366 71)⟩,⟨(R u7 Z707 7),(R (R (R Z2164 u98 98) u105 105) u122 122),Z3990,(R u7 Z707 7)⟩,⟨(R Z1019 u82 82),Z2430,Z4106,(R Z1019 u82 82)⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),(R u128 Z3246 128),(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R (R Z1337 u89 89) u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1528,Z3353,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z487 u66 66) u73 73),(R u37 Z1873 37),Z3929,(R (R Z487 u66 66) u73 73)⟩,⟨Z772,Z2255,Z4018,Z772⟩,⟨(R u7 Z1135 7),Z2630,(R Z4137 u60 60),(R u7 Z1135 7)⟩⟩,⟨⟨Z187,Z1563,Z3506,Z187⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u101 Z1941 101),Z3952,(R (R (R Z570 u28 28) u44 44) u140 140)⟩,⟨Z811,(R (R Z2299 u61 61) u173 173),(R Z4041 u27 27),Z811⟩,⟨(R u56 Z1189 56),(R u56 Z2815 56),(R u56 Z1189 56),(R u56 Z1189 56)⟩⟩,⟨⟨(R u71 Z322 71),Z1603,Z3823,(R u71 Z322 71)⟩,⟨Z628,(R u56 Z2031 56),Z3973,Z628⟩,⟨(R Z943 u27 27),Z2368,Z4067,(R Z943 u27 27)⟩,⟨Z1222,(R u57 Z3013 57),Z1222,Z1222⟩⟩,⟨⟨(R u1 Z392 1),Z1765,(R Z3906 u27 27),(R u1 Z392 1)⟩,⟨(R u7 Z722 7),(R (R (R Z2168 u98 98) u105 105) u122 122),(R Z3996 u60 60),(R u7 Z722 7)⟩,⟨Z1028,Z2444,Z4113,Z1028⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),(R u128 Z3297 128),(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R (R Z1389 u89 89) u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z1534,Z3382,(R u71 (R u65 Z125 65) 71)⟩,⟨Z500,(R u101 Z1889 101),Z3937,Z500⟩,⟨Z777,Z2259,Z4024,Z777⟩,⟨(R u7 Z1146 7),Z2683,(R Z4144 u60 60),(R u7 Z1146 7)⟩⟩,⟨⟨Z287,(R Z1579 u27 27),Z3610,Z287⟩,⟨Z574,(R u37 (R u7 Z1973 7) 37),Z3959,Z574⟩,⟨(R u113 (R u65 Z853 65) 113),Z2329,(R (R Z4047 u27 27) u60 60),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u56 Z1197 56),(R u56 Z2869 56),(R u56 Z1197 56),(R u56 Z1197 56)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z3868,(R u7 Z337 7)⟩,⟨(R (R Z673 u30 30) u142 142),(R u57 Z2067 57),Z3980,(R (R Z673 u30 30) u142 142)⟩,⟨Z954,Z2385,Z4071,Z954⟩,⟨(R u57 Z1245 57),Z3211,(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨Z444,(R Z1791 u33 33),Z3910,Z444⟩,⟨(R u71 Z745 71),(R (R Z2193 u44 44) u171 171),Z4001,(R u71 Z745 71)⟩,⟨Z1051,(R (R Z2459 u64 64) u176 176),Z4117,Z1051⟩,⟨(R (R Z1393 u89 89) u123 123),(R u128 (R (R Z3314 u120 120) u126 126) 128),(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨Z158,Z1543,Z3412,Z158⟩,⟨Z529,(R u101 Z1901 101),Z3941,Z529⟩,⟨Z790,Z2263,Z4029,Z790⟩,⟨(R u71 Z1167 71),(R (R (R (R Z2722 u49 49) u54 54) u61 61) u181 181),Z4152,(R u71 Z1167 71)⟩⟩,⟨⟨(R u7 Z304 7),Z1584,Z3651,(R u7 Z304 7)⟩,⟨(R Z596 u92 92),(R u101 (R u71 Z1999 71) 101),(R Z3963 u27 27),(R Z596 u92 92)⟩,⟨(R u50 (R u18 Z871 18) 50),(R u62 Z2341 62),Z4054,(R u50 (R u18 Z871 18) 50)⟩,⟨(R u56 Z1201 56),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),(R u56 Z1201 56),(R u56 Z1201 56)⟩⟩,⟨⟨(R u7 Z343 7),(R u128 Z1641 128),Z3898,(R u7 Z343 7)⟩,⟨Z700,(R u57 Z2080 57),Z3984,Z700⟩,⟨(R u18 Z971 18),Z2394,Z4078,(R u18 Z971 18)⟩,⟨(R u18 Z1296 18),(R (R (R Z3232 u61 61) u64 64) u191 191),(R u18 Z1296 18),(R u18 Z1296 18)⟩⟩,⟨⟨Z453,Z1818,Z3919,Z453⟩,⟨(R u71 Z751 71),(R (R Z2217 u105 105) u123 123),Z4007,(R u71 Z751 71)⟩,⟨Z1076,Z2483,Z4123,Z1076⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z3319,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R Z1498 u89 89) u125 125),Z3327,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,⟨Z479,(R Z1866 u98 98),Z3924,Z479⟩,⟨Z768,Z2251,(R Z4014 u60 60),Z768⟩,⟨(R Z1127 u82 82),(R (R (R Z2615 u49 49) u52 52) u179 179),Z4132,(R Z1127 u82 82)⟩⟩,⟨⟨Z184,Z1556,Z3500,Z184⟩,⟨Z547,(R u101 Z1933 101),Z3948,Z547⟩,⟨Z798,Z2269,(R Z4038 u27 27),Z798⟩,⟨Z1182,(R u56 Z2808 56),Z1182,Z1182⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1592,Z3670,(R u7 (R Z317 u5 5) 7)⟩,⟨Z605,(R u56 Z2028 56),Z3970,Z605⟩,⟨(R u50 (R u18 Z882 18) 50),(R u62 Z2349 62),Z4060,(R u50 (R u18 Z882 18) 50)⟩,⟨Z1213,(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u61 61) u185 185),Z1213,Z1213⟩⟩,⟨⟨(R u71 Z368 71),(R u50 (R u34 Z1726 34) 50),Z3903,(R u71 Z368 71)⟩,⟨(R u7 Z713 7),(R (R Z2165 u98 98) u105 105),Z3991,(R u7 Z713 7)⟩,⟨(R (R Z1020 u82 82) u92 92),Z2432,Z4107,(R (R Z1020 u82 82) u92 92)⟩,⟨(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122),(R u128 Z3247 128),(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122),(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1529,Z3372,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z488 u66 66) u73 73),(R u37 Z1879 37),Z3930,(R (R Z488 u66 66) u73 73)⟩,⟨Z774,Z2256,Z4019,Z774⟩,⟨(R u7 Z1137 7),(R Z2645 u123 123),Z4139,(R u7 Z1137 7)⟩⟩,⟨⟨(R Z189 u66 66),Z1568,Z3519,(R Z189 u66 66)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1958,Z3953,(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨(R u18 (R u1 Z814 1) 18),(R u101 Z2304 101),(R Z4042 u27 27),(R u18 (R u1 Z814 1) 18)⟩,⟨(R u56 Z1191 56),Z2817,(R u56 Z1191 56),(R u56 Z1191 56)⟩⟩,⟨⟨(R u71 Z330 71),Z1606,Z3854,(R u71 Z330 71)⟩,⟨Z635,Z2033,Z3975,Z635⟩,⟨Z945,(R Z2379 u126 126),Z4068,Z945⟩,⟨Z1225,(R (R Z3024 u27 27) u60 60),Z1225,Z1225⟩⟩,⟨⟨(R u1 Z396 1),Z1773,Z3907,(R u1 Z396 1)⟩,⟨(R u7 Z725 7),Z2170,Z3998,(R u7 Z725 7)⟩,⟨Z1032,(R (R (R Z2456 u44 44) u64 64) u176 176),Z4114,Z1032⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),(R u128 Z3300 128),(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R (R Z1390 u89 89) u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z1537,Z3384,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z519 u27 27),(R u101 Z1892 101),Z3938,(R Z519 u27 27)⟩,⟨Z778,Z2260,Z4025,Z778⟩,⟨(R u7 Z1149 7),Z2693,Z4146,(R u7 Z1149 7)⟩⟩,⟨⟨Z293,Z1580,Z3613,Z293⟩,⟨Z576,(R u37 (R u7 Z1974 7) 37),Z3960,Z576⟩,⟨(R u113 (R u65 Z856 65) 113),Z2330,(R Z4049 u27 27),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u56 Z1198 56),(R (R (R u56 (R (R Z2880 u52 52) u54 54) 56) u64 64) u184 184),(R u56 Z1198 56),(R u56 Z1198 56)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z1630 u30 30) u64 64) u160 160),Z3895,(R u7 Z340 7)⟩,⟨(R (R Z675 u30 30) u142 142),(R u57 Z2070 57),Z3981,(R (R Z675 u30 30) u142 142)⟩,⟨Z958,Z2388,Z4072,Z958⟩,⟨(R u57 Z1253 57),Z3229,(R u57 Z1253 57),(R u57 Z1253 57)⟩⟩,⟨⟨Z446,(R Z1813 u97 97),Z3915,Z446⟩,⟨(R u71 Z746 71),(R (R Z2194 u44 44) u171 171),Z4002,(R u71 Z746 71)⟩,⟨Z1054,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4118,Z1054⟩,⟨Z1447,(R u128 (R (R Z3316 u120 120) u126 126) 128),Z1447,Z1447⟩⟩⟩,⟨⟨⟨Z159,(R Z1548 u126 126),Z3427,Z159⟩,⟨Z538,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3942,Z538⟩,⟨Z791,Z2265,(R Z4031 u60 60),Z791⟩,⟨(R u71 Z1171 71),(R u101 Z2742 101),(R Z4159 u60 60),(R u71 Z1171 71)⟩⟩,⟨⟨(R u7 Z306 7),Z1585,Z3661,(R u7 Z306 7)⟩,⟨(R Z597 u92 92),(R u101 (R u71 Z2000 71) 101),Z3964,(R Z597 u92 92)⟩,⟨(R u50 (R u18 Z873 18) 50),Z2342,Z4055,(R u50 (R u18 Z873 18) 50)⟩,⟨(R u56 Z1202 56),(R (R (R u56 (R (R Z2885 u52 52) u54 54) 56) u64 64) u184 184),(R u56 Z1202 56),(R u56 Z1202 56)⟩⟩,⟨⟨(R u7 Z344 7),(R u128 Z1642 128),Z3899,(R u7 Z344 7)⟩,⟨Z702,Z2117,Z3987,Z702⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),Z2401,Z4103,(R (R (R Z995 u28 28) u52 52) u148 148)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨Z456,(R u34 Z1819 34),Z3920,Z456⟩,⟨Z758,(R Z2218 u105 105),Z4008,Z758⟩,⟨(R u18 Z1077 18),(R u121 (R u113 Z2525 113) 121),(R Z4126 u60 60),(R u18 Z1077 18)⟩,⟨(R Z1494 u89 89),Z3321,(R Z1494 u89 89),(R Z1494 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R Z1499 u89 89) u125 125),Z3328,Z88⟩,⟨Z482,(R Z1868 u98 98),Z3925,Z482⟩,⟨Z770,Z2252,Z4016,Z770⟩,⟨(R Z1128 u82 82),(R (R (R Z2616 u49 49) u52 52) u179 179),Z4133,(R Z1128 u82 82)⟩⟩,⟨⟨Z185,Z1557,Z3501,Z185⟩,⟨(R (R Z567 u28 28) u140 140),(R u101 Z1939 101),Z3950,(R (R Z567 u28 28) u140 140)⟩,⟨Z801,(R u37 Z2291 37),(R Z4039 u27 27),Z801⟩,⟨(R u56 Z1186 56),(R u56 Z2811 56),(R u56 Z1186 56),(R u56 Z1186 56)⟩⟩,⟨⟨(R u71 Z320 71),Z1597,Z3689,(R u71 Z320 71)⟩,⟨Z609,Z2029,Z3971,Z609⟩,⟨Z917,Z2356,(R Z4062 u60 60),Z917⟩,⟨Z1219,(R u57 Z3010 57),Z1219,Z1219⟩⟩,⟨⟨(R u71 Z370 71),(R u50 (R u34 Z1729 34) 50),Z3904,(R u71 Z370 71)⟩,⟨(R u7 Z714 7),(R (R Z2166 u105 105) u122 122),Z3992,(R u7 Z714 7)⟩,⟨(R Z1021 u92 92),Z2435,Z4109,(R Z1021 u92 92)⟩,⟨(R (R (R Z1339 u82 82) u89 89) u122 122),(R (R Z3263 u123 123) u125 125),(R (R (R Z1339 u82 82) u89 89) u122 122),(R (R (R Z1339 u82 82) u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1531,Z3373,(R u7 (R u1 Z101 1) 7)⟩,⟨Z493,(R u37 Z1880 37),(R Z3933 u60 60),Z493⟩,⟨Z775,Z2257,Z4022,Z775⟩,⟨(R u7 Z1139 7),Z2681,Z4140,(R u7 Z1139 7)⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),Z1569,Z3524,(R (R Z269 u2 2) u5 5)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u37 (R u7 Z1962 7) 37),Z3955,(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨(R u18 (R u1 Z817 1) 18),(R u101 Z2311 101),(R Z4043 u27 27),(R u18 (R u1 Z817 1) 18)⟩,⟨Z1193,(R Z2855 u120 120),Z1193,Z1193⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1614,Z3857,(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R Z647 u69 69) u73 73),Z2055,(R Z3977 u60 60),(R (R Z647 u69 69) u73 73)⟩,⟨Z948,Z2382,Z4069,Z948⟩,⟨(R u57 Z1242 57),(R u128 Z3095 128),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨Z440,(R Z1787 u33 33),Z3908,Z440⟩,⟨(R u71 Z739 71),Z2189,Z3999,(R u71 Z739 71)⟩,⟨Z1038,(R (R Z2457 u44 44) u176 176),Z4115,Z1038⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),(R u128 Z3309 128),(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R (R Z1391 u89 89) u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z1538,Z3385,(R u71 (R u65 Z127 65) 71)⟩,⟨Z525,(R u101 Z1895 101),Z3939,Z525⟩,⟨Z779,Z2261,Z4026,Z779⟩,⟨(R u71 Z1163 71),(R (R Z2696 u114 114) u120 120),Z4148,(R u71 Z1163 71)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z1581,Z3632,(R (R Z295 u66 66) u69 69)⟩,⟨Z587,(R u101 (R u71 Z1988 71) 101),Z3961,Z587⟩,⟨(R u18 Z866 18),(R u62 Z2332 62),Z4050,(R u18 Z866 18)⟩,⟨Z1199,(R (R (R u56 (R (R Z2881 u52 52) u54 54) 56) u64 64) u184 184),Z1199,Z1199⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z1631 u28 28) u64 64) u160 160),Z3896,(R u7 Z341 7)⟩,⟨(R (R Z678 u30 30) u142 142),(R u57 Z2074 57),(R Z3982 u27 27),(R (R Z678 u30 30) u142 142)⟩,⟨Z969,Z2389,Z4074,Z969⟩,⟨(R u57 Z1254 57),Z3230,(R u57 Z1254 57),(R u57 Z1254 57)⟩⟩,⟨⟨Z450,(R Z1814 u97 97),Z3916,Z450⟩,⟨(R u71 Z748 71),(R (R Z2195 u44 44) u171 171),Z4005,(R u71 Z748 71)⟩,⟨Z1058,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4119,Z1058⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z3317,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩⟩⟩,⟨⟨⟨Z161,(R Z1550 u126 126),Z3443,Z161⟩,⟨(R Z540 u73 73),(R u37 (R u34 Z1906 34) 37),(R Z3943 u27 27),(R Z540 u73 73)⟩,⟨Z795,Z2266,Z4033,Z795⟩,⟨(R u71 Z1172 71),(R (R (R Z2800 u114 114) u120 120) u126 126),Z4161,(R u71 Z1172 71)⟩⟩,⟨⟨(R u7 Z312 7),Z1586,Z3663,(R u7 Z312 7)⟩,⟨(R Z598 u92 92),Z2011,Z3965,(R Z598 u92 92)⟩,⟨(R u18 Z875 18),(R u62 Z2343 62),Z4056,(R u18 Z875 18)⟩,⟨Z1203,(R u57 Z2921 57),Z1203,Z1203⟩⟩,⟨⟨(R u71 Z362 71),(R u128 Z1647 128),Z3900,(R u71 Z362 71)⟩,⟨Z704,(R u34 Z2126 34),Z3988,Z704⟩,⟨(R (R Z1017 u82 82) u92 92),Z2414,Z4104,(R (R Z1017 u82 82) u92 92)⟩,⟨(R (R (R Z1335 u82 82) u89 89) u92 92),(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z1335 u82 82) u89 89) u92 92),(R (R (R Z1335 u82 82) u89 89) u92 92)⟩⟩,⟨⟨Z459,(R (R (R Z1843 u44 44) u52 52) u164 164),Z3921,Z459⟩,⟨Z761,(R (R Z2219 u105 105) u123 123),Z4009,Z761⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R u121 (R u113 Z2529 113) 121),(R Z4127 u60 60),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1495 u89 89) u125 125),Z3322,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2296097 ok2296097)
