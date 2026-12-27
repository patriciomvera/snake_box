import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s1724098 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 69823216705567) (lf 7986798647) (lf 14227767363)) (node (lf 5704425491) (lf 15906611405) (lf 3195163) (lf 5704425491)) (node (lf 53330676293649) (lf 105180088500219139439820828) (lf 3506535) (lf 53330676293649)) (node (lf 11745452199) (lf 57731273498697) (lf 15301640216) (lf 11745452199))) (node (node (lf 73735) (lf 811075) (lf 16846250171) (lf 15033172047)) (node (lf 3691192343) (lf 15101206729) (lf 3522871) (lf 3691192343)) (node (lf 3020201989) (lf 6510338139) (lf 3219847) (lf 3020201989)) (node (lf 1450129) (lf 15906726061) (lf 126454307012636) (lf 1450129))) (node (node (lf 112711552966797) (lf 6912811079) (lf 14093884494345342271550) (lf 139653278580836)) (node (lf 10478164982626875818004) (lf 14832804037) (lf 3260747) (lf 10478164982626875818004)) (node (lf 15503581351) (lf 1013431976714698912) (lf 10469212167) (lf 15503581351)) (node (lf 11437512784544503578646) (lf 13503584176538449985582) (lf 13422362678) (lf 11437512784544503578646))) (node (node (lf 10805715085) (lf 1925325) (lf 3178761) (lf 10805715085)) (node (lf 12819112095) (lf 6107586587) (lf 3539287) (lf 12819112095)) (node (lf 59926672416805) (lf 13134568226422340206628) (lf 15436144742) (lf 59926672416805)) (node (lf 139100906021021) (lf 1007699) (lf 123157785346106) (lf 139100906021021)))) (node (node (node (lf 1597573) (lf 140200551866543) (lf 8389615723) (lf 15301640259)) (node (lf 46730922074117) (lf 909391) (lf 3178785) (lf 46730922074117)) (node (lf 123156108132508) (lf 139103053766869) (lf 3309935) (lf 123156108132508)) (node (lf 16040452263) (lf 16040960235) (lf 94568469331996) (lf 16040452263))) (node (node (lf 1237127) (lf 1859779) (lf 208915598884956) (lf 17046683727)) (node (lf 13745439023113) (lf 696403) (lf 3350935) (lf 13745439023113)) (node (lf 11611185315) (lf 69825498701855) (lf 3441021) (lf 11611185315)) (node (lf 417827) (lf 15906676941) (lf 102266124582956) (lf 417827))) (node (node (lf 1302663) (lf 44535120453701) (lf 140204511707326) (lf 1302663)) (node (lf 8117414155484147122316) (lf 1540295950055653398) (lf 3342673) (lf 8117414155484147122316)) (node (lf 1450149) (lf 6778806307) (lf 12482723847) (lf 1450149)) (node (lf 11585104751532957909034) (lf 17114718383) (lf 15033172022) (lf 11585104751532957909034))) (node (node (lf 14027202705) (lf 1925339) (lf 3211535) (lf 14027202705)) (node (lf 14966841503) (lf 1810525) (lf 3375457) (lf 14966841503)) (node (lf 8707655931444491223180) (lf 125909249589412) (lf 10469212184) (lf 8707655931444491223180)) (node (lf 35738356244535) (lf 679987) (lf 548928) (lf 35738356244535)))) (node (node (node (lf 1597603) (lf 1441187619047604256) (lf 8523833403) (lf 17046683715)) (node (lf 5704425477) (lf 1958095) (lf 3326247) (lf 5704425477)) (node (lf 2885984291) (lf 123709890863261) (lf 3391859) (lf 2885984291)) (node (lf 35737416605713) (lf 68726792478821) (lf 10469531676) (lf 35737416605713))) (node (node (lf 40133852209157) (lf 125907840344261) (lf 139104999932092) (lf 126458065109076)) (node (lf 1261025489527668744) (lf 14698586323) (lf 3506497) (lf 1261025489527668744)) (node (lf 15369347237) (lf 140202699612319) (lf 3359103) (lf 15369347237)) (node (lf 12550824083) (lf 15906480301) (lf 116559775957036) (lf 12550824083))) (node (node (lf 927837191354318982) (lf 12101424440460528091144) (lf 3195139) (lf 927837191354318982)) (node (lf 2214846487) (lf 1745097) (lf 3473749) (lf 2214846487)) (node (lf 32438747504683) (lf 15772459235) (lf 1597575) (lf 32438747504683)) (node (lf 7010609527555859234970) (lf 15973843152) (lf 17046683702) (lf 7010609527555859234970))) (node (node (lf 1812111379) (lf 6241755205) (lf 3326223) (lf 1812111379)) (node (lf 53330676293663) (lf 68725718605853) (lf 3514795) (lf 53330676293663)) (node (lf 3288719403) (lf 61029808365607) (lf 524312) (lf 3288719403)) (node (lf 35738356211759) (lf 2056371) (lf 1695808) (lf 35738356211759)))) (node (node (node (lf 2483200005) (lf 175926222913568) (lf 16980598971) (lf 138551887888456)) (node (lf 30238247673875) (lf 12396576851988690042896) (lf 3408183) (lf 30238247673875)) (node (lf 8338730055520019054755) (lf 139103053717661) (lf 3539315) (lf 8338730055520019054755)) (node (lf 1450159) (lf 68726792233005) (lf 13892812828) (lf 1450159))) (node (node (lf 9731907717) (lf 7822338331541218279556) (lf 14093884496544902529118) (lf 126458870415456)) (node (lf 120407194837147) (lf 1531274456545771588) (lf 3424585) (lf 120407194837147)) (node (lf 56628540203047) (lf 1585320401457348640) (lf 3506559) (lf 56628540203047)) (node (lf 3355738132) (lf 9298226494919463764140) (lf 12482723894) (lf 3355738132))) (node (node (lf 5435957257) (lf 14027399365) (lf 3326211) (lf 5435957257)) (node (lf 4228112407) (lf 6376104027) (lf 3408215) (lf 4228112407)) (node (lf 1053937981860438178) (lf 15772442787) (lf 14228185172) (lf 1053937981860438178)) (node (lf 9224218816401005428890) (lf 1007735) (lf 109963645616186) (lf 9224218816401005428890))) (node (node (lf 7748434236364146507923) (lf 15906513101) (lf 3424537) (lf 7748434236364146507923)) (node (lf 53330676293661) (lf 68725987057693) (lf 3457381) (lf 53330676293661)) (node (lf 7449468967) (lf 130857387704518) (lf 647192) (lf 7449468967)) (node (lf 69823350956063) (lf 137454121795762) (lf 15435874368) (lf 69823350956063))))) (node (node (node (node (lf 1106053) (lf 69823216672815) (lf 974903) (lf 14228676692)) (node (lf 1946361877) (lf 663631) (lf 3244315) (lf 1946361877)) (node (lf 87046200935750735069642768) (lf 105181121531399715726917660) (lf 3309933) (lf 87046200935750735069642768)) (node (lf 12819226795) (lf 7449976939) (lf 15435874328) (lf 12819226795))) (node (node (lf 188423) (lf 1614019) (lf 16846119099) (lf 15301640271)) (node (lf 3691175955) (lf 14027399313) (lf 3359035) (lf 3691175955)) (node (lf 6778363941) (lf 69825498701915) (lf 3375485) (lf 6778363941)) (node (lf 1466419) (lf 139104127639781) (lf 138548935098396) (lf 1466419))) (node (node (lf 9961593105864873607174) (lf 927851487757353094) (lf 140204578693311) (lf 138553901154406)) (node (lf 6936696433977169445004) (lf 990909030104334484) (lf 3293515) (lf 6936696433977169445004)) (node (lf 1035923583015338118) (lf 1859683) (lf 10470088732) (lf 1035923583015338118)) (node (lf 11437512780695877238806) (lf 16040943847) (lf 647222) (lf 11437512780695877238806))) (node (node (lf 14026940557) (lf 1794255) (lf 3293449) (lf 14026940557)) (node (lf 14966595743) (lf 14967087323) (lf 3277149) (lf 14966595743)) (node (lf 130303739076749) (lf 13134550210374361710628) (lf 16912539772) (lf 130303739076749)) (node (lf 139100905906333) (lf 1007667) (lf 125356808634426) (lf 139100905906333)))) (node (node (node (lf 1204359) (lf 140200551866527) (lf 8389615707) (lf 15302418532)) (node (lf 5704458261) (lf 1712335) (lf 3178789) (lf 5704458261)) (node (lf 123156108132496) (lf 121510733455517) (lf 3342703) (lf 123156108132496)) (node (lf 16040583343) (lf 16040943787) (lf 10469425180) (lf 16040583343))) (node (node (lf 1368199) (lf 1613893) (lf 208915598770268) (lf 17047347326)) (node (lf 1261025489527685140) (lf 6107603027) (lf 3375425) (lf 1261025489527685140)) (node (lf 15369281699) (lf 105785658228184424664121374) (lf 3473789) (lf 15369281699)) (node (lf 417811) (lf 15906676909) (lf 11543248940) (lf 417811))) (node (node (lf 1433759) (lf 44535120453641) (lf 140204511576254) (lf 1433759)) (node (lf 8117414157133615890572) (lf 1540295949250248726) (lf 3375445) (lf 8117414157133615890572)) (node (lf 1450121) (lf 7181492323) (lf 12483354682) (lf 1450121)) (node (lf 11585104751532957909018) (lf 140203773485287) (lf 15301640246) (lf 11585104751532957909018))) (node (node (lf 7674638256168252833928) (lf 1053962173398220994) (lf 3244303) (lf 7674638256168252833928)) (node (lf 1318945) (lf 68725987057755) (lf 3408225) (lf 1318945)) (node (lf 8707709976289488486540) (lf 129757741613220) (lf 11543085080) (lf 8707709976289488486540)) (node (lf 35738356244527) (lf 13651140118577370775602) (lf 1597504) (lf 35738356244527)))) (node (node (node (lf 873787397950718084) (lf 175926223028272) (lf 17114833147) (lf 17047249022)) (node (lf 83418980732527781374738436) (lf 1712209) (lf 3178801) (lf 83418980732527781374738436)) (node (lf 2886000675) (lf 139103322218653) (lf 3424627) (lf 2886000675)) (node (lf 1369121227842879504) (lf 68726792478765) (lf 13087506460) (lf 1369121227842879504))) (node (node (lf 40133852274697) (lf 125908377247941) (lf 1139548160517701820) (lf 138552693194836)) (node (lf 10404368998033204142098) (lf 14295916691) (lf 3522881) (lf 10404368998033204142098)) (node (lf 15369281669) (lf 1008928926708908190) (lf 3383707) (lf 15369281669)) (node (lf 102266595197074) (lf 139104127590605) (lf 123156845821996) (lf 102266595197074))) (node (node (lf 1187857) (lf 12101532526851584983048) (lf 3227907) (lf 1187857)) (node (lf 4228128799) (lf 1843401) (lf 3490133) (lf 4228128799)) (node (lf 102816082665643) (lf 15369789603) (lf 13422878792) (lf 102816082665643)) (node (lf 9224227824150620029098) (lf 15973843120) (lf 12482773050) (lf 9224227824150620029098))) (node (node (lf 1812127763) (lf 7315628109) (lf 3178773) (lf 1812127763)) (node (lf 35736342732825) (lf 68725987057749) (lf 3539297) (lf 35736342732825)) (node (lf 3288719399) (lf 108203214782563847118798918) (lf 548888) (lf 3288719399)) (node (lf 35738356211743) (lf 1859795) (lf 14227767360) (lf 35738356211743)))) (node (node (node (lf 13221601413) (lf 565315) (lf 17114816747) (lf 139651399532616)) (node (lf 1677910035) (lf 12396644407632502292496) (lf 3424567) (lf 1677910035)) (node (lf 1351717) (lf 139103053652125) (lf 3252619) (lf 1351717)) (node (lf 11879686289) (lf 13429720636300764741676) (lf 116558702215196) (lf 11879686289))) (node (node (lf 13490069641) (lf 8412634141899923931268) (lf 14093884496544902529086) (lf 138553498501216)) (node (lf 102814874558611) (lf 1531274456545771540) (lf 3457353) (lf 102814874558611)) (node (lf 10846928735012479320070) (lf 1585320401457250336) (lf 3539327) (lf 10846928735012479320070)) (node (lf 294932) (lf 1957999) (lf 524342) (lf 294932))) (node (node (lf 3288604689) (lf 936859236700815496) (lf 3350935) (lf 3288604689)) (node (lf 6375596055) (lf 6241869851) (lf 3424599) (lf 6375596055)) (node (lf 1053944579064422562) (lf 8634112179769926238370) (lf 15033171975) (lf 1053944579064422562)) (node (lf 9224227823600260169882) (lf 974947) (lf 12482895930) (lf 9224227823600260169882))) (node (node (lf 1220629) (lf 14832738501) (lf 3473689) (lf 1220629)) (node (lf 35736342700049) (lf 68725718556749) (lf 3359079) (lf 35736342700049)) (node (lf 7449600047) (lf 130857387704486) (lf 1695768) (lf 7449600047)) (node (lf 34638576148527) (lf 1040503) (lf 16912449600) (lf 34638576148527))))) (node (node (node (node (lf 1204357) (lf 69823216672799) (lf 2056315) (lf 15033172035)) (node (lf 46731190542357) (lf 647239) (lf 3326235) (lf 46731190542357)) (node (lf 123705863954589) (lf 139103322218715) (lf 3211631) (lf 123705863954589)) (node (lf 16040452267) (lf 7315742763) (lf 16912449560) (lf 16040452267))) (node (node (lf 319495) (lf 1630403) (lf 2072701) (lf 15302516836)) (node (lf 3691241495) (lf 15101206673) (lf 3391803) (lf 3691241495)) (node (lf 6778298373) (lf 8523620447) (lf 3391869) (lf 6778298373)) (node (lf 450611) (lf 139104127639725) (lf 139648446742556) (lf 450611))) (node (node (lf 1302673) (lf 1035941177349128326) (lf 140203773386943) (lf 139653412798566)) (node (lf 8117414157133615939732) (lf 6375923735) (lf 3342667) (lf 8117414157133615939732)) (node (lf 1368229) (lf 6913040483) (lf 442375) (lf 1368229)) (node (lf 11437512784544503480342) (lf 17114718443) (lf 1695798) (lf 11437512784544503480342))) (node (node (lf 14026940553) (lf 1925327) (lf 3326217) (lf 14026940553)) (node (lf 12819095707) (lf 16846135515) (lf 3244383) (lf 12819095707)) (node (lf 6936768500368374268044) (lf 129757741859012) (lf 17046683655) (lf 6936768500368374268044)) (node (lf 103916332482716) (lf 811091) (lf 138550948364346) (lf 103916332482716)))) (node (node (node (lf 1335431) (lf 105015844126878) (lf 8389615675) (lf 15436636262)) (node (lf 1946329093) (lf 1695943) (lf 3211559) (lf 1946329093)) (node (lf 123156108116112) (lf 139103053766813) (lf 3482023) (lf 123156108116112)) (node (lf 1450033) (lf 9224444023324234498218) (lf 102265050841116) (lf 1450033))) (node (node (lf 1630343) (lf 55531042054213) (lf 139105000063196) (lf 123159530176596)) (node (lf 1261021641035644936) (lf 745555) (lf 3408193) (lf 1261021641035644936)) (node (lf 125905692565667) (lf 140202833862875) (lf 3506557) (lf 125905692565667)) (node (lf 3959873587) (lf 16980484301) (lf 109962706092076) (lf 3959873587))) (node (node (lf 1695903) (lf 44535120437257) (lf 140203706269886) (lf 1695903)) (node (lf 1302559) (lf 1540295950055555094) (lf 3391829) (lf 1302559)) (node (lf 96768164659336) (lf 6913024035) (lf 524295) (lf 96768164659336)) (node (lf 105015911211163) (lf 9372022478413690945710) (lf 15435874358) (lf 105015911211163))) (node (node (lf 1204243) (lf 5436448837) (lf 3260687) (lf 1204243)) (node (lf 35736342749209) (lf 53332555816989) (lf 3440993) (lf 35736342749209)) (node (lf 8707709974640019669132) (lf 1892455) (lf 442392) (lf 8707709974640019669132)) (node (lf 35738356244511) (lf 2056419) (lf 13422362688) (lf 35738356244511)))) (node (node (node (lf 1409359877) (lf 175926223028256) (lf 16980599019) (lf 116561655005256)) (node (lf 117108525670547) (lf 53331750395977) (lf 3309873) (lf 117108525670547)) (node (lf 15235063971) (lf 139103053717709) (lf 3473779) (lf 15235063971)) (node (lf 11879702701) (lf 68726792429645) (lf 109961632350236) (lf 11879702701))) (node (node (lf 9739988966106397196292) (lf 117111747289221) (lf 139104060407996) (lf 139652204838996)) (node (lf 10404369013426501148690) (lf 14698569875) (lf 3227973) (lf 10404369013426501148690)) (node (lf 1368103) (lf 1843297) (lf 3408255) (lf 1368103)) (node (lf 409636) (lf 130307497500845) (lf 126455380754476) (lf 409636))) (node (node (lf 2214731785) (lf 12101532530700077023240) (lf 3252619) (lf 2214731785)) (node (lf 6375612447) (lf 15034122440) (lf 3539285) (lf 6375612447)) (node (lf 102815948431523) (lf 15772475619) (lf 1695879) (lf 102815948431523)) (node (lf 9224227824150620029082) (lf 15973613744) (lf 12482797626) (lf 9224227824150620029082))) (node (node (lf 5570224147) (lf 14027432133) (lf 3375385) (lf 5570224147)) (node (lf 53328528777241) (lf 53332555767837) (lf 3375461) (lf 53328528777241)) (node (lf 7449485359) (lf 108203214755541699262988326) (lf 1597464) (lf 7449485359)) (node (lf 69823350956087) (lf 1859763) (lf 15033172032) (lf 69823350956087)))) (node (node (node (lf 13221798021) (lf 581699) (lf 17114816731) (lf 14227767375)) (node (lf 30238650343447) (lf 14027432137) (lf 3473719) (lf 30238650343447)) (node (lf 3020202019) (lf 8265136760400524181660) (lf 3449251) (lf 3020202019)) (node (lf 1450157) (lf 15906726117) (lf 123155772080156) (lf 1450157))) (node (node (lf 95118293082253) (lf 8412670172895966150788) (lf 14093884496544902398014) (lf 139653010145376)) (node (lf 120409073885339) (lf 1531270608053633044) (lf 3195211) (lf 120409073885339)) (node (lf 10847144907794593103878) (lf 1585320401323032608) (lf 196615) (lf 10847144907794593103878)) (node (lf 11437260579116744491030) (lf 69826438324327) (lf 548918) (lf 11437260579116744491030))) (node (node (lf 5436088337) (lf 12175328519692063703106) (lf 3547567) (lf 5436088337)) (node (lf 10805829787) (lf 6376087635) (lf 3473751) (lf 10805829787)) (node (lf 1417261) (lf 1876069) (lf 15033491552) (lf 1417261)) (node (lf 103916399599773) (lf 974899) (lf 13893058618) (lf 103916399599773))) (node (node (lf 1677893651) (lf 15906480325) (lf 3490073) (lf 1677893651)) (node (lf 53328528744465) (lf 68725718556701) (lf 3408231) (lf 53328528744465)) (node (lf 12819243183) (lf 127008761233574) (lf 14227767320) (lf 12819243183)) (node (lf 34638576148511) (lf 8523800631) (lf 17046683712) (lf 34638576148511))))) (node (node (node (node (lf 1335429) (lf 96114251522628260181950494) (lf 8523849851) (lf 15033983072)) (node (lf 1677893637) (lf 778319) (lf 3522845) (lf 1677893637)) (node (lf 123705863938193) (lf 123709890977949) (lf 3285391) (lf 123705863938193)) (node (lf 12819226791) (lf 7449960491) (lf 17046683672) (lf 12819226791))) (node (node (lf 581639) (lf 1728707) (lf 208915598884972) (lf 16913129596)) (node (lf 10604437638) (lf 8265082710607389065360) (lf 3277119) (lf 10604437638)) (node (lf 10773348923200854310916) (lf 6510338079) (lf 3416479) (lf 10773348923200854310916)) (node (lf 483379) (lf 16980484325) (lf 11543167020) (lf 483379))) (node (node (lf 1433745) (lf 1646665) (lf 140204511707358) (lf 139654889193596)) (node (lf 8117414157133615939724) (lf 1540295950055653446) (lf 3178833) (lf 8117414157133615939724)) (node (lf 1450151) (lf 7181475939) (lf 1105974) (lf 1450151)) (node (lf 1531963) (lf 17114718439) (lf 14227767350) (lf 1531963))) (node (node (lf 11879587985) (lf 1794243) (lf 3162383) (lf 11879587985)) (node (lf 14966579355) (lf 9224371956933029675162) (lf 3318163) (lf 14966579355)) (node (lf 8707709976289488486564) (lf 129757741858980) (lf 17046757502) (lf 8707709976289488486564)) (node (lf 1564735) (lf 811059) (lf 139650460008506) (lf 1564735)))) (node (node (node (lf 1597587) (lf 139650795946142) (lf 8523833451) (lf 16913031292)) (node (lf 5704491029) (lf 1827023) (lf 3309863) (lf 5704491029)) (node (lf 2617548835) (lf 139103322218701) (lf 3359091) (lf 2617548835)) (node (lf 35737416622125) (lf 1941613) (lf 10469507100) (lf 35737416622125))) (node (node (lf 1122313) (lf 97926681115943859833552900) (lf 139105000063164) (lf 125358553464916)) (node (lf 1261025489527685128) (lf 679955) (lf 3440961) (lf 1261025489527685128)) (node (lf 11611185285) (lf 140202833862815) (lf 3539325) (lf 11611185285)) (node (lf 12550824099) (lf 16980484269) (lf 13892943916) (lf 12550824099))) (node (node (lf 1695919) (lf 12101532530700077023300) (lf 3162371) (lf 1695919)) (node (lf 2214846491) (lf 1843413) (lf 3424597) (lf 2214846491)) (node (lf 1400875) (lf 15504023779) (lf 1105984) (lf 1400875)) (node (lf 138001528610971) (lf 16040960209) (lf 16912449590) (lf 138001528610971))) (node (node (lf 1543675923) (lf 6241787981) (lf 3293455) (lf 1543675923)) (node (lf 53328528793625) (lf 68725718605909) (lf 3490145) (lf 53328528793625)) (node (lf 8707709976289488437388) (lf 61029942616103) (lf 12482723864) (lf 8707709976289488437388)) (node (lf 69823350956091) (lf 2056403) (lf 647232) (lf 69823350956091)))) (node (node (node (lf 2483101701) (lf 1441187619047604256) (lf 16980599003) (lf 123158724870216)) (node (lf 117108525670533) (lf 53331750363153) (lf 3359031) (lf 117108525670533)) (node (lf 11476983971) (lf 121510330736797) (lf 3506547) (lf 11476983971)) (node (lf 11879702701) (lf 68726792429613) (lf 10469629980) (lf 11879702701))) (node (node (lf 9740205138888510980100) (lf 125908377182341) (lf 2089087) (lf 125359358771296)) (node (lf 102815008792731) (lf 1744981) (lf 3375433) (lf 102815008792731)) (node (lf 56628540137507) (lf 1585320401457348688) (lf 3441023) (lf 56628540137507)) (node (lf 409620) (lf 139104127393965) (lf 139649520484396) (lf 409620))) (node (node (lf 3288473609) (lf 14027399367) (lf 3285391) (lf 3288473609)) (node (lf 2080595991) (lf 1794139) (lf 3359063) (lf 2080595991)) (node (lf 129205167038635) (lf 15504007331) (lf 14227767303) (lf 129205167038635)) (node (lf 9224227824150619963546) (lf 15839396016) (lf 13087752250) (lf 9224227824150619963546))) (node (node (lf 10134659219) (lf 14832771277) (lf 3408153) (lf 10134659219)) (node (lf 53328528777233) (lf 68725987057741) (lf 3424613) (lf 53328528777233)) (node (lf 4228243495) (lf 108203214782563297027211302) (lf 13422362648) (lf 4228243495)) (node (lf 69823350956079) (lf 1728691) (lf 15301640256) (lf 69823350956079)))) (node (node (node (lf 7231862348606289805445) (lf 680003) (lf 17114816699) (lf 14228774996)) (node (lf 2080579607) (lf 15101206733) (lf 3506487) (lf 2080579607)) (node (lf 6778298403) (lf 1826911) (lf 3187075) (lf 6778298403)) (node (lf 11879686289) (lf 16980484331) (lf 125354795368476) (lf 11879686289))) (node (node (lf 95118293049477) (lf 1630279) (lf 14093884496544365527102) (lf 138553766936676)) (node (lf 1286173) (lf 14295916741) (lf 3244363) (lf 1286173)) (node (lf 15503515811) (lf 15101321425) (lf 1105944) (lf 15503515811)) (node (lf 11437512784544503578662) (lf 13503516619794991923246) (lf 1597494) (lf 11437512784544503578662))) (node (node (lf 5436219409) (lf 1794253) (lf 3383707) (lf 5436219409)) (node (lf 10805829783) (lf 6376087579) (lf 3490135) (lf 10805829783)) (node (lf 59926672416811) (lf 13134568226422340206660) (lf 15301927012) (lf 59926672416811)) (node (lf 139100906021037) (lf 1007715) (lf 116560715481146) (lf 139100906021037))) (node (node (lf 1946329107) (lf 13758931085) (lf 3522841) (lf 1946329107)) (node (lf 53330676293657) (lf 68725718491165) (lf 3457383) (lf 53330676293657)) (node (lf 16040468655) (lf 130857387475110) (lf 15033171992) (lf 16040468655)) (node (lf 69823216705591) (lf 974951) (lf 13423370312) (lf 69823216705591))))))
set_option maxRecDepth 524288 in
private def p1724098 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x145a28ac5590c05144e2b085148a1b150c28944e78abe1432254c56709cd0a362a984a884d715541354225851a0892121c28d048509ae2a8826a802300441354009801209aa007c00f04d5004e30380128a3f183c009451d8aea004a28cc5bf0025145e2f580128a2b183400945138b26004a286c60b0025139e3098012895317fc009426784ce004a113c2270025088e1118012845308a4009400189520002248c4a909211216254848488cb12a4232425d89ce0972021c4e70085118e273846289e3148436a44518a421142233c51f08cd11be28e846e8973147425c446b8a4e11aa252c5270949137e27884de89ff143427f44bb8a1a12ea1f5c51507d5144628b83ea898714641f5446f8a260faa235c51107d50976261825c808711bc021446788ce010a22cc46b0085000622c80008c930ffc37444bd880619221e6c28909790d36110834c821b088c08640dd809a03721e0c0210d090c161148304877f06b436c413b804a04ea09ec02502790d6e14483c086570a241df42a7850e0caa117c21b045d00de0108036806b008401a429b85060a6a11cc2910e2d050e1118238814f0a2c15340298052029a015c02b028508ee111823a866708a41ad4245851e0cca112c2250489090e112824287170a441e64185830a0e2a299c2a901420b22228c4510001128e29984a280cf019c359444f8002049c227851f0915067e2998686832f067c0cb80508e4b10840e947238122141605984538002114c24144bd84ba0efc25e85210a090b9617282e308951b3636684288dd70f1422444898912010a124c33704920b1a244c4670a3e12221f8c4070851075e1e386eb0e1d07460eb83f103a108f6111823c8e430f1c1ea471f805600b41bf471d8246160235ac29105160f52269c4d30d6a10aa38dc2a905951c661a7870e8e2f0d3c1a883cc87170e2c0ac4715825205540b24713855a0c841634711880e10f228dc51f089e000225ac51b09691c3e1e383788e1b100c2e8470b881a0be42144709810606da262c4c504b91c1e057866704311c160d281c28e071c0436d8428869b0d2c1a686528e030bcc15d421183d206b410886ff8cd6179a0dcc1a503710d7e116835e8d9b1b6c15d45e78142100c0e0447f84820dd223cc51d08f1117622e847e88d311a402144c78826161c26384190bce17442fe8497835a07a405084030382117e24b845f09560852345c27507ad131e209864b0c6a161c2fe80ff059e18f214cc2990086131c28f8466897f12fc12e44cd8d1613321afc34506bd192e20986130c561b341d6864a8df303fc055464b8826105420c85e70c2618ac37c8641034e1bfc04785a50c9610d40f186810b6d1bfe20984190cf2179a37ec08f036d1bee11686ae8df31be420984190cc6179a37cc3ed02360d9a260c08b0579115e271818184ba115c260415b808205ba08bc181022e056a23ec4f108f90c161f68351060a10b2333c66708f1141e011802503850436086842f04f61b3226bc0ff0d3e109a253c3090df111ce04581ba88db14cc26b42078086081c2368507094d024e0008093089e147c23946f985620b0a37bc133046e0da237ac3c5073e0f42379c3c306aa0de2378c1f504251a2634484a28333066402846ef873a1bb61a883648dd70fb422446c188261b02374c1c1037e028c09c81370cc91b2e2038426821b10d4218839f075a1b2a084c109008a0432373c2a905911b961298059049d110604586ae887f11041ec843e8dc710440e446e187ba0f8c21e46df87c606d236ec3c903320f5236dc529099f147426746d987fa07fc0e046d787c610a236ac4bd04b91b4e104820b00a11b460aa81d88d930c9421e40dd81ba07540ec80e10d911b3e0f084308d9b1054365c41704d51b260c180508d8f0d3c1b246c5874e0d9a361c19d075e0f5a360c3c708911afe209842c8d7b101c1cb84268d77103421446b987c210a235bc4eb06751ad6278852c8d6705f40708050890f117424346b1875e10ba357c2a905791ab6098814c8903148424046ab833a16aa301c60300251aa62ac861f00a1175e159807889ef147427b454b8bae152c00946a78826111a1b8c37108751a9605584970a6611d2351c04304ba11a429084bc857f0fcc15f83688d430c64218469f8ce2086234ec4b109df13c4277469186721496292852709d514c6348853089431174250469b8a6614c234cc32506711a5e29b849b8a3a126a34ac53709b7147426d469385620fe2348c53309551a3e1d5819f02de018c1eb468d879e0d02345c52708ed143e1f584290a1e1a2629985228d0f143c1f54685808600dc233851f08c111c601e816e88b7010c22d84708d070be419c4681824606d20afc1c9084e057c109467f87560d9a33ec1a5037d19ee07f82148cf3069c0db4677834e19d604581b68ce70854338c4ad0cdf149c292466d854a0d0227dc53309f519ae25586698a66125a333c51d095d1996000804308a2148423444558002114e22a845289f3143427c4663834e06d2330c1230cbf06940da465d811e196e0d281b689671174259465985520aea32bc52709990c16182830f04d5195602280470419194e000825d08a6146c25f4651881a109a327c2a503420f52326c107020a0142325c30d063609aa324c0a5064e07cc16483e903810bb617683210671) (ReplayFast.packedGroup 6 0x109a10bc11f08a9056e18d83ad086503560ce815a80b30f1c22380e90891015602c8055067502e605c82e68113174c23d85b9034a176c2ea8549071617942dc808901aa015c2b780ff0152085c0db40a9893219a433784ab0152085210bc0d5002a15bc07f808900ae16e42a485d50bb6085c29784b30b7e08540f884670926064c0da811d0eb5085e2b780d50716179402b85b90a9217542ed85e7015307c40f9845b08ce124c05482eb05ee13140c981c188120e4c21340a988ce124c214842b0812102c35183990325022606a856f0b720e2c2f285db091612ac25684b10cd2195c33784ef0e9a178407f82170bbe0bcc16c84290dae0cf404480a907b20f840e08059057207c40f9824d0781085e3a685e10ade03fc24584ab08da19a406a85b90a9217542ed82d10bb2100c05084bd006600c40d281b5042e070c0f8810f0eb5122e2b7830108f71d342f0430181fe086206ac74d0ba603542b785b90bc203fc10c84af08f2028405742d98cde195c17986b90e0103563a585df01aa0b3c2f04127834a0ff420385e70cb6126424d80830cde14dc36584290e2210ec16c827307060c0206ac0d50ade16e42a485d50bb6174c07f81a505a206dc2ec808700fa100c05080af08ea11ec33484bb0bce070c0da81f1021e114428d875b091a122c02f8191027a049c1c086fe8edf1c443a7c5310cf503562dc81a50b7215bc04e877108ea1dbc05780ef01aa1784290874e8edf1dbc2dc47718b7215bc33485e70edf07cc2e9476d84820b323b5c46d05991276179874687cb100405082410ed60b2c1f483e5038612741ba476b8802138426e84a109fe070c1f383748ed30fa4165466787fa0df41bc81350776199c33e476188161c4c3b084288ecf0bac20584288ecb10a4213827305d612fa3b1c213043216fc0f881010d451d8633784d886430c9c19086a289a313fc2684503863e140a3afc1bb036a1d7604385528eb711a422c84510eb3154c3a4c07d036d1d1e04587470a52133c32c47478dae19d239ec391097d1c0e15482f30e051a46348842885770aec27545258a4a10aa384c66f0d951bfe12082548d4b0c9419382068a031404166469d8d4a150a2ffc49f0936137c29b87088bc71a7419d45a98bfe0d922c6c2a9058d0e2e2b785d30e9a17842dc81a50716131c0fa86ff0cf50e2e2dc81a50ade184c2c685df0b521cf40f283190e4e1a042f1417f86ca09d41eb83d102fe0e2a11cc3d707a205fc11c470985920f8434345ff803a050a2c6c1a50c26177c2ff81e30e12163210bc2170cd6150a15dc65705751cf62ee8747073e0eb439e87490a951d5e15482bb058e195c26c4755875a10d23a9c12303751d4604181ba8e9f0b3c2ef44cd81e60aec26680aa8e9b0b3c2ef874b8ade184c2dc45ff8e8e17fc1d2873c8e93105c2184747885e10d420a873c8e8b0b2436a80aa8e7b1774184873c8e87104c1fc40f581ea02aa086c3a7085e04341f6836484f709ec1b5450189be1402281c503088d1d061a7837c8e7f131c393473d862a152a39cc5b9081a173a2dfc1f301e208520c4c1870312112200bc0870376086400b85be83ab06c405d81d48a43179c39c8520833306840cc473b834a07d40e044418cae110224ec4ff09390ab615682af0ca51a7e04f809b0cc914ae34f842a8a070eec1b9448589f214ac213443987f60c9421c4073839601cc0e481cb070a02cc24284c485570aac177850308511ce626f849e8d9307fc0d686c90d2e179a39bc1fd03f61162281c529099e0ae2240c0d101b60ce2067c1ed042a033c0e543cd82ea0f321cdc3c50836111a12ec39b04ba140a22bc48101650c0622b830081af035c0e545078a0e151239ac0fb08b11cc607682148c3f07f40e0457b8c4e0044004800f0a3d149e30f852689c7105c20a857b0012138a312c3a70c491a1614f83408c4b18941d6801100121a12301c205040611a2271c57b082a105c301427181f208520c0c731057609c40c04021804600840574303844e08a41fc428385060a1c19d4271857609c415e41818302138c1814733843e086c15e473185560b6415d472f81a6035421e472d85120a1c21c4329843e08840cf420188220ca4100472b866a0b52394c4ad04250806100843c8a4f0024293450d80121432393c3a7085902b6011802101591c960fb81f908b11c5e20881ef0d0d1be607f80f30b391ba62e280110012003c28c46d985521be416486d588da11d2364c4110d0d1ace1a783668d2b10e434a82c686c708b41b1468787f61b222a5c0090a951a1600784e68ccf1a5c21d4613834a19d22ffc5dd0bfd183e37e85688c1712ec23d45ff8c1617fa306c1e3075e10d2305c431086a105420b83b70011181e25284ac8c070044007851c8bff10c421a8415082e0edc2a5c011001e152a286c011001e1432293c0110a4d17ae0f3831f089516fe33380b08b270ff40df43cb87960de22bac1dd007a05922b0c637023e1814310855b0cc9157e15283d688e30774238455d82aa1c94008455988460b9a2aac35107f1099e0d881af04cd154e0d481ab08a915460d781d887ef0fdc1614543834a0702299c61f02aa055c0048527801e145206ec51b08aa122c25f8395024d012602480dc8a43100c29940138aba004a28fc5630a3d147629f851c8a33151c28c45178a9e)) (q (ReplayFast.packedGroup 6 0x4fc1be4153832a054a2c9c1b107f1113622685a682ab05542a1449589960ae20dec5a703271064226415783c210642188701085e0c341cf8526808706c405d8157001d009602184950325008e01180250379154620c86b08a971a54218453187da1014333405f80b6017a288c6e7059a090430a44f181b20b22176c16f05da1a8a02fc05f0675059e0f1816689270fd4256434b855e01bc1654103842a084c02d818f020507661a583bd08d60762242c1e30d620ebc20a8417086a0c6c119444d83be1ac21fdc08f0dfa0f8c381416b81121c5c298816a87eb195c32c43dd8636176a1edc5a104821652013c023004e0b320c3c0f9030d03de07b85d487a31a6c236821d0a21094e01180270e35039e15482ba81af198c044407381ae01ca071c0e701c6030a01ac2530dca00d215dc08f05750f3618a83a5801200441d243b5883e07521b0c48506c10ece1fd8646874b003c28e426584ca100c2b6438d88261122034c3d100d20f4a1bdc2e707990d6613686e8846f0c3418d86e882171074111836881bf031406480df00c2042a119c00f001200440094223846e08cc135800f0022088a19bc31507661afa182c233076a0daa178c3c900a10a4621883a5061a149a132c3dd0cea0994147c4030b8d0a2e1e3837a84cb099420185ba84cb098c168824304ca0ffc145870f03ae0f1c1f681e706fe111c0a3831f07aa0a4c147411585820dac1b2811507ea0d44007826b00120c0a147c0ff0bc60852145c4030b9909be20183ff0b99099616784030b91098e1fd870c80cf04c41a7867e809b013403341ff809a0bc20e9c04d09250436026810c833301340cc4009809a0022007c04d001d0046026801083a301343694197809a065a0e7c04d060901460268050838b013432641b983c2074a0c1c5cf0b8e0c642c5416f867209bc19d416d86320c2418a818282d707bc10a4155864a17fa094c241058d04660878664809b0134145829107a10396097816e816306b40ff404d809a067435a404f834a07d42c9404d8b5e0464313838f0be2013c026828f05221ad4058818d0b8a08340728128825713c40c7819108d104a6226862a8233098c13286250cc21712058c5f10d6a06342e280b101cb1bc433886ca816318ac20f80b0818f0d4c0958366816f0b4c121406782aa077400680c700ce074405b8196818f07140ee815502320ec40b54067838a07740aa811900ce0ec40b64067801a019c0c681e70252077408c811b01ca073c06380c305d201ec19b81b90b750cde36b8728838b077400680070da2055408c80110aa202dc388800d000e1b441d08010837b07141ee81bc83b314d421d41298232055400680070da207740ec812902d9083e1f383db037d076639d83368233003400386d103ba010408c854a83a7106435040a98152179a072c1af02aa07740e981d901ca00340cb87148317100c34e4163834a179a08cc155001a001c36881dd035e010401e80110da60d642a8842101ca083c08c818b02c60e3238ac155001a001c36881dd035e04a438a8575008200441ac855102320394028473d864a1dba39dc3b7074a0042399c6870b911c460cb816a8e0310bc140843083ff07fc2c946d78cde1b5c0db46ff86120c5437446d183ba02f421182670da109d634d868684b30dac1eb827504b2029a37bc3d504f20f4a375c3ad0dd11b362e586c78246198a0b7c03f02dd142602185088d73106c37546a5880e1a1a2a8c4210aa10e761ce836682cb0c5c18586e882a7054c0b2469f861a10c234ac42f02b60c341cf86e88af719040fa85ca8ab30e5417b842a899b19bc0dd81b50eba1522244c3a9073a15ea081c489020510a60f381e90896107c04443fd87fa1cea19bc3b1074215ea14cc0bd019109b605e855884ab131c184842c83031ccc0c04249810a13320bfc3a902fd0896019825482f7107c20d841d0449017617984070852148c34d843908da0aa41fd83250a52133c15c852d09de0924343817b0dce0364144802306720cdc02e826d0531060614381808a230fec288460b850e1a92190c28706411776011869e8abb0fec34a42ad843e0ab22a5c1af0ab903561d880d48557102c155435f87020d7a024c04500910f2e1d386c686ab0d541e542258bba152a016c02d044907ae109821903d6040422c45db8c5600242ed45df8bce128426144cd85fa1332268c4550e6d0af61a282a9048208b41ba84d10579095614b80fd04aa182c057415782ae076207ac0a101e9117e22f867c8bb718ac008800f095117661a2838106c1090e016824286c70e041a283628bab0a5c19d459983ba02ec064447f87020d1423f454985ce1d92288c3250d0e0f84163450d89be1442280c401048202842808372897b03a4122449b85f203e424d44938dee08dc2498351062e0c2c004449b8a4a0cf2249c6f7012e0fcc1614077856601dc161448d871e0d9215dc0f905ea0aea245c08505fa1b3223dc2e90861119e1e4844885770aec19c40b185220a3c2234031810e00c40584453865a107422543d985e610a21c5c08f010615f217fc0f9064a101c0c3c2f90d21060e2cc850c8233060c0c3811885e30044007800904d606cc18142e788120e4421340b585be114c05a42d9837606d403f808d07c606a436b8455084e0bc417f873c849b048c1cb81b507c6) (ReplayFast.packedGroup 6 0x196a093c05b086e087c3048623024d017e02f8024843f056c02d82cf043e170430b81f50605087e203826506b2088410f832a844309941ac840703ea07e40fb85bd0a8a172407f83250d220bdc1758347024a047c1a8421f843e08842de81a505090d66203872d0c4214e407f838286a30d4417383910a5a135c277805f0eb50d4625f85530e9211521a3c34701f6101c2668325052e1ada1a3c75f0e49049e2e5857b0606049a195c303024e1722181c2650e79009e04a80970025008601086d5004d0bee3b485e682b70994027863302ab099402786010c3a017419a805b0b8e03de0fa8126814b0d441ce405b84ca013c2be85790ae614f421b82cf05a215fc121857700b616142b681f501ee15a418c80a50b021c9c1f684e30a6205fa052c53d0ae615e4132804f0afa0b3c2bf82d10aee15b407b80a50ad103de13280f6814b0994027815702b615bc0f18663024615aa02dc265009e15f4167857f04ca15e42b9853d0ada07d40aa86a5014a14ec25984a100b50ad604a80970a390aae020831702270c2c02140b1835a19a4251869b01621b8c21d8179070e044c19584910a150a1e00480110605044e0d68411022602c2093c613024d008e0118648850b100c2ef411988060462136c2eb0ec108e6132845e83b30ffc28841cd83ba103a0abc1b902ad05661ff81588357078c0ec417587fe0fc209fc3ff08fd010e0ee8042826709942a1409d874e1222047c1ab036d013e15a82b7011e013c15e83a706ca04cc09f824702860a7c0a483d6809f05d415a808f013a0d3c05b8741026a05141b4822b0882126402785cf05520a1204ec175013a06020bac2b5011e02742c1856d03ea02dc3a08135028a19f415e86b3093216141c78708813b023c15a8437056e0db40ba82bd074e0d9409981cf013905d60e68613056a07342e78175011e1d1c17482a9080e122c2c5826d047204f2136c08b050a06ee08d81ba84730ad4047843707e60d441438239071e0ea436586e90a4609b4236831f07e10a1e14f833f06b10a161b38369071e08ac36586db0981073615a83350b0a14f42b98579050e15b204ec17f05a6050a047c0d1013a023c045865b037b19dc2398089024606f2047c2b5056e15b432d808f0ad2056c0f1856b024610ca09fc2b502ea04fa0c0c6130b9904fe1698576813b0274068c5810c26172a04ec2b5066a02742c282a90116173c0fa81a5027e179c29085df0cba12641a38180813b0ad4068809d02eb0b4c0e6409d880e0a140458753045a1104256849909b214d412982ab03ea1bc41fe8215087605d404e82fa85571d1c1778407050a022c2de837b0d5d073630985c081a30ad42bc85730a7a101c19a856d03ea069415480d10b060b4c2bb8243045a199c1558343039904fe0d281f5027e14820c0c657030104fe0d2808b0bce197424c8657027d10d60478678886706ec331838b011215a4130c31301cd05fe130817e86f7133c294867508e61b2c35e82e7035206ac09280dc85f703ec012428785520342142c2a9050a0a24143855c839b101c235850f08de12b429a82fb0a52084c1bd843a81870734061443181da1cd209ec6770111044e0e481130279103e05d80c5060e0c44021c0430842003a1fac30f08590d961d381cf06c90fc61548128857b0e9c0e786c482b30e0415e404b8096056215ac2b700b9037e1d08232808302ec06f859900f201041f782b50085026604c8504870713bc141432387560f5a0efc323082e105437581de8647152c2c541df8b1608dc21a415b82b6138c18d875480bb01742b881df0be5097623284c883bf184c2dd40e788321b3a02ec0e700ba15f4316863303be07d42e341df880e187430085570cf61dbc25584ad06461a6c337843b0d960fc41c18273098a12fc3af81df023a04843ac800083bf12fc12e811f024a1d6406e405d81ce01740ca80e700ba12740ef81f50b9d0ede09a816b805e053202ec57f00ba161202dc65b00b6197a073c0e70afa18b407f816b02ae0dc62cd8357810609d632d85c6843702840aa40e781ce15fc0cac6130b91039e0ca86770112086c0fa827503c2039c2c54275832a03fc33b80890832022c23d83f509d61a6210dc19503bf03fc0458215036e12ac1f18274832b06540fa856c832b065410d81e303be15a41ab856e8437065410d856f06ae15a435883af086a0c6c2714357871619e21a6c31b061a0e9210dc551032b15ac1a68569043607842b7853d0ae615e40ca856c843715ac10d856f021a1b1c2c0434d8cba15b210dc21b01ce15a210dc41902b7056c218842f061a0e7c1d241d986360edc219419f89561a6c37041738356165209fc3e1081e0602095c21f04361804260857280df16fc095876280b700642a1806f00b504662df80a5064e1dac255410386ae04fa02dc213042a19f402d81730231034620381a50dfa07d40ec81030956148c32f865b01a21b2c1f8801901020bbc17d80dd069a043c26184a1009d040e0d281f50cd21a6c0cf8371009d03460fa821502060344397869707f903de0fa8155014a0c9407b42ed823a114207bc0f904e2117c25584b10d3613bc343843f01ee103c0bc82ec87470d441d18366832b104413a84ab0cb616fc04081948b2b02040db41958956196c32f8213012204740c8818f0cc9039e19280e6827f))) (q (q (ReplayFast.packedGroup 6 0x1e432982f70a5502c605880fb01da01740618089017207a40d680b70c761814310855b0b6610340b18499094a03240a881c8816f017406082cf03d202da061c05d01720174060841f018902de02e86010aae099421b82d3016e185431880a102c6090432d849f00fa021c26f805b03b20b2c27280c2818b03cc30286210ab603142ad86210c0a03ec07681f10193197c08e80c881e703cc167805d0c3a155c30080c582c6196c334807d010e0312079c05d03ce10a422482cf034a03cc340862e81e70cbc22983c9078a1aa429381a10752157a069c40d093219a4252866f0956057a064c65f02421d6a062c4ab00b6084c0c7843081870b7415340b1816202240618145016a1722061c2cf00ba125c2e340b1883e017405c80b1018316c416785b28173171c16785c88163017413281a5016218b430286210ab60b4430b8243014202b40f381f103e610a40eb831f0c7209040db82cd00fa021c27084b30432016c0c884588163196c03e8087059e02c405ac0a1015902c602e81e703e207cc214844908a60c7c19783bb0c3a155c30083c9078a0f1c35485270c62014c0d0855f08b20b4c1d484550c2a18bc1a483810a0102b610a866b0265027e0928216810b0cc405c403d80a207140cd803c80c3032403080c4807302840c5401f807204bc00f405d80ba013c069405f80a20744233405d80ba02c404280f300be065417a84930429026e061821480bb013c04d864b056e0b4c0ad809f074e073c02e409f8c2606f42e5409b85a602c405b814f04de021407982fd055202b409e81810cb209242de85c109aa027c04d8679036e090422e848703521d5c01880b50181056e1d683f4827b0aa40508248816302c4309858a8163013c058864b02ce04f418d830d02b6068a09ec0b101ce04f20d1c6130dd1059e18986bf04c2050c1cf816703fe04141968453041a0f24353417f834a069c2dc416786261afc1308143073e07fc196868d0d4d056e1e2839b097a112207bc40305f50386070820c8163053c07b80b1016f02dc1e3870f0e3e075c1bf864f024f0fb40a081d100b2083207bc0f705a602c207bc0b104de184c2c585c10b9a0904045854708e619d433b811b0346022420f8127063e0cb42c684d90cae110437d822b0b9602941b583a901ed049e20f844708960f240e881c5024d05663398426824f049c183866c824f111c1e280f706221a1202fc04f00be034a060c0f3010a030202fc13d009e079c02f864b08960c7c132808b024e1b6405082a9071a059c1c4815902b5059e027864b08960c7c132808b0db20284154842f03c2056e15d858a82b308dc073412780be049c30980f30b92162c130813c824f022c1548265009e079c02f864b08960c7c3a280a1071a1724229812682ab13ac19c405f80be053e30985ce828b17840f485c882870eb418d86be824f0f1409386e881ef09ac07b4127875a0c3c35f40f7801e0a1a06cc413083e179202fc04f00be034e30985d0815b094c36a80ac81871b5c256405f8cee017c058c613093a172204cc19907ad017e044841f03ce02640bb81f10a8e022c2248453078a0f1c37485cd05a617040ac85cb0752017a04cc089083e079c2258449063e0f1c137809901a6036404582a90e890266044841f03ce013c30985c30a8a026202fc44b065e017c0cc855e8133151c103805300bf112c224832f05e101762d4836680b711542a9811d0369010e2da804d0086144a027c04f05a2056c169804f809e030c02f805b0486026402e80b1011206ec21b81270b9205540508727029e0c642ce40b184860adc20c81bb0e4e055c17486f904ca050c10a84ab096213bc34c86390b92090417d4099809e030c02f805b00ba0514044841104ca050c0d380f7017e059c07f867b095612bc33484a30d360f4423c850703961ccc100843d00620b7c11c80b1077e04dc04c41678c6e172424286610b65051615b815701ef03dc0508221029e167207bc5c901ee162a0a1c5c10442185a02ec2cf009f030c02f84370486099402e804f06ca0e9c15e801d039e05140a1874102fd053e07980830315013e132804f00ba016c31783570b36098404481a70b8e179c24c84a50cc61b8c08d8123029e16c40ce83af02cd06ee1e586f30582088c20b8726833f0b04376415587da105420b817f0465049e3a7871681ef0c940418271033e06da061c05f00b607bc0fa808901861064132804f0b8e055c393858b0dfe020c0dd83a2818707d406180bf03c2077a061c1f5083211342e581230ea2162a03cc3990726131203bc4210aa900f601e80c30ae9017e02d805f050a017c03b82cf0c6501de21b83b3009d017e093805b02aa0cac02f808903de10dc1318359060603da02fc43704c60d6414b830301fe090c15b840706ba07d40fc81f70b8216f42a2832505fe1a442c582e903a6017c2e6834f02060de428c83c3056606c404a80bb00f2094403b405f880e03fc192869105d60bdc120822f077a017c21c4297886e098c1ac80f78c0a03dc2e4425187f2108c111405f8a7614d429c84b30cde13bc18081c100bd08be25f86a3096a00cc14b833b09e613b422e84b9006208bc1284347826219fa195c2cf02a90bee050866908da0bea0adc26500b9049e02d812702b60a1631d85cf03ea0886132821a82b70b3c0ad421f8106) (ReplayFast.packedGroup 6 0x47c1564005800200f400e802b05a2090c0ce801302fe022402185630c7618fc30c80ff036a046c0028643008f075c32a8074808710340f4849701da03ec07f81630cb61264334808700fa129425581b50392084c0b88560803b0b3c01e4013802600f416786f905a2107c00e858b0b9e172404182f900e217ac04d401d84861be4132865b0106028405680ab03ce10a427081d7003900ae0ce8131068e0eac033835307ae0964032804700561ab200fc1dd025e00fc0a98003046a0c5c00f83f7019601240284013807a0004026804b03ba06740098041825e00fc07280d5004e0e8400440138002077401e82cf00820134025807700260b44021851880ef07740d882aa808703fc00080430236197a021c19d0486077402680d50476010c16183f305661c3c273828d000a144a021c1dd01aa0674121804d02ba0c2c08984e7051a028400280ad0086079c0eb4041833a04c434783ab04b1004e16781dd002600fc013812f033a035406f80e4804f0c2c14c401383ba01340138013062e06c4020404b812e01ec04a865b0a31009e0ee804d004e004c0d88113008100f603b807b00ba18cc30085570c3a00040ae85c7051e02841c5808700fa06942cd803d011210340f481630932127c25284df0cbe07240e5811100f203b4025850480f307a402a403d80ba01340ee809d01d603fc3168079039a08241058515000604bc01e409d80ba028404e80ac80f3107c03c844a813b0774026841f03ce10a40ea8515007e01e404e80e304890276172829880f3013420f81dd03aa1454097803f02a6114c19786a9007e04bc0cd8471003e15d413e853280ef017413a407181060be436b815480ab069c2068215095612b4251866f0392072c33c86630d76109c088838500e20b6c04380dc80970b8416f82c8800b02842018241070200141f28475026a05ac057401583d21c2c3388270800f0c7c1664005814211b407b82cd063e10a2000c001000a001c00a805d043e171c04180390ea6172a01cc337082610dc1d3804b04aa0452003c05d0b3616242c580070cc2167a00ec31f07b60b32003c3a70096067c0b64001800a017403b80ff000218cc2e785a304ca020c01c80a101ea1b5405b4001800a01dc0008007002b087c2d34007800a01dc00082f9086e01542de85450b86020c36b84ad000e0074180400181fe00142c885410b2e16242c581a5000200540c880a880ef017403b821f017101de2cd82cf0b3901d61e381d70e1e049c1bf403787da042a00bc40109c2137425084ff03860f9c1bb4007800e005a014c4bf08161d92010c55300e900761cc83930322063c0b0832101fe06d43af83e3097e0bac348401781fe005c07f8191031e007407f826507c60fa421385230a5e11b425982150c1613c4103401d84ca06dc0da808700fa04742ee875b0a360c9c230801d00ee109a00ec5230a5e14b4236845d09de0b34057833b049600da003c1a7081a109c26b85230a5e06440c784a30966033c33c866308d2021c03e82ec800b017401480050b62169c0dc808903d20b3c01085b2800b01740148425017e00142e381830372022402586cc800b00a403c83190372022402581e9000e03fc2098319085a06e41688143073e07fc15880850142058c1088039093e063403d847d094e02bc11d802f0009001e33082cf0c6d00160028007003a06cc0a6874303120ccc10686c080f3017401480790cc218ba03cc05d08261c9c0a183a7061a149c1d183c502920f4a025c4130e4d00a602e80b101fe00a42e385cf0b4e012c10a84ad095e19bc23c824d0b96074c03c4077881601da03cc24d0b96070413285c30a8a16f416885c1048600c438c85cd048209b403b838f0732031c25f851900da016a03bc1c1084e10ac1f182f700ed012e2e7805d0b8e169c0f3804b0b960e5c09182d10b82090c0eb85cd0bb213dc294824c809701742e381d30095005e29584d7002e0bdc17583e3081201de25f807580ee06da025c1e70b9e099402e85c70b4e170c2a285bd01fe0cd416885c104861c642e6824104da012c1808017095612b4258846d0cde13bc0e08075063e0e6c22583ed080a107426b8223091901d613282c7059a05bc03a805b097d012e2e785a70b8615142de854700ba171c0c8818f0096022439c817f03da116c22c8079084e14bc22e81b7006201de03e805a8097079c21b81c7083e081c224844b019a091405e82670d26076c1a98184805302c407f80b5005202c407f80a104ca01742d8804b01561382025c1e90112107c0f382d1085211242d6831f078e0b3412085b4805302c402a802100ba18cc0f381e90112036401486610c7d00a60e98029035e031c1a98693013900a628f82b3012a06c405d85d700ee076c0258028816f07a406c81e705a210a42248619063e0f1c16682410c8502ae0d282650966117425082190cbe02bc0e1818d02360eda02ac0ff002a02d2010c0ff01690056050840303e607c407f8429063e008400a83010e0e12ac258846d09de0b341418055043a032200ac1a503e207cc20180a1002a03fc0c6865f0236058421383e10592138422e84a1015e0edc0e1401581fe148c297852d08da12cc22e84ef059a0c0405580af05060cec0c8801504960f02000c0ff060212b4337865f0cb6070408e812100fa115400087650816)) (q (ReplayFast.packedGroup 6 0x482011c04f0b0e0b44121808b0aee0be407c856d002a022420f802308960c7c0c3833907c213a423680f280730fec2be40238ae206940f385730cba15f401c82d1018616142bb801504e20be41208089095612b436b8119015619a404680530045017e038804f01ea0e9c39f810d00be07941e2834c825b190402785f6825304b4090412782620482080c3ff048211b427d850302e903f61e483d502fa112201ac29b04ba00d2075c4bb09fe03aa078c0f1020203f2075c127006a118c2474041878a01041cd40cb81d6032a074c353035e0fe2020c44901d2010206fc409081603ea05cc0df0171049e1b9837502f204ea090c56b0b56013c00085b6822f0f9c1ef81ca822b0b8c020407b848601ea058c2b30161041e08380f78322063c07b410f821e045203cc56f0ad201e415a4017872e048c00b411584ca1c12073c0e7098e10b418c80710bf9039e1cf81150c1a16dc07381150e7e00ac32040e781ce045618683dc82270be4292868281c3112c07080b88197032c0284111816e0164020410b833a0f5a05ac0d9088a02d41ea4109818e090a07ac41901ea031608d80d6805303140144025818a0092037c0c500dd041e06281ea820b03142a44103818a0b62039c0c500e503f6062846881f7031425f40f7818a116206ec0c501b9008e062802281eb105c20a835d0c4a0fb41b3403d881a00f2041c039010503ce1ff812881df0cd418e40a7866a029a076c335021102e61a080b881d7041405c40e5860e02e2071c33f0171037e15280b881b70a8405c40d9865e02e206ac32d0171033e14f80b88197041c05c40c9850209ea033c3ed00ce016402840c785a602e2062c5790bde013c000862881870b3c05c40c1852a0bdc19e40838e7e0c5418482c10dde176a032c0830cb61742031c06300ca05a408b814c813f077423880ab076901fe03f809e817315fc05c85f4817700b422440b9809e000431e40b7805a111a034c02d00bf112422383d300d203a4055817d0419000e001805e8133000c04c40b580060662059c003045102c600182268157000c0e840a98006065a028c00300a102760278001095100de14580368137040c01b40958e1e00da047c1d7006d016602c803681171c6401b407b86aa00da03ac721006d019e0a0803680970dfc01b404986f200da016c3c7006d00361b6833280170db40164003801a000c00580490a2e013c2b34049801a000c0058517000214fa023c2f30d7500de2fc804f006e1912020c335048900f60e58689084d00de00085828067027c3af402f80fa023a00dc01b04fe08f2015c6c70111005e0da86df07ce0d82003c5710b76001c2f682d1008d001e2dd85710a9a17bc2f48247048600f42fd80410bee01242fa82d5005616ac04a85fd0e3217e412080170ba600bc0f381fb03fa0284132865f0192046c01980a508ea00dc2368007089500be20680a1034a0994099865b0932127c041807d010e129426f805b03960b343898483064e02ca00bc7190bf2090405082650a9a17bc2f4865b00fa021c00b813301ee127c29184df00b60b2c1f0804a802f107c2f4854d0142196c043807d0e3217e4120826503ce019c224844b07760c7c16684e1002e117409b865f00b600cc228811b03ce02842a7854d0bde180c2fe841f0e32112422585f907760c7c12082cd09c2005c22e8135027202bc22c802f019a06640a6406783ce02840d282650a9a17bc2f480ef01fa197c064811b040605dc05285fd038600dc38c849f089617e426f831f0ed9012616780478c2617ca020c049007a17ec2b885bb0142091c12181a504ca153c2a685ef0bd2022c041807d010e17cc2c782cf0bea019c2fe86610082174c20680750932127c252847d09be06d408f845500661cdc0e580470bf209041668713064e1412019c03301fa02ba03ac0a1034a09942a685ef0bd2058c0e181e703ae17e41208381026e089426840678ae2022c2f982cf0bea020c2c785bb034a01ec2e98681008100f62b885bb013600f42fb865b0106019c2c781570c1a174c36385aa807b15c401e85fd0b76026c2f982cf0bea0c940508247048609940dd85f904820b34270845d09420efc2e98419037201d4393403d8b76069430985f3007217dc340803d0b5501d60338074808316ac35580408137184c2b8407581ea163a024c65b0b75010602681dd009201d40208516812f0d4c33f409585a202840d28265080e15342f785e90bda090c04a85f9069e0de41be83bb026a10e434b81c2812b099410d8203040a028419281a5080e090416684e109b6128429b80c9038610e41b7822480f71b242dd4079809a15aa03bc309079901d60268049012e145a038c04f0c6a01742c340678116020c2f983190b1d015612f82690771012e0e087648093025403b404383fa036c0994021851214241ad401383e61cc2002c02102421d7a000c0050002004c01ec193082610dc1d7819d0d7e09541e98315078a07fa009c05d0826004c1b8401d8caa0b92009c1e303560a442174005803a004c0bf8089007a00040ae819d05a200ac12180050b7a15142e185cf0b92172c39c85c101fe19e402a807b0106021c0f3858b03ae1734120838100860fbc20e841b0dd205941d8868b0585010e1a280ff04ca112c224831f07761a441b982f709fa19bc266846b05ce) (ReplayFast.packedGroup 6 0x1000e013c00185a500ca161a001c00100160034003804f01ce191c2c380ff00e218442b28003095619a401785d10cbe196c04382d10c360024050810f089d000e0068007009e00042c3867b03ce03fc10c800b025a18442b2807103a6174400981e9011200140a2800302060fb40ea80b2800b001407b400b801a001c000804f01ce001c02785d1000e013c2c380a10c8e161c07f86110aca02b432d807d001612b423b8219015e015c0f981f1034a1a04012400b8cde00cc005400d800e00040618070801704142ac80de801312b425784b10cde11e4277802f0ece070401880c100b603ea001c129012d0006010800100061caa000c0030002090c004802d011e0124025865500cd00260008089034e0994003800b0042004415b8003006e14f42bb85730b0a15b420681e9002a090413681190012160400680d3026606fc0518139001e0e4c1cc806f0c0e01ca007c40d02b200f422b80f0801b0434093814100a6052403180a68013090420681a704ca0d143318679024a047c049834b055e1432000c41f0016000c01080070022090c00080370aee16142b68009011e01a402c80b70222022c04d80ab022a02f402a82b502060182004c0bf083e071c00785810702005c03c8103009a003400c801f007e009c0044019809a071c06d80b10b25003e0e985730a7a02fc20f82b70cb6197c08d8019057e03a404e806d01260474029810d013d00060038001000615dc01080070ad203e400585850ae614f4011858100520a4c01c807f0225002e21b800b0112051c0078083006e15b43308580801f000c39580208017008400384370016020c00880010b0201dc35f86c7025d002e00381c7001600042be400b829a001c00184130042002c0978143027a1afc09d827701de0074053400b80ba017c33080d080070084003843705a2000c0e3800f002200042be84350ad20d3404680d68007000c14e82a3000e02240bd80ab0015003e00382d1008e10340108003053a0a8c13281a704ae004400782d7083a002c0f3814d002a000429e85730afa010c179865b0552148c296850f0cd2128c2778343041e045c0a78095026e03ca005c6b90892112c00783c906620142001c03b000e00ac001808900360b440108047081a000436e853d0ae615f402883d9019a19e42978091010212cc02d8106800700ec00d82d1000e107c05580030d72112c198800f00160f5c1d4807a8017006c20f80ab0176000c225800b000e1ae4198800f05a200ac01d8021000200d40a5825a806b011c1158231006a0e5c068403b8036001c0858135026200ec20f80ab0006112c198800e807702240d3802b021604c40298135071e0b44132801b000e011c068800f081a0b5c20e865101fa148c02884a30652033419886630cf2112c08f838b000214f40f3857d01e6072a015c13d000e1bd4168802b0d7e00040a6857d069a0694307402b874e01ea00dc2d10042001c0228011007601040688085014a02641d6800f034201d4005825b003601ac07680f503c200aa04cc04501310296054812f07ad0216168803b000e01140108085015201d41eb800b071e096c115800100690216168804100f7034434081a50299011e2c2805d0c65010602280410131010e2c280470af9010601d800700420044168838f07520e9c007841d04ca00dc2c2857d006a0bcc115842b04b6148c11f800b08da163418f80b6806f000400340358b0a15f417982a909a60ae2010c0c7000e00042bb8035000e000401080c30af900d60038001021200dc0474021856e001c0008021006a03440a68041014a19742b48043016a111c225807b0792083407083cf019e0d9c0ff83f3010902d606a80e301b20e941d4809880f7111c22583c90156032c05c4043819203941d2404182360adc32f814c806b0adc20f80c5083601040684021868a0e04010836309ea040420f80d6804300040928021006a104c2c24035870208b41a282410242040403d8273096e1b9401a824e8043000429e8173023e04941c0822d068a0aa41208265086e0374202841f0112069c1f5846b016a12ec27c84ff01d6126402186e506be04fc1b983910272008206ec11f024604941c08345056e0484080807b05de132c1c8812b01b901061f6841d06d20d9c13e83a4802309a420d8040801f0044007414f835a120430f414d8b76171c02e856c81a3034431740238b0a008c2b4400f801e002404ec09d0a3904861548345045a040424a40db81b6048202fc15d00bd042e085812080c7018c090409f813e048202ac15d00a9025e04b812082930c8c090401f803e04820a3c193024105161a3812082871ac40904141860a0482026c04d024102a60548120827b1b0c090403f807e048209dc1e3024104d61d0812082630ec4090412f875e0482086c19d0241040e0ee812081eb105c34f40f381021c8a06dc56f009a147205ac50d058d0236306873f0e3a048203dc34506be040427a4037805a01ec05b839b07da10741d28037028e1bda03dc443016a0354034827901b601ec1d2407f872e04841c7810a80530be407c849b067a0e541c884eb0cde1b5c081807f005100e618f804f0b0e03e4132856d002a10a40448271015a107c25582c5088e02dc27d83bb068a0e041b940238ae2008c01c40538756))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1724098 : (runProg 5 (evenMask 217) (s1724098,get4 s1724098 0) p1724098).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h43 h56 h58 h64 h84 h90 h107 h120 h122 h123 h124 h128 h154
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u154 := negOk (f:=f) (i:=154) (fun eq => h154 ((endpointIff z 25 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u124 (R u120 (R u84 Z2691 84) 120) 124)
  have u57 := Z2912
  have u121 := Z2913
  have u108 := (R (R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124) u128 128)
  have u92 := (R (R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u91 := (R u124 (R u92 (R u84 Z1429 84) 92) 124)
  have u96 := (R u124 (R u92 (R u84 Z1438 84) 92) 124)
  have u76 := (R u124 (R u92 (R u84 Z1440 84) 92) 124)
  have u44 := (R u108 Z2223 108)
  have good : Claims4 f s1724098 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1569,(R u57 Z3014 57),Z4085⟩,⟨(R u26 Z450 26),(R u101 Z1939 101),Z3443,(R u26 Z450 26)⟩,⟨Z778,Z2351,Z3791,Z778⟩,⟨(R u71 Z1167 71),Z2650,(R Z3954 u76 76),(R u71 Z1167 71)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u37 (R u1 Z1678 1) 37),(R u121 Z3149 121),Z4118⟩,⟨(R u43 Z503 43),(R u120 Z2054 120),Z3579,(R u43 Z503 43)⟩,⟨(R u26 Z881 26),(R u43 Z2383 43),Z3868,(R u26 Z881 26)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R u120 Z2783 120),Z3975,(R u120 (R u84 Z1227 84) 120)⟩⟩,⟨⟨Z293,(R u43 Z1773 43),(R Z3236 u64 64),Z4157⟩,⟨(R Z675 u30 30),(R u108 Z2154 108),Z3666,(R Z675 u30 30)⟩,⟨(R u84 Z950 84),(R Z2485 u128 128),Z3897,(R u84 Z950 84)⟩,⟨(R Z1364 u28 28),(R Z2830 u56 56),(R Z4038 u91 91),(R Z1364 u28 28)⟩⟩,⟨⟨(R u71 Z362 71),(R u101 Z1892 101),Z3351,(R u71 Z362 71)⟩,⟨(R u71 Z739 71),(R u37 Z2294 37),Z3724,(R u71 Z739 71)⟩,⟨Z1089,(R Z2563 u58 58),Z3930,Z1089⟩,⟨Z1536,(R u57 Z2924 57),Z4058,Z1536⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1594,(R u57 Z3110 57),Z4091⟩,⟨Z455,(R u37 (R u7 Z1974 7) 37),Z3469,Z455⟩,⟨(R (R Z807 u76 76) u96 96),Z2361,Z3824,(R (R Z807 u76 76) u96 96)⟩,⟨(R u71 Z1174 71),(R u101 Z2729 101),Z3961,(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u101 (R u65 Z1704 65) 101),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4130⟩,⟨Z548,(R u57 (R u43 Z2067 43) 57),Z3613,Z548⟩,⟨(R u84 Z891 84),Z2392,Z3876,(R u84 Z891 84)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R u120 Z2791 120),Z4001,(R u57 (R u26 Z1244 26) 57)⟩⟩,⟨⟨(R u71 Z327 71),Z1819,(R (R Z3259 u123 123) u128 128),(R u71 Z327 71)⟩,⟨Z703,(R (R u43 Z2193 43) u44 44),Z3696,Z703⟩,⟨(R u92 (R u84 Z1007 84) 92),(R u57 Z2497 57),Z3907,(R u92 (R u84 Z1007 84) 92)⟩,⟨(R Z1469 u30 30),(R u120 Z2841 120),(R Z4043 u91 91),(R Z1469 u30 30)⟩⟩,⟨⟨(R u71 Z370 71),(R u101 Z1901 101),Z3384,(R u71 Z370 71)⟩,⟨(R u71 Z751 71),Z2329,Z3758,(R u71 Z751 71)⟩,⟨Z1125,(R (R Z2591 u116 116) u122 122),(R Z3939 u76 76),Z1125⟩,⟨Z1554,(R u57 Z2928 57),(R Z4065 u96 96),Z1554⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1627 u28 28) u30 30),(R u57 Z3118 57),Z4101⟩,⟨(R u26 Z460 26),(R u101 (R u71 Z2000 71) 101),Z3506,(R u26 Z460 26)⟩,⟨(R u1 Z817 1),Z2370,Z3835,(R u1 Z817 1)⟩,⟨Z1196,Z2758,Z3966,Z1196⟩⟩,⟨⟨Z156,Z1750,(R (R Z3207 u122 122) u128 128),Z4135⟩,⟨(R (R Z572 u28 28) u44 44),(R u121 Z2096 121),Z3618,(R (R Z572 u28 28) u44 44)⟩,⟨(R u84 Z903 84),Z2424,Z3880,(R u84 Z903 84)⟩,⟨(R u121 Z1280 121),(R u120 Z2795 120),Z4008,(R u121 Z1280 121)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z1840 u44 44),Z3319,(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z710 7),(R u124 (R u108 Z2263 108) 124),Z3712,(R u7 Z710 7)⟩,⟨Z1025,(R u121 Z2519 121),Z3914,Z1025⟩,⟨Z1494,(R (R u120 (R Z2906 u116 116) 120) u128 128),(R Z4049 u91 91),Z1494⟩⟩,⟨⟨(R u1 Z392 1),(R u37 Z1910 37),Z3390,(R u1 Z392 1)⟩,⟨Z768,Z2339,Z3763,Z768⟩,⟨(R u7 Z1132 7),Z2607,(R (R Z3945 u76 76) u96 96),(R u7 Z1132 7)⟩,⟨Z1558,(R u121 Z2941 121),(R Z4069 u96 96),Z1558⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u121 Z3138 121),Z4112⟩,⟨Z496,(R Z2034 u56 56),Z3574,Z496⟩,⟨Z859,Z2374,Z3841,Z859⟩,⟨(R u120 (R u84 Z1215 84) 120),Z2773,Z3970,(R u120 (R u84 Z1215 84) 120)⟩⟩,⟨⟨(R u84 Z179 84),Z1760,(R Z3232 u64 64),Z4148⟩,⟨Z629,(R (R Z2138 u44 44) u58 58),Z3654,Z629⟩,⟨Z935,(R (R Z2458 u44 44) u64 64),Z3885,Z935⟩,⟨(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2804,(R Z4034 u91 91),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u7 Z341 7),(R u108 Z1855 108),Z3327,(R u7 Z341 7)⟩,⟨(R u7 Z722 7),(R u37 Z2278 37),Z3718,(R u7 Z722 7)⟩,⟨(R Z1072 u69 69),(R u121 Z2532 121),Z3922,(R Z1072 u69 69)⟩,⟨Z1498,(R u57 Z2919 57),Z4053,Z1498⟩⟩,⟨⟨Z436,(R u101 Z1934 101),Z3434,Z436⟩,⟨Z774,Z2345,Z3780,Z774⟩,⟨(R u7 Z1148 7),(R (R Z2641 u116 116) u123 123),(R Z3949 u76 76),(R u7 Z1148 7)⟩,⟨Z1563,(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z4074 u96 96),Z1563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1571,(R u57 (R u43 Z3015 43) 57),Z4086⟩,⟨(R u26 Z452 26),(R u37 (R u7 Z1962 7) 37),Z3445,(R u26 Z452 26)⟩,⟨Z780,Z2353,Z3816,Z780⟩,⟨(R u71 Z1169 71),(R u37 Z2703 37),(R Z3955 u76 76),(R u71 Z1169 71)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u101 (R u65 Z1692 65) 101),(R u121 Z3150 121),Z4120⟩,⟨(R u43 Z509 43),(R u120 Z2056 120),Z3589,(R u43 Z509 43)⟩,⟨(R u26 Z882 26),Z2385,Z3873,(R u26 Z882 26)⟩,⟨Z1235,Z2784,Z3978,Z1235⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z1813 u107 107),Z3253,Z4160⟩,⟨Z699,(R Z2168 u122 122),Z3668,Z699⟩,⟨(R Z969 u91 91),Z2488,Z3898,(R Z969 u91 91)⟩,⟨(R Z1365 u28 28),(R u120 Z2833 120),(R Z4039 u91 91),(R Z1365 u28 28)⟩⟩,⟨⟨(R u71 Z364 71),(R u101 Z1895 101),Z3357,(R u71 Z364 71)⟩,⟨(R u71 Z740 71),(R u101 Z2304 101),Z3746,(R u71 Z740 71)⟩,⟨Z1121,(R Z2565 u58 58),Z3936,Z1121⟩,⟨Z1546,(R u57 Z2925 57),Z4059,Z1546⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1595,(R u57 Z3111 57),Z4092⟩,⟨(R u26 Z456 26),(R u101 (R u71 Z1988 71) 101),Z3488,(R u26 Z456 26)⟩,⟨(R (R Z809 u76 76) u96 96),Z2362,Z3825,(R (R Z809 u76 76) u96 96)⟩,⟨(R u71 Z1175 71),(R u101 Z2742 101),(R Z3963 u91 91),(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1712,(R (R (R Z3184 u30 30) u58 58) u64 64),Z4131⟩,⟨(R (R Z569 u28 28) u44 44),(R u57 Z2070 57),Z3614,(R (R Z569 u28 28) u44 44)⟩,⟨(R u84 Z894 84),Z2406,Z3877,(R u84 Z894 84)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R u120 Z2792 120),(R Z4002 u96 96),(R u57 (R u26 Z1245 26) 57)⟩⟩,⟨⟨(R u71 Z330 71),Z1825,(R (R Z3260 u123 123) u128 128),(R u71 Z330 71)⟩,⟨Z704,(R (R u43 Z2194 43) u44 44),Z3707,Z704⟩,⟨(R u92 (R u84 Z1013 84) 92),(R u57 Z2499 57),Z3908,(R u92 (R u84 Z1013 84) 92)⟩,⟨(R Z1470 u30 30),Z2843,(R Z4044 u91 91),(R Z1470 u30 30)⟩⟩,⟨⟨Z386,(R u101 (R Z1904 u69 69) 101),Z3385,Z386⟩,⟨Z758,Z2332,Z3759,Z758⟩,⟨Z1126,(R (R Z2593 u116 116) u122 122),(R Z3941 u76 76),Z1126⟩,⟨Z1555,(R (R u57 Z2929 57) u58 58),(R Z4066 u96 96),Z1555⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u121 Z3132 121),Z4102⟩,⟨Z462,Z2011,Z3545,Z462⟩,⟨(R u1 Z823 1),Z2371,Z3837,(R u1 Z823 1)⟩,⟨(R (R Z1205 u20 20) u56 56),Z2762,Z3967,(R (R Z1205 u20 20) u56 56)⟩⟩,⟨⟨Z159,Z1755,(R Z3209 u122 122),Z4138⟩,⟨(R Z621 u5 5),(R u121 Z2100 121),Z3619,(R Z621 u5 5)⟩,⟨(R u84 Z906 84),(R Z2430 u107 107),Z3881,(R u84 Z906 84)⟩,⟨(R (R Z1282 u90 90) u91 91),Z2796,Z4010,(R (R Z1282 u90 90) u91 91)⟩⟩,⟨⟨Z334,(R Z1842 u44 44),Z3321,Z334⟩,⟨(R u7 Z713 7),(R u124 (R u108 Z2266 108) 124),Z3713,(R u7 Z713 7)⟩,⟨Z1051,(R u121 Z2523 121),Z3916,Z1051⟩,⟨Z1495,(R (R u120 (R Z2907 u116 116) 120) u128 128),(R Z4050 u96 96),Z1495⟩⟩,⟨⟨(R u1 Z398 1),(R u37 Z1913 37),Z3412,(R u1 Z398 1)⟩,⟨Z770,Z2341,Z3764,Z770⟩,⟨(R u7 Z1135 7),Z2615,(R Z3946 u76 76),(R u7 Z1135 7)⟩,⟨Z1559,(R u121 Z2942 121),(R Z4070 u96 96),Z1559⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u37 (R u1 Z1666 1) 37),(R u121 Z3142 121),Z4113⟩,⟨(R u43 Z497 43),(R Z2035 u56 56),Z3575,(R u43 Z497 43)⟩,⟨Z864,Z2375,Z3854,Z864⟩,⟨(R u84 Z1220 84),(R Z2776 u56 56),Z3971,(R u84 Z1220 84)⟩⟩,⟨⟨(R u84 Z186 84),Z1761,(R Z3233 u64 64),Z4151⟩,⟨Z631,(R (R Z2140 u44 44) u58 58),Z3656,Z631⟩,⟨(R Z938 u20 20),(R (R Z2460 u44 44) u64 64),Z3886,(R Z938 u20 20)⟩,⟨(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2806,(R (R Z4035 u91 91) u96 96),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R u7 Z342 7),(R Z1867 u116 116),Z3328,(R u7 Z342 7)⟩,⟨(R u7 Z723 7),(R u37 Z2285 37),Z3719,(R u7 Z723 7)⟩,⟨(R Z1075 u69 69),Z2537,Z3925,(R Z1075 u69 69)⟩,⟨Z1499,(R u57 Z2920 57),Z4054,Z1499⟩⟩,⟨⟨Z440,(R u101 Z1936 101),Z3436,Z440⟩,⟨Z775,Z2346,Z3784,Z775⟩,⟨(R u7 Z1149 7),(R (R Z2642 u116 116) u123 123),(R Z3950 u76 76),(R u7 Z1149 7)⟩,⟨Z1564,(R u57 (R u43 Z3011 43) 57),(R Z4077 u96 96),Z1564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1572,Z3105,Z4089⟩,⟨Z453,(R u37 (R u7 Z1971 7) 37),Z3449,Z453⟩,⟨Z788,Z2358,Z3820,Z788⟩,⟨(R u71 Z1171 71),(R u37 Z2710 37),(R Z3958 u76 76),(R u71 Z1171 71)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u101 (R u65 Z1698 65) 101),Z3158,Z4121⟩,⟨(R u43 Z512 43),(R u120 Z2057 120),Z3591,(R u43 Z512 43)⟩,⟨(R u26 Z884 26),(R u43 Z2388 43),Z3874,(R u26 Z884 26)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z2788,Z3979,(R u57 (R u26 Z1239 26) 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z1817 u107 107),Z3257,Z4161⟩,⟨Z701,(R u43 Z2188 43),Z3670,Z701⟩,⟨(R u92 (R u84 Z998 84) 92),(R u57 Z2490 57),(R Z3905 u91 91),(R u92 (R u84 Z998 84) 92)⟩,⟨(R Z1366 u28 28),(R u120 Z2834 120),(R Z4040 u91 91),(R Z1366 u28 28)⟩⟩,⟨⟨(R u71 Z367 71),(R u101 Z1896 101),Z3359,(R u71 Z367 71)⟩,⟨(R u71 Z745 71),(R u101 Z2310 101),Z3753,(R u71 Z745 71)⟩,⟨Z1123,(R (R Z2588 u116 116) u122 122),Z3937,Z1123⟩,⟨(R (R Z1547 u90 90) u96 96),(R u57 Z2926 57),Z4063,(R (R Z1547 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1600 u91 91) u96 96),(R u57 Z3112 57),Z4094⟩,⟨(R u26 Z457 26),(R u101 (R u71 Z1997 71) 101),Z3500,(R u26 Z457 26)⟩,⟨(R (R Z810 u76 76) u96 96),Z2365,Z3830,(R (R Z810 u76 76) u96 96)⟩,⟨Z1182,Z2748,Z3964,Z1182⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1726,(R (R Z3205 u122 122) u128 128),Z4133⟩,⟨(R (R Z570 u28 28) u44 44),(R u57 (R u43 Z2076 43) 57),Z3615,(R (R Z570 u28 28) u44 44)⟩,⟨Z897,Z2411,Z3878,Z897⟩,⟨(R u57 Z1248 57),(R u120 Z2793 120),Z4005,(R u57 Z1248 57)⟩⟩,⟨⟨(R u71 Z331 71),Z1831,(R (R Z3262 u123 123) u128 128),(R u71 Z331 71)⟩,⟨Z705,(R (R u43 Z2195 43) u44 44),Z3708,Z705⟩,⟨(R (R u84 Z1019 84) u116 116),(R u57 Z2503 57),(R Z3909 u96 96),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1487,Z2858,(R Z4045 u91 91),Z1487⟩⟩,⟨⟨Z387,(R u37 Z1906 37),Z3386,Z387⟩,⟨Z764,Z2333,Z3760,Z764⟩,⟨Z1127,Z2594,(R (R Z3943 u76 76) u91 91),Z1127⟩,⟨Z1556,(R u121 Z2939 121),(R Z4067 u96 96),Z1556⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u121 Z3136 121),Z4105⟩,⟨Z473,Z2022,Z3550,Z473⟩,⟨(R u65 Z847 65),Z2372,Z3839,(R u65 Z847 65)⟩,⟨(R u84 Z1209 84),Z2770,Z3968,(R u84 Z1209 84)⟩⟩,⟨⟨(R Z162 u20 20),Z1756,(R (R Z3210 u122 122) u128 128),Z4139⟩,⟨(R Z625 u5 5),(R u121 Z2109 121),Z3635,(R Z625 u5 5)⟩,⟨Z917,Z2435,Z3882,Z917⟩,⟨(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2798,Z4012,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R u7 Z339 7),(R Z1843 u44 44),Z3322,(R u7 Z339 7)⟩,⟨(R u7 Z714 7),(R u108 (R (R Z2271 u76 76) u107 107) 108),Z3715,(R u7 Z714 7)⟩,⟨Z1054,(R u121 Z2525 121),Z3920,Z1054⟩,⟨Z1496,(R (R u120 (R Z2910 u116 116) 120) u128 128),Z4051,Z1496⟩⟩,⟨⟨(R u1 Z402 1),(R u101 Z1932 101),Z3432,(R u1 Z402 1)⟩,⟨Z771,Z2342,Z3775,Z771⟩,⟨(R u7 Z1139 7),Z2618,(R Z3947 u76 76),(R u7 Z1139 7)⟩,⟨Z1560,(R u121 Z2943 121),(R Z4072 u96 96),Z1560⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u37 (R u1 Z1672 1) 37),(R u121 Z3143 121),Z4114⟩,⟨Z499,(R u120 Z2049 120),Z3577,Z499⟩,⟨(R u26 Z869 26),Z2377,Z3861,(R u26 Z869 26)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R u120 Z2780 120),Z3973,(R u120 (R u84 Z1221 84) 120)⟩⟩,⟨⟨Z287,Z1763,(R Z3234 u64 64),Z4152⟩,⟨Z635,(R (R Z2141 u44 44) u58 58),Z3663,Z635⟩,⟨(R Z940 u20 20),(R (R Z2461 u44 44) u64 64),(R Z3895 u76 76),(R Z940 u20 20)⟩,⟨(R Z1362 u28 28),Z2817,(R Z4036 u91 91),(R Z1362 u28 28)⟩⟩,⟨⟨(R u7 Z343 7),(R u37 (R Z1888 u5 5) 37),Z3339,(R u7 Z343 7)⟩,⟨(R u71 Z733 71),(R u37 Z2287 37),Z3721,(R u71 Z733 71)⟩,⟨Z1076,Z2541,Z3926,Z1076⟩,⟨Z1534,(R u57 Z2922 57),Z4055,Z1534⟩⟩,⟨⟨(R u26 Z443 26),(R u101 Z1937 101),Z3437,(R u26 Z443 26)⟩,⟨Z776,Z2348,Z3786,Z776⟩,⟨(R u71 Z1163 71),(R (R Z2644 u116 116) u123 123),(R Z3951 u76 76),(R u71 Z1163 71)⟩,⟨Z1565,(R u57 Z3012 57),(R Z4078 u96 96),Z1565⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1579,(R u57 Z3106 57),Z4090⟩,⟨(R u26 Z454 26),(R u37 (R u7 Z1973 7) 37),Z3458,(R u26 Z454 26)⟩,⟨Z799,Z2359,Z3823,Z799⟩,⟨(R u71 Z1172 71),(R u37 Z2716 37),(R Z3959 u76 76),(R u71 Z1172 71)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u101 (R u65 Z1703 65) 101),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4129⟩,⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z2059,Z3610,(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R Z887 u20 20),(R u43 Z2389 43),Z3875,(R Z887 u20 20)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R u120 Z2790 120),(R Z4000 u91 91),(R u57 (R u26 Z1242 26) 57)⟩⟩,⟨⟨(R u71 Z321 71),Z1818,(R (R Z3258 u123 123) u128 128),Z4167⟩,⟨Z702,(R (R u43 Z2191 43) u44 44),Z3689,Z702⟩,⟨(R u92 (R u84 Z1001 84) 92),(R u57 Z2493 57),(R Z3906 u91 91),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z1447,(R u120 Z2837 120),(R Z4041 u91 91),Z1447⟩⟩,⟨⟨(R u71 Z368 71),(R u101 Z1898 101),Z3382,(R u71 Z368 71)⟩,⟨(R u71 Z746 71),Z2325,Z3756,(R u71 Z746 71)⟩,⟨Z1124,(R (R Z2589 u116 116) u122 122),Z3938,Z1124⟩,⟨Z1553,(R u57 Z2927 57),Z4064,Z1553⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1604 u91 91) u96 96),(R u57 Z3116 57),Z4100⟩,⟨(R u26 Z459 26),(R u101 (R u71 Z1999 71) 101),Z3505,(R u26 Z459 26)⟩,⟨(R u1 Z814 1),Z2369,Z3833,(R u1 Z814 1)⟩,⟨Z1184,Z2753,(R Z3965 u96 96),Z1184⟩⟩,⟨⟨Z141,Z1737,(R (R Z3206 u122 122) u128 128),Z4134⟩,⟨(R (R Z571 u28 28) u44 44),(R u57 (R u43 Z2080 43) 57),Z3616,(R (R Z571 u28 28) u44 44)⟩,⟨(R u84 Z902 84),Z2418,Z3879,(R u84 Z902 84)⟩,⟨(R u121 Z1279 121),(R u120 Z2794 120),Z4007,(R u121 Z1279 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z1839 u44 44),Z3317,(R u71 Z332 71)⟩,⟨(R u7 Z707 7),(R u124 (R u108 Z2261 108) 124),Z3710,(R u7 Z707 7)⟩,⟨Z1023,(R u121 Z2516 121),(R Z3910 u96 96),Z1023⟩,⟨Z1489,(R u120 Z2888 120),(R Z4048 u91 91),Z1489⟩⟩,⟨⟨(R u1 Z389 1),(R u37 Z1907 37),Z3388,(R u1 Z389 1)⟩,⟨Z765,Z2335,Z3762,Z765⟩,⟨Z1128,Z2601,(R Z3944 u76 76),Z1128⟩,⟨Z1557,(R u121 Z2940 121),(R Z4068 u96 96),Z1557⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1631 u28 28) u64 64),(R u121 Z3137 121),Z4107⟩,⟨Z484,Z2029,Z3572,Z484⟩,⟨(R u65 Z849 65),Z2373,Z3840,(R u65 Z849 65)⟩,⟨(R u120 Z1212 120),Z2771,Z3969,(R u120 Z1212 120)⟩⟩,⟨⟨(R Z164 u20 20),Z1758,Z3211,Z4147⟩,⟨Z628,Z2117,Z3652,Z628⟩,⟨Z932,(R (R Z2456 u44 44) u64 64),Z3883,Z932⟩,⟨(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2799,Z4016,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R u7 Z340 7),(R u108 Z1849 108),Z3324,(R u7 Z340 7)⟩,⟨(R u7 Z716 7),Z2276,Z3716,(R u7 Z716 7)⟩,⟨Z1058,(R u121 Z2529 121),Z3921,Z1058⟩,⟨Z1497,(R (R u120 (R Z2911 u116 116) 120) u128 128),Z4052,Z1497⟩⟩,⟨⟨(R u65 Z415 65),(R u101 Z1933 101),Z3433,(R u65 Z415 65)⟩,⟨Z773,Z2343,Z3778,Z773⟩,⟨(R u7 Z1146 7),Z2620,(R Z3948 u76 76),(R u7 Z1146 7)⟩,⟨Z1562,(R u121 Z2944 121),(R Z4073 u96 96),Z1562⟩⟩⟩,⟨⟨⟨Z87,(R u37 (R u1 Z1677 1) 37),(R u121 Z3144 121),Z4115⟩,⟨(R u43 Z500 43),(R u120 Z2051 120),Z3578,(R u43 Z500 43)⟩,⟨(R u26 Z873 26),Z2382,Z3866,(R u26 Z873 26)⟩,⟨(R u120 Z1224 120),(R u120 Z2781 120),Z3974,(R u120 Z1224 120)⟩⟩,⟨⟨Z290,Z1765,(R Z3235 u64 64),Z4156⟩,⟨Z652,(R u108 Z2145 108),Z3665,Z652⟩,⟨(R u84 Z947 84),(R u108 Z2466 108),(R Z3896 u76 76),(R u84 Z947 84)⟩,⟨(R Z1363 u28 28),(R Z2829 u56 56),(R Z4037 u91 91),(R Z1363 u28 28)⟩⟩,⟨⟨(R u7 Z344 7),(R u101 Z1891 101),Z3341,(R u7 Z344 7)⟩,⟨(R u71 Z736 71),(R u37 Z2291 37),Z3722,(R u71 Z736 71)⟩,⟨Z1080,(R Z2562 u58 58),Z3928,Z1080⟩,⟨Z1535,(R u57 Z2923 57),Z4056,Z1535⟩⟩,⟨⟨(R u26 Z446 26),(R u101 Z1938 101),Z3439,(R u26 Z446 26)⟩,⟨Z777,Z2349,Z3789,Z777⟩,⟨(R u71 Z1165 71),(R (R Z2645 u116 116) u123 123),(R Z3953 u76 76),(R u71 Z1165 71)⟩,⟨Z1566,(R u57 (R u43 Z3013 43) 57),Z4080,Z1566⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1724098 ok1724098)
