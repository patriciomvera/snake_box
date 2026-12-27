import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2292840 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 2886000675) (lf 117111478853765) (lf 17248952545)) (node (lf 3288604689) (lf 26391030841380) (lf 5839151123) (lf 3211591)) (node (lf 10256777031044749778962) (lf 62126769446959) (lf 14832803997) (lf 109962706092076)) (node (lf 8117414155484147122316) (lf 12752183462) (lf 131957033582792) (lf 8117414155484147122316))) (node (node (lf 10000343173) (lf 24741763391493) (lf 43985364631620) (lf 3211529)) (node (lf 10403111059) (lf 1400875) (lf 118761551593620) (lf 3178845)) (node (lf 18143619751945) (lf 132503030849709) (lf 53332690051153) (lf 116560447045686)) (node (lf 14966579355) (lf 12953559221) (lf 1941677) (lf 14966579355))) (node (node (lf 9740205152083120300036) (lf 774711505958748292) (lf 876635) (lf 3195163)) (node (lf 46731190509573) (lf 3984712917445207425036) (lf 119311441764553) (lf 85772107743256)) (node (lf 972865490711134356) (lf 8855301943827497287824) (lf 9445746396616225063072) (lf 116561655005256)) (node (lf 53330676293661) (lf 11732417495893667069982) (lf 62129856946257) (lf 53330676293661))) (node (node (lf 774704907479523460) (lf 100616656707747) (lf 62128917192721) (lf 3309873)) (node (lf 99516339626117) (lf 4228243495) (lf 6376087635) (lf 117658213859356)) (node (lf 51129505521685) (lf 103915996881045) (lf 61029808365639) (lf 51129505521685)) (node (lf 106113677893777) (lf 141300197744817) (lf 811091) (lf 106113677893777)))) (node (node (node (lf 10872832132) (lf 11208532131) (lf 179226167279687) (lf 141303352131776)) (node (lf 11879456909) (lf 97318121824421) (lf 51132995625029) (lf 3162443)) (node (lf 100615985504407) (lf 35737416605713) (lf 53332690034775) (lf 131952938975276)) (node (lf 6375612447) (lf 104465886920854) (lf 7315742763) (lf 6375612447))) (node (node (lf 11074183301) (lf 2751766533) (lf 110514274869385) (lf 3244301)) (node (lf 29138736029715) (lf 11678351531) (lf 52232641372183) (lf 3342685)) (node (lf 17593863946248) (lf 106114751766697) (lf 53332622934096) (lf 1638472)) (node (lf 1318945) (lf 12685058221) (lf 62129856929839) (lf 1318945))) (node (node (lf 92919001391241) (lf 30239321546787) (lf 1941713) (lf 3244321)) (node (lf 86321931657363) (lf 103915728511117) (lf 119311441666201) (lf 1245208)) (node (lf 1270031589472165906) (lf 3691405347) (lf 7181492323) (lf 131954818023496)) (node (lf 53330676293649) (lf 105015575691422) (lf 62129789829168) (lf 53330676293649))) (node (node (lf 148437157003280) (lf 127005875314855) (lf 12396716473473078722576) (lf 3244349)) (node (lf 6641530511650192507012) (lf 11879702695) (lf 53332555817045) (lf 98967321215016)) (node (lf 3394345040695296950284) (lf 12148048020) (lf 56631426072614) (lf 3394345040695296950284)) (node (lf 123705863905425) (lf 1153027620231151792) (lf 2105581) (lf 123705863905425)))) (node (node (node (lf 4630585349) (lf 1351717) (lf 14362935495) (lf 3227907)) (node (lf 1204243) (lf 128104984289447) (lf 50583239802900) (lf 3293515)) (node (lf 118209782145171) (lf 62126769446953) (lf 6510338079) (lf 109963242962996)) (node (lf 6375858207) (lf 35738221912093) (lf 1941613) (lf 6375858207))) (node (node (lf 22541666164741) (lf 88253503491431971867082756) (lf 128107668971721) (lf 3260687)) (node (lf 46732801122323) (lf 33538124898341) (lf 51682885550102) (lf 3178861)) (node (lf 119307280507029) (lf 132504104607917) (lf 141302345441489) (lf 1884262)) (node (lf 35736342749209) (lf 1564735) (lf 7449960551) (lf 35736342749209))) (node (node (lf 756688309946753156) (lf 56628540153895) (lf 1941725) (lf 3227943)) (node (lf 117108525670547) (lf 8707709974640019669132) (lf 123709622395033) (lf 92369446043676)) (node (lf 10604478619) (lf 33538661834773) (lf 6644342821) (lf 131955623329876)) (node (lf 106113677910173) (lf 35738356162593) (lf 141303419314385) (lf 106113677910173))) (node (node (lf 11678236816) (lf 819750800968704162) (lf 132506252353737) (lf 3244351)) (node (lf 30238247673875) (lf 12819226791) (lf 1567305453124927516) (lf 109962437656616)) (node (lf 103914654638229) (lf 34638307680279) (lf 130857454854310) (lf 103914654638229)) (node (lf 8265006124671624773784) (lf 1613893) (lf 17248788669) (lf 8265006124671624773784)))) (node (node (node (lf 4630683653) (lf 29140078338083) (lf 44535120453701) (lf 3293443)) (node (lf 3422740499) (lf 8560081976655523119240) (lf 119311307415701) (lf 3244369)) (node (lf 963870386419859607) (lf 91882494582086001678942224) (lf 12913153249393756520478) (lf 131953475846196)) (node (lf 12819112095) (lf 1423172670715166748) (lf 7584194605) (lf 12819112095))) (node (node (lf 40134926016521) (lf 99517413531813) (lf 8560226109437932765320) (lf 3211543)) (node (lf 29138736029701) (lf 59927477755949) (lf 118761685827734) (lf 3342703)) (node (lf 88520954912905) (lf 132503030800529) (lf 8302034753247350751392) (lf 117660629778496)) (node (lf 35736342732825) (lf 4362592303) (lf 132507192058031) (lf 35736342732825))) (node (node (lf 1206988890464952324) (lf 10846928735012546469922) (lf 1712209) (lf 3309867)) (node (lf 117108525703317) (lf 3288719399) (lf 1008925627905540248) (lf 1277980)) (node (lf 51129505521691) (lf 32988906012692) (lf 6577225764) (lf 126458870415456)) (node (lf 123708011454623) (lf 35738289045536) (lf 9445818464107210014896) (lf 123708011454623))) (node (node (lf 5435957261) (lf 26940786663461) (lf 5839167571) (lf 3178821)) (node (lf 47832447000599) (lf 35737416622125) (lf 123709890928797) (lf 98967589650476)) (node (lf 6936696433977169445004) (lf 30239925518358) (lf 132506789404873) (lf 6936696433977169445004)) (node (lf 1335331) (lf 5704818693) (lf 901214) (lf 1335331))))) (node (node (node (node (lf 1204357) (lf 3422871587) (lf 14295801989) (lf 17248952513)) (node (lf 5436088337) (lf 22542538801160) (lf 6107586579) (lf 3227975)) (node (lf 10256777044239291965458) (lf 35737416605737) (lf 14832803997) (lf 116559775957036)) (node (lf 8117414157133615890572) (lf 12752183446) (lf 128108541313192) (lf 8117414157133615890572))) (node (node (lf 11074084997) (lf 3020234789) (lf 40136872591368) (lf 3227913)) (node (lf 84672462880915) (lf 58827026571307) (lf 120960574849172) (lf 3195229)) (node (lf 144128933447761928) (lf 106114751783081) (lf 53332690051105) (lf 117659958689846)) (node (lf 12819095703) (lf 106115557073053) (lf 1957999) (lf 12819095703))) (node (node (lf 92918464454789) (lf 810742502000967812) (lf 22146793562) (lf 3244315)) (node (lf 46732801187861) (lf 3984766962290204688396) (lf 119311441764505) (lf 92369177608216)) (node (lf 972861642219094152) (lf 3691421747) (lf 843875) (lf 117661166649416)) (node (lf 35736342700049) (lf 106115691372719) (lf 62129856946225) (lf 35736342700049))) (node (node (lf 253969) (lf 127004935774371) (lf 1513262256791027728) (lf 3326257)) (node (lf 117108525670533) (lf 7449468967) (lf 6376087579) (lf 126454307012636)) (node (lf 51131384602653) (lf 103366241058964) (lf 61029808136231) (lf 51131384602653)) (node (lf 123705863938193) (lf 106115557105825) (lf 811059) (lf 123705863938193)))) (node (node (node (lf 872488965) (lf 11476967587) (lf 179227241021511) (lf 3162371)) (node (lf 10805715081) (lf 92919941079177) (lf 46734814781461) (lf 3195211)) (node (lf 118208171548823) (lf 62126769446957) (lf 6510338139) (lf 100067638165556)) (node (lf 6375596059) (lf 1548349) (lf 7449960547) (lf 6375596059))) (node (node (lf 13221666949) (lf 3557138469) (lf 114912455614601) (lf 3162383)) (node (lf 46730922074131) (lf 11678343330) (lf 51682885648454) (lf 3211615)) (node (lf 17593863929864) (lf 97318390276241) (lf 53332622934048) (lf 1736788)) (node (lf 18144022470681) (lf 12685058205) (lf 7584211047) (lf 18144022470681))) (node (node (lf 110511187435657) (lf 56627600613411) (lf 1810629) (lf 3277089)) (node (lf 99516071190675) (lf 6936768500368374268044) (lf 123709622493385) (lf 105563317338136)) (node (lf 1270064574955225115) (lf 3691405331) (lf 6913024035) (lf 117661971955796)) (node (lf 87045020344130017658339344) (lf 1581121) (lf 62129789599792) (lf 87045020344130017658339344))) (node (node (lf 1302673) (lf 127005338427555) (lf 15101206729) (lf 3277117)) (node (lf 7822230220957683957892) (lf 12819243183) (lf 53332555816989) (lf 100066832859176)) (node (lf 3394471143134332141588) (lf 103366241058964) (lf 60480052314150) (lf 3394471143134332141588)) (node (lf 123708011454617) (lf 1153027620231151776) (lf 2105533) (lf 123708011454617)))) (node (node (node (lf 1409392645) (lf 24741763391523) (lf 15436677319) (lf 3252619)) (node (lf 1543675923) (lf 128104984289445) (lf 46734747664404) (lf 3342667)) (node (lf 118209782210711) (lf 62125695639569) (lf 6376087639) (lf 116560312827956)) (node (lf 3468267126628559306774) (lf 33538661785629) (lf 7584194667) (lf 3468267126628559306774))) (node (node (lf 40133852209157) (lf 95119098552483) (lf 128107132035209) (lf 3293455)) (node (lf 15944596496389) (lf 33538393350181) (lf 122060287959238) (lf 3211631)) (node (lf 88520954929289) (lf 132503030833297) (lf 123709622460577) (lf 1966192)) (node (lf 53328528793625) (lf 35738356211759) (lf 7449960495) (lf 53328528793625))) (node (node (lf 900812294115631236) (lf 30239724199971) (lf 1810573) (lf 3309863)) (node (lf 117110136283283) (lf 8707709976289488437388) (lf 1008925627905638600) (lf 94568469331996)) (node (lf 10604470418) (lf 29140480991253) (lf 7315431461) (lf 123159664394326)) (node (lf 123705863954589) (lf 35738289143856) (lf 141303419314353) (lf 123705863954589))) (node (node (lf 1187857) (lf 1035923583082487970) (lf 123709085524113) (lf 3277119)) (node (lf 47830433718291) (lf 16040583343) (lf 1567303803656110108) (lf 116559507521576)) (node (lf 103914654638221) (lf 34638307581975) (lf 1071984270166769830) (lf 103914654638221)) (node (lf 8265006124671624773776) (lf 5704851525) (lf 15906611389) (lf 8265006124671624773776)))) (node (node (node (lf 4630814725) (lf 3020202019) (lf 40136939708425) (lf 3326211)) (node (lf 5570224147) (lf 1044928033423917192) (lf 120960776315076) (lf 3342673)) (node (lf 963870386419851410) (lf 91882494649641645491191824) (lf 15034212510) (lf 1490998)) (node (lf 14966595743) (lf 1423171020843745308) (lf 1639371844329750572) (lf 14966595743))) (node (node (lf 40134926082057) (lf 95119098552453) (lf 8560262138234951729288) (lf 3227927)) (node (lf 46730922074117) (lf 33538124849165) (lf 999917878962077846) (lf 3252619)) (node (lf 119307280490633) (lf 132504104607889) (lf 9445746397716005191840) (lf 123158187999296)) (node (lf 53328528777241) (lf 4362592287) (lf 16108085422) (lf 53328528777241))) (node (node (lf 95118293049477) (lf 10847144907794660253730) (lf 62128917192777) (lf 3178801)) (node (lf 99516071190661) (lf 4228259887) (lf 6376104027) (lf 105563585773596)) (node (lf 33537051025429) (lf 29140413874196) (lf 59380205125668) (lf 131956831289446)) (node (lf 88521223381137) (lf 35738154827808) (lf 8892402629997261095088) (lf 88521223381137))) (node (node (lf 2214731785) (lf 26940786663433) (lf 6107603027) (lf 3195205)) (node (lf 47832446984211) (lf 62125695688749) (lf 1843421) (lf 100067101294636)) (node (lf 8117288054694580748428) (lf 34088551759894) (lf 132506789404841) (lf 8117288054694580748428)) (node (lf 2617548835) (lf 1459212463588810756) (lf 901182) (lf 2617548835))))) (node (node (node (node (lf 1335429) (lf 3422904355) (lf 1630279) (lf 17248821441)) (node (lf 5436219409) (lf 26391030841352) (lf 12470404365078758055954) (lf 3260743)) (node (lf 100615582834835) (lf 26941055115281) (lf 1810589) (lf 117659287601196)) (node (lf 2214846487) (lf 12282282134) (lf 131957033337000) (lf 2214846487))) (node (node (lf 10000375941) (lf 29139809902597) (lf 43985364631560) (lf 3326217)) (node (lf 1220629) (lf 58826892337187) (lf 1761367) (lf 3244381)) (node (lf 17593863946260) (lf 132503030849705) (lf 53332689952801) (lf 131953610063926)) (node (lf 14966579351) (lf 12953559213) (lf 62129856929895) (lf 14966579351))) (node (node (lf 92919001325701) (lf 1368103) (lf 1712325) (lf 3277083)) (node (lf 46732801122309) (lf 3984766960640735870988) (lf 123709622509769) (lf 98966247473176)) (node (lf 972865490711134344) (lf 3557187619) (lf 876643) (lf 123158724870216)) (node (lf 53328528744465) (lf 106115691372703) (lf 62129856716849) (lf 53328528744465))) (node (node (lf 385041) (lf 100617059377319) (lf 1513271052884049936) (lf 3227955)) (node (lf 117110136348821) (lf 7449600047) (lf 423388948615282714) (lf 131951865233436)) (node (lf 51131384569877) (lf 12617949348) (lf 60480052543558) (lf 51131384569877)) (node (lf 123708011454621) (lf 141300197728433) (lf 679987) (lf 123708011454621)))) (node (node (node (lf 1409359877) (lf 11476983971) (lf 179227241136199) (lf 3187075)) (node (lf 11879587985) (lf 128104447402149) (lf 51132995510293) (lf 3244363)) (node (lf 118209782161559) (lf 62125695672337) (lf 6510338135) (lf 1474612)) (node (lf 4228112407) (lf 35738221977645) (lf 7449960491) (lf 4228112407))) (node (node (lf 13221798021) (lf 3020201989) (lf 128107668906183) (lf 3211535)) (node (lf 29139004465171) (lf 1417261) (lf 51682885648406) (lf 3277151)) (node (lf 88520954929301) (lf 132503030833321) (lf 53332622835744) (lf 1753174)) (node (lf 35736342749213) (lf 12684992669) (lf 62129856897071) (lf 35736342749213))) (node (node (lf 110512261177481) (lf 30239724216359) (lf 1941701) (lf 3178789)) (node (lf 117108257235091) (lf 8707709976289488486564) (lf 123709622493337) (lf 116558433779736)) (node (lf 1270064574955216914) (lf 11289650596080848748562) (lf 7181459491) (lf 123159530176596)) (node (lf 87046200935750735069642768) (lf 35738356260913) (lf 62129655382064) (lf 87046200935750735069642768))) (node (node (lf 1433745) (lf 127005875298467) (lf 16174948553) (lf 3309885)) (node (lf 1237015) (lf 16040468655) (lf 51133398294557) (lf 1376296)) (node (lf 3394471141484863324172) (lf 1499191) (lf 131407143297191) (lf 3394471141484863324172)) (node (lf 123708011454609) (lf 1153027620231053472) (lf 1941693) (lf 123708011454609)))) (node (node (node (lf 2483134469) (lf 29139809902627) (lf 15436792007) (lf 3260675)) (node (lf 1812111379) (lf 792726454291169416) (lf 414377900465750036) (lf 3178833)) (node (lf 819742003801809042) (lf 62126769446929) (lf 6376087583) (lf 117659824472116)) (node (lf 10805829787) (lf 1423172670715232300) (lf 62129722712109) (lf 10805829787))) (node (node (lf 40134925950981) (lf 99517145063587) (lf 8560262142083443769540) (lf 3326223)) (node (lf 29139004497941) (lf 26941055082509) (lf 999917878962077846) (lf 3285391)) (node (lf 119307817394327) (lf 106114751733905) (lf 141302345441441) (lf 109964048269376)) (node (lf 53330676293663) (lf 35738356211743) (lf 7449927727) (lf 53330676293663))) (node (node (lf 24740957888517) (lf 56628540137507) (lf 1941645) (lf 3326247)) (node (lf 86321931657349) (lf 1433647) (lf 1008925627905638552) (lf 98966515908636)) (node (lf 1286173) (lf 33538661720085) (lf 7248560196) (lf 126458199326806)) (node (lf 106113677910169) (lf 35738289143840) (lf 141303419117745) (lf 106113677910169))) (node (node (lf 1140957193) (lf 1035927981531652258) (lf 132505178546321) (lf 3309887)) (node (lf 30238650343447) (lf 1450033) (lf 15101305045) (lf 117659019165736)) (node (lf 121508719763613) (lf 34088551858214) (lf 127558852591782) (lf 121508719763613)) (node (lf 8265006124671624741008) (lf 46734143692805) (lf 140753327849660) (lf 8265006124671624741008)))) (node (node (node (lf 2508919334607006007301) (lf 3557072931) (lf 44535120453641) (lf 3350935)) (node (lf 3025491222364862709779) (lf 1044931881915957384) (lf 990910679573102740) (lf 3277139)) (node (lf 1253401) (lf 97318524526761) (lf 14967029918) (lf 105565330604086)) (node (lf 10671579287) (lf 106115557138605) (lf 1974509) (lf 10671579287))) (node (node (lf 9740061028098951421956) (lf 99517145063557) (lf 8560262142083443769480) (lf 3277079)) (node (lf 46732801155093) (lf 59927477723173) (lf 122060220711062) (lf 3187075)) (node (lf 720660063086346376) (lf 7084346957107568115856) (lf 9445746397716005126304) (lf 126456722931776)) (node (lf 35736342732817) (lf 4228309039) (lf 16040902830) (lf 35736342732817))) (node (node (lf 11610988677) (lf 10847144912193109426215) (lf 53331750363153) (lf 3244337)) (node (lf 117108257235077) (lf 7449485359) (lf 6241869907) (lf 109961632350236)) (node (lf 18143888187405) (lf 270245118056103956) (lf 7248314404) (lf 18143888187405)) (node (lf 106113677893785) (lf 106115691421873) (lf 9445818464107209818288) (lf 106113677893785))) (node (node (lf 3288473609) (lf 26940786647049) (lf 5704933395) (lf 3227973)) (node (lf 47832447049751) (lf 35737416622121) (lf 15101304989) (lf 1409068)) (node (lf 8117414157133615939732) (lf 105015642742935) (lf 128108608430249) (lf 8117414157133615939732)) (node (lf 3422855203) (lf 14295834821) (lf 770110) (lf 3422855203))))) (node (node (node (node (lf 1335443) (lf 3615787041520735256611) (lf 56630687899719) (lf 141303419248833)) (node (lf 2951695242168969035784) (lf 26391030824968) (lf 1744981) (lf 3342663)) (node (lf 118207768879251) (lf 62125695672361) (lf 1826911) (lf 126455380754476)) (node (lf 4228128799) (lf 104465886920854) (lf 7449976939) (lf 4228128799))) (node (node (lf 11074117765) (lf 3557105701) (lf 43985364615176) (lf 3178765)) (node (lf 15944596496403) (lf 1342130966160039970) (lf 47834326425623) (lf 3277149)) (node (lf 13745371906056) (lf 132504104607919) (lf 53332555735073) (lf 1572928)) (node (lf 14966841503) (lf 12953559197) (lf 7584211051) (lf 14966841503))) (node (node (lf 110511187370117) (lf 25841275035683) (lf 1810641) (lf 3178785)) (node (lf 83417800140907063963435012) (lf 3984766962290204639244) (lf 123709622509721) (lf 100065759117336)) (node (lf 972865490711117960) (lf 3557187603) (lf 811043) (lf 126457259802696)) (node (lf 53330676293657) (lf 105565935485086) (lf 62129789829200) (lf 53330676293657))) (node (node (lf 385055) (lf 127005338443943) (lf 1513271053890756624) (lf 3195197)) (node (lf 117110136283269) (lf 11879702699) (lf 1810525) (lf 94569274638376)) (node (lf 2213753419977885646860) (lf 12617949332) (lf 60480052543526) (lf 2213753419977885646860)) (node (lf 106113677861009) (lf 869299194305052832) (lf 6577340466) (lf 106113677861009)))) (node (node (node (lf 2483101701) (lf 93469629776035) (lf 127008023060679) (lf 3195139)) (node (lf 7674638256168252833928) (lf 97318121824393) (lf 50583239802948) (lf 3260747)) (node (lf 100615985488019) (lf 35737416572945) (lf 53332690001951) (lf 105565196386356)) (node (lf 6375596055) (lf 35738221977629) (lf 495455339820105770) (lf 6375596055))) (node (node (lf 1122313) (lf 3557072901) (lf 119310502109321) (lf 3244303)) (node (lf 46731190509587) (lf 26941055131685) (lf 47834259308566) (lf 3318163)) (node (lf 84122774184073) (lf 106114751766673) (lf 53332488618016) (lf 1835104)) (node (lf 53328528793629) (lf 864795044384964764) (lf 7584210991) (lf 53328528793629))) (node (node (lf 110512261243017) (lf 56628003282983) (lf 1613965) (lf 3211559)) (node (lf 99516339626131) (lf 8707709976289488486540) (lf 119311307448473) (lf 117657945423896)) (node (lf 87421711769747) (lf 1482805) (lf 7315677221) (lf 126458065109076)) (node (lf 88521357631641) (lf 35738356260897) (lf 141303419363505) (lf 88521357631641))) (node (node (lf 1433759) (lf 127005875364007) (lf 16175079633) (lf 3326269)) (node (lf 17044108140563) (lf 16040452267) (lf 53332555767837) (lf 105564391079976)) (node (lf 3394471143134332092428) (lf 34638307680295) (lf 130857454854342) (lf 3394471143134332092428)) (node (lf 7084274890716363292816) (lf 1153027620096835744) (lf 1810621) (lf 7084274890716363292816)))) (node (node (node (lf 2483200005) (lf 2751766563) (lf 1646665) (lf 3285391)) (node (lf 5570207763) (lf 1044931881915957412) (lf 50583239688212) (lf 3211601)) (node (lf 963857191877664914) (lf 91880723694654925561987088) (lf 6376054815) (lf 126455917625396)) (node (lf 10805829783) (lf 1423172670715232284) (lf 7315742765) (lf 10805829783))) (node (node (lf 22541666230281) (lf 99517413499043) (lf 7969930299079227113608) (lf 3277077)) (node (lf 46731190542357) (lf 59926672416805) (lf 122060287959190) (lf 3309935)) (node (lf 119307280507017) (lf 132504104607913) (lf 9445746397716005191888) (lf 116561118134336)) (node (lf 18143888220177) (lf 4362592311) (lf 13503521126143666995246) (lf 18143888220177))) (node (node (lf 1206980094371930116) (lf 56628540203047) (lf 1062970472298741900) (lf 3195179)) (node (lf 99516339658901) (lf 3288719403) (lf 977398781112287384) (lf 100066027552796)) (node (lf 18143888236565) (lf 32988906012708) (lf 7248560164) (lf 131955757547606)) (node (lf 123705863954585) (lf 292768064666468384) (lf 9445818464107210014928) (lf 123705863954585))) (node (node (lf 3288473613) (lf 1384489) (lf 132506252353681) (lf 3350935)) (node (lf 47830836387863) (lf 26941189365801) (lf 15101305045) (lf 126455112319016)) (node (lf 121508719730837) (lf 34088551858198) (lf 130857387475110) (lf 121508719730837)) (node (lf 8265006124671490523280) (lf 4899512325) (lf 7449862207) (lf 8265006124671490523280)))) (node (node (node (lf 9463472261) (lf 29140078370853) (lf 44535120437257) (lf 3178761)) (node (lf 10134659219) (lf 1044931881915941000) (lf 120960776315028) (lf 3293523)) (node (lf 13745439023113) (lf 106114751783085) (lf 1843297) (lf 109963377180726)) (node (lf 12819095707) (lf 106115557138589) (lf 16175177901) (lf 12819095707))) (node (node (lf 9740205143287027277828) (lf 99517413499013) (lf 8560262142083443753096) (lf 3326231)) (node (lf 29139004465157) (lf 2213825486369090469900) (lf 123709622509781) (lf 3219847)) (node (lf 7969714099905612644488) (lf 8855234388183685070992) (lf 9445746397715736690848) (lf 131954281152576)) (node (lf 53328528777233) (lf 4228309023) (lf 1974385) (lf 53328528777233))) (node (node (lf 11611119757) (lf 10847144912193109418018) (lf 62127843385361) (lf 3260721)) (node (lf 117110136316053) (lf 4228243499) (lf 6241869851) (lf 116558702215196)) (node (lf 33537319477269) (lf 32988905898004) (lf 1892455) (lf 33537319477269)) (node (lf 123705863938201) (lf 141300197744829) (lf 9445818463007429755056) (lf 123705863938201))) (node (node (lf 5435957257) (lf 216195324652584968) (lf 6107619411) (lf 3293509)) (node (lf 10256632915856673923090) (lf 62125695688745) (lf 1810645) (lf 105564659515436)) (node (lf 8117414157133615939724) (lf 104465886920854) (lf 132506789159081) (lf 8117414157133615939724)) (node (lf 6644080675) (lf 13490495621) (lf 7382745150) (lf 6644080675))))))
set_option maxRecDepth 524288 in
private def p2292840 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1af431544858d3e1212317c69d0909110e3488442869b19941a640698c6601a2315c62b00d1186631780688003186400046158c2a000230dc61b0001251e05e889890a3133c42849458b5620e24a1c40f0add250623c80f9095910ee207843a8c6318c4034484b8002212c31c46738ce60f02307c60f000124fe2d185668fcf02343f3493d8bc6155a49dc5570d17178c1ad433386660c84038461180021844321465f888616dc34586bf0d65192e32f86b50c9524e622988fa8227044c1c1493788a2114c1674935820a03aa499c4c7096d24c608684b4925f111c22885dc925b02f446a492b8a2e144c3d949299222123a490c92100d1249e294841909552496052813e9247168c2bb41cb80d2072c490c62b0d7a191a48fc5a30bb10f26036806b079124762d587308977103c25d491b805e04fa339c67300d118c635a8630895312a42b449198e5e245e286872c922b0d0c3c04913805e10f2488c5e109161562487c107096d243608684b692170e0c1c081091019242622885de920f00a407549058b4617ea481c5a30f292406076838691ff0f141e180708fbb0cd43ee48fd821a051247dc049011d23e623c84ae91ef03b447ac507096d23ce23f85090955182e35e860b000119f635d867c91e30b642e448ef809e0a72311c6bb0c4523b619483e891d70ab41d748d38186234c1ac48e987420d8a349c6930885239e113828691cb09141c448e388ba10923f2c38507060bc43f248e184ca0e0246fc3b10711237628184a291b702f4095443b809e10ea46cc0f501e21de2453c3f3114d235e22d842691ab0d6c469c5e50921234607688cf8a0e12f2466c0f906ed232e2038568865f0cbc18f807091930c5c3b9c77300d118b63168068918f150c2b248c581be0d9a461c1a102a5230623288bf80d21a5435e862a917b168443542a985ce0aa245dc269070122e60e083da8893112422385f4916f11e424848b586060f6a459c0b7111522c622d852e915f08441b248ad814a0da2455c21106d11a363468442915311e424748a78a861552452c10d0971228e1f9855c914302f444fc1c70249219e0508866913b030c44a489b8a8616642ab489987e61f263e48558912f0fcc3e8489589de224e1f9849691230c2c1ed488f838e2222446c3b10701222e0dd8889807604aa443c10d070522160888384910702f4249488184d2217a43fc0c306b121f605e835a90f70bd41f34879866e177a43bc133052921d62bf85de90e716842fa487187fe009422b486f84c20e02347c2270fd1185e22186170d1d21b607687f690d7017c169486987fa130424d4867833a054a432c03b024d218e2d184050aed1e460eb879090c3116c212485f821a0e1242ec25106e9216e12882828d13118422180570d121af43134859817a0d7a42bc1e7066a0fb2339c6310d6a19ca42ac10900e1214e0d483d4864b0c940384851808e100421d484f86760c9c038460d8c1a1a24221484d8a86155a425c6bf0c1d212623085cc83ef10542be841083e307c403581f6908f01f403d83d8908b161c2c585549087068428d484188f212b241fc0bd107b0d6441dc5e5092520e62a1856690530ca441447ed83d61fb2412c4d1104920de2d885f8906b0bc414e48338b56171a418c4fd0d8120be3458442905b035c415c3ab06cd20a61198294904f01f41ed482583be04fa411c50d0bf9208606b8366903f0ec41c14589857e0b1c2c482a6903b0eac1b5481b819e0d9a40cc3ab0fb1205e2358540902b13f40ef881388e213442a04811871a1bf2407c29d04120a7a406c26500e1202e06c88098a06127a403c3a9046e0daa402c2370f75200e1d488018b3e17d23ffc32d0f9d1ff629b8541033607ba3fdc26905351fe631e86858d6a1a123fbc40f09711fd61d487008fe713bc0b747f184721eea3f7c5430ad11fb630283ee8fd70d0c1ba47e986860d6a3f0c2650fc11f9e17587e5833201c23f1c26107091f861e1837e8fbf0c8c132829c8fbb0c8c03847db853e0a7410482428fb31d9c3ebc23506c91f561d083648fa710f4222843a8fa311e424947cf8b3e177a3e6c40f0ae9190635f86408f97034c05147c98bc2124a3e3c5990ab91f1606583668f871f0c194832d0e7d1f0e37f83370e111f062a185588f7f133c06681428f7b13bc24b46578d7e195a3ddc3a906c91ee6238843c8f6f0e843cf47b589a207ac0a247b380d2110c31686bf0d15045e1c083850346045a3d8c3f109411ebe1db83d28f5b034c1b347ab87160d923d4c0df0f4f0e841b347a589ee133424f47a383820f523d0c4ef038214aa3cfc36506ce034c3b8479d8b5617223cdc50d0a551e66181879783720f6a3cac5070bf11e4e066849e8f2307a4038478f83aa01c23c6c33703aa0fb23c5c069008218ac35e861e8f1303941b546358d0e1876034861d0c691e1e10f83568f0b08ac1ab4783814a0d9a3c0c22706ad1dfe0e383d48efb0b4c167820b05551dee001800704811de600080690c1e1afc31646138002184630986108eef02941b547758002110c30886bb0d191dce31586bd0cb51dc611a823d00111dbe2bd826905391db6394872b07e6123a3b5c2510ace1da62f183748ecf0d941b3823d0ecb032c004476381f212ba3b0c2570b5a159a3afc0fd0a1e0ed425685e506ed1d7627585090a55) (ReplayFast.packedGroup 6 0x17e42f3850d0c5d28b623e8492945715144bc4185830a063c2954a2988fa179a513c2e305ba0a02512c2dd0cbd288e2a885e6944315142aa4a1f8bc215a250ec281048a0e0250dc68d0a8e184a50cc4050979285e33d8967135a1eca50ac0f50249284e17e83b907a528462bc8a0f84da15c2506c3f904521f22505c661063516ce2d985fa94130c3c0e183da940f06cc07a8128940b169c2fd49dd8a8e2772501c0890dd928061d0894893ff16942b249a387de268c1f549fd838618624f9c9f3025127ee204856893f3015c15f49f7850e07ec14249f584be0a124f9c901050903be05580ef024926fe2c985530d26186c23e80ab092526462e485cd05c61e7645f846281131cac36480890f3a0e2c4df870d044e21623cec5f510e611242c8859d0dfa1ccc18382230f3a17244aa82810aae1cc42d18729048a17844c88577080a103c216872d0a82246425549bf87160e841d483ab137e1c9a182c305050d27c601b81b7025527be2d086fa93db21cc37f49eb81da0e0a4e6c1c707b519d62d086f881131b240448675014a02f405b89cd0e19259e1df83bd0c592576124834906f2047c14246758d92022439386030e661814397895d0cea259a4f4c59110f7089c49d46758d921c9c38689e9076221ec33a49e987160e9442c821f0df9279e34f868c8ceb19d417089e5844e0a0233ac94d12ae01a433a868f0781257639386050e5e180c399895d12cf255c2fd85af12cd278e28885fc93bb085c2ab49678bf617f42d3895892bb1c9c1d086050e5e265c4ab83b1129a21ec39383a112ba0b84457828092bb1c9c1d0834f0c061ccc302872f0c5a01a431989670cea1bf41ca83c112ba1b6402f880513aa060a4a6c1b303fb063409240898d9207f438680bd13be022439986010e5e071c095803113ba25fc34f894c93bb04ac01889df07b20bf413e835b0d3e17f44dc8618811302f44ef83cb0b7e0c44304851f01120e2c492885907a60d361a28347044a0d32044c9df011107f636481fd07160ea41d589bf8dfa1e6436c41fd8d921e0c0fe48e5876223921a6c61312fd07f64ee87330c021cbc0e388890e5204ac44f873313be07f418182fd04fa1bf42cf846d0f920fc422b805f0db213bc295852f137223020fec0ed069e0f641d883b707720eec4bf871b071226fc1228099069a07f414049dd93be0f2c2df86090a3e022604489c3036206e44bdc5fd0bf616bc2784089862216fc4ef83cb07620edc1dc83bb0e36187434d89dd0b2225ec0dc83db024a22240ce80ed08c60e242e58089123925ee2c885bf0db213c42fc85ab0e6225ec4f0c5990df925ee044805f12f60e224eec3b9062217342e485ab13b9277e01b81c3025527761dd83b7062225fc30e86510d36118c01d8955050a07ec12f49db837e14ba4ecc2090701275e140800f0509275606780e181c200222d4c60f0c2618b42d4868c93a708441b549d185ba17ea4e7c03b050527364e38366939713a429549c98a9615a24e3c3a107561b6a4e2c3a907561b4a4e1c31107b126de17f82e105ca0a042a985c88cdb000433644f1936e18ac31886a10d5a146423c84f10921270600d860f0c9d26fe30c86830c6218f44cb89bf020611e428684ab0bce17e42b0840a937f18b423e85e70a8a19ea4dec163092126ee2fe89b70a3126e60d8818f024926de23d84db092126d62868102936711ec274850b09c926c623c847d1097212c08149af830e06242fe4967860e259c2ca867a92cf259c2e449ad8b5e17ea4d5c99d0cf5248e2fd8245124526a611f8362934f0fcc24949a5874a26224d1c3c5109d26862d585f8933f14b42e285fe933b164c4cdc5450aad26660768124932f11ec2748490932b169c2c985c89327141c2fe4089848a09bc13682810556084416682d101120d024c8c281048a15c24c7c06f00d60d024c6c2f30b75262e076838493130fbc1f583c5065d261e1c08985876225923cec5f50b221e724c1c47912e924061228900930310142d1856e92ff0ee41dd861892fb1194306869492f7219c0bf49798446155a4bbc383070a0bc4104827292eb02dc277849092e70e2c1b34971816203143ba496f874e060a4b6c3f30ab125ae274869292d311744ac49678b4e19ea4b2c5ab0bf5258e36080cf0011258630c86830815257e12887ee92bb255c0dd84ef0c620494295816b0c8a03c4285814c92b70e9440049598a1614443d94957806e0714095495580760a1a4a9c0310505027623e80f1013925461d28872929f1674384494d844e0d6a4a5c47d092125262ce85f4924b02f41ac4861846e0d92417c59911451afe01d886087eb0fd424b46bd860e1732109c24904260a0a35dc63508191ad636c819d87221bf208dc223050d02860ce80a102351abe1a1867706b203b4492432b86560c7403846a386520f9a235c3fd08d613d422b469f868a0d1c309408f88a2113425140438086023a34ec5450bcd1a46285850d0d26185c317861b0a8e179a33bc34306ed186e33b861a8cdf19dc33746638cee198a32ac6770ca918fe33b863e8c4b19dc31244858d5e1212221c6af088501a6357806880031abc000467f8d5e19fa30ac6b50c290d3635d834c8ca31aec328463b8d7618ea341c6bb0d0519ee35f882e8c1f1afc30746678d7e1a8a332c6bf0cf518ce35f86668c57)) (q (ReplayFast.packedGroup 6 0xd141a380a5018602d405f83f10c261cac364816f0e5e07041ea83b309ce128a1d9c2db0a5e14ac04281910c310a8602c8073071e22e4397835f0ab2029406180b507e21cac364816f899a13dc24e40598e5201cc113821d045e0a842af84130f021cac02c838f11721cbc1ed83d3035a06e40de86c9099a05bc38d88a50e5a101c2b2856905ca0964328861882df0e3c1a1816f06b202b4309416f87b60f4c0d681bd0766186202cc7810e5608bc10e807300b2029405680b50c1e1b240b7808500fa109c21283f1080e137e39684c3094105be03987cf045e087431683bb104d01663e7822f043a08ac113838f06b20d0c1a3869f0002183c31486430cba194c12c856700ee18b44a38059035a16940b3816f09be1a3203bc063037a01dc0b3816f09be0532413c38f07aa06b40de87cf0c32184c34f8aea8f9f0b7416c85668543089c376822f043a0844394838f0e620a8417a87cf015a183c41383d5035a06f4316830105b21ccc3f5857b0e3609a414b48278e621bb41d888bb14c11f3e1c7835906861a7c38d82690f9e1b240dc812507aa03b446f47cf86861c6c134838f0ffa0ec41c2829507aa042402481ad037a01c416a861885430e3c45c872f044e1bb411783db037206f436483d307621f3c39682a10e56133427b8aa30ffb0d0c45d871a8f9f131c1c787810e5613dc24f80a515560d623c0c38f01860ebe1f9883c80e70e3c2f1854700e60ebc394846906b20d5c05680b5017e15443078621084e00f40de8826875f150c398838f075e15f423486ec875f178c1c783af0e5e070423486ed071e0f6c1ac835705ea02d410886c908d7013c14f44698bc61e021d7c4690e6611c41d7446980e6150c39885e3071e2ba41ac8357016a0844113854f0d921bb42e385cd009e168c16e82f5062a250c30c82990e5a145c54643af8c02178c1e58155069e167427d85df0bea0ebc164846b08d21caa039c4590a861cc42a285e3071e2ba41ac8357014a030c05a82270e561b2437680730e52133c2be804f087a103c396849f09ee1cbc0e08a4680e70e3c2f1835901861cac05a86c915d21a6403980a508b61e9439740738e66150c398891f0e5215e42a385e3071e0f2c0aa834f0f9e1cac03981c106b20f6c05680bf010a184c1ea83570cba0b6c4a340738e521cbc26580728f9f178c234c38f10fd01ce22c87330e5e11a430084f700e6150453687fd03ae0ebc19987ce923f11642a187310bc60e3c1ab82270456154437686fd123e15ec39787ff8c021ffa575c0ad06b12ba62f1854706b202b405f861295cf0d5c2f18558928f089c4a34a99843a184a4a3c22b0631247e1c781c111720f5416d891f116214ac0c88a98923f0e3c45c81c107aa0b6c275891f08b611741dd8946923f0b6c2968427032201f43d9862b1442151432d8593123d2a66297852b08ba142c4a3c7b30c5628842a2865b123f165c2ac822706310a860618896836f1ccc301833707d105a61b2823515310566376838f0e4e0ca41a1838b14ce1cac05b8a530fd2084410e80750e66256c2cf84e7059a124424b82a10bc211f423d83f30aa6186c34987290b1e15fc48f4075816e1fa410e834314a6251c0ac860b0c2a187c34a864515ce124424b847b0aa601d40dd81b70356118c2d485c680eb04ac092804101ea01d40a6816895cf02dc0b184ed025626fc0208ae580fa01fc2e64159816e11f4078809d092205640924ae380fe01ec2964ae186860d5a56fc5b10f652b7620384b095b70934124877895b328ec3164ad78bca12ba56ac0a502552b4e0938ad1815602ec3074acf8156049a566c0a70c252b2e06c849c95932a943994ac787a60f6c52e83b303921eca562c30f158707241ed4ac18a1e14243d94abf8c5a1864307869f01520d6255ec93d06ad2aee28989a095730ee455bc3bb0f652ad61f884a2956716bc2d387b295630084014829a955f0bcc1e34aad848a15aa555c69f12fd2aa604980fe954f101c2124aa58b56231a551c359014a127a526c26d0711251e1f98947043a220c2f0847b14992a8622d852c953f02942504115897212cc0d2809f02292a764ac85f88b8b17142fd4a9b81b6002254cc3ab13aa0d9a54bc381076217fa54ac26907092a4e315862700ad2a462d58a36951f11e42554a8d84d22a2e38d8a89876e17f2543c29d150b091413488390e612a0e1dc830107b12a062c9868c94ff026407f4a7d8d3e0d6a53dc2f5052929e62f0856494ef13fc24f42ed8bbe175c17685bc94eb089c426497189d225c2539c5990b9129c643986fc94df14342944a6d8b3a2992535c19b0a391db623c84870ed929a606e80cd0011034e06980e70011299e27f887294cb13fc2fa4a638ec22362530c3b70e35297e11a800894bb0ed452dc1b507a929661bc83750c2a063431e810094af1a042044a5588da115a529c22f06b50c9619c832494a30d0c1db8376949f0fc421b4a4d937e1552525c40914931a0c34646358ace159412786350811291e3ae868c948b065c08a443f88e210fa51fc10d147e1ed2521c031016604aa520c8ff07020e0c13788549457165c51540f781ee03cc3bc4a3f83d6012c51ec8ff07d928ee1a4834b0c1d28e61fd86650c4128de28685f8946b0e7c1b34a338aaa178424740e181c21b5a3cbc3110f2d28c62c585e6945f) (q (ReplayFast.packedGroup 6 0x243448c405d8e3605ac39584ff00b905ae1a1807300b21c9c08e80ad07261bf419485090e5e030c27787bd116e1fa41f983f9042208743948491009e11f414a824514b10176056850900b21c9c27286030e6605ac02e82a18e5e130c26789190e52116c294405d80b21c9c272807307261bf4194838b00ba0a620b5c0590e4e02b4272834300e60e4c37e8329071605941ad805d8422017209dc72f0986133c48c8aa10e5101762f482cd05a6017422784a30936033409d8009041a0a52099c545143502b6284872f026613bc27584e700b21c9c0b5835906ae02b405f822b043a185430986fd0d1a25442a286030e66169c517416b8a121cbc09984ef0e56139c2f1816b06be15640528ab482d70d0c2f185090e5e13ac27380590e4e08ac11786fd0d3e2544338868d0c061ccc2d385930bf617e42c782df03220f02099c5090e5e04cc36480b503761a2c1af812502d614ac1a28347045e06142718610826701cc02c87270d5e1c6c09987310542012447f88ba8543016439380730d5e1c6c099873104d2190c284872f11a61cac15087290ede1ccc22d88b10a5206a433c89188c870cd419188ff00e20e1e0848386854309a42be804f099e1f7c14e83350f1e190a099c0590e4e01cc284872f0d5e1c6c469872b0abe150c09982a10dfa0e941948a670c061ccc2d58567150e09142c08295105208ec0048781820a1efa150c55f0a121cbc357871b11a61cac115884d0f820d5c1af85970bca0d141a380bf00ee184c20b868d08260a8439684b5821a130c25c41338abe00bc02780490e52104c47f84b50e66180c3c680710fc20cdc09983ec896b116c55385290e5a141c08684c309691abe03980590e4e1424397834306ae0d64108822b043a08bc06180ad0dfa1cac30783a50652299c30187330d5e157c2a185ab0ace091414b8295009e1602357c6810e621abc017804f0e52116c29484250a1a1032357c295053e09142be87eb0e52259c0df88b08d1702d41ac46118c22053233cc10d027a051405284c909861ca4449872a8c870cd419188ff00e2042432e828f06fd170e2be87cc8a13170c28486c88b87016439380730b861bf41c9822b06be029406187a50e55170e1d283290fd9142602c87270c0a02d4284822b0dfa13ec4a8450986be0d6c1c584e50bc6179439585570922164427bc4e70be9056e05a835f06b613942f289750e5501ce03986c9016a1bb4113815b0e5e06ec1ad888b1486178c2f28345068e15640b7c97500ed056e03986c9016a1bb411380590e4e0d7c30280b507161394395892d09ce27a42fa40738dda01cc394815b0e56089c02c872702de139430286030e5e1ccc22d899d09be13dc1ad85e30ab20fdc4f344f782be0594297416f80e61ca411380590e4e05bc30286030e5e1ccc22d835706be267405f869f0d1a137e275850b0a5105be23480730e52056c395822700b21c9c0b7872f06ae0d7c2ab85590bca0d141a380a5017e16441f8861314ca0e9437e8a2b0d1a13ac26f82a18a12249a0b7c469044e13340b7415b844e030c44c407380e61cbc113815b09ce13bc39584cf0533126c24f83f1014a1a2c2ac415b844e105c150872b02b61394234835f06ae0a642ac44e587160e4c1d9ca670df9056e11382a10e56133c0ad85570aba178c1f88a9f06b50a8606188d482b7089c039872f00b21c9c3018733082e0a844ce872b099e056c1ad85e3068a0d1c2ac807700220a1c1a8c31305fe170c54e415b814a02b40ad80bf06a20ecc2f085470d22184c272868c87671ec42ac42a1844e11a41af83570ab2030c14cc0ad017e0d1403bc60b0cf20fea039c0590e4e181402c8727044e01cc27384f70e56030c45b87e90e5a1c6c51f810d05ea1ed4017828680e7134402c872703d6205a02cc0770e560a6439880c300b2105c039838f06be0d641088227043a08bc1a3869f0dda209c307862105421b240dc812b07b601f402042a1809e1ff44bf429980ee1cac061838f05321bb4113835e853301dc39580c3071e0a6436481b906b20d0c1ea871b076209a44cc838885330164027857d00ee1cac061838f02aa0d3c091872f09a20d641a183b30e3609a41c28ab11269048e1c784ef11a501de02c838f0542084411386ed00ee1cc42be81230d92013c14c872f03821fec38d831d876e0f5214cc2a1071e084411386ed00ee1cc402c857d02461b2402787fb0e3608ac37e84cf063a214c3574123871e02d41ac82a1044e1bb403b8731071e06e41ea83db05ea0ec405a80590afa08441a1871b04d20e2414c80ed005e048a03bc2a104561bf411386ed045e08741088059082e01cc1c787810e5e209c18e86c9016a06e41ac83db068e1a7c3e7860f0c86188403b8041157e06340914827871e209c1e9431d809e132c1db871b107a0a5418e832b0f22197241ec26504c21e4453481468ffb06f43fe83da8f030a8411386ed045e0874108805900e60e3c0e083d507b61e04364804f03820e3c1ed82f5053e0a5412285670afe16ac39947fd85ea0c54399857f053d1e0616d81c1071e02d44a6812b00fa2afa32ec109028916960a3819702850ece1a187fd0e3609a414e87e7028d0a8602c841700e60e3c1ab835f068a0d1c05f860b0cf2121c1fd855882df13dc24d83f10ab10166150805900e60e3c1ab835f0ab2) (ReplayFast.packedGroup 6 0xf6c1ea8b5d861e25fa5adc1ad037a1862575c215017d1fe61a38aea80a7157c1b6811d00a6105c26484cf0ff21ba438a87130a1a11e453c884108161a04343863f14fe2d640da81c90f0e284c4b04b598a5613a433d4a7f946e208c2c583bb14fe179a3fcc05316b2133c3958a5b0992105c2af836d023a2d6c37a850d14f2210420587f901fd296e1dd8a5a81ff2aa407f809906b12d6e26484170abe284c5ae83db07aa0c3c1dd8b5a96bb06d40e48b5b92c229e43964b5980a6133c39584c9082e157c1b6811d0e5a246423c88410956102c34086870c7e1e1c29584e90cf628dc411858b0776179c1a380fe817f02fc1ab405380a62d5e3868b5580b21b625a9c1230db12d462778895125202bc06082170c252bde30c897f05fa0f623c3c3cf1045014e029838b075a1c3437681798dfa0c0c10f872915ee1e1a029c1790e5603642818b3900a62d3e433817c82f305e4555c38b075a1c343768b4f0f0f1bf418188b50f0e0f4c0e48aaa969f0894062835e969b1bb43948b4b87e6089c4b84179890e134c0868179019203545a14b4990221c324b8c559125222642a2854712e124a61f9892911252d1e0da852a82f3121c269810d00a72ce41c28383027a09bc1e3806b033e05e2011c369078e01ac0cc813d0046014a5a2c0cb01b604c45a1c15900112d063b28366967f09a42bd8574960b1bd43798b050da12ce609a8b38967b032459dc0d500112ce60ed87e4966f0e3c1af4b35804600b421c4b1f800e2c7a599c26906fd2cc6134864286770cec2ef478f83ce1e3a597c4c310152cb654c861896570c943b74acb8a062b2a594c26d0ae915c603681f28043011401081430fce00a414a427f87a6239413f41f78aee07dc2b84b278e4e2c961c786d8964700bc2114a9f89822a7a590c4650a5103a604f80e8963f09b408b449d86220f6a200c40109392c762ce846d0bad2c6e31c8102963306340944b1785b62afa58ac1c7025110d61ff84349627126c015849e96230fcc4414b0f862a0f6a4edc46113b52c3633783989617186c34346a383ba1a8a584c407095505960b2815f0a5501d603a861282f305e400f8052817f02fc1af49bd82be26f2583c9dd04bd2c1628687a0960713ac1c14b018a8e081a57fc1a914052bf607684b095f70844052889895f32b443164ac392fe0c245614af7806a0a1a57ac1c90c392bce128837a95e308e41b14aef894e15a251ac0e514692bb6049837895d30d0c1db837495b319ec17c8ac9861218b255ac34b01e20de21a0c0d706c50b2e165820f05d20d02558c26d07011d8e23c876291ef23dc2fe4aa78e320c443744aa38686233254fc3fd0a02126a54ec03911c502fe05f869e80bb02f4529805d06b52a5e05d8a0c929702ac4a54a8d8b8216bc2978529038a2562543c50b0bf217042944a7b8c1e193c12f4a7988f214342554a6790461c8a344c689058127a61f989e894970fcc0394a478c0614144a44a3f8bfa0b942fc4a2f838a00dc0944a1f846e002250dc093025128060cf8152842b089410a8612924324840e649ff809204f24f4c2230f8d0276055809c811309dc04449e78c06280204ec34b0139253e2d0894e92b7180c4ad443f89a210fa4b6c47b08fa186c3438693081227fa4a8c3110501253601b803115b1251e2a1896c928702940a14935848a1fba493c0db047a0da248fc3f7045e156248ec40714f212ba2e1c2690b852436286850b14950bee2cc82fb0b91240e068800890a7166442948ed8762208a469c4e71125017610e805c919723fc089807090ff0e9c28285f490a70e9437c483d874a23b2414c0b71129209e22e81c90a5d205e22e852c8ffb150c46547ed88ba109a3e6c3f70ee91ed61c281a307011e960d384bc8d5f03b447c468b8b3219e6115884c8ce3084453d462f943e12ba308c40f1286240c2594509877216d42fd44eb876217f2070c6d707561b5c40d836506ce08d407044e58a1a25142d58245152d138e39e830b0e0d10b64b389e30c59043e47f8071021e0e0a1e0c04d053d0a862b8842d0aed056e06c84cf0939056613683848043050401081448277030c45b40ad844e0d1c03ac0a906b501ce24985e10aa901762a989bf08f6124a02cc5090e5e01cc13b80590e4e02b41c986fd00ba1b2405a81bb024a04ec38d834302b21fa407880f914a6180c10e86150c261ccc03a816f0d1a15140ad416f89d6142c295415b8c5e179a09dc05d0d92142439781bb016a02b4095802f024a03b403980590e4e0e4c37e832902761ca454a87310a86056c1088295053e09142c085690c0610744ad84e70a5d056e03980590e4e017436480b50a121cbc0dd812501da04ac54a873102761ca40ad87c10c06106c564413b80b21c9c05683930dfa01cc02e86c90a121cbc0dd80b5025600bc194838b082e0f0439984e30afa1cc42a1813b0b5608442b38245052904ee05a87c106b600442f28345068e05ba02ec07300b21c9c05683930dfa0ca41c5805d0276013c1e0873309c615f439885430541138e14e8a8704d224721e0c3290c06167c2bf85df08ea0b3647f83e885430ca42d58567048a0a54414823b001205ae08283848277016439385090e5e0174056872902762274395413b8e521cbc27286030e66116c1508163027605ac55042a18e5e0a84294816b8a0e)))) (q (q (ReplayFast.packedGroup 6 0x4340a28199110d1fe6086808b0fc62cea3d8c1050192050a3c3c50d029f101c0a74765900a1eec1b380290ec9053e57e814e8dbf229439c46b188ea10f207fc0ff0e5d12de06f8a76843f043404581591535073e0c684ac81ff03fc393413f95c60a1207fc6ed039e04fc07f80cb01ae036c06f8731043e245c4b9850d01da2b0a10fc10d168503fe10f81cf027e047438680ff01b215c436c421f839e04fc10f80d901ba033400484b709d72da436c44b787622ac4398421f821a073c09f802316a6035406480090e6229341d886b0839f1bb40e7882d16fa0d9a0e7c1cf02aa070459583db14b6284c187870d09d618620e7c6d9039e1c3409f8023023a202407fc72b06da087c52d8a13158a24643968631108218f407f421f8e562464396884114f211e45a6841708161a04343863f0f0e29fc5ac41cf8046202c3868b530046043410f86fd075a12dc421851b039e14140be421f871a087a09fc13f0e5d15c61c7842909d71fe4575442994262d7a09fc13f0e4d09fe10887b10f8104fe275813f014a037c06c86d916561bb413f870c827f13ac243855f004604fc214882d06ce1b7c5a2442988521c320edc38f03b513ae47a85710e560db408e84eb0196036c376882d16fa246a275c6ed0e5a13ac38645718046043425c8405021a15c248dc82d122e14344bb8840922f1b845bd80090382201445a870491eb23d4386882d16d523d6395802306da047404586ed09d61cb2045c10d0286050404587e4827f043409f44298e56202459386d903b61cb209fc4b9082612dc25084290a36066c09f48e5872222d20edc1c10a1a0f6c52d83d50a5a1d740ed481f810a14b213fc1c107aa0d7c1ac834711720c3c10a897e843f0c0c10f881f04fe06a448d46b191ea17f2275ca790a1a210441183bb07722dd435884e911ca2b8c27548e58a1a0a142b185f88d630eec18783cd16ba25fa2cdc60d0d62166a41bc50b1395207e1c688b48ae324d41c243c7870606660cc8571078d203606587a581b61e92011c0230e5d05e61ea83d301020be449041318c1e193c12c402382f2008c40f8105026209ce3b88368824709143fe40238046048c13985070a1a1ce408684c9082612f2139c12300461cf458180ed021a1ce41398737099e2b7439a427390821ce20a7c4ab0bc217f447285688247048c011814f01da043413989190e621ca456e872c829f048c0a78273899e1caa0edc3b9010a20dc3d9414f829e141c0118413097a24620a7c0230e62048c0a781db04e62c9436c8b6914b607040b783b90a5a1ca4396845d09d72b7c51b42738e221b5438a8407146e16c42da882311e6205c55b41db89861caa0a7c023082605e413984d301b2076c48b80a3029e13ac406491781b2076c48b813d039e2034476872c922f01143d2c7e30011076e02481db027909ce3f18b3d04e5048e3d28123099203b448b88410e59048e3d2812302f12036406837e824713240278487070a098459c8b6d02452ce659c8b3d02791e96243802309a604341c183b10826233a178c5fb0a1216c44ac4273821a0e0c1c28b3905e204f402487a500e105e6393872f0dda05e4139882d0dbe2e045bf8367075222e45c1c3030df92dfe06580db01be00244028b7e970320b436c46df87160d9c06580db01be002436f880507221c0a5bfc8b906061c0a139c179004620b4139850d108225dc5bec38b07521bf436c81c1116925de076836706ca032c06d80091046082446f427392ee1cb4086838507060bc413983b104120f541e9836503820c0c4e2497787160d9c1b2813112ed2dee37080090722201438248cf919e17f25b2c3d307aa0c3c4904b5d8c7603fa5a7cae3050d05e60bc8726960b28dc2b085e682f31cbc0bc8b7b021a03b40118b4f0dee1bd4582850d099e2b743784b4f96f604340768023169e2dec086817916ca2d720bcc1790dd92d3e38b87150a1a12c442084070e26133c388417996f604340768179075a2df45bd81350262140c5a74b7d8e5a2464561c8410e5505e6011836d023a05e456186fc96f7207c3974b71871a0c0c179821f116a284c1dd828700f701ec4904b658a1a208c1dd86d9071e22e41878b6496bb1c5437081c1071e1fe445c83d515d62d72091c7150dc2048c3a54179899e2d240bc870c903f2dc440f8b7790461cb2561c70d0e622464396872b10820e3452d80ff0c7a18ec5618b7696f30c241ed4b7794b617fc1ea85b5039218c25bac3bb0a1a22dc420852b155207245b9c63b12fd2dc61c2802307060bc426484130f4a0f1a5a9c70d16a61caa5b4c1c107aa2cae593870c85e70e3418183d28047008c134838507021ed40868137165626340fb405384d20e1408687b507020f1c17981f680472da439d805300461ce42868b6d01da0414098884106d21cdc41183b1070209b427f8009005a128a5b6c8ed07052da63978b6916da014a5b7c50d10812db64b9813116d70d9c1c58b4587521bf436c81c1116a1bb24b9c38302b20ec436c81c1153625cc1ea4023821a0e1413784c9168a008c1c14a9b81962a6a5b4c82d00a504ee277813a9103223439c40538e5e014c4408b678e5a2236134888d10452d963fc8aeb147e186240bc1bf102d014e02987268d531aa435c84f3088216da5b1c405119d2d865a5873480a7014c3974b5f96b6) (ReplayFast.packedGroup 6 0xf1e1288838870b089c34780b1018a09ce246819982661562063c021018e07040cc86eb0de60edc27783d907aa1e8429783910a22274404280690b8a198418c41998e56031c40f83b70382047427789c30fc60f643d0852f05fa1444286861d03321a6c35d838508c9031e36c881f09761fe425d881f076e1dac25d80c7103e0eac06b811d15120dac2868511076e084413983c7061e0bf418188630c621c1431e8807047e040404880088977031c40f84bb0de60eac06b83b703b62a24283836b04220bc437b814f0e890bc628585fb12ca0bc42d8884310d7072418483d88e8b1d1437844e58452139225dc4bb0e551f362f18349069624f42fd85590b0e1f32431c37706f624f412685fb0b0e256231bc28513ae00fa25dc11d103e031c1db81db0c6e2a242838863029f103c0a784ba90c712940cc8730829f03b40a746378e520eac06b86368ed7208c3a540c7903e1ec406386ec8e2f18e408040c7903e12941db81db023a06640638731081e21b40a7c92306f5031e395881f076e0474252814f10d62d341f980c70e2e17ec3b5824510c521ae1db87110fd6089c34783c7016203141878adb10bb144454448438b36213240fc0210e35076e39781db0e4d1fe636f86f48f7f0e3c1ea41db80421efc0ed872e8fc70c3c0de83d88bb70c0c1c883d283b71c9c0ed86ec843f06d457a41db843e1f8c36f821f0fc60edc01087f909a61d2c370841709de07040ed89c30eae0f64297857905ea0c0c22c87050b3e24142ed47f989921f8c1db86d90382270c1ec830f05fa1fe43a084ef0f4214bc28888c08ff31b643f183b703820f64187872b0f422d442888af68c6f0edc31b836a8fc7008439086d7038213bc3d085110a1a1c8c264871f104e2d4457b421f8e5e1c9c010821f0f7f130c38d87b18dbe1cb210fc21f0e5d1cde3e08744843f1bb4393802114c220b410f870f0e6e132441187388e6f2d8439b421f843e13245bb47a59616102a10fc21f0e551dae211842104f6149c1ec471786f617f4076850714320e1210fcaab043e2d34388421f80421c5c38d855f02aa04745a6821f0df2031c273876b151217ec4c083848ed716142cf89490ba621ac31bca89042209ca063c3f31252224c2478217045211f430a8637018d1c5e0108717082e132441181db83b61d5238bc0210e36134c252876a829f053c38b8b4b0e8d1dae08e814f0e611da64e983b70bfa0edc1ba8281127a0c3c17e85fb0b0e24aa3acc083124112a612885fd15e61da4254475384221562091c3b704a221742fe8af30ed60d241a5818f0b6a040431c863d0246183a3a6c081103d087e1f9822313d228ac494855909d21da410f85fa8e8b0fcc494855909d215142a387690d1a17ec171865104b51cf61ba837701f62b6a39dc5a3048a15ca36fc50d151113961fc8558878f0f641408287036a072412686190c4600fc0068a0c870b0fcc21084230a4a14841ec827d125109ce288850b07e6156449485450a4617ec33d83d9144e0c3c316421f849a197a0edc11d03b6132439181990de9076e38f86f103330edc0a7c25110ba2bcc3b5834b0bfa16d428881010c7218f451d81238c620c3c4eb40ff821a022c3f187be819708ac1af402388b2293a010c0cb0e7603fc01080230246087c440412381961cec07f80230e7a048c027873508261e1c36f4123804603fc010838501961cf439d81db082a1ce4286814f0e6a1d64272873e819703fc09180490042008c13980cb020a0662139c0ff0246008402280090fc604bc1394123804203fc01183850286048c1e3857d0ee21fea1e3c26907020e1410f8143078e1d343a287530ee20a543f381470e9f029444b43c784d2087c1c08385028622343a587430ee20a543f38147014a035c44a86e08287037c1b4892714bd048e091802301fe00841c281db082a1d6439783c70a1a1e940a1874e8f4b139439947598afe1f4a1e3c415082e0e143aa874b0a8620b413986e1014a036c27787d30012125c2bf81f909220fe44b6875683b704343d2808a82871e843d841238826008c07f8021070a229409187590e9a1d143a9840711f203b43d281428247008c07f8413114a008409181db0a1a0f1c3a787470eb6116c29484ef0f6320b437143c78f0e13943a441db8eaa150c0ed4385819604140a1412382461d543a787470a1a0fcc42087d101da250a091c54303b6143441681230dba1e843a041238f62032c09181090ffa0c941e3412382460e123d8c5a502860c9408287fd078f09143b8829483b71d2c3a183f30ab2084441686e1115a22520ccc7e50281008639780ff0046076c0cc80211101066638780ff00461cf40cc84150e721ec436d850d029e1cd409d87370ff2041408483c713421cfa3fcc04f0fc6050c3dfc7bf01ba00223d8c50d029e1cd402787b101da210440587368f631ec447a4199804622943fc81990825076e01180ff03b62d9c010c269021a221459987e3004200223fcc08b01921fe21e3c04f0afe0c94428884283b71c3448b83c703b51ac62bf86b083b7076c02c86e283b7076c3964843901e00220edc1db0db10f1e07f8917021a008c421804f078e051248bc0ff1086013c01187b10ff2202c02787b10e5a1434395884101da23d63f18b3b0285210e0118413114a1cb42868731029e1ca20ccc023009e)) (q (ReplayFast.packedGroup 6 0x4ac09481030c7219ec56882a50b2e0b0202bc1c70a5617dc286852f12960ee41dd83b712fe18b431d86510206227c09480bb15a2015c181878b083e25a420e848f054a153412e4057838e0eec1dc862d129614ac28683b712fe18ec081889f15a202ec05b81290c56189c30e869b0ca217dc297895900ae0a942a682c10b2a119401d841f083a123c12ec5650bca0974103425390ba07c424684e714e218242df84ef0ce2071c1dc83bb0f9a094c187848900fa04ac05286fd06d608e437644898f9a19c40e381f107760ee424684ef09ce29c430485bf04a60c3c1db83db073619a4337863b093a0494095896b15c61434081809908fa1a72187c6310ee619ac1cd83da84a719c41878671038e1f3424684ef03e20eec1dc86310cd60e6c1ed897f0c7613a41db83110b16049409587b304a614b428685450f92040c24480990bcd162e338848d093b13a405d80ab04e5123633881f10f9a0bc61dd83b7038e252c295852f0a1a0bc405b81250256040c03f8b7285e3071c295850d0a5e252c1dd83b705e201fc042812907b6040c1cd86330c710bc60e3852b0a1a14bc4a583b907760edc4bf86310c7619ac081839b02520f6c12981c7093a21b2129c61d0d361dcc01d846483e3123433881c70f9a0f541ec81f105e2094c1c8830b0dc90bc641b84ef0cc21b92129c1c7106e19842c541f18ce2071c41b83d907aa07c415c82f90612238c178899b12b2094a0f8c5bf0ce2008424681f110ba1f342c584e70f06280a2c5c1c7106e162c2e2852f0dbe02dc3de812b083e16ca246c6710f9a123430481c707b220dc44284e70bea2204330894e910b071c1ec81550b16220618587328b17071c2e286df07b20f542fd82dd1141123642e888111ea19c40e3827707aa0f64442878310d60ae417c85fd0a2217ec4ac858b0ab612341fc878b02551e0e0e383d904ee16fc2fe85fb0a220b743b988470f0604aa442c671038e0f641ea888111ea13a413b85bf110a21ac15c82f90bfa17ec28887b30b160fcc2aa4885838e0f642fe85fb0a22148416e8773108e221409548f58ce2238e49485bf0dbe071c29785c5106e16ca460c9d10ee5220644086ec861f0c3c01b82868b67119434b86950cf616cc315488f8606046a440c671038e05543e6877f07b20c0c17e830f1102223c28888a18c6219ac1cd488f8b7e14b42328697111b18cc1cd48818ce222042fe85210076223c442c48d084d22060e383d9061e0bf42df85c50a5e18ac34a892908c921b61dd83b7038e2a0c295852f129622c4286846112fe18ec0818129024a00343c5466187b20c54330486382560044405485d8f9a1c32178c2f10bf9210e30e89590d362c8241cc2e10acd20ae55985f8903f27ac092480b892e14bc095807f083e119402086258c4a1a6a400c66907311fe610e87748f9b050c39347a395c604a2018c03102551dce3b983188cc30f643308511133d0e164cb877482871cbc0a183850e551b8603e800f157d0e1633881c711b61dfc492885911420f6c1db827d070919c601086c88cbf1a7c1ab414382861cac01086c90dda071c46d80bd005e197c1db8ae90fd20f6412286708cbf071c05e88a111b60e1412a835b043a1b841dd89b10cbd1b8605e835b043a0954450865f13c626c232fca2311050e162f28345068e2c4444183f90c1e188431c804100c626d457141438042050c32f871b0e5613a41c2465f8b8a1b24530872b038e252c36f892d042a2bda0a1c0210d921cac0e380bd11b6255c018822706b61a7c0a189e315ed076e28585fc82870ec41e68a1c818f297456c8ac6812700e456d40218e5e1c9c04981db018e197c01087cd02861b8436c83b70f45050e5308a6714c217f4283890f0285024e01081db0126197c3e6870b076e1fe43d186d48ff3076c32f880a8f9b0e2c462880b16551ec60aa8b2a8dc3036441540938dc2207c1a183b706b22ba45288a5b07aa0f4c570809303920b640fd80170ef11b8632f81db10162c9a32fc81f03b6130c3d841db8e4e207c0ed80c70fb20eac3e641db83b61c322e2c511168d076e40f81db0f61094e2ff896b0cbe087c2e241db903e0edc12981da8dbf07241ec80850a5d09560628a5284a71cac3938255018e1fc4129870c84ab207c12980c704aa0edc36f87150e0a206425486e08f431dc41b14255903e094c26483b7018e09543d087cd876e1f641c583d503821b6239bc7d71681095625283b704ee04743e6882d0df21c441f98737043608b412a847d0126124a3e6c82d076e0ddc2fd85fd0a16178c37c87110f9a0fcc2aa8845057a0adc56347cd8f9a1c423d0c6f909521b52129c72b04a61c9a3a2c0b11459095630a860f0c7a040403380630859094e12987b1103d094e26484a5103e0954117872915d2294408e8253016211f44d3425595d2294426484a506860d6c06280b10e520474129c3b710ba040431c863d0c76183c342825304aa103430c884711c513ae11d8233001112a60e0839107a9086634f821906ad031e063872e82470edc254812283b723dc33b40c7818e13ac0ed8745096e1c3a3a2c0c70e8a13ac0ed80210e3a0d0c53b80a5164e0d623b5c2790f9913ae01080c703b61c6c1db880b096e13aa3a2c1db1016031a330cab30bf517164cf83d889770eb440040db81b626a2063c0c70e4d) (q (ReplayFast.packedGroup 6 0x172c03f84f0817f124c035407980f202fc0b4c6d9075605a203cc0790dd902fe035807903721bb43f886fd033a2242044c06b0c92015c28f87be80f301ac08e8487062201e402b8a6107b206a405f84fd011102fe035831107b206e436b81b1135a2574568825c80f301ac03c805700d60c441a7811d090e0ec41dc80bf0abe0d0401b82470db213f404481a90eb20f6a1a0c36d13e61b7c3288706848f01ac34e8796817f1cc403580570a3e1422035c5bf017e015c364824700d60d0457482450cee03b44b285fd0bf6141c2d187650e610d062df80bf00ae147c3d886d906821b24410870c8ecb24cc0fb40e181c21c2a123c2470dd90d061c58764848f1ec402b851f0b7e02fc2438311135a0f4c1ec81a9135e01ec14382110fe60d04123870c86830e2c1a086d88fe720c404447d787221ac435ac6ed03171fc437e406b80d61c6a064c18b0bf901ae2df80bf0d9201ac4b287310bf6168c134885f03ed01ae3d886c900ae147c2df80bf07961ad43b2838b164e20440ef84fd00d6017c0c1817f019228023b2c3d3060206260c485fc8d6b1ec436485bf017e1f5c1e9870d071620b43b286b48faf16fc1888aa7105a1b423d8c6c90f6216fc3e880bf07a6016418586fd0fe21c323d8c5bf0d921f4405f87b107a51f460aa838b0d6a1d9435847b186221bb22d9c3a90b661eea0c4c3d507a602040c4477388f225b23a9c04f0fa50e262be83888d630f2c3d844958b4e2a3221dc6010ea50e26264843a809b0134358431583ce27fa177c3a10fad0b2e1ce8af0848f0c441ec80570a3e089c4f288e7108e0b2c1ad8255016226bc12342cb8bc60d1c4d784e5048d08362f08494817f0edc38d80bf041a1b2436c805703be13f41dd83b905960f341d888bb110e1cc439685ab0b960bbc22c89a10e52141c268853885971b2436c882d0e1a1b2413b83b10629083605f80570a3e1b2436c86ed09fa20b40ef870d16e21bf41d8806b875a0f2c02f817f0306219c06480d50712054c004806b041208341654759879a0eec1dc83b712fe18c4328866b07360b043b946ab8162188e1a38358817f0edc38d80bf0c450c5645d88870e621d6439640bf871e0c541c7897f01860d6405f883a8c4705541dd83b90762015c28f86230d921c343f8848911761bf435a872d0e620c2c1ed81bd0c561a542d582ef08c6172a311c6ed0d921c341888623037a23941ed86fd07161d92311c3b10d92221c396831107760ee41db897f0d560294311836707160f6a355c8b709da26543d946238c76188c06080af02c22aa430988a911f227dc20d803e862b0c540de83da817f02fc35583588f7f17f44dc897a8eab06e43df4493817a0d6442c85e50eaa006c249479d817a049409383cf0f391ee605e81b9071e236c3cec35910b2003c3aa479194760dda0d8c64900ae147c4bd81b114291e0e0dc80b702491d662d5847907760ee41db80570a3e1e0c06280b101861d6418a897f0d3e184c2a585e68eb31d641ed4755868a1d523c1c47906b20d7c2f18345068e159c12c89c1092519260e1831507b1091e03d81cd048e184c32447598eb2172a03cc31107b2070c0d881b900ae147c2fd85fd0b5e13c403c825d042e2b4234ec3bb07720c441d883cf13e600dc316863312fe194401883b7132a1a741cd87738446166458382808d3b25fc1d880b7024a03b41c482450502085c309894b09da2ae2330c6610bf91a6e48081288a1316ac18885cb12ca268428483bb0d361a744fb82110ee60e2c1e78ad506d51dce504879715f213c212ec1b104b91d5634f8abf0e0e2c3a312c03f0c4a118a3a9c7470e011d3e1c586b50e8f13ec439470989fa0eb42fa418983122482383c1b113f91b7e4fb89f48d57006c34f434d941224941a688588d3b0c444a88287049e1a6e01b803b0f39198650983d503122d921e0c57f064a0f041328296878315fc19283c100e1189e13082968b671f1415a42e98afe013c268829b053e0ba41928791021605122c5cb330fce0512271c049028d008e1e5805709121d1c20a875509a2013c178875b105a1fc4371870709c615342cc80230b99153623c87d1091e127605280c1015e13b41b481330ea51226263810d101a022a187c55f00ae105441687f1093a134402782f1061e17ec28485fd12ca16c428985170e121b9424487b2861f157c4b2830e893b1d0c36e87010bf614242fe85b1125612261c881bd09111236396848d0e9e0da2246c211128d122618483d6861f10543ab82f18afe1ee2177c4070b562aec2e5856508be15243d942c18446226a15ac7710dce08fc50f405780ae1cba12ec1c30c5907fe0ff85e680af0f2c24387cd0e1a015c1e580210422097436486ed038e1fc41b483650dfa02941c583ab07b61b6415a87f284bb084436481c706ca1eec1c588b50df9015e1e5848700ad00c605d803084a71aac4dd41f1926e114c49782ef0ef9015e02b872e80f30a1c513812109e1015e42e80570ce21f341c583ab0db213bc05b81c700f212a41d8881f14c101e60e382f107a9015e0f8867110ba094c02b84ef04ba0c0c03c86d884bb0ab40e383db04ba0d9c05289570d6a27543eb86ec84bb071c1ed84e9055a0ee41dd87b30d6a28ac03cc1690dd9015e129867103e2071c1dd83b7129620dc295852f0a1a015c184807f00f2) (ReplayFast.packedGroup 6 0x820c3c187163106763d682b4831308bc54c417d89d209ca0bcc3f3107d05a623a887482c30d0c38d415f842e183a0a7c22b1579048e0e18b0e814311ec248408184460a0203cc18703f9015e05080570062020409187330db21c3403c885904561bf2040c08102d2048e05081b90f060f5407683b10706298205fc97f0e0e2de2040c0a100ae00c42438123017e053c04086d8829f02840dc83d50e1a0d343764123823a048c37686d90dfa13f457f88b4824706e41ed8b830dd902fe1d480be8143015c01880a10716067405fc7330c021d1a050c0570062028437286010e9d028602b80310e6613f41c58601129101e627e807881270844426408189fa1ccc03cc601097501ae4ea86d880a71cac011c0230062127432486c900a601ac03c838b01021ccc300809309fa29c2049c06b0db102061c582ad0dda2d2403dc7c50db2035c3d0407980d6127401180530c92147c03c80310ae101e6035849d017e1922035c49d0046014c3eb849d0046014c0188079039a127401180530d92192428f806b00f618041e983d505ea06a439484710afe0202035c6010a3e01ec37884d108e201aa040c909102501ae1ea81a900d501ee01883f302be0f540b0834e80f30f4c1ea81bd035a2302029c5fb0e36048c01880530686089c574868f04aa289c12480b1122200042f386b70a8a16da029c5fd0a0e168c324851f00a61b2438d80790cc20e2c091803100f605e43ad84670e32053c37284d101ae12940ef84fd0a721da40be82450142209421584330ae501ee33080790102048c01883f3108a01ea040c24d05fa289c1ba89d70736085c1a5866c80f716dc44686b280f3088c181828107b20a1c12689af00f5014e32486c90bb6020409185fb0a3e17f403c838f00a501e62d180790bb600c428f85fd0a0e014c0bc8093029d05e6300817909a211c429f81a907b20bd434e417988761c420a7c75b08ce1d5c268814e812717f43f1803108f2145c4de83d905fa01a431686b70b6e15142728a3b0bcd014e3f1803114260f540d6863100d218b435686b70b6e11042a2851909ca014a040c0310e4a0ebc37d86010e160ea43a340798fc600c41f9815f05fa17ec2fe88450b6e1ae430e818f0a2a0ddc3b5837a80a728ec39e40238d92127432481cd004601e4029808102f20e3404984710cee1b4417486d282f300c405f86df012502fe1e9851f05f20622040c60100620fcc3a28081071602fc2c885f509ce125c2478355122102fe1f988a306aa01ca040c51f0101014e1c7805307a60f54355822f037a06b42fd82dd165901e630083cb044e0bcc0298079017e024c33b8b268127180436e80930e0102fe17980310dbe1ca203cc22707e6228c44c84690b2224441c584f7091d014e0618b368047180428f83190046014c36a84fd09761be45a4817880a70f2c41686d10912014c3718415091a01e436e4053905a014c36840238632008c37484290e221344238857f009e02fc3ff8247087e0974016824288530fcc0af84290d620f52214c0310a3e06f40d68161069e2302011c6010fa20f4c1ea81a90852008c268847100d7264c29f40238de210ec24482f90e862d6c341806b0816008c47c80ed152910a6018851f02c20d3c2d9854d09121b9a1a7c1ad037a0fcc32582f90d760d3a18cc31917021c3218cc0310bb6191c18c86b10dbd0c66300851f0e220fcc0af83190d620bf41f987e300620f5421481ad0d060584206834f869e10820b0c3f3112e0584454431984ee157c2c1831882bf0f4c1ec815f02c6125a323c5db00621bdc32385db08760fcc384873b0a9a1294086819d07aa06a42148683081a2c8c0a2473b898e1532384c3a90f762bec1b3454d87e6153438246478bb600c432386f78fa21b7e23884d10c020f4c1ea82f5035214fc28385ff0b461a764a785dc8c8f157c13b86010b0610ec4a3831904221eac1e9443b8fea10ea18cc2f50a86229c4a3859104f224fc2ec41cd80621cca040c3d307aa2b9c040821d045e08ac30586470cb60734033831882f305e44d783d48c97229c15b89468ae317ec1e983d505ba02044d783190c96073224ec72b093a29821d7c0310e4a030c1c783af0e3e11c41c7857106be1bac115857f0ffe1bea24ec03107621924364849d0e661c3430080590db213f425d86770dfa2d24394822b07e62b9a33bc6011029127641685090db2127427d84d100621ccc2388601105a1b6440188130a6e1bf40d4850711ca2a3c376840500f11276394876d07e6127444b46498796008402b86cc88d3089c23485588a131b24278c8870e59124e1fe849a88cf1d0401887488847039440e440181ce0da21e6c44f09450d3e315869508cd0c4607c83108683038c0c1431195ae2332180c3010e0d0c3e1fb842285e303e42fd873b06f50ba62bf87fe84bb15fc192880e848f075c32e41b181ba10020bdc10d152a104a0a1c02d001102fe268804f05e21fec17484148127167c3844089806a024a03fc44f02f5008e01186f680f313442bf875280d7015c244848d061d00c6035803100f202f43aa808880f301e4386403180f201ac24383cb07620eec1dc8a610e1a02f40a180bf0f721e7428f83cd079e03b446d807f0e6200c459986ec80630eec1dc80790e1a02fc1e7806b017a277c113803114fa2bda03fc5ab1342))))) (q (q (q (ReplayFast.packedGroup 6 0xa0410b8ab50c261d6c12e8619024211ec4cb84e9023e123c4db837a824326fc2d485c881571d6c12e8a9705fe09f44ce80ab0242265c28982468243047c090817d06f20dec295819112991d6e12e8a97140e1d6c142821705fe1d9646c8ad30c59097601b825c815702ac4cb85130f651d6e503828705060bfc189824911b22b3c56d4759804214fa27ec8ff11c2232a233c49309f906b6233810d035a1f923aac61b09da1a4a3a9c48f092e11ec23e80c11222086c3ba474f803600641af474784560e34573470783121c1c587861883c7078c038473192fa14ba332c22d07ee15621fdc30704461664121843f0b9a0a1c2ae845b08c200441fd8665085907b647f81ed08511cbe1f483eb03b21f72121c59904460c1c143855d0b9a2b94008841f048515be208856e8dab0cb443a46ad83b207b403846a189e61834350467d87421f62338c4770a7913f623b84fd1479182608681eb028a012e02588ff110d181e1cf881a8c0b0fec33e868c8c0328e402045418cca0fea0d0c1a10a350b9e03685810bb90b46237853285570ccc2a0411383da23fa003c38b164e17d416982d10042263c17382ab000e044a2eac30712a9174e27f84a283ab07544d144f588de13d429a45cf881e1ab22a0c4f90be90fd60ee83f482a715fc0a9451f89921cc20f3c1e70da906b603681ac8363133c0d840218c060082269c51f09a5135628f84d483e7147c0f944d98a3e136229fc51f0c11146e28f851a8a7b14fc39745398a721cba29dc53d0e5d14de29d872e8a6b14dc39745338a821cba0f4c1e90e5d07b60f6872e83a7074c39741d783ae1cba0ecc1d90e5d07ae0f5872e897f12fc39745318a6a1cba263c4c70e5d1316262872e89a3134439744fd8a661cba23bc4770e5d13ee298872e88e711cc397446f88de1cba27ac4f50e5d13e627d872e899b13e439741df83be1cba0f1c1e30e5d132e27e872e8927181c397439b899a1cba1a0c6010e5d07960f2872e8667181439742cf89961cba105c72f0996124a010c601004107d62078574831b00ec2124153866e23ba089c15300e202340bf402180421c9a05fca3f0ce500860108b270ce200841cd86d880431cbc33881c7017e06343e685030e5e008433881c70dfa0eb453886090bd2017c0fa82f50ba60ccc2e785d507b215bc22b83b114c2044c1fe8410831b1f34281872f004219c40c686fd075a29c430485e900be07d419685d50dda115c1f882270f8107d602f83ad0a0622f4167877d041601b403781f50682240c0c1418d838e02fe1c68a5b0efe0f6c16d818d017d08662fb852a831b071c1c683db0612063405c8219157d1cf61ce83668dc31e3c13288770fc115ae370856a833b0ab41ce819c822b103c08a446b8afe11aa121c3fb0486118a271c1e709c5157e2be855e8dc707741f641d58dc60754427473b87fa128a398c40f020d1c2626085b288031eb400487710801124e27f84928e0308ac3e346ff91fe242a37dc78f02891bde1de85af11e21faa07fc0ff082612d2373c0b51111053e2cc814e8dc7268c1f483c30f1d1b86324804911fd032e1c980ca8dbf0f841c387dc8cff16ac2038aad0cfd0a6e134829a852f0a5c13380708dbb1d1406281328db7037c1ac46d5866a23ea369c40913911ae613185728d671c7436b8a470e491ac628889af0a551ab626084b28d3b0c1c2e4467f8b56247407688df12c90a6e14d87308b17162c39842f185e21cc233bcb3f0e6105660ac87308cc32cc4398464b963e1cc2324c8bb0e61191e594873087130e243984611952a1cc20fbc1f70e61170e2e187308abf184439842a185421cc2176c55f05d9188e52087308b7b284439845b9941e1cc22d9c7f70e6109ae135873084df09bc398426784ce1cc22b6c56d0e61098e131873084db09b4398440f881e1cc22d6c5b90e6109a613487308af715ec398457d8afa1cc22c1c55f0b0515e62bc873084eb157c13a45778aee1cc22b9c5730e6115d62ba87308adf15bc39844158abe10522c0c55f0b7915c62af85808827157c209456b8ede1cc203ec28100fa0a0a16cc03b12aa216c16c82828a9b07143d14519909a006c2aa45158172294a289c0f503660492280c1a70a39130e2cc848c893b013c08684670fc21e3a246c22b1275122623083130b9906be22d84df0a1a14b440b81af105504d63c781350fc110ae277842a88e3096c3f54467899223f21acc4c3093d06361ac834506be071c092812b07aa0f6c0c6807d001e2c5a21fc3bd135910ee07a81ab02490b6616c86ba88672acc17d40e781ce0d8a215c1af0a5510a61f783eb078a1f72011c05700450d0602d834087eb03644b743af88ba14a21cdc1b9016a1d541ac83db07760ee41a2835f0dc204aa180c97f07aa0c041e94377846a1e220adc50107fa056a1a7c0a90c450a6e027857d053503fe02784c301fd041e08384b882030de41ba818d02010d36096809f14890c660b0835685fb0e3406542f38b421bfa174c3fb0cfe194a15ac503011e17d2139c5ad049e15aa12ec313050902ee05d83f4849b141436d424786260bfc3d942438cfa1a620fec50d0961073623c81cd0a261a343ba868301f6102c25741cd88f2210425580fb0f4903f625684ab01fa2582040c3070101070e1f98970833b06741b241bd84461bba0d6c1e90f1e) (ReplayFast.packedGroup 6 0x11609f800f008a04dc090404d827e003c0228137009a04860b28756809b04fc09b88870762105c20988ce801f04fc026800f0242098409b8163028a04f419b846b07da104c1d881d7009a003c09b8163028a0cdc1f688ff098e07fa0ebca69119e134a022c1d7001e04dc022812f040e1d2409082450ffa04fa103c163009a003c2148137028a01141c183dd11fe12940ffc46703fb23ec0fbc4530035075e09b813f02cb26141c141638242003c0268049051e28f2097c04f09a20512022c137009a003c214812f008a013c0a284cf11da0fb419b8751074e1f540b14045894a04dc007804502ca23fc02484d30289059609b8382808b0114090413782420994026816482430134007842902421f741ee8386808b0134007826504c229a409b8045027a0596084837d10ae01c209bc12f001e013409f878700121d240828337062a28f2097ca91027d003e00786e081bb0fb432e87dc809b04fc0eb8245009a07dc07680dd080e18ba06ec1d704ca07dc09b81ed020a098400480dd026e075c13281ed03ee04bc08487dd0f1e0df41f38071020a04fc02684a5082a098412281fd0e820024235816483fb03b45b7833283ef04dc0eb82650f1e07f2026c1f7026e075c13281ed0f1e0984122813f03fe051432e8105021a0df43ee8071082a1d0c00483e7009a03740b2c02b086e059423941ff809e012427e874283ef04dc0eb82650f1e07dc0fec1b7028907de09f8417026e075c13281ed0f1e09840828109025e1f740388009053e009402185d10ae107b63c784e310aa05020ebc6df052a06de02486fe82db05b4301833315221d220b6c787066504de09b833282cf25943ab4137826e0cd41f0890a826f180c09f8167026e04d41f388ff009215c414f416782ce0cdc235416782ce0cd437f4167893a013c09b813f026a0f9c14a83b1048a208c0b34137827e0f941ef8887026e013c26784d108d60a54122816587420e9c0b28167928a1d5a0b2c50d13421d440b1c6e502761c6209bc3e5027e058c09b829f0c0615c20b1c3df070505362d484d10ae104fe134885f0c4601b4330856b0b7607da090c2950dc2012451e40fd83d2075c038405380ae121c02940fb82e207ba044c1e908e614f2041c4730a6500fe18482f90c3100d613181f4803b147429d401b88de140429d4013873613fc3c9400f86461e3a005c00b0dda208c1db872710460ec41db85610026002c00786c90e66006c2bd801d07161db41088ae10e19003e009856110460ef41df83b70762143400781ed08c214b42e681bf0e4e00fc01a86c8807f002c37640358db20e9c35189e0803b180c19b878d10ae0a5a00dc6ed036e1c9a00ac6d30a55002e009856110460ef41df83b70a1a002c007813f062611841b985cb0b9a2104256858708fe185c353801c801f003c4b088f3156628da007c50d035e072c550400b8ac2208c1de83bf001e015400580690d6e28dc2c385b6801f1434009856110460ef41df83b7001e04fc57183730492210425684b1090211fc51b80150d02102c40b83af0fda1aa400d861a802b190431986670c1e05341108017002a08941ca801d010614ac0b384f2803b14a429681bf09e5003e2868371077a0efc1db89670c56196c01a800f095a03ec1b9801d13ae07fc307400f80d21adc315865b0cce18cc32086190a1a11e4240847f146e085400e814d0b6e1634123800f050a2b6c00d8221002e00542138395007d003e240847f001e048201fc16d0a4e059a01ac3bf077a18ac32d861f12ce0edc286896101fa07f424083730c6e007613e831b0442084c307400b8a1a208c1b880130ac20ef41df83b700aa259c31580690cce187c32d86950d6e00741bc8283050203ec18d803512c200fc54788f3001628dc2db858d048e11940b182c4806b143403486b7006a183c04484ab0bc228dc103858d0b6d022628684a7083a14b40e584df0cf628c42fc401d90460ef41df850d00aa01a435b80130ac20dcc42084ad0962120423f8a3712c216dc2c6801c80ab14340f68b4e803b208c1de83bf076e1434044828703da259c3158adb0cce196c18d824700aa0b140b2801d0832058e29481630a59091e0e580b389e614aa009c56110460ef41df83b70a1a03e41b884ad096215341bc848108fe259c4b0862b00d228dc319865b0d6e1b8c01d8adb10ca2acc12380b3002e004c2db8397050e16342c382c506351b8e28680f910460dc41bc8561095a28dc1de83bf0a9a01a435b865308fe178412d81fb156616dc2c385568ac3208c286856101f20dc425883790ac628da2b0c8230a1a1b8c12885610eb60dc62f2837109591d6e3ad83788ac314342f0856109551d6e57785e68dc71b8c23c88230a1a210453c8371160915862b08a368dc7208c1db83b10a1a1d6c4d086ed0d921c9c39983370c061b8c5aa475b90460edc386872b0d921db406f87ad0eb51db61d087268ed701ec3644769809e133c0a3475b8dda1c9c3a6c77111d11b4e0418528827f14340f6813e8b53124c0f583ec83db14343a640e7900a039a0ecc333085207b40ec87dd07d1039e3d68009047e039a272c2170505091e11280b90fd108a607c80f50c32236434186d2841b28ec3c8837501e20924307417d81820fe410684e48243184c099821706920924103411f8452254a055ca970156)) (q (ReplayFast.packedGroup 6 0xfdc1f981ff0612031c0fd884d0b2e185c3498ac10d4e087c05940c7880e159417188f3031e1d7c063862d0c1e28ec103c4811461063e203856505c604240988653090201a4257818f161107fe3fe8543080e159417188f303c60fdc1f981f70b2e163442682c3043607fc09884811462026425741ff8ebe0f6c0e48a9283ef185c34986a7043e13cc1eb81ed904e2ae20f1c5430ab215541088223045608b410d82b7057a165c0f181c1038e07dc33d860f090601ec026840711e501ee274848e809b07f40f6804d0f5e1b1a026c04d00f62064389407b965e1c541d5807a83fb1bd436186d1165e1bca0f6c02d03d907de0e481b50c5a07941e941ed8d9a1b1421186c081c3038437541e9891e11f423d877483cf00b437641e585ca20e20f1c5430aaa156415e82b707b5077e2a187ef0aca0b8c4ac41818b2e0fcc3a940e383a6078a01ecae5007901fe0c0807f01c61ca20d0c71f001e1bc20adc30d1091038e39580e30e4d050e28181e681c72a7c10583fd0dfa068430180e311ba03940a140e38dfa068410583fd02b62a7c28184a30c06029407280e301a200240ef87150016192c38541df89861cca0d0ca9f04160ff428185f50b221674047849b014a039407180d10012050c2468715001628dc38585a304da0a820a1c1430e2a2a4438c41438d161cca066c5ab08121a1c06688330b92021430e83bf12c903362ca890d0bf101fe0a1872a8027036428180cd03be0e6c00988c300fe2b2a0a1c14303030e9c39341438e4e050c06c8503079a0fd20a1c72703021bf40d08143146a1b1437482230ba9050e28181430e1906860f281a08287050c0f341e58a06180c4a441a1946a1c620c0c72703ca140c20b81e9056a180c24f84a307e2113c0c083f50342219c26c84bd080a1ccc22d842083d31c9c37e80a50a0608ac49d85910b3217d4301873283cb079439341e781ca128a0f2c33303ca140c2fa8449011e115429d80d102ff230c0bf41d791a617d20e5c05d017a292a0dbc9050aed06c613388ee819306cc1df80c88327103c468417b914608443bb8a4a82ef06ec521807d84a20f1c4af8ab508121a04106860f14760b9410b837900fa08a20b6c5bf0f8615fc2ec4167897e127a064c0f5019214440c9416581be1da20b1c3330be9054e2e382dd1191050e072837706c6181c0a1414d8bea113424d400d801a005c141414586962bb209fc48b0bcd04862e481210b8d04e61a58a28826f0ccc1f5408983d6134430483eb078a23fc28e8088826b065c03840e9898203a2097c2cf097e16142b74121810a2322086c5430b562a942aa84190b8d04262b2856905c60962082c35715ce0d141a3874f00ed00d62be803481ff142c41b8a3f002a1ac40e540e9881e16cc25981a50a35037613c85c8819b077c1cd84cd0a6d022e58980e9093d020e29d853d09fe135a026c8b90db10126263808a808b10144c588f880870fc42aa402d8e5a00b4264817b09e21cb408684bd034e146c013402d8e5a2294396885f04d200b40458139035a104a016c4f10e5a04340a2804f0092217c1328269005a01c2013c4f10e5a0434263885f04ca09a401387e500e204bc016c1a7082624c2013c04903d20512007c1b70086217c0078027026e0414016804500520022022c027024100b602181650fba0a74026857f005a0114013813701da04fc43783b112ca0332026c00f027e00b40228027026e03b41088b6f128e1d0a022c027008605943ee829d027e01142b8851d03ad0116007802703d6051c09b8105005a121c0228235120e0ccc0f5814701ba10a447f817701050116007802703d6051c0148137020a0022013c043008a05ac0134045826a010c0b287dd053a00b4243813f008a054c269814d08ce124c0fe88fe808b010c0b287dd053a04fc2b884d110de0ec44118166804f04d402181650fba0a740168487027e003c0228009005208ec02680ed004e23fc0a684d30afe03345b7868b0e0903365b78756804f009c21884d308ee15c2022c009008600b409f800f042208f4014823b0e2a013437c80ed021201143ee8711053a15fc44d8718808703341be800f051209943c783e70bd60fb2013c02700850336132878f0706033421483b1027e180c0d840cd87060f7c132878f134a0134007836100520a2414687da805b00b439581e70fbe003c09f80ff02c6033411e80290476013408487dd00e20a741be885702da1c54382868b0c061d5a0f3c00f0412190c4074165878a0e1a066c0cd0011058e09f80ff082a03343ef878f099e214432e80090fba203a016c13f001e058c24e857f005a05943c08009027e21bc1d881b192ca1cca0b2c13f001e058c24e857f005a0a343a5875102ca003c108813f109a1664381823300120414476837e82cb04fc0078163093a15fc01681eb025e04143b8800904660592016c415047a00b411d8165099e06c4223843682cb1d44389868b0e05058e3948163001e0a34149813f10be15c43a5878703d616a424988ff08ee07dc0f34163827e104c25a87290e5a058c1cd816483af07ac2d484930ce223fa0b2c1eb001e0a4c09f85710b52124c47f8477127214ca0b1c787027d033608280cd009904de3f086fa824307b427183c3121501363f0878f0279011620388f8801f003c09f804d008a127444389850e91) (q (ReplayFast.packedGroup 6 0xd04265828e85d715142cb855685cb0e8438642ab8b3a0b941d082aa85cb1c341a082e38b3a21fc5aa40318e3a1c84018872481cb039436c42dd87561b62169c0a501ae225436c42cf814a035c45b84ef0db10b2e1c487228197030c06542c98992013c2bf840f0fa506b6243802380461c9a025c04b035909ae135857481b3036436c4215842a1b62161cae50f150afe28a81cb00ba087437b82bd11b2049e3c58126857b071457288da85770714572812a85730e341c9807f0db10ade26686d8856b0294072888903721b62159c029048109ee26784b6849f155c2aa822d043601da0edc9c501cd00d601a851f0011073e2d58945039e04c412785cb10660c4c13d859312ca061c3d940bf83b6142c05f41ff83fa078c54d8366823f047c395805303fe1c9a08fc4ff03bd01f603e8251023d03ce07980a702490ac635983a70dad0abe23784f514d614ca07bca4301ed063e0c7829c815f11f40578490810f0fe404342ad889a114424d423b87de0f24175823a83ff07fc37e407f855a01fa0f8c1f10df9039e07386fc85531b5437e4007800e1bf2150c73d0df9036e06d86fc853f0cac37e419d833a1bf214bc8610df90a56156877a851f12ec37e428d89d61bf2144c2cb0df90a0641e86fc84fb262437e4279865e1bf213ac95b0df909ce15682a884cf201c37e426585921bf2130c3210df9096618f86fc80b7016c37e4247875a1bf2122c3290df90906156824080c30ab4030423f855a0cf211dc2ad067d08e63be86fc80bf017c37e42378b421bf2119c2d30df908a62cf86fc844b08dc37e4221847e1bf210fc32d0df9086611c86fc842b0e8c37e4213873a1bf2106c5850b71081e01b8304840b13bc13b80b70376055e43187bc82931eb4069874c812b147c207857d006a2144004402d8e3a00b437740158a1626cc3588015132e14ac3208157012a0522101c0fd05a101a60348a0a819b150c2d58aa50ec204c420480cd0d0e1a0c3318a810b8e1724230831684031ecc0da8a9c83030fcc3a98181144107fe2d083a50c060cc40f8895a83fb0ea437e41fb860e29ca0f6c0c5141907962cc86bc839b0d0c12a899d109a155c2a381cc83c7201437e41df90061bf20e7c9a10b56116c230850d0a2218d42a48959121a09ca0daca490819063e40782748287143c0e741378b26116c01d84270aa60d444aa4015947e005431641098206212c31e854b04961a144fd40e186621bf2063c015147e210a059c69303f2186a04cc3a103d604da04bc3a50df9021e2a183f30ee5009e2a180270cca22d43fe83db0612021c10d818e810f0f6c1848027116a1ff42a186650f820fc40c781f900a61cac04b808701a6174a04bc543004e199445a87fd04562b841ab83db068a0c240c74087804e22d420385430aca168c33287fd00720c74043871907b60bd4184818f043621342c8834108de1772043c5430cca1ff41858599109a173410d845f031d009e02980390a86105c45a866507b60f5418480270e5a00e420b872b082612fc27f84b902ce02944cc4027882629841d88097004e1b3404380990d8a25fc115865e813321bc0698a76812f1bd436184b50de5021e36684bf0d9d01362cb867a807300e425480390722070447281e3009a296c043404d8a86026c084804c810f021c17c83090c32194401c81c111ca025c3d98597109a086c1db8258812f150c01c81c103c61fbc2b384190bee14b2043c039072222e2026c4190ac900e601c82f9009a088c1278280809b078c1f883f3016600e417c854303ca0f640e3806707ee07f41e9838d009a00b4070825706f60dd404c8a3b0e2d013636686c502861b0201cc1e307e6150c01c85650ace106420d888f009a193c0fb852f013613cc35386170b2e213410d8259012e031c15d83d9010e07ec316409783ee0f6c52e8ac8809b078c2a180390aca106c44784190ace02cc1fb83f303be194c3288655012e179c101860f068e02640268693013606d40e48618813707b4297404d8a86165c026858e812f150c0ff84850cf6025c04d85970b1e0bf4026c84d05620abc1088b150099077e2a181e307e602cc01c85650832106c447856707ee077c2f381ff0cf6165c2c78679109a0ac41578211139a01320ffc4e109ba14a20efc20314760962098c50b0bf100e60f183f70262088c51583030502046c2b1824b0072107c0ef852d036a07dc54986570bfa0f3c2c4413183c602cc1fb83f3026207fc0da81c9038e07dc54986570a1617f41e783d104020844115804c8403150c2c482bf040a08042f387ef09ba106429441ff83c604241ec80c707a904260ff854312fe19442fb83b70a5614b426e84190bce1fbc101810883ff209c22e81ed89b614b2098c1e307e604c406385b10cf6185c0fb86a707b213cc0f641fb83220ed42968419021107de0da81c90c5904c60f183f30b62185c0fb86a7061213cc2e287b281671ff42a184070aca0b8c47981e307e607ec515854303c60fcc203856511e61ff417181fb0b2e213410d83f70166031c098850f03fe199c30784f30902209c518834b031d07fe171864f0c5a096441381c909e60f64352836f040e184a098c407161212c4240860f02621d7c1b9886b0c5907ee30b86930d4e087c27982191045031e15c82b3109902ce3fe8543080e159417188f303c6) (ReplayFast.packedGroup 6 0x1b2401f870c807303b43844027803a014c267870d00b213fc06c849e803b00e4013801d00a601442ed81fd0e5201841b340518d6a0e4425483d300262202013c01d004e00e402984870e521bb4030836703fa23940e0801300a1018606f82b50d91011e01d869b139d00e60388052804f014c038801d14c20edc1d8818b0c920e443948039004e004c0dc87330cfe142200ec053008e018403f8065031609ec3cf86c907160b740e384a907720eec44883db0e660bd4184857f003a18b40b780d3009a024c1b44065808e0184032805280ff0184029807f00cb0f2c05c86c9099e037c0b2804f0f3e127c0d4812d0b4a0e2c0fe85f10be6055444880650e6502e653081c707aa0e2c3cf407f80c2014c0c58649076212a4038c2dd01ca0d9a023c061008e1b2402981c700e214343cd84e70e7628fc37680a501a6039409289df03f203da038c05309fe21a439640618416014a028c2430e65011e13d8052803f09fc1b5401d846a189a002c603017615e458e800508da02ea002c0030bda180c05d85790006025c07e802f00fe069402385df07c616b403883a100260074002801f00c22954028843d0992280a028c42f00a2041c08580eb0281007e1ff8457003e10e2002c0050c46043c32384d5086a002200ec40f0ada0072023c73b07fa115c4388060805f17bc001401d8f6a0016396800b0e35000e05d85790c06001400e8003005e11b42ce8b1d00fe17d40d285ad089610e402881d504e215d2017c0bb0af2180c236859d005e175a002c0050176180c2bc846d0b3a01fc05c81a50bbe175c19385a3005e10e4028878f07d60ec42fd402f8b4602ec009840f005d007605d86030af2004c004801d08da16742eb85a3005f28dc396401d8176180c0d685790026103c236859d01a20ffc21c8b35005e011c3ea86c9003a06ec09541ad8c0629b205dc603017629b417280bb00b2180c07e8a6c8303045c1f740bb830202ec39441a58af621e205dc72b0026180c2ce80d1033616fc0d286c9116602dc0dd80bb1015069600982d30f4d060630182e30301034607e80d10be9066e27384ef01fa17d20c0c0130e261c442ce80e1012e03f4277818081c3180c2fa84e708a60344494818104220384119405f80be08e20cbc38b03fa05e4387406d80da02061118207152e16644178307010207944ee846313221a644d780ef0c250656105872a83230e6c06c82b7093d061e302855483070d7c1ab80c5068a1dd20bfc167049a17d20bac05f046505ce23c8961095d033e067800882e3101420787630e7105a612689ec82ab05540f940eb82aa03aa030c15500c105460aa815082cf091c36c413583a21b62096c1750db1016e02d86d881ab035436c412383c21b6208bc1dd0db103f61d386d881f70e7c36c40cf819e1b6206bc0d70db1017e02f86d881a3141436c40b9889617d205ac5430a31028e1de89d080f711ec03d408f80221802032c33902d1018e10980da80af034c047403f80ae02343998013000e015c3c2834505fa02e40e3834f07aa0f6c18183090456016401f860b030e064430f80410a5a107c3a3405780b2019436c80570e56001c17c820b0e661ca403183570bc60d141a38123123e184c18040658db2015c39583cb0a06091c3ac8a7080c7001c1a78189060201940318706800f0f2c1c786d900a6140c1c6838b14e21d642f4805f000e14c427d81830932115a003c05f0a060e2c40482990936034410884450466001c14f81d302fe14e201fc38d06ae0d1434f860f0c5200fc1ed83d3039207dc16f89f880a7014c395408d871a053a045c4c10af2173c20785b30a0e03b4296812908b2244a00ac4e90029020e0c186d880ff11d419d406f84260a5a036c0130e7d00960098732803b02dc05a8712803709a408b401386820aac00e859d00da121c27f820b0bea11bc1c5808305ea006c0d4808d025a004c364808b01f6009414783db00fd009604681a905ea17d41c586d903de01bc0ca80250946028c201800901fa077c10f83db0e1e1cd437386ee81fb23ac139823f046a098c10740258932115c132802500c103ee29a849f033603ea009c01b01060aac2ce834100da13fc2fa839b002603f424f826101be23aa096c083003602343f3801d07020e0c137813480370aac1a0806d09fe11bc299853b097e141c28e801b034a0e0c545872681c7168c2fc40838682167403684ff08de00742ee85a30106038c3ca853a81c716b40718b5682330164386408b832e0d340b3811881070d042ce806d09fe17d41d586d9003a11bc2ef857b0dda047c2ee85ad01061b241c587990ed9020e1cd820280db06b4395401d803a0aac105802380461caa00ec341082613e42ce846f0bea0bb41c58583035a1cac149808b055e0e6c00e828f00fe01b42c080e30bba006c17a829107a60e04530406d86820a3c2ce85f508de01bc28e808302e6115c1f887470e1900761a08413055613e42ce85f5035a1cac149808b08de0bb42c188eb043e17742c0806d00de0072045c4bf02ce12e41688171025a022a149c2ab0b3a0d040d6872b08de0bb42c184f90bea047c1d582930bba1604036806f003a1b6c25f82e6803b0aac1a082af073607bc00e429385260a441398369041e034a0d6c2ab03590b9e237859d09f20d04168853503360c9417381ee85f3)))) (q (q (ReplayFast.packedGroup 6 0x74000822b000e00342cc802b0d9200640d08734803300342cc822b00561b24003871b0032050c1998089019603f20a1c22b001a16640a186ef0afa09a401684d1009e1f4c14e84050d5e162a0a1c6c9005724f443e401984560102000c22b06860d5c15c800d045616642ab85470fd21c0400c86f706861a2c05e80b1039a000430a86530c7a096c080401d801a0074160802b0e2204d43898115027b03a438a4115801a0b0411185990a1a17e42d78823022a155a09ac00d060e088c2cc801513ba28ac2ae84430d3a056c0f283f90cb216bc5598959054e10ac34440fb8446003403383fa8057003416083070b321a742d789e511ce2774380801110f600ac53d825f01620ba2015c00d01f60fea00ec729003a1c34006802b01e904560ad85e10956050c4b0402b801a166411585570bc600ac43e86c88057003411585990e020fc4426801513561a042058a7903ce0b2c375401d801a007438880fb01e900760058145000e003400e802b006a1c5406680e88083226c006403581ea0032015c0f50e250076005800d0b32056c07d86e90e2a033400a8067043608b400e86c5019210cc020401d8712132401a802b0039019e0068599002a056c4ce89ab142e019c21640fb801a166411583430fd209540588015027903d615c814e81ab0a8c152877880c300342df898c80a30ccc1d080d480270e842be84c5081e04540fa836305161f4a006c733001a004a026c75701d21d22006c733001a0134028872b09fe279a028c13501f603d40dd8007001a1cac0de86ef1486081c515816f00c21c740a3814b0e6a014402382f7144a0ec44ac85fe829706ec0b78a430e56105c045873901e618140cc414794561f043468605139e222c1258acc80c306ec00580610e7205dc0458734826b0134006814507420bbc1b380d30e5504763d486f281eb013400680070e561b2406f876d06cd02ce3b687d8801b003407d80f50221003636480b3009a19f408e8603000a07541b382cf0e361bb41118a2b001904761d0804c8167121c02980fb0166047407a86ee823b03ec10280b2822302dc0dd84ef02ad02ce026848700a603ec27786c902221f6437780af02fa28ac1b380a51536265c0594111890e014c3b6804c81ff044400440fb828a0014026814501f622bc0a9409d82960272006c94712be00342048997149101fe07287a6809b04640aa8719000e1c3c07e80130c06001453685430e2604d43748223145625e44a385910336013436282070d6201fc421850d0b6a18d2026c70f0c06004c07e8a6d0e2600142a189790b22066c1118947023a051c07f870b009a002c52b895e826b0554003870f0e32180c07e8013000a29b4389815d0422086c116816b0e2205943858429026a0f020b5c22d04360fcc45385910b2e066c0f44165800e1c3c38c801301fa180c536871302ca110428584e900fd0596009800b000e1c3c00280fd0c0629b4389854300b704e430787750d0216c402d415d866e00140098603109a251c17585910e22066c2bf85df0bb211642d18529121a231a0aac1550e6600140a241558e6605141158153909a16440a8c60301a1051e08b80fd0c06268a0a2c0070e4d049e462812682831ecc31685411441041e0d981c50a4e041a09ec1330aad03c609280f111b2184c15d846101362a02061c227018504ee34f8800825b0854122818081af03ec06b8366803b013c2be801d028d049e379800f0e4100762d287dd0039043e27780b7015e0e12047c0b709de06ec4c18071024a064c39c4087809e105c2778a33015e0fc41fc83890e7204ec45b870f014a1f641c588ab014a13bc0878557024e1d740994043882e09dc04380430d95021e2a185990376213410d855502b6021c127808f014e04aa043c08712e9010e345870f0a861664096872b01be133c02184a0825b1664277884d0422086c5198087115a1242093c1a9037e057409e82c7058a03b416b8172824720d40c7411b8b32056c13b873502e2046c020c8d90081046e2be82fb0b461ae4035836a81ef1e2c3b2404181ee2b44310862d0082281a07bc513024d01ee07b8734802f0fcc03d8016822702f41a187e90a260afa087c1850a1e2102085c2550d561fe41ab40c584d205ac146829a807b225c06283f303861d1403d88d7043a06243058a810c3e00f2083c1530b9903de164873881eb088c05b84ef116606ec4f8899705d61cc2061c0c309de2352030c03b00c204a206dc1fd01b61cda00bc3f3149615742aa8a21002e151c36e860d0c9a08c2075c23702e903560f5823b013102e613e81130171028e301811e80d32b6c14280a300d1031e3d9877501e228ba05dc27d026a048c13c82cc81730fa41f582590d59024e0cf8150811b0234204400d84a20514006808d081215a42f1854b14b102363408687147618fc080407f8d62031a038c1bb0a5501960dd879a80c300ec07880f501f20a0c16c830f15b500de3188a2f006e03c430a824909c9016e20488c680a300ec08d402780b60354041401d83621e3a003c01d004e001a01fc4bf0559001e386805900a60144030873300ca08ac01f86c909fe03641ac8411000e014c25183f106321f0433b84690dd90196010822914ca01640b34061879616fc046853f00b213fc0b38a7080a300fc364805300b20642013c01d004e) (ReplayFast.packedGroup 6 0x942738083082e13b403686c9016e004c4f88a970046013c04089dd00922acc2e385c908c60bfc45f4013804a000401180970026021c02c870a8027010403686c9016e125c1fc80a1004601ec27c8001002501ee4a5806112590106012807b00da1b240118001012e139c0118041010a021e0ec86ec810b000401189ef02c5010605b802309ce058c2c8807307f20ccc20b801d00a610ec025808707d60ec40428041154615f4374408783521ab409582d50585021605b84ed0762281433d825280f7021403686c9016e125c1f9807a810b139c041c02500da1b2405b802300f6292c4d385e5039602062c8885302c501ee02c871080db0464011800100c6084c033c1e31681004e04b83330025018610e81890c1e1dd454085a7140a26542e3808512cd016e00081fe80af030450640518eea183c50289950626259a027c0b7152e21ec11380ad0b26017449683450ea9012e00085430b561d840904023803a008a024c0b70356011603c80ef140a1dd2021c5ab109a03744a2403f85420a5c069401d800e00743934029879a020a00ec001012e0ccc1d940138cea17d2006c72b0e66014c0008013001a1bbc05186e8801b1ccc00087c30052003400e80338002025c11480e0801b0004006402980021f0c399800d003a000404b822904ea180c00284e7023e150c362871102da0aa42d18459118e159c537852f081206a40e281b30d0610a430c82570e15007600087c30e1e1b240fe8219022203aa006c019012e08a4006401981b61c3a009c6ed0e66014c00080130032227400e803300021b240cb8229004202f40eb401d913a0fcc3998001003a1644014800f056100a6016802102ce13dc45440198026000402987c30e66006401486c9022200ce10a82b1004202ea014c0010e661b241148021022205fa00cc0010032003c38f8603000a0a04027857f024500660008735005a08a4010850d01c605b2009c00100a61ccc1a1825500260fcc44e81c30e8a087400c86130cd21b241cc8178803b000400b4019913a000439380210259004e02980130032001439340198686095400585430d9202f443e8997043a016a009c00b00a6004c002807a8027002c029801306da00043e180970e52013c2bf812300420fa2009c05300021cd439c82290042013c2bf84c902da168c46384050fa5004611b80d0801b09d430181f080030004008800d0032088c41785d50d921cac06f801306cd00660a28011082e000400685bf0b320e8400e8333003200a42c2817b0de613fc2fa814d007e015c097841104d616ea014c33300020e84008800d0b320bbc0bd872b09fe015c2fa401d805205140088417000200342df859908b600640ad801d0b8e168c0218585008a00cc37587d50f4e16e415940338d86002c06486bb003600cc21240458b32151c10d8556808700043db800d0b32004400083a102f61caa014c00d0b3200440a28001074205ec33e811c803b021c006401b8c5a1864307865104b62ad200cc00d0b320432009c0070eda0002008c00d0036004c00886c90102090a008c011001a004c16082770036000400685bf07420ccc04c805106ca0d9c04480610052083412040118026006c003800d00221b2403682428023001c00d8735032a001c000801b001a004c16080110e3a006439c81fb0b461db41b383651536082402285768033012442f826d1535004e3768001003a004c00d83a103b21c6a009c01d00360004009872b04161edc37840138dda007400d80010cfa1b2400c872906660e8439783b106da15f4009872d00830c4420282f0803b006c0038735003a1c740ca80070dde010432486110afa09a40d180430e7201145578572808715f40fa4041800e1bbc00680358b562a144c3401d800e1cd400d8195001a00d400d86c9000e1bbc39a8599003215f40b8801d0e72250407c82f10a2e17dc47c83bd0b920c344b04035800e000405986ee8037000400d8035001a0b0413b804100861f543d386c900520294120815913b203b41d881e50bfa1494092404381f6045400682c10e3e1c8c09a80e90e4101061d0811504ee01043ea87a70f5200a4120820910be04d43a5404181f604d44628720806b006c08a800d0582001c39a8739026a019a00dc035000200342cc814500361bc437587d50f4e084414a802900120824020884d0c96276420783b1036d010637587a70742012c09382cf0de9006e1d0800d0b320bbc3b3804100861f543d38211012a2134308809f003502563ea823d04220bbc42680ff0c21010e17783a102921c82020c3a105de1d9c36480410faa1e9c11e80ce808300342cc801502b625d405b84ef0bc211f403986b10aae0fe4559821b0eea03542c740358dda00d400083a100160bbc021804108021d2a020c3a1115e0102043c5af05f50106020872900cf03a43954043800200d41d088af00cd00d60058001000e003439a86ef0e7200d436480cd01d21cac033808f0eda084410d822d023500d62cc87d9138e010c04a80870e550006000870d001a08ac41780f48023003418382230b320fec04081e5050e00442ae400180021c3200ec4c50abd006600685990b56150c42680b50ec217242e3821b061a118c53180f70d2e0efc3c84001803a00342cc822b00020c1c121802b03ca239c380801195ca00443124001806a)) (q (ReplayFast.packedGroup 6 0x944584015802200340dd8711003a029c079812500721c52009c011001a06ec0e781370e22004c2868a370b8214b2009c13d0021003e000800d033a0462005c6c5042600fa002c0030e560004002870f03fa039a002c6c90022003c0008019000a073c00a4005802200340dd816f000a006c01d800b0e4a06bc09b845b002e004a005c00d0022222c05381bb02de290c005813713ba0142005c0110192002c00681bb007604a4076888b014e290c000875700d2205c5b18a9c8037004400681bb02de290c001801b0e4a1c7c07487230a1a28dc079852d0b4e04cc3ba85c10c0a085c2ad401b802200340dd816f1486000c00580c9003610fc010859309120502010c7b3018e092412e401b809a004200cc011001a06ec0b78001012e1c2c0d6800b01921c6438a843f039e03a438881370402116c00bc5a70b8d003e00780230dd9003e08c800d8006003439580110002059c27f800713da14fc01081db0e1d0036001872b0032004400084ff04ea003400781cf0e65003e0078019001a004400084ff04ea0db41e58003005a1ccc113899d005204dc394810501d21cec1cc872d014a19ac02a882300f202fc30b400d801e003400b80350dd9005e000800f046e085437682450c920f0c02f400f801e006c00c80170796009c1138028804f006c0088019002e000427f82750e661224021871b0e1a002c21f80c901ca127c39686bb09821afc394401b800213fc13a8019002e0044399871b026e073c005872901d21cb200bc00f001a005c013802f003200441e580290056087411781c503661c6c37b804b003500be00c801100020f2c0018593150e125430b81610bf219ac28a869107320d3a00bc019002200341e58001002e009c083802b8032004400683cb00521c6c064804b045e0874008800101921bdc078801b024202a4230860f0a5a193c2fb84708053000449e8abd1276155c28a83990152151c336402780fe1c3200bc0190022003400185930d42142c26e8131147e170404d81c50366005c0b086190a2a179c2a3854f00e9005e0008016801b0044000800d0e6613fc13a40258022141c2868523004e0094340803b1112286c30740278022141c2868521081a0634012c7150b9e1c4200ec003026601dc2aa4019801e1b2427f8001042a045c06c80288027004422d81b50849003e3958003890e014c3938011090e003c006800100260db401284ef015e015c00c8733012e0074001860303aa1b1401981bb016e019429581250a220422012c01d0022121c007800d0e1a009453a859102a21cca012c00f000a1cca009c011090e003c00680130032007438640138022121c007800d00a60ac4005800100261ccc13a802f006601f2009c013003b003c000801581461cca009c011090e003c006800b0002004c3478a0d0e661b1413a802f004e139c128895f11260232009c70d0022002c243800f001a014c00081ed122a02c41cc86690c76013c309400f804a0db40078011090e014c00a801309de02dc4ba87bd13b617941fc86b1156617ec33982e105b60b7c4ca85c9021e154c58040138002007400980178d6a1c32009c011001e121c02980bd00260af40158073043a08bc2a880170022005400781b30089005e0088001003a005c39486ed002a0094243805310562acc28681210b921cb43e785c2804b007400780110b7e121c0298001004a00c429f800b02261c3c01b88290e6a0334047403783fa05a2012c01d00220004012803709de276c35880410dd6062c38540418022005455985fb003a121c0298001142e0ef44648994806f007400080370dda0a24177806a806f1c34012c01d001e0044089871a803b121c0298727004a0db400e8011001e2a5c0008015005a13bc05781bb016e260c0388041024a144458d402d8e1a1f543d382250442033a012c011001e2a5c00a802509de02bc0dd80b7130601c402081250a2218e40248102804b1c6c0088015001e2a5c064843f006e02ac322809d0492004456d86131502122200ec0190049003e364802d090e014c000801d001e00f60008097007a0462020c15f135500f60318066805b0164007401981860042007c00f090e014c00080190d9200760ff870e8033003c00080190d8a1f543d381e30442258a00cc05d001f00641b68011090e014c0008025001e1bbc364802d007a1cd454880c4801f1b2400c8025001e1bb200cc48700a6000400e804100c21bbc00c86c880c3010400e800102ce0184361876b0d89018600e805d81ae1c32020c48700a61c9c00e801100021b240208a0d132e009c38d800b00a2013c10b89ab0c71013e12483490201009e08b8167012211f424884e7004e0024037870c80830074052800102ce0d9c386401d803a010438d822f0022265c03087450aa204e2020c011132e121c0298001133a1f24346869307f21a7c337839906b9007600e835306aa02c400880150312042c5408545027e288200ec0b100390096113801d068e02c41ad401d802200544ce848700a600043498b0d0305004e000805d0bca220c1fc855302762162008c01d00a61c9c009800106660042011c0010315004e00e872b0046000400984f9042608dc0b14013804a01b43648013016e0104050894b152e008c000804f012e0ccc02480b90e1501264f880510876285c2c989dc8083) (q (ReplayFast.packedGroup 3 0x402d80030e1d0016000803d00190006000800380b20032000c0030e560014008800100161c3c0fe80090b7e14fc1798a6480130044364800d037600040c586ef02de290c0fe873f0012003c20b888b0076104c052812906d6007c076821109b212f402381a70a35003e2a18735001e000c000859b030d003e00885b109fe28dc434873880130004008818b0dde07f4364800d0376003c445803b014a04a4133836b01da084411080470012024c3e5400f802200340dd873501161ce403284e7146e168c39d85bd01a5002e00080970016003c01f8011001a06ec521816f0002025c0d68719039e004c4ee80151542) (ReplayFast.packedGroup 0 0x7000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2292840 : (runProg 6 (evenMask 217) (s2292840,get4 s2292840 0) p2292840).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  intro h28 h29 h44 h50 h52 h58 h59 h60 h63 h64 h92 h125 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u93 := (R u126 (R u125 (R u121 Z3138 121) 125) 126)
  have u62 := (R u126 Z3158 126)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3907 u29 29) u93 93)
  have u67 := (R (R Z3908 u29 29) u93 93)
  have u33 := (R (R Z4051 u29 29) u93 93)
  have u97 := (R (R Z4052 u29 29) u93 93)
  have u39 := (R (R Z4054 u29 29) u93 93)
  have u103 := (R (R Z4055 u29 29) u93 93)
  have u102 := (R (R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u109 109) u117 117)
  have u38 := (R u102 Z1905 102)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2292840 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u1 Z823 1),Z1753,(R u126 Z3304 126)⟩,⟨(R u7 Z342 7),(R (R (R Z992 u28 28) u52 52) u148 148),(R u57 Z2080 57),Z3644⟩,⟨(R Z515 u3 3),Z1191,(R u102 Z2373 102),Z4005⟩,⟨Z703,(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R Z2694 u114 114) u124 124),Z703⟩⟩,⟨⟨(R u65 Z63 65),Z876,(R (R (R Z1839 u44 44) u52 52) u164 164),Z3352⟩,⟨(R u65 Z424 65),Z1023,(R (R Z2167 u105 105) u122 122),Z3742⟩,⟨Z557,Z1212,Z2437,Z4041⟩,⟨(R u71 Z746 71),(R u126 Z1539 126),(R u126 (R u102 Z2799 102) 126),(R u71 Z746 71)⟩⟩,⟨⟨(R Z164 u3 3),(R Z913 u114 114),(R u37 Z1885 37),Z3443⟩,⟨Z458,(R Z1099 u150 150),Z2251,Z3939⟩,⟨(R Z595 u92 92),Z1233,Z2487,Z4105⟩,⟨Z774,(R Z1574 u29 29),Z2862,Z774⟩⟩,⟨⟨(R Z294 u69 69),Z945,Z2031,Z3550⟩,⟨Z483,(R u7 Z1146 7),(R u37 Z2287 37),Z3972⟩,⟨Z665,Z1331,Z2606,Z665⟩,⟨Z798,Z1641,(R u57 Z2926 57),Z798⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u65 Z840 65),(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R Z3315 u124 124) u127 127)⟩,⟨(R u71 Z363 71),Z997,Z2122,Z3661⟩,⟨Z525,Z1196,Z2383,Z4013⟩,⟨(R u7 Z714 7),(R (R Z1393 u89 89) u123 123),(R u37 Z2710 37),(R u7 Z714 7)⟩⟩,⟨⟨(R u65 Z69 65),(R u50 Z880 50),Z1848,Z3375⟩,⟨Z443,(R (R (R Z1073 u69 69) u93 93) u117 117),Z2188,Z3749⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1219,(R (R (R Z2456 u44 44) u64 64) u176 176),(R (R Z4053 u29 29) u93 93)⟩,⟨Z758,(R u126 Z1544 126),Z2810,Z758⟩⟩,⟨⟨Z184,Z919,(R u102 (R u101 Z1934 101) 102),Z3471⟩,⟨Z467,Z1116,Z2258,(R (R Z3944 u29 29) u93 93)⟩,⟨(R (R Z620 u5 5) u29 29),(R u57 Z1250 57),(R u57 Z2499 57),Z4110⟩,⟨Z778,(R (R Z1605 u93 93) u127 127),(R (R (R Z2881 u52 52) u64 64) u184 184),Z778⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z952,(R Z2036 u39 39),Z3601⟩,⟨Z487,(R u71 Z1161 71),Z2330,Z3981⟩,⟨(R Z674 u142 142),(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z674 u142 142)⟩,⟨Z802,(R Z1654 u92 92),(R u126 (R u125 Z3186 125) 126),Z802⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z864,(R (R (R Z1813 u67 67) u97 97) u103 103),Z3321⟩,⟨Z387,Z1003,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3668⟩,⟨Z535,Z1200,(R u63 Z2392 63),Z4022⟩,⟨(R u7 Z725 7),Z1514,Z2753,(R u7 Z725 7)⟩⟩,⟨⟨Z155,Z885,Z1861,Z3386⟩,⟨Z450,Z1081,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3810⟩,⟨Z576,Z1223,Z2478,(R (R Z4060 u29 29) u93 93)⟩,⟨Z764,Z1553,(R u63 Z2817 63),Z764⟩⟩,⟨⟨(R Z188 u67 67),Z926,(R u102 (R u101 Z1939 101) 102),Z3501⟩,⟨Z473,Z1127,Z2267,Z3960⟩,⟨(R (R (R Z649 u69 69) u93 93) u109 109),Z1294,(R u50 Z2551 50),Z4136⟩,⟨Z787,Z1614,Z2902,Z787⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R Z964 u67 67),Z2054,Z3609⟩,⟨Z496,(R u71 Z1172 71),(R (R Z2353 u38 38) u62 62),Z3987⟩,⟨Z690,Z1353,(R (R Z2642 u113 113) u123 123),Z690⟩,⟨Z807,Z1712,(R u126 Z3200 126),Z807⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z869,Z1819,Z3325⟩,⟨(R u1 Z401 1),Z1019,Z2158,Z3691⟩,⟨(R Z544 u67 67),Z1205,(R Z2404 u39 39),Z4030⟩,⟨(R u71 Z739 71),(R (R Z1524 u29 29) u62 62),(R u50 Z2766 50),(R u71 Z739 71)⟩⟩,⟨⟨Z160,Z901,Z1867,Z3424⟩,⟨Z454,Z1091,(R (R Z2220 u105 105) u123 123),Z3825⟩,⟨Z583,Z1227,Z2483,Z4071⟩,⟨Z770,(R u63 Z1562 63),Z2839,Z770⟩⟩,⟨⟨(R (R Z270 u5 5) u38 38),(R Z938 u3 3),Z2011,Z3524⟩,⟨Z479,(R u7 Z1135 7),(R Z2274 u124 124),(R (R Z3964 u29 29) u93 93)⟩,⟨Z656,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z4148⟩,⟨Z794,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2907,Z794⟩⟩,⟨⟨(R u7 Z338 7),Z971,(R u57 Z2067 57),Z3632⟩,⟨Z503,Z1184,Z2368,Z3999⟩,⟨Z699,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2679,Z699⟩,⟨Z811,(R u50 Z1732 50),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),Z811⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u1 Z825 1),(R u102 Z1756 102),(R u126 Z3305 126)⟩,⟨(R u7 Z343 7),(R (R (R Z994 u28 28) u52 52) u148 148),(R u57 Z2083 57),Z3645⟩,⟨(R Z519 u3 3),Z1193,(R u126 Z2374 126),Z4008⟩,⟨Z704,(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R Z2697 u114 114) u124 124),Z704⟩⟩,⟨⟨(R u65 Z64 65),(R u50 Z877 50),(R (R (R Z1842 u44 44) u52 52) u164 164),Z3353⟩,⟨(R (R Z436 u89 89) u105 105),Z1027,(R (R Z2168 u105 105) u122 122),Z3743⟩,⟨(R (R Z567 u28 28) u140 140),Z1213,Z2439,Z4042⟩,⟨(R u71 Z748 71),Z1540,Z2806,(R u71 Z748 71)⟩⟩,⟨⟨Z179,(R Z915 u114 114),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39),Z3445⟩,⟨Z459,(R Z1100 u150 150),Z2253,Z3940⟩,⟨(R Z596 u92 92),(R u57 Z1239 57),(R u57 (R u50 Z2490 50) 57),Z4106⟩,⟨Z775,Z1584,Z2863,Z775⟩⟩,⟨⟨(R u7 Z304 7),Z947,(R (R Z2033 u38 38) u39 39),Z3551⟩,⟨Z484,(R u7 Z1148 7),(R u37 Z2291 37),Z3975⟩,⟨Z668,(R (R Z1335 u89 89) u92 92),Z2613,Z668⟩,⟨Z799,Z1646,(R u57 Z2927 57),Z799⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u65 Z843 65),(R (R (R Z1788 u3 3) u33 33) u39 39),Z3317⟩,⟨(R u71 Z365 71),Z999,Z2126,Z3663⟩,⟨Z526,Z1197,(R u63 Z2385 63),Z4017⟩,⟨(R u7 Z720 7),Z1500,(R u37 Z2712 37),(R u7 Z720 7)⟩⟩,⟨⟨(R u65 Z70 65),(R u50 Z882 50),Z1851,Z3382⟩,⟨Z444,(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3752⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1220,(R (R (R Z2458 u44 44) u64 64) u176 176),(R (R Z4056 u29 29) u93 93)⟩,⟨Z759,(R u126 Z1545 126),(R u63 Z2811 63),Z759⟩⟩,⟨⟨Z185,Z921,(R u102 (R u101 Z1936 101) 102),Z3472⟩,⟨Z469,Z1123,Z2260,Z3945⟩,⟨(R (R Z623 u5 5) u29 29),(R u57 Z1251 57),(R u57 Z2503 57),Z4132⟩,⟨Z779,Z1606,(R (R (R Z2884 u52 52) u64 64) u184 184),Z779⟩⟩,⟨⟨(R u71 Z320 71),Z956,(R u102 Z2048 102),Z3602⟩,⟨Z491,(R u71 Z1163 71),Z2333,Z3982⟩,⟨(R Z675 u142 142),(R (R Z1339 u89 89) u122 122),(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z675 u142 142)⟩,⟨Z803,(R Z1655 u92 92),(R u126 (R u125 Z3188 125) 126),Z803⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z865,(R (R (R Z1814 u67 67) u97 97) u103 103),Z3322⟩,⟨(R u1 Z389 1),Z1009,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3670⟩,⟨Z538,Z1201,(R u63 Z2394 63),Z4025⟩,⟨(R Z728 u143 143),Z1517,(R u50 Z2754 50),(R Z728 u143 143)⟩⟩,⟨⟨Z156,Z891,Z1863,Z3388⟩,⟨Z451,Z1087,(R (R Z2217 u105 105) u123 123),Z3820⟩,⟨Z577,Z1224,Z2479,(R (R Z4061 u29 29) u93 93)⟩,⟨Z765,Z1558,(R u63 Z2821 63),Z765⟩⟩,⟨⟨(R Z190 u67 67),Z928,(R u102 (R u101 Z1940 101) 102),Z3505⟩,⟨Z476,Z1128,(R Z2270 u124 124),Z3961⟩,⟨(R (R (R Z651 u69 69) u93 93) u109 109),Z1296,(R u50 Z2560 50),Z4140⟩,⟨Z788,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2903,Z788⟩⟩,⟨⟨Z334,(R Z966 u67 67),Z2055,Z3610⟩,⟨Z497,(R u71 Z1175 71),(R (R Z2354 u38 38) u62 62),Z3990⟩,⟨Z692,Z1358,(R Z2643 u113 113),Z692⟩,⟨Z808,(R u50 Z1726 50),(R u126 Z3204 126),Z808⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u50 Z871 50),Z1822,Z3327⟩,⟨(R u1 Z402 1),(R Z1020 u92 92),(R (R Z2164 u105 105) u122 122),Z3696⟩,⟨(R Z545 u67 67),Z1206,(R (R (R Z2432 u103 103) u109 109) u127 127),(R (R Z4034 u29 29) u93 93)⟩,⟨(R u71 Z740 71),(R (R Z1525 u29 29) u62 62),(R (R Z2777 u38 38) u62 62),(R u71 Z740 71)⟩⟩,⟨⟨Z161,Z902,Z1868,Z3425⟩,⟨Z455,Z1093,(R Z2221 u123 123),Z3854⟩,⟨Z587,Z1228,Z2484,Z4072⟩,⟨Z771,(R u63 Z1563 63),(R (R (R Z2856 u103 103) u117 117) u127 127),Z771⟩⟩,⟨⟨Z290,(R Z940 u3 3),Z2028,Z3545⟩,⟨Z480,(R u7 Z1137 7),(R u37 Z2278 37),Z3965⟩,⟨Z658,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R u50 Z2566 50) u58 58) u178 178),Z4158⟩,⟨Z795,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2908,Z795⟩⟩,⟨⟨(R u7 Z339 7),Z976,(R u57 Z2070 57),Z3633⟩,⟨Z509,Z1186,(R u126 (R u102 Z2369 102) 126),Z4000⟩,⟨Z700,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2680,Z700⟩,⟨(R u1 Z814 1),(R (R Z1734 u33 33) u38 38),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u1 Z814 1)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u1 Z828 1),Z1765,(R u126 Z3306 126)⟩,⟨(R u7 Z344 7),(R (R (R Z995 u28 28) u52 52) u148 148),(R Z2086 u33 33),Z3647⟩,⟨Z522,Z1194,(R u126 (R u102 Z2375 102) 126),Z4009⟩,⟨(R u7 Z710 7),(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R Z2699 u114 114) u124 124),(R u7 Z710 7)⟩⟩,⟨⟨(R u65 Z66 65),Z878,(R (R (R Z1843 u44 44) u52 52) u164 164),Z3359⟩,⟨Z440,Z1030,Z2170,Z3745⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1215,Z2444,Z4046⟩,⟨(R u71 Z749 71),(R u126 Z1541 126),Z2807,(R u71 Z749 71)⟩⟩,⟨⟨Z181,Z917,(R u102 (R u101 Z1932 101) 102),Z3446⟩,⟨Z460,(R Z1101 u150 150),Z2254,Z3942⟩,⟨(R Z597 u92 92),(R u57 Z1244 57),(R u57 (R u50 Z2493 50) 57),Z4107⟩,⟨Z776,Z1585,Z2869,Z776⟩⟩,⟨⟨(R u7 Z305 7),Z948,(R (R Z2034 u38 38) u39 39),Z3557⟩,⟨Z485,(R u7 Z1149 7),(R (R Z2299 u61 61) u173 173),Z3976⟩,⟨Z671,(R (R (R Z1336 u89 89) u92 92) u122 122),(R (R (R Z2615 u52 52) u59 59) u179 179),Z671⟩,⟨Z800,Z1647,(R u57 Z2928 57),Z800⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u65 Z849 65),(R (R (R Z1791 u3 3) u33 33) u39 39),Z3318⟩,⟨(R u71 Z368 71),Z1000,Z2135,Z3665⟩,⟨Z529,Z1198,(R u63 Z2388 63),(R (R Z4018 u29 29) u93 93)⟩,⟨(R u7 Z722 7),Z1511,(R u37 Z2716 37),(R u7 Z722 7)⟩⟩,⟨⟨(R u65 Z71 65),(R u50 Z883 50),Z1852,Z3384⟩,⟨Z446,Z1076,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3754⟩,⟨Z573,Z1221,(R (R (R Z2460 u44 44) u64 64) u176 176),(R (R Z4057 u29 29) u93 93)⟩,⟨Z761,(R u126 Z1546 126),Z2813,Z761⟩⟩,⟨⟨Z186,Z922,(R u102 (R u101 Z1937 101) 102),Z3488⟩,⟨Z470,Z1124,Z2262,Z3951⟩,⟨(R (R Z625 u5 5) u29 29),(R Z1256 u29 29),(R u57 Z2506 57),Z4133⟩,⟨Z780,Z1608,(R (R (R Z2885 u52 52) u64 64) u184 184),Z780⟩⟩,⟨⟨(R u71 Z321 71),Z958,(R u102 Z2049 102),Z3603⟩,⟨Z493,(R u71 Z1165 71),Z2336,(R (R Z3983 u29 29) u93 93)⟩,⟨(R Z677 u142 142),Z1341,Z2639,(R Z677 u142 142)⟩,⟨Z804,(R Z1657 u92 92),(R u126 (R u125 Z3193 125) 126),Z804⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z866,(R (R (R Z1817 u67 67) u97 97) u103 103),Z3323⟩,⟨(R u1 Z392 1),(R Z1017 u92 92),(R (R Z2142 u58 58) u170 170),Z3689⟩,⟨(R Z540 u67 67),Z1202,(R u63 Z2398 63),Z4026⟩,⟨(R u71 Z733 71),(R (R Z1522 u29 29) u62 62),Z2757,(R u71 Z733 71)⟩⟩,⟨⟨Z157,Z892,Z1865,Z3390⟩,⟨Z452,Z1088,(R Z2218 u105 105),Z3823⟩,⟨Z579,Z1225,Z2480,Z4067⟩,⟨Z768,Z1559,(R u63 Z2824 63),Z768⟩⟩,⟨⟨Z264,Z932,(R u102 (R u101 Z1941 101) 102),Z3506⟩,⟨Z477,Z1129,(R Z2272 u124 124),Z3962⟩,⟨Z652,Z1305,(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z4142⟩,⟨Z790,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2905,Z790⟩⟩,⟨⟨(R u7 Z335 7),(R Z969 u67 67),Z2056,Z3611⟩,⟨Z499,Z1182,(R u102 Z2366 102),Z3991⟩,⟨Z694,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R Z2644 u113 113) u123 123),Z694⟩,⟨Z809,Z1727,(R u126 (R Z3210 u122 122) 126),Z809⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),(R u50 Z873 50),Z1825,Z3328⟩,⟨(R Z410 u137 137),(R Z1021 u92 92),(R Z2165 u105 105),Z3703⟩,⟨Z546,Z1209,(R (R (R Z2434 u103 103) u109 109) u127 127),Z4035⟩,⟨(R u71 Z742 71),Z1537,(R u126 (R u102 Z2793 102) 126),(R u71 Z742 71)⟩⟩,⟨⟨(R Z162 u3 3),Z904,Z1869,Z3427⟩,⟨Z456,Z1094,(R (R Z2222 u105 105) u123 123),Z3866⟩,⟨(R Z593 u92 92),Z1229,Z2485,Z4074⟩,⟨Z772,(R u63 Z1571 63),(R (R (R Z2858 u103 103) u117 117) u127 127),Z772⟩⟩,⟨⟨(R u102 Z292 102),(R Z942 u3 3),Z2029,Z3547⟩,⟨Z481,(R u7 Z1139 7),(R u37 Z2281 37),Z3968⟩,⟨Z663,(R (R Z1313 u58 58) u154 154),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z663⟩,⟨Z796,Z1634,Z2909,Z796⟩⟩,⟨⟨(R u7 Z340 7),Z982,(R u57 Z2074 57),Z3635⟩,⟨Z512,Z1187,(R u126 Z2371 126),(R (R Z4001 u29 29) u93 93)⟩,⟨Z701,Z1384,Z2683,Z701⟩,⟨(R u1 Z819 1),(R u102 Z1749 102),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u1 Z819 1)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z833 u145 145),Z1773,Z3310⟩,⟨(R Z360 u136 136),(R (R (R Z996 u28 28) u52 52) u148 148),Z2117,Z3651⟩,⟨Z523,Z1195,Z2382,Z4012⟩,⟨(R u7 Z713 7),(R (R Z1392 u92 92) u123 123),(R u37 Z2703 37),(R u7 Z713 7)⟩⟩,⟨⟨(R u65 Z67 65),(R u50 Z879 50),(R (R (R Z1844 u44 44) u52 52) u164 164),Z3372⟩,⟨Z441,(R (R Z1049 u5 5) u29 29),Z2185,Z3746⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1217,Z2450,(R (R Z4050 u29 29) u93 93)⟩,⟨(R u71 Z751 71),(R u126 Z1542 126),(R u63 Z2808 63),(R u71 Z751 71)⟩⟩,⟨⟨Z182,Z918,(R u102 (R u101 Z1933 101) 102),Z3469⟩,⟨Z461,(R Z1102 u150 150),Z2256,Z3943⟩,⟨(R Z598 u92 92),(R u57 Z1245 57),(R u57 (R u50 Z2497 50) 57),Z4109⟩,⟨Z777,(R (R Z1603 u93 93) u127 127),(R (R (R Z2880 u52 52) u64 64) u184 184),Z777⟩⟩,⟨⟨(R u7 Z314 7),Z950,(R (R Z2035 u38 38) u39 39),Z3599⟩,⟨Z486,(R u71 Z1158 71),Z2329,Z3980⟩,⟨(R Z673 u142 142),(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z673 u142 142)⟩,⟨Z801,(R Z1653 u92 92),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z801⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z859 u89 89) u113 113),Z1799,Z3319⟩,⟨Z386,Z1002,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3666⟩,⟨Z531,Z1199,Z2389,Z4019⟩,⟨(R u7 Z723 7),Z1512,(R (R Z2722 u61 61) u181 181),(R u7 Z723 7)⟩⟩,⟨⟨Z141,(R u50 Z884 50),Z1859,Z3385⟩,⟨Z447,Z1077,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3756⟩,⟨Z574,Z1222,(R (R (R Z2461 u44 44) u64 64) u176 176),(R (R Z4058 u29 29) u93 93)⟩,⟨Z762,(R Z1547 u93 93),(R u63 Z2815 63),Z762⟩⟩,⟨⟨Z187,Z924,(R u102 (R u101 Z1938 101) 102),Z3500⟩,⟨Z472,Z1126,Z2264,Z3952⟩,⟨Z626,Z1288,(R u50 Z2548 50),Z4135⟩,⟨Z785,Z1609,Z2894,Z785⟩⟩,⟨⟨(R u71 Z330 71),Z961,(R u102 Z2051 102),Z3604⟩,⟨Z494,(R u71 Z1171 71),Z2342,Z3984⟩,⟨(R Z678 u142 142),Z1352,(R (R Z2641 u113 113) u123 123),(R Z678 u142 142)⟩,⟨Z805,(R Z1658 u92 92),(R u126 (R u125 Z3194 125) 126),Z805⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u50 Z868 50),Z1818,Z3324⟩,⟨(R u1 Z396 1),(R Z1018 u92 92),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3690⟩,⟨(R Z541 u67 67),Z1203,(R u63 Z2401 63),Z4029⟩,⟨(R u71 Z736 71),(R (R Z1523 u29 29) u62 62),(R u50 Z2760 50),(R u71 Z736 71)⟩⟩,⟨⟨Z158,Z895,Z1866,Z3417⟩,⟨Z453,Z1089,(R (R Z2219 u105 105) u123 123),Z3824⟩,⟨Z581,Z1226,Z2482,Z4070⟩,⟨Z769,(R u63 Z1560 63),(R Z2829 u39 39),Z769⟩⟩,⟨⟨(R (R Z269 u5 5) u38 38),Z935,(R u102 Z1957 102),Z3519⟩,⟨Z478,(R u7 Z1132 7),(R Z2273 u124 124),Z3963⟩,⟨Z653,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z4143⟩,⟨Z791,(R (R Z1630 u64 64) u160 160),Z2906,Z791⟩⟩,⟨⟨(R u7 Z337 7),Z970,Z2057,Z3613⟩,⟨Z500,Z1183,(R u126 Z2367 126),Z3994⟩,⟨Z697,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R Z2646 u113 113) u123 123),Z697⟩,⟨Z810,(R u50 Z1728 50),(R u63 Z3231 63),Z810⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z875,Z1831,Z3351⟩,⟨(R u65 Z415 65),(R Z1022 u92 92),(R (R Z2166 u105 105) u122 122),Z3704⟩,⟨Z548,Z1210,Z2435,Z4038⟩,⟨(R u71 Z745 71),Z1538,(R u126 Z2794 126),(R u71 Z745 71)⟩⟩,⟨⟨(R Z163 u3 3),Z907,Z1870,Z3430⟩,⟨Z457,(R Z1097 u150 150),Z2250,Z3868⟩,⟨Z594,Z1231,Z2486,Z4075⟩,⟨Z773,(R u63 Z1572 63),Z2859,Z773⟩⟩,⟨⟨(R u102 Z293 102),(R Z943 u3 3),Z2030,Z3548⟩,⟨Z482,(R u7 Z1143 7),(R u37 Z2285 37),Z3971⟩,⟨Z664,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2594,Z664⟩,⟨Z797,Z1636,Z2911,Z797⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z991 u28 28) u148 148),(R u57 Z2076 57),Z3639⟩,⟨(R Z514 u3 3),Z1189,(R u126 (R u102 Z2372 102) 126),Z4002⟩,⟨Z702,(R (R Z1388 u89 89) u92 92),Z2692,Z702⟩,⟨(R u1 Z821 1),(R u102 Z1751 102),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R u1 Z821 1)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2292840 ok2292840)
