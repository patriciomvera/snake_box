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
private def s2292840 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11274936360) (lf 57349) (lf 57349)) (lf 35736342732817) (lf 106115691372719) (lf 7248314404)) (node (node (lf 110512261243017) (lf 16107044931) (lf 110512261243017) (lf 110512261243017)) (lf 30239321546787) (lf 43985364615176) (lf 141303419314385)) (node (lf 15944596496389) (lf 8707709974640019669132) (lf 123709085524113) (lf 3178789)) (node (lf 7969714099905612644488) (lf 3691405331) (lf 423388948615282714) (lf 11543085063))) (node (node (node (lf 872488965) (lf 123156845821996) (lf 872488965) (lf 872488965)) (lf 88521223381137) (lf 141300197744817) (lf 130857387475110)) (node (node (lf 385041) (lf 15436734566) (lf 385041) (lf 385041)) (lf 127005875314855) (lf 1695949) (lf 1810621)) (node (lf 117108525703317) (lf 11745452199) (lf 46734814781461) (lf 3350935)) (node (lf 51129237069845) (lf 34088551858198) (lf 14832804045) (lf 14227767303))) (node (node (node (lf 13221666949) (lf 12214362166) (lf 13221666949) (lf 13221666949)) (lf 2885984291) (lf 1614019) (lf 7584194637)) (node (lf 3288604689) (lf 92919941079177) (lf 14832738501) (lf 3195139)) (node (lf 84023517438318590189256710) (lf 35737416605713) (lf 51682885648454) (lf 3178833)) (node (lf 8117414157133615890572) (lf 4362575925) (lf 122609909481630) (lf 10201096216))) (node (node (node (lf 22541666164741) (lf 117660629778496) (lf 22541666164741) (lf 22541666164741)) (lf 29140078370853) (lf 1630279) (lf 7449960551)) (node (lf 5570207763) (lf 96218878664867) (lf 1712209) (lf 3244303)) (node (lf 18143619768329) (lf 106114751766697) (lf 123709622509721) (lf 3178861)) (node (lf 12819095707) (lf 1564735) (lf 9445746397716005191840) (lf 13087506460)))) (node (node (node (node (lf 9518817198302440767492) (lf 123156577386536) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 53328528744465) (lf 1581121) (lf 60480052543558)) (node (node (lf 1155085) (lf 116561655005256) (lf 1155085) (lf 1155085)) (lf 56628540153895) (lf 128107668971721) (lf 9445818464107209818288)) (node (lf 46730922074117) (lf 3288719399) (lf 8855378520966094717072) (lf 3260711)) (node (lf 972865490711117960) (lf 29140480991253) (lf 51133398294557) (lf 12214255623))) (node (node (node (lf 2483200005) (lf 12885426228) (lf 2483200005) (lf 2483200005)) (lf 123705863938193) (lf 141300197630113) (lf 132506789159081)) (node (node (lf 1302673) (lf 126458065109076) (lf 1302673) (lf 1302673)) (lf 6715398561535624495238) (lf 5436448837) (lf 901214)) (node (lf 954846693886673028) (lf 16040452263) (lf 46734747664404) (lf 3293509)) (node (lf 2213753419977885646860) (lf 105015642742935) (lf 1008927826794610844) (lf 15033171975))) (node (node (node (lf 73735) (lf 13893025846) (lf 73735) (lf 73735)) (lf 6644097059) (lf 5167980613) (lf 13429734148749316948012)) (node (lf 10805715085) (lf 128104984289417) (lf 14832738445) (lf 3260675)) (node (lf 100615985504407) (lf 62126769446953) (lf 122610110881991) (lf 3195219)) (node (lf 6375612447) (lf 4094074909) (lf 53332689952801) (lf 13892780056))) (node (node (node (lf 40134926016521) (lf 13422362691) (lf 40134926016521) (lf 40134926016521)) (lf 2751766533) (lf 98531217821735768159698950) (lf 131957436039342)) (node (lf 3025491222364862709779) (lf 59927477723179) (lf 53331750395921) (lf 3178773)) (node (lf 17593863946248) (lf 132504104607917) (lf 119311307448473) (lf 3285391)) (node (lf 14966841503) (lf 532543) (lf 843875) (lf 116558702215196)))) (node (node (node (node (lf 1597573) (lf 100067101294636) (lf 1597573) (lf 1597573)) (lf 87046200935750735069642768) (lf 35738289143856) (lf 131407277777095)) (node (node (lf 9887797112474236461060) (lf 131954818023496) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 88858040197222780681601030) (lf 8560226109437932765320) (lf 811059)) (node (lf 46732801187861) (lf 4228243495) (lf 5704933395) (lf 3195179)) (node (lf 6107144219) (lf 32988906012692) (lf 51132995575837) (lf 1597447))) (node (node (node (lf 9463472261) (lf 647220) (lf 9463472261) (lf 9463472261)) (lf 123708011454617) (lf 9445602264933595480224) (lf 7449976939)) (node (node (lf 1433759) (lf 131955757547606) (lf 1433759) (lf 1433759)) (lf 22542605918217) (lf 7315497029) (lf 7382745150)) (node (lf 30238247673875) (lf 35737416622125) (lf 990910679573102740) (lf 3293511)) (node (lf 103914654638229) (lf 12282282134) (lf 6510338135) (lf 16107044871))) (node (node (node (lf 1122439) (lf 126456051843126) (lf 1122439) (lf 1122439)) (lf 11476983971) (lf 5704884293) (lf 15906480301)) (node (lf 14026940553) (lf 1044928033423917192) (lf 663631) (lf 3350935)) (node (lf 118209782145171) (lf 91882494582086001678942224) (lf 122060287959190) (lf 3178845)) (node (lf 6375596055) (lf 35738221912093) (lf 53332622835744) (lf 126454038577176))) (node (node (node (lf 79791760605864921497911300) (lf 14227767363) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3557072901) (lf 8486466157489704943750) (lf 62129856946225)) (node (lf 84672462880915) (lf 3984766962290204688420) (lf 62128917192721) (lf 3277079)) (node (lf 119307280507029) (lf 132503030800529) (lf 1008925627905540248) (lf 3187075)) (node (lf 35736342749213) (lf 4362592287) (lf 6913024035) (lf 131951865233436)))) (node (node (node (node (lf 1597587) (lf 109962706092076) (lf 1597587) (lf 1597587)) (lf 123705863954589) (lf 35738154827808) (lf 130857454854310)) (node (node (lf 774704907479523460) (lf 14362992726) (lf 774704907479523460) (lf 774704907479523460)) (lf 100616656707747) (lf 745549) (lf 2105565)) (node (lf 86321931657363) (lf 11879702699) (lf 102157552558725185994768402) (lf 3309873)) (node (lf 10604478619) (lf 1499191) (lf 15101305045) (lf 13422878792))) (node (node (node (lf 10000375941) (lf 15033172020) (lf 10000375941) (lf 10000375941)) (lf 8265006124671624773776) (lf 565315) (lf 1941613)) (node (lf 1187857) (lf 22542538801160) (lf 14027432133) (lf 141303419248833)) (node (lf 47832447000599) (lf 62126769446959) (lf 1761367) (lf 3244363)) (node (lf 8117288054694580748428) (lf 34088887402522) (lf 6376087583) (lf 94568200896536))) (node (node (node (lf 1122313) (lf 109964048269376) (lf 1122313) (lf 1122313)) (lf 2751766563) (lf 112713432342661) (lf 7584211051)) (node (lf 7674638256168252833928) (lf 3154485291) (lf 1712335) (lf 3326217)) (node (lf 7896026205551422750854) (lf 132503030849709) (lf 123709622509781) (lf 3277151)) (node (lf 10805829783) (lf 12953559213) (lf 123709622460577) (lf 10469408796))) (node (node (node (lf 110512261111941) (lf 15033172035) (lf 110512261111941) (lf 110512261111941)) (lf 92370051022980) (lf 44535120437257) (lf 62129789599792)) (node (lf 46730922074131) (lf 103915460010125) (lf 132505178579145) (lf 3277083)) (node (lf 88520954912905) (lf 3557187619) (lf 6241869851) (lf 10469212167)) (node (lf 53330676293663) (lf 516143) (lf 7315431461) (lf 105564391079976))))) (node (node (node (node (node (lf 155653) (lf 13892911144) (lf 155653) (lf 155653)) (lf 53328528777233) (lf 106115691372703) (lf 1892455)) (node (node (lf 6198790635083801870468) (lf 16107724912) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 56627600613411) (lf 110514274869385) (lf 141303419314353)) (node (lf 29139004497941) (lf 8707709976289488437388) (lf 132505178546321) (lf 3309861)) (node (lf 972865490711134356) (lf 417827) (lf 1810525) (lf 11543830572))) (node (node (node (lf 1409359877) (lf 126455380754476) (lf 1409359877) (lf 1409359877)) (lf 106113677893785) (lf 141300197744801) (lf 132506789404873)) (node (node (lf 253959) (lf 16107823216) (lf 253959) (lf 253959)) (lf 100617059360931) (lf 1679555) (lf 17248919773)) (node (lf 117108257235077) (lf 12819226795) (lf 51132995510293) (lf 3178821)) (node (lf 33537319477269) (lf 30239925518358) (lf 121510330736797) (lf 14228185172))) (node (node (node (lf 13221798021) (lf 13087719478) (lf 13221798021) (lf 13221798021)) (lf 3422855203) (lf 1630403) (lf 7584194605)) (node (lf 5436088337) (lf 128104447402149) (lf 15906480325) (lf 3219847)) (node (lf 84023517546408279781031942) (lf 62126769446957) (lf 51682885648406) (lf 3211601)) (node (lf 2214846491) (lf 4362575917) (lf 1843297) (lf 13087473688))) (node (node (node (lf 40133852209157) (lf 123158187999296) (lf 40133852209157) (lf 40133852209157)) (lf 3020234789) (lf 56630687899719) (lf 7449927727)) (node (lf 1812127763) (lf 11678343330) (lf 53331750395977) (lf 3260687)) (node (lf 18143619751945) (lf 97318390276241) (lf 119311441666201) (lf 3309933)) (node (lf 14966579355) (lf 4362592311) (lf 9445746397716005126304) (lf 109961632350236)))) (node (node (node (node (lf 1106053) (lf 126455112319016) (lf 1106053) (lf 1106053)) (lf 53330676293657) (lf 35738356260897) (lf 60480052543526)) (node (node (lf 24740957921293) (lf 117661166649416) (lf 24740957921293) (lf 24740957921293)) (lf 30239724199971) (lf 128107668906121) (lf 9445818464106941382832)) (node (lf 46732801155093) (lf 4228259887) (lf 8855446076609906966672) (lf 3309863)) (node (lf 1269787) (lf 33538661720085) (lf 53332555767885) (lf 12214919222))) (node (node (node (lf 4630683653) (lf 548916) (lf 4630683653) (lf 4630683653)) (lf 123708011454621) (lf 869299194305052832) (lf 131957033582792)) (node (node (lf 1433745) (lf 131955623329876) (lf 1433745) (lf 1433745)) (lf 8486322024707295297670) (lf 6241787981) (lf 901182)) (node (lf 954848892909928580) (lf 16040583343) (lf 414377900465750036) (lf 3211591)) (node (lf 3394471143134332092428) (lf 104465886920854) (lf 1826911) (lf 15033491552))) (node (node (node (lf 188423) (lf 116560447045686) (lf 188423) (lf 188423)) (lf 3615787041520735256611) (lf 5704851525) (lf 16175177933)) (node (lf 14026940557) (lf 792726454291169416) (lf 15906480269) (lf 3285391)) (node (lf 118208171548823) (lf 62125695639569) (lf 119311441649815) (lf 3227987)) (node (lf 2080595991) (lf 4094009373) (lf 53332555735073) (lf 116558433779736))) (node (node (node (lf 40134926082057) (lf 13423370312) (lf 40134926082057) (lf 40134926082057)) (lf 29140078338053) (lf 127008023060679) (lf 131407076245678)) (node (lf 10134659219) (lf 33538393350181) (lf 62128917192777) (lf 3277077)) (node (lf 17593863929864) (lf 132503030833297) (lf 123709622395033) (lf 3309935)) (node (lf 8191210140627843104918) (lf 35738356211759) (lf 876643) (lf 117658213859356)))) (node (node (node (node (lf 1204359) (lf 105564659515436) (lf 1204359) (lf 1204359)) (lf 87046201075363972919820304) (lf 35738289143840) (lf 131407277777063)) (node (node (lf 95118293082253) (lf 14227767375) (lf 95118293082253) (lf 95118293082253)) (lf 88859811084653856798556166) (lf 8560262138234951729288) (lf 679987)) (node (lf 46732801122309) (lf 7449468967) (lf 6107619411) (lf 3309867)) (node (lf 6107127827) (lf 29140413874196) (lf 12839366271999406604316) (lf 1105987))) (node (node (node (lf 10000343173) (lf 1695796) (lf 10000343173) (lf 10000343173)) (lf 123708011454609) (lf 1153027620231053472) (lf 7449960547)) (node (node (lf 1695903) (lf 126458870415456) (lf 1695903) (lf 1695903)) (lf 26940786663433) (lf 5167947789) (lf 17248952545)) (node (lf 47830433718291) (lf 62125695688749) (lf 120960776315028) (lf 3342663)) (node (lf 103914386137229) (lf 104465886920854) (lf 53332690001951) (lf 16107233392))) (node (node (node (lf 1237127) (lf 131953610063926) (lf 1237127) (lf 1237127)) (lf 93469629776035) (lf 5704818693) (lf 131957301805228)) (node (lf 11879587985) (lf 1044931881915957384) (lf 647239) (lf 3178761)) (node (lf 118209782210711) (lf 91882494649641645491159056) (lf 118761685827734) (lf 3277149)) (node (lf 6375858207) (lf 33538661785629) (lf 53332488618016) (lf 131951596797976))) (node (node (node (lf 92918464454789) (lf 14228676692) (lf 92918464454789) (lf 92918464454789)) (lf 88253503491431971867082756) (lf 1646665) (lf 62129856716849)) (node (lf 1220629) (lf 3984712917445207425036) (lf 101553310987325458780586000) (lf 3326231)) (node (lf 88520954929289) (lf 132504104607889) (lf 1008925627771322520) (lf 3219847)) (node (lf 53328528793629) (lf 4228309039) (lf 7315677253) (lf 94569274638376)))) (node (node (node (node (lf 1597603) (lf 13892943916) (lf 1597603) (lf 1597603)) (lf 106113677910169) (lf 106115691421873) (lf 1071984270166769830)) (node (node (lf 918820095555379332) (lf 15033172047) (lf 918820095555379332) (lf 918820095555379332)) (lf 127004935774371) (lf 876611) (lf 2105533)) (node (lf 117108257235091) (lf 11879702695) (lf 1744981) (lf 3326257)) (node (lf 10604470418) (lf 30239992635415) (lf 123709890928797) (lf 1695751))) (node (node (node (lf 11074117765) (lf 15435874356) (lf 11074117765) (lf 11074117765)) (lf 8265006124671624741008) (lf 581699) (lf 7584194667)) (node (lf 2214731785) (lf 26391030841352) (lf 14832771277) (lf 141303352131776)) (node (lf 47832446984211) (lf 35737416605737) (lf 52232641470487) (lf 3260747)) (node (lf 8117414157133615939732) (lf 32988704620570) (lf 6376054815) (lf 10200973336))) (node (node (node (lf 13745036271621) (lf 12885549120) (lf 13745036271621) (lf 13745036271621)) (lf 29140078338083) (lf 117111478853765) (lf 7584211047)) (node (lf 1204243) (lf 3020251171) (lf 1695943) (lf 3326221)) (node (lf 1253401) (lf 106114751783081) (lf 119311441764553) (lf 3293535)) (node (lf 12819112095) (lf 12953559197) (lf 141302345441441) (lf 100066027552796))) (node (node (node (lf 92919001391241) (lf 15033983072) (lf 92919001391241) (lf 92919001391241)) (lf 94569074278532) (lf 43985364631620) (lf 62129655382064)) (node (lf 29139004465171) (lf 6936768500368374268044) (lf 132506252353741) (lf 3178785)) (node (lf 119307280490633) (lf 3557187603) (lf 6376087635) (lf 10470088732)) (node (lf 18143888220177) (lf 516127) (lf 7248560196) (lf 11274838056))))) (node (node (node (node (node (lf 286725) (lf 116559507521576) (lf 286725) (lf 286725)) (lf 53330676293661) (lf 105565935485086) (lf 61029808365639)) (node (node (lf 7379382255801213173892) (lf 13422420040) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 30239724216359) (lf 128107668906183) (lf 9445818464107210014928)) (node (lf 46731190542357) (lf 1433647) (lf 132506252353681) (lf 3211559)) (node (lf 972861642219094152) (lf 417811) (lf 53332555817045) (lf 425991))) (node (node (node (lf 2483101701) (lf 131952938975276) (lf 2483101701) (lf 2483101701)) (lf 123705863938201) (lf 106115557105825) (lf 132506789404841)) (node (node (lf 385055) (lf 117661971955796) (lf 385055) (lf 385055)) (lf 127005875298467) (lf 13826097346) (lf 140753327849660)) (node (lf 117108525670533) (lf 16040452267) (lf 50583239802948) (lf 3195205)) (node (lf 51129505521685) (lf 34088551759894) (lf 14832803997) (lf 14362001415))) (node (node (node (lf 7231862348606289805445) (lf 109963377180726) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 6644080675) (lf 1613893) (lf 62129722466349)) (node (lf 5436219409) (lf 97318121824393) (lf 13758931085) (lf 3227907)) (node (lf 100615582834835) (lf 62125695672337) (lf 47834259308566) (lf 3244369)) (node (lf 2214846487) (lf 4362575901) (lf 53332690051153) (lf 109961363914776))) (node (node (node (lf 22541666230281) (lf 126456722931776) (lf 22541666230281) (lf 22541666230281)) (lf 29139809902597) (lf 98530627489893313900199942) (lf 110620845065368920025317422)) (node (lf 3422740499) (lf 1417261) (lf 62127843418185) (lf 3293455)) (node (lf 17593863946260) (lf 132503030833321) (lf 123709622493385) (lf 3211631)) (node (lf 12819095703) (lf 4362592303) (lf 9445746397715736690848) (lf 10469629980)))) (node (node (node (node (lf 1204357) (lf 131952670539816) (lf 1204357) (lf 1204357)) (lf 53330676293649) (lf 35738356162593) (lf 56631426072614)) (node (node (lf 24740957888517) (lf 123158724870216) (lf 24740957888517) (lf 24740957888517)) (lf 56628540137507) (lf 8560262142083443769540) (lf 9445818463007429755056)) (node (lf 29139004465157) (lf 7449485359) (lf 5839167571) (lf 3326247)) (node (lf 2080612379) (lf 270245118056103956) (lf 53332555767837) (lf 12885426183))) (node (node (node (lf 4630814725) (lf 1597492) (lf 4630814725) (lf 4630814725)) (lf 106113677861009) (lf 1153027620231151792) (lf 128108541313192)) (node (node (lf 1302663) (lf 123159664394326) (lf 1302663) (lf 1302663)) (lf 1384489) (lf 7315529805) (lf 770110)) (node (lf 1237015) (lf 1450033) (lf 50583239688212) (lf 3227975)) (node (lf 121506572230797) (lf 12752183462) (lf 53332690034775) (lf 15435874311))) (node (node (node (lf 319495) (lf 117659958689846) (lf 319495) (lf 319495)) (lf 11208532131) (lf 46734143692805) (lf 16175177901)) (node (lf 10805715081) (lf 1044931881915957412) (lf 8707854109071898083468) (lf 3293443)) (node (lf 118209782161559) (lf 62126769446929) (lf 122060287959238) (lf 3277139)) (node (lf 6375596059) (lf 35738221977645) (lf 53332622934096) (lf 117657945423896))) (node (node (node (lf 79790579942186610048679940) (lf 1695811) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3557138469) (lf 7896134315035445444742) (lf 1974385)) (node (lf 10403094675) (lf 59926672416805) (lf 53331750363153) (lf 3211543)) (node (lf 88520954929301) (lf 106114751733905) (lf 1008925627905638600) (lf 3342703)) (node (lf 1318945) (lf 4362592311) (lf 811043) (lf 123155772080156)))) (node (node (node (node (lf 1335431) (lf 11543273516) (lf 1335431) (lf 1335431)) (lf 88521357631641) (lf 292768064666468384) (lf 131407143297191)) (node (node (lf 95118293049477) (lf 14228774996) (lf 95118293049477) (lf 95118293049477)) (lf 88859811120685952352403462) (lf 8560262142083443769480) (lf 6577340466)) (node (lf 83417800140907063963435012) (lf 7449600047) (lf 5839151123) (lf 3178801)) (node (lf 10404368998033204142098) (lf 270245118056103956) (lf 12839352759550854397980) (lf 1597575))) (node (node (node (lf 11074084997) (lf 14227767348) (lf 11074084997) (lf 11074084997)) (lf 7084274890716363292816) (lf 1153027620096835744) (lf 7449960491)) (node (node (lf 1695919) (lf 131956428636256) (lf 1695919) (lf 1695919)) (lf 26940786647049) (lf 7315628109) (lf 17248952513)) (node (lf 30238650343447) (lf 35737416622121) (lf 118761551593620) (lf 3162443)) (node (lf 121508719730837) (lf 104465886920854) (lf 6510338079) (lf 85772107743256))) (node (node (node (lf 1368199) (lf 12885450816) (lf 1368199) (lf 1368199)) (lf 1351717) (lf 97926090784102505085681668) (lf 1957999)) (node (lf 14027071633) (lf 1044931881915941000) (lf 778319) (lf 3211529)) (node (lf 6715326495144419672198) (lf 97318524526761) (lf 999917878962077846) (lf 3342685)) (node (lf 3468267126628559306774) (lf 11658630518499183001628) (lf 141302345490649) (lf 92369446043676))) (node (node (node (lf 92919001325701) (lf 14362001475) (lf 92919001325701) (lf 92919001325701)) (lf 95119098552483) (lf 44535120453701) (lf 62129789829200)) (node (lf 15944596496403) (lf 3984766962290204639244) (lf 101553901283135817486237712) (lf 3195163)) (node (lf 119307817394327) (lf 3691421747) (lf 6376104027) (lf 10200743943)) (node (lf 35736342749209) (lf 4228309023) (lf 7315677221) (lf 11274715176)))) (node (node (node (node (lf 873787397950718084) (lf 116559775957036) (lf 873787397950718084) (lf 873787397950718084)) (lf 123705863954585) (lf 106115691421857) (lf 127558852591782)) (node (node (lf 918828892453707908) (lf 15034081376) (lf 918828892453707908) (lf 918828892453707908)) (lf 100617059377319) (lf 876635) (lf 1941725)) (node (lf 117108525670547) (lf 12819243183) (lf 51132995625029) (lf 3178813)) (node (lf 1286173) (lf 34638307581975) (lf 15101305037) (lf 1105999))) (node (node (node (lf 13221601413) (lf 16107044916) (lf 13221601413) (lf 13221601413)) (lf 1335331) (lf 680003) (lf 62129722712109)) (node (lf 3288473609) (lf 26391030824968) (lf 15906513101) (lf 3162371)) (node (lf 47832447049751) (lf 26941055115281) (lf 47834326425623) (lf 3293515)) (node (lf 8117414157133615939724) (lf 34088216248346) (lf 105784551419033653416149022) (lf 100065759117336))) (node (node (node (lf 22541129293829) (lf 13893107776) (lf 22541129293829) (lf 22541129293829)) (lf 3020202019) (lf 918844288368394372) (lf 62129856897071)) (node (lf 1543675923) (lf 7181017131) (lf 1827023) (lf 3162383)) (node (lf 18143619768341) (lf 132503030849705) (lf 119311441764505) (lf 3318163)) (node (lf 14966595743) (lf 12684992669) (lf 9445746397716005191888) (lf 105563585773596))) (node (node (node (lf 110511187435657) (lf 15435874371) (lf 110511187435657) (lf 110511187435657)) (lf 1368103) (lf 40136872591368) (lf 132507191877809)) (node (lf 46731190509587) (lf 8707709976289488486564) (lf 132505178579089) (lf 3244321)) (node (lf 119307817394313) (lf 450611) (lf 6376087579) (lf 11274616839)) (node (lf 35736342732825) (lf 4228309039) (lf 7248560164) (lf 13087604776))))) (node (node (node (node (node (lf 286739) (lf 117659019165736) (lf 286739) (lf 286739)) (lf 35736342700049) (lf 105015575691422) (lf 61029808136231)) (node (node (lf 7379454313395251101828) (lf 13893173320) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 56628003282983) (lf 119310502109321) (lf 9445818464107210014896)) (node (lf 29138736029701) (lf 3288719403) (lf 8265082710607389065360) (lf 3227943)) (node (lf 972865490711134344) (lf 33538661834789) (lf 53332555816989) (lf 1105972))) (node (node (node (lf 4630585349) (lf 12214255668) (lf 4630585349) (lf 4630585349)) (lf 106113677893777) (lf 141300197728433) (lf 128108608430249)) (node (node (lf 9961593105864873607174) (lf 123159530176596) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 127005875364007) (lf 1679437) (lf 7449862207)) (node (lf 702645114753925252) (lf 12819226791) (lf 50583239802900) (lf 3227973)) (node (lf 51131384602653) (lf 279253416822489110) (lf 14832738461) (lf 14362402902))) (node (node (node (lf 1105927) (lf 12214460470) (lf 1105927) (lf 1105927)) (lf 2886000675) (lf 46734412161093) (lf 7315497005)) (node (lf 2951695242168969035784) (lf 128104984289445) (lf 15906611405) (lf 3252619)) (node (lf 118207768879251) (lf 35737416572945) (lf 51682885550102) (lf 3342673)) (node (lf 4228128799) (lf 4094074925) (lf 53332690051105) (lf 10201194520))) (node (node (node (lf 40133852274697) (lf 131954281152576) (lf 40133852274697) (lf 40133852274697)) (lf 3557105701) (lf 98531217785703672605851654) (lf 132507192058031)) (node (lf 5570224147) (lf 26941055131685) (lf 62128917192781) (lf 3326223)) (node (lf 13745371906056) (lf 106114751766673) (lf 123709622493337) (lf 3244399)) (node (lf 14966579351) (lf 4362592287) (lf 9445746396616225063072) (lf 13892812828)))) (node (node (node (node (lf 1335429) (lf 11543150636) (lf 1335429) (lf 1335429)) (lf 87045020344130017658339344) (lf 292768064666468384) (lf 60480052314150)) (node (node (lf 42334217805837) (lf 126457259802696) (lf 42334217805837) (lf 42334217805837)) (lf 56628540203047) (lf 7969930299079227113608) (lf 811091)) (node (lf 46731190509573) (lf 7449468971) (lf 6107603027) (lf 3162411)) (node (lf 1946378259) (lf 32988906012708) (lf 53332555702301) (lf 12886007872))) (node (node (node (lf 2508919334607006007301) (lf 13422362676) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 123705863905425) (lf 1153027620231151776) (lf 131957033337000)) (node (node (lf 1433735) (lf 126458199326806) (lf 1433735) (lf 1433735)) (lf 26940786663461) (lf 6241755205) (lf 7382745150)) (node (lf 17044108140563) (lf 26941189365801) (lf 120960776315076) (lf 3260743)) (node (lf 121508719730843) (lf 12752183446) (lf 6510338139) (lf 15436144742))) (node (node (node (lf 581639) (lf 123157516910646) (lf 581639) (lf 581639)) (lf 11476967587) (lf 4899512325) (lf 132507057627309)) (node (lf 11879456905) (lf 8560081976655523119240) (lf 1695823) (lf 3326211)) (node (lf 100615985488019) (lf 91880723694654925561987088) (lf 999917878962077846) (lf 3342675)) (node (lf 4228112407) (lf 35738221977629) (lf 53332622934048) (lf 123155503644696))) (node (node (node (lf 79791760533807327459983364) (lf 1695939) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3020201989) (lf 8486430125394151096454) (lf 62129856946257)) (node (lf 10403111059) (lf 59927477755949) (lf 62127843385361) (lf 3227927)) (node (lf 84122774184073) (lf 132504104607913) (lf 1008925627905638552) (lf 3252619)) (node (lf 18144022470681) (lf 4362592303) (lf 7181492323) (lf 126454307012636)))) (node (node (node (node (lf 1335443) (lf 13087637548) (lf 1335443) (lf 1335443)) (lf 106113677910173) (lf 35738289045536) (lf 130857454854342)) (node (node (lf 112711552966797) (lf 14362001487) (lf 112711552966797) (lf 112711552966797)) (lf 96218610196643) (lf 8560262142083443753096) (lf 2105581)) (node (lf 83418980732527781374738436) (lf 4058562945784431853606) (lf 6107586579) (lf 3260721)) (node (lf 87421711769747) (lf 32988905898004) (lf 123709890928845) (lf 13422362631))) (node (node (node (lf 13221568645) (lf 14362001460) (lf 13221568645) (lf 13221568645)) (lf 8264866511433774596240) (lf 1597507) (lf 495455339820105770)) (node (node (lf 927837191354318982) (lf 131956831289446) (lf 927837191354318982) (lf 927837191354318982)) (lf 26391030841380) (lf 3984911095072614285324) (lf 17248821441)) (node (lf 47830836387863) (lf 62125695688745) (lf 120960574849172) (lf 3195211)) (node (lf 6936696433977169445004) (lf 34088887402538) (lf 6376087639) (lf 92369177608216))) (node (node (node (lf 1630343) (lf 13087801408) (lf 1630343) (lf 1630343)) (lf 29139809902627) (lf 117111747322053) (lf 62129856929895)) (node (lf 14027202705) (lf 1400875) (lf 909391) (lf 3227913)) (node (lf 7895918115861830975622) (lf 106114751783085) (lf 122060220711062) (lf 3211615)) (node (lf 10805829787) (lf 106115557073053) (lf 141302345441489) (lf 94568469331996))) (node (node (node (lf 110511187370117) (lf 14362894422) (lf 110511187370117) (lf 110511187370117)) (lf 95119098552453) (lf 40136939708425) (lf 62129789829168)) (node (lf 29138736029715) (lf 130304007577741) (lf 101553901350691461298487312) (lf 3244315)) (node (lf 119307280507017) (lf 434227) (lf 6241869907) (lf 10201653272)) (node (lf 53328528793625) (lf 516151) (lf 6644342821) (lf 100066832859176)))) (node (node (node (node (lf 1089541) (lf 117659287601196) (lf 1089541) (lf 1089541)) (lf 123708011454623) (lf 141300197744829) (lf 1071984270166769830)) (node (node (lf 253969) (lf 15435874383) (lf 253969) (lf 253969)) (lf 127005338443943) (lf 12175328519692063703106) (lf 1941693)) (node (lf 86321931657349) (lf 16040468655) (lf 51132995624981) (lf 3195197)) (node (lf 18143888236565) (lf 34088551858214) (lf 15101304989) (lf 1695879))) (node (node (node (lf 11074183301) (lf 105565330604086) (lf 11074183301) (lf 11074183301)) (lf 2617548835) (lf 811075) (lf 7315742765)) (node (lf 5435957257) (lf 97318121824421) (lf 14027432077) (lf 3187075)) (node (lf 84022336846697872777953286) (lf 62125695672361) (lf 52232641372183) (lf 3342667)) (node (lf 8117414155484147122316) (lf 1548349) (lf 123160269275294) (lf 105563317338136))) (node (node (node (lf 40133315338245) (lf 116561118134336) (lf 40133315338245) (lf 40133315338245)) (lf 3557072931) (lf 954875284410613892) (lf 7584210991)) (node (lf 1812111379) (lf 10994736874783114616866) (lf 1958095) (lf 3211535)) (node (lf 13745439023113) (lf 132504104607919) (lf 123709622509769) (lf 3342687)) (node (lf 10671579287) (lf 105565801250972) (lf 8302034753247350751392) (lf 10469531676))) (node (node (node (lf 110512261177481) (lf 15436636262) (lf 110512261177481) (lf 110512261177481)) (lf 25841275035683) (lf 43985364631560) (lf 141303419347177)) (node (lf 46732801122323) (lf 8707709976289488486540) (lf 132506252353737) (lf 3277089)) (node (lf 720660063086346376) (lf 3691405347) (lf 6107586587) (lf 11275395112)) (node (lf 53328528777241) (lf 4228309023) (lf 6577225764) (lf 109962437656616))))))
set_option maxRecDepth 524288 in
private def p2292840 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24c4407495f85a6093416a495d8446217a4a3c29d016d25160128023124f0f041cb42978f0e1f640c281870232085400e80b7052e0d741694905824223fe2d28532854715ac112818683d723fc02e81eb00be1ffc01280270546188c48e880a854707ac02e8059004e008c012812d00be1ffc02d87b70fea249c3fc877f100602e400f890512c615a4486818712d6086c15180b691ff07ac02e87f500b2009c011812d00be1ffc02d87b712be23fc48242a38546251a47fc1eb00ba007c02c8023004a02e4096805f0ffe016c3db895f0ff2067447f87f307b215a43bf8969128a0d5c170895d049a251c4b1c9590fed257e02e81eb124e1fd249dc64d0d490e361b2893a83d70e3402d81eb0f75250e15082d083d7249c0f5438d83d60e34493c3cf124b00940118396871b017c0128027071a249441749078de21cbe3b4872e871b1e1c02f882f071a04b405c80250046009c02c801f1286241c493495b88d6154a493c18712b625a413a82d1124e0b524adc833105a20d422f891708c220e410e80b706aa0b4c14f891f1075250e0f5880f07a224f605e80bb0831249e419831b016e087441c8917106a25a414d8922923f17a430641eb80be016c012802703d61f1449c805b03d61efc48f836100b2008c01287bb05a625643de82a100b600940138926924325044ac87bc923f016c0f587bb11fe1ee22eac6b7086907ae096805f01720094011802700b2007c48f81eb0baa2162488c27506aa0a5c16745d58baa189c49045d58f1e175442f896904ea0b4414d89208bab20a43c7885d0baa02dc1aa891105a5175648b85d492230a744ac883e91bb0a5c16545d590c615ac49e41eb923e062c096805f01720094011802700b2007c1b088dd10d6221c3cc882f03d622244ac884512aa02dc10d817f0236007413a8299059507ae3cc888706c225644228955122e02dc446821b0806061c21985d503d5237648f819d025a017c05c80250046009c02c801f1236257c313895b11ba24743d748dd8c52189c4b6890d06c2258c16188dd053225ac4a1891091bb23741ec895c92c724341b082cb04ea25ac4b1891108060eaa4b6c90d015e25544b6829712d6258a4b6c955015e24341b082cb12c609d44b5c5691232253400e495b921a0d844b6896f12b6245c44e80b70436100c4b5496f922e1eaa4adc90d12b525b6486895512b5257e1b082d505a609d402a895f12d2256442582a1123a22a24b5c3d9085525a62b4891912cf00744b2c4410886124a4b1c9591095257e1b082d300aa24344af89450ac6245c49f88ac92c30dd41cf495f921a25044adc917109e25661ba839292372434172882d10661e1c4ad891b106a15a448c8187003a086c4ac495d85f60bf4265809a92b7245c41c4959852e02da4abc187043602dc4aac29d128d254e00e82990755254618e894f83b602da4a6c4410886128c437850b091d252e14c83b0929315a448c8187003a086c14c80b7128f10041d54945830e086c49680b69287100c1d7494186b60a74169492d89b2136c24a491f80be247c40c88ff105d247e09680b9004a008c0138059003e24b448f87831036204c486882107360d6c05b821b030e15a448b881c92670d6c05b492d825a02e40128023004e016400f88ff105224b4499839a925b243441c878710660d6c05b821b030e15a448b883491ff009401183d3072d0e6e16a82d3049a09ea1c6c38d0735117e24a84930972117a1cdc05d00b6027c05088ff07360094011892c927f14342944905920a245c402438d813e028402d805d11fe0e7405e80bb082e0e3249ec21d030d24ee326868c9273189c493c5ff0bd21f421c6c059004e008c012805b00be017405d827d013e028447f80bd073a0e6c1c68393124d24de235861c92071bb4207c7730de90e361c6890307a2103a1c6c3d3071924d63478528920720bc48189338c5224c6497883c9207240c497c6430c01241e2b585690ac620e441a88370b1a241a496c3930fe924ae495836106ca219a495c81306de209248dc82f101e20a41b082cb04ea20b43c3891b1069249e493882e92530b7c3888704924f203c414836105a624963138923923a20ea490c91d10c9247e3138823123b17a42ff49198ad2246248dc569003a246608d8184922f163429647118ee61c4248ac8730039244e27f849492231e8c44a80b6921f14342f48694920b2024482856b030d24362b58231030d242e35b85e692130dbc34349078a1a14aa482c7f904622022481c8290fea20f41b782d292030dbc34548ff800a000c000813f05221bc4384c7690e1123f61fb86ac91f7029c24f86df0ee61cda0abc3ad076207940ab48f98b3614ca47bc3ed082123d626384a491e70f3c478c205082523be2c682050b9d23b62d885ce91d716ac35448e9823614ca473c22f016d239605380710dba1dc436948e381260c0a373c7330da3029c36886e691c309841c748df84da0e3a46ec2510555236e222852891b3099c1c748d78416104a46ac3770721234e18182ff049e0b8a468c009014e1b043b986de8d8f0024362c6c70d89233e1ba8390919b1144465c009093e1b143b7873891931b743b88714918f189415082d2918b0a2430588c38d220e7a460c28f0cba182a45fc5430d260e8245ec4e70b1e174a45dc5870b5a173a45cc3430821) (q (ReplayFast.packedGroup 6 0x1a2a525c50d0a8929260968a478b561542522c371148701fc16945ad8a2616b42a04a41812608840e046bd8ee21af400447278ede1c9a51fc3090ced28f60858111041d28ee09c81669473020416946d78ede1b5a51bc361085928d6264809a87bf0b941ef4a338222284e50983908e7f1cfc24f4a3184ce0af2517c27d076928b61bb83c1072128ae1ba83a29453156c47f4a2789da11fa4a7c3b1075e0c9c4a74199833203c2512c29d0759288e1f083b49443169429b4a1f821605aa50ec0810925286e2f785f11195283602c8a0c943304d409888d093b3112c4ec4a1789d6120250ac39314271a4c2934a11825a283e2d58556941b09f415d4a0b82720e82504c4630c19281e1b38357016d281629f847e94070d3c464c8c9014d28061e4839093ff0ddc1c746df8dbe029a4fec37711bd27ee23189f98bd218224fbc26712b927d6079839093e7040c46a49f183c6066a4f7c097060127b605387410ee21b724f5c651131d27a615083ac93cf081420c44bd897a12ec35249e58a1a149a4f1c33b0831278608289bc93bf13ac2e949dd878a277239cc739093d27760fe841293b7143429249d98bd217ea4ebc14d0aa52756225860093a709f415b49d182162626105816481df03bc4c449cf8222271a4e6c5e90c8617f24e5c44b126b24d42ff49c9889624fa4e3c58d138b112c29649c387c6104a4e0c411137f0f841d649bd83fe26ee035816a937305341d749b781e609541c949b5812e07024d9c151076126c60858528935f0a844bf49ad879223524d5c3c9135304441c849a782160e4a4d2c32d0855268e1ed82230d4a132c0e049a186de1a324cfc17305952676314868c93371944352499988b200e42664997878e0e424cac2990759264e13389588e770f0c20846cb893e1b2c39d4991825a256a4c7c0970605263614283f3073d262e22b855b0a5d0c86190825105c526260ef819a930f19542308620930b0f1c4c1c37711c1239e10e88e6930313ac23f497f829a0ec24bec289073d25ee025804d074525e614482b691ef0f3447b497785120ae24bac10b072d25ce116836d08651ba606980b6822f002408b86bd0ee21ba24b8c149016d25be0f6841292db1f9c3f084a492d70d7405b496980ee116c249473586e60d7c05b46bf8d7e1cd424f4963829a256a4aec37707820e3a4abc5e90bf9254e3b986c0929b13c433d494988e2189c2364945817a02ec20b493d8c6218cc2fd493983c616fa493c50d0a85249623e80bf08f5248e08589218722244634985288bab17a430541eb91561acc453405f84460894431405d86c2253202dc3f70741008611885d4803f19843544001803e01743fa805b0f6e017c3ff8001025a02ec0128023004e008402c89490faa249c3fc822303d6061c4028563127e201a0d4c32705a5065e32d8674803f016c0d48021004602ec48887bf00021eec00f83db12921ed200fc05b0352007c02c80270046009405c805f025a24443dd87bf0f8a248449c83c90f6a0f1c3dc8923032e1f2a491c3c90f6a0f1c49187b89243016c0d489250f75065e3e487770f860d844af801d023a24840788197016d248e1b087c90eee257c1698921016e24fc10b87cd0856100c0f482ab123711ac2ab491180b606a40118025124e1eea46ec737093d21ce31388648353000409680bb00be0094011802100b2007c0d4886b0f3220bc493885912921f8c111817f023200744a283c710320d8413a82cb0532256442241a9825a008c0138059035224f44398829044607ac488818690e704b4011802700b221cc3c7822303d6061c3d18563127e1e9a439c01f00b2008c01280b9025a067446e895910e524361e3881091bb007c02c80270046009446e85690ac604b44a2891b02fe046448683c71246007449f887692470094011802700b224fc40f836104ea0b2c14c89229237088c42f890d927e218246ec12d0172016400f8925121a061c111885d11ba0f1c409490d90ae243448d494586ee0e5249ec0250046009c4938945127a06a400f80590046009405c812d124e1e1c419882d0786203c46ec187030a085408c88dc929b09d416549458ad224462b18910925b08940c04923927e2564426491b92ca18a44a641a9800202ec01280230042248c0d487d9025a02e40128023004e016448d87dd0fce1dec496491b8ad2158c3f4893f0fd506a600f80590042009c01180250172017c05d812d0002248c4a288291236203c1e581a892930f240d449458792008401180bb000206a2498c5b10d59248e49189270fb1248e1e281a891bb02dc00e835504ea237214bc3e1075d000602e800112461fd20f5c56902420602000c00100b6248c3dd400183d604b402f8059052e248c414882f0fb2088c0c38569000220d2439c945126215a442f889510e61e8c425822312aa05fc05b81190806254a4a2c7e10ef61f9c3ee87e912921f6a498c185030e04844ae492d92ae25643ed4923804a008c37ac37707251b0e2cf82250aff13fc2b585e6800307ac02d809f0046009c0018001127e050437686c30dea06542bf85790a550a5e02f8297128a20ba14bc023004e0a5c2b48563128a244641a893f106d0a5e0128027052e189c4a28922852f04b402c8187030a07ac05c8025004e007c4b2892d128a1e1c3ec82970232085400e80b71222) (ReplayFast.packedGroup 6 0x77c0de4b2d8ba219cc3574b2b8c7617ac2fe4b298a1e16142934b278cb218ec33b4b2587f61ab2591c5ab0d591f0e00887c296430fa44ee4b1f820628b258ec435085e100c5034b1b8b12149a58cc3e115dd2b4642e8ad0962f2c5c326865111462afc00c801b00392c5e1ee864d0fe12c56025804902cd2c4e2a086a91623118432a8616961f0fbc1f886cc961b13d435f874096171a94584c64b16012c1e1f486ac960b0fa44984ad390662b4a581c2630bf92c06424801b002200643c84aff865219a257ec0ff0226232a57dc3db03812be622585fe95ef1b3c57ac5850b161cfa579c4ed09c62b92578c6590e912bbe32d86aa95db1b34396846695d70a2448f4ae987b224ea573c0a70dc61c4c37c82df032a0ef2572c5af0b6a23ea571c065041205aa570c06b05790b6e16d85f104952b7e03082b881170cf404582f495bb22541ec8aaf957e2aba56dc81b104a192c55d4ab38b8607fc5594ad984ce0e4a55dc01115752b5e288852695ab20cc352864b15a7006c00c80110ee52b4600d801900221e0a3d1c6a50ca2217455f801b0f452b3e0858390953f062c54f4acd8d560ef41878acb8c6a2b26053876b0cc92ade55f8ab6958f04b402d4ac589ce23ea551c12d15452b0e31a8ac180121c4c16f4abf8d4a19440084abd8c86275255dc01900361d6a481c0e3032a240c0a0473b86761cea55cc3f706fa2aa6554805a956f1a943288ab5803600643cc4ab3820a05ac0b2806100ca2acc2c685d30a5a134421c8aa8956721e444d8aa995520e7a558c06b13012abe35286510f87006c3e14aa9850a2aa2556c57d0d892aae16c88d095530a0450c4aa784c6255a52dc33f0cf5252626986e708d124561e283c30fad237616d83b69107022c27680c690ff098c15e487b90021fec468487784be21be43c889b0f522342435c3610855215e1bc837b0d8d131e06c8a8d05fe131429b40d9898e130c29b407380e60362421c5eb0d2920b62d785b10e7e1b2c37286cf102f17b434a47fd84ce1f523f0c37507411f0e00c877a8f67110429b47a380321e0a00ec7b300391e7e3d587fc8f331ddc3e147918f161f823c1c78f0f211dce3c387728ef71e8c48a47718f4e1dc23b7c7af0edd1da63bd87688ebb1dfc3ae475b8f061d6a3a7c7990e9d1e5626d8948894b1e7c2524721808e1c82221c057088510de3c9843688e3136c238446d89b611b2237c4db08dd1d363cf874c88d3134c234446789a6119a232c4d308c911a621d846888cf10ec233446588761192252c7950949006e00d84a48023004425240198032129200ec88300391ff643d801c8f871f0c00e47e1908600723c8c85700391dce416801c8ee321dc00e476f90fe00723b4c7e100391d763fe801c8eb7205c00e474f90d600723a6c86f00391c863c8801c8887110c00e4437886e0072251c4a300391106220801c8d9f1c84367471b8e421c6a386c7210e191bce39086f28db71c8436d46d98e421b6224fc75d093d029e3ae80a680131d7400447298eba1ca23a5c75d0eb51cc63ae87308d931da436445198ede1462383c76f0e0d1bbe3b786ee8e5b1dbc39646e18ee61b823a4c77311b91b063b986c08e4b1dcc392471f8ee61c7a36ec7710db91c3e3b8870e8a331d2c28c473d8e9e1462372c74d0a311b863a48518893f1cf424f40a78dca029a36ec6dd014d1b3637080a680131b3400446c98d920022367c6cf0011286e0298a5a91eb293447a4a198096286239bc4d70e6d259621f8a1a88bf259422f48e5809223924d1c5a7134529163148a4492d315a44b449498886252202dc37d00b50a56026829485230134148413f809604fa149c04d0525146621e851889eb134427a466589ae19922dec4d50b79115621c845480e30124038406f809201ba036c04900d911a6027846888cf013c2334465809e1192279c4d109e513de26884f68287012c0a1414180960502043c051010d020e0288082810b0144042450989b21422283c4d90a0d142e26c850a82b3014c0ac415580a60552154c05505510aae02a82aa8b7f13742df445d88821172334c4df0cd1170626e85c088e3110c238446d888611b2335c4df0cd511be221846e9273137449c4aa58cb61752551c55711312a862358616943b11ac50e46e38dc6029a4a9c00912a61bb2360c6c100112a7e07981ba953b112c23e4a9b8caa182a4a8c0d312a12a6634885fc952f05441d74a958bfa2a4e348839286d70dac1ac80b68d8b065400486c50ded1cde24f86650e6e1dcc3b247178e2e1da437f4a9180f6293c0c484c900720272547c5ab0a99054e0a983ae951b131c26482fe951715842a84a8984ee0b2a543c14d0a9d2a1604081889507099c3db4a818976131c3444a7f8216285253ec5bb0b6e23ea53dca690a4929de53b80a694f31954310420f814e083c53bc6dd0ee21bea53ac6550d0d29ce05580a9080d29c626e84d90bc9155623585548dc71da43714a6f8a7e183252bc37512f923d652b88f494db0f842184a6b86ea2362534c68f0a4217fa533c14d0aa1299626f84db0c3d251e1d783ad0292251a47ac8f50d19298e01f812a94c319543554a5f8caa23aa52ec12d0765296e217843503ca24ca52cc403080202da52bc4410886123252ac36d1265294e1d482ca94a305340c34a4f80f60362526c4df09b2))) (q (q (ReplayFast.packedGroup 6 0xe82557cb2b169219043a4412f81f204bc0b249ed8c8218ec2fc873f0d9e144407c8528936b19dc33d831313da13ca044c0890f9626d43e58aaf077e20d41bb89850722207408183dd0fd12ade3258090955f1a9444a8aaf10be20d41bb8985103a1944133838f07921fa455acb3308692abe44a8aaf156926d64da83bf156e22ac0f586b510be2b9e1f488d6956f20d43e1898510be0f6440e4ab5972220724dac835130a20741bb809115b203cc08189b50fd11f0e1f4834907821042048c8950f8502260448091156a0efc3dd8377130a0e443dc811107ba1ed255ac7c9156e1ee44c287ba83571f240088ab4812302240d58091021604145738b6b0fb12b9e08586a5107a2b8e3258ad2959b0cf415e409181220efc5d78b6b0fb22c8441483d9101e07ec58d8989162a2d4c5ad8263126a2b8c22884530dbe2d5456641fb80ca07ec0b54ae387f20cbc3558313056d2b361318b5b12ae17f40458acc8123262458a8b5316b61a9431c809116361b6c56d8263079624d44ab85fd011611442298acd8d221a3c2f5874916fa1b7c0c783f915991b6e326865105e502463528639162e024456d42f39146006c0088b928123262458a8b5316b6098c49a89570bfa1144229868f0bda17ac29380910ea61aa435683f707f219943b3876d0e0e1b4414a833d056d024658a858515c61d2439f86df0db60cbc16c809105e506ae0d580f3021604143ec8ae716d70f6c1ee882916a32e444074ae78d4a07042658ad2881f2c04328881083572d6c5a78ae7162a2d4c4c486df0da21d7c2078b6b07c20fa40d583bf175e20a41ec83db101e1f6419f8b5083571a9431c81ab17622dd6196843096a32c6c5a88bb096d726245ad86ad0d562dac2de86590a1a2dd25d8cb150da21d1c36f89890cf619dc5c084f30cb226ec3a48b1b0425103e5a78b5316b62b9c4c4840e8f471e8c4094baf86ee2b3a5d6c80f0ca22b4a0d5c1ab10512eae1ff83fd0dbd2ea631c8ba784ce2a525d2c267056d2e8e2da86ac974309642fe4b99839e0592517c3e1145d02260448b990f7e2e8407987bb130a04443dc87b507b2070404a8097156b1f2455a4ba18f760ddc5418392973b080c2e94af18cf62bc427886de97330fa45cc87d30d661f3c5c887b917361ed41ee8b9d01e606ec0c587bb173f0ddc1e083b8973b28b43dd4b9b878a23c25ccc3e9069210445cbc3c10f751d4e5b585270ea6164a5cac2b7004a0aea5c9c01900392e461f4873a971f0c343554b8d80d60ae25c5cb5706fa21025c4c5850b9d2e1e2f8860c970b012c02481689707134426b8678970312ac254852c96ff0d2420b4b7d8e7e1b3c5bdc383102d2de626884d50ba12dde273858b0cf612c42964b758ea61d225b9c4e70b1617323a9c527095e14a22c9c6cb0ea6164a5b8cb6b0dba1b8c3a887590b7a143449f8527095e164a573c06502d6030c0608ae3014226245a98b15057619e415e865b047e2b9c349837d070a14a414a802d16971b043824ae7847e26245a587050eae2b9c14a4b6f8d6e1ad445a4b558c7e1d225a3c1a70a4d2c6e2878b1a95cf0fdc5058ab98d5a2ace5b585bc931310f421c8528881f2c545aa86de82bb07d41f38412818f0cd41f2841081132d6c5a3840f01e6042c0828109104e20ac3ec83f700b62ae45b7815d10521adc35a83db107220f40e08089018d103e58a8b53081e0194571816702d6081c4c483f702621ab45b58ab310521adc41c4ab386ee0e4c5ab825704ca282c36087570b79262641f86b7109d103e5a98b1516b62acc1f489dd13121cec35686ab06fa016c4be839f16d604c4142828115ce1b7c32c840f032a2b325a9cb61164a0592559cb1516b606ac413882b10520df41fb805b15721adc35a86ad0d560e7c0988005107220f45b58659050a2acc5738b530dbd2d1e1cc8b4707d2277439d8b690fb2203c1ee898901e6070404b8ad293130fa45b786ad16da26225b7c347040e105a5b6c1f503a205924c4c3e90d5a2dac5b4882b0f0a1aac5ad898910721acc41e8b4f0cb21b7c37187490eb216f44f284af127d2dae28785750a4d26261f4840916b6170c1058b0513121aec20b866d066a1b8c3788143070a144407186950bd22b325b4c10b14592d9e2d8814296cb143c2c285818b5e16025b1c50d0a22254e4a9814296bf15f45af4b2583a22c925b0c1c703921ab2109ca7704252d7e07186c496b7135c26a86a896af10f421f8694968f2d5c5a28785105620c441486b70d6a20e441e8b5d169e2d1c079810501f204243ec83db038202240638b5b0dbd031e032834b09e2031a5a3cb2915c62d1c36f4b5d8b6a2c925abcb450f0a20ac41888290d6e1ad441c883d03ee08245a786df16ae03e40848b5b8d822d661c182590bda29a434a4b57906220ac3c28b5596522d1a5a9c33f15e22d4631e86450e912bc633d867709ce2bc25a7c3f9169b197c3554b47968e1a4c1c183850a52114c3604b4796962cac5a389349697096413486c10a221a542fb852896932cac3008b4788a21d225a2c10b03570ddc56c4045835614b4044844500892cfe4018b3e9687195430c4a798d5609f453c4b418c821ce259fc011003600643ae4b3d87d22bba59dc44b0a512ce61ec8b1c966f100c39a4b3587c210aa599c2f7038206f4076801102512cc632d86a8965f) (ReplayFast.packedGroup 6 0xe0c16d4949809e252256dc6db15b52ba635a8ae89577206c55d479580ae1e52238c05708e111be02b846e835b062c0d683bd05ae0bfa24bc56b092d2be62f48af89a4309f448f4d1f819a021a68ec44f04e217fa68dc4b90a1134662318c2291c70f5c4714c239846151268bc36d19ad12162ab84850aa1345603c8a889a270a8449b4c078b6216bc6034d118542189c30c43338c860ccc33b4d0f8b422b4a686c5371a17049408e877299ff190c67f4d0987c224c2683c5831389341602980570aa52b7656e881c996f097c65b415799ce055a236c05708d9054e52c8153016d340e1ed8d018b4e1a9267fc3d9101d28de1ec8a3699fb05442ab4cfb89da08342e94cf989da1742504c5e9141133de224844f119533d61d881e5075933ce0f4855699e324e42ab4cef8cd61a2a676c12d1495195e32b8ceb85ba18da674c64304da255a673c05300aa0ec201ac2cd006a0b4a5e9cbd30a89339613e85d494bf11ac5508a5f0a99338e1f786630d5533861fb893099bf0f843564cdd8caa186a66dc3f715dd2e8e5d58ba30dbd053e52c814f016d0e9e1be83f7074d053e0a783ae99b310f421c852a99af01fc16a4bb1841a10341db8241060e234237cc6e30df22ec266ac619090a1882669c1210ad214c2668c2a50761333e0c18033030d333654c839484f3003400b8278819f0b3406782d09997044408187ca99930d2420849018d6a2402663c5590b32300a374c1d70dd1187e313846b0c3d3316191832704a5330e1e583b8998304444f24c6398c60e8a65fc26706f632f607b8392997714a465cc68f0bf532de2fc89ed0a1e14a265ac37507a6237a659c5870b5e173a658c145076132be27585cc979f17ac5e74cad8bfe32ae0798c4c9953196c3054ca786da0d6c52c80b7076705241d94ca5828a2462651c14d0aba154a650c103072124de313893680430f641b08020993f18e464ec5830d49326e2c385af0b992a4e2978533088a03cc54985fe8e471af4391845499330f3c64bc58d146532560a48186992706240ec818483a70c2c2e985cf018a074c3664c918e0e1b32647c30d0612182a646c1111243112c4904c8b81020b52644c6b30719321e12f827110ae1b04642c0fb0721320e1c786910bfd320612f86c698ff04444e44c7d84ce180263cc22718f131ee1b2898e98f3085c05b4a758c6e18a453a4c77817a02fc33d4c75844610d2639c0bf01761742638c375071d31be39c823f0d8d31b60f6843298d702ac0424c6983ee05a2633c4630a8d3196142828111a1318e158816698c311142974c5f8d26151262ec16718b703e408486c098b304842984c57844604840c14c55841a1062629c1ed02fd314636f86cd0d82215c07b8390989f2a641c74c35844e085c52c8c34989b111429b4c4b8cbe196447d4c4989d6065a623c277012a0b8c17d4c4584fa183a621c4e311f5310606e813e987f1454377813e987b15441d8832703d2101261dc65b13f127ee32d89fa98730e4461bc0f30a650ed615283b4986b281c2164c3389d61742618c6730d5530be15083b0985b196c5fa4c2b87da1ab25a0c63b168130a6072813e984f112423d4c2590ae0e4a611c68f0c11308629a85330b42117260fc1230a6a307601b8184958b13c4562431f8d1a1a1418f866a95fb16142c58afc9837190c33b4c198b6217325f5c103072d24ce60c8beb14b2085c499842c9833089c1b68434980b112c0858c04982f07742e04c1591822862609c1f90825304607981ed0311303e3958464981b13e42664c0b84e20e4a4b5c37112d530261ba83ed074130161338a931809301e232872d0e71301613385fe8dcf182c30482870dce119224bc4ff092d300e297853300821172030c061020205aa600c103140125c652c83ad075e0a9c4b84be58c7e2f925ffc5130a2a232a5fec137026623425fdc37f07021b025fcc13907492fde1eb843497eb16c43544bf38a5a2ca422388fa97e317ec347852497df04140fe89ba97db18cc34a4beb94b210ba5f4c37d07ee25f25f3c5110a512f962f58b0297c707140e885ce83870f9c0e184128ecb1c443b2866497c30e145efc5110d292f76189830d056d070e0e183b897b70c3439b4bd98bee1a525ebc5eb0bf52f561be898c962f0df409a8b1697a71a3c3064bd184fa0eb25e7c739179b17b43634bcb88c2155a5e4c74917562d3447d4bc7854a18625e2c31511f5238e471842a9787114c134893497830df45de4bbf87ee1aaa5dec3f707792eee1038418977307dc09a8168976f19643554bb589a213542e64bb382be0ae25d0c43d087214925bbc97b0f112ad62f68ba091b72c544c488fa800b03cc46d4001811220143db800110062ed43fc87f5175e0efc1e383c90d4a1fcc3ea86511569000640287b700021ad45da87f880031edc4068bb70ff21adc404800102161fd2000cb5d169e1fec3be880116521fd41bb8baf07260f1c002820902d6059400080bd15e2097c4f6400596522d745a786df0dba1c541a78b770e92196433c86a909d617245a786cd0e0e05ac0b288e5176600141be83f7073e2bbc1494bb78f6e2ed65b487f497671b3447286ef0006009c49f814291c7238c52c4b37886a2cdc2174bb1832a0ee25c9c2070d992dae232860c96ab018413482bc96930af411f82ba96670a5415d4b1787ea)) (q (ReplayFast.packedGroup 6 0xbec26784d9109113760888a2c899f19fc059885d08220ce41a68c71099e233a26dc3cd1171101e32c863682fb07e45d840b589e22e72059c17d07c20bec33f80b50166101c26ccaef11420a8466342c98d9e1cca0bec86d1092136c26e837d07ee05f43e48a0b15460e820bec86d10920fdc1be8a4d10661f840be83bf07b20e3c136881a82fb04b441982fb07ee19fc26d84df0fce233c07984d902fa10ac164861b15de22820bec67f05f602044438059025a136c26e81ed046205f444e854f09d630cc50288988fcf20cc17d83c9078e1f9c40d8895844621aa26cc83307ee05fc0c28231044622743f383c9119e044444a855d09b12936436827d14ca2122436c67f10da228443fc65b19c921b64f482fa900703dc08386ce8e070024381827285f70bec401479b81761202267c02910da1e6c26784130fc2258406e81c50db708fc46844d99262226217dc2fb1a5512861448aa485f721fc42e82fb07b21b6a17dc87f10ba19fc436879b09421364526889914e222742d8893107c20fe41fd83af075a04b40a2827d1066150c6c58bf5130a144c450865910360a9456282fb0ba217344b681a5135929c626c887f14e22172526c4db09ba29323a6ccbd0d8d13664198d8f1142331c152827d0cfe1f245a7887f10ba1e6c26d84cf09b213742508c01130a25b440d8d67113a2d7417d8cfd113216c449883e1075e04b40758d310a8e249c36688950e5a1694299846708e615c217dc0b505c602cc0cd874d012a0bec12a803f056e06fc196869d11a50bee17d832d1749363e33f8d8d8cb62bbc1f08ce599ca0eb2538c4d909ba12846b38a7112d9362e33f865b15de2fd41f0889d0d6e08c42174d89836e00c40434d8789e2080c2e84a7190fe217426c84dd0d6e29c411885670ac2178c44a88990b061434293811110653616111842a9a8f351c1cb4c9199220a525a3c1a3168d21fe33f834910fd360e2d888ee99bf337c1d74d818bda092a6bfc5b1195d35ee0f680009ae304b42a348a398b61b7a43fcd71078220ca33fc87f1af6136433f84df11461acc344832d09b2137425083e9082e10440f683c50bc6167c4b64d7b9af621fa6bec3e3173535ee44e883310da1e6c2678d7986ee2d744ae8a2d07820fa41dc80290822104c06f8bb09aef0fa42094d7580de1b5c3664d6d84da257262acb0f0682315247bc289074921fe33f88a309b2137c42e887f10060dbc47b4d3584ee34d26a5c27700720c0a695c84914ca09f414488a1198f136c26f862094cb0df46a5453d8a7a183243fc87f10b9274e1cb8583077e1a9247bc6b50d1121fe45186b51146136433f84df0d120da436dc81b130a20ca33fc8f70cfe217436d881b04c618e426d84df0676255c45082b70d1709f4310467f91461a2c33f88f70c7221b426784d909ba128456d826313a62a9c4508623110e275444a8a651ace331c2cc896d113217742f1856703da1f24035887f02d2018455a832f067a2ff2532c263110e275444a886d0f36136c26f889d17ca2c0c300868f0892188413e82b705720cbc19e806b08ee2b943e48541194622624e9c263109229944e988870c4635b24e9c9d513a62252532c26309b6137426f889d12ae22843118b030c02221c348868f0c42299413e8899074604b42ab49d38b32274a532c5b11262150c2a0839d08ee0ae24e9c4d909ba17742f185590ace07b444c8d2b0f911a2e47b88a314ca1ad431c84d909be1a2c19683691036098c4e98d6d92ae22824e9c81b04c6274a532c8f70db6217431c881b04c60cec4ab88a113a7274c5324a71846229c26b5c267057123de36d88030d2e206c31c88a309b2137c47b885d06de1a2c3128d6d114129360a6855691ef228c6b5881b0c7220cc1368957114218941508a4d10920cb447b4d73865a35c61f484109adf0dd41f6839e9ad7206c4518d6b114218e46b6c5e9106609b42fe4d6b8c4a2992019c17b0066020a6b4c38102620e8a6b3c6b70456167c2f14d6584ce20ea6b1c2a5075935862258844951f30ec5988461151d357e52486ac9abb2e8407f86c09ab72034133883c9ab320f46abc3490fe935561ba8a0a9a5704e46954d538ca2006a6a8c83d15de20ea6a7c4570b4614ba6a6c069144d352e1fb839e9a9316845804d47821a215a65bc10b181632dc1c94d4582122f0a6a1c0f915ad35061a5833715c934fe337865f0ba617341048ae49a7b16bc354866f0b9934ee3608705052934e62868d378b621502603c44b180d34be2258cba96171ad46978b0a9a6b02541814d338d5a0c543544d31841201940b44d2f8b4e2c02696c0dd02d134ae03581689a5333d41d6825306461012693c26504ae1b1a692c06f1a471b643994a7794ee084267bc09703792d0e13e8b4299b301ec0bf482d96ae20b24dac04d13691d4e4c48752980f098c4974bf38876301a5b1c43d16c520b626a882c96fb10e45be4bc996b62f225c1ccd917e526d65c189b496e313545b8475389aa1d4a0e9cb7903a531ee21c8cf695e713545794c3587ae30d2625c4d718952b162688ac498cb01346324bfd80962ff253ec4d514f92b9626a8ae4980f1354603414f8026053a391c4390e45311e0078c4697ff10f45ff4b6380962d8a044c2ad0111220e101888290f71df443d494f99ce253a327c64f18f530061bb8c0085b7) (ReplayFast.packedGroup 6 0x33cc2024c539b6e1f6464c87e898530cac3ca49bf8b62249a4d7c58d198103964df886301ca26bc4e0ccf910c126fe4df883913821fb46a9837707d20bec516819f077127064df88390f52226c072815b033a30a434589c108da370c45a837707d20bec5a78da293830a840a689b31b4233441f0879f0826047c03a8c52937f03946f989bf07d226bc4988836937f354c15089c1040a26fc2094df381ca37cc4d78cf9106d37ce0ce80e507822706345815b135e15b428d8cf91381365606e811699f30a844df893093831e9443a837707d2241e4ae8a2d0772097c0148d948d170a84040862705a60cb44e040e5920e20a442d88550f1a1fe4431868b01ca1f7464b885f0aba15a443088590b622b645ae8c41990a349c69986cc95b3080c67c468b920e20a46a980e5920e218c3fc878d10b6180c0ce80e510be15742b4846d10c221642d8868b1866173c26f85d109da2fd46998ad916ba1b4256cc7550eda165424e86648d17218c43085b1033a1e3442d815b17ea34cc32a868b16ba083a345c0c100d21a2c15d40e5920e218c3fc882910aa216c301839902b6039456c84730ac621842d88d39124e119c39587331b161bcc5fa89310c66073c5f0813e95b3241c43187f910b237cc41440e590c6180c1cc815b1bea11cc2b188610b6234e44938467038a1ccc3798c41027e039456c4df590c621646f9c8550f1a216c4e54907920e37ae41c889b10f21ea440483c1018e37ac3f68c851a4e37c66f68419082637be1a38b0e9bdb07c410086cc9a4f349c6a34c8586f632126f5c809018e1ea444d815b033a0ddc1f482fb1b47070c6aec411018229da398c7310e1530a61e08838920f180c1cc815b1aba11cc2b18569120e1e1441588310fea20dc41a85b10a1a34e449384670e561ccc3798c291b1607e41068da3018e2bb26c5c5cf09be16143a44c2997ea24c431983f118521a52483cd5d078215a46c48c130ac611cc301839902b6362c40385b11a72249c23389071bd1304e1f88c129bd3310409f80e50721362e2b184730c06031c17d8de503f208345768d39112e21d4366895d1b1628b2576c4d315d9379e49888749bcb012c0278a4b0f49378e1bd813e9a8f351c1c74d5d9aba378c6db87d89bc732641e08d890aba37866ea820505f5375658287ea99330f0464c87d50fbe1de43f28dd49bb716344e38a7b01fa043c12c86c69b8f1b345878335082d368e20589309b13368c4024d5d9b8e36241df83dd1aba376c6d1855d130a377e582881e9b13371c6c488350aba377658288369b13371c6c48ddb900a15746ddcb05100d36266e383c11b4604842d28dbb1b12376607781ba9b47224c43887a106ee0fa417d895d145a0ee420882651b45371e39d8dc69bab0ddc1f48db585f62574516841104ca36d239dc3bf07ba1cec6aecb510fe91cee39d87f306ee0fa44ae83b705ce104239dcdd5018e0fa417d895d0e762d745168b5b0d5a083412b87810b8e35726ebc20d0b8e099412b8d5d9aba1b7a0bec3c11b9a104420988010ff61df41bb817c9bab099408983969397112c13389ca9b8f146c2b6814d1b8e03cc08c811f19a2374e3b98dd195fa23526e7c3c10786203a6e6c37711b12bf61e08772939717fc53d89cb0bd617b457e4a7b889629ec4e24dcb889a14926e4c1f90b9d371e28d856d029a36226e2c3c10fe936266dd83b1075e05fc1538405015207846c44dc38542189430e4dc1900e20146c187d49b7f34cc39b86a89b7b0bec208817d945a257407f811302f936ee0ba8db29b73046408f87709b6f0fa45cd4db581fe05f26d9c22110b936c61e783969b5f0544078893919f9206e0a8881b01e1055e00b81569b5b097c3604dab829a1574651846f010224640c281231b53252c3b74da788fa24940364da584da208260fc14d0aba328c60f84429b47037c0be4c91809a32426d0c2a10755286e1508a1a9b3f0dcc3464d9d8b7e155a6cdc22d043602da6ccc1830312052c03d80b69b2f1e5c434888519021b321f5c3eb067210426cac0df022d364e4a888c698b3169462c4d91854a187211cc0ab0471363e03e80b6999f01d46678185113200fc1654cdd84fa118466e4d8b81fe349a3cac6210f2a18626a9c3c11aa5359e1e0885e9aa70f243ee4d4f87b624ca695c5a1194d339614e80b6998f156c6a74cbd8022006400d8770994f0064008801b0f3d31e627a85cc986b12945d8c019003611025cec019003600443b74b3981d6049a0abc2a502ad2cde22d8530963b006c3a74abf8c9613e4342405580a601541d54aa3914e167c3f44a71839e05a252cc5a115a1295613682670fe502ce0598a54949b02cc6a948e38166238a374c0b30dd1286e0598ca6829f02cc0a741538166054a499c0b31265281e0598c34940b02cc63c497181662c724b5c0b312e12546059896a929f02cc59b494781662ce2008c0b300210066059801891cf02cc55f48a18166281a00dc0b3003522760598a58913302cc4a848878166286a436c0b3128d0dae059836a90bb02cc4a7473581661cd2424c0b311cd02de05980b69067066c0db481b927215423f3c45909191f2629780410a6519fe31d88fa8c6f108c1d744df8b9e12ac2e844d98b4a16844b642fb87d20bea267c44b13610bee1e08412816720cc059885d07d202cc42e83c10cfe)))) (q (q (q (ReplayFast.packedGroup 6 0x375c4eb894b023e110a02ac0ad015e101402a4c43828a04640c24c418b6230f62318a2e912f225c69b4a2f9ae228ba523c65115a1206e2308c3a8c67140c24a413f827e2c3a1daca590a6504fe52387f9010e20a409f8377120a354c46c4215839e150a09fca4710521fe409f885f042a1f740888c40842b20a442f898510262d741bb88650f1a215442d815b033a085443085b10a1a15045fa8c431a661a5423086550b16161431986211b7e23ec13e834b18e60aea10ac3dd010e05342a885ab0d5a08541f0811f02320ed43c14215810e206c0a6819d0f1a216c0ad8c430d5a160c1f083b50f0602540e081bf042a066a523cd27148e323c0798c3c948f323c523812107d22e6e5cd87e4948f053464780f3027e021c45d8c53023e04646e98bc5076a0f845234bc5978a20ea647c087191e375c6dd4d278fea1df43fd88011af1323e6db87e5191e377404388ff117637942d683e916b636d23f2c7d90fbe1de43f28d78917722ec41a4c8f810e05342a885ab160d2f163d6887d113e0fa46da413f827e2c3e6f5886293cf0f3c2418c851a4d120e0638df0827f180c241813f01e62c3c4308829135a1f7409089e710bd2c3e0438bc4827f120c3fc885510b6021c1cc8dd710c204fc42f8b0f105104fe2d8815b16ba34e44938bf50c0a04b43308be1030604fc0f68d8b0dd9120e043848301e62f1461ecb05145a20da5e2c14d187a0eba241cbc50a36180c04384831b12377200fc3cf003d2f166478603178a36ea647c087029a154c230814d191d375e0a681850306033442e4c419aa62352587cb5d06ee1e3442a885b0c06021c24188610b622fd433088ff0fba354c4d68c85071e3104086825704061b3c6598b0e890705342414d89917623fc6f044838aa611bc2a88535090616fc0ee81809177359c6c4401f840a16c420c8c130826174426f88bb003d375606285d09b6b0f041bb8db4948f291c3564d5d88a21d8635f87610c912e262d78b889a4308fc306436384ea0b2c1aa8363016d325e08c876e991f34841d84c67875e08e60ed82390809039614e82ca810f319c43180e51166021c41c8c8f025a05340a48177115a325c2b488a7124e16ec6ae84dd0fd9357643187a91136056c0ce83e907820bec6718d5c99ef104c20880c1066229da64bc8ad10c620e43d5888d08c61514611868f0cb6183445a827d12a20b2c12a895c991f22cc64b8da3191d337e08f8cde991f323c0408cf6991f22b43d4887911360ab41cc888d0ada118c48387ed079e321451785b70b7636cc6de8413082207b4100817f00b211fc23e84a9005a25943068c8f1b8308fc4374dbd87c21a9c62283aa9b670f3c6428397071e0434348837919c618346d7c6c10e0a0a42483c51b0f5221e40ad819d07d20ddc1e08906992f158c2378c971b4703cc5164cdf82321e7a64bc94b1b5e1e7c03a8cf698cf039464b8c670b5616c4430814d0ac611bc2ab4c67992e03944328cdf025a05344308da310be15a463388589b47249c4304a2f8a821a3c3568a2f0c19088603a811f044205fc10a80b6992f325c0a68d8f960e13542d88d8e992f325c6d185630ad22c14452401f87de031400f88fa9b472c1c2d884d50b56039423785571b1f20dc69bc7a510ea35e267bc17f19cb07b417d422180f608840bf4c97992e158c2d68de5160e13542d8883707d20ddc1e08dbc9933015467283aa992f146c072856d029a0ebc1f0846f141d31563558ce30cc22b92507ca0f0d59310e69985cf0b9a2d84061820e927331cc15e45ad887610f469b8874810f03941cc815b010e20a442d878d10c621942d687dd127221842d889af10be15a442c846317ea2b642a385410cc6145449881cf0dc61bc409f49398fba218c2ae885f1aa6325a2d6c08710c61fe441480e510ca1e3442a885b127221842d889e710be15a409085a510b2118c5fa85470b5a353433086630a6e24c422281cf188611ea4f3c86310ca143469c837717ea181434a4939829a158c23789e710260f746d9855715a224e42d38cf693cf1fe44c28828810f37ac64c8087029a04b407289e71016201c6e085b10ad2319c3ff49e7810e053409680e51b1e0e64043814d1932279c62a4c99810e053464c8dba9b1f20ec41b85b10a8e249c23188350ad220ba64cc087029a368c1ee8c99010e05d40b885a51bb132660728bc587d2363a043c0871bd52de605d8a7683870ddc1e082fb018e070c53b83e901821042043cc9901ca021c5bc880b0fea20043fd877d0faa201c6e08205079e16c42b487ff15b22fd460984131176137c3308bc496f3021c64c80e50732314c2b48c550b620a5c49883f107de279c4158831107620bc3ec8bf508c62b6410286610b5a1b44587c4df0e7d279e2d8829712620fc40ad8dd5040a0f3c64289e716f20d1c5878c410dde10ec09f854698ab20dc3d2889710ea1fac10283cf190a279c2098d271bdd0a5e025804f0a8d021e64c80e50732056c14b8569010e368c40587f510021df43ff88070fe6118c2d88c550a8d021e2d281210ad20f745208db303820254043817e9b472e446ef4297993236ec07282971b1f24c441b87a5112e2294457895d16ba0bec51686ad19c6375a62ac3cd182637a437886ef18aa304c35784130cc608343714cf380a2363a64cc3b101ca0ebc193856308de) (ReplayFast.packedGroup 6 0x2c441068341082d22162f4828911ee04b42a784610c19117e22f804309251eae1348c288d07357c02d43478d220dfc1c08a990d5617fc3188c7a83f311ac2aa812d03f1000e6088cfb00061b7c1d08bfb0d26372a0bec68318a6349c341853907da08140ad8907117605f45e2846b132207e653c83a482fb22ec34183ed1822056c29c8cf903f205f4415844b022a1eac355891904fa261a0fcc3ed182221a4442882f12c2099c4c981f901fe044c1a38c6519e316d46154b1192ae357448e4683803e33c2102c683040a226c43c87a91012218c58887ec840b08142ae801f1b1235c26c5c3cf0825362600f82050aba1a0c6c48d7d184536263ed8c430fd506860d08524840b081440486830fda218c44d88790f522c464f38838938f0d1c100841689db0cec1e88410840b1a0c10287f9003e20fc1fb8b11089b007c42f87dd0b1a20fc42c844d0d5a17242258a7b0a4a120434982b1073d113642f8859089a163442a885b0b9e174c2da84ed0896271c29280fd1b111136087844d122d36263498c65073d0816341801f040a1f546be87f698ff044446742058d060812608c04b009a0e92102c20507da2e6a102c01f0f122104423884b0fb608142c688ef0b6a16c44268563108a33ec6ed8dc68d07304400f868318fe15746b8c86119c220fa63fc01f0d0615746118c539886314a01ec03d08b9308e582884c8d071a0c608c86310121ea444d819d02b6070c41c4bcb8bda17ac57b496f923a31fa341c6831a4e1fe2341c01f12de20fc1fb868292df0fa4341c683105225bc588c563126221824b7c85510b61e3442f89cb10b11a0e341856312dd0b26164846692df24c462946838d0622ea48cc47d08f60acc2e584168f570e94356812d0b562f2c611473b84ce112c4c98a7b0bfe03fc089858b0b0a1bae21f8b5b179d1a0e39d868302fa20ba341c01f0f5633c4301819d02b605f43c2882b12de203c08a85830d0630ac3558b1118451a0e418882b0f0a18bc3268ad50d062b4c4c78c2b04aa270208ac44b14f62714292825904d2144436486eb02291eae00f87ab08e6158c4988919115d1eae00f815b0ada14e46788c110f5622a2608c01f19e215b429c8c1099f31eac3d6887d113e20ec4e5888e9823056c3d58bc4800733ec5f186df0d9a30443778003028133c64138ce58f1221044238d7899bf11444ed8ccf896a18025a1ca6516861aaa537c0c314ed231614486ad11ee230c53744d387da0a244be86ad11ee23141bf838103a2198c0a086ed0de2134c3604c07818237524b7c44b04c6301c5f28a7b0bfe162c2c288c312de1aaa642caf308f531fe225860114f617fc25a85850bd617b446187390d560c4c383829298df0e7c1d0813b18c9319e32a827d0c35310e2d88c2a9593135c5644c2988a617fa0fcc417056e0af40fc820d050a1b3436b806f00462f0a611c44b08f611f42e485c5082e0ad453d4c219292309a608cba10d822fec28883a101ba149a5cac44b103127062da85af089617fc53d85eb0b16171c3558749082e2f741a386de92df0a1439b491982b624642b1884d120e201a48cc8450ffe241e1f687ab851225f447b88c5118618341c086ad0096135c331843b0b6a050437686f117f6134e3718347172908e667880f0827f01d461041179842010c29a4055829a328c6eb894b00a902be014823f022d021e1368396803f04fc043801f107202bc3d58c6709a622b41508863120e1fb46a9868b111a31fc4538239028a052417d81ed031203cc091839719ca1e7a11cc239030d241e15087ab1232310c0a48cdf1b2626541b188b507c2136c41044d385421eac03a807b076205140a4879f016e30a44ca40af803e20e405787ed1166218c3d587a910f2226c09f82ad010e0e6448388a7138222b4238896f111a30440a2814909a62cf445a4c11810224624b7c3cf190a0e642318c3d1b6616dc4b7805908fa11fc254802d12ca1824306866118dd25be61e846312de04b42a28c230d261a9c1c88c11082525be6de896f030d27060a68dd71296046c60f4907879e32140888a3307220e5c2c885890d221a4c1bc8ce30a5200b436780090e7e1c2c33082910c1502be00f883910c6241c043813f015e007c45688b31072218c4e083c110c6020448c81490f56333c0798cdf072e0a64672c3631b49333e4318081188733940c449c1810e007c4318839114e143444684630a8a04b448c8059153924666d1818480ab24640918442803f04fc043801f0f1e015463389c080ab20a409f808710ca0154238886118861f742d88c3d10b21e3c4d7885f199e05140a484d31662219a667c0811296061448c8c8f82461e0a621c5b1187a21640408c43025a249c482885e9887310c4a58185023e1e0a02ac08713ae02bc647846e803f021c09f801f00aa319c6ee8cf9112d319e150814d13ae26cc6d0894b199e110a057cdd7023202ba269c0810c5225444b484d2803f319c6ee8d7118ce007a69bc2710d8118ce3148632803f007c3f2c7ad10fa227c6bc401f8b5a225c2d88a2f052e007a269c95f12cd007e269801f0fc9319e09f8d71029a021c69b808118ce061a11cc239075535c609f8d370102021c62180af1b1d34de043846f13ae34dc41d882f188220da69bcb05112d323e0438081029a061c11c89b898a7225c41b40af829a)) (q (ReplayFast.packedGroup 6 0xc6645d86ac813f1b44572874718f1009618c80250006027c431885f0f7e042c3c6885510b60fdc1fc83fb04be09c44ba86c10dda1b7c104816b10de0592468c3110c150e1e62586a88633027c42f80030f7e0c2608586f4804b027c001885f0f7e2ebc04f886310be000c57a88d113de16343df810b1652219c12a878d10aa0efc1c383090ff20f1c5ae86ad102624ac2e3864d05fa05ac16b802504be25d436283bc8613218c42f858d0fba162c2c1825504c20c2418c881293df000c3df88630216219c12a878d10aa284c293852d1a860efc1c3802d0d5a16d413387f909ea07fc1e388131256193417e82d704be0ef436386f7149113d629685d302d602fc5c0847909ea01c436cc6d90e8d25d65f085f717890c663c78ad1012e27bc4c7831905c6005c007812903821ba40df48cd84be2332468c09f0006217c3df8baf013e218c42f80030f7e2bd44ba858b0b06042c594866d0d760efc35283090ff224c4577886110ca234413e82a112c220fa184c6390f1a215442d830892eb042c594878d10aa216c4f288610d5a1aac57785ab0b6a197c32c886509d2174c1048b8312ea21640b3812d12352bd604f80030f7e218c57a885e91a31e3442a8aef0d5a1aac46888650b8e195430f816b00ce2162588c45310ad234635588d10d592bd6085878d10aa29fc1c989590d260de41bd86ad126226c42da85c7143e0594013895295af31cc0b44a498a1e14440ca49d184ce20224bac0250216149c296850f0d56197c6258267088e2392464c8c906a125be228852c91e7162c27385d291e3105c4c385b5165923462da8c4a8db72ca4465428b8b4e06aa04fc003013e1f3c5b488a6813f000c36d873d0782027c14548c5817a0094628409f918a082c50f88d7159e25d44e8841907da0ad404f48c58006133e3e38d78813f1a4c1bc837b099e26c422986c10daa1bb4038809f10df2d9c639479b8b5e1ab239ec43d087221c44d887c0895f12bc66746db80961e844e887748613099c54a86010bfa00ac5e78cbf01fe1f2a09ec0290fc2037409e401f803e292a09ec4110826258406083090db5007e39584668007000c00f8838815f07c4462401f8006007c4278863015e0f0409e879b0e7a1fb23cdc905015d1cf61ba83ed18e21f846b7841108260e4406e823f061207c4060810d10dd04f61ba83ed0aba22b43f08d6f027604f41c88411082631c4014830901823702057c0031072000c43188a7003e213c1f687a91136056c1ba87e11ade0f04208841307220c2406081c5022229da001c0af000620a21dac79b0ba1000e057801f1ae2007c057883f00061574482837515ae02bc001855d07690836367873c815f007c00180af041a234441383ed11e623c43ec48f38006083448248d1920a0f143ec420d800602bc2ae801f1796308a0bec853185a2132057c96f015e05f4001801f120a0dd41f683911ade30245bb8a27182623cc209841118e203743ef820d061208fc01488d092df02bc00189051aa502be0be80030a3615740ad83c107da0dd44bd83911bce35bc60488f318e2037405748c58dbe1b346438d4682fb007c67240038006217c44988710f4235e441a400382fa20a40be8a4900060fdc49887e1025a25840ad8861118a0dd43c6885510b604545cd80ff0a222f145ec8958918b0dd411f828d162221944ad885882fb2924001817d18860df441b83ed118a0e8244bc8970d5523de2da8dc8912f105c2e9830d11ed05f6524889714920fb40018204822b044c605400382fa20d40be8829149205f45e5856302fa20bc415853914920fb45138115055a056c225896f08960fb45138c1114ca2d7461586ab047e0c4c49e800315e62bd424089450da12f2e621883682fb05f442f87a110e20a2e4498d7882fb292408a828b179615b44308d3907ee05f25e5c78d10aa216c1ba815b0a72158c42c8b110896097c1388bc51736016a5e2c0ff17cd2e6e36486c10de20504052809f17452c463c6885510b60e4c08980ff089629ec5e585fe85170a2c52488979886225a145c5630a7229241f68c11144e2574138828b10d235e2145cd6f18120fb40ad8b11051603fc2888b3a962310ec21c8ba113120e2c20985cb08f50a2e1f6828b144f135c26a86ae90e710e421f85fe85170fb46088cf102821bb437886ef0d821cbc145828d08d21b344a28a2682fb16c44b086af02fa181c439417d8b622584357817d0c0e2192587c26d18e129e613b82750f21292600f882719ca20fa08ac115161d23165248c2a89a70fb446284d29323046c64742059abe1f8208aca79105204544c88a79040a007c41f8375076a2b5e0798d530721194e261865289d32b1433287370eda13a43684347855e0d1a53cc01f022a081453c83ed120a2e6a53cc9051b6e1f6a3b0c4ad0ec1264610289050229261e62586aa927714342888140923303fc56b490787ba24ea442c2811b2911361ee880e82fb258469c8cdd0d5d0456102801f02fa20fc3fc811507ee067400f883f0d5a16ac2d88861110a21940fc844c822b05f400f87f9107e08141fb81148e770a242ea411590be007c41f878d10aa056c35685ab0b6a16c4430888510ca07e442c873b022a112c2e2847b090201a45ea894891ef03140538c310e320d420becdb702f922ee2d7891d08a21aac5778c550cc2) (ReplayFast.packedGroup 6 0x9fe2b580810a3e250c424847083eb193459641b9807a06e20e1c64b035504fe040813e8343013c026860c82030df453283b70d560c4c31a8a490cca1c343b6406382020fa4031810b1726070a031c3e9020220ac4188785048a170c5a786ad040e2c840e1806303ea11343688c5b0ebe2dec2868b8e80c7146c336810102b60fa41228b210fb2167c13f82ad03860424355865515de20ec3c2882b082e0d0c338867300c620bc68888270342299441b827d0c3d09fe6ac82ee8387040458a8101040e09142e186fc8343304409c8a0b0d560e941bf8bfb0cbe2d9a080c3e9034204041ba8a2718222d5c1e0813c820319b41f48245034204040e18a6500b61ab43558d5104fa04b42d5865515161e520d0c3e9048a170c0d089750f12211c5a786ad038a0f0441341c387d209142e1897503861df44008b4f0d5a37140e241c392ea09142e183e90692070c5a68c11144e105c5b084d116f219ec15e8b4904fe20ac1be805b0bea137434a86ed127529be6a987d8838725d40d082450b861e2442381c3104d25d61e28a6f07d2104c1f5897514de0fa46088a271bda1c1c59e8a4986fa2924532497594de09142e183e906922d346088a270822271c20b81a3034e07c44ba4a6f8342211c5378826839b07343564a6f879e04440d083e9119e21043c480ae943b20ec30f882e93c719645bf49758da21d7c4f28ab885771144320897483430aec1e083e9048a170c0d082bb08220ce420981ed09b6278c50e859f07ba0ddc5168a9f077128765138779126d278e5138781126d0aee08082bb07d219b43558d510caa0a844bf87948577068412285c307d20aec1e0841119920ce4400877d126f071435642bb87d2355c20884171b8a09140d0882b1aae0e642e183e9144e0aec5778b4f16c213445bc867b057a2d24530870509bb09a42fa8be10d81068650e83c507d2104426e8a270cda0f143558d510ce20a8449b844b034124de3c2882f13c624dc41b4a1d878a0fa4208866d09ba3562080c2450b860fa408087c70eea2d3c3568b97038b104c20880c114ed04061e283e9038902be1e780ae805f040401746578c7a195a274c6271439027e5da809e835f196469f41ad835e06b2017c44f005d135e26b84e8826f04dc63444d189a229ba5e5c43f179d0886005822086c700541b14a1d8ac62872576c04f15d918ce03f863292c7156c4b14945845a3362295c5991a5500f6262803c84ff099c4398349082e289c12285c304ce2e9451889450a560e4c08a80ff16c209fa295c69106f62d843d5827e869b1a3c29541c58f8e1dd42088413069a0ce40f886cd038a1eea5cdc0ff12230dec1c842bb809201343be8349057507163ba87c102220e440e2891096db0d341008418838b351c0e283908dfb1ab45b686fc972707f46c54b8f8a1e16f25c1cbfb074104f66048413119e04f46384207840e0d3420b46fd8d561ab432f8b7084ff2de4108827f0d8e1bf25bcc04916f12dfe3a48b678e0a0a4a226c1f50899018e22589d5090217ec65d80630bda03e4381474b86ea2b3a057c41108260d3419c80ae8db31d2c149406f80de1b642794b1d8032004458e4b3395b61a924cdc59d13352cb62cf8af787ba1a9257ac2e51b9d29de0e48a76950307d45c94a6196922cca524c3b7145f091c1494857887210fc2fd41c5805a215a09ec1c5027902366358404805f02341378063005d284e314895114260a741664a138c52254466b80b693df15ac040851f030a053423849e38a1a1aac35681a10cb216dc228845316fa0e140c783b8834317ec65d86910d1e06841dc4975997214aa424c629010215ac16882d506362544424814b030d244e2728a7c9133368444c818691e301ec0c448d78686306a384c5e908c614341cc869511ae247c67183790de21c2414848d78a1a0e645178695149616ec6f14869814208421e8c8690f2e222c3f188190a1a1aac67186ad0cc20f4453e885b8b221056228852487a30f4410084148ec315844eb44158682105228fc6291225135613189cc889b081c36f42ef9af6105a122c2430812146c01288388487102428d802500060bbc3dd8785105611341f4820b11ae1d8407c810909aa1c0c28f8243048a1a52226c4090006146c01287bb04160bbc12a82ad10b61f6422683e9082e235c1968d59101e19344c78ad28ec3235c4c4876091af082c46b82eb082d1d861058b89082e05ac4a284d50b161d8435685b511e1225e11f8a6485df102428d82ee89ab1ab426a88968e971d2c38547578eae2ae247bca8d09922a04192c32511a523c651388ef971e232244bc8f7112d22ee25484ad0c010bbe012883912ea082c5c4882b0f0a0bbc41e88f307d21d8620b834d11e10c660b5802709e90bbe012883912ea0c6410588ef07d21fd441786290cda20e4418882b0f0a105c177883b126227bc41b42ef88262e244ab88bb05de174435786310ec123be41c883110561e1453d844b0bfe24d42f685eb021203e457b431992ea009441c820b07d22dfc41e8319107111361df89e30899216e10588310f0a04142c68bef03f6360c47781651a8623dc4178dc7106e16ac096872d0dde246c232814315d620ea18cc83110561e1442d8319105e24c441d88370c4627be5308aa09383192c3524975800600943dd486f8c621cda42dc9c10d59))) (q (q (ReplayFast.packedGroup 6 0x282a21dc27119010f462c585850a4607d21d2c249047e17f21a3c10b196e32ea19dc44b12450ce622988ca866b233c42743178b1625ba15ac2d9062d092e4b2860b0c6a092a158c07f09210abe12c86c0854709b462742858a1e149a13fc263056d09ee0e38b9883eb2f2c2ff41a5834a09142e1806304f60fa45b4815d144e104420986ab0f0a20ac0fa80c1061a084446e88a284f706940fe8d7684232dc435642018b3e08020d2c3c5048a018c0d242018d66241a0fac1f5107907e61bb89a883d7044c13583968347102406388351ace031c0d187e914ee167c2e181f9103a080445581eb120d080606381a314ee1e8444983e90b86104419c893683f3031c0d187a111260fa453b85c3166d068e06383e903460f140fc88930f4221c441a80af040107e643887a1112620d413684110826351c1988dec8347031c43887a11126279c41a40c780c629dc0d180c7034b0f0c0d283c103eb1acc3ec81f5101d06961e0883c818f068c1f4827b018e29dc2e181a500c61c5a0d2c1a303f20fa453b85c3182209fa0d1c3c503f20fa413d80c700c6084415781f907d209ec06382a314ee170c14281a3034a018c08041a58d6606742088413065a07b40d2856b09fe18a415a41a58c060b9423786ad07a216ac2b08ac70a9d068e031844b0346304451381a4850b1acc2e182850ffe15ac27f82b0856b23d42bf42b1882607b424142858efa20040318284855f018c0fc8c7f10790a1622581a3034b104c0d282b48423289c60882018822104c10081f111dd07e61f4827b018e0a8c0318a7710a610ec3ed86c3108a084441340c78d562e2c5138a77018e07e460883a500c60a141ba82671ade264c08a8bdd050203fc53480090d2a1dac2f58664850b1ab42d5865514ee170c06382a303f20a1403182af066a20f2157cbd5144e30441d2806308960ac449e86650ece1db43968469124a016c59286d0850b289c131833b056e105c15e828516c22de20fcc06310a61f6c359859f120e2e4440840c794ee0a8c513843b18220e9435585c30d5a07e41e780c683f31954608834709da018c2e186ad0b56031c19a8881055e07e219ac6b3105e15ac27f85e503da105c196835083f322dc4a188b10ad607e2157c6ad1822271c51380630a1a16ec5a38417066a029c36f876b0cca17ac3d58bfb0d29031e60889c7144e018c063841303e21b8c05386df0eb21dac332849b093a17ac2de87ab055d10ee42388268563112c355893d0d5a289c60883a50876276c66f84b5095617ec24082b1118510ee51380630b6e16ec3658bdb0e6e1bfc4348416874b134c21d8aea868f271c031844b03460cd451386ab0d5a24f4332876d0da207442dc83a1068e0e92157cbfb18dd0a8e0318a770f7a1f4c35982a30f6a167c48387b90f760f3458742a395161eea13dc7c707d229dc151827b13ee0abc10884f7079a125c27f86c30faa147c3eb44f780c613dc357849689ef104420980c11736289c2e1826d06620e5c1c780f302260de43568b61038a21ec3cb868b13dd0846359806308962f1410883bf09bb134431c86a50b0614b4292838b14d1134622589d5071632ea108c6b30b8613440fa87df0ef20842268cc8304da1e0440a8210855f018c08883cf055e10442098b9b124209c4136820103e21abc355830d1b2d125e35987e303ea2062157c1111b6109ee35985c304f61f642cf8907101e373c3c2827f944e2cda13dc2af0fea1e1c27b882f0ad613fc314808104fe3224268849709ba010c13d44f78896068c27b83c5082513de3c28a2700c6170c10081f1034a0ad447744839646179215ac1f10402112c59683311bda252436b847b1b4e13dc0878b80855f1acc15787d90b3e241c5a842af80c613b437d87850d66289c2e1882f0896068c15783c5066a112c4e380630826120c0f8872d034a11a423d847d09ee0ad425689d4834b112c4e481a513b50abe15686030c5a0aba0d1c411082e068c0d3852c8df70f14357c4ff0ad61acc2088413065a07b42f285ab0d5e19541a8cadb0d110abe19685e913b22be431c82af15361a1a151c3e914ee018c3e385c311021ec441e89f7101a232415188b707822e6c34589430896084620884131906030412f827104da1af437d8715042202941a842a394ee018c3f88225101a170c384856b01020a8c0c4812d029a03cc458850d124e25443a947098c06018c53b894308de1c243b088b09193018c406883d0f62289c08883cf0822104c54f8397040207c4345826d119222da3e3c06307d229dc2e187750f8e1f4c35987bb15161ed42cf89070f720f3459bccf716c2104a545ca7719962a2a596c9d905da2be238bc6ab0822104c18680c116c20d4438b82109573004c0058798908f018c4298111079e248442284ff079e21043c4884713ce0e5c3fb826d0c52322440846c38d661b0a54fc0631286323441e4a8b80c61f4c1e789210f8a13fc3e387c10eea279c1cb87b704da18a464487b894ef102400182450f9525d63e4852f08ae30d24a8c6610d5523761c188dc92872224031889091932bbc67188c8909300f429b44f78dba1d0427b46fd82721bf2418c12503811d7e08e81250f3d1bf662f8a0a8ce704e43558c670749147e3148c8889bb18a44a8895e89a3087464a444d82462cda1a1c14d185e11ba177c0430881) (ReplayFast.packedGroup 6 0x11444e343479076040445b81d30fde146c2e1802507b6028444f887d0f5a042c07f81130fa2088c0dd818b16ca0d1c5958a6907a2149422888cb17960de434a4347831620ec1c5826d1aca0e24411880b112a0f841dc41d38ede074c45441f38d9a18c447d41d3907604442c68101116e245c22989cf111e279445782bb1652246444f887d0f5a074c3e88563068e07cc10183871896172433c86ab0cea0c2c33f43479076040445b889f10fa1eb42e985cf09e216ac2da8c4b0d560fd4533885083a704442c685270d2624640ff8a7f068e10ec593865903a61aaa3b7c83b0ede30043e8476f820222dc0508951115e21f43d6876f0ad2223c3f2c4eb193635fc2d8858f0ba22b640f983868edf028429943399b3605d44aa4243975e20ea0efc1bb0856077c059411f87a628ca050c7e5115203cc41d8101116e2ca44d482e50b86227c43e87ad004a2d7405085b1115e0ce447983d90ede174c2c687ef138e359412f880b023e21441ba82430fa222541f08b4f14ca278c355424382d632dc33d8675017a312a08fc80b1076170c12180f31652040445b889f10fa1eb41bb8b4f023e1f440b58cb715e202f4501411f829a046408f8da8938f20ec44f887d0f5a2cac49a873908a630923b7c7e51076040445b88a916ba02840798b29113e21f43d684f10b8a24645a78ac50d9a18c621d8b2a87eb25646d68baa86730ce4104815b0fca22a408088b701e602842e3852d0b9207b45ae85c304862ca44d482e5113e21f43d68089169e280c5788679096206ba19cc7e5115220ec08088b701e602842e3852d123217245ae85c304862ca444f887d0f5a1f441fa87ef023e04643b78b4f047a083c0608af10cf218c4258833887eb03cc4d6883a81432d743f2883b0b86009445480f3020222dc59489a9113e21f43d68b73138e07b41c380a109e2301c57886790c621ce41fa880b13de080c3f749ef87ae1ab41f0886a938f040445b87e511522d740798b2910fa1eb42e884f1138d279e1498960938f2dcc1c349a981e620ec411899786ee265a4cdc56314a1252e41d83bf0d4a2e7432883c710451f9641d837701e61f943e881210fde0f241c8883a8fcb20ec1bb80f307220f243f78393024a04743b787e51aca202a3f2c83b020222dc5a7823d06ee0e4c12a8391078e208c1e08865077e21f43d682ad0fca2144532805b052604c469b87048fcb0d843d7829900ba0b3402c862b02d601fc0f6889d085504063f288650d6a20ec080880b04ce0ddc4a587ef12df0f241c7494b8fca21944a18b9c917f0f6c2d288be9287192c68141019286040441d83c9078e1fbc411890705e3169c5ce410185e2214433682ad02011c661ed8c7482030fdc08042f18fca219435a87e510ca0dbc41d8719086a0efc1bb82f1071e1fbc13683d710451c663f288650e321fbc178c2f10fa2300441d471990761ebc503893310460efc4fe43f18a0602ac3148cee85e31f9443282f107e21fbc41d83c906ee1ebc44e80b907c219b444f87ad076e16ec3848acb0d550d4e079839485e30bc43d787e510ca0dbc04086291282366c35a843285e3223c1f887ef1076273c4548dab115e16c456c82ad10761f94432866d113e1eb41bb83c916ba16ec5fa86d1014e1ad451b876d0e32208c332835304da18c416e82f087e31f94432836f133618a4237896f07c2100449886ad115e16ac0a68cfd12960fc24cdc7e510ca0dbc3d7899b1282257c16989a9113a0ea44a28221192d26a63f2886506de25ba4cdc7e510ca0dbc3d7807b113a25be1ed8d8492cb0f243f749518aba14ca4a1c7e50d6a21923f2c7e5107524de1368822924b16845ce49238d7616f2490c4a7173924461fe8b4c917f27045ce41c9826a059413d81c9117d23e609a81ef02c923d64cd8b9c8667312c19948ef8b3a2e72464c5ab11f9231621a842f080602ca418c6b711651cde5ee8736818f0694063476587c226e21f8c2210edd0fbe140876505bd025604a8830872f048457d41fd913e21f43d681fd02062e4c1c8841907e20fbc1bc8397118a05aa164c5430a8204cc16448c3841201942e980c50579168e2d1845719a5228e2ac88f8912703dc48846db8102189c1684347821629fc138825f068e114448c86da80ab02042ae8054880f0b74203487b86ee1a520a3c1470aa506361dc83b7031a063c555414187460e7c0e7814090d316ec01483b707721aac31a824101be2b02423c5bb00520fdc02d8a65076e1aac06e823f1585116e22d84571761200652388128967129400d80110032110429742f58c8e0bd425986008e531154394870a8f8f1694352853701b2004422e465d80520e2c628460f8cba0a1c307476b87ee1a0a3b0c6391a6915262a4846c8eb32b442d387dc8e2f02ec10947158e4e1d122a3c5b10a8d1c261fd81cd07711bee3db83bf07b21ee4361c9830f750bb617686788d5f0ddc136868b878e0e3a2dec5a515ed16ee1fc83b7061e1aaa2dcc67112f115fe2d28523949a1a9228fc82901e6095437a44f78a1a13b42db873911961cb409d84670a8913b628689270a8204ec164427f867e09fa272c125023a1e0a1b1c29906c5134e225893501fe044c1e88a7a8817102c10743f584ce2f0c61241d187ea07443f044ab845e366c001449b838e29c224bc4e509de261a241c37d07c6)) (q (ReplayFast.packedGroup 6 0xbc20e9c00b03a50ce6005833883bf002c0ef44ab801612aa22dc00b08b50bbe00582ee8f3b002c3ce48a18016284a3d9c00b0f651dfe005877e913f002c6cd489d801636623b7c00b0edd02ce00580b29133002c47146e980161ba20a9c00b02a5223e005893290fb002c502486d801625c230ec00b0c392196005894e90a3002c4a3483b80162282220c00b088120ce00589668947002c25147358016227232ec00b10d90dae005836a8683002c39a40b7801602da0c6c3cb03190cc613189d484b711945c3415d878e05741a08bba82bb0ddc1e3838f04b60e440ae865d07ca0cc420848318096254a411c83f0fb62c2c429480b8b6a2d842e747ef8ab615323e8c00b08121fbc3cc800309461f440d147ef88121eb23e8c5c30ace14ac25947ad8ee61e0c0d2877b0f5a37423e1c33f0ced1eb600580f3020613643d946db93ae05342b08d9c856318a428182b08d63196c68c812d14462bba301c5ab0d6108e6301823887e3180c1f840a18db602823d3cb4301411e7644c80a08ce719cc05047958c0633ba3c9cda101411e3e6e180a08f17258c050478799a202823bfca1b0141055e0ab80a08eef27a4050476f9b2602823adcd91014113a627480a08cd71e5405046679ac602822aac555014118b668980a08c57246c050462794be028230fc61f0141189666a80a0863f180c18f462395420282310cb13014118764b580a08c372f1c050461992b60282153c2a701410a7e14f80a08c2b1854050429b85360282152c2a5014111ae23580a08c2f199c05046138c260282150c2a10141184630880a0894b189405044718c4e0282237c6030c590aae31180a083fb180c15541f98c4202820c0c61b014104f630c80a0815b187405040578c2e0282029c60308e1011e301866a8043180c31540158c0611ba009c8c70141002e0fc8787002a002c00981810ef6011c3c780210ed201461e48c7e808f0054005801303f21e1c3c9879d008e2bf41f1813c804300843c38057045602b400a8013001606043bd81f90f0e0144029874b02fe1dda056c22b002a002c00980ad077e0f1c419875b012e1292010c181002a002c00981f90f0e015c0798129145a233c3c783c70eb600844c9877e83030054005801303f21e1c02b81810ed21e2c3b780f3145a233c3c783bf078e1d6c35b81fc8f1700540fc80570ace156455c867f0f4d1dbe02b800b002600540c0876903f234143d3876f00a2014c496418183f21e1c1ba805700a200540058053002630041e487770722159c079818103da08c44e187828edf19fc55c4447888e120225fc4bf0a1119fe09c805a80af02b433f80568e630adc05e82b88cff005400580130f3e33840fc405780ae1e9a318c06b12ed015e02b80531b3917262338731052516f61048ad68b33255c01685fa89b7041c605440d958a08242e943f3826a07dc0b241fd8b4a1a9432884a483f3339c3c5410187c21f82050c0a101e6103431840a1814222cc1f988650d6e07f426d88a9081a20ec08081f90fdd136e0fe80a11166136c1f9886504621664485867f014222cc2cc84db0a5d103605088b307e6219435b840c89b707f405088b3107615842b388af1152136c2de894b0b06167c66087ee8b7b028445983f30d6e219226dc1fd014222cc2b388a907e6219441d86b706ee0e44079811102021fba1f9c3f30d5e20ea1f9c83b078216f2130c86912b9090e0f485c084730cac3354201942a14b4142891904e223320fec7d104860fcc40580a11166166411c88b70d66252c3e8883b03fa219426d88bf10461fbc1308bea83fb02844598599047222dc359894b10761f442e48823040207f43f745c9930a20ea11cc83b04721f0c4324239907608e426dc0a111661adc1ec88f487e70fcc43285c910760284459887d0f5a1dbc35988b706ee0f04516895d07d2136c434476f8ede20ec3e880a1116630044ae87ef040224da3b7c83b116e1dbc3d7c3e909b51dbe05088b30b32252c41d85bd90fa1eb41bb8a2d12ba0fa443443f38b92028445985bd07e616644a5467f89722e721f9c83b0fa2028445985bd07e60d8433f89f30fdd19fe1158bf687e716f42e482ad10761f4405088b310fa1ebc3d688230c6203cc081810701ee1fbc1bb838f04b61b0438288a3115e0fcc6a7885087e7282c09c83a307e60a4a318c8d5107517263e88243814222cc45481a510ca1adc454840d048516f605088308a3b17dc28e86948487090c3e8440d814222cc477894a85e302040a6899b12aa366a11cc9851045074e215832d114205240bf8a0d075502860e980a10b0620ec11c88a914660bc21c3c26d15290d1e278834b0cf50bc617887ee8473249405041d39076259417880a08203268c5ce40a1868e22a449081d30fde02840808c4d070d04060e987ef0142040445b85c30c72190c41183dd0b7a23fc35d8b9d0a6e025c22b81c1037e11bc1118217033603bc11c8570870f040445b883b113e21f43d68c7d0c022f5c2fd880b04da09c412f868f10460e1c27584810cf619d405e830d15ca30cc3568b61081a280a1c3c3dd0b8621f43d6888f145222bc2d8893105920f843e8889500050d1e1a383870a3620ec2e1802504aa09b44118d6510160d840e987ef0a3620ec2e1802507b627ac5ce43f5844602042b18188870f040445b8b29126a) (ReplayFast.packedGroup 6 0x176e2ed805c8ac3158402e455f8abe01722b5c56b00b917662ec805c8a0b141402e45d78bae0172280c50100b913fe27f805c89f713ec02e45978b2e01722cec59d00b9166e2cd805c844b089402e4229845201722cfc59f00b9189e35c805c8acf159c02e457f8d660172115c22b00b9159635b805c89cb159402e405f80ba159402f40038d66000a263c36f0861131623580ac86d701ac23f409586de28e2012c3f70f4d000e263802514b2189c1df84c7004a000c3df84e515a214dc6a980d9098a0f1c35281c1037e204c35d81d706d60252272c0f30c4e0efc00184c70f7e00945688d5309ca0f1c1bb881310020e4c04a857f04ce1aec1b287f88c4f000c26387bf18021f741bb838f0c4e0f7413688128c4f000c26387bf06ee0e3c46a80f3004a30043ee85a504da099c40987f915a2291c04b8095038206fc1aa86e8898f017426384cf84160bea04ac09707ba16944f582ff11a6093c05580b1047602540e0811d0f59131e02e80030f821dd426744c3923a25dc23b8aea8853227c14e899f12a90916122801287cf18a464543e58952115438a84f2879f19540fc4335845a23c2185c4710c4d0b8e1508a450e6a1dda167c2cf04360d02151c45b0a6d07c6235814681b712940c040a18ab6186202ec05d1071017e295897480bb017441080a100be036c4c2880881b7208443180db088a329c26184b904da06b445a8b6f06de1a3448e84a4835b09b449740db81b620820c6c8dd0319066639a865c82eb227c0c340db8a5614dc057c377078e27d202ec0a110c6017c1ec81f1015e20241b0852b01b6329c32881750a6e14bc6a5811b02f615a4251805d12be008414d417586c2131417f830311a609d417780b1064623a408d842b112a05d40cc40db8f9e036c0d6427987fa197c51f896081b7017c050886301b602bc404836107b227ac653421194ca016c14981311695036e02f80a10a56218c0f880af10120d8445a83d90f5221e412a827704ea1e7c06d8c010fda1d7c29b8445123a17fc34885ed09b62d3c3608705194e0a4c263809714ca0b8c0df884f01de255202ac055002a328a0f8c52b15d102be05781f084030ddc4b741f1855a0f6429586a506ee329c133838f07260f2407987ed012e07040df8429042e27ac13c819a814302841e0837711b220220b9c1031375028620480a103e2208400181730f9d07c60f887ed0812000c58f87ce83e30f041ee8ca706ee193c12a838e82e71ea443c889b02b9028602f83c103e2208405780a10fda0f040f888210812248a057c651194d02861bb83cf116a1ea443c889b145a02bc07d810d16da05cc050838e83e322d40dbc643054505ce1f381f1082502861f2887680bf00940b988090142229c085805f036e07265d481a6836f05cc4e841a793a628520b9c0a1114e017c0b981a7109e228c0d6cc010fd905560aa81e503b210c20d3c10b06de1ea443c889b12b2233c12a83bf04da2084574864d0b060bf4100852d05ae17ac22585f914ea22320b9c2ad0142102445388b502e6213c1ba810b066a25640d38b170db1069e3d4889b027227940e48a0b02ca059c1fe81a70e2d05ce45a80a1114e042c0ad840906ee08441c840a180be1f3c0d68809036e22d40b980b30142213c3bf840302921d941d540a1836e10240504173836e10240b9884f014322d466d80a082e70ddc38c87ed0792229c08881b7116a10240b9843307c22bbc0504173913e255414e8173059609541ca41b7914e06dc427836f059e0ddc38c87ed022222ba167c865085a100444f42458eee01ec39a41d38e6a10ca0dbc36f0e321fb41e48c7f114d021e1e98086835b017c3e78267114e0c2c37a405f914e09144318b6f059e0ddc4c2882107b223144278267072603cc08581110f9e1fb402f81d307c2108439a8a4101261a8c0d681b6918b26145a787a910f229945df83f711fa0a0432c81d1132613461bb8113022203fc5608aad07790b3e122886316de229c40484d10f9e0b3c4278baf0423218c3e7810b042205940b380bb16c21ea444d8c01169e084a108c3bf02161ea4096895518022d3c1e38b250fda208443e836108560f8439a80b904210b3e40484d10f9e229c085824510c62dbc1ba8959059e01640b3813502721b661fb86d8915b042c13689588db32bbc35586ad073e197c559823f0db10b3e40484d1048a0b3c13e8a64859f229c3e7810b12b209541ba880910c62dbc3d48879113622b41678cdb08e2223465b8d2e915b0d846d244d1848a218c5b780a10cb613445df884e89a309144318b6f0142229c26888ad0a1a17a443d48bf88420ecc059476584fa2a92277c65b08c6311435844d18eca2bba050c8bf10c6229c462884f09a20284446844b169e1abc47e805b104207441b082cb00b211f4240853f09de2522268c37504aa25641c780f302221fb402f805b025a05fc02c8081111a112c26884810cde2efa462c8a70f5221e430e877f017201ec1d882cb025a053412a88ad169e2cac66f8a7d124d22fe13e82a114ca213a122c245114d22de15080a09167052405b48af877e0f646d2839486370f241ca430b81e604443f689a3194d073e5e281131795034e217831b03b2034c05b40bd85120dd41d18a57039e25e46b5830b017a35d2454c36d149d002e00588c49147002c6a742f18016))))) (q (q (q (ReplayFast.packedGroup 6 0x25de3b88c410e9d1dfe4b2856b00410916150897f0c3a02ac3bf82450cd219aa4bac2cb085201ec0e940d18a62346c068818892e3159c61c48c991921f4c44087b111d30fa412048c9902e181445585670c0a22ac40b852b186e28b240bc8810f62236a10ec22f043a02da302c1a50a36068a29ec22f0a020172263c5010bcd11de14d84c4882b17042f1424389f6090c2f1413b827619fc3da43ed8c4e131a016c375027214344d8810b149625640b38165005a318c23b80bb0fdd04ee09d87d887d7159c29588e8849315ac542413b882a1f540ad8ce102761fc4001824904620dbc21a83d90d5e1f5a124c3750ef233843ee83ed14de16ec29e413b82b6338409d87e90b86159c12487dd07da1de453783eb0a7b071447e42498462159446485e0827710543bc87df19c2143466d88fd00b62efc532887b169e04ec32c82490ea60a4c0898b4a882b2efc1ba8415051225f4353853d0d1e18142a04415855a0dd43bc87df19c21ff453583bf1aa625c43f4850d022a15945f6881712ea12bc20a497589ee112c4ea8c9f13b525c64c980f30d77159c35d496f8186083c2e743b58b6213ac1da85ac92d71cb439c435b86b6227a4a5c5b10a82030c6578aec8187030c2e745ad8b620a5c29c85ad0fca083c61949398b62252c49c453d874614f434a4967810215a40c440c3818617320c0c6550301259631382310865252e2d88c069203159c29940d58caa02e43bc87df0d6a002c06a80cd0d1224043b786390c5217a433186610fc617ec2248ae489af24c43f586ad0b5e1aac32a8b5d0ef21f7c57782a1169e19644c3894909ae187c61387e2843f1594005894b043e02cc216496386de258c313842c92c7189c4a5421382ca084c0b3426584ca041c4ac425b827204d436688010e5a096a4aecbfb17060e7c09882810d810d360878453069a1eaa134c26915bd256e4008c5d0dbd254e27f82250ad6179a4a7c0030bc923ee39a8a2502a5176631385d891c70f8432e44ab93360534255885c9173112c2fd8d2f0c022f5c34785ed005203f429286cf0b12164439f46f78a4a14b42878511021e29a412e88ca860f125425c849284c316d42d78ae50c8221e20cac3f706fa2b043638bbd076e1bdc2be83c9032905760ae826084830f041bb83b70822104c4ae8a2d11260c1c12088e300521b1a130c8ab106a0f041bb87a110e20fa445c826111f5057641a87a110e2236c0ae4229845202da392c8e50ba50fc61b883f082bb1024491815c841b083434a447584de113c2ff43e5867e098c3218479122219ec15e860109d6139c278802708aa1c9445a40cf8bd202e432189570bf619ec12a826f07ca11d4239891f004209f4067494b8e6a08cc0054191831e064446544798c86098c19f82bd0c0219ec63b802708f20f921e1c3c307d222e2053cb4f16ba190c1be83f711fa338402d8aef073e16bc0988879067e0d1437180a70dca1c2c5bd8292928f11b402b44058c2e101249bc3651339032618182fd019224960ed8924864b0c9417f493388d618ba497c21f046602da0aec1a30f4221c455b86a5125e1fa41ee881d02ba20d2497c3e913ba068a3a8c5950d7e1d42496c59d0121249e282805c8bb314142ec81d2924b0c8c05b46d98c521b623b3c7670cc9248e2ce87a6924305341188187123701f439a89b892330a9c1d6490b88aa1c9e393873891f728b441a48f58d8e1b32109c0bb042506365ad818c839f2d6c0e740bd96b602f20aecb5b02b907ce5ad81f291e32d6c64844f796b613da477cb5b1681071e5ad81c691cb2d6c586459396b6164a125cb5b04950f465ad83d091972d6c46541f596b607d2471cb5b150107165ad81c4841f2d6c10748db96b635e246ccb5b1bd923365ad8cb6918f2d6c50148c596b631ea37ccb5b0df122d65ad8ba2915f2d6c63248a996b62ffa453cb5b17f9226e5ad8c148dcf2d6c373488d96b627b243ccb5b15e1084e5ad821290ef2d6c554486396b62eaa427cb5b11f520e65ad8b7c90432d6c557480996b6236a24fcb5b093d1afe5ad86be8d972d6c365474996b61d2239fcb5b0e7d1b465ad86d08dc72d6c37146df96b61b7a053cb5b014d1b765ad86dc8e732d6c39c46cd96b61b32400cb5b14311fbe5ad88e48fdb169c681809701dd1b6e4dc84030db51ba627d85e68d170ddc34546378aca1ba20dfc2330e6903be0df81c101de18da3e7c7e9159e1ed23d6c33f15c11ea601f80110b4214da3d3cad10032006c00887d0824f067409342cf859e21923cfc501091d1d9610f80b68ebf111423d459789f6165c2ee471788d61fba38ac5e101aa1772374c59d0d491b6627f868c8d7714ac29946b9892a124c25c80108d6f15ac11885e68497001c125418d87960632205c3f71491071e0e3840a89a72d6c26946b396b6272a351c04d1b5d0e5e1118396812b18a404a41f18ac607c2327c22d115112ae05584aa889b15a422645c38a562a8a001c6b5000515b62e1856c8ae7170c2b9456f8b8615ba11bc5c3046d08ee2e1823a8b53170c2d445718b8615c22f2c5c30d75141e2e185068a17170c28545bf8b8616fa02ec5e500b9177e2ef805c8bc7178c02e45e18bc201722eec5dd00b9179e2f3805c845f08bc02e42338466017210cc21900b9087610e805c843f087c02e4231846201722acc55900b9) (q (ReplayFast.packedGroup 6 0x92208cc771048a0eac1f0893115de05dc00e40fb8ee60154021824500ea095401f8277106e0b14407812d0292074c059882f05a618a44e6883c80ab01541d48075057e0a7444f842b0d3610ca039c03b00e5015614e889f0532010c28d8075048a0b140c380f3007e0ebc1f0873500aa002c07d811905de110c2518aef0db60bcc11082b10ad903ee1f082450d6a10a202ac3af083e0a7444f8851058a01d401f82bf05860e6a021c0fb06a60154021877b028a20d416280f302321fa403a8255058108862b08176808703ec02a8941113e01d41228043007e00ec16288b30292053405980b700a60b4c03983a912e6175c2b682b1058d01561a9894100ea091402a822105e200fc13b82c5029202cc05b82d3075225cc4d48837103e33a435a88b086a701d4126895f01660cd620183b285e3267c11082f10ace0b4c13e836d048a01543b8874f133a04b44d182c485e308841b6824500aa250444f8175192a04b4059895f05a61d3c3b8827d13390886122805500a60db44a0889f0ad225a464a88330166257a07dc24500ea0b0c07d82f10c52014c16382210ad232941a9848f072a0f9c19a8771185a007219ac335024203cc122899507c210a6577807504aa20f416087f087cf1cd4285899509450e5612282f100a615a424785010e6a0eb21a9c445048a01d412a891c8443091403a80fb05e218a416382c3114a22ac1a9822086b717042ef435380ea095412289570c86207413a877b028a34241d54221848a01d407d82f10c520b1c1188681028a1dec13a8220858f014c021803f04ee08842b4844d07ce0cd424784bb0a150886455883519d2207207dc07505860b1c122835301f608841ad803f00760084162814d114a3104118896503121cd42ec8a4e86b701d416182c7048a1dec13a897f00422294620823112ca189c39a88a30a0a25f43274221848a05144d989550756229444f83e1030e31040bb822081f70d6c1b68245002a328c1a9807504aa10a43d288750ee220dc11e8275103e00842f486b511461fac1bb83c70d6216ec5ae8395123a255c68e80fb089218fc41686c715b21b32358c5670f5110a61b68245002a328c03a82c3058e10a4118856707ce325409087a90b8222fc358801c917f08c44b28627124e1cd23d4c23100ea0b1c12282750042259431387350a0a2a442f34429988209121f3c2310ace06221a9c88906a620ba1b6c14502360b121a9c245002a328c4458075058609541bb8cb106b61d3c13a899510320f8439a83c706da0d4c19a436d9262159a1adc0750637010c3d4417592aa05d217cc8b3066a100432e42c592aa227c0bf42c186ee0c6a0e9c463149506ce2b2843282ef1cd41b6807512aa227c0bb817f007e258c31385d9149e0be40d9897c82ef01d4160807b0e6a0eaa03ac177048a074c03a82f113722c644484075848a05dc03a89450589074e122817700ea25140e982c5858a22c20e9c245128a26e41f081d284432bbc45541d388e600545074177848a05dc1ad88bf053225140e9818702fe0dbc1f38433002a0f84110817706b6002c45f8299128a074c0c3817f00ea0dbc21987350ac217646dc8a4f007226c2110c429141e15b203ac97506b6251403a86810442270c44849b192ee0f6404e4221936225d40bb835b001622fc4a281d302fe061c03a83af08361cd414c829d044206cc08c864f0bb200724e1c8bf04fa282412249b183a605dc1ad800b128a05fc0c38075075e106c39a85390bb2293c01c885112fb02744bbc4c9048525d64a28245058b2c641d741d3917e0d6c0bb807b058a074a340c0810ad6061a03ac94502ee0d6c005868100ea02040c385691a1210cc1b788ab07b625f203ac539128a0d6c03a89750e6a01ec2b6818692eb25141d7407580ea22fa4a2c8bf053a05dc4a248bf82ee0d6c00589750166106c1d9407582ee0d6c122829d053210a445f807502fe25160a483a912e602da45fc5390d020d6c0bb8245188225dc448814506de25140e94681985a0912214c12313450d6e1ad84288c6710cc64a80b282ef091445f827d0c661a040968177133b118c5e94177917e0a743408149016e05dc45981450c660a6413e82451362048c4ce49b18a72014c22084a30e9e0ac455282f2933b05dc45f829d11661a040b781490166227c1d4842b016e051412286330a72014c14c827d136222243bd83e7133926c609688fb937e1592340c177117e0a7444f89b08c671a040bb88bf053a22cc44f829904fa091447d8187192a05140a683a9016602dc029888b0ee210ac3198123133b0104247899d0a0123ee040807b11f6222a340c177117e0a7444f8681136306640c34681848a11cc0bb88bf053a22cc44f8299028a05240a6816f016602dc3b882d5007201cc34080209167227c19a88b3030522fe45f82cb033301ec0cc49a993521ad42b28c2d112126a6620856482ef05dc2b2442795de22c20bbc17706da108432e41778d6a09142138177067210ac39a807b00420b524d1c0151946046c4bb4427884e0dbc1f34427884e267e1b68198884f0bc40408177048a0ce421582cb07c209f4498899e82ef0914213841f137205dc04085690ad60f9c165827d133b0f6c4ce899f954a22c24cec5b1166222ac4bec7f1135e20f20bbc427048a25f40bb82d50d6a00824bec41f075d) (ReplayFast.packedGroup 6 0x3cc4c9880e8673088c01c88110102061c2b18ce1103d0cae33a830d118d057e0af880e864f0c4c49e8af3090211ec03386071291057e16387b9007220441be88150f020fdc532805b177e23f45058313103e1dac2ac819501e6057c29b8445090224f4579419594ca0c4c02d813106fa136c58b899312b208fc0ca86610421034606885e6858f0cac193881f0072204467085670672159440982c70a66048448a43398ace0ce41df82c78a6600e440880f3058d0ce635286530a5d0cae193881f00722044336832b077e33842bf8b328657203c193881f0072204446780f319c22402193c55d0072204448289510fae03cc40782fb8792233a163c8cf101d0b16011802905710916290869483bf19dc163867483af147465d41b587022f7a094c86310ed033e679899a800b14342b580ab00fa033c002818881df08c42b58921085e100c39a85c10a7900e6094803881af195430185e2807300e406b82450e6a08b411387b90fae300440740d7848a00e420183e101de146c40a878101ae075c21a832d068220943568b4f16ba16bc43c8639036a1a920ebc24500721cd405c83e10d6a03bc1228409102a1e04412880f0d5a1aac5a78b5d0b5e312c37188f30dfe28f418b40d7848a159412280390e6a0f84077851b086a035c35685ab036a178a01cc039025209140778a97075a0ebc40f812d11f6034a094c129101d00e6407803902530efc46a824501de04441ed87d68073203c07781d7075a091440783af058a10ac077851b036a09f401c82fb0fe500e6215803f03be02cc0948039165d0bee19682ad14aa0ada162c0ef048a04b40f681d704461ee4085816483af1f5c08cc1111359034e069842c81df203c40e82c5023220641228735080610041f082fb104a0d044128003048a1aac35686550b560c9c498881f03ae20940018245065613f4601855d01dd0cae412800306a10c9e295892f0a0a178a17dc24507c21cd457786ad0b560bec29585650e2a159c077c7b918021f5c45180ee85f70f8412286ab0cb21ab45a78735017220543c0893116ba2b945798c20823303bc1228735080610041f080b301ca2bbc41285030c520462072c2a108e20392162c81d058a0bec077ca5501dd0bee4128003048a00fc45187b918021f5a0cfc55b033d0be625884ad09010bc6272855905df18bc4a342c7818a231a162c81d01de2954110c87f0eed03be55d85a106ee0914100838f07261f5c1df80f30442036429b8d03007a03ba161c27d0baa0a82122c813048a0afe063881c848b09144078813102a1e0446d880f0f720ddc4098dcf0a5625c2122c80f102620543c088e88467017c40c422188b60882117c5ab0b6214ac272857f09fe1772110c53703af168455d41d388e211da0dac80f036a1f5c2d38aba838b16bc5c48d330186202c10741b5903a160c1e48a328367167455d419f88d618642a6819983ce16fa0bcc52f180612e42f341778a1a05d62d8862082e305342ae8ca3002a15444dc897f09560c9c0f48cf2824708942b3859b0bc1046635a879481f7189c07d8765086503ee11981b281e31f2459c853281cb100c39a80b31485033e05b8cf3045e1e7c0c3846119d902760eb80f080a7056c0d1809d00e614e407d8123023604843b9811901ca05240b6836302ea05dc06781710bd2014c407856702f20dc441e80210c86123c22285fa82f32a441ad41718a0205c2067c17702ea046407d812302361dcc072814906c6203c14c851b013a0b4c1968371019e20f20bbc11901f6048c08d877301ca05241b1880f053201cc29c876f0cd620f432a88d682eb03940a480fb0246046c3b9829900e614e405b81750cce0cac3354175813a046407d812302361dcc0728149016e14ac14c85670cba0c74165825518c22472072c119013a159c072885d030d046607d812302361dcc11e882b00e60e641568059010205bc41787870bd2118c61e85b7123e182423e86630cc21124148870d0e7d03ee35d809d960a01ce03980fb0ac60d0c04e8073029a155c0f485bf023103ee03989d700e625fc15080fb1bae05e4255801481f70274039814d030e020403d897f053a0a8407d80b682330274039814d0ac225fc14e82a101ca217405b868101f707a400a8a8681cb01ec1178186813b26e4039c837007e21841e08073007e21840ad883710ea1e9403ac37707d2236c35685bb038901ce41b803f10c2015617d8055033e28b202ac3e9173d010e1aa80e4807f066402a897f008601d40398175025a051404e80fb023200fc4df8770823301cc17c40fb80aa0cd405982d301f618a4021809d00e605d40968245132a0f84577817681f701d41228043013a01cc0ba812d04aa26fc57c888a813b01cc02a833501660b4c122809d0042170445f409d80ea01cc118818902ea0514021851b14c6159411881890c66002c39a81b5098d01ce02a809d196201ca04ec33900aa0cd405982d30086146c03a8245001e09d407d80950ada1dfc2ec86270e6a293c4bb8719013903ee02a833501660b4c12280210ad626541f08931084d01ce19c8055066a02cc16980430a36091403a80fb023200fc13b82c5025a01cc39a877f0ada18a40bb89bf19d2207a0bbc9bf116101ce03984890ada05c6282802082331dc419c80550086091408c812d02e2292c231874f137e))) (q (q (ReplayFast.packedGroup 6 0xe7e2f8828319510c9e428802c833306642a9431d86d200b2161c59d15a507960618d33013d0546217843514e6079418e80b6810b122c042405d87b200b200ec01d006b0f640af87d8803b00d400e87db02761fac1fb837d0cda23f45778bbf0b56195402e87b5073e09f430f87e304321fa43ef877903661f6206acb7b0d8d01762b282310ac21784217805d0b3a29cc28488870aa900d600e87db07ee04ec1be82ad006a1f6466d805b12c223f45ae8b4f177e1abc2d7865912060ef41238929145d00d609d87eb07ee0df43ef877915de04d402d839f11fa2efc098827d0caa196430f87e3064e112c2278449105900763ec803f0f6a1abc016836107b2087c06a8777003a00d206ac3e10e6a02e426b4035954a196c61d8b3104fa2fd423085ab059a00d43f58cfd04ea1da203fc409055a00b40ef83610ec1007606a802108e60ddc10f8b5708120ab42f486af10f600b41b084210fe20b0c330801d116216c4498851307c210ac0f68217044e137c2e88c9911ca04b42de401d86c2109c1f0840108061cd43568c4700fe16ac1b1848502a20072213c3610856265454b887d003a0a7468a42c38bd20b0c3048bf50d521aac23088b10b560f842a689b3132a122c544801c884317a40d08b5d0cb62d3c61d83e317ea077c23283ed8e5a23ba06ac21f0d6a0dbc447842d07c2100c39a8c010d5a035435543eb8c7e191c3a443b38766174a1f3c57b0aee17321f1c5af0d510ece2ba85d0872f161429243878a4a144428788ca862b0c5446842eb86220a42114c6470c7e112c5d086f6843315643b541918796330c46e8190830b143c2c485248247086411440d998ee01b2057c1831a3e061201cc02d0072048c06c83db10b20f6c41485a5015e0a8a06cc039005a0364175433986ee0fdc1dc42eb8d5e20ba14dc845007e1ffa06cc0d90246169414d82a285cf0d144a6429b805a03cc4cb8ad282af33843e640d9824600b40ab80d900be09ae4a7882881b3169435280d901e6265c4144157998e017c22b802d05361ad40ab8a2101e609aa152caa70fe9055e016805f08ae168c66385a50a6e03cc092811d0946265c41b8ce102ae209a14dccc700be115c2d286a50c72192c06c852f01e6049408e84a304d60e1c41b8ce117ea209c32a82a50c4909ae4cb8837185a20f20dcc65b08ca1ccc0dc81970cee031436883ff15dd06e631e864517e61aa201cc039024700b4357883481c70f1c1ba805b077223743568b5d071e038c2be826b0d89029e09085a5024608942b383eb13e206e462c4039805a00e41ed83b280730ce401c847302421694424839680730ce40af8039005a0f8c05387bb0fea098c3d640a787c613ac23985a50c86312433a867b0caa0cb40538445007a120430085fb00b2095417582e70d220a6c0de818b07750a6e14f887c814f1eec2d28d0d0536029c41383b103f219ac2a5852e814f1e1441580a687c720f42d286b515a90a7e14f82ca87671abc41443a984da180201cc02d00720ce21a1c5db03810ce6414815f8d5e00b201cc5a50aca08ac01c801b003200443d986af1a1500e62d286a5097a036426585e3023a27c40de402d901e00b440c83a90072057c40e403987ce00e2163cd070d4906ce46683e280730ce41d482c7077e06cc40987b9044626943dc81b310260fb435a8825005a20641d48343103a00e4408856509d619e432c867b101e0dd416388150f022e5426981150c822f141c5825f1652232a19cc3a90366204c1d987b907da108419c43ed805a0ea41a1881d101e206416383bf172a13721f1c10b1a5d0ece1f0880f007220441d9881d102a1e041f143b3875200b440c815f8b4a057a1c0c067118d00b61d9881f007220444078427103a338421480391022203c1d9881f084e207467081b31026159416383bf0d4a18e41c0882504f20fb43dc8d5507fe00b21f6c56b046217842f385c109c207a45ba867a87030ecc40f8039102233840d988130aca109c40e880f09fe0e0435b87b8870300e44088375058e0efc0d988131aaa04e44d3838107c20fb452a44298b06167c66087d6884f0ecc40f80391022338402f43b38766203a20fc1ff0b1a042c1ba8a7f026a264c26d825f1652350c27a85d3111a1b1c27882790d990ece1d9855b103a158c3dc83e78072204440a878107ee0f8e08586ad032a1aaa1d9c03910220fdc102880e87531f5c16383c9101d0e6e14f8a38858f0b1c407413583ee0ffc09a439588d628421c0c1b3102607b41158165020a1f5a1b8c445064d0db60ff806104b70a2439d8aeb1ad21194395895d0d822fec18a825907461cc412d435b8cda24ac3148686858f00e44088375071e233c01c881106ea20543c0884682531b0409442bf8ab214ca09ac135039a16d40ea423388aa00ac013816a836700e440883e3036635f43eb82bf0b4a203c1e0841304160b1c3dc41b38366181440e815f04650d4e02f884886a3159435243398672203a0bfc17f025a1f8219cc339103a0d0e2d282c6867300e4408834307c2088c38c8565000620943f0812d067205fc1a8881886870f841a180391022203c1ba8121103a03cc38c8565000620943f0839f12b20ce413e825510320b2c1a8c4eb00b22e542404343901e03cc3f980391326204219cc039102204b419c87f30446338440f85630306) (ReplayFast.packedGroup 6 0xde1bb807b0fa6228c3578037072603cc08588ab0b4a05442118537088a24743bb4037806e102403d87d30d5e24ac01688a304aa0e2c0428697113102160f6887d02ca04b44aa4037881201ec3e986af125600b45ae837711021ec41c88893175e16ec1c780f31156095421d85a50d9a054405c887d0a6e14cc14e8043059a00dc042410786ee0e4407b810707ee0ce40e688970d890546204802d12560f5c21581c101261cd2071c83d1192219a03dc07b107a2324433803f10a60dd407180f319c222c41c9825502a20f844b0827d048e0b2c0bd8682848f23244cb892a82a301ec079883d1192219c1a789970059038e41e88c910ce0f6c03d883d1192219c01f8223024222ac2b2859f0e321a940a8892b0c721a0413689d5112101ee191886704460f6c03d85650b3e1c6421781bb03c202ca03dc32310ce00fc429883d033a22043d8807b07ee038a03dc32310ce00fc429807b107a0f6c67088b107ea22442ae88ab06ea088c0ad819d11021ec4016889507c205fc3f089610f3601645df8b5d11fa0c4c48183bd048e18d457982df0e26111c24f4323919220f203dc323044a060c0c4807b107a232443383690aca221a1b4c8c907b6219a191c83d064622ac1b488531192219c62b812d0fc20f8401c834f87ae2252191c32303060624096808111220d3c4298369807e219c40b883c869f1ec441e88c910ce134c136802d12561f841eb8b348647146c11180c710cd086e058821b1139008616582cd0102008205ec37512f60a2405e8992864307c4235808108e2074c4b4883281bf01cc40288070ffe05c43c540d5907e01cc3fc40c38a1e16bc354865f16ca202c594839701861b3401580df01a90be660e80ae85db099c10042c58a1e24ec379873e81d7061c075818885830874374428b8b3a32f205ec267058a02f211bc20f11e506e63688746831b17a432d8c3b11820f8c23281b90e661cb438d88ef0cea19dc278834e82bf13ac0af84eb1a9a0d2c17c867a819b0fb42344045808a00b406687b50796004c3dd8b0f0f79055e22586f704522f5a066c1ab019a1f4c35a8942819b011401680130f7a0fdc0d584a709ba1dd43e08643169e2d743cd8987068a21e2022c0130f7a0fdc0d584dd07b2194403f87d3008a1edc1b080cd02ae06343da898f012e095417f83250f760c841028cdb12b218940fc80f30f8a15cc230853709d61d7a0c6c0130f7a0b941be87750f821eec086c3c90722211c10040cd835619441ec84dd0d320a2c2648a8d11a602ac0588323046e10c203fc65107b21ad41b488f715d1011603f80450f8901fe26e80130f7a055c00987bd07ee2fa42358a650d5609f41e7404580261ef40228be900490116239866d055a18ba009c4dd0eea1f0426587bf021a1f2c00987d3019a011403f8b4f16ba1ddc1f087350f3602e441086de80ff004c3e984dd021a1f2c02284cb0f7e03343ba87c1169e2d7432d8c2d15de2cc41f187cd07c22a5c4ca879900fe115456284770cf219141a28ae480ff1dd401683d90f7601fc3da81110581011626587bf019a0ab426e80130fa604343e587750f8209543dd818d169e2d7432d8c2d15de0f8c3e683e1152e26543cc82ed005a077c1ec83610c7201fc2158d4b06061ed40f680310b1a04441e4804485db115456282ed08ed06363dd84dd05420954136802d06c20b34165847100b21f142258a16819b03340c641c382262f0a0c6c7bb021a1f2c00987d309ba2cac265877506ee08041c9811501fe29a41e8852508a214940e288388027043426587bf0026033437d87bb03861efc35a818d0d49098635a89570c721a943dd818d8b061f2c50a811105161ed2066ca830f75004e26587bf0d6a04343e584dd06de228c3da858d04c2002c21683e10e6a063406686ad0f8a15cc00985ab0b6229ec00a87cd04aa294c2a7426189961efc35a88a30f6a04343e583d90f7600b4043c111010d043608687bb04c22a0c1bb820107261ed407985a50545098608687b70a36132c130802d00721ed41e586c287e3190c52d42618f76132c3df810d0df60ddc541820107261ed407987c703561a5c3f6418d8d6a0fc4171415f92921b44613873e821b132c3df810d07b2057c3dd410d8f76132c3df87750f820ddc13087d306de000c447842d0f6a0f8439a83c901720e44086818d10d20e3a130c4cb0f7e137415687750f822d745a786af04420f8439a86ad0d5602e432c88c704c1137628284dc8a3b1cd4216450b86fa1a52282c56509f9137626e87ba89ef0dd408a8b2b19be255c2fe85ed09ed137626e84fd0a0a1a94284c3d902bd14160d5865102bd13f626587be89bb16740d544d78556188a265c7750f8201d43dd4343868623fa03ac055078201d2263c64b0f4d12f641b884d14d6201a186c67b061a19d225dcb310cb613ac27884e70b6216d437385ef15ca2fcc30742f988d22524395806905f21d220eac5b507fe2f8c0e68b6103a912e60fc8933027912b62da8d4d0da1007e09c8c5b003d123e1b483d90c9a0324216448b89fe1ada242c01b0022006422141fd92be07f223ec59d0b3e25b223bcac50ce911562f78656842b16cc10a444d8c8218ec275806b090217e457086711a821aa21dbc37d07ee0eda214c559151d109e69980c30dbd10860a188310de217c4141872f16d5)) (q (ReplayFast.packedGroup 6 0x255c1e884510c7e0ba40e288cb051a36020cbc563010218a423586b9032d0be628d80c701aa143443d42e5803a146c063886702b6167c4a9885908961e3442a826d178a2be41d489350bfe18e408986910bda1a9436083bf0daa2c3c4708da7107e1fe4230878e85b7112c28d80c70f1a21541368bc515f20ea449a85ff0c7e191c08981cf0bda0e1c2ba86c70d520986699876684af000c4c283f484570bf459f41d183a22d846194225923612aa0f8c225003907ae189805d08690486090801c82a3054400e41d398ee1fba0b3c7ef02cd06061048c77143d05c61048c7702d504ee12b828112b22ecc5154107879a041a09bc563032d041e1e98039003900162b58081192a0012064c59b003901d60888b28806b08ac00ec7d90d5e007403a805d019215942e1896d05fa1a9200ec1070f6a03243f4801d0ffa1f5401a87f10fbe1de415981370fd6067c3f1862f171a2ac4275844d04fa11840c08674826f00d43f8801d0faa1ff449c81070f6a2cac3ef87790b6234cc65f837716ba136c36686c7156a2dec3208513109d041e03a80c90fd2041c3ed80350fe2126c2b2813702e211da09bc01d0ffa01d408387db06ee0e4c079849b006a1fc45a7856516ba056c06487e9081204dc222813b0b0625443f582a3076a1f8a09dc01d0ffa00d43f884450bfe1a3c06487e90276252c3f5878b029a0be209bc0c90fd204dc2c185350277056c03a840901921fa43bc855d12de16c43f5413782b600d43f88075081203243f489510a6218743f58569017216b43f14107820e03243f487b5003a1f544c980f3006a1fc43fe85050fbe1de409d87eb03a6067c3f181371719041e06487e902760fdc08387ea803b00d43f8801d00e900d603a803500ea1ad406487e912da13644e040758fba1f643ef877911d201d20e9c5c3057d065e238808103a607c441940c98fb203242848260819318143ee82db0fe20b940cb87db0fb20df41fb80c90fbe1de41e38a65076e237447081eb17360b645a58a2e832f18143ee82db0fe20b940cb87d885cb1ad41ab831d04ea0f644b642db8c0a1f7400e87d505ca0b6c4ff87d885cb0b944b6863705fa0f1c3ec42e58a420b945ae8b4f0fbe1de416d80c310420e7a061c58501850e7e3ed87790dbe02e4398873517a10b9606487df0ef20fdc1be813b0fd614844c683a111fa2c943cd8bb7025a16ac0af862b0fc5032606482618c0a1f72002c005016d065e1e383770a361f3c4c1803f0fa903260cb87f104c203243da839f0fb21ad41bb89a704aa09b41728326873f065c3f8839f091e0d5a1cfc1970fe20e7c13a848f8d5e1f621cfc1970fe2098406487b50fb6160c6a18b1706fa1f541b785e90fbe1de45328695051a143c3ec837d09b6269c3a586af0d8a09541df8bbd05ae0ad2064c7d506de1ad401f87d90d5e09d41ab805d06d210d4539892501920bfc1238a3484c3065c3f886b50a362fa43ed82db073e017424d87d9061209821cfc2db0d161f6216dc2670fb1092e2f487ab16f62d6455a838305060964287893509620b6c1258649093e1d8a0cbc5e90fbe1de424785650cb60f8c00e87d517c212ec1cf87ab0d8e23bc0cb448f891e148600e87d4891f123c25087da8a0b1cec2dc8956891f123c3f184d509361ed460287d8891f11cc24787b509aa126e02e8327113e1004197842c891f1f7c3bc8aa518760e7c143865b1a8a17a457786a917c20fec36786c70e661b34232834b00ca16dc33b888d05790ace32d8aa509760f8c1438679032e0d2c159863b0c822bbc24d884e826f099465f82810d9e1ccc0358a3113020d2c2348137115d11de61687ea88bb013c575425b84b60a241344133826603d40b2445590460f6c3ed44478a5e1f2422e84fb0b2e305c2f340d381a60eba0fec1fd05a5108e3ba87890f1a00fc3be40e181c21b921fac037101903f628880fd0a4d0fb65958601126a17fc32083d10bda0e1a1eec2fd003101fe49187a2805b01fc01642e5891e00b201cc2e50071010e021802c87b323dc01643d7926e00b2192c32500590326064802c86c70d8c01643cf8a4600b21c6c90700590dc653c802c86d328dc016436790da00b21b2c8e700590d86435802c86b320ec016435795d200b21aac2e512190d3e1c6802c8127024c01642e185c200b217bc2f700590ce61ac802c865f0d5c016432386aa00b218cc3dd00590c4e1b0802c81330b9404c430391a600b2180c30100590bfe17f802c812f025c01642fd8ca200b215ac2fd005909de181802c84eb1934016424784ee00b2102c275005907361b2802c82f70d9c016415187ae00b2068c065159902165ee832f050e0c5415a4037806e1fc4071883d010a214c01f817a810b20f41bb8085006e1fc40688ca10fa5034641e80d102a20fdc49888b1020f157410240d1820e20f40a880e3006e1fc40e680f302061f4c11889670462159c295856501a1073601b82fb0fe1065618c891682f730043e94151820e0df445580370fe226ac41e4107806e1fc40718853007e1f4c600883c810b00dc3f883c9107901ee43380c7115500de071883d08120f6c01b822b0aca10d4357892a806f01ec3e9819d11021ec45ae803710a60fdc5df88fd0f36021408383c707160652042cce11162299444087b112b203cc08588ab0b4a28a429b83711121) (ReplayFast.packedGroup 6 0x16c47e8bbf0f3604b42d580a10aae154441784610aba353425687bb116a1db409886e117da1992046c24f04a234a200bc829011a219c42c81490f7e0a6428f823d001e005c07988550f1a049c1bb8b4f16a60e4426c83bf079e17941098c0b025a094c16b816f07c21e4c4fd842910c105be1de8b5f0d59023628f8149039a0a6400782cb075a33d4046414993220a640b78149076105be4c882990a3e05bc42c808105a218a41a1886682df264414c8399055a035429c851f08e611b40b7877703f21e3c6628668868720a428f8ce9116d05be1cc82ad01aa310427780f0829305240b7836286770efc19d882884ff098c0688d450c862af419f827f07e22ad445d84f3136a1d145b0812f0d8d0d065ae8643067e2d3c06188788673159c09080c90a65008e0158023142d0cc60908950864304740928782863f025c5684319877e3284187c6af05f1091e17c82058eb21a920dec205048e1e0a0cec19d0b5104ae0ce812a8137067404d4099833a026200ec1bd003906ee0dd801c85f30c6400e4217842e0072049c09300390496092801c844f089c00e422384460072174c3db0039047608e801c812f025c00e42e58b4e007216ec6a509820064008801b08810b264058426852f0a5c16442c597420e1a109cb1504250b060d086e6856f17a42cc42a798222e0a057c00d015d0a2e21c890a84af10f416241d98a1e0e5a04ec1d90139093631e840684872b740b942418aba051a01bc0371ab508e606584be82e705cc42f4235904e1ebc41f40af823602ba0d2c30f1585068e3578b1f003a06940b983c10812133c2cd837706321e9c04b81a313ea0d0a069c0d30759079e025804d14561e220edcb29072624d45888738839718140b941c193be22220d8c1cb1205068e17e8d0082e7068c1f488710f42090441a41598092013415c413d8ad20c82091c5bb0df1040e102824d097103ee0e0801c81d718fc67540a98a06367a03ec0a90a0201f424a818701d611ac0ac40f18072219a06bc0391079031e153813c814f17c46904047820a040c41a402f870a0e0c01786c6807315fc06b84c7018e146c295805f0d4a0efc078832d008e07b405384dd01f60e3420c803881f707b419686a5077e00741ef81cd083220a442c81730ff1029e02380f101ae131c2bf80c70a561a9402f80a7043a0f7c19c404781ae131c2bf80c70a561e9c27d805f008e179c2f185670ab216ac2a485c109ba090c0f383af028a07e413e812301f5051632a86a882470fa461588410f12090441340fb90c220fc1fb8bf881e315fc06b84c7018e14ac35283bf0f4e13ec023868d0d12129432a86130c22185c07d84dd01e2048c47585e28247185c0918145003a0eb46008827097a120c414414583b6101207dc5670581031e2bf80d7028a035c06388290afe1e9c27d80470cda06c43fc84a501f60d3a0d8c0d7018e20a42bf89230d4a0efc6e64047808e13fc06b857f0f4e248c32586a5063e0efc314805f0afe0514063882902db37343fc404781ae15fc3d389230c9613ec352831f077e11bc11c816d071a00e40d880471ae61a220d8c57f0c9613ec1ae86890caa0fa4355416d8afe005406b87a71246192c3528239028a03c427d831f08de0f7c0e68689008e02ac058823481e3156415f85530dd206c40b680f0846b035c2bf84470ace08d420a42398afe035c3d3864b09f60c7c23782ad0a36031c42c8829089615fc33680fb0472007408882570d4a160c2964257877e31fc600837709ba243c06a42398afe167c1c640fb84ae09b407d84dc834f08c421a415d88a2114c41c41018bd618fc2fe40fb8216069a06bc239051615fc08084a70b3a13ec31b8d03077e00740ae84dd180213742bf83bf06ae03ec1f0841b083a035c34440fb84c615fc17282dd075a09f415b832d0d120ca407d42e596aa01841968c6c82bb15fc2ce835709f6129c156823109161ba42f185610ace170412181e7075e12f46e6882b0f0a20bc41a88270662112c286837d07ee18fc294810f0321040611c828b0afe04041ab86a5077e098c4ff8ad282030ba4118852b0b3e004400d801908862b4c095815d0ac2275c0c18b01025a052c08082e485d311f426e8c0115a508e6145857f05d2129c2ce84fb0c6e340c1ab83bf003a0be43fa836f0db21a34344882f094a08e4023832912ca137401783ad05bb1e14415882707ee0df41db82dd03210be6174859d051618dc1df89fd06ad0ba659f8ad30afe0dbc14582e909ba0be41ed8c0100390be62bf836f0db22c74352858308fa14ac496810513890ba611882e9007e1c640488b01086a00741df8c7e851709d417c84dd06820e7c5848ae304da0dd41458b0e873f192c008801b0032110c13a86390f1e2cfc1318a9915c60a2c1c743418c9609d431c895704da2b4a17cc64b15a6192c1748ab70036004400c8441088609d431c826d13aa255c58e84ff055615ac24642e98a56159c259428b934e041a0aec58308fa24b41458cc115a505160ae885e80c720fc425806310a502be0a280ae85cb0d044b24229845222e216dc4e91099095e043851b018e1e3412b826d02b60b9416d86910d1e04541c980ff07a2071429284510dd50b6e28d80c704ae0b9416d885910ce1e3442a826d02b626143fc82f907320dd44ac8d71022a237c07f8197123a)))) (q (q (q (ReplayFast.packedGroup 6 0x17345f989f88353042c18b81a882530dd409d8265025106ae13e8334834b0dd427e88ad034906a608581da834b041c46f41a384460ba435a8864833b17ac2f686eb105a1b1c13083e281c707dc10485cb01c502f613384c30179065e54c85fd16ee1baa0c4c4711915060e0b2813110021b1c0b884f1076623ba0b7c961110a1f8205fc267017d055e0a8831302ad04fe08f827d1439045e2ae8117027e086c0c480b3053e227a018c08108e200c40c44167900a00fc4254031992602cc01841558b1a08a20a7c1a903f9051e400814682971fbc4ad4147828e316c36a86df00e22ee20a3c3f302cd034e0698858827b17a40d04029889607645f8858b005104ae2b88c02823f112c27581d9142e11ec033846912921cb4477830c823304545cd838f04be10ec46588ef0b160392081c2a1196206f445b40ed9392044c06c40e588a22fc206cc44b09a62f140ec8a1704be10ec35e88ef0da60362071c32b0cf5034e0cb88608197098c082893508a216344f081ff03f62ca40808724817f04442c68a14816300d40a88430800b087400280728157099c0e44029889634bc30085fb17ae00a42f681cf0d7e1c0413940a987c22bbc07240a788120f8439a80b9046e261a041c367037e020a050c21316c2059204dc1a502dd026609c83a2811f29740b4408d86ce085c11383590a39020e216842f065e24ba01dc2ff056a00ec04d407790160792034cb5d010a027c19e8203057a02fc2e9405783fe23b200dc9570036247202ac1430d8e118c14180a70571014e271808e806711944fc40318736227a00ec1cb0812015401884c70072377401c8db709b20cc4265801d15ea2b9a00ecad307d2025c26c82f90812132c1058417065a0c0c17f8277015602c4170831b0476128c00e80ed01f500c602a87851056072c20480e300a60fa41e18b07169e2cf45db86ab05f2195402b80330bca2b4c0188339094e025c092811d09961dcc1038a7d106e08640818827011a0c0202bc0550812038c1e18bac80a7015420480e30f0a0f141f48b4f167a2c84209841111b213f46ac83490e0e014c205882680ab072c02b840900d2038c6b68003081209d4019805505f100ce01986a480d3102433687af0bca015426c82f9079e0d9435283dd0fa1015e20481a309fa072c02a8338807b04b405040338b421e9a016c5370a6600f4016403189b21a942998353005b176c07d402589b20a8a00dc6470465003e24281f880031ad401682ab001a000455f869f12120efc007401194ca209a000c001005a13e40088001005a13e400c802d001a0ba4023800109f200941df800f01222b4c00d82e300a21e42012c2a3003212cc2b481268003003434f800d077e1ad408f8001001f2cfc6e68ad280031ad401682ab001a017417480470152047c019868d084a185c05b8039004a003c0188099181a015c24a85630001015e2438083028e052c09581828063116426680310921003e007861d029e1d6c2b787e7094500962358615004900ce151845b0a5e00cc2488485099a266404c40478d420032012ccf5001f003c670884b0232209a007c8a5109a014441b400d805a0aac35a800f008e0034012801909f2192c55f80a90d4a047c30b84c10922020c16782a9015900960078047005a0aac35a801909f2192c05480250d09003e007802d0d6a0aac00d84f90c9602a416e811f0d1a1a141af8655004a1244041889f085e0f8435540258caa00b435a82ab007211ac0124047805a1ad4155803900d2011c00884f90c9602a43428655004b032c5fa80251099011e01686b500ae0aac01c846b002213e4325825108b21a14248811f0c2e016403b84c50552004c02381ff02d501a602b802d0d6a0aac2218441094601a426b84c50c2e034c15482b106de04dc05b81550aae07a40ee843081a7185c15580390d6a0b3c3c781ab073e02a43528735010602dc0ce8491042e19f4218406980ae00b415580390d6a32f46708b01059e1e3c2b7848d0926140c04140578d6a00b403485a1055600e434e84850032004400d80a9015a015c19480d31a920aa4670836f0ee2028409e815481a71ad4065c73501a501a615586a508b6192c297848500ae156c32a8cbd045e1aa2016c6b5019600b403481cd9a1e2b52034c039019600b435a866d00ba0ba4417878510562b8c5ae82d10fea098c0e68be506860d3c2d7835d0d560fe4579808f109e01a419e888286bb098c41580390d6a19b432a868909c21cdc047c6470b1e023c22484b6869f1aa46998ad915910d0e196837315c218743dd42d1894a0dbc3438655177e1aac41383e10eed00b635a80cb0d5e0d5c02e802d09b2006c00c801106ee0f243908437180206ac1678d4907ee233c4348c70840309b41004253980201120abc2230869047e25289a081971ad401c815701962c74444864b049e094408f802c81971ad40ab80cb01222adc128802d196a30044258013007e0bb440240cb80721ad4129801b0032004439084370d66273c59f82e9094a0dbc269825504da09d41a782770196141a129c0390d6a192c4e7825185d20b94352424f8b06163417486a482af00e43c2882b106a2b4c4178ae3094e08f402e82e90b1a055a11ec4a70d6a1a942c184c905ca29ec0ab8255063a09da0e6c039104e19b43c2851b19c220dc1be83f717aa) (ReplayFast.packedGroup 6 0x7400d8095001220a400f84790f0a20ac013882700360cfc1318565105e190c13f87bb01de0efc1748b4f05ea022c2fe83f109e61a443a087090db9009e00d833f04c6190c1f2827f07e20af430088bb004d007e004882f012a007c02f8834803f00243fa801d105220bc41580950036190c00f8827007e087c26e82e9020a04040548b1b1976114439c872d0e0e01bc31682a108ce20dc67683aa80df006c321895715de2a9412e82ea803f002400e882f10561e1404a801b0c8601bc26e807900fa09741378055106e04e400f8a4b1476119c63b8d2300e101f63c2882b00f2006c3fa882f0c862a642fe85ed00fa20dc505809902720ff42e48a4a80fb157c18540798036190c32d85e912ae0adc46086770cea17ec12e8345095213cc44d814b0e860ffc153406f87321fd44148565105e02042b58231030e04b41fb807908e2010403e8837110e14341df80848013025400d864304da002419f8479014a0fc445d8a31035a009e63b802700dd002600480ca805705242994009812a0024136801d0036190c05284dd00560a6c42c402b8036190c13680a509ba007404e802b01ba1594077808705d10376136801b0c86037405284fc81bb1fe423882a10a36035445b856b0102117c169846119da1e7204ec26d0036190c11a87f7013a1374052ca99134d0276136823104920d540798ccc805709b406e400984da0dd41c78107003609b432185fd0bda25640d6802b04f2215c1ba897b19d2042c07f84f700121b2438586f10526050204ac01b012a135404e8785105620bc052883501c2039e0cf883681c3006c26a82630c8616c4354865f1262039c2fe40a58682006a04ec01b09aa0cfc32187c307e2197c2738ba514622ad442b81ad009a009c5d3809d1a760a5407f8728813b006c19f8ba5009a02741f24095812a006c05280e1105e1ffc422826d007e027c18487c481c3029404a801b0c8603843c2882b0fea209c01f87bb16ba2d3c17386cd0e0e04dc12e826f05222a943168aed106e229c2a341378036190c4ab85fd08e218b43478175106d040600d85eb0499038600d80e1013d03ae425819f1099039e173868f0a82085457640e18036190c136801d10ae17f4595869101c2039c4d3801281cf1e240d487bc81c3006c13686430bfa17b40d684531656215c072815b0846030c46580ff078e3332055c2db0fed029600d80a5105e027404f40a599c2025400e801b014a02ac0658785105620dc0c6819e81bb273400d40cb813e006a055c09f10690296670801b0c86039442b82e7013a1e143fa8837031a030c052825d04de01043dd81350666051a020c4e90ac604dc0208030814b006c321885701860b9c0728b2b10422f2405288b4813b006c321885701ca0e64136837512b2079c08a80ff0186065a04ac01d003619b432188290bca21543c68859012a1fe40b6833f020e03940e180c301562c9c55a80ff1195025600d864304da255c00e8471012a20fc150809d013f041c0db409d82ee131443040958036190c1368957003a33840d2886109d211140d6407987ee01e2042c3a7076e23742a282d90b9101e6577801a80ef15743b54069820a07fc2c6819480ab23f41ca805a8037006c04f80d6805f00e41fa401b813e0074414883d000220ac3c2807700d21eec0ff8cb3010a209c00d87f5054a098c0658be500c2191c1f5891d0e720a2c376806b137a05a406e8b2500a9006e00e8829000207fc65985e910561e1400d815500a63104017866101d500be2f487390d9600bc34a86e501c2039c0b2401b803a20a41b786b5105e006c314825505aa0b3468b88a100b201e414c873502d61dcc21980f30139021604f80690f760074414883d000220ac3c2807719c202143fa82630c620db2042c09f003a20a441e800100ee01a43dd81ff196617a44158785055a02144ab81010036191c23a83f706fa0642042cce1013e0074414883d000201dc03487bb03fe32cc2f4882b0f0a0974137808500b60df4098820c810b07fc2c6810509e9006e00e8829000220ac4ab8101037a006c323872680d3027c00e8829107a00042f4882b0f0a01dc04a8827007e1fd41318aa717ca2474323806908e605546208015106a328c41b406996ba021403485870b1a0a2c4278027159902560ad809f003a20a441e800119c202543fa826305122bac4bc891d09860ae4232833d004e349204ac09f003a20a441e800110561e1403b83cb07ee0df41db85bb14ca23f45df879b0772237431a827d0c0e063c04a882f118a3212068cc0109f9027e10080778d5e20f44158785003a20a417480390d6a00040e685e9106a03940df87f504c62f945818af90c72093c0e487bb01a2202c03b809f0b62198c16041c990521ad401c82e9039a20d400085e9160618e4127826315f220ac3c2815b0346071441383eb19c2303c57541bf8d5e0074414883d0d6a0ba401c8001039a20d40728785037a095412e826f039220bc0df88270016085c45041c984de097422589d90c7218fc12782c481cb162c32380e4837f0074414883d00720ba435a81cd106a20ac3c281bf093a16bc2c28076837f00e4670801d1052000417486b5039a20d42f4882b0f0a00ce0da86c111961cac3308032837b0dbc00080390d6a255c57c81010c72191c417824f0c521a3434384e10caa)) (q (ReplayFast.packedGroup 6 0x32ec2298565162a11cc00b81cb11f2017c04f842f07c2027400f8d5508e21fd204fc1ed125e05ac18281d2813b04144c485910b120f845db87490ead023604e805109ba0414296844b011902762c1802f0133014426e8105010e262404c8d2f16761a4c04d8b150365026e31c8cff06a1026602884dd011b3004417405180a2021c0048099069a026c41587850aca035c24d882709420274417809f0a1a216c07e80a90942023404840a98bda0dfc34a409f8aca002424d882700aa20da04ec34d089622e407e81850c8207d412c809081370bb4028409980a2021c004858305da01a602e856500d10146043800901360024043809d00a2026204ec2310aca0c9a04dc231004e1fd204cc231004e1fda045c3130311021e00b81cb02e6022c04c882901e2044402880048087097c21d86c1119623bc32c8bb7164e19d40628862800b005c0e587f910aa05cc004883f01aa272449f885908a602040028323053a010c169825508e20e4c0438aa48133005c0e582ed105102560878bc28123232c3608bb7164e0d2c431408d8b6e13b2045c017039613f46008828810f0de41bd8aef06221a8a03fc1051a8a2e9c1338cbf0c8218ec4668a7f06f21624465405f801217a432d88c103bd00e608281ef04f604bc5db88ca805b01240268d6b0f09005e00b802d055a0074078866d105200e400b82670a562a4a01cc55909ca218442c862f13f613942ac846d002e0ab41788aff015900b60168009010d00ce01c8890805b005c133802d006a1bd4079808a805b0bb400b402b84ce03cc37a4017802e00ac00e87f88057005c004805d0aca14ac11586a4802f017c0178017005a159c00e88290a5600cc00e852b0ace00aa019c37710b21e3442a883f07ee086402d88fd10c22c9429d85b70a7e1a5454984970bee11ea016c017001208c4013c56503d5005e00e8033105200cc29584dd0012300401382f900fe00b400480170641022e00482f9012100ce0048087005e137404583bf180200d410f8377171602445a7808d00650246064835301f500ce26d81e701920024079839304be08440198565079d023666d842918762114231884c8117002402e8565043e14ac0f386a506ee27fc5c5840f108e0e42043c05d0aca14ac034cbad0d4900ce08e81250f21002e1fa8009006605cc40283570d6a00042c1803b001600542b98069114a3384476884b03da0c9a034c1990a99002e0b986b500120d5c2c1827500ba072c1ad83d70caa13842e98bbf03da002c425403b863a00ea019c1cb00661fd41fa806910520216004805d04ea0d5c00085830bd206845d0823d15a501a6004892b07ea01a4414800900ba09d41ab86b50002160c2f487850f7620bc1ad83d70caa13844fc860b1832174c23281ed041207dc396800b0d9a0a3c4134069905200ee02e8275007500ce1fa81cb00661fe404283f50d6a00243db806900e102163fc80090d6a126c3fb80510ff2002435a807080670fd40e58009006602144e780870116002427e833b04ea000c08582c6810f273c22583f50012056c21180870c72023401f8454811b035400182f9193a276a042c0330012072c49583f500fa021402280690117054422a80030119021600483f509fa09d40018069048d01f6004807d007e211435a800106d20204314814e80fb002442c80d504ea000c2d8814506b500ce00481cb12560fd41cc837503ce0454019844b139e134c0ec8bc504aa097c043863900fa02140a8873d056a0b5c02281350d8a2f02043c00910ae00a2042c9cf001201f4001815680fb273c001830f040901e61c588468067072c03c873d0066000403e403386ea04541cc81e719c217a403e80450216269c18b8b2904be00ca03ec39903ce0dd400484fd063209d4001841f040901e667081cb00f20004069407986ea04541cc81e7001217a40288a65177e0fdc5c58be100b62d74146809a80e308ac1288b3e80df0b94048406d978a00242688317126a09c4465403b86ae1ad41ec815706d207ac11689250075009e013883e80a71b7c36686c10e0e0a4c6b440278cfe0864430401f8dfa1184339401b88e21312004c01d0036002400f882900a6009c3fa8263157a11e2013c01d0012007c414805310561e1400d864300da20d42958027104e00fc10f82e902022d3c037883713f60a8433586550cee19d43548345122501be00d85591b1a0afc15087c91366049a013c009003e007441480530f0a20ac0368835004e137410c867f106d009e3c2882b00a601b4013883480db1594239801b0cda190c2258bf10b0632ec45c80f305d200d407d81bb0472178c2d581e30d5a02cc536405390561e14239801b0c8613ac62482e707e20c3433d86750fea0cb432c806d106a01bc413803f16ba01c425380530892136423d812b0a722522038cae5109e1ab42e88c9b07c207b4174842a80df006c27586430cea196418682e7189220ac3c28ce1106e01bc3dd813512921b7c366847b08fe11242278ae5109e2fec2e885cd07ce15e40b181610d2a03a45e6406f8f0a20ac03688350036190c62484eb07e21fd433a82e708e6045c0908c9b00a62d74625406d803613ac32186750cb20fc417389d5018603942258d2f04ba09bc39c88cb09021b5c07c806c804f159c11884730aca14ac0bc401f803609b455e809e8013) (ReplayFast.packedGroup 6 0xa240084019800a146c014800b0396002422a80190f62117402383568033001428d80290016072c22a8ce1001200645a2883d06ae011c042825a8033001428d8029001633845ea8bbf07ee016c5f4879b0362006431a8bc0805300a428d815b005e1cf4415402f807200bc01480050066012c02780a30efa37944df8c3b0c5a047c3cb4033800a00e45ae80c3073200a40198317009a018c278820902e217440b288ef0bea16c4377804280c700145ae8b4f018600bc28d81cb0012231c593884e809b001418b8b5d169e030c01c839900522cac410893510122b14376820902e217440b285f30b62010e5f08142806700cc01787f5000a002401c8b5d0052042407c80430e0608fc5bd8aa50a1a047c41b862d105d010e01480f902120014061804280732e2c0288033000a2d740178029104e1fd46708bbf14ca20dc32a865b027d00ce014800502160c5c06180390302029465d85f7169e2d745f081f2805f00bc026878500650136017882a8067001401482b3018635145a78b5d00660104410804d04b2223428880f9070a0d1c42183171011010638286df00ca0d2c5304033800a2d7406180291a8a299402d81310502001445786c711de0d1a014c0410f76010428d81cb105200a40198041007e1fd2014c0330026010428d81cb105200cc0148063009e01246f28a9d044a1e5a031c00516ba2d3c04a858d016a2e8407e80c30dbe01361578820806700cc28d81cb00c6012c02683a70845018e01980050052163405a8ba10a36072c00480c3169e2d7446386df164e21e43208748806700cc028c04b009a0e9c3c44033800a00a42c68ba10186025402080b501fa209c670803303aa244447a4041800a00a42c680b5174203f428d81cb00ea044418b880b006a01041cc8423169e07ca020c029006a00142c68111101614b422285270d1e0c5c4d789cf00ea02d45d080fd03ce312c0f986ab062a0ff43de80ab108900d605f80048053010428d81cb105201043dd80410f0a20ac00280090052088c5ae8b4f02a2030c01a404180520e64002851b039600240178423008221543fc84fd01aa03b442c8c2d0205010601480130012054401483990a36072c0178423000a088c01f87fb01862d3c5ae8035814e10ac0bd8359066a09f4552861c805f099c439815900a100a628d81cb005e20a401a8005005e209c5a78b5d17162efc47e83f715de19642d78045000a33843c28041158a0014004844b0052033423d4041800a338428d81cb031a1fd441b8041105d00d60178827000a2d3c28d81cb001233841be8a65177e23f41fb805b050219642d781b117820ee416f83d50e1e1c72019c03304b22084376403385020dfc0a0402f800a19b428d81cb005e079c01988550ff213f40318ce106ea045443080d910b2063404084710ac611ac18387a68067001401781e700120be45a78b5d1716030c019806904aa097c01a87bd0fee088c1b083e115de2edc356808b1ac201b2034c1e71716014637a8033800a030c07f81130066010e5958a6902ba0fb201ac271000a2ca418b898900862f142fb81b480670e241c580ff000a030c21d811911de17ac1228bd6805f001413381c303ce21cc59580c3004e0fb422881db16b2232a013c37b01fe0e4a00fc0b9130d005e004832d06b206ac5d24005803e005c00281730012159423e8242803300245328bbf07de2f02002c01f004e07c400c8005002e072c23e800905f220a41338377072603cc18f80fa804f006400b81cb000a13f45a288288033007c002806904ce00d400481510aca11f41a882fd06ee0e4c07980fb03760bdc00c819b03c202c2002c009003e009c00b81cb05f211f407888290ff21e3442a802f107e00cc26e81f100e6001428680f301fe044c43d8377169e06ec07d85eb0bda2b040c5809311c60ef2019c027002e072c017803301e100e61bb88cc8067005c0e580271052042c00f88550f1a0ddc5a78b53022a269c46680a104be32ec5b18bd8805f005c0e5802701e220a43c68855005e016c01980170396009c07883f7176e2c9447e8b4f10521e3442a801f001200e45f8845104ae2dec26887528073005c0e5802701e20fdc5db88fd10520dd43c68855003e00242ba859308a212bc03c8cba806718ec320800900b60fdc5a788fd164a095c5bd850b09a217d44ac402f802e072c013882906ea04543c688550216233465d802f08a20a140464027803e0024013856500e1009e00f80350012009a017c10b014a0dd40eb401f802e007c01782ed106900be0438009002e007c402831300ba159410f8835034e212c66582fa803f014426e8105003e00bc01980d704ce2852019c05109ba007c082802f0a5a11441428d4313122c546a28087001201fc02e85650066020c413403383f62c5404888f9179218ec55a402f80a213740178c0101ad00be2c1802f08e616442c4805109ba041400f898903f62c546a2808700fe026c55a8039189619d433b84f3066e06e2017c01f00a2137404c80d7180a00ca00fc02f0012021c02884dd00ba007c04f8c01104d007e00f805109ba0414296845305760a144c48087162a0234034c2c3001201a2046cd43008629fa00fc02f011a014426e8087001201742c18087003e027404fc21f18021fd204ec009010e103c1a8401f820a021c2c183510c72))) (q (q (ReplayFast.packedGroup 6 0x1744138135001e004466d83f480231ad40e6400f800a209c6708837000e07fc6598001033e0fd441784eb117a003c33a8c4b0cb200ba007c00519c218ec00c80671791001e006800702e6001400482f909b2007413587a2800f001c005c43f087a21ec4154007802200340028009001e1e84003800b056622ac037835680170044003800d001e005c0ad800b00de0222005c217044e1cd448c80b6800f003400787a1000a005c1cc84090012002c41a8b5d169e008c2f48aa50cb630b443d83e303be23bc3838519000e0a42011c00b001a003c00b8805000a2d743d08025002e003c00688050542002c0088005169e2d7400487a10812009c46388790932008a012c6410047007c3bb400f8022001400484d906ae003c0168023056620f401b8377123a32ac1c940238012005c26c835700220014007802d07322d740118ab5004a2d3c1a380410da223c439982690d8232fc01585b1114e14542a1402b800a11a441b8ab1033e20ba012c02b1079008e004801709b20d5c008800f005a0e6420480230c7619040028b4f16ba002402087110e3e1d241f18d3d0ce215dc2bc8b5516f6009436082df07aa0e141dd4023800a00343d8883d006e0bcc1bb8cbf094e136c1c9819d1959003e008800500121024006800b169e2d7400785e90cb627e459881a107c6077c320863b17e62b943a8820913bd003e0028009002e003c29c893117ea0f8432a80230eee08aa011c017001213641ab8777167e0bbc04b8457054613342978125023a122430d875c801f0024011800f045500be63b8018801f002401182fd0c72005c008800516ba002c5a784090542009c4a4800f00921e940cf89810f2d003e004800f03bd009e05c820918ee1cd40474023802e00240a8802706261ddc20080230e69009e004815109b20d5c00b8b3f100e025c4c5862f004e05ec1978152804f0c940638302803f00141f087350f36007a007c655001d005e008800d000a005c01387a1109600a465f8267132604ec09488031a62230c3988755095e0e743cd85948053003441a4027802e13640138029005700ac6268c7c8053004400b800500a22d740138009081200a45a783470dbe1c7c1ea8827000a2d7447e83f706fa016c2d78131024500a600484d906ae20f2013c00909b20d5c0088005002e003401386410c7601442268029005632fc1bb82a309b6211441688fc805318ec3208005001a209c47e8bbf0b5e1d440d74027800a005c00481510812208c17988fd17d22efc5ea84a70b5e21ba00bc011000a1024006800b002e1e844258135106a0dd426d802700be09e453283a50421009e008800d106a00141ba84db0f42190431d88fd00b604c4416401780220014005800908121364013801703ce00a41bb8b4f16ba136c0ef865b0cb200bc12f82110066082436f88c70d8221e40c985170b0100ce00289df006900be54a8cab0c0100a6008800503ce00a200bc027002200140058785002e00a65a78b5d0c8218ec69e840d109d009e0088005001610240048027002e079c0718377169e2d7426d81df0cb61964019825f005e00d42758c33076619ec2d88028806b0014006884501d616c426f88a9052d00ce00284db001a2a5425785fd0c0203dc41685ed18661c8a017c27104be0014004813504f2060c02981df01ee13c436085d10e0a1a9c4f340178022002c2048785000a00245ae8b4f03be196432d882719c223f42d585af002e21e4014c3810031009e00880050016003425a863b0ea216bc2bb83e30f3634cc33783b3041207dc01381e706ee1b3426d86950bda17d43a6402787ee209a005c0050012002c1fa84d906ad009665f800d000a2d741bb8b7b10f6136c36080410339008e049830280371e1400285ab0b62171c00d80170e5601ac4dd8d2d0d81006e00285ab0b621714234836b002f20dc38b882e8027003437587230bf50046008802300260e640048151001a088c0d1801b106a22ac0b38aef07c2005c2154023808a0044002800d0036212c41a80bd19b6002a008c00902a210240068005002200040098223007e006c41a88050f4222ac1338b5d169e005c595842b07c2100439a840312621ab405c88a515ca083c06784af0381004600880450037136400481510446048407d884902420092008c001000a00240a8800d0f96212c455822319c2229441a837500222014189836107c22edc3cd896104fa006c444801900b205fc4db82ca80330014275847f142e11a4224896a802300344258005000222ac4888ce1114a1e841338a6b13262cac02a888909d60744011815f02de0ecc0e380c1017628c2006c0050a36072c014800b001a004401a88288023002428d81cb001a0be4014807b04ea20a40018204801b00a4004800d11022e842c18356801b001428d80290016002400883990032163407e8095006a20f402e800d0d6a0b3c3dd808503fe041402b85cf02ca16d42104019805200240a880190f6204f40064019801205440088399000a146c014800b003235145a2883d001a0d5c0428b5d0bd2092c2c18be10d9e1b0416487330b6220c42328d310c1a0a1c36f40198032068c0094019800a146c014800b039620f401b81c306ee009c1c983d114d20714292884302b90046002851b0052002c00c80350012146c014883d000a002c1ab8047104e) (ReplayFast.packedGroup 4 0x1c006853919460054176847301bd00060078013002200fc1cc815b000a001c1768423000200641fa88070b6224c41fc83fb0fca006a008c009000a0174008883d003e008461688368043206c651401f80120174008883d000e1e140028019106e007c3f2882e803f00145ae839902b6001c2398785107a20dc5a785b10037361c00285b115da1b342a38c3f0a81006601f855d0f1605340578787183d004e00980190f1a005c41f40198026001c1768013001e001400480190fee0c4c01d83f500362a9461d827d08c200841b8824102f9006e00280090f12001c00d88450fca213408b837701e6280200dc569011600c408d83708033004c0f3801786ea001c004810c8027003c002882719c201dc41b400f801e001c068800f04a6001a007c00d106a20a43dd800f000a001c0ff806119662e14004805d002220f445e82b3002e2ad40098c330036277a009c005000e07fc5c2882f002603d40998165007a20da00bc005000e07fc5c282b3089a20bc00b85b117ea19bc2e8401781ce0012007c0050012003c3dd800703fe2e1402e87f500220fd445e8b5d003e0882007c00d106a20a4022800f000a001c0ff8cb3170a002402e88270022338409a883d106e2444159819f105e11340af84eb0cb219d2007c7bb000a001c0ff8b850012)) (q (ReplayFast.packedGroup 2 0x3400080290f42005a000c00f000a001c004801307320004414800305da1fe406a8c41185a219c495807c80070004007801310521e341cc8005000e002417687f901aa0a8408185390b62216423686a90caa036c3f288668003004c0078005000e002401f80110002005424d82ed0006201c61683f4802b) (ReplayFast.packedGroup 0 0x740058007001a003c00081730006059c17680288007))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  intro h28 h29 h44 h50 h52 h58 h59 h60 h63 h64 h90 h92 h125 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u93 := (R u29 Z1447 29)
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
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2292840 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3988,(R u1 Z3 1),(R u1 Z3 1)⟩,Z772,Z1584,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178)⟩,⟨⟨Z187,Z4095,Z187,Z187⟩,Z919,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2902⟩,⟨Z451,Z1127,Z2055,Z3488⟩,⟨Z594,(R u57 Z1251 57),(R (R Z2299 u61 61) u173 173),Z3901⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4010,(R u1 Z36 1),(R u1 Z36 1)⟩,Z795,Z1641,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 Z305 7),Z4123,(R u7 Z305 7),(R u7 Z305 7)⟩,Z952,(R u101 Z1889 101),(R u126 (R u125 Z3194 125) 126)⟩,⟨Z479,(R u71 Z1167 71),Z2126,Z3613⟩,⟨Z659,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u126 Z2372 126),Z3921⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4036,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u1 Z817 1),(R u101 (R u65 Z1692 65) 101),(R u50 Z2765 50)⟩,⟨(R u7 Z342 7),Z999,(R u101 Z1936 101),Z3319⟩,⟨Z515,Z1196,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3689⟩,⟨Z704,(R u29 Z1501 29),(R (R Z2434 u109 109) u127 127),Z3946⟩⟩,⟨⟨⟨Z155,Z4071,Z155,Z155⟩,Z875,Z1765,(R u63 Z2817 63)⟩,⟨(R u1 Z396 1),Z1050,Z2011,Z3385⟩,⟨Z551,Z1219,Z2256,Z3810⟩,⟨(R u71 Z745 71),Z1553,Z2484,Z3967⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3992,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z776,Z1606,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨Z247,Z4105,Z247,Z247⟩,Z926,Z1861,Z2909⟩,⟨Z455,(R u7 Z1135 7),Z2060,Z3503⟩,⟨(R Z598 u92 92),Z1296,Z2336,Z3905⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4019 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,Z799,Z1652,Z2692⟩,⟨⟨(R u71 Z320 71),Z4135,(R u71 Z320 71),(R u71 Z320 71)⟩,Z964,(R u37 Z1906 37),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R Z490 u90 90),(R u71 Z1174 71),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3639⟩,⟨(R Z673 u142 142),Z1384,(R Z2377 u109 109),Z3925⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4040,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u1 Z827 1),(R u50 Z1724 50),(R Z2777 u62 62)⟩,⟨(R u71 Z362 71),Z1015,(R u101 Z1940 101),Z3323⟩,⟨Z525,Z1200,Z2201,Z3699⟩,⟨(R u7 Z714 7),(R u29 Z1506 29),Z2444,Z3950⟩⟩,⟨⟨⟨Z160,Z4079,Z160,Z160⟩,(R u50 Z880 50),Z1791,(R (R Z2856 u117 117) u127 127)⟩,⟨(R Z410 u137 137),Z1085,Z2026,Z3412⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1223,Z2264,Z3823⟩,⟨(R u71 Z751 71),(R u63 (R u29 Z1557 29) 63),(R u57 (R u50 Z2490 50) 57),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4000,(R u65 Z23 65),(R u65 Z23 65)⟩,Z780,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2626⟩,⟨⟨(R Z269 u5 5),Z4110,(R Z269 u5 5),(R Z269 u5 5)⟩,Z938,Z1867,(R u57 Z2927 57)⟩,⟨Z459,(R u7 Z1146 7),(R u57 Z2074 57),Z3519⟩,⟨(R u29 Z609 29),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2347,Z3912⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4023 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,Z803,Z1656,(R u37 Z2703 37)⟩,⟨⟨(R u71 Z330 71),Z4143,(R u71 Z330 71),(R u71 Z330 71)⟩,Z973,(R u37 Z1911 37),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩,⟨Z496,Z1184,(R Z2165 u105 105),Z3649⟩,⟨Z690,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u63 Z2388 63),Z3931⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4045,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u65 Z849 65),(R u50 Z1729 50),(R u126 Z2799 126)⟩,⟨(R u71 Z367 71),(R Z1020 u92 92),(R u37 (R u7 Z1962 7) 37),Z3328⟩,⟨Z535,Z1205,(R (R Z2219 u105 105) u123 123),Z3742⟩,⟨(R u7 Z723 7),Z1514,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3955⟩⟩,⟨⟨⟨Z164,Z4085,Z164,Z164⟩,(R u50 Z884 50),Z1817,Z2863⟩,⟨(R (R Z436 u89 89) u105 105),(R Z1098 u150 150),Z2031,Z3427⟩,⟨Z576,Z1227,(R Z2274 u124 124),Z3866⟩,⟨Z761,(R u63 Z1563 63),(R u57 Z2503 57),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4005,(R u65 Z32 65),(R u65 Z32 65)⟩,Z788,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R Z294 u69 69),Z4117,(R Z294 u69 69),(R Z294 u69 69)⟩,Z945,(R u37 Z1875 37),(R u126 (R u125 Z3187 125) 126)⟩,⟨Z467,(R u71 Z1158 71),Z2086,Z3550⟩,⟨(R (R (R Z649 u69 69) u93 93) u109 109),Z1341,(R u126 Z2367 126),Z3916⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4027 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,Z808,(R u37 (R u1 Z1666 1) 37),Z2753⟩,⟨Z334,(R (R (R Z994 u28 28) u52 52) u148 148),(R u101 Z1932 101),Z3310⟩,⟨Z503,Z1191,Z2170,Z3665⟩,⟨Z700,(R (R (R u29 Z1470 29) u61 61) u157 157),(R u63 Z2398 63),Z3941⟩⟩,⟨⟨⟨Z141,Z4067,Z141,Z141⟩,(R u50 Z868 50),Z1751,(R u63 Z2808 63)⟩,⟨Z386,(R u29 Z1025 29),(R u101 (R u71 Z1988 71) 101),Z3359⟩,⟨Z545,Z1212,Z2250,Z3754⟩,⟨(R u71 Z736 71),(R u126 Z1541 126),Z2479,(R Z3962 u90 90)⟩⟩,⟨⟨⟨Z183,Z4089,Z183,Z183⟩,(R (R Z914 u90 90) u114 114),Z1831,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z444,Z1119,Z2049,Z3446⟩,⟨Z583,(R u57 Z1244 57),(R u37 Z2285 37),Z3897⟩,⟨Z768,(R u63 (R u29 Z1568 29) 63),(R u50 Z2560 50),Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3989,(R u1 Z5 1),(R u1 Z5 1)⟩,Z773,Z1585,Z2594⟩,⟨⟨Z188,Z4096,Z188,Z188⟩,Z921,Z1848,Z2903⟩,⟨Z452,Z1128,Z2056,Z3495⟩,⟨(R Z595 u92 92),(R u57 (R u29 Z1253 29) 57),Z2329,Z3902⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4012,(R u1 Z37 1),(R u1 Z37 1)⟩,Z796,Z1642,Z2679⟩,⟨⟨(R u7 Z311 7),Z4125,(R u7 Z311 7),(R u7 Z311 7)⟩,Z954,(R u101 Z1890 101),(R u126 Z3198 126)⟩,⟨Z481,(R u71 Z1169 71),Z2135,Z3632⟩,⟨Z664,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2373,Z3922⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4037,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u1 Z819 1),(R u101 (R u65 Z1698 65) 101),(R u50 Z2766 50)⟩,⟨(R u7 Z343 7),Z1000,(R u101 Z1937 101),Z3320⟩,⟨Z519,Z1197,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3690⟩,⟨(R u7 Z707 7),(R u29 Z1502 29),Z2435,Z3947⟩⟩,⟨⟨⟨Z156,Z4072,Z156,Z156⟩,(R u50 Z877 50),Z1773,(R u63 Z2824 63)⟩,⟨(R u1 Z398 1),(R (R (R Z1075 u69 69) u93 93) u117 117),Z2022,Z3386⟩,⟨Z557,Z1220,Z2258,Z3816⟩,⟨(R u71 Z746 71),(R u29 Z1554 29),Z2485,Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3994,(R u65 Z19 65),(R u65 Z19 65)⟩,Z777,Z1609,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨Z261,Z4106,Z261,Z261⟩,Z928,Z1864,Z2910⟩,⟨Z456,(R u7 Z1137 7),Z2061,Z3505⟩,⟨Z599,Z1305,Z2340,Z3906⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4020 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,Z800,(R Z1653 u92 92),(R (R Z2694 u114 114) u124 124)⟩,⟨⟨(R u71 Z321 71),Z4136,(R u71 Z321 71),(R u71 Z321 71)⟩,Z969,(R u37 Z1907 37),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R Z491 u90 90),(R u71 Z1175 71),(R (R Z2142 u58 58) u170 170),Z3644⟩,⟨(R Z678 u142 142),(R (R Z1388 u89 89) u92 92),Z2382,Z3926⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4041,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z833 u145 145),(R u50 Z1726 50),(R u126 Z2793 126)⟩,⟨(R u71 Z364 71),(R Z1017 u92 92),(R u101 Z1941 101),Z3324⟩,⟨Z526,Z1201,Z2205,Z3701⟩,⟨(R u7 Z716 7),(R u29 Z1508 29),Z2450,Z3951⟩⟩,⟨⟨⟨Z161,Z4080,Z161,Z161⟩,Z881,Z1799,(R (R Z2858 u117 117) u127 127)⟩,⟨(R u65 Z415 65),Z1087,Z2028,Z3417⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1224,Z2267,Z3824⟩,⟨Z754,Z1558,(R u57 (R u50 Z2493 50) 57),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4002,(R u65 Z25 65),(R u65 Z25 65)⟩,Z782,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2627⟩,⟨⟨Z287,Z4114,Z287,Z287⟩,Z940,Z1868,(R u57 Z2928 57)⟩,⟨Z460,(R u7 Z1148 7),(R u57 Z2076 57),Z3524⟩,⟨(R u29 Z618 29),(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2353 u62 62),Z3913⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4024 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,Z804,(R Z1657 u92 92),(R u37 Z2712 37)⟩,⟨⟨(R u71 Z331 71),Z4148,(R u71 Z331 71),(R u71 Z331 71)⟩,Z976,(R u37 Z1912 37),(R u126 Z3304 126)⟩,⟨Z497,Z1186,(R (R Z2166 u105 105) u122 122),Z3651⟩,⟨Z695,(R (R Z1392 u92 92) u123 123),Z2389,Z3932⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4046,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z859 u89 89) u113 113),(R u50 Z1732 50),(R (R Z2802 u114 114) u117 117)⟩,⟨(R u71 Z368 71),(R Z1021 u92 92),(R u37 (R u7 Z1971 7) 37),Z3351⟩,⟨Z538,Z1207,(R (R Z2220 u105 105) u123 123),Z3746⟩,⟨(R u7 Z725 7),Z1517,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3956⟩⟩,⟨⟨⟨Z179,Z4086,Z179,Z179⟩,Z885,Z1818,Z2869⟩,⟨Z440,(R Z1099 u150 150),Z2033,Z3430⟩,⟨Z577,Z1228,(R Z2275 u124 124),Z3868⟩,⟨Z762,(R u29 Z1564 29),(R u50 Z2547 50),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4007,(R u65 Z33 65),(R u65 Z33 65)⟩,Z790,Z1634,(R Z2643 u113 113)⟩,⟨⟨(R Z295 u69 69),Z4118,(R Z295 u69 69),(R Z295 u69 69)⟩,Z947,(R u37 Z1883 37),(R u126 (R u125 Z3188 125) 126)⟩,⟨Z470,(R u71 Z1161 71),Z2117,Z3551⟩,⟨(R (R (R Z651 u69 69) u93 93) u109 109),Z1355,Z2368,Z3918⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4029 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,Z809,(R u37 (R u1 Z1672 1) 37),(R u50 Z2754 50)⟩,⟨(R u7 Z339 7),(R (R (R Z995 u28 28) u52 52) u148 148),(R u101 Z1933 101),(R (R Z3315 u124 124) u127 127)⟩,⟨Z509,Z1193,Z2183,Z3666⟩,⟨Z701,(R (R (R u29 Z1472 29) u61 61) u157 157),(R u63 Z2401 63),(R Z3942 u90 90)⟩⟩,⟨⟨⟨Z152,Z4068,Z152,Z152⟩,Z869,Z1753,(R u63 Z2811 63)⟩,⟨Z387,(R u29 Z1028 29),(R u101 (R u71 Z1997 71) 101),Z3380⟩,⟨Z546,Z1213,Z2251,Z3755⟩,⟨(R u71 Z739 71),(R u126 Z1542 126),Z2480,Z3963⟩⟩,⟨⟨⟨Z184,Z4090,Z184,Z184⟩,(R (R Z915 u90 90) u114 114),(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z446,Z1123,Z2051,Z3469⟩,⟨Z587,(R u57 Z1245 57),(R u37 Z2287 37),Z3898⟩,⟨Z769,(R u63 (R u29 Z1569 29) 63),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3990,(R u1 Z6 1),(R u1 Z6 1)⟩,Z774,(R (R Z1603 u93 93) u127 127),Z2606⟩,⟨⟨Z189,Z4103,Z189,Z189⟩,Z922,Z1852,Z2906⟩,⟨Z453,Z1129,Z2057,Z3500⟩,⟨(R Z596 u92 92),(R u57 (R u29 Z1254 29) 57),Z2330,(R Z3903 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4013,(R u1 Z38 1),(R u1 Z38 1)⟩,Z797,Z1646,Z2680⟩,⟨⟨(R u7 Z314 7),Z4132,(R u7 Z314 7),(R u7 Z314 7)⟩,Z958,(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),(R u126 (R Z3210 u122 122) 126)⟩,⟨Z484,(R u71 Z1171 71),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3633⟩,⟨Z665,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u126 Z2374 126),Z3923⟩⟩,⟨⟨⟨Z87,Z4038,Z87,Z87⟩,(R u1 Z821 1),Z1712,Z2769⟩,⟨(R u7 Z344 7),Z1002,(R u101 Z1938 101),Z3321⟩,⟨Z522,Z1198,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3691⟩,⟨(R u7 Z710 7),(R u29 Z1503 29),Z2437,Z3948⟩⟩,⟨⟨⟨Z158,Z4074,Z158,Z158⟩,Z878,Z1787,Z2829⟩,⟨(R u1 Z401 1),Z1076,Z2023,Z3388⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1221,Z2260,Z3820⟩,⟨(R u71 Z748 71),(R u29 Z1555 29),Z2486,Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3995,(R u65 Z21 65),(R u65 Z21 65)⟩,Z778,Z1614,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z264,Z4107,Z264,Z264⟩,Z932,Z1865,Z2911⟩,⟨Z457,(R u7 Z1139 7),(R u57 Z2067 57),Z3506⟩,⟨(R u29 Z602 29),(R (R Z1309 u28 28) u154 154),Z2342,Z3909⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4021 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,Z801,(R Z1654 u92 92),(R (R Z2697 u114 114) u124 124)⟩,⟨⟨(R u71 Z327 71),Z4140,(R u71 Z327 71),(R u71 Z327 71)⟩,Z970,(R u37 Z1908 37),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨Z493,Z1182,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3645⟩,⟨Z687,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2383,Z3929⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4042,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u65 Z840 65),Z1727,(R u126 Z2794 126)⟩,⟨(R u71 Z365 71),(R Z1018 u92 92),Z1957,Z3325⟩,⟨Z529,Z1202,(R (R Z2217 u105 105) u123 123),Z3703⟩,⟨(R u7 Z720 7),Z1511,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3952⟩⟩,⟨⟨⟨Z162,Z4082,Z162,Z162⟩,(R u50 Z882 50),Z1813,Z2859⟩,⟨(R u65 Z418 65),Z1089,Z2029,Z3424⟩,⟨Z573,Z1225,(R Z2270 u124 124),Z3825⟩,⟨Z758,(R u63 Z1560 63),(R u57 (R u50 Z2497 50) 57),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4003,(R u65 Z26 65),(R u65 Z26 65)⟩,Z785,(R (R Z1630 u64 64) u160 160),Z2639⟩,⟨⟨Z290,Z4115,Z290,Z290⟩,Z943,Z1869,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z461,(R u7 Z1149 7),(R u57 Z2080 57),Z3545⟩,⟨(R Z621 u5 5),(R (R Z1313 u58 58) u154 154),(R Z2354 u62 62),Z3914⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4025 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,Z805,(R Z1658 u92 92),(R u37 Z2716 37)⟩,⟨⟨(R u71 Z332 71),Z4149,(R u71 Z332 71),(R u71 Z332 71)⟩,Z982,(R u37 Z1913 37),(R u126 Z3305 126)⟩,⟨Z499,Z1187,(R (R Z2167 u105 105) u122 122),Z3661⟩,⟨Z697,(R (R Z1393 u89 89) u123 123),(R u63 Z2392 63),Z3939⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4065,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z864,Z1734,Z2806⟩,⟨(R u71 Z369 71),(R Z1022 u92 92),(R u37 (R u7 Z1973 7) 37),Z3352⟩,⟨Z540,Z1209,(R Z2221 u123 123),Z3749⟩,⟨(R Z728 u143 143),(R Z1526 u62 62),Z2467,Z3960⟩⟩,⟨⟨⟨Z181,Z4087,Z181,Z181⟩,Z891,Z1819,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z441,(R Z1102 u150 150),Z2034,Z3443⟩,⟨Z579,(R u57 Z1239 57),(R u37 Z2278 37),Z3895⟩,⟨Z764,(R u29 Z1565 29),(R u50 Z2548 50),(R Z3981 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4008,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z791,Z1635,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z298 u69 69),Z4119,(R Z298 u69 69),(R Z298 u69 69)⟩,Z948,(R u37 Z1885 37),(R u126 (R u125 Z3192 125) 126)⟩,⟨Z473,(R u71 Z1163 71),Z2122,Z3598⟩,⟨Z652,Z1358,(R u126 Z2369 126),Z3919⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4030 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,Z811,(R u37 (R u1 Z1677 1) 37),Z2757⟩,⟨(R u7 Z340 7),(R (R (R Z996 u28 28) u52 52) u148 148),(R u101 Z1934 101),Z3317⟩,⟨Z512,Z1194,Z2185,Z3668⟩,⟨Z702,(R (R (R u29 Z1473 29) u61 61) u157 157),Z2404,Z3943⟩⟩,⟨⟨⟨Z153,Z4069,Z153,Z153⟩,(R u50 Z871 50),(R Z1761 u114 114),Z2813⟩,⟨(R u1 Z389 1),(R u29 Z1032 29),(R u101 (R u71 Z1999 71) 101),Z3382⟩,⟨Z547,Z1215,Z2253,Z3756⟩,⟨(R u71 Z740 71),(R u126 Z1546 126),Z2482,Z3965⟩⟩,⟨⟨⟨Z185,Z4093,Z185,Z185⟩,Z917,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2895⟩,⟨Z447,Z1124,Z2053,Z3471⟩,⟨Z590,(R u57 (R u29 Z1248 29) 57),(R u37 Z2291 37),Z3899⟩,⟨Z770,(R u63 Z1571 63),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3991,(R u1 Z15 1),(R u1 Z15 1)⟩,Z775,(R (R Z1605 u93 93) u127 127),Z2613⟩,⟨⟨Z190,Z4104,Z190,Z190⟩,Z924,Z1859,Z2907⟩,⟨Z454,(R u7 Z1132 7),Z2059,Z3501⟩,⟨(R Z597 u92 92),Z1293,Z2333,(R Z3904 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4017 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,Z798,Z1647,Z2683⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4133,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z961,Z1905,(R u63 Z3231 63)⟩,⟨(R Z487 u90 90),(R u71 Z1172 71),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3635⟩,⟨Z668,(R (R Z1367 u59 59) u155 155),(R u126 Z2375 126),Z3924⟩⟩,⟨⟨⟨Z88,Z4039,Z88,Z88⟩,(R u1 Z823 1),Z1723,(R u50 Z2772 50)⟩,⟨(R Z360 u136 136),Z1009,(R u101 Z1939 101),Z3322⟩,⟨Z523,Z1199,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3696⟩,⟨(R u7 Z713 7),(R u29 Z1505 29),Z2439,Z3949⟩⟩,⟨⟨⟨Z159,Z4075,Z159,Z159⟩,(R u50 Z879 50),Z1788,Z2839⟩,⟨(R u1 Z402 1),Z1077,Z2025,Z3390⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1222,Z2262,Z3821⟩,⟨(R u71 Z749 71),(R u29 Z1556 29),Z2487,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3999 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,Z779,(R (R Z1627 u28 28) u160 160),(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z267,Z4109,Z267,Z267⟩,Z935,Z1866,(R u57 Z2926 57)⟩,⟨Z458,(R u7 Z1145 7),(R u57 Z2070 57),Z3517⟩,⟨(R u29 Z605 29),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2344,Z3910⟩⟩,⟨⟨⟨(R Z61 u130 130),(R Z4022 u90 90),(R Z61 u130 130),(R Z61 u130 130)⟩,Z802,(R Z1655 u92 92),(R (R Z2699 u114 114) u124 124)⟩,⟨⟨(R u71 Z328 71),Z4142,(R u71 Z328 71),(R u71 Z328 71)⟩,Z971,(R u37 Z1910 37),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨Z494,Z1183,(R (R Z2164 u105 105) u122 122),Z3647⟩,⟨Z688,(R (R (R Z1390 u89 89) u92 92) u123 123),(R u63 Z2385 63),Z3930⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4043,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u65 Z843 65),(R u50 Z1728 50),Z2795⟩,⟨(R u71 Z366 71),Z1019,Z1958,Z3327⟩,⟨Z531,Z1203,(R Z2218 u105 105),Z3706⟩,⟨(R u7 Z722 7),Z1512,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3953⟩⟩,⟨⟨⟨Z163,Z4084,Z163,Z163⟩,(R u50 Z883 50),Z1814,Z2862⟩,⟨(R u65 Z424 65),Z1091,Z2030,Z3425⟩,⟨Z574,Z1226,(R Z2272 u124 124),Z3854⟩,⟨Z759,(R u63 Z1562 63),(R u57 Z2499 57),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4004,(R u65 Z31 65),(R u65 Z31 65)⟩,Z787,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z293,Z4116,Z293,Z293⟩,Z944,Z1870,(R u126 (R u125 Z3186 125) 126)⟩,⟨Z462,(R Z1151 u151 151),(R u57 Z2083 57),Z3548⟩,⟨Z626,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2366,Z3915⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4026 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,Z806,Z1659,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4158,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R (R Z992 u28 28) u52 52) u148 148),(R Z1931 u166 166),(R u126 Z3306 126)⟩,⟨Z500,Z1189,(R (R Z2168 u105 105) u122 122),Z3663⟩,⟨Z699,(R (R (R u29 Z1469 29) u61 61) u157 157),(R u63 Z2394 63),Z3940⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4066,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z866,Z1749,Z2807⟩,⟨(R u71 Z370 71),Z1023,(R u37 (R u7 Z1974 7) 37),Z3353⟩,⟨Z541,Z1210,(R (R Z2222 u105 105) u123 123),Z3752⟩,⟨(R u71 Z733 71),Z1540,Z2478,Z3961⟩⟩,⟨⟨⟨Z182,Z4088,Z182,Z182⟩,Z902,Z1822,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z443,Z1118,Z2035,Z3445⟩,⟨Z581,(R u57 (R u29 Z1242 29) 57),(R u37 Z2281 37),Z3896⟩,⟨Z765,(R u63 (R u29 Z1566 29) 63),(R u50 Z2551 50),Z3982⟩⟩⟩,⟨⟨⟨⟨Z35,Z4009,Z35,Z35⟩,Z794,Z1636,(R Z2645 u123 123)⟩,⟨⟨(R u7 Z304 7),Z4122,(R u7 Z304 7),(R u7 Z304 7)⟩,Z950,(R u37 (R Z1888 u5 5) 37),(R u126 (R u125 Z3193 125) 126)⟩,⟨Z477,(R u71 Z1165 71),Z2124,Z3599⟩,⟨Z653,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u126 Z2371 126),Z3920⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4035,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u1 Z814 1),(R u37 (R u1 Z1678 1) 37),(R u50 Z2760 50)⟩,⟨(R u7 Z341 7),Z997,(R u101 Z1935 101),Z3318⟩,⟨Z514,Z1195,Z2188,Z3670⟩,⟨Z703,Z1500,(R (R Z2432 u109 109) u127 127),Z3945⟩⟩,⟨⟨⟨Z154,Z4070,Z154,Z154⟩,(R u50 Z873 50),(R Z1763 u114 114),(R u63 Z2815 63)⟩,⟨(R u1 Z392 1),(R Z1046 u5 5),(R u101 (R u71 Z2000 71) 101),Z3384⟩,⟨Z548,Z1217,Z2254,Z3757⟩,⟨(R u71 Z742 71),(R (R Z1547 u90 90) u93 93),Z2483,Z3966⟩⟩,⟨⟨⟨Z186,Z4094,Z186,Z186⟩,Z918,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2896⟩,⟨Z450,Z1126,Z2054,Z3472⟩,⟨(R Z593 u92 92),(R u57 Z1250 57),(R u37 Z2294 37),Z3900⟩,⟨Z771,(R u63 Z1572 63),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z3987⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2292840 ok2292840)
