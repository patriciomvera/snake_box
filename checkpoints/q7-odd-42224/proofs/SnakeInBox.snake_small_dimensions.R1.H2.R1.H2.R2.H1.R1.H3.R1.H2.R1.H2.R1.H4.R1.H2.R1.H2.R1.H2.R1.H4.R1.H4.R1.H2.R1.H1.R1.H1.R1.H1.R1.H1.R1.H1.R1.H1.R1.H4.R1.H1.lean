import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s1724098 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3408153) (lf 155653) (lf 155653)) (node (lf 123705863954589) (lf 15302311990) (lf 123705863954589) (lf 123705863954589)) (lf 69823216705583) (lf 69825498701915)) (node (node (lf 9887797121271134789636) (lf 3457353) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 26940786647049) (lf 126458870415456) (lf 26940786647049) (lf 26940786647049)) (lf 125907840311429) (lf 1071984270166769830)) (node (node (lf 46730922074117) (lf 3539325) (lf 46730922074117) (lf 46730922074117)) (lf 91277957943850287122169894) (lf 663631) (lf 140203773452463)) (node (node (lf 120409073868947) (lf 13087506460) (lf 120409073868947) (lf 120409073868947)) (lf 11437512780695877238806) (lf 1777877) (lf 1711436586065690716))) (node (node (node (lf 1089541) (lf 3375401) (lf 1089541) (lf 1089541)) (node (lf 87650737709102135901454371) (lf 12885450816) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 105015911309487) (lf 53332690018337)) (node (node (lf 1433735) (lf 3391829) (lf 1433735) (lf 1433735)) (lf 1400875) (lf 99135164195684672269221896) (lf 1908905)) (node (node (lf 954848893111279748) (lf 1105972) (lf 954848893111279748) (lf 954848893111279748)) (lf 26941055115281) (lf 15101206729) (lf 1007735)) (node (node (lf 8117288054694580748428) (lf 13087604776) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12416524441) (lf 6376104027) (lf 14093884496544902398014))) (node (node (node (lf 11074183301) (lf 3391797) (lf 11074183301) (lf 11074183301)) (node (lf 10773096719422698307588) (lf 15033983072) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 1441187619047604256) (lf 1013431976714698912)) (node (node (lf 10805715081) (lf 3473761) (lf 10805715081) (lf 10805715081)) (lf 1053944579064422562) (lf 12175328519692063703106) (lf 68726792478765)) (node (node (lf 48929945346069) (lf 1867911) (lf 48929945346069) (lf 48929945346069)) (lf 12953460905) (lf 51132995625029) (lf 137454121795762)) (node (node (lf 86441664369572614550798358) (lf 109962706092076) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 138001260044443) (lf 68725718605909) (lf 3260675))) (node (node (node (lf 40133852274697) (lf 3244351) (lf 40133852274697) (lf 40133852274697)) (node (lf 30239724216359) (lf 14227767375) (lf 30239724216359) (lf 30239724216359)) (lf 811075) (lf 1062977070778040484)) (node (node (lf 10134659219) (lf 3285391) (lf 10134659219) (lf 10134659219)) (lf 8707709976289488486564) (lf 6241755205) (lf 139104127590573)) (node (node (lf 7969822186296669536392) (lf 109961363914776) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12550824099) (lf 14967054547) (lf 8523833403)) (node (node (lf 53328528793625) (lf 1695796) (lf 53328528793625) (lf 53328528793625)) (lf 139100905906333) (lf 139103053766813) (lf 3195149)))) (node (node (node (node (lf 548899) (lf 3522841) (lf 548899) (lf 548899)) (node (lf 106113677893785) (lf 105565599039546) (lf 106113677893785) (lf 106113677893785)) (lf 96114251527134608856825886) (lf 15101321435)) (node (node (lf 112710479126669) (lf 3195211) (lf 112710479126669) (lf 112710479126669)) (node (lf 10920940892388331929608) (lf 16913301628) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 8412670172895966150788) (lf 15638257893)) (node (node (lf 46732801122309) (lf 3441023) (lf 46732801122309) (lf 46732801122309)) (lf 11745452199) (lf 1712335) (lf 16040960177)) (node (node (lf 18143888236565) (lf 116558702215196) (lf 18143888236565) (lf 18143888236565)) (lf 105015777091735) (lf 1777865) (lf 139104127525053))) (node (node (node (lf 4630585349) (lf 3506473) (lf 4630585349) (lf 4630585349)) (node (lf 15235063971) (lf 13893107776) (lf 15235063971) (lf 15235063971)) (lf 140200551866527) (lf 106389051217826615441096736)) (node (node (lf 1187857) (lf 3539285) (lf 1187857) (lf 1187857)) (lf 58826892337187) (lf 114912455614661) (lf 7449976939)) (node (node (lf 10256524826167014998022) (lf 12483354682) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 97318524526761) (lf 8265082710607389065360) (lf 1007699)) (node (node (lf 8117414157133615890572) (lf 116559507521576) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 11584834533905444192282) (lf 8255135771) (lf 140204578824415))) (node (node (node (lf 73735) (lf 3522869) (lf 73735) (lf 73735)) (node (lf 95119098552453) (lf 15436636262) (lf 95119098552453) (lf 95119098552453)) (lf 106115691389089) (lf 7181492323)) (node (node (lf 14027071633) (lf 3228003) (lf 14027071633) (lf 14027071633)) (lf 59926672416811) (lf 1925325) (lf 16980484331)) (node (node (lf 10330320810210796666888) (lf 16912539772) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1466419) (lf 12544200348022960848916) (lf 15638143161)) (node (node (lf 14966595743) (lf 123156845821996) (lf 14966595743) (lf 14966595743)) (lf 9224227824150619963546) (lf 53332555767837) (lf 3350935))) (node (node (node (lf 84122371432581) (lf 3375425) (lf 84122371432581) (lf 84122371432581)) (node (lf 56628540203047) (lf 1867983) (lf 56628540203047) (lf 56628540203047)) (lf 1859779) (lf 1892455)) (node (node (lf 10403111059) (lf 3391859) (lf 10403111059) (lf 10403111059)) (lf 8707709976289488437388) (lf 7315496973) (lf 1957999)) (node (node (lf 32437539397651) (lf 123155503644696) (lf 32437539397651) (lf 32437539397651)) (lf 1387137825643986964) (lf 14966907031) (lf 16980599019)) (node (node (lf 53328528777241) (lf 15435874356) (lf 53328528777241) (lf 53328528777241)) (lf 35738356244535) (lf 139103322218701) (lf 3211535)))) (node (node (node (node (lf 1335429) (lf 3326235) (lf 1335429) (lf 1335429)) (node (lf 123705863905425) (lf 12482895930) (lf 123705863905425) (lf 123705863905425)) (lf 106115691405487) (lf 17114587355)) (node (node (lf 112711552966797) (lf 3342667) (lf 112711552966797) (lf 112711552966797)) (node (lf 101716168335497) (lf 139654889193596) (lf 101716168335497) (lf 101716168335497)) (lf 15503794375) (lf 15638257865)) (node (node (lf 117108525670547) (lf 10201653272) (lf 117108525670547) (lf 117108525670547)) (lf 16040452263) (lf 1712209) (lf 15906709713)) (node (node (lf 88521223397517) (lf 138548935098396) (lf 88521223397517) (lf 88521223397517)) (lf 828762948696850582) (lf 123709622493337) (lf 1139548160517701820))) (node (node (node (lf 4630814725) (lf 3260715) (lf 4630814725) (lf 4630814725)) (node (lf 1351717) (lf 126456722931776) (lf 1351717) (lf 1351717)) (lf 9371810785588751483038) (lf 12986944727638820388896)) (node (node (lf 3288473609) (lf 3211615) (lf 3288473609) (lf 3288473609)) (lf 10994736881380318601250) (lf 119311039013061) (lf 7449960491)) (node (node (lf 12282175639) (lf 13422362631) (lf 12282175639) (lf 12282175639)) (lf 11879702697) (lf 12470404363979179180050) (lf 679987)) (node (node (lf 4228128799) (lf 138549740404776) (lf 4228128799) (lf 4228128799)) (lf 11585104749883086422042) (lf 16846135515) (lf 140204511707326))) (node (node (node (lf 1122439) (lf 3473719) (lf 1122439) (lf 1122439)) (node (lf 774711505958748292) (lf 17047249022) (lf 774711505958748292) (lf 774711505958748292)) (lf 869299194305118384) (lf 15772459235)) (node (node (lf 1543675923) (lf 3457383) (lf 1543675923) (lf 1543675923)) (lf 11068532859376786243596) (lf 1925315) (lf 139104127639725)) (node (node (lf 10330573015638421438472) (lf 92369177608216) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 3557187603) (lf 121510599237829) (lf 15571026104)) (node (node (lf 12819095703) (lf 139649520484396) (lf 12819095703) (lf 12819095703)) (lf 106115557187741) (lf 51132995575837) (lf 3482023))) (node (node (node (lf 7379454313395251101828) (lf 3506497) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005875314855) (lf 17046683727) (lf 127005875314855) (lf 127005875314855)) (lf 11953832472922519257092) (lf 108203214782563847118798886)) (node (node (lf 1220629) (lf 3187075) (lf 1220629) (lf 1220629)) (lf 4228259887) (lf 14027432077) (lf 13503516619794991923246)) (node (node (lf 10404369013426366930962) (lf 139648178307096) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1387137825643986964) (lf 122060287819926) (lf 17114816731)) (node (node (lf 35736342700049) (lf 105565330604086) (lf 35736342700049) (lf 35736342700049)) (lf 35738356211759) (lf 121510330736797) (lf 3326223)))) (node (node (node (node (lf 1335443) (lf 3522847) (lf 1335443) (lf 1335443)) (node (lf 1335331) (lf 15302344762) (lf 1335331) (lf 1335331)) (lf 106115691372703) (lf 1843297)) (node (node (lf 1302673) (lf 3342673) (lf 1302673) (lf 1302673)) (lf 8560081976655523119240) (lf 57729259986953) (lf 15638241449)) (node (node (lf 117108525670533) (lf 11275395112) (lf 117108525670533) (lf 117108525670533)) (lf 26941189365801) (lf 12396644407632502292496) (lf 1071986469257216176)) (node (node (lf 88521223348365) (lf 100066832859176) (lf 88521223348365) (lf 88521223348365)) (lf 12416639145) (lf 15101272265) (lf 69826975096895))) (node (node (node (lf 13221568645) (lf 3457327) (lf 13221568645) (lf 13221568645)) (node (lf 29140078370853) (lf 13423370312) (lf 29140078370853) (lf 29140078370853)) (lf 35738356162593) (lf 123709890961617)) (node (node (lf 82209907429036952849055752) (lf 3342687) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 129205167038635) (lf 8560262142083443753096) (lf 15906726059)) (node (node (lf 6715326495144419672198) (lf 14228185172) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106114751766673) (lf 1794259) (lf 2056371)) (node (node (lf 6375596059) (lf 102266124582956) (lf 6375596059) (lf 6375596059)) (lf 105015911211163) (lf 9224371956933029675162) (lf 3187075))) (node (node (node (lf 1122313) (lf 3391803) (lf 1122313) (lf 1122313)) (node (lf 1026915284316102788) (lf 15302459464) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 869298094524989600) (lf 15772442787)) (node (node (lf 5570224147) (lf 3342701) (lf 5570224147) (lf 5570224147)) (lf 130303739125925) (lf 5436448837) (lf 16980484301)) (node (node (lf 101715094446217) (lf 102264782405656) (lf 101715094446217) (lf 101715094446217)) (lf 3959840803) (lf 990910679573217428) (lf 8389615723)) (node (node (lf 18144022470681) (lf 548916) (lf 18144022470681) (lf 18144022470681)) (lf 139100906021021) (lf 139103322218715) (lf 3383707))) (node (node (node (lf 24740957888517) (lf 3342663) (lf 24740957888517) (lf 24740957888517)) (node (lf 1384489) (lf 126458065109076) (lf 1384489) (lf 1384489)) (lf 117111478853765) (lf 131407277777063)) (node (node (lf 46732801122323) (lf 3416479) (lf 46732801122323) (lf 46732801122323)) (lf 7449468971) (lf 15906611405) (lf 17114718439)) (node (node (lf 120407194837147) (lf 100066027552796) (lf 120407194837147) (lf 120407194837147)) (lf 65425170161687) (lf 53332287332377) (lf 2072701)) (node (node (lf 87046200935750735069642768) (lf 12214460470) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 69823350956063) (lf 8265136760400524181660) (lf 3211543))))) (node (node (node (node (node (lf 286725) (lf 3424537) (lf 286725) (lf 286725)) (node (lf 123705863954585) (lf 126456051843126) (lf 123705863954585) (lf 123705863954585)) (lf 69823216705567) (lf 69825498701855)) (node (node (lf 86321394720901) (lf 3490121) (lf 86321394720901) (lf 86321394720901)) (node (lf 10920688686960707141640) (lf 138553498501216) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 125908377182341) (lf 1908841)) (node (node (lf 46732801155093) (lf 3359103) (lf 46732801155093) (lf 46732801155093)) (lf 11879702695) (lf 647239) (lf 9372022478413690945710)) (node (node (lf 981871590655615122) (lf 109961632350236) (lf 981871590655615122) (lf 981871590655615122)) (lf 11437512784544503480342) (lf 15101272265) (lf 208915598770268))) (node (node (node (lf 872488965) (lf 3408169) (lf 872488965) (lf 872488965)) (node (lf 11208532131) (lf 13087801408) (lf 11208532131) (lf 11208532131)) (lf 105015911309471) (lf 53332689952801)) (node (node (lf 1695903) (lf 3424597) (lf 1695903) (lf 1695903)) (lf 25841543503907) (lf 99135754527523827993837576) (lf 15638012073)) (node (node (lf 1237015) (lf 12214255623) (lf 1237015) (lf 1237015)) (lf 35737416605713) (lf 123709085524113) (lf 974931)) (node (node (lf 8117414157133615939732) (lf 109962437656616) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 864792845495894168) (lf 6241869851) (lf 14093884496544365527102))) (node (node (node (lf 13221666949) (lf 3424565) (lf 13221666949) (lf 13221666949)) (node (lf 95119098552483) (lf 1867843) (lf 95119098552483) (lf 95119098552483)) (lf 175926222913568) (lf 1013431976446263456)) (node (node (lf 11879456905) (lf 3490145) (lf 11879456905) (lf 11879456905)) (lf 1417261) (lf 1695949) (lf 68726792233005)) (node (node (lf 18143619768329) (lf 15435874311) (lf 18143619768329) (lf 18143619768329)) (lf 11879653521) (lf 12544200349672429731908) (lf 8523800679)) (node (node (lf 10805829787) (lf 11543371820) (lf 10805829787) (lf 10805829787)) (lf 7010609527555859234970) (lf 68725718605853) (lf 3285391))) (node (node (node (lf 40134926082057) (lf 3277119) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628003282983) (lf 14228774996) (lf 56628003282983) (lf 56628003282983)) (lf 1614019) (lf 1044961022799544484)) (node (node (lf 10403094675) (lf 3342703) (lf 10403094675) (lf 10403094675)) (lf 8707655931444491223180) (lf 7315497029) (lf 130307497500845)) (node (node (lf 7969822190145161560200) (lf 10201194520) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12550824083) (lf 14564352199) (lf 8255266875)) (node (node (lf 53330676293663) (lf 14227767348) (lf 53330676293663) (lf 53330676293663)) (lf 864795044787617948) (lf 123709890928845) (lf 3244301)))) (node (node (node (node (lf 9518817198302440767492) (lf 3195163) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 106113677893777) (lf 12482797626) (lf 106113677893777) (lf 106113677893777)) (lf 96114251527134608588390430) (lf 140202833862875)) (node (node (lf 112711552868493) (lf 3244363) (lf 112711552868493) (lf 112711552868493)) (node (lf 10920940892388331913224) (lf 17047519358) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 1630279) (lf 128108608659625)) (node (node (lf 83418980732527781374738436) (lf 3473791) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12819226795) (lf 1695943) (lf 16040927441)) (node (node (lf 10478164982626875818004) (lf 123155772080156) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 7010591510958326464662) (lf 1777817) (lf 139105000063196))) (node (node (node (lf 1409392645) (lf 3522857) (lf 1409392645) (lf 1409392645)) (node (lf 11476983971) (lf 116561118134336) (lf 11476983971) (lf 11476983971)) (lf 140200551833775) (lf 12986944728738600517664)) (node (node (lf 1140957193) (lf 3359067) (lf 1140957193) (lf 1140957193)) (lf 58827831877675) (lf 128106595147973) (lf 7315742819)) (node (node (lf 10256632915856606773254) (lf 12885426183) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 106114751783085) (lf 1728595) (lf 1007667)) (node (node (lf 1302559) (lf 123156577386536) (lf 1302559) (lf 1302559)) (lf 11585104751532957909034) (lf 104576584825608357357961242) (lf 140204578693311))) (node (node (node (lf 188423) (lf 3359031) (lf 188423) (lf 188423)) (node (lf 125905692598437) (lf 16912449603) (lf 125905692598437) (lf 125905692598437)) (lf 106115557171377) (lf 6913024035)) (node (node (lf 14027202705) (lf 3359079) (lf 14027202705) (lf 14027202705)) (lf 59926403964965) (lf 1794255) (lf 15906726061)) (node (node (lf 10330573015638421454868) (lf 17046683655) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 3691421747) (lf 12544200349672429617172) (lf 1900760)) (node (node (lf 10671579287) (lf 15302230060) (lf 10671579287) (lf 10671579287)) (lf 9224218816401005428890) (lf 68725987057741) (lf 3416479))) (node (node (node (lf 92918464454789) (lf 3408193) (lf 92918464454789) (lf 92918464454789)) (node (lf 100616656707747) (lf 15435874383) (lf 100616656707747) (lf 100616656707747)) (lf 1613893) (lf 57731273252903)) (node (node (lf 12013723795) (lf 3539315) (lf 12013723795) (lf 12013723795)) (lf 1433647) (lf 14027432133) (lf 69826438324327)) (node (node (lf 50031738724379) (lf 15302066200) (lf 50031738724379) (lf 50031738724379)) (lf 169328347856932) (lf 122060287918278) (lf 16980599003)) (node (node (lf 35736342732817) (lf 16912449588) (lf 35736342732817) (lf 35736342732817)) (lf 35738356244527) (lf 123709890863261) (lf 3244303)))) (node (node (node (node (lf 1597573) (lf 3391773) (lf 1597573) (lf 1597573)) (node (lf 123708011454609) (lf 13893058618) (lf 123708011454609) (lf 123708011454609)) (lf 106115691405471) (lf 140202699612319)) (node (node (lf 918828891648401540) (lf 3178833) (lf 918828891648401540) (lf 918828891648401540)) (lf 128105521160359) (lf 8486430125394151096454) (lf 15638257833)) (node (node (lf 86321931657349) (lf 10469212167) (lf 86321931657349) (lf 86321931657349)) (lf 16040583343) (lf 53331750395977) (lf 15906709681)) (node (node (lf 121506840682651) (lf 139648446742556) (lf 121506840682651) (lf 121506840682651)) (lf 855785096552431766) (lf 14564368585) (lf 139104060407996))) (node (node (node (lf 78582687194285503361908741) (lf 3309867) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 24741763391523) (lf 138551351017536) (lf 24741763391523) (lf 24741763391523)) (lf 9371810785588483047582) (lf 123710025212121)) (node (node (lf 5435957257) (lf 3244383) (lf 5435957257) (lf 5435957257)) (lf 102816082665643) (lf 8560262142083443769540) (lf 109412288176133265261609002)) (node (node (lf 100615985488019) (lf 13422878792) (lf 100615985488019) (lf 100615985488019)) (lf 12953460911) (lf 1745107) (lf 13651140118577370775602)) (node (node (lf 6375612447) (lf 139649252048936) (lf 6375612447) (lf 6375612447)) (lf 105016045559963) (lf 14832853147) (lf 140204511576254))) (node (node (node (lf 1237127) (lf 3506487) (lf 1237127) (lf 1237127)) (node (lf 1026915284316102818) (lf 13422420040) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 869299194305118368) (lf 15369789603)) (node (node (lf 1812111379) (lf 3539303) (lf 1812111379) (lf 1812111379)) (lf 97318390292645) (lf 1925339) (lf 16980484325)) (node (node (lf 101715094462613) (lf 94568200896536) (lf 101715094462613) (lf 101715094462613)) (lf 3959873587) (lf 121510599237781) (lf 15571026104)) (node (node (lf 14966579351) (lf 12214255668) (lf 14966579351) (lf 14966579351)) (lf 139101174472891) (lf 68725718556701) (lf 3514795))) (node (node (node (lf 7379454317793297612932) (lf 3522881) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 6715398561535624495238) (lf 17047347326) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 117111747322053) (lf 108203214782563847118569510)) (node (node (lf 29138736029715) (lf 3219847) (lf 29138736029715) (lf 29138736029715)) (lf 7449485359) (lf 14832738501) (lf 16040943847)) (node (node (lf 10404369013426501148690) (lf 92369446043676) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 169328347742228) (lf 122059885166742) (lf 17114816699)) (node (node (lf 53328528744465) (lf 12214362166) (lf 53328528744465) (lf 53328528744465)) (lf 35738356211743) (lf 139103053717661) (lf 3457297)))) (node (node (node (node (lf 1597587) (lf 3178785) (lf 1597587) (lf 1597587)) (node (lf 2617548835) (lf 126456320278586) (lf 2617548835) (lf 2617548835)) (lf 140200686117047) (lf 53332690051161)) (node (node (lf 1433745) (lf 3227987) (lf 1433745) (lf 1433745)) (lf 8560118005452542083208) (lf 57729796874309) (lf 15638241481)) (node (node (lf 702645114753925252) (lf 11543085063) (lf 702645114753925252) (lf 702645114753925252)) (lf 35737416622125) (lf 14027432137) (lf 130857723101360)) (node (node (lf 103914654638229) (lf 102265856147496) (lf 103914654638229) (lf 103914654638229)) (lf 12416639129) (lf 15101272217) (lf 69826438225983))) (node (node (node (lf 10000375941) (lf 3178801) (lf 10000375941) (lf 10000375941)) (node (lf 24741763391493) (lf 14227767363) (lf 24741763391493) (lf 24741763391493)) (lf 1441187619047604256) (lf 123709890961569)) (node (node (lf 9731940489) (lf 3375457) (lf 9731940489) (lf 9731940489)) (lf 102816082649251) (lf 630851) (lf 16040943787)) (node (node (lf 1253401) (lf 15033171975) (lf 1253401) (lf 1253401)) (lf 12953460909) (lf 1728659) (lf 1859795)) (node (node (lf 4228112407) (lf 105564659515436) (lf 4228112407) (lf 4228112407)) (lf 138001528610987) (lf 1810525) (lf 3195139))) (node (node (node (lf 22541666164741) (lf 3440955) (lf 22541666164741) (lf 22541666164741)) (node (lf 1368103) (lf 126457259802696) (lf 1368103) (lf 1368103)) (lf 565315) (lf 8634112179769926238370)) (node (node (lf 3422773267) (lf 3211631) (lf 3422773267) (lf 3422773267)) (lf 103915728511141) (lf 6241787981) (lf 16980484269)) (node (node (lf 119309428007061) (lf 105563317338136) (lf 119309428007061) (lf 119309428007061)) (lf 12550856883) (lf 972894631594852500) (lf 8389615707)) (node (node (lf 35736342749213) (lf 1597492) (lf 35736342749213) (lf 35736342749213)) (lf 106115557073053) (lf 123709890977949) (lf 3211529))) (node (node (node (lf 42334217805837) (lf 3375433) (lf 42334217805837) (lf 42334217805837)) (node (lf 26940786663461) (lf 138552693194836) (lf 26940786663461) (lf 26940786663461)) (lf 125907571875973) (lf 1071984270166999238)) (node (node (lf 29139004497941) (lf 3441021) (lf 29139004497941) (lf 29139004497941)) (lf 4228243495) (lf 14832738445) (lf 16040911023)) (node (node (lf 102814874558611) (lf 102265050841116) (lf 102814874558611) (lf 102814874558611)) (lf 11437260579116744491030) (lf 48933972287513) (lf 1711436586065690716)) (node (node (lf 87046201075363972919820304) (lf 13893025846) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 34638576148527) (lf 9298167940976811344028) (lf 3227927))))) (node (node (node (node (node (lf 548869) (lf 3473689) (lf 548869) (lf 548869)) (node (lf 123708011454623) (lf 138550679928886) (lf 123708011454623) (lf 123708011454623)) (lf 69823216672815) (lf 12913153249393756454942)) (node (node (lf 95117487743109) (lf 3539273) (lf 95117487743109) (lf 95117487743109)) (node (lf 10920940892388331929636) (lf 139653010145376) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 7822338331541218279556) (lf 57731273269289)) (node (node (lf 29139004465157) (lf 3383707) (lf 29139004465157) (lf 29139004465157)) (lf 12819243183) (lf 778319) (lf 16040960233)) (node (node (lf 981886983952621714) (lf 10469629980) (lf 981886983952621714) (lf 981886983952621714)) (lf 101717107957911) (lf 1843417) (lf 139105067180253))) (node (node (node (lf 1409359877) (lf 3424553) (lf 1409359877) (lf 1409359877)) (node (lf 11476967587) (lf 109964048269376) (lf 11476967587) (lf 11476967587)) (lf 140200551866551) (lf 53332555735073)) (node (node (lf 1695919) (lf 3473749) (lf 1695919) (lf 1695919)) (lf 32438747504683) (lf 99135754527527676485877768) (lf 15638012073)) (node (node (lf 30238247673875) (lf 12214919222) (lf 30238247673875) (lf 30238247673875)) (lf 35737416572945) (lf 14027399313) (lf 974899)) (node (node (lf 8117414157133615939724) (lf 11274936360) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1531963) (lf 6376087579) (lf 14093884494345342271550))) (node (node (node (lf 13221798021) (lf 3473717) (lf 13221798021) (lf 13221798021)) (node (lf 125905424130211) (lf 1867971) (lf 125905424130211) (lf 125905424130211)) (lf 106115691421881) (lf 1013430876934635680)) (node (node (lf 14026940553) (lf 3514795) (lf 14026940553) (lf 14026940553)) (lf 26941055131685) (lf 1679555) (lf 1639370194860736556)) (node (node (lf 48930482233367) (lf 15436144742) (lf 48930482233367) (lf 48930482233367)) (lf 12953460881) (lf 12544200349672429731860) (lf 8523800631)) (node (node (lf 10805829783) (lf 13892943916) (lf 10805829783) (lf 10805829783)) (lf 9224227824150620029098) (lf 53332555767885) (lf 3293443))) (node (node (node (lf 79791760533807327459983364) (lf 3326271) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56628540153895) (lf 15033172047) (lf 56628540153895) (lf 56628540153895)) (lf 1630403) (lf 1062975421309026468)) (node (node (lf 12013707411) (lf 3482023) (lf 12013707411) (lf 12013707411)) (lf 8707709976289488486540) (lf 5167947789) (lf 139104127393965)) (node (node (lf 1269787) (lf 13892780056) (lf 1269787) (lf 1269787)) (lf 837769598262853778) (lf 14967054535) (lf 8255135803)) (node (node (lf 18143888220177) (lf 15033172020) (lf 18143888220177) (lf 18143888220177)) (lf 1135011022429847708) (lf 139103322218709) (lf 3326221)))) (node (node (node (node (lf 1106053) (lf 3244315) (lf 1106053) (lf 1106053)) (node (lf 123705863938193) (lf 13087752250) (lf 123705863938193) (lf 123705863938193)) (lf 96114251522628260181950494) (lf 17114603743)) (node (node (lf 95118293049477) (lf 3260747) (lf 95118293049477) (lf 95118293049477)) (node (lf 101716168335525) (lf 138553901154406) (lf 101716168335525) (lf 101716168335525)) (lf 12027628456416746422278) (lf 1908967)) (node (node (lf 86321931657363) (lf 3539327) (lf 86321931657363) (lf 86321931657363)) (lf 16040452267) (lf 1827023) (lf 16040927409)) (node (node (lf 10478164982626875768844) (lf 15302098972) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 855785096552530086) (lf 123709622493385) (lf 139105000063164))) (node (node (node (lf 4630618117) (lf 3195179) (lf 4630618117) (lf 4630618117)) (node (lf 15235113123) (lf 123158187999296) (lf 15235113123) (lf 15235113123)) (lf 140200551833759) (lf 12986944728738600452128)) (node (node (lf 3288473613) (lf 3277149) (lf 3288473613) (lf 3288473613)) (lf 10994736874783114616866) (lf 110514274869385) (lf 7315742763)) (node (node (lf 10268893331) (lf 12886007872) (lf 10268893331) (lf 10268893331)) (lf 11879702701) (lf 6107603027) (lf 811091)) (node (node (lf 2214846491) (lf 15302197288) (lf 2214846491) (lf 2214846491)) (lf 11585104751532957909018) (lf 14967087323) (lf 140203773386943))) (node (node (node (lf 319495) (lf 3408183) (lf 319495) (lf 319495)) (node (lf 125905424130181) (lf 16913031292) (lf 125905424130181) (lf 125905424130181)) (lf 106115557171361) (lf 13060772241828601151522)) (node (node (lf 7674638256168252833928) (lf 3408231) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11068262641749675245580) (lf 1925327) (lf 139104127639781)) (node (node (lf 10330573011789929414664) (lf 17046757502) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 3959857203) (lf 119311307530437) (lf 1900728)) (node (node (lf 12819095707) (lf 126455380754476) (lf 12819095707) (lf 12819095707)) (lf 9224227823600260169882) (lf 68725987057693) (lf 3449251))) (node (node (node (lf 110511187370117) (lf 3440961) (lf 110511187370117) (lf 110511187370117)) (node (lf 100617059377319) (lf 16912449615) (lf 100617059377319) (lf 100617059377319)) (lf 46734412161093) (lf 65427854647335)) (node (node (lf 12013756563) (lf 3252619) (lf 12013756563) (lf 12013756563)) (lf 3288719403) (lf 14832771277) (lf 69826438324271)) (node (node (lf 10404224882845128286226) (lf 126454038577176) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 169328347856916) (lf 122060287918230) (lf 16980598971)) (node (node (lf 53328528777233) (lf 17046683700) (lf 53328528777233) (lf 53328528777233)) (lf 35738356244511) (lf 139103322218653) (lf 3260687)))) (node (node (node (node (lf 1204359) (lf 3490077) (lf 1204359) (lf 1204359)) (node (lf 7084274890716363292816) (lf 116560715481146) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 140200686117051) (lf 17114587295)) (node (node (lf 9961593105864873607174) (lf 3211601) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 101716705222821) (lf 1646665) (lf 1908965)) (node (node (lf 117108525703317) (lf 10470088732) (lf 117108525703317) (lf 117108525703317)) (lf 8781505959783715651750) (lf 53331750363153) (lf 130857723298000)) (node (node (lf 86322065875085) (lf 94569274638376) (lf 86322065875085) (lf 86322065875085)) (lf 855784546461073558) (lf 119311307448473) (lf 2089087))) (node (node (node (lf 10000343173) (lf 3457325) (lf 10000343173) (lf 10000343173)) (node (lf 29139809902627) (lf 139650862661696) (lf 29139809902627) (lf 29139809902627)) (lf 9371806279240076607646) (lf 123710025179297)) (node (node (lf 3288604689) (lf 3277151) (lf 3288604689) (lf 3288604689)) (lf 129204361732267) (lf 8560262138234951729288) (lf 16040960235)) (node (node (lf 12282159251) (lf 1695879) (lf 12282159251) (lf 12282159251)) (lf 97318390276241) (lf 14698586323) (lf 2056419)) (node (node (lf 2080595991) (lf 11543150636) (lf 2080595991) (lf 2080595991)) (lf 105015911276715) (lf 16846151899) (lf 140203706269886))) (node (node (node (lf 1368199) (lf 3522871) (lf 1368199) (lf 1368199)) (node (lf 1026913085091496068) (lf 116561655005256) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 869299194305052832) (lf 15772475619)) (node (node (lf 3422724115) (lf 3359083) (lf 3422724115) (lf 3422724115)) (lf 97318390292621) (lf 1053962173398220994) (lf 15906676941)) (node (node (lf 101715631349911) (lf 10200973336) (lf 101715631349911) (lf 101715631349911)) (lf 3691405347) (lf 119311307415701) (lf 2056315)) (node (node (lf 14966841503) (lf 12482723892) (lf 14966841503) (lf 14966841503)) (lf 103916399599773) (lf 105181121531399715726917660) (lf 3522821))) (node (node (node (lf 1155085) (lf 3547567) (lf 1155085) (lf 1155085)) (node (lf 8486285992611741450374) (lf 123159530176596) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 125907840344261) (lf 108203214782563297027211302)) (node (node (lf 46730922074131) (lf 3375485) (lf 46730922074131) (lf 46730922074131)) (lf 3154468903) (lf 15906480325) (lf 17114718443)) (node (node (lf 87421711769747) (lf 94568469331996) (lf 87421711769747) (lf 87421711769747)) (lf 1499191) (lf 1777753) (lf 16846250171)) (node (node (lf 53330676293657) (lf 13087719478) (lf 53330676293657) (lf 53330676293657)) (lf 69823350956087) (lf 139103053652125) (lf 3358995)))) (node (node (node (node (lf 1597603) (lf 3359011) (lf 1597603) (lf 1597603)) (node (lf 2885984291) (lf 138550948364346) (lf 2885984291) (lf 2885984291)) (lf 140200686117039) (lf 53332690051153)) (node (node (lf 1695889) (lf 3342675) (lf 1695889) (lf 1695889)) (lf 8560118009301034123400) (lf 44535120437257) (lf 15638241449)) (node (node (lf 954848893111279762) (lf 11543830572) (lf 954848893111279762) (lf 954848893111279762)) (lf 35737416622121) (lf 15101206733) (lf 130857454665904)) (node (node (lf 121506840682637) (lf 105564391079976) (lf 121506840682637) (lf 121506840682637)) (lf 12953526441) (lf 14564270233) (lf 14093884496544902529118))) (node (node (node (lf 11074117765) (lf 3309873) (lf 11074117765) (lf 11074117765)) (node (lf 29139809902597) (lf 14228676692) (lf 29139809902597) (lf 29139809902597)) (lf 175926223028272) (lf 1013431976714764496)) (node (node (lf 10805715085) (lf 3408225) (lf 10805715085) (lf 10805715085)) (lf 129205167055019) (lf 876621) (lf 9224444023324234498218)) (node (node (lf 18143619768341) (lf 15033491552) (lf 18143619768341) (lf 18143619768341)) (lf 11879686289) (lf 14698569875) (lf 1859763)) (node (node (lf 6375596055) (lf 11543273516) (lf 6375596055) (lf 6375596055)) (lf 138001528610971) (lf 53332555817045) (lf 3227907))) (node (node (node (lf 40133852209157) (lf 3522875) (lf 40133852209157) (lf 40133852209157)) (node (lf 30239321546787) (lf 138551887888456) (lf 30239321546787) (lf 30239321546787)) (lf 581699) (lf 130307497681093)) (node (node (lf 5570256915) (lf 3244399) (lf 5570256915) (lf 5570256915)) (lf 130303739076749) (lf 7315529805) (lf 15906480301)) (node (node (lf 101715631349897) (lf 10201096216) (lf 101715631349897) (lf 101715631349897)) (lf 12282388643) (lf 990909030104334484) (lf 8389615675)) (node (node (lf 53328528793629) (lf 13422362676) (lf 53328528793629) (lf 53328528793629)) (lf 139101174472877) (lf 139103053766869) (lf 3326217))) (node (node (node (lf 9887797112474236461060) (lf 3408201) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 22542605918217) (lf 139652204838996) (lf 22542605918217) (lf 22542605918217)) (lf 125908377247941) (lf 1071984270166999206)) (node (node (lf 46731190542357) (lf 3473789) (lf 46731190542357) (lf 46731190542357)) (lf 7449468967) (lf 15906480269) (lf 17114718383)) (node (node (lf 120407060603027) (lf 105563585773596) (lf 120407060603027) (lf 120407060603027)) (lf 11437512784544503578662) (lf 53332287234073) (lf 208915598884972)) (node (node (lf 88521357631641) (lf 116560447045686) (lf 88521357631641) (lf 88521357631641)) (lf 34638576148511) (lf 9298167940976408625308) (lf 3277079))))) (node (node (node (node (node (lf 286739) (lf 3490073) (lf 286739) (lf 286739)) (node (lf 88521223381137) (lf 139650191573046) (lf 88521223381137) (lf 88521223381137)) (lf 69823216672799) (lf 12913288357382577569822)) (node (node (lf 95118293082253) (lf 3162443) (lf 95118293082253) (lf 95118293082253)) (node (lf 10920940888539839889416) (lf 15436906598) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 8412634141899923931268) (lf 15638257893)) (node (node (lf 46732801187861) (lf 3408255) (lf 46732801187861) (lf 46732801187861)) (lf 16040468655) (lf 909391) (lf 16040960209)) (node (node (lf 1286173) (lf 13892812828) (lf 1286173) (lf 1286173)) (lf 105015777091751) (lf 15101272217) (lf 139105067180221))) (node (node (node (lf 2483101701) (lf 3457321) (lf 2483101701) (lf 2483101701)) (node (lf 12013838499) (lf 12885549120) (lf 12013838499) (lf 12013838499)) (lf 140200551866543) (lf 12986944728738600517712)) (node (node (lf 927837191354318982) (lf 3490133) (lf 927837191354318982) (lf 927837191354318982)) (lf 32438613270563) (lf 99135754527527676485861384) (lf 1925227)) (node (node (lf 30238650343447) (lf 12482723847) (lf 30238650343447) (lf 30238650343447)) (lf 11215841098488869093392) (lf 15101206673) (lf 1007715)) (node (node (lf 8117414155484147122316) (lf 13892911144) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 34638576050203) (lf 6107586587) (lf 115457101795695841518534718))) (node (node (node (lf 7231862348606289805445) (lf 3506485) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125905692565667) (lf 15435874371) (lf 125905692565667) (lf 125905692565667)) (lf 106115691389105) (lf 1859683)) (node (node (lf 11879587985) (lf 3539297) (lf 11879587985) (lf 11879587985)) (lf 26941055131661) (lf 1794253) (lf 15906726117)) (node (node (lf 48930482233365) (lf 16912449543) (lf 48930482233365) (lf 48930482233365)) (lf 7084346957107568115856) (lf 12544182333624451366932) (lf 7986798647)) (node (node (lf 12819112095) (lf 116559775957036) (lf 12819112095) (lf 12819112095)) (lf 9224227824150620029082) (lf 68725987057749) (lf 3326211))) (node (node (node (lf 79791760605864921497911300) (lf 3350935) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 56628540137507) (lf 1867855) (lf 56628540137507) (lf 56628540137507)) (lf 1728707) (lf 1062977070777794724)) (node (node (lf 14161191059) (lf 3359091) (lf 14161191059) (lf 14161191059)) (lf 8707709974640019669132) (lf 7315628109) (lf 9298226494919463764140)) (node (node (lf 32437673631771) (lf 116558433779736) (lf 32437673631771) (lf 32437673631771)) (lf 29140480991253) (lf 14967054487) (lf 17114833147)) (node (node (lf 35736342732825) (lf 1867828) (lf 35736342732825) (lf 35736342732825)) (lf 1564735) (lf 123709890928797) (lf 3162383)))) (node (node (node (node (lf 1204357) (lf 3277083) (lf 1204357) (lf 1204357)) (node (lf 123708011454621) (lf 109963645616186) (lf 123708011454621) (lf 123708011454621)) (lf 106115691405495) (lf 140202833862815)) (node (node (lf 112710479093893) (lf 3293515) (lf 112710479093893) (lf 112710479093893)) (node (lf 101716705222823) (lf 139653412798566) (lf 101716705222823) (lf 101716705222823)) (lf 12027736546106338197510) (lf 15638257833)) (node (node (lf 117108257235091) (lf 10200743943) (lf 117108257235091) (lf 117108257235091)) (lf 12819226791) (lf 1958095) (lf 16040730801)) (node (node (lf 88521223397525) (lf 126454307012636) (lf 88521223397525) (lf 88521223397525)) (lf 855785096552530070) (lf 15101272277) (lf 139104999932092))) (node (node (node (lf 2483200005) (lf 3244331) (lf 2483200005) (lf 2483200005)) (node (lf 8338730055520019054755) (lf 15302393920) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 7084410014100092207262) (lf 12986944728738332016672)) (node (node (lf 2214731785) (lf 3342685) (lf 2214731785) (lf 2214731785)) (lf 10994736881380184383522) (lf 119310502125705) (lf 7449960547)) (node (node (lf 10671562903) (lf 1597575) (lf 10671562903) (lf 10671562903)) (lf 106114751783081) (lf 5704933395) (lf 811059)) (node (node (lf 2214846487) (lf 126455112319016) (lf 2214846487) (lf 2214846487)) (lf 11585104751532957843482) (lf 14832853203) (lf 140204511707358))) (node (node (node (lf 581639) (lf 3424567) (lf 581639) (lf 581639)) (node (lf 125905692565637) (lf 17046683715) (lf 125905692565637) (lf 125905692565637)) (lf 106115288670369) (lf 15504023779)) (node (node (lf 1204243) (lf 3424615) (lf 1204243) (lf 1204243)) (lf 11068532859376786292772) (lf 1794243) (lf 130307900350637)) (node (node (lf 10330573015638421454856) (lf 85772107743256) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 3557187619) (lf 119311307530389) (lf 1769656)) (node (node (lf 14966579355) (lf 138550008840236) (lf 14966579355) (lf 14966579355)) (lf 106115557187757) (lf 68725718556749) (lf 3457285))) (node (node (node (lf 6198790635083801870468) (lf 3473729) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005338443943) (lf 16913129596) (lf 127005338443943) (lf 127005338443943)) (lf 46734143692805) (lf 108203214782563847118798918)) (node (node (lf 7748434236364146507923) (lf 3449251) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3288719399) (lf 15906513101) (lf 69826438291503)) (node (node (lf 10404368998033204142098) (lf 138548666662936) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1387137825643986964) (lf 118761350283414) (lf 17114816747)) (node (node (lf 53330676293661) (lf 102266795671606) (lf 53330676293661) (lf 53330676293661)) (lf 69823350956091) (lf 139103053717709) (lf 3293455)))) (node (node (node (node (lf 1335431) (lf 3440927) (lf 1335431) (lf 1335431)) (node (lf 8265006124671624741008) (lf 123157785346106) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 106115691372719) (lf 9371954918371161129118)) (node (node (lf 1187975) (lf 3244369) (lf 1187975) (lf 1187975)) (lf 8560118009301034123428) (lf 44535120453641) (lf 15638241481)) (node (node (lf 117108257235077) (lf 11274616839) (lf 117108257235077) (lf 117108257235077)) (lf 1450033) (lf 12396576851988690042896) (lf 130857723297968)) (node (node (lf 121506572230805) (lf 11274715176) (lf 121506572230805) (lf 121506572230805)) (lf 12953526455) (lf 14564368537) (lf 69826975227999))) (node (node (node (lf 11074084997) (lf 3522861) (lf 11074084997) (lf 11074084997)) (node (lf 29140078338083) (lf 13422362691) (lf 29140078338083) (lf 29140078338083)) (lf 1581121) (lf 123710025113761)) (node (node (lf 5436219409) (lf 3318163) (lf 5436219409) (lf 5436219409)) (lf 102815948431523) (lf 8560262142083443769480) (lf 15906726115)) (node (node (lf 12282224791) (lf 14227767303) (lf 12282224791) (lf 12282224791)) (lf 11879686313) (lf 14295916691) (lf 2056403)) (node (node (lf 4228112411) (lf 100067101294636) (lf 4228112411) (lf 4228112411)) (lf 105015911276699) (lf 14967070875) (lf 3162371))) (node (node (node (lf 1630343) (lf 3359035) (lf 1630343) (lf 1630343)) (node (lf 1026915284114751620) (lf 123158724870216) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 869299194036617376) (lf 15504007331)) (node (node (lf 1812127763) (lf 3309933) (lf 1812127763) (lf 1812127763)) (lf 103915460059301) (lf 1679437) (lf 15906676909)) (node (node (lf 101715631349909) (lf 100065759117336) (lf 101715631349909) (lf 101715631349909)) (lf 3691405331) (lf 990910679573217476) (lf 8523849851)) (node (node (lf 1318945) (lf 12885426228) (lf 1318945) (lf 1318945)) (lf 139100906021037) (lf 123709890978005) (lf 3547567))) (node (node (node (lf 24740957921293) (lf 3178821) (lf 24740957921293) (lf 24740957921293)) (node (lf 8486322024707295297670) (lf 15302557780) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 125908377215173) (lf 128108608643271)) (node (node (lf 29139004465171) (lf 3391869) (lf 29139004465171) (lf 29139004465171)) (lf 4228243499) (lf 13758931085) (lf 16040943791)) (node (node (lf 102815008792731) (lf 10469408796) (lf 102815008792731) (lf 102815008792731)) (lf 34638307581975) (lf 53332287332425) (lf 16846119099)) (node (node (lf 53330676293649) (lf 109963377180726) (lf 53330676293649) (lf 53330676293649)) (lf 69823350956079) (lf 9298167940976811344076) (lf 3178773)))) (node (node (node (node (lf 873787397950718084) (lf 3178789) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 2886000675) (lf 139650460008506) (lf 2886000675) (lf 2886000675)) (lf 140200686117023) (lf 53332690051105)) (node (node (lf 1302663) (lf 3375445) (lf 1302663) (lf 1302663)) (lf 8560118009301034107016) (lf 57729796874249) (lf 1908937)) (node (node (lf 954846693886673028) (lf 425991) (lf 954846693886673028) (lf 954846693886673028)) (lf 35737416605737) (lf 14027432081) (lf 129757943038128)) (node (node (lf 6936696433977169445004) (lf 11274838056) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12953526425) (lf 1794139) (lf 14093884496544902529086))) (node (node (node (lf 13221601413) (lf 3375413) (lf 13221601413) (lf 13221601413)) (node (lf 29140078338053) (lf 15033172035) (lf 29140078338053) (lf 29140078338053)) (lf 175926223028256) (lf 1013431976714764448)) (node (node (lf 14026940557) (lf 3440993) (lf 14026940557) (lf 14026940557)) (lf 1053937981860438178) (lf 876635) (lf 1941613)) (node (node (lf 13745439023113) (lf 1867783) (lf 13745439023113) (lf 13745439023113)) (lf 106114751733905) (lf 1744981) (lf 1728691)) (node (node (lf 6375858207) (lf 13087637548) (lf 6375858207) (lf 6375858207)) (lf 102816351084699) (lf 68725987057755) (lf 3252619))) (node (node (node (lf 22541666230281) (lf 3211583) (lf 22541666230281) (lf 22541666230281)) (node (lf 56627600613411) (lf 139651399532616) (lf 56627600613411) (lf 56627600613411)) (lf 680003) (lf 1062977070778040516)) (node (node (lf 82814444134824463330082835) (lf 3260783) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 6936768500368374268044) (lf 5436448781) (lf 139104127590605)) (node (node (lf 7969714099905612644488) (lf 13087473688) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12282388627) (lf 990910679573102740) (lf 8523833451)) (node (node (lf 35736342749209) (lf 647220) (lf 35736342749209) (lf 35736342749209)) (lf 139101174472861) (lf 121510733455517) (lf 3178765))) (node (node (node (lf 9887797121270329483268) (lf 3424585) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 26940786663433) (lf 15302656096) (lf 26940786663433) (lf 26940786663433)) (lf 117111747289221) (lf 1044962122311188646)) (node (node (lf 29138736029701) (lf 3506557) (lf 29138736029701) (lf 29138736029701)) (lf 7449600047) (lf 8707854109071898083468) (lf 140203773485231)) (node (node (lf 120409073885339) (lf 10469531676) (lf 120409073885339) (lf 120409073885339)) (lf 11437512784544503578646) (lf 15101272277) (lf 208915598884956)) (node (node (lf 106113677910173) (lf 123157516910646) (lf 106113677910173) (lf 106113677910173)) (lf 69823216705591) (lf 1826911) (lf 3375385))))))
set_option maxRecDepth 524288 in
private def p1724098 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2aec4124c1b80c60a2a445c88b098130660f3843e95ff2bfc4504c17826215ba3e5c76714a229cc5c786d90f9530560818c138af207d40a54c038742162c3a84bfd8d3e2a562c4874a8f971d9c3e58a8a911b147432248418b0a2a123e9ca9507be1e4a3e5cc030ece27b43b68a1f069a29445398b8f0ed20dac41f88410fb21f2c42b886b0fa6264c54a8bfd01e2040c4b8888d146a1a543b38a5114e62e3c3b68a1f0e6a197c27b8c130e9a075c1cd8a0707d210fa609c76714a21da45398a950eda287c3aa81a102ca1d341d6839b07d2281a5fec76718162a14528876914e61f4c4c98a9513da1db450f834d18060dac42087cb10d62e3c3c983df146a2ff44d9869d0e9a0e641d08a0712e20fa45714bfd8e6a1a543a5865f17fa11d452f4bfd90821f2c40085770b1625c40fa8bfc98230e7c607c58b0e9d229e0f48bfc8fa71d9c4f6876d143e0d34601836b020e211c3e988a70e6a302c54285c90d2a1d2c32f8575181b11ac2a54c0b8d2a30262c2874a980f1664602c69b0e95300e39a823118031a543304bff8af62ff6031815097f70e6c5fcc59b0e9d2fde1ee879297eb040c2a3488d87be08243c984fd035109ae135838c8f8713043e1888c97e702441744bf184c20fec1be4bef861208ac1604bed918a201a554c7350ca22aa43c54beb88762fa655d880297cf162c5a04be5869a2bba5f1c13107212ee63488bb897c31d1c132837c97bf012c026838096131cac3928b0897bb0994342828697b72e343c684f3171d2f6634a874c97af07d4592877c84b3040c1b9425384a6004412c48638b66060a3fbc095081a1fb447088628217002c08587b711e21fda5eac24f048e007a5e9c24d0906198a5e8c6f50d921c52304c6090a7215aa5e7c3f508792f3656088f486630cc40534bcb8d8e194432f4bc9822e156a5e3c7350f612dc63b38b70978b0d1419980a6910f031c18380a68f731ee444384c0978723cc3dd4bc18eae1df25dfc34d06e22ef656f877c977723bc47d4b8d8f261e3c36486d917192ee62488b690e7619fa5dbc1cf0b6e185a3d2c1030af60db439885468f471e9439087a2976b1d841d54bb38e4a1cac3d04bb191f6228e47788a2975f1d141ff837e974f1cac3bf4423974e029c0bb8423078d2e9e1598ba6975b0e7c3a74bab88ee197a2a4c52d0b8215225d4c88909812e9e21083c4902b1f4c40a4ba5914e1f4c42383729747109c21480a697431b4c5174b9f8c1a1eca5cec7370ad92e6e15b83ca973304545cbc5f30a6615625afc41116bd2dfe1e383cb038e2dfa5cac3d90f1d2e4e212838e85630b3416886ad05612e4634f874a971f1da45c6c76b09a92e2e2f983df0f1d2e2658988f4970f107420f80a6970b0a74111829e97072bf42a34b8195fa0dc25bfc30b014d2df6327865e902723e44094b7b88862de65a58372963721043e58b1a8c7b0cdc36d871e842b18f432281c904292dde19b829e96eb10b41c74b7389ea13cc3c54b718df21ec25b7c7670f152db61f4843a96d71dcc1e64b69892215ba5b3c75d0efd2d9623b866296c7106c3d84b618fa6211a5afc413014d2d7646288fe96b70c140e380a696b31f44422483591ca20d25abc4150f652d5636d878c96a71e343c9876915592d461258298969f1fe4405c8f310152d36370878c96972a74435482d91e620b256acad5102528f651e801e969324e453180a6968f14843224a0d941a24a400f4831901e23844184b4586820a725a1c7670f5d2c26584843c96831a243a54b3f87d22b1259ecb1311752cee56088209673073c0c14b3782962cd642589050ffd2cce04a84c10fd22cc64798888965f179c2ac4b2d8d2a1d2a594c58f16512cae2f9878e965317942ac4b278d121d32592cad108852c8e3158b2190e2230e46288c2963f165c3a84b1d8c5623de47b88f911792c6e4358442963314cc2b74b098f3e240e5848902919f23bc46748558fae215258bc69d0cc12c562e481ef0c552c4e482890291971db43a041cb919619c2074c1cb01d204e2588c64f0cf92c3e299856c909f23bc4274b0d8a6a1d02585c2650ce12c264828868960f1b5c19e82e9017e1c7a424c7d710912c16299856a96071c1c3204b0190822bfe47c880095fb2b744234afb84620a7a57cc39f0e99239e473873295ef08c43304af58e8e19c4397838095e7021c17447f190f21f2604a87c90fe12bc604380a695df08e41b54aed87561df4164843c95d7268c574c39d15792b9e34a8ae58dae1982571c1f5087d2b861a6878106da2b7e3e688fa95bb1f4c4534adb869a0db256cc2e905ca08941604ad795a210fa56ac8f910d52b4e0fa843f0efe2b464358acf91f223da566c5810e9d2b2e1cd8ac98b2e1d3a563c90511952b163a3831f04ca10ec1be8ac390d22b06482884a957f08a432d4abd8d421d3255dc8ef10d92ae60c6818b00f205a40b38ab7801602543dd88f30fd11efe00587bd8f7e1ef255ac34d06d52ace1a5836a956314e42b94aaf86960db2439c7d710e52ab62ee85ef09a92aae47c88a0955317642f484d4954f026404d842e954b002c26087bd11da222a551c5e50f151f363e6884295431d743be4a9f8a4e0d0c38e4a9d91f2210254dc3d507720b9254cc20d0402029a268c4d1003d2a5e13286710e5e0df254ac5e10bea1352549c4770aad) (ReplayFast.packedGroup 6 0x21fa3f7c8f90fdd206647c8858902f2314441430191ca0c0205cc8e501711f1647287c48feb239446847f391ca2202359c9050d6516ae48285aa8443241411040df920a037a399c8eb0e651fbe47487328d672354359464d919219322d5c8ab0b5514c644d85308fd7227429844c1911e1302180c8390601088640e8220838320640e047e7902e070206fc7f501bd02e63f980b8812b1fbc04a47d58fce02523e7c7eb012900ce3ea80328f8b1f3c019400b8f8a002a3e0c7c100151f1e3e3800a97732ee464e442d98fe10b2619c04b1865108e1ad84229113141c4444c3b88c230ea60ec57718392f6e2318bda971b178c5c64aa988d22aa25dcc33b193d2ebe2c48bb88de30d4c5d7453188be14c2326c4610c99145e280851688e3116c23846078a0e1bc2302c5050c0d123e282860480cf0124033406580920192027c04f091d1236027848c8a33140428c412b809604aa094c04b025131b62878c6c910f143c443448588c61212038c05100e101be028806e8a531424294413980a604e213ac05504e909ce02a827284ef015413b46178a1a185a243c463090d2afe2348abe8cb711a432d47038a1e1c0a249c465092501ce028807298d70c346354bb78a1a2eda074c05301d1336e20d845699b330d43bf4cd78c1a18fa66ac6a90f391fb63f6809499a704a45e1c00b17861fe263ac5d318e92cc61a8834f047a1efa458c60509822cc445847bb8f76002a668c6bf05c1333e132828690bb21d442e4ccd875a0dac665c83f10af241442b4b5b818e2d6a473c90511cd332619e832d014d331e15b83c4998b1dd41e24cc382de1ef600587bd1019222626086f1111223cc46d4cc187720b7a65fc137071d32f639c87b28b6316c42d687b296b32d641b64cbb89f213ec1724b5d96ba1dfa1c5cbbb014e0d6c029805507152eee5098bba996f0d6c1ea8cb699730d6c65bc77505720f1265ac6f50f6132ce27684f90e3532c60548b32995f11ac6234cad8eea1ad43d84c9d87a232743b9841507a20ccc5e2817707860f1c1b08c6b0f6132ae37c8716903702543f388f1103532a636b824b0ccd10d604d8099086931d60838c74978f1d5c3bf47ed91c21fb21e4c6f9178e317a1e1c3c90e720f0a653c34b17c132962d885b3078d328e043819e991f1d5c1a58c74885b10b4647448988c61222650c3e708a9327e1e78c9d882a11520e5c90503952e763068583173a1eca64dc123070132661b78c97904e0a1264ac82706dd324e2358666992304b42b648438eae210a647c71d0e3e13e435a84d4991b1ba43cf4c8b8b5e16b42b54c8989e613b425944178832105c0534c8787a225e2642c2391359320e02a80570d0132061a58aee885b118c23284b2885710ac21680a698ff143c284871c98fb1dfc394854298f71c8c2a24c7989a617da2fec6970cbd17ee2fe84c70bf531de392872318a931d6421836c98e7048c2b64c718c9e317a5ddc929014d210e4218bbb0efd31be09185ff0ad931b632786510e0531ae35d82be98d3090c15b82de98cf0d341b84c6591f61dea631c7570f413186043820703511ede47887b70015317e37c867a98bb195c3a04c5b8ade15c429c861698b32a3c3a38a0698af16142b64c5586da314e57e854498a31a843a94c4f8b9a1dfa626c0fb1885224644884c098970db45808148989315e40818c42988f1b5c3334c4584b60e52621c15116020db2620c3a30ea130fe1a58380987b145425244af8ada12bc2b94bb198722ec43bf4c3b8c92192c5524c398b8e151261bc69f0b321d4a61ac7290a8930ce0938125156d30ae1a5836e9143228425188f910f92e3e1b78b598e621512413cb59104d2d863c08b5d976215125a9c5850e9d2ab619c832b014d229e2c7874e901315f4453480796ba201a401c8ef10051f5e3eb88088b231d9c2c889b30d4230aa3f4c7e9012916463b387cb14fa29445398b8f0b2211f454545918ece294453987cb14fa2d4c4b885910ed22ab43b68a1f0e6e155c2ae85750b26297c0318b6098632a7443e4c2f86d230b6580815096c303c40a889ed100e0d345b0836c98571d9c3e58a7d109716043a547d990961f64614c869087d309e275871e96a71d9c3e58a7d16a628d45eac39f15912d4e3b3843715161d9c539876914a21f2c53e8aad171e25343b687370e6a1b7c23e8b530aba199408a810f17aa0f8a3e9c3a1159116463b387cb14fa1f4c4b8859115911f4e3b387690ed61db45288a73171e1f2c53e8aad0b221f4c54281d7184d1f4e0eb8a7314a207a40fa8993146a1f4c1ef845309fa06940e681a901c606122c8c1d70ece29cc3b48a510f9629f45568b8f0b2226cc1d0839d185116463b38591140e0e5c3b38a5114e62e3c3e58a7d0ed22ab40eb8591140e0e6c614c971146a07d45428c278b1e2e3639b8c288b2309e40eb876714e61da452887cb14fa2ab45c78375171a25c42c88a85184e264c0f7839f1469309e3b38a5114e61f2c53e8769155a1cdc08a85970ab1164639b859118512e360eb876714e61da452887cb14fa2ab45c7873702762e343c38c27132607a4542858f185319142758556984f1f4c1d14b8d8ece29cc3b48a510f9629f45568b8c984b1a443a54c2381220b9a3e8c7d1104d3086352874c95772aec145482591de209260fc6870cc1307607e88a69577)) (q (ReplayFast.packedGroup 6 0x59c0b5807700f61f2455c8891054e1d8c1d541dd99c6254c1a98aef107e2b045898be112da34340ee81ed9a0225a20eec83f15820d4c5f0896d10ae338c4a98a3912c6243c0f681dd0fda1ff468789710f96344634686f90e9a11143d84d0f86a61d8437883ad02d204a2686c78f0e6a1d542c887450f3e23b4374825b1a131a3433e4cf987be1e4c3c787550ed21dac1d681650346069401d84fd0036047a671c96507ba338a662c43706ea33141a58cf914f625bc50e810307d22b6c41f8a9d158221ac5f0843f151a07d4541868d0b0a310267cc34b19f228544ac81031a1226e4682831f04722a745bd886b03ea10f450b83e707ea287c685c7cb173d34261a58cdf07c234144bd8a9d03ce21ac21f83f51a0f1f2c36d878a99bf284c66f4cf986960fa467c8d031a0e341457789c69a0f0fa441f8a9d158221ac5f08ce9087e27340fa8d011391340e4a98cfd99d221ac54e8aee99f30dd421b83a3069633f467c8d031a0a262407d836c9a0b040c1b64d0387d220fc54e8ac110d62f8460c843f131e07d44c58d018b0a2912418c16f10620ab267ec3e90696259c67e894f020e0db441f8ac117c233fe678896c99fb25941f08ce2998b33144f54cfb8d222a52679c7350f5d33166798cf91989337e67a8cde99c733d46714cf987c21b6c3c94cf78d62002c41982ac998b0dd46624cf58f1e1e4c3b4876b0dca004a388c7110c8933ce4ea83e906a610dc1ba89b5074633a44348ac117c227a4678c68d0e9933be00d801d10cd33b60b78b4f025129061be8a4106fd33ae18f843d075a20644354ce9863e10f2673c3ff0e8a0d4c3788ce5949a0df2662ccc512aa278c4ea897707d203f40f38c1910da200c5ff858913b9338e3c787930ed21dac3728ce1803a006c4624cdf8f1e1e4c3b4876b0dca283600e801b1419337600e801b110512d624881510296016409184b516d211ac295854698f703f40a8814b00b6017c66e85c90c62152c280845b149a31ec1be4cdd947e29945428a4d1479331621b8c9d87461d3a5dfc78f0f261da43b586e511cb00744724a4d84c22932027c9d512ee1624027449b8bfe1eca027c5750b0a279402781e90b9203f40a887ff100220144018ac110ae204c55587d1117e06342a5862b0c6201dc22d850513ba247c24d8b3f15722ea61fd8a3894a30d4c3ff88011582215c409837d1472063412e8077157112e61ff874500b212e45608a510de112e644f88bb0a9618c423585110971294602f805b06a62b0442b837d1472293612e8c328fe311bc2a543a993aa25dc01989ea809f018c4ee403381fa1d2c4ee80630fe207a40ec81e513ca1914019814d0ffe2b0452840338a221a0c027803307fe2932027c063104221ec59f84a5094e1174281846f1866098418c82888067012c031835301fa2b0442b8a3917c2013c252888510fa20ac5558b3f075201e4237823b00650ea602589d913be0ea23f8c9dd00c61d2c34180fd02a21ffc400880510062b0442b881315561f4445f87f113ca1724318862b0a96062c28a81b908b611bc0b4816b167e2dac378860511661efc34a893e96d703f42e4854b08b618c4280804b0ba20fec1d44b3f84ba08cc14347f181fa018c0a888050fe61ffc42b8ac10d06191428884a708de1fc4528c6f1149b1f2c388878a8fe31fcc03184a50a0611743e8804b024e1fc41fd837705120a1c190823318651fc61a98a3917c21fcc252804f064201dc05c404f8a061fc402745d181fa1724318854b0a02116c61945a98d12193c331866109ea12121d4c12501fa0d4c3e38c33054a0ea41d585a90e521d8c2a285d1112129265f48150948b1a343a54a418246096c5d74a3d8e8a0df251cc35304c20a941be87210755288e1ea808705bd27d639b855893b728fc532893b156d26fe1ea8af293430adc662801c93030d2c477836d12bf2a7442649398eee16e249ac6510e8124be1ad842516d524561b18361099d24161a783510f7d23ae3bb88eb078d0cae1e7832b067223e65af80a702ee0f0a479c361079523c639f855c91df0d2c1bf48ed86960df2475c181099d23a653182b70572004c472c01b1135207e231855c84831edc40f824091c30b9416f86cb0dae0074009825491bf006c455442387aa108a46ac75d177d23461a98b3e803f24f400f48c992922322462c911118922de49288b6915724b4455489d9242227244dc9391479223e4a2889a9107245444748819282220a43fc94d110121d648c887e90cf247443a450b9266219a26ac93509a9119602b84648927142c249404f8a06013a246c5030919013e22e804e891b117424644d5925e135200ec01d09a9004e00984d48037006c26a401f9482007a464ca4d003d23164af801e916f27d400f48ab9446007a44ec9db003d226e524801e911f260400f4883948a007a440ca51003d21fe4d0801e90eb26fc00f48679472007a267c4cf003d1196232801e88cf119c00f44c5898a007a231c463003d11a6234801e8f8f219c3e3486590ce2192408c86710211f9643387e48fbb219c3ee44c1916e130204ac8b70129002e45b800a8f8323843e0485991c2237a326c8ed0c9914c647685308ff723b43fd483991e62ea23ddc8f30f751f8647987e08fab23c43ea41c190ea0702019c875006520ae43a882a906f21d441b481d91de) (ReplayFast.packedGroup 6 0x26e468bc23916f534561fb83f90f9d2c26019869113aa274c58489d7072e344e5ec89e696132c24688c69513cd2c263a5858513ca07d44f384371a1e277c4ec891f0da61e2c39a87550ed21dac2c8865f0cc2340c1f784d709d610fc38a871f10d21ba418b82db060e215c5898b090f4626d41a383ab0c06180405482a505562cca686c7931a131e3c36486d90ed63312681c9e11a193396091814c99bf07d40f3898a998b27ec00e8013003622da60fc1370c2e15aa5b5c57901fa17242a24a4180c6289251cc64f183d1a464ac895712aa1a44508c95b12d628361cb8bd88d231a444b549278b7a17144484691869a1b4c34a86230f261e2c39a85910cc2197c1f780451a06121416d8c26874f16243488750806733140198a7b146625bc50e89eb074e2a444938baf1505249e4b78a7b143a186449382310472273c544833b0dae1a5438b86610e3e199c3a586f50dfa194c27584b1058214a405f82e2924f040c1a9836f108a1f444938a0b97fa2972493c94914de0dd40318bdd151a2a2434686f91682193c33e867b04b6159414187b50f5e0c5c5c3841d0ede1dc438e851f003a09ca42cca5d0c47162460243a782060d4c5368a4b0e8a1d841ff83a7150615e43118be106fa2a3412d868d10b224343cf86e90cfa193c544485986a61f5c424807b06de08f467346238ec221344278a9d12122f943cf89cf0dd20cec54483fb8dae0ea634a8716874f0ffc3b0874506a6161431f85ff0f42243442a8be1151a2d04544436984521d02019ccc50066282450a8959074e27544dc834b020608e41b7883f108e21145608bed102a230c3e883a907ce0fec50f87cb0f661e3c2ff83df12f62ebc1b48a1687f728444938a130e8a101c20283fb07be25ec3118a17177e1e2c3b4876b0e221474389c5850c891c460098a0c8c4715e403d81e90b921fb40a5862b0316203c092860102e50fee1f387930f1e115439a831707f60e0412d826514361c4c384867c87f70ddc141828500c61a0c54a8a0e87530e9c4dc82390696040c1b78845106a211c40b8bed107e2c4c5608a1114160ea450f87cb0f1e1e2c1ef86bf12f6344c5d78a170af207a42e48c49029631dc02d8ce487532f8450d83a713722844505874506fe0df4520812304b6098412e8a0f00c615ec5ff83a90f1e0f7c4bd81e5186601e468a43a98e6a1cdc3aa87a10f3e17fc374857318ae19f42458a170d06188c25243a787ba337a163c95f06dd07763008603166501ee02f81f302a100ce66281dd006601ec1ff85910f160b1c3698a76858f0ffc2c8878b0f1e0fec1fe83e706a6341441f8847108a230c16383dd07be0ea411c8859074e16443c7878b10b228e42c8878b0d7e20d46898ac106a61c443a3826507022dac63dc2a70c9608825b5c7d10b0a1d2c5b5868300b60a1a5b5c1251a121d2a388c5850e2128e63698a7e874f08e41a98d05108e230c56e881517da20fc42b81030af207a42e48c490296062c2a2805b00be0ddc5b583a70e5a088242cc3df096b1b4c4c640df8a5e049406f43a993a225d43d985ff173e27241b4c57903d2172431542c786ea0e8c51a87b10e0a1d3203dc353075221642c8878f07ba01ec53e89c704720da44268be11a2229e203dc5910f161afc3c783df07ba0d4c0818d05107e211c4228ac110ae2fb456e883517c212d411c8a3919ae01ec38882c70e422604476825d18f6344e190807705a131ee09381251a2601e42c289da858f20d41d683ab02ce05a41538c7b06420b1c689c5851a25345623787c49a27276c02d87c508de162452b47118b221e2c3a58711148a2a02684c71113b531ee35f82d100ee01e463d407b9a0a211c4618add020615e40f485c9189218ac2a280490a0a117c03d4cd7932634444c74c7b82ce05a44ed8bbf8b0a1c443a544b593a225d425a89c9175f161466b44b597c227342bc8c1d03d227042c48691096921661a987450ec221645df89c704720da44268801120e2f8437888ed0f421e7c53c812304b617fc3748baf14aa31ec3c783df131203ec4048a750b0a18fa63dc7351a110da65318a9d10320da467c80fb13112efe53183dd19ea2efa42cc7610e8a0d4c46f8d05107e211c560885716262fb456e88c317c223b43d0879f04b61ba442c89cd0d1a19f432789ca90b31d1447682610de2049c092835317c21d843ca8bb5075a0aac30388590b4a22d4407848f18f605ba677c9c50db2294263dc5790c3207a463d4a51802633ba46fc6db17ed12e600d888087530dd451583a306a6341441f8ac117c233c4518404f8a5e1512019c8df009e0ffc2c8878f13ae0f7c4f180331369013e46f89d713c626d41d487cb0f1e0f7c019c977009e2e4401943a9936a278c1d489e51a1e0f7c4bb804f0c8a1484019c9dd0af600ca1d4c745136a278c4ef89d9123e15e468783df12ee013c1d480fd03d2172434f8a5109720542687c9e10f261e3c36486d90ed6343600e801b00262272671c58914492ae600e801b002622aa46fc9d713c20f745fb878f19ea1b44372876b003a006c44e41ed8f1e1dac3c986e50da228a467a801d11bd07764ad896703ba0ffc3e5878b0da625aa0eec95519c6254c1a9896715de20fc42b8ac112ca258c487895d17c228e44b68cf9129e041c0ee807b0b9207b203dc847102a20fc42b818b031a))) (q (q (ReplayFast.packedGroup 6 0x22862bc85c71b221dea22ec57b08ba117c22d89d911422fd2452c7f3114907660b381d9031536561cb841b08a5364e2bc8c3895a7171c5694d9191f6228c2a54d8f91f6228c2a14d7b94ca35ea579c33915e536362ff8c629b170f6c4c44d8987da10fc0d683ac99430c5c6504bf186a62fc21fec353024e0ff26c3c6f50ede1eba6c2c6510cc9360e18e83f708793606095814e91af0d4c5f044c18d8a130446b4d7f8a5a150a376c6ed0f3d35f64a58a4f166535ee49d8a3f166535e619281f1088535de0f08127029d35d620d838e9ae706d41d64d7188be116c2a14d6f97be248a6b6c37d149a0dfa6b5c1f10f9d35a639487630eca13844484047811a011a156c6b10559359e118828a87fb0ff41bf4ce194de0074009801b1191298e2ff87a08d23298c34849658ed61da44b2801319c135963b4876b157112e636984b89ac70c841454d618db22ae20f2c05f03ca054225cca690db2007400984b89abf1b4c4f34d5d8da6272a6adc7690ed6340a6acc123071d355e1f387b08fcf355461987e90c0607843f34d55880e10143f44d5387ba096411c89b89aa324144454d4f869e0d4411e8d4e988b0f9c6224d4f8f7e34526a6c05f03e20542670c9650ed21dac6704d4b83de10fa6a4c4e11a65351e1f78ce89a8b16f43154d43809601240a744d989b613642a54d4188ce11a43a04d3f8a0214143174d3589c6152a270c54509c2151a699c7c3115a175267cc45f08b6151a5e1c31d07d610f20dec1df037a052a43bc52f0bfb2f0c09544718faa1fa443b87bb0a5e15142a384e108e106ce0d881b30f4107ee40d81fa8ba3141c282879c88c3117c23088e6830b1d8430185fc806700cc4cd89b1030a33e42e84d2f831a152c03a846b008d33e621b8997074634cc3a74ccb934e34ba2e8c99b135206144cc835312a226744cb85d1020626cc3e5878f07be0db44b9884717da2b744618baf135615e40f485c916d631240a586310a9618ac2958123093a17fc2b68589134517463b083ff0e8a26a41a98951132e040c665897306da260441f884702462b0442b8b1315ba0df45da87a10f3e0bf410f85ff19f217442b6863f0a562dac4d545d182060db442388c315ba15d42c28589188626ac4d1805d00c2174267cc1e91a6a18fc4d54ccb92a226a44cb8103134e0db46658cf89a6b07a469a4d3d8dd219f269dc1031a0d06164cd8997030a26746998d398e9634de34a89ac9a6734cc69ac585135534ce4a889a902062b6c54e886b134e07d4683843f13661f2c1f3878b0f661b2436c86111a5f004c00e801b10e906161cb8bd9135900ce0198185140a29ec4b78a1d13d6040c6978a3315b6211c5f68bfd14ba2ffc0fa8d319512302c5414d2f872e34b65ec8a889a57297434f8d189a4b0d346824ceb90d610f260cc52d0b7a15122fec4030f4111d623a85fc83db11ac27f4185806606144fe81ed14560e5c584cbd914ed23961ef898883db07b453b488396960daa348c01311c90b6e1f78c1883db10dc50a89e3069a298c34a86d30f261e2c39a87550ed21dac2c886610cbe0fbc02281ed138e0f8c1288ceb003200740b2811f09ee06820f6c04514c60b6c123871f113613ac00d418580661a44584888303da06146138d250d2a2bda692cd251a531a5450c4d258d3e3492693c5890e9d34961a68d05107e215c4238bed108a1f4434a86830206349c18b8a5900c615ec5ff8287029a02d4500893f14ce290c12d82ef024606bc1cb868d07220e4c3f4845919b62a1c1af835d07ce0f7c545825f110234944c64d27869a341442287d10d060a2c0318a589a4b1d8401083ad02d21eea613c695145d06160f68185145e34645004bbf85a20b3c03e82ab0f721f7a0c2c1851a323434369878b0e6a1da43a6865f177e112c61341858da61e4c3c583e30e6a1da43b586610cbe2efc02284f709d6094438a871f00320c1c1a3811f013206140d041ed83da1a5446f8a2e88330e5c22c845308322ab2691ca2513ee34661cb874c977f1dac3a68cc5072e2ae65148ab883db2efc0f683dd145d07b63c981ed0f1e1b44372876b0e9a0e5c6624bbf82061b843c9878b17ee0f8439a8a0912fa197c3a5834d08d615d4682884715ba152c2e485851459220e4418bbf0d2a346418f89ca9a33040c34a8af704b22a7443588450fa21a0c68c828b087a07d403183e71a460fbc34f8a0e9a472bdc12c88450fa21a0c14580630f961a7c52f8b9f14fd2efe0818695177e1b6c3c585911a0e2862690c25916022ffa683cadb07de346a5dfc1e70db61e4c1f0898c9107220c5df8317063e272c4418d211432040c56d8a9d10d610fc1f78d069a43079c36d87930f160f843b4876b19be261c38f851d19bb004c66e4bbf9106040c68c81f51432040c56d8a9d10d610f41f787cb0f162efc53f4af78472272a441caf7062e0c7c69086e10f161cd43b4876b0cc2197c1188259153a21ac4418a13184e1c42690c9c50da61c7c3c587350ed21dac32f84eb14a1220e37087930f160f8439a87690ed6164433083ef049e091c21f8c191106337c4c3801b0a3a1c7a57bc10315ee07d46908c09142d34860818adb153a21ac21e83ef0f96347e369878a9a3b012c024814c9a332c6c50c4af796363464370878b16f61cd457b4b1b96362b6a68dcb4b087d307e60f856e9a33) (ReplayFast.packedGroup 6 0x382c0e985591ca316b430b4e4f81ea04043dd4e4d8b1e3272725cdaf0701392630685850ae1391e71d89010efd168613283f50e8a1d5c1a588ed1c762134480890d153a1df43bf879f18c62bbc27386eb0b42130271dc34b10e6212442a8e3b0879391634e87509c870e842c58c509c830e8470f4e3f8eb61dfa71ec77f0efa139c2df888a9c770df413d836a9c731d143ab834b1c760df413d836b107e1f3458988fb1c7138ee3ab884d109e2b3c4848e398efe187c6314e378d2a38d62c5874a9c6710f42218dd507e207dc5994e318d121d42717c32503ee110a494c92913a938b6346884a9c5703ec0f38c2d985a0dca694c399157924a669489289bf303c42dd8558925324a46fc4e29953a389e1b9836b01fe2412712c59317212dd63f487cf0f762414079836c8e1b106c5e2870d16c61ed439c81d316e9388e1cb8acc997b07140e48cbc9c23082c0ff84171c2138861cc8e1f8d3a1d326f5c3991bfd24a66f589290b162562494cdeb0aea24a450e8e1f18a7040c629890111f621244518b5898a7040c5d3877f1a0a1ca46294e1f8b8e161450b4e1d8dd21e9a70dc3f707f22cca5d8c5c717612c7658e877e9c3310fc5f4814e91ef23dc3bf4e178d261a02452c8a5094d2cc61b68b3106e5385647b862683671a343a8414791ea24045898873109235e46c18e17047a08d40a3836d0e4a24143e78d15036610fa0a3c0f3028e1efc70a4e1786e60dac07f8147120a385668a843e9c27018c1a5874704ca2f746fd823d046a30ca65eccbd071d384655684509c1f1cd43304b37966e23ba705c56f0ad6074c07081389bfb37f45714b21964218ba62dc5710ade316c39f81d5197d38162c484929c03193c26486cd147237b6700865e9aa71f543ef807c94331b841258a38941f19543a049b98bba156223cc479179124a64948d290e99048607d8120925326e44ac8d53141237b450b8e0b0d420e644ea89ef069624a42c8874b07ea2b8c4358a9d1a0a383a494ce0b073227bc4ea834b0d42354c5048ded142e26e44ac81f512522a543a58a0f0aea160450a81031a0a373c4238bed15ba230c60981231c0a1e2c2dd85450a9614ac50c846b093a197c314864f0bfe124c2b94e0b9c16266c4ea8d291aa628246f68a17137225640fa874b0b0228540818bff1a42200411887a5143211ac36986669a43040c6904e0f8b022852706c6950cbe13ac183c71f0e2a0c1c3814e0b97fa283a704c0fb1011381e38f8715060e31b2702c6d314312c0639887231ad926e64dc8a0f0d3e2c024dcc9b91436380e2c58a44937326e450a85971bd734a43a549b994321a543a689b90742266a4dcca190d2a125429f86d30e9a0e6c4f78a131bc2354c504868513aa37ac323872f0cbe19844dc8045107e12145608b7317c20fd42c84e01808a12126f5cd5314120e6c4f7874704ca0d2c4dc883f15822b1c5f0867107ce0fd43748a1f0b221ec24dccdeb06da26e408383e112f537fe349874c9bfb2d2c1b64b018b3a1d2a090c3731602202208ec11d001e048219fc20b067e11626fbc7690f192e5e2c08b969aa734a46f68a17142634644f789d50696354c50d874b0e9a0e7c1ce8959133616242c08a0f142a040c50c8df706de211c5f68de1183a0f7c4bd4d53952a354c6fcc84b1429354e507874d073e25641ce899b00c634644f782651bda285c2be89d5069637e40818d5317da30740a8897b03ae0f7c682883f108a2b043e88be119420a226a9ca13108e354c6f08a189bf70e0459a814c9bf32a546fc8a1b141e1a14574899a9bf328645098b27073e25644ea8dfb01f637e26fdca19164e0e744cd89d51bee34644f7834b073e25646f68a1714260dbc4238bed19f6283c4048df992f60f7c6f04df7846208e451c86e1137137d63448c089be71a7c6044c258b3230926f8c103130137ae11c8aef04b237aa6f7c5330aad37b66058a189bd725641a5839b13dd37a6473883e9aaf2b045638d569bcf14cc3a04de58ece1d026f1c1e902953786369878d17b6377e39a865e91831fcc4604ddd848e093c2684ddb8c9e19fa55dcabb088537662c88d1e9baf27bc3ae8a049bab0fcc6e9c1e3087d37462bc834b02062bf661c8afd06d9373e0fa8c489b9b2b041be4dcb8b022c125c1c30f14930c443d8402781fe2dec221802714910d0e1848342805303fc014815110022a74555836f00622fd2014c02700522e0a663cdc911920d846634dc986c605ec1e3434384560afa198c3430661371e3a5868d0d3e124a6e2c3970e9d370e1a583f506fd37062c2860d0ad615c439b853b16a62e7c1cc81d102711e9654e8aab0f492e0e5c1836e9b7f062c0c681b700fe1f843f44dbd8d2a2a226ddcbed1186052c637862a9b7309945f086731b6f1fd44284db58aae15646d9c043090d22362f1888c9b630d741af84629b5f0d541ab87ba9b5b18345824dab8e76156a592cb250f051bfe37f87b09aaf1d1c13286710dd2355c1be4da995de08e442287d117b9367619d83db08a931c663886f91b39369e56f836a9b4b018c342874704ca2f7459f8381051208ec1908c329b47349456f8b669b4319fc33d831104e5367e57f814c9b3b15943da4d9b8a4216643224d99875a035c1d583ad0d5a05bc40888909b2f03f40f38bfe9b1f14b42e08d8f0efd36464e483db1315)) (q (ReplayFast.packedGroup 6 0xa4e49289fb16ce2f1c78b89ee833b37dc49289fb197a07fc5e2820f0326067410587790b763c9426484d30bee0af44f7834d16ce2404424829308922b32149c6f7099211441b58293056a1ae43518e8a852708c437b831505be3a2c1498a011d9219445b242bd96be0af41e14f298d3e1a844fb8e9113313c9e5558acf1d113c966fb8f1513fa08244ab820f13fe15e42dd8c529e471c6c38b869f0a511a8e38d87170d4614a2790c5db0bd6331278fcbc7120221245748e8b06e53c765558b8e9e370d0422c4df79bee281278cc6950cbd23ce3ba88f29e2f2ee45034f098d8e19826fbc5e10bea3c246fb8cc49e2b17c42ef8cc49e270d8c45b4f0989f23c22633c75d18ce2b7c3c04f1185660b7a787c77702fe0f1a786c76d0f1a1db436c86c9198a3c2e2f0878e9e1317843648cc49e0f1b243c64c918a763242549c59315253c163f687fd02553a6654583f514012ede4b58a67148624fc54489ad028e1dfa586c35b0a662c646e58c1f00a62edc3bb8b0d0b5a0f341168e988003000402d80ff02560522781c5cb0f053c06031814e9dff08f411a87be8e031a0433d87350cae2d8c380827290371b543638ce083f3206c0fc4b35966a0dfa72ac6f90b5231c432780111caa19f277ec3e707d21ecc3b989289df72ecc5f04ef98a662c1470581d31d6e003c09c4ef79b7a1d2a6e1c7451b853bd637e87169de70c8c6194ef1948a124a69ec25b1a793bbe1a583f51bf93bb615c86cb0de61af2775c59b18a30e846284ee98e961d3c773c6a1074524e60bf89389b571cec32f4595975611dc2ca8daa9dcb16442ee878a9c1b1b54706487788be21da06fc0f501bd060600a8180965314cc5944ed98ee61dbc3b8871088e333e423841bf9a7e06fa6d4c34b1b5138461ed8e109ccb01347324b0188be2c0254bc747152d36e63a38db883bb14140ee4e998e763b62638c68718e1331e1ea8cc690ef012c43b4d7d94e235f273ec279006523e61e888f893430d844d0468b8d163a626e3c6dd1cf901be34f806e9b1f015c6e34c7b8eb6363a475c91511d50d661ac8c7a81bf0d5c06f41818eee06021fdc33b07f53a0e36a847495e70f6c5794cef8db633ba6aec6d31d05294636d8d5c94272714528471194261c42747c7751d1d381602b8e048927015c2494ee387aa06a40d1808d02f621fa770c43d08860fac76fc1f70f9d0216539801301093b761158274858f0d2c08182c70701209e413836a9db70ae41e54bcd81361c0a3ecc6d10f190b663ec88ec85af1d741f48bcc8307175c2f1801c810b29cc00e801b10fd00de042800f008a00dc16b82d305b20f1c06684ff0326060a756c4110796089415f418183020d8c00c800f09a623ac75683ca9bb71a2c6ed44218ef200cc20783d308a50b0616082e2882f105c65f80a684db0d6c136842107193b662ab85590086038423448a5914a150a76bc3df0bea1e4a14fc06b053d3b566e58c1f098e16b46da432f88a2114c1978cbc9da70c6c7524ed18a2a07dc3184ecf87aa05ec0d34ecd8a2a129a765c7570f393b2638b871d09de03242944ec78ee610943d84ec588b2114420e8cbc9d87014c760c05507253afe17183e49d7b317c37c8ebb8aca1eba75cc7210ef931f65558acf18f93ade2ad855909e6121a75ac05300aa0e42135c35d04d53ace2358aab17e93ac635f865e8d6715e41a681030b8e1aca377c74307ee1bbc3cf4eaf8b761e3a359ccd906e10aa615486b29d5b0c2c15f4eab883a3aa637e87b09d4f143c28687ae85db07dc21c83ab043a0bb455b4ea58fda203c599816f0ec60eb25edc6d317b61e3439a86649d4707d47484ea181fe01740a84e9f8c161dc43d94bcd86a62f845e6877e9d3b171c3bf44898072122266cc8470f9a2b7447d8cd884ab003c00c82549d37041c07d8966989f1d5c6274e998c9e093412284650cfd337654e8acf06d61cac3c04987930e337274bcd1f1d2b16ec62a4e938a6615fc2f28db4999b0d343ae8ccc9d23018c2be81509d1f1db43bb8ce0861f0c2c187822e8b0f135400d801d08ce119430685730ad6161c09c4b47803a2d1a746c01b0026046a745c9b7047226625a3c01b002613541b28d408b1b16345a34e89986a1dea71fc41b08a1170e2e18e3e8e031c0420e87b0837f0bc4318862b016e06fc3e74e878c1a15aa742c2f305de19c207bc0f706d93a0e3438b7c9d0317d436c8790997b082c65e4e7f8de6195433e4e7d866e2fca65ec1ff014d221e20d845308a232f44434e7b8c1a1eba68dc6f90f5e07543d84b8982f216e20a1cb890f3d04fe09f81431a360db273cc5810ea139de29985810ab139ce1f883f30f921f5441d8e730b7e172c44883271ceb1d64360877c9ce71f5441d877f0f061d643ad8b330d860c9a738c1f5088539be2c28dc10e961a4c35284929cdb171c735c57918a5240e631890315c539a6350874a9ccf16fc2e588389ccb098412e8ab69cc7074c09c4df986da37e43bf4e618b8e314a72fc33b0dae197c330871f049e13ac2424e5d8462198a72dc68d1cad1c66306856b0ae21cdc29d813903a21eca254c4a90e31030e0fa80c18af2171c315406f8b32148425984b7007201bc06080c31b36190c2d6842c9cb30e8c3a64e578df20f2462f86810cae39561878272967b1e8459e862a9ca714cc2c08dcb1632) (ReplayFast.packedGroup 6 0x23ec4238bed13fe255c10586b30efa27f435f82bd061a0b940cc8e76857b27fc38d87170e921a7c794852901e213ac2af42a1833a020c104820f124a27ec65e81ff178a023c0ac80c112ae0b0c11889ef05d627fc4fd89f9124627cc1ce89d31332094c1a686950542378438b8a051bae1ba437e86fb06d6281c501883f108e1f343a18b1317da23ec049877d1cea2d9c0c28ecb13fa1b0c2df8b330c3601ec0788e768183020c0ac808f041e27ec49281ff178a082c0ce89d301820e7474582a114020aee34a86670e3e1d2c27584b10a510a864f7834d0d7e34245028dd7177a0daa060c08313f624940ff8bc5197a28041fd86d7061a0b82049c5c71b45023e04189fb124a07fc5e28451010624944fd8cbd03fe2f1404789d3073a3a2c04983c30576082c15e820f13fe08244ab81d7033a0a84662877711d62dfc78683490e7e28141b58939108e17fc46180c113fa046473b42a1810627ec49281ff178a32f4047809307860aec63582a114010c2e38e84ef0e2d0a8634a86d50e2d024e041892513f632f40ff8bc502fe024c14882a1057f1a8c38b42a18dee0c3437d8cc51402383439a873d07890a4e249857285231dcc75541ab825632d20acc083124a27ec0ff8bc508a1024e0bf8093198a1b5450040938d8e2802047c2b3078605fc0c8809305c9020e0418d9d011e020c19d819d124a27ec5af8087034a2a6c0bf80938dba1b2c662408f833a023c0d180830352021c4f788df140a274c6eb833b124a27ec6ce8165069a0f9c0e683ad014e216c42b830b0f9a23d41b5877d04623342047c083033a237c50289ef1bae274c1a680f115b60cec22a883f10ae0f9c1d583ad0f9a23ec16189f913e61df414984e70d5a168c2604083833a24944fd89b7011e0d1404181a302ca024c5038bb908aa27bc1f38159140a0a844cc89d3047233320acc19d0b221e3a049c08f033a020c0d4808903460d143ca8093140a39fc22a8cc502fe10d2049c08f033a020c0d480bf0e261e54047819d010606a404481a3068a27fc150845508b210d41de83b7073e05fc4e98957198a3a2c14889011cee212412c89fc8107023c1a28459012628144e981ab140e03c40478345033a115421a8083034a038c0bf83b9077a0edc0ac851f0a4e33144ff8291120221241b9839d1d150a465e38a010b8e19446f389fc845f08fc4824159868a03340ac80351402047c45b822f1c4a01ca117c653048a0a44117408393a606ac047834508aa10d45038093140a03c449280890106065405d80bf14020c5435f86c71782331448081810eee245442488b71d5a0f2c1b9822b1d161a6414c41ab81262814078808f068a067449289fb177211544f78dd707ce0d3456d883f0f9a215c47d83ad02ca069404480bf14020afc66281ab0d7e0c5634a871e835706ac3c042bf8d8e1bd438d41ab8ee206ac3d686950e3906ae2dc86410a6a27fc2e389fc81270674686408f93a60afc4f789fb124a06ac5c38a070ec20c5422383e7011e03c40ce834d15b620fc42b83ad02ca069401d8093099213f4278871b0e3e361434687028357023c18a80f1033a115418b834113323b1400c801113a63a2c1b98a01108a1f440d5840b022a16344ab89f70b1e018c5a0828b0d0a280a0d5c9b7011e0c5415f89ef08aa3b140ce89fb124a2f140088ec9140a375c1a089d31402194c74581ab034a024c27b84fd1e31102e1cf811e835727fc07883730f9a23ec4238add17da20fc42b834d13f624945e281ab068226644fc892313e605940ca8179039e33341d882ab054a102c5038bc711aa171c2df85cb073e1a5435f89fd1666255c5d5807b0afa27da205c9fb124a2f140d5843713f227cc3ca87b51cd6102c384870f198a217c26b84ff107211ac23e854913f93b263c98e7f0db23314049817903493b161a089fb124a2f14047819d14021a5476288b704a2038c0d2809309ee13f43334ec58082010c01d8667034a1b1c36a817919890afe047819d124a27ec5af8a01057e115247cc5c70a950afe5e2833302ee23e40d2803b0126132427b84fd057e194c1128664862b11644fd8925062a023c0ce8bc508a607340d2803b012613dc27e84f114020b4634a8e070cbd023e0ce81a905a213c427e808f09ee068c7628175116e280434a86530cbd3b1649289fb178a029c22a8d8586261c6a168c19d034605940d4892513f6024c01e82d1178a11541f38b5f13de361450282a113a63a2c6664d8593f62f6c50042d1833a06a401f803d034601d40bb8179039a33144f789b708aa0c5c1a0899913a63a2c1a68aef108a20d416886bf1b0a280273fc6c90f2539ae37a87b4833b06744e943159d8a0c540ff8bc49bef1e8417f879c996b07cc02f814e96cb018c4fb431588b2114c1a28b86833b06746fb85bb13fa0c543518af912ae3c8473589fe8d731cd43d943159bee0c54351c69514010c56264877909a630242fb42a1873a3c6a0cecdf70b763c541508315178e0674480831706820cec4158e8b133238945ea89f712ae018c141828b04b61a0c3428e7f14050c5649289fb140e2e1c15ac76f19690a861a2819d833a11641ce8999073e11541f38df71e2a179c3bc85bb124a27ec14982a1177216047298e251de10a86480884911ea215c4f78dd7069a2f941d5836b136e0a8411886cb05c1)))) (q (q (q (ReplayFast.packedGroup 6 0x3c46838929150e2da424883a71ca60e24586427d801615e42be857503ea18643a287430f2a04ec13e83010b761c4c3e6886d0dee2b8c49483e70ea11ede73b8111023222dc2328b0c8ea328045438a7714b2124458647138e4a1c4c1b643018ef209e43908bb684fb002c2bc857d0e861c8413e8a6b148e250c53c8a5b028e14cc5e385bb152509f600585751681002e0fa874302761c8439289a70462002c13e83010ea22f5c22186bf10d62a741b680f10e2628e43cb475184fa002c4d3823903ea1d0c3db8a8d139a1e5c0788d0712520f5c3a847b784fa269c3db8e2d14ed1ede11c8231147212f652886d7139d0c0613e800b134e08e4118874302760a0418080f10e261e5c25e8a3914a2217a25ec9a7001609f4140830101e21d0c09d8713097a1e5e73b8a788e2703c473b81cc897b08e41188a390d7e1b5c5e089c3137a246c3898900860307d43928c4284fb269c392827d0502373a13ec7251ce221ac54e8d048017269c0fa87230b7609f4005810302b222a445188730fae22fc0a8862b0502278213ec9a703ea1c9407d827c801707d42dd800b055f1c8458e877f0f322b5a005c5bb134e07d4392800b04fb310c1b6828113f5002e4d3823d046a28f40fa874501e203cc4d0800b15c6110c1fc8799050218ac46387d71a8617f40a7400b846a08f411c874510d621b44378871153a200c4618d431a7e18c431587b700161f043cc87970c06224c41987fd025632d40a78b7500c609f41408517060212f41574a3d83ea1c843928d0707de1bdc07880f310d221b443889a110ae200c46183ad1a8618ac2d287c10c06203c0b749a783ea269c4414a29940a27f42f9897893f7211c3e688c310da18ac4f0c7990881220e392888308852716392805b01fe30ba4d3c9a703ea1c941b588470f9a230c4368ae30f32136e31584db0c5d269e192831d03ea1d14392836b108e1f345f688c310da350c69f8ae307f21e6468a87d50c5e1fec44985171d22018c0798d80934325fc51d8b97149523ce53d89910be2177c67048eb8be617742f7898691ab1db43c7485f9cee29ea3a8c76d14a21e42389c84910e61c94571836b1af2360c1fc823d046a2dd237bc3ef087d1b9e1ad83908a1f11ac72e450d87321d42284c3d30f1904160828372899b3bfc48280f906d90276534809d0a12143c34a871489971cdc2b9443584720dca1a3c31f1ce10afe0fb87c8814b09941bd403b849200ec17440a386a60afa04ec0a304f21afc26584cd14d212e436b881b0d2a271437389fb013a10d4539409d814a0274284850d0a1e1ed43a6871d088e0d1a351c31f0d451b9e34a8279014a027468c86f68147269c05183370d4231fa261c41b0f69028e05189a687970c8c599438386960fd451e40a38e2629bc26684c30dce0f2c35f8a290d320294051850d0a1e31fc1c18e21062e27ec21786a30f6a29ca389c4cb099a12e2384c1230ae51bde284850f068e1c72359c399052d0e0e51480a5013a31fc18b83471a5227ec1c186a3979e2b445e04435978224044248c8113c10f2e34c834118fd0e0e53987731d4d0cfe39d8572848b194c122432f87a20cfc5af832e848b091458b42dd8376052a0e6ca77020625aa0ccc38307aa005c15b82dd03320cac0e643bd96962aba121ccc90399066615b83d5002e090c0cc83c302ee3322121c38307aa0adc16e81cd8dba0b920ccc01716b60c5c1f383cb07aa00440cc82b705ba090c0e683bd034a067c2dd80f1145e279c1048cea87070f5400b801103320adc16e801d11e605dc21a801700220664365801c86f70e0c392837a8b1b040c2e385790ef6240447d884911462e3a2a4cac11626370c27ecc6f0f4111ce1cd8be2886735c407c87ba87970f5400b801103320adc16e824315121db40e642dd802e00440cc83d501220b744d0430f8eda2caa121c247061e0b9a0e6c361056e0f541e283cb039a0b7400b80110332332412184728817297c4d98ea312e1065e2998581032d0c3e367840a85bb0adc00b801103320f541b08091010e00745af8ba30cb223cc3ba81cd084610cc187831305ba1af2121c2b7002e00440cc83d506c2090c6348a230122007432c88f3061e073405344f18dca1b4400e447385ca1b74470440b8dc600720cbc017002206641b081970816007432c87750e8111264f38a671486280454385a1145d065e15b8017002206641ea83610892065c1238653061e11cc23e801d0d9e23cc17381cd15e111ce32982470aae19942f886cf0039065e22482b7002e00440cc83d51d6e11cc2ab85f1032e23cc00e4473856e0f541b080170022121c27a84f309ee308c172822916b606941de874088930adc00b801103320f544d083c30be202440bb855709ea10d666482e4881711cc2f8855687f71d9c1dbc78d09f21e3a15fc3ff14790af63c7878b0dc20f8a150c4c918f1082654e8acf174e0db20ffc5dd0bde3312082c1051209067630b8099039201c40af419987aa05fc3bb8915173505660818544818303d4027408f88220f0a041c9d313f6020c1058925011e2d7c4f78b87140e1d8465e8313089208244ab81ff178a067415f86bf1a1228143be890110922b3469289fc811f067404181d70412083c49289fb197a07fc5e2808f02b2030415089b7046227bc46f8dd713a60d34502836b0f9a) (ReplayFast.packedGroup 6 0xe645038747151e1a4c60449c5800216443628a85057a27443928aef108e2b744e28a7d1516301c52f88d90b76347a4e2c5910bca347c54546c580021c8c3628a91138a26cc1cc8a070e8e37445478a7d0d26212a4e2c0010d8a0af44e8872515de2a4c3e68a0710da0e5c1a38a348d8b000415e89d114e2293c4a587230e4a16443628399073a281c51a874703ea2a3c3498cfb0e96297c2ba858114fa040c6828c551b9e20fc42387cd0b7617142e485bd00c2215c5f6886d0f1e264c60a888387b20de4093812512523b4c21d46c58002164415e89d114e2293c3918725136608e45778847108a2fb456e88350d8a29f4081857918aa138460c8b6b00f616ec4c9878f0f160f7c1ec86bf146a24a418f81f5138a2efa362c001057a27445458001110628d41cb8a070e8e1b145474883800226cc11c831f03ea220a15ec001057a0e645038747151e1a4c3a58c090b022a1453e8e6d152228645454bb78afa07d442387cd17da21b447d8e71087e0de47398061029d2b96125864f15c90af600082bd072e281c54983dd0b222d52549c0010e8e2a3c680800115221d1c5478723150a374454942bd80020af45c78001151600042c88a91150a39b453e8ba38d2a212a15ec001057a2e8c5484bb1971e2a125d1c00117462e3e5c78c08974700045428e6d14fa2e6e2c08b978e962e3e34a8a8a952729f43628a8a865f14cc549409d813a0cba0ccc09d0331090e04e824289e302742784183813a060a0cbc09d032d2e1e04e8bda970302747464587813a161a5a3c09d168d105e04e841696ff02747084b69813a316a386c09d0e192d7e04e8cbc8833027420c4b5b813a3782198c09d0661004e04e80128037027400d4b4f813a33d2556c09d15590cae04e832a91c30274470401d813a007258bc09d16b510ae04e842a961b02745d14af1813a2e1a568c09d17710e2e04e838a955302746644a99813a2f12539c09d1551108e04e842294df02745af40a7813a029a205c09d15310af60008a3502761c945aa83d707c2264c07d836d108e2fb456e8a6f08162a1454580010dc2301c15e8aa314be16ec46c8a7c881703ec000813b0d3e102a537cc09152a102c54244818dc61202534c9f10e8e28c251ec9790e8e263a514c77306c231724fdc09105be32ec02081a88abf046423f855e8903120433349e1813a329400d801309aa3502187c3d9061d266e2ab80430ab1217e2ab855916e636ca000c7451336217c0008a0490bf1d144cd885f0b0227f4081858513fe15d43918721176100064cd87450e86280c00089991bfe1d144cd885f0b0227f4081858513fe00044cc85750e461c941ce89f103ea34ec494876d1d2e28024cdc743133600044d786a10e86266c00089af07321d324cdc85f0b0a37ac4cd885f0aea00043918721135626c42c089a902062ec24cdcdeb10be15d400087230e4a26ac2c089a902061a3468c899d03ea34ec4cd876d1d2e26b24d3c9f1010625e24d0c5790af6295a48dc72502062e0446cc7230af60562454c0c501960a7242fc7450e86217c44bca451405217e0008743148a26bc421c6a10a1903960728361116d209e349868913591ff639287c190860daa13ec6550eea3bb2000c27d00021d143a18e2d1406388c51847978e4a197c330846b0462129c618836a8d8b1a2442544df8bb60e9e29c893884fb00043a187230e4a09f45188a2b148a15d42c28a2d145e12445198d5d08d60e9a248c1030b8e31da13ec7450e86137c3a18745092209f45028cfb13fa040c3468a010c9e397c60489ff0b8e3c7a248c27909be33ec248827d07ba0f7c4fb8e8b12f21a34604812113fd137e501839717b22a1a248c09d04fa1a346f08a0084fb1a3468c414781ae05bc5a7812a8003027424880010e8a1d0c392827d092a018c3e0853f0ffa29ac4a18a031502124c2c285330c122c640918053026a209c0a384df0f2e37bc1b68c4b008611f423187cd03e2077c6d88653003a21b447d87410d4e1dd46c18bc1178e24a43e484e71a8e236436241478e8600043fe8a811286291c53587c104fa018c24887210e4a16ec2f3877f131e051c419c1e71899209e3a18a868ffb1a3442587c184fa124400087c1104e29d453f864f0d121ff2413cd010f811ff63918725020634142bd88470f9a2b7447d8547178211ac75847c180021d0c389427d80021d0c3e0827d15011f0600087c10b0a30945a08a588f83295c53f85891681124600084911a611d46078810310bd1246000874309221c4e5408c090c5b1a5454344df81e2040c3cb44918922000452285851aba29fa248c0010e461c942358a450aea16142c08a75074f2fd445488491a090c062c28a8284fb37cc52d400b8e4a209c1454001801615d42be857900022e4452a400184fa002c2bc857d0aea18643a287430f2a0c042dd8001092214cc1d3449189a6177447943a7945212442f98a8d074e2972000c1f50e4a03ec6fe879900020db41fb8239047a211c3e68bed102a230c436818d0c5a110c6bc84df0a020a046df804b0291000639280fb1bfa1e641fc800b0afa07d43a2836f1106211c18f832517da2054461818d0c5a137c28b8897112a1fec3f0800100fd1246514898f13060e9e2488c1e86031d0c30c800b0aea15f40fa813b0a660c045228a5a86031d0c3ca8a930ab2)) (q (ReplayFast.packedGroup 6 0x2dfc20c42bd857a00042c8878f0b761e34005874d06021a2c3828c8516c6246c62544a38b222caa1bcc00b0e9e0de415e84a286f3002c55e83788da31e3c36885e10d2120ce1f387b286f3002c3a785750e9a0af4180837902b220cc7368a76906729644d681f50d061c940318c491066329453d89c713121d9c1f0868b8f1a1e3c38286c919de16b43d743798016349a180c00115150af60058bd8851b002c678415980162b32076c1bb029d002e0058399051a002c1cc81590e46040c3928d05108e2b740768d930f9a23ec3a5857517ea11ac60489ff0e8e2a0453f864f18fe197a076c00b073203b4146c69d0d2630c2076c00b07320de45db872502b234144238add02062efc15e87230e9615d462a8bf50b7611ac604830113fe2dbc3a38a8114fe193c7008663051a1a2c6ed853b0aca03b21bcc00b073a0e6409d8ee700160e6415e839d0e4a056439181030af231542dd874b06f23814634876716de1e3c53487230e4a34144238add16d628f41ec876717da30540918c310d9a1b7c5a388838c222ac21bccbbf00160af41ce872502b23414391884715ba2dac081857918aa16ec5db8bf508d60de4519897d0ece2dbc517864f1c021b7c3318ab9051a1a2c308853902fa16e21bcc00b07320af439281591a0a1c8c4238add16d6040c2bc8c550b762edc5fa846b1832138467c8bed1a3a30540fa8dcf177a2a243928d050f9a21b441f88570ece2dbc3c786db06f201845338a011396220c4c643798e4a27dc52989831382049c1bc812507b210ec494831b06463a925dec64f0cc60a3441340ed8ece1b7c6f2801b01da16e25dbc6a515290566005839d073209e45df82bd0e4a27f45158a61126e28ec62586930e96302454a8a7514aa07d40ac8a7b176e0dac1188a7714721afc75c890110e610fc1f38c7082b32efc005839918961a4c3a582bd0ece1be468d8c830f5e0cc475e861106161954348400b801605642ba87230e4a317462681031a0a211c56e8bbd187230bc63c4bbd98ba05643a48bbc98f3313408181590aea1c94682884715ba1c8c62a85bb18ba04ec00583a3057a00045b58a890ece1e3c1ef8cd6989b313462ec13b00160e8c0ac87490aea2efc15e87230e4a31e4625810318aa30242dd8c5d18d2171c65aca810e8e27fa62ec767196a184462e4cb58ece1e3c22287b298f3193c09d800b074605643a48bbf057a2a54611c6f918e2395433e841d179f088c139479790922bba005c00b135a002c1cb8797145d2ef66048a7e8f2f002c0ac858514fe31343928d05108e2fb40818ea30cdb162452c44a38b0a29fa005c1590e9215d45df80010e461c9400589a90206315460485bb135639b46ec89b080172ef41cb81590e9215d45df80010e461c940058a2b0206341462a8c09108e16ec5168add1bb230e4519400b8e9215d439187250946040c6828c55108e2b745fa846b0f2e171c2c485851502295c3428063194a272436b8c470462002c33683170a221c7a3cbc725094634144238bed0e46040c2ba8749057a2a5463c8ea318460c02251c7490aea2efc15e8a7918122a5453a8a5500c61a144198989194a271c36b84a3062e1c5c38f86f50dfa14443cb86530cda08c415d80bf179d19b6342872506d6211c42288170fa21294336828689471a1403181f51ce22aec4368231104a2074623828908d6128a652c239063e002a63fc6bf1d7131e6391872514ba308e3b38e96977b193c0ac8749057a1be433e838718e1209e37c867c82b31d2c0ac8bbd13321d1c41389ae977b04ec0ac83a3177a29146184bbd886e2efc15e813b0e461c946028b410926308c38c80631896040c682857b108e31545f68add0b760534091856f0e6e14e462e8c691b262ef43a38a8098d32a343a38a0498bb2dbc3c786cd0dbe0f4c5a34c4b93fa1d1c53c41598e962efc15e868d02b21a5453b8e6d0d3e124c53f88d98c1a15ac2b8873707122e7a0acc74b0d1a0af43918725165a3134682884715ba1a7c77b84930ece31742dd815911b215e46254c5d8ece2dbc38286c90f5e316e30884b8989b2efc53b4b4d87c22d32419c7251065312e52b860d173e0e242b84bb98b022ee25dfc581177e29143a5813b1c4a1a542498a93072e28ba618ca87185f1d1c5004c258bde2ae2611ca2514b60e5c3a389f697c7179442f4bdb945a0e5c4ff4bbf8b022efa5e7c9bf0581128e33684a2977f10dc09d8bbf07323ba25dfcbbf057a2914712849317b6268c2998b190ad62f3c09185ff0c1a200445e89ab03ea15f40a5862b138b03c44e24bdb9c4a124c5968bbf057a14cc58c856b179e048c306880114b2018c53f857d03ea053a5e7c7210e4a2a745678df884531544333865f04521cf4328801b09aa004c6a04bbf886e04ec5df83990b023ba2590c1f5164210fa5dfcbcf0b020af400087670e961a5421b813b074638945228bbf09261ec41c48b18979f160477b4bc587921be41c38680977f1d2c3b38e250dea1c143c58ee50bde17cc00d8b810026007426a84671d6d2ef638c89fe97731d2c34e86930d4a124c549c5331df215ba527c76707c22caa50ccc8515ee26524e2c5bb1ced1b16731856a857b000439282bd13a21b145428a19136608e457789c5108a2a4c3e88a07072e28d418f8a4f0d063022527c28b1516018c6038a5e9433) (ReplayFast.packedGroup 6 0x188421f4d458c023512735c113021a007a40fc467103d398e295872914c7298c2b94e5d8f3e1bbc37581dc9c230f845aa86db0ed21dac3c985f5177935ce36b8aa905d134263b68d0896b32a745558b5886130c7c6b941fd86123b720fcc1fd033d02be05781f89c0717d4042422b8456380a651c01502f6328c053422b872a08ac1e24e03872a0f1418482749bff0c7c22144a387c2128a6f3c0d102153786124889a83d70c9468a41db83b607ac3e741059dfe04126edc6d714fd375e1fc8dd2820b04141b54db389e636526d1cdf716650bb655a8adb087a08f41764d9983c618aa6cacd5d0da612140228a389b0b026403848899bee22243ce4d73887a21a44358b13153a2ecc5774d17863e345a5a5c239169503563ab85c70efe240442488f516260dac1b980d5069e04243dd87bf0fd234543018c6285db03e41764b4b956a2d2c6a3485b8ec20d341f783ad10b6215c40c87cd10d2241c1b58d83087e061477f8ede9a1b35cc6cc479983ea1c842bc85c715a61e6458e4a0f8ed2283a67ac6c7198933260bd80ee8e471c8c3d9450f802600742874c0f817e06825e4c76f0ee200725d6c48317912da630a87b48f2f1dc465247238c2a029a286c51f068a1c7a20cc7731b910af61cf8bf880031434000858b175a00060008b690e460e5c3cb8c0f08321d3455e82bc981f00045b48dc50e451e5e3cb8c0f19912da66088b68984714442534b6996d233d4344864f164e2d0468c839d0c4616046114cf580021e5c6784c3195221d145024be795221d0c5464797873e0e5c3cb467b8f5e159433d48418ee218443d740478226011a286c841000230c42868e430e47255c3a3896c8a1b30c4349850d18062da2287c01b11891436618869300021c8c392864f16822f9c60485750b0225a44b3850d12de33e42e3850e8a1b14346188b410c9e1a4c3b38ebc9863210467a8d0d0b161d2c34a8c309b0316ec2e68e77022a25f2686c8411a193586009801b003a2202686ce0319e934261eb878c8b0f004c2c34cf98e423a7267ac00112ae0e8c3a38cfe99d71d9c3d84cd18e2a032c38b48419082210c6684cd7999a1d4a668ce2116d121062868841197b2d4c2c28d8f11b132be5e2874c908321042864c5987361d3a420c84110862da6000896a9083210c42080010e461c84392895112d225bc34a874b0aea16044b385c70efe240447d884911460dac5778543046232bc4a948418002210c4b588430f2a000459685750b02259c6ec88410b763a6c4a785e10bea1a54369800112a21c8c3928b5b07c2254c577884715ba150c235865f0cce19443298b9290870e6c60742ed83c60bb2287c90111f62124451836b0a1e150a286c50d108631643a187451405210e34680011c6a1e5e4b8874512ad14363cb850d197a166c421450d873232f42c5813116d21434666c6930d4a124a65ec0011bd63322622c43d188a0a0a3fec1ef1a0d1e5e3cb87fd17f20004664858503651ff63cb8001073633242c28b4112d51e5e6668797181e000465e8cc88f2f3334000839b12a225a44b88cc912de25ac0008b410f2e160451c89670462171c3fe4ccd999a1d3c2c58ccd0e9a00043468cc8999b00041cd895112e2256c664896b148a160467d87790e4a1b4c6ae8a39046201141b584850f9a2dcc279886d0eda24a473e81d70ded32f6346800112a225a44b8896f1cf232f2664c9710e8625b265ec9670b8e1ff4118896b14721e5e00087250d7e1b5c5e089530f2e2402652c6110f65175e0ef8b748307175c0c14c7f97da052a63cce6d129131de2f085f5198931c61d68147836a051a634ce0b0ab5317623e8c4d8ede24d2625c5ef177930be0bf8bbc960b10941ad83948bc714fc47588f2842f068c0d381c5017a085a0c1c5e30afe060c009801b08ca2c125dfc57f08fa37ba2c1c5830c8529a62f48a68977b006c009801d003d2e4e009825088fb120c23e84d5003600742314b83803600745bfc013111d2cae2f78a698dbe2dba51ec6530e811b8e23e86e30ccd157e2f8855e92371be473d488786b62e4a420c7230e4a3a546ec44918ece1834299857f0bca2ca42b6899b0f1e18fc070819b0235105e3b9841688430074285441786b61d021bcc6c91ac10c462c28e86851b014c02b856e82b310ac3d987b10c2a1bf4053400b910e2d8a000c00100161d343a7837902b20a344208b53145a2a043a389ff08320af470f8a7e857b2ac43b3831082b30564146837900161d3c2ba874d159a0af4210849108322af4188c41b15621ce43b98eb5071e0e342b387b50622105c13a8edd068a088c3828cdb041602f475f449198d2124462544219466124451542bd80022a442488a7c82b3002c55e891b084200042c8828d00161d3c2ba8a6902b20af41ef8ab1189628f408185c918ed2ac620d87b30ace0e3c1c9835d170609d2534c91b08420a34005874f0aea16042c48a5b14aa1d1c0818c7713ee172420c83df1305246e00085910ef20de4005874f0aea04ec392899d159a16245158a25020631dc03185bb0b9231243c7897d03ae0f6473e442180020a341bc800b0e9e15d451a8a8f0e8e281c566858914be2af40008a7d020604ec39289b300c631dc62485bb03ae108220cc41b1b2a114406384190e723ad41c68303082d106620d8b630f66221c2b38ec08603))) (q (q (ReplayFast.packedGroup 6 0x14cc0f7843f10d221ac5608a9d1b862abc09180f10ade15b473b855b0b5a185c04c81c902be00e425680708613195c35742ad87ea329c56088690e961a546a5898c83ff1a6c5d540e5855a3ac4500876d0a662eb418481ff1cee043c0728a3d116d0c263b68651126a1abc78942ad973225e40f7889713e62e644bc8923087e21ac54e80f7105e21a442b89f9020a24342998669061217fc6e58c91092611e445b82190d461abc4948761069a2d2c1d5879f0dde0ab2357c36111951a8e3298a0086130c243d089b70ec2294468489288b432b04589837f18de318a1bcc1ef0b9a2b5a097c78d0bc20de2023c0470b16309c3a54047808e162c69c404f81f2013a023c58b008e04bc2d089e307ea352c4348ac1194e1aba2d0c1ef07ea0ef4219cd110e9504be023884313fa210c4fc89f3124604bc502883713a504be4e981ef020e341c68b8929025226da023c58b008e04ba176ca45131d04be596898c82531db41eb8b54808f0bb41fa8433008e29ec3ab812918c61e7c4f1860114f6298451d83f50b4238ec4808bc1178e1aa42e5861f10720b6446d82610c0d04a61fa890d1c76278a023c43305da31cc2c58047025227ac1fa85ff19221d5c2e389e70d2a24844f486a30dae28e40978b7c8d4726d4762877e8253180c30085050bfe27ac3ab85c71062279c16b8929192204ec0948ee9109904a64ec891f07ea2f840528357024604a42b687f90e7614e46d78e830042340c44e86a7033220e44da86c30d4520c64ec891f0cd217fc1fa89dd092615dc2b8856b024614ac052884d10a6213c55588c31212150c768846d1cb9011e1fa834b19fa343c4e789490c0618042ff858b1922011c546868d1512193c25e86610cbe04be127824708c5011e2ff8c9107ea0d2c67e89cf0cd2329c4278a891212011c494876110621e7a023c94903320f54464808d049e011c6b98493025e15c2687c3f51c8d31ce176843318e6162c77383f51d6a23d44f585c7178d31ce6a383f5069633f44e78a6d128e292c63989290332162c66488c91512273c36b8d0f049e28e45464d4787ea38ec4868c629a1f1a543348ca7109e242463187a11292273c25e8761125233241ea81991192023412780470cc235cc249873b025e15ba219c58b086623763a5885d8d2a29da357ca4514f119361ec876d0f1e0edc3c685e10d921a42219c2ed0b1610cc326892906a60fd43578ac110d2351c42dcedf136a2d54399cd5b1a1d1abe5f08ee68c9b10cc1ec876d1db510ce42e86030c02141417683f502760d2c21989290ec238ec486879f1062013437880a317e22f8412e864d0e66117c2978ced10b5193635786070c9a2372418c76107ea0d2c67e884d15822a7440c886915b62acc1d683ab1b0603e411a86b1106110ce3b683d907ea0d2c67e84331b41217617683f50b16217449483530ec21e84486885517c238ec773ca4513d13b7e1f089b490bb0bb41ec876d10ba3b6e740878f0f1a17843648d029bef0d8c0bd8edb003536865aa89ca90bb10cc3b683d916aa217263bc17f002521761fa8309139510ce1ec8edc85db210c4fe89790b1610cc2ff88431922180c63b89d3140a171c3ab89f913e6248c3bf890110e60bb46c1892910ba26dc0cc88b7004238bc266c7570b8e1dfc48088731b0621243e784cd01a931de4e98da112522d2c4db83e10db62d543c9876918ed10ce42184330aee27dc76f89d3140a171c3ab89f913e6248c3bf88f512022c4c1768df71252217466489b7033222dc0238a009dbf274c77c8ede8867210c77384331df33684758443393a628142e3875707ee0fe44fc89f312461dfc58e88fb03ee228c68a87e901aa08d411e8eff120a10cc776c52f18a93b9e7738a050b8e318c4838ee9959e2f1a773c9d31dbf27e44f98923061226dc1f08c731d8224a2639c7610f420bb4486483d84ca028a04ac095107a0c9a1dec107077a10fa036c3490e7e31cc1bf404780da011a664c10d1991312e2ee8c4a9dbb1a545ad4ed3820e2aba15fc1e3057d2b5e56b8bc6809b012c026837a9d9300fc2434ec5920221cc67445a98d1216a2760c76d16a933261b1812d19913afe57789ba9c8f1d5c2e38e469d7b0d8c6644d5b8bea356a6d0c3d91e1916a63278da10cfe004411185a89cf31b8468440b5816a39e275cc6b103b93ad65608b131df53ac61fa83ef13dd332629d8cc89d5b3adc022855a9ccf399c3f44ea7869e0d44085447b98aa14b4302404788f6093c0234b778d422dda373cacf16cd058602881608863014c02a809f01423b0c37384309d2f004c2424e9593163a362e9810512022f1a743ca8914ce24fc5218837131937fe1eb89b4984b10fc434886b16262a745d9836a941f283c2ac85dd184920de6278901020b21cc4248104805708e418f8dff03ee1fa4416802b120239d434b402b8006212441b802b06e539fe11c8b7919d1375e5468dd71cfd0bb61f782ec9cf729ec73d8e7f9202313a73dc84910e6298449b8a3b0209375e42488731286291c535810483f305dc0fc410583b603de082835101ed076e6c181db087e07ac221402b80560ac234bcdd71b061d5c5e3877d0b9616fc2608b3303ee37fa2cac6970b2939e605b862e84570d6c115485d8eae171c3bf890110e608e46ff81f701a90bb61a6887310922174176843e8c43) (ReplayFast.packedGroup 6 0x18841fa89ff1a52345c4d54621820617f44d586a11a5227fc1a58df1155e20fc3e68a95158221b43a5837d08760c6c2ba8a5702062abc4238bed069628fc5328c431d4201846198267150229fc303cd1f1b6635722fec31f04722de421d45d592d2040c49d8a3f14ca061c1ec8a7f142e1a54692876107de0d3441f88470f9a2b0442b8bed15ba21b45da83ad054e0a942ea89ff1be20ff454a8b2d14ae15d42fe81f118661fb4237880f0b462fd22fecb6d1d423bca2eac779127629946948b2d135615d418f8d4d0876077c3e487ed115e203c2d182710a89168e296852f02dd11de07c84419dba29fa1bccbfd14ad09c627085a30ba908be682822f04b103e601580f9020615e40fa8d3b12521db413883f507f211dc1eb83d90bfa21ac40088bd08860de460981511a7e02c468a87fb088225e44ba8d171a5225ca2fec57902062d642dd85c91a3e26322d0c7fb088111de13883f907ea03e40fa8d3b12521db42bc810300563abc5ac886b100222f4221837908ee304a220c5c9088109c607c802b006307d42bc8103087e37f4434886b10da1cac398834b069e0d445898a9d1556200c3d08bf504b20e0c1bc8c130c0600c42fe41c98d2609c435940f9805603e41fa895707de24a40e483d707b216844a941c987de24a43b68b5507ea255c4a981c90b43253c74d81ef1a2e181a0e4c3ef0b4224a207cc0f9005607241f083d7129e18844ac41c981f200ac0e489590c42253c5aa86db0f2617d44b246219d361ff22d2c5f50bc2143a0e4cec101f300ac4a981c9129e16941ec80f88b4b00ac4a981c90b4a03e64ac8b4b12a2243c4ae89631a5203e44ab46079a5225422d2c02b12a616844a781c99d3607242e48d4b1cfe255c435895107322d64610857712c116863b6855f9d021e3c3c685e10abd165632886608abf1b2428744fd8bea1b943c844a9953a3c7223bc1bf0ff6110609583bd86a2065a1c1c45f08b628ec5fa895c86f3012c49b8c15121d00ae01583298b162e5a176c5351371074e66b85331842372c58c8e4503a6185c26385dd1b690b9e11f82370f750b5e40889268057390c01541f791ea240458988730c42318a0e4c1ef0779043e32886cd0cc103e607c876106960fd456088571626370c1d681850f42035c2d28cec81f320fc4348aaf1baa03e4087419d8c0636620cbc0f91dd9050e0fb8441016e18c208bc5070a0a1e8a087c83f10d22abc559843d021208dc191831b156d011e1948f10805700ac01cce3714fd00ae2c5802b00722d0451740398056275c0158039008e162c2998a33108627c46c0810f01ca28ba087c0f1191d039673b855b08ee124c6e5856f03a6394201cc0470056210c4f8858b0a6600e41ff8a0901ca043c08b8197115503962998e770ab617742f78ab9028628bc2998bad08ee0394455403980562674421858b008e275c29989f1007203c4087811711560674504876100e220fc1b98a2f046208e432989bb0dc230020cec533032f1abc3298a2e807300ac4ce88430b16011c2998e770ab617742f78ab90ed200e45178bad08ee194449a86cd01ca0d941138c0081cb04b40ce8c9080e32b0458984fd11dd00e673b85dd0bde2ae442189d713e200e441f834b15de01c407289ba8287196435740e58ed22d5201cc5330ab6210c4f88ac105da23bc5188123141e0c242b683630c2e22ac0e4803902bd01c61eb8ebe8057210c015899907ea01c44d880e506f225ca08ac5ff161d03960158071008e04544d88757108626642c585331cee16ec4cb82ad00db23d43bf402b80e200ac036884313a60fd44f5837912ed01b6421858b008e01c401589d307ea04542998e770be2177c68189eb01ca21a45608b1305da318c4f485ff0caa01b42d0874106a61dd449440e5822a39dc2ef85f11a061a9c4ef891f0b7614cc2ad828d07ea33a44da843d087e360c18b82bf11c60394494875707ea0b5c3bf86070285039666483d5032e0ae4231808d11c100ae03888430056157c1fa884300e200ac2af834b008e14fc2c5813b01ca21a44358ac1153a01346e1838304ba329c74382e709522d046eb40e59a9603944c8455f924627cc4fc8a05106e25e22a4c19707aa1cfc39b85350a6e119c1e2855f0572004a254c34b06d62abc11e8de685cf292c3ab846081cb10f471c843e8057011c08a818700e214fc2c58843027614cc73b828d0ab616ec07283f507de0fe41fb8eb1140a33243ab877f120221cc424802b032e118c5d68e98805727e44f98923136e3a2c577802b1d4e0dca072c047022a39dc2ef85f10b76162c299855b051a061c038853f1086039425482e712521d84156886911ea10fc5b381d711e62a2440d86950b2a120c32886611bba04b4648815f1b0a185a173c1150a66156c1468cc907aa065c231808d0026011415c86cb05cd12a61a584a910d221ac1568a9d0eae2bbc4e744a999d210f421f8e39139d03962dd892313f2281478a8757178e1a9c47a8901162621cc631879f19d2360c21e843f0bfe1ba44db82bf062e372c36588e30c0e19a4249869f095101c642180e51332011c2c58b9912e601c44cb40e5808e162c5cc8533108603944e983f508f221a41768ee6895b1d8427e86f088f3352c4bb42ed95823ad463780a4855b0fd42a440e59086162c02380e517320ab4176807187ea)) (q (ReplayFast.packedGroup 6 0x17244be803b14121d841d68bb50f3e05bc35882d681971d2c2a2854b1cc611ac5178ba116fa3812018cbed0af2040c4958a2100f600c42dd85c90b8a25f401d8a090ec20d345da87a10f3e0be475c403b8eda2e52018c1030af22fb403d8add183224ac5138545018214ac39887290f421e7c301803b12fa00c450483ad176a05bc17c80b990161fa2018c3d9006100ee5f681e91012338c6dd40319dba28ba003c02b0196001c4b38a75126e28ec5308a7b03ea03541f383f507de0fe41fb89fd12520d6c01d8231006226a41cc826d071e048c05c89c7046e08fc53b8e450aea036468a8b750f7e211c0798c7e81b324a41ad80d881730d6c1cc838f02462ddc02c80b9131203ec6278807029102e61ad8cb707aa371c7878690806308c41fa89fd07de24a41f382791cf608e44c48a77138e1a541ea86d71472198439a803100a608aa01dc96714ea29ec06a83f513fa0fbc494835b07ee0fe41f38a61147624dc05c89a9073209b41c780f90f9a21b447d8e71189e2f045e3831713121afc2dd85cb0b7e076c4e381c907aa00ec070811e83b739d41e541c994c224dc4e3809507aa02a410b8177071503e61fa89fd07de0f9c4b38a61147624dc7138d1501b302a465f838a81730fe41fa8a7b0eae07d45308a3b126e39ec040883f108e1f345898bed10da23ec7178bc1178e1a5c68a85bf0d561aa43fd879d0c3602e40a5812b01b20d4447340b981fe03cc482853111cd02063ab81f51c4e0dcc3f18d1501fe35e4192805f10d221ac4378bd716262b3c5e38e3d0b9639d435480810f3a187405c40d58eae298451d893715c6240c434886b0c022c4c54e8acf0f3e2f045e386a909ce22444458e27098208dc11f87c7120a03cc6fe400781960354081800714ca28fc49d8a8301f20f9c1fa83ef07f20fdc4ff892906b6076c11881f713560e641c78123045e272411b823f14fe39142ba8c530b9e0a7c400814b03e207245ba429f959e39d40b5422f86b60e641c7812302062ddc02c822f1316337c2e9814904d70824400422f86b60f5465b8dc71e1e2ef20fbc231127a24ec51f8a65047229fc4e486950dae198439a80311d29076e1fa89ff07de24a41ad83e70206096442387cd17da21b40e481f11af22dec4d580b1073235640a441c98f9a23ec5e385c11782139c41f8b1307ee0fe43ab893b14ca1f246bd88b90d5206f6247879c81f31d5c49e893b147e299408180f903b626ac35081f71a4a09645578929046227fc0de89c9066e0724540821f087e10f40f881df012a1bbc4838acf17821afc0188e0f14fd087e3ab886910d62c4c56782090f3e2f042e085cf0dd613020dec10303ee2abc4ff83991a0a0d3c12c8757127628fc532822f047e29fc722857518a617042e7888b1cea23d44808b1310e61f5c631879f087e10f40de82f303e22dd20fbc757107e1f34589886d11f61e7c21f843d17822f1c17981f103be139c35485c11af5076e07c893d127628fc53281031cfe00844e48d2504b22abc494823113fe29fc0a1c6950dae198439a803081f3262c66f85d315ad00c6211833d137d00863ab883f0f9a2c4c43688fb0f3e10fc6c18d7917822f1c0ef87e909ce1aa42e08838800f032c06a802b1cda07d463c8d3b125200c41f383f5140a0d6c00389b10d420e64136826b071e048c60a880110062a744368259088632fc09a8231062e029c14f88c8800f0fe41fa8e6d14da251c2bc8103000e26442e48b5910d620040ed85a11829001e736810303ea345c4e783f707f20fd41f38d3b125229b44a3857907aa03e41928d150ff600846e7836d00b6018c4238bed15ba30542bc800681f30f9c0fa8d3b125239b41fa8a0519720d6c07c8231151212f434a86610e6a331c1e3848118ed03e673683f5140a07d469d89290af2040c07c80a900f6017c2118801100a1cd47478a9d15561f4436e836f05161cc43418bf508d6197c54440f99cda0fd41fb83f907ce07d469d892914da251c2bc8d150ff603e4010c9471496040c3988905151212f4010805b0d2a331c0a8873510023acc32f40f983ea15e4081836f108e2fb456e8c151d46054402d800788e2001c09540d5805625a44b7814307ce0fd41fc83f712ae03e43508399086203541f7892881ab09ac487895d12c60d6c136838f197e04d40538331118a02a40358afb01a903e62e38bc7120221cc487895d12c6254471780f88287171c5e388ff118623ec451890110e623d45898757121e25744b18c630f3e180c10f827903ee10f4027814305e603543f487d510760b9c193421f8b8e2f1c47a8b1318c6180c47f88c3120221cc487895d12c625446c181f7028603e20b5ca9d04120db42e08d5081f3035411e84cc819700ac07c896714ea07d40b589290ec20fbc37b886910e22c4c461879f0dd229dc34a86d30c461d2c38a87170aea144406586310a5216ec2758ddf1a3d05ae53a81f50c9a262407d816b07ae271c68b89a91a523bbc4fe416b9dba29da07cc02b01f225a451f893b08ee175470883d70db6262c66f8a171a4a1d841f7834d107e211c3e68ac110ae2c4c5f6886d176a0eb421d816702d605a418b862113561a84694871713fe1ba41be87a7043e123c54a88b30e96295c3df85751d4118864b48d25108e2fb40818bff06f117564b481031392175466f83e30eda) (ReplayFast.packedGroup 6 0x1c6038883e85fb00c4604868d0d2a00c421b896b17f61122179c68d181200c2037c5991b1e01ba144c3b9033d08ce0188c0b13cd08ae0ef8d6a843f102c0d241bd8eee37220b6c063051105ae06d80211cfe341412c834f047a087c21f8d831af2175a06dc757006218641fb83f902d6173c2e080db064a345470d87c90dd6192445c823302061d5c0de40db82d617042e783f907ee1d5c06d816d03e2345470d87c90c9222e41158233847a08d477f890516ea14bc6f4422b82061d5c0188619037b0dcc41f8b130379085e6728c4482db05ac2e083f902061d5c018861908862dec434886b047a2c4c54e879d1a0a2414459848e81b705ac2e786eb0f36036a0b5c1030eae1dfc104890110d621246bc8d051a9e096206dc3f907ee0fbc0818e8d0eae05ac0f88e1b0fd21704296880b0efe23d448085ab109205b406d8d0482d7110c5bd886b047a05aa0a2c26507ea1d5c0188619042e360c21f8d7903be1f2443c88b9028a08ac47a8bc10efe173c59986a90d561e7c486890b10aa1fd454b86750d0a1232115c48f1d6905162e0852d0efe23d456080a5028a04f45ae42178eae21a44358ac116263ad456780a50f3e1dfc09386eb0b9e170445841f78e5a19c20edc5db0bd605d66fb8775003504ce099817501dd07262f4878a835717043bf41858b4e14bc0b940318f2a14fc21b80070062279208bcac11626028c69e879e80cf05ec10b8ecf01de024439b853d1bed00c621b8795005614fc003895505e627ac0fb803100ce0722018c4370f2a00ac29f800700620bcc4f581f712aa15e40fa89df13b2247c08b897703b63b7c1ec823b04662b8c49489e710d221b4438876110ae2c4c40188c30f3e06146a281ab1d220c9a0d5c57901ea393c66187f9075a0ebc1a982f90355076e3ca84370a7e001c17989eb005625540fb811701f225da08bc579030e03f42e4847903b6045a0fbc95507ea274c0fb8d29132d07de1f789d507f20fdc1fa857903ea277c48f81c907b20f5c4bb89b501fa1724115831f03ee01ec0a580d781ae012a179c4370f2a00ac29f800712aa1d5c5698795086e14fc00383f513a60fe41fb82fd13be00ac4aa803107320bcc4cb42fd861a10dc3ca802b0a7e001c17e430d8f2a10dc29f8007006200ac4aa830d132e387c4f3430d87ea0fe41fb89df05e506ae0d587e885e715e40fa85c7178e240447d88730fae228c6bc8e7101820a04025814e80631e5421b853f000e00c4179404b80963c12179c02b061a0fd44e98d2905e627ac2e3875711ed0bce4aa89eb0af207d42e38631132e277c48f8bc7120223ec43987d7114638bc06082f313ce144c193c62313b90c3601589eb05fb1d5c569895485eb14ec09a856c85e70fdc1fc83f51a2a1f243fd889902563c0428b42e7997613ec65982d7861a2b62168c06314ad06766a48c34822f21c446181f50af2067408b41db83ea01ec1928bea833b180c0ce8b3d117a2aac61a41178af218c46a2886910d621b45898aab100615e46a1811702a2152c26c845b03b507de2218ad50315076e24e8517112a224c41c87d50ebe1bb2018c031000e27940fb899703b6019c1fa829f9a52274a033c29f12ee172407e81f50af210fc435886d10e2204c555880311860634033854a853f265c0c383d91dbe24a43b081f50af2277c4ec891f087e34a4434887113a62b0442b8b1311860d4c1fe86f1014604943cf8d45075a2ed417e8bfd02de0aac4ee880f1022249c76887ec80cf00b4033426d861a1c0a117c5e1074d07de018800713ca076c0fa857913be247c0fb89770b9208ac6cb810e845703f4400880310262aac436818d0a96110c21f8d831af200b4272831f1b7d07de1ec8edf12520c7c3b083ef19d221a44368b13104a1e7c3748bfd13ba018c14582830d061a144f3825b162227a20edc00703933b744f3410f97fa277207cc7331db500c6003802b12a9001e015800712b628b451585790062398451940d98eee05fc48a83c6806300ac0038a2d1456256c0818031021e03e42dd85c912fa00ec50483ff1a4a27c44238d2917da03644ce419785f619c2087c0310056001c516895b145615e4081810f133a34a412c89f1108e0ffc56e8a0917fa1db455e81970b76172401d897c832f1a842a5846b145e2e8468f8d5d0cbe199c16884ed0ca20a542948bcd0e2d043e00380310ef200ac5168a2b12b615e4081892b144e07244be810f14120d341ff840108060dbc4238bed00f61f3c3fd81970b76256c73e81d71d2204ba0cbc103032e04ac0a68bfd148107262bc81030b9212a44008809025f2ff4512410f8eda001c1ec812f007500c60158007145a256c5158579020624ac5108a27006203e42dd85c90b8a16f44be803b14121d841a68d25107e211c560885717da2ed41d680d9043a267469489f11be20df409283fd05ea05bc5fe8ea5101a28940f98ea10f7d03e6118857902062d6440080d9133a1a8469489f1155e211c56e854b08d628bc5d0866681b308c411c8a2f174226ec76e869507c2199c330874b12fa381c40484b11449019e2bc854b0c62054405984d9093a145c03387dd1131035634e810e819717d42f08ab88063001c015895b145a28ac2bc81031442289c12c883f108e215c5898add183200c44ce86a11a5227c41a58df10246049c09280cb0b76))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10dc17e876d0b0214cc5f18acd0e960e8c1ad81eb119619dc24942fd8baa279a074c57301d216e2144c5bf043f1b0c36088908313024410f4149810e0a2451141158faa224c28c4071815e1e54038818902922a0c0fa811505fa24a41f78e21186228140108a7b0b0214cc2568c2885fb1a743ca82fd1862008427e42fd9bd60bf208ac189029201c405789b1090e24a43b083ef14ba018c541857d03ea1e5421b843f1c3221a40918b1313d6000400387a10b020452243c13b0f2a10dc2438c310042112453d448785fa1a2424384fd909629ea243c021000227aa17ec79517ce008453d858101c90626038818905fa1a7442544398daa197a17ec2fd031201c4057813b086e10e464e8795090e2d0424944878a660a3458c8dcb183e04d42d685b51bde266c2318db114790396299828d06b6124c0728b191b96307c07085ad0eee37bc4cd87410ca6118a21cc58103110fe61258ae687ef14cc3048935177d045e3a2811685fb062403882f58b1e2cb2176c5ff1b9506263ca8437029206240d9c001000d06260a480af13c600843cc89e48293302c03841059c4e3bfc0798b3080e301c454440818bae1562038c9e7031216040388a01010226b407bc399159902064f38189015e16040388a0114b2299c521893f0a6600043ca806301ee29fc743883705fa0f9c1f783f907ee24a41ad810501022bdc65b819907aa13f478785f11ac104162be81f500c6211c3e68bed10da3a8c0a78d7901e6012a07bc9e7031216045338a43127e14cc146810501ee26342f385db165e37bc4cd80f1090e39fc4e581991252341c0eb888c820b02bc2c080711402299c521893f0a660a343ab800102760f9c1f7892902922bdc300898d020a24044868bc10efe170c27385bb1cee266c08d80cf05ea3bfc2ff8cd51115052617683f707ce29640318a67148624fc2c08533051a2a1c24986851632372c32681230bfe0c7c21c81b31396389c3008847131a2fb407d814885fb00042be82fc8d171b7438f465788c220fa326cabb051608ac71488228c03152430046218222046400f44ad96262b04256461b863e2aea17ec1f505f918060cc85da8bbf18bc46084a48bb7179c59785d78aae266c08884628b8b39a44cb44498b02327217ec90318de3862176c58f14890abe2c08a9283d716042998ed4831317540c441b3957607ac61241ad8002389c4828de8831302bc0c489e313d627744f280210af6171c0fa82ae831306243a18d0113d1062601089e282af194478440f78eae00040828901121a2f043bf85c30f3e139c354888b01ee1f344368ce9098101160228462815f171471b85c50b1602bc62889ac815f17142c585d70b8a06cc4f380010f2a10dc015844915122b2c500834b1d32179430c858b194e213454e881905da24a43b083ad075602bc36d8aa30ed21dac4fa8bf902ae3582057cca710a21f444268a9d04ca0d2c53389cb15ee0c7c56282a506e60a0c0d68189015d0bb63b682fd15460f5c3648af709720dcc07882ec82af055c44644498b8a279c22480010f2a10dc775802a889317140d9858b0892175e5228a86889326b421b8669159611220d9c5c50b1606cc59685d58002008453b41b38366278a04cc533165230246668e0a80e31d5c2998071013216ec03640718eae00042998e7701e201c22e2c5c5165a25aa2e2c955000200842c0896680cf019c2f885df02e906ce01087450e8625544e989e90736162c0d943b982f60ee408f80411445035e0da80d68b7b000401045ab966a0e2a2d3c013003a35022d0c1351d7906e65898ac1037206d45d9837e8a7b0f641eb8974855b0ab45a04037898e00da284c7670d150ab63118e54813300041564037813200da27ec5810f6d0b6600082d883a716040e944fb87aa328a27bc1991dc513660008b36899b00044c0448f861e1932163c001058d12263448e0086bf00046f841db87aa076a099c35f026512061f084fc82eb0f540ba44798d0e2b9223bc00111dd117600088ec88b7179462544318eda1422211c6d3103510862c28d8e880713dc76443cb86a20db21d7c053026e029a1d3cdaf06fd0e2e0f380fd02950676394819c815f01240574031852a1c7a010c031028a0082193c6b70cb50bce1d0895484670d34494407187ea01c455741458d423022037c34b1a0900860188c0b135a00c40108c07006200842cc853f028a01ba010c031181629641798031004208cc08180630af614fc605838b12520d3462181d702761de40f3832713190e2e3b6821705fa26341eb8a191c550c9e2f68032864b1b7c509430d8036004c21042db9b2e2fa416d42f3806200841868c0b064a166c5fd8a45150e28041fa834b194e213454e8ab3155e2bbc50c810714a20bcc4c643258062302c4b5430d806225542cd843285fb1e343c783b70d9217646b042f38bda0f843c942178bda00ea010c031004205ae30c8d30804300840188c0b135905762648e0c804300846f98030828b363c29085990d3e30dc25984b702ba12246448d9a804308cc17e82f30041036e031857b020609646908847108a1f3421c8bed0fa221b410b402182d6296c4998a371262294c0a289f71d1a260c0818a5901b6008473f8d2504b227044948231028505ae18680311816299c0b5430d80c6291c342845c82d7040c543893f02d5) (ReplayFast.packedGroup 6 0xf9c06d8ceb0dd200a45b88a8086230f9c06d80211a15036e0218d3103ea010c0dd81030622036c1f48a05093e34921c7c60d18ad0c4602183e7071e07d4188438f871e010c24b8a050376040c1a48d05093f211c5f68d2917fa26c45ff8a5c871f0f9c021831103ea125c50281bb0206252477b8d2902b21ecc3d885671362184437a838f1a2e33843a481ed139d125e02183e7062215e40dd806f0f9a21b442388c315ba2fb441f8ac706960fcc1f88021008629b44a3810300020f9c18881f5182a30646e7844306ee02c43ea87c9112622e4302862f09b61ec437486f90a2e2a3424b849f0ce5170e50b83e913fd151e36c85f516dd0ede3d8878f0b620edc3c686b50a6f13542a3448d876e14da0ddc48d03760f9c01087cb07d2274c49083a5086e05643d987b10c221bd468186d907f62dbc2fa83e31a2207b22a2c52d0a89151e00d85a68a6f1e3435a8cc4891b010c4f54311973e2a0a117c611045d06ee1f3804303761234188449d8b92062a246c04301b60f9c4ea8bfd0f661ec469489eb13ca277430886f90dea265c03189e91a061a141fd86d916e60f646ff8977063e307440289e70fa21a546b3866686230f9c02180db086e1ecc3d886110c2a1bf437a813b13d6248468180a70db2147c2de83a31a2506ee5cf80db8ece1dcc50e40b780422e3a021c021008627b47368bb08087123418880430e6a1ce43b8876f016e39b45de8d2917fa26ac52b808914fe1b54330823101b502de02187730ede1dc43aa8311091a0dd44ef891f13ca275468181f50af2171c1f583ed09ae2c743bf890111f623fc43987d71146230c06086310af207d40108443016e1fb43ea804b116a224c0a7860518f6127428b4043862212341f381bb0086349442287d11cda24f43d886f90dea1ecc0ac8d29150218444d58bbd011207b41fb831f047229fc3118a570d0a306a021c311037639b4021857504ff2cb453f41ed8a3e0cf434540898d2a29fa021c311037639b41f3848d1a5226ac49e81590f621bd43d98611177a147c054892906b624ec532810306ea008462985bb0ba6262c04481ed10d6200416e87f705e2110c0eb827f139206641ea86dd1b9206a427f8043003d09fe7368311091a08e453f80db0c46295a0f6cc530b76040c54e8aab159e341439587310efa151c35f81ec83770c444f285c70af207d4490848d07ce1ecc3d881590bfe184430a86f51a0606ec3ae8b1c8377147c1f3848d0f621be44f480a90dd21ecc2ff831113ca0dd406188bd159e231c3eb887311762b1c2e3857903ea247c4ef8921004239c458e8cf90f060c5c17887270d7e1fdc2de871f0376265c341814f04fe19c228cc20910d50b760d882dc8623146439b8421062112663468c5e891b12341f485d10276108427e448d8a6e17441f983f112521dcc1f3848d0eb61d643d987b10dea1bf424c8e6d127a184430a8bbd014e135c0548d7a893317fc49089df123e27644f285790b8e030c45e8acf18fa18543c180a709c632c2246c5370b861742014c93b14ca1f2443c806f108e2fb441f8ac70696040c0008c4302960ddc092848d0e5a192c01489da891b19d43388499091917464e98e6d13fd170e29b89290ee60f9c2e889e50af2170a2e8c13b086e39b4037893d0f9a23ec3d987b10efa1bd437e86bf0c2218545de80a70a3e16f41d18bd914fd170e4f281f50b8e126c58e45bd866216d6350871e8a6f24a43b9851987ce2e7a27ec5850e310a4e3068737173a0a4a26cc5b71671100e2e7840286871aec1a144038d861e0a1fbcb9f13910c2656781ab15561dfc3c18c7d1ae21d6427187c283571d6c0d542fd8ba21d5c53642db8ed6006a04ac0b101290b066f68660853f1dac2ec8d1e84ab1efc482823706d508563b48d6083a717046bf419b802a003446240c786fa0dfc1348267186502be0b2818a80432ff40104099939a06640ba888e80e3164c602402180e202bc09d8795018e00842c0809903a60e647298145092502662c08b53073202620a2c6930e9500860638437053e1d14010814507ed03960f380fb09b1031e06380e5033607ae5d189a883370084000899681cb031c5d180c701ca01c4057813b086e13f40cd892918162cb45ec857507460dd410a876100c60084392800113ca07d45718e1905b621a4438885711860eb46a28146818f02bc09d8795086e031c17e8581159a29141d1849303d508564f1800107ed031e03880af027610dc2c28215004229dc18480c6842b00043a18ee6833727742de8a54818f14cc5948e930bca217c4cd855709922e3427a840309d61e4c0cd811b042a0f8c00c82550136031c1604487847230b21fbc795000e278a1fac85b12ed0fbe07d8c2c86131db409d858f0bca085c5518be30a6e14d436c86c909aa2e04009801d103d039603880af02761e541f783f51252121c1fb869d053e302429980e51ca6124c327830917a6232c1b1846487ef02bc03883ef1252121c09d8795086e13f42c080e507462d4c71884931ca5039629985810eda0d6c465864f092603942f283f689fb1db427e80010e86181c4f444fd80421e5421b89a913c6001c10b8e791312271c0f380fb1a2d121e3b683f502761e54243829f0b0214cc5f181d3073212b67788a92853f1e5421b829f0002001c0108b53073227f2243c13b0f2a)) (q (ReplayFast.packedGroup 6 0x5ac10b819d01f224a4692884715ba2fb441f8857069a0dd40818779005214fc09d820d040234741c185bb18aa30d429683ad028e30540a58a651c2227240ef81f102f1085e1ec842506b60eda100c0210f961e3c1f08200841b15e41884201820600a40108dd91a5229fc0fa89cb0bfa26b20cec19d022a14fc6f984b5131a29cc53481c78d2a0b020bcc34d02f20eac1d682a50fda203c45685a304e231520cec115004205ac3e585ed08422e7c5d78057041905e63b18765033905ae07c8001022a00a421b813b02f225fc4c28979069601bc41f8ac1053e11744c1825b02d60f244c5898f00ba373a0bcc11502f210dc01087cb038e04ec14f85e10bea08045a386f50d92361c3d88615154e10bc29483050e3508062f083d903761e320bcc11500421f2c21b803b16de151c3648b47108214e430885b90dfa1ecc0bc842e838f17b45b782170a8e1b240e38b470402182c74f8b43062610ba168c34b069a27ba0e3c5ed16de085c2a386c9168e182c5818b4281f303e40e389e50af207d44bb81150052151c69483f5132e0c7c21d887111860b442dd85e11a06361c2ff86290a2234445e842d19abe2dba14fc58905a103e608a89770a8e071c01087cb086e03e41ec829f0bc21e245a386f51b0e1ec40ea8aa7085e0c14791429f80421f2c09d8b6f0d92340c42086f90e0a1d2c70280e98a72184407441c7822a25dc2f68b6f1242151c3648d030c162d0c37e8707081619020ddc6c9097106b60e3842e82d718346c3898d14d20a7c4c34115822a26444f5816b150604fc5028d291362282c0fa8103005217f44e7894900c62a2469081ad1b9d04fe541802906960d7c09f8dce822b06ec24680c31cda262c0618e6d127a04544358a9d04b2349411883fb125229fc0a189c8822b030c7368d291356022408a874a84572a743d2825908d608c41fd8c47139106b6118834d028624a208ac5751cda24f449d8a65147e040c0148c531af210fc21e85c10b9e077c18b831d04562ccc08a8b310d4e1d6441f88470f9a2b1c40b88fb0efa1afc35586a914fe1c7c38b86f90dfa2a040d68a570962149428d865f0856029c5de873504f7184c3d941ad8002018c3428671094e09ec2a081ac818700a44f281f515a610fc3aa875d10e224a446184250936030a246ccbd037506b623781ac88f71a34657442196a6161446c420d841a10aa206c5210c1a160a0ddc1bb028a0fde01485d101662794037883f1582117412d83c9948a1a3437c86810cfa15946794145886e04ec5a98585028a0e8a184cb531cde0e8a137c4211cb61a8437c849919060f2470b8a9f0e6a09bc5868d1b085d06ee0148437027606ec16e85d101662794540806f107e2b046538bb713550b762cc82d18e961d3c35283a2837700a411785d1134202cc52b89e5196a2a0451f8a651276040c1a5835f00de049c092883f108e2b0440b8add00ba1174621826704d207c44ed846f037508be249813b09f906ee2a585cf022a129c33584a0818f01bc1a5883f18862b0402ec06100ba031a059c579016504ae522868d0df23aec72b40b3805202cc2808505164102ce014802103ea171c569843f0e561c843ad886910d621c4560830911860dfc45a80c3024e1812055c34d18a9010e091838a805300a40108043152202e40dd857903ea0084014804315221f2c05589ed02060dd43c585bb077a2d644358801182a054416e812b0ff62184059840d05e239c2059c3bd02561fec4598b59117a0fac1a6847b016506ee010802901b702dc54240ab804200a4503804315220fa406d89ed0696040c542857903ea0fcc1f8806f1b9e211c40a80ab01731b4c54540ab943e1f2c538894b0f1a1e2c1ec85bb132631540c5818d030a02ac05c40db804200a421b813b18122d4c1d1869d151500a61f380db005207d467580210f961ecc5cf861119be1bd42a38bbc805306ec11789291a4a211c4618bed069a0fb41f5802906ea00841f380db0f961ecc2ff82d10af2373c60a80b30b762dbc1f38ceb0d6a316a059c3bd0c521404059804a86870b0c2a383e285a300843e58b9f05a20c462bd837885a300843e58b9f125234944238bed020605446948bfd05a226aa117c3e70376036c014822f0af200843e587b30c2a18441ad83b707ae0f64675810316e234a437e86f50a6e1b643c585bb16b2200460a8123160a0d0c13a892f0032218a117c02107ce036c3e581bb005208bc5cf835b076e0f5c18883f687f708e453f8e2113550c466948bfd1356295c11c8d20805306ec06d802107ce1f2c3d98ceb020600a449483e91a4a211c5cf86110c2a2fb42e181f5124a1bf437a8bfd014e2d1c4fb851f0db22ffc1fd4029886e06ec06d831100420f9c3e587b30bfe33ac081822f005224945cf86110c2a27fc24683d912f217245ac8801117a18a428886f517fa33144fb86d910120fee2de8998845f07d45cf8cdf045e0f641fd878d195a2ef2014c437062200a224bcb730dbe2df2188c13b0aea15e42bd874f0e960e8c3528ccd09fa295a014c1bb00de1f3443684430696000441f8ac117be211c4618add07e60fc401083e701b61f2c3d985ff020614fc09d8383188602c40148c19162a34fc31584db166616ec3538b6f0076184436c898680530c440dd806f0f9a21b422181030696310c05883f307e2) (ReplayFast.packedGroup 6 0x3a6c4c483d503321dcc3508337017203e416c812304b63af444d800d049202346e38299008e0b7c03588e9161a2d2429c85b1018502e61ea81990ee60f9c77e8dc90f62184430a889b0dea1bf45a481ed002502b61ea81990ee637043068b9f00ae137c2138429017202b46f040a9815205160148144815300a453d8029135205ac4fe8aaf0f9a23ec4368a3b126e298409d81a703ea39c421f83e707d239cc49480a90ee61ecc3d886150dfa2d220d3c43714ea370402b830882d700a44f140d3869a1d7421f886910d6215c54e83ab075a2b6c55a821d01a603fc120409587da0fac1a68b1b012a310a0a3c767159a0e6429985811c4a0174596849310be2c642f785dd0712332c37a8cea809b01340a38acd0732160469c4147805201340a2cd291351045623e843881fb2d9c56f8ada809b013401489a9018f10dc09d8448816738942c08b2d09590136059804d034e00a4063811481cb2cac3b387950da605047728228818f04ec5db80c70b021d2c34e8ccd055d031e21b802901fa18645db876714aa278c350874d1cd2031c2be8e0514ee1d9c3ca814102d616bc2d885ad0ae60f9c09180e481fb068c3b3814714e902ce01480b3005203f40d189c681fb03f401481150346076c0a241a78052068c4c440fd81fa00a409d8437034e09bc0ce8e68834f069c7128df314e906b609184cc834f124c27e82af14e903f6014869d01f906762c08a74809b01344d6802903d50136694804c81ab222c3ad8e3c809b013421b813b01aa17cc0a084490be61d9c2c08533176e217a06ac029009a26a453b80291c3e1a743b38d1f0a8e1b4c2f0869101aa1bd414a871682831d9c68f404d809a26640148115834627f2026c04d0052271c0d18994809b045402689b1005202ce0d18a7a809b07d40ce843f028a02cc4358acf1cea21a4560804d10e2230c54e85810a66069c1a5847715662abc6fc8123024a08dc11f81411486299c3ad856d154a17fc26d41a78b021712059c1f5087e21ac5678a9d0b0214cc059828d12520d4c3ae877d0efe37e435f85bb132e091404040b383ea10fc4358acf10d22b0409d85810a660a340d385bb174e1dfc390837f024615b42ff80b3028206b42e2414583ea10fc4348ac1009a21ac54e802914c228ec4f1847715660724093823706460c6c0a2419d83b6068c4d2899f122e06744cb41a7865e069a0edc02914c224dc51d89e3033b06740e4c1f51ce221ac54e8acf15662abc73a8237047e03cc3df87c71c7a1d6c10f8aa50b962c920cec3f307e20c8c7398adf0339069e29985590102382c514849283471a84425419d956608dc0a241898eba21345608819159e21a457641498afe36b20a2cab3047e2dd209fc2c5075504560148437027604544d48e4d135504ae2ba874a822b00a435080fd9812212c53a40f9887e2b0c23b40c38c262e2205cc0a708160cd40a440b7834e02f40d140b18d9233ba056c77302f6076c6e48175084e062203fc69d16a100b6064871e80530084016807f150a07d401480ad136627b40818e6d0bfa2a444e88bfd0172297c6848063143e0d346e740ad9a5200840168029140e27b403787cd10da01fc5718a8480ff00b405b4043814e2c34754402d808600b402ec68d08f629141e486f90e9a15941c387b4805b010c1ba814501f203f40f380291a522ff44d0805d0b92030c08a802d087621ac4368b59100627746cb8996805b172407e81e70162204c5558b59031a152c48f89df132e02b401684e5063e0c7403f89e7136a1f7c73c819c81632ff407e81e710020e2c0a880b1025627744d18a5305020c7412c80d7108e205424e412b90020e2c09188bd062e17245fe84930042079c29f8d971a6e26b46ec86d30e3e14442768629058217fc19f41158b9203f44f58a5d13622d644008808818739b4061405d93ca295c4d58a7f0112365c11588008087010c0a2802107ee01743e580c78d1a29141e486f919e204ac14788410cf60c2c39e86550a6d02ce591843e80bb051409f80b28087051407c843702762ff402183a317b22a1c4d08a59018e279a021cbfd092605144d080f900ba04540218a59150e031e07e81e70052031c2e48b5910020e2c0a88ea100c2280407e85c916b221341a5845d18aa099c134845f14ce30ca063c001147e299406389fe808700843e586a1157a05145fe89a101f203f40c3853f1bb205ac2dd86110a722d642b98801008504560108bfd00ba1f2c3508abd092605144d080f9030e14fc4f489d313ca1d1c08a89e702d737642fc80318da62dcc27680310ccd04563088539022a15cc5b5812302d501760a289a101f202cc09f8e6d00ba295a09fc145027e281202ec00101fa079c01485d31cda17445ac8a3f14ca2a041a5884d00ba310a059c9d313ca02cc4f541ad8a3210fa0a2ccbd027610dc16e8145045d067649481d90fa905e66ec86d30cce16ec606416b95fe0e2a0a3cb9f0c1a2d0c1898d871236051c0b581ad085e10340e884930ae61cfc29c853682d7051c3068d87173e10a42c385d90a7216e41d9878e828f1b640e44115805214ac3988573024616aa07cc0f9022a05ac0ce81471316337c014857906ea040c01087cb1a5225cc2fe897516aa1b6c29e878b12f616ec692834d16b2315441f88010e5214b442b8c711829051e08a80210f96))) (q (q (ReplayFast.packedGroup 6 0x79c054808b07461b8c39e84830aa2030c23e8469155205f415d871f0192303a025c34d03ea310c079875d107e211c3e6885717da21b40a78e2f15c636245e183e90095019e11f80670133165c06c40678c320084547823f045626bc4f4830f151a10dc5358a47128625b403389cd068e21ac54e8acf15de041439580f880cf2514161819900ce02644478119045202ca08cc11907aa1dcc2f886dd08fe06a447884ff0192085a115c2790fa608aa11fca7902d300a44b6858b01b32cb45434099939a0f544a2808d010e024404c8b0d01b1037e5608bf10f9e1efc0b480de846f183414987b2845f1dac3b48b82845b0f5404781a48457011c4b6422983320f54212835b196e10647878b7e844f1dfc144877c843707a41f741ff81e60f2a0d5ce75080606ac445415b800214e42b586090c2200aa0a9c15b02a615ba096c53b025a15ba0d3c68d0df21c02068c3dd16a900be0d3802f07fe1bc40518bb50f3e034410d8cf6830718345cf8def0ede060a0d9c2d106d505e63b786fe82c3135400e80130036118c2338556826700a409d804714fa05844d941318b1611cc39f8c16825f11ac25040c1873604c444340af84720a12003ca2f0d2a1d2c00385811455001e5178007133a1a540998c0b145901fe37c8ec6800f001c097403180c207cc0a7400781820e84350874b0aea0e644f8895b13ae16042c28a2b145a06cc3ca807f000e01bc4238add1456040c24a8a2f1742347c0188179015e0934242407f81820e84350874b0b02275c2c281b30f2a256c5158103145a0e644f8834b0aea24ac5138a211466171c517807f137637440378b59077a1ca4396852d107e211c3e6884d15ba23ec2a5821d0f0211ac27186bf0d82087c0ff8b7d154a21941188a3104ce088415182c706b21174093840881832af46138cf1146203044ce40e58d2a039459641338c3203045188279044e04cc0608a31044e14fc13c874b0df2396c2b287af018228c437c82790e6a1dbc3b8882715720c2c1818bcf055a28ba113c6190a7e275c02e81b2818303044eb421d82021fc2106c51b060d05b6342816c81830304517821d0e6a08c411c89bb03ce11ac36b82790e9615d4496858517fa16042c58a25145606cc4ad820d0d0a056403187a5067a21f4611871e81831d2c54a8a250d0a09e42ba8a270b0a16042c58a2d145606cc4ad81031a4209643ca8063145e07840f98847108a08345f68add0fa20dd40a6828b050e0bbc025852f0182364c2dd8dd914650876118823915ce26ea10bcb0d00861ecc0e783c6841b1a5472c4201855e16047784133826639620ffc5c70cce387c71086bf074227c44ad8aaf1ba207c63e6872918c906ce0d98a3483d7212403741e78d2a311a0efc65315cd076e292871c83930a6c14e833704ad071e11c834b04ca325c1b5411185720cac172408f87aa2d7c159808e819707bc22140af9456040c2bd85bb16b2200424a80af0222032c0918de312f902be30c8007027617d44be811d015d001e00085910ece001a088ca2b0af2040c09d8d650f1616ec5ac88010c462894065811d0221032e6b2878b019619440e341119456040c30c897d0bf207a45ff81c9133902be0f48a2b0af21e2c08885bb16b220040a5812317fe2674496869d1c4209146d5865f0cce27c439e8231049a30ac262884701de205405741c98b6616bc34e82450cbe199c39e824d01de22aa0d8c65103fd068e0108a7d005225c2088c10301f628ac2f9897c81a7068c0888a2f0d2a01c451280d3146606c40e487690ed611f46ae41c983621cd43b387690ed6057455c4111822228ba0d8c6d30f16154c59641a788020eac17c879e82d71a3c41341619a5202ca088c5971659034e4ce895b01a60bd451640d381e2275c1188373108e2fb400080411256289c510857d1d22202403d81e112fa04444558653048e089c4dd8161146a2cb42aa854f0cbe1b5406941618f9a23ec41f8b130eae2f045e38e7509ce16fc30f8da2828f1e4c3c7876b09e105161a58c74826700ac00089d681f339d471e40678222019a07bc05302c1031e1f488d68187031c5e487410186196429b40ed9cea272a069cbc906d1031e04f813308c502e60d880ec812b006411684d9079901ae1f8831b0879013628f86d50e3d011e014813b008e01344d4814701650136023804d012a03dc035809580521d9c04a843716aa1b6c3508d291cd20f5c5b7863d09da18e45fe85f90a5202b655385b0812b0f8424086d10f19022e2a68daa808f02b44d880b9008e022c494875d009a0b0c5fe805d1346124c4cb81491b9626ac2ff81f50afa02544e28b1c811702e40568047009a16042998417018e022a040c35b03320f5465b80810be22782045c4250ee624640ac805d0e961ecc3d8833d0c221bd43828ccb0cb62afc04582b705c5031e5d18046817302b40638046812b07d41a68adb1886211c3e68049118621b469f8095087d02b602380f7015901fe19b86a104960fe436b84790ca61c7c15d80c5013609dc03f406787aa0d8c03340ad80d6011a054c6cf0b2901ae09d8bb8808f051401489fd015229ec4d48a3b126e0134161816b00020d2c023892907d2034c0eb81f5027a29d41bf8baf109a16ec3734047805204ec078816b1d362624056804703ea29d2023c02913fa00a409d80f102d6) (ReplayFast.packedGroup 6 0x2340bb8193155a27ec1748a9b05660f041df8037014d014e00680291136015c464813b08ce11a423184cf09a2008443f8047113a025c45b841700a6116c47585f303ea046c2ad85930a16019c1188239110202c43324097801a00a444d813b08ce11941ba805080af015c44e40518b02014202bc02911361604006802110fe00a444d813b08ce11a42628463099e1344232855b02c203c42dd80fd0e22105c0284053801a04ec3bc846708d2131426784d1113a37941b28057115600a4023889b00a6058440f85930aea163c08d850b003e293c03181f5090e219a02bcb6f0ece34643828b6280a7003426880f101f6178c40f40518d8a15ba00bc6fd083a1ed200ac5d3020e00541b888470f9a2b7447d8e88802b1cac3988b60801b01441248015001a005c02988c50b161d2c00b800d002a1a544404053802e00540068881002a003400b889d10ea04c41ba80570c460c3c34a8017001a0054311850b00c6025c050809f1692040c01488ab04da007c2bc813100a623245ad83dd1b52219a029c017001a0054311850b012e028404f8b4904da007c09885c7067208c411c805310cd0ce65ee84a91045014e00680530c4612140f3426d802e003400a8c0b110108be334822e846f19a4136407f8cd208da025c07f00950cd66fa804a82d705ac02541a7834e012a197c82700950cb61e4804a864f125c025405d80ba012a08bc11700950c7633483268623181c025430f8b52012a184cd9500950c1e678804a860319a455842f9978a012a0fec66903f909f613e804a85df19a418342df8cd2381216ece5700950b665be804a858f122402542c596e2012a15dcd5d00950ade68d804a855b396c025415d8cd20572152ccab00950a8e51c804a853f2914025429d99f6012a14dcb4100950a5637d804a852719e4025428d8de6012a144c68f009509d6334827484ef19a413b42818cfa012a138c6f9009509be334865a84d7193c02542698cd21c0a122c66909250836343804a83931a34025419b964e012a029c0530daa250207bc4150ee61eca02ac4150489014e029805112320154135893280a3005c006801504de0144455802112990156341805700aa1a140e4894480a7028404f809700a603dc5a4820d033624cc4a68021125a2f54098837500ae09c434a874b0afe394a106c0970142027c07b8e2d169103de02b805501ee251434681c98cfe193c4a040f780a62534010892d09920284334870312420724078810312220e7c07b41c984de2464098826505020ea44a0419b89921a7c10640f78b1603da029c1c900a60e7c1344053802e003400a8053039209ac4998051123204c402b83751cb6012c1328097033602cc44d894112420d2c0818281057608c464a8246850304c41a583170676247411c8c9884d7146c2c4826a8393005c00a800d115604c41ba80a1013e025c4a08b2d0b160722138c49502620dd402b82ae8393066c01480b31691014602a8051002e003400a82790d4209bc455804712220e845ec81c884df1a8402a8051073a2d12135c05700a21a7c25b405380ae014c72442678696041c62a42578b821512123c063199d04c64928017001a005412b82670262095c711892482632494123891100aa015c0984247924a014c02a82571242091c00b8015001a226c1cb839307ce0e4439f87610002015c692883f1626298a12bc017001a0054455802104ae005c006801510fe22ac49282690736250404b80a1013e005c0cd802901ca2d22134cbd91281099e43f841b072e3b0a12bc949124a015c02a8017001a0054124889b04ae22ac014826684af249402b805504ae099e098891084af005c00a800d0492226c12389210002249402b805500a6349441f8b13072e0e441c9873f07ce106c2b98d8d1299092602b80530b022c62123c9250142027c04b8055002e0034029801517760d6c582894d072a103c01088aa848b1dcc3d842418ee61ec43d9824118d60f141e1836309b1090600c836109b20f1a11fc32d1de908be18987028457174c5ac40e38352038c116404b80961c4a114c76708361eca10bc3dd0fb1065666c8aae831f171c5b3411f87da0fac7338b6681c704740be80e302ee065408f8aad0082330422a417d831e023a0b4c45908a60ce45374151872e0c0208cc76d07a61e3a04ccaf10e45022e5af808f05660644172404b950e012c51889e90116263c04c8a7902322a340a88e6d12d905460258a31029f1a5457c41198da63b5c1ef822f0f190266543804b023228c434a809882332a1c34a804b1462346405940f9869a0ec2045ca870116188c52d408b809628c404589af01b30e745ec408b809628c44f4808b14f2041c2e4857716b220047048c1112d9030e1ee8b868117012c51889e90d2a3464501834b013225b403181e901f6022a04cc39f163d022e4f4857d1885012e4f48021151e012c4c781ef02d229e4712822b14b626bc5438b2d01ca15d42cb8a8d12da173403180fb04d60542033c57d00c60fba025c62d009629e40148e3512d9012e04c8021151e08ac4d7808b139a27a47128a5b00ce286c535896d0afa018c54380e5151a012c5f2408b93d218640108a8f045626bc7128a5b00ce286c1a6843714d625142518a8d013225b40fa857d00c6310c078804b06d608c454381df17b21a5459686d715ce)) (q (ReplayFast.packedGroup 6 0x298415e80b0853307dc5298245033a15d428385030002002c2bb8a61159a2b2c299856f074227e43a58123134a0d2c13286830ce636dc1c041f7833a15d45c8419d94da07dc530819d134a299c14c896300520364513429994da07dc530819d1c8226920cecbfd0a0614040008a530d0a02c4608896300c6129443d8885158e21240ce872f1a0902c65298685048a141c2818001144e00a44b1858b1086056c4fc834b04ca36e433983e911a624a44248aef138602c4684422f886224a2115c2f514cd07de5d18a6683530e5c20d8dc5071a1ce4180419d8a06141c3374179965a272a0a8c5130b9618c2015c00700420004015812b9736068a08dc2390c35045e5968dd90d2a17bc2ee855117960212044c2f905b901c61ff8116801729fc005853f033a2cb201cc5970736058a00fc2d30655002e01c8a7500e225a40148a2d05aa01c4161812b14ea25a40148a2d1b220cec4c5800b0ef227940a88103011227fc00f8a170236327c22a81a9054208bc6ed8716803f279400f89ab04ca01c419d8adb107e2b0465380a307ce2a146ce8179071504ae4f2808902560b6c14c8a75020e002c11588cd007225a40388029145a0cec000801f135629fc68c86d713fe1c5c1a582650dd207dc0f942db94ea00e44b48029145a01c416ac1c905a90a6653a803912d200a451680710d060a6416aca7f06761b5c135829b05b21c7c2588e5e8533007c4d5868506f10a5e3508d18803f0a5c00f427f9d560262120c0bf018a0b8c5f78298838b1dc40e2411b80e20f6c045808f0dba1b2c617402f869a1d740008b6701fa1f0447a8ac110ae2c4c017407180e2279204ec291013a090205cc29304d60a943308303179d01c605c8071108627fa05cc07112d209fc53f8bd917b600a40ce409d8716046a038c9c9013a01c404482d480e302e44d5807107ce0dd40008a2d0056170c18f8773058e071c53f8685165a167452b42d595f201c20f9c1070ba6315205cce4300e325a453f807103e60364516407192d226ac11c8c81108a1f440388a750c46040c014800b190221143e8884715ba2fb411c8a65147e24ec52b89a11a42018c05c8257029a0ddc141832106321f240fd821f002901c64d5896900e2295c0318bdd0b020a6a0bcc6fd108205e437e830b17790a4e106826b065d027604e845d04b60d2c1498021150a0a5c4d58be104e20724140826b14fd0a5e0f986a1180625a2149c9c9013a28b453f834b08ba0a4c41f8b1304b603644d58be1041a09ac140829704e22a1214bc34b17c2083422e825b04d60a04374800100161d5c3cf429384b60dac5778a7f046226ac34e8293145a0e741a08296813b0d2c4e4884d153a2bbc53f89ab013a28b4149c1f31c8225a204ec293142e0d2c4e4884d153a2bbc4d5834b06da0e7404e898b01f630444b442c784e21ec2149c00b13920d2c4268a9d06d62b3c40c875d07560b2c3be427b84d61d020d4c98b013e021c0cc820b07a206a41168e6b0c420ee2114c32b06c60b540bb822c83e700840ea8a848017002c4f241d584f2011a0e8c2710f5d0716098827b012d06c63d887af0e2e33440ea8161060a064c2174139827207440e28454828f027c1e3406580ca01f43f087da8017051c00581b114fd07962c5829e836329d40148e3712d1002e5168c111506051c4b4800b0881007e51680d914fd002e53a801f150a16440058103145a0f4c1ee8aaf1252272441f88451582215c3e881b1073a11144d587b3175218445fe89ab069628fc5328a5714fe3694163820d064e2ef20d8ca2d07be262c1ee89c91a4e295c53f83c10335002e51689ff17b608a420d8d191b8a2d8c0058d270ace0f741ef8a57072627244c58a7f07820a4a00fca7f145a007c494807987a63b7200fca75003e28b43118c1114ae25a476e83dd07be1e244e4898b078209ac03c401f9a3e28b408c89290e6a1dac3b48bbd003e1b7c76b89c9131611d403cca2d00f2053c4b4407994ae0d3451680d9135608e40838371108e2fb441f8ac1108a28fc53289a100c60f040f2819b041a2f6c32f8ce708d601e43e24147950607cc0108a2d0362116c00f89c914fe2f544b4807114ae347c39a876b177a11f436f8ed70cbe262c1e1820c803f0f740a38b4f17ee1e3c00f86e505b506c63b481b1078a1b243c541b194fe1b340d843c594ae00845168769042e27245c5898b17aa25a41e18a7f0d9a0a6c106855105b10f0e0108a7f078303ec51680d9135608e421a8063108a1f445ee8bdb17b107ce54281f315050ea620a83d3048107ce0728a7e81030ea4040406180c230f2071c68504ca018c1a58001155e310c41f884503e62b1c3e88e131d0a05b2006c00d01c505f6006817c82d300340b44151801a054204cc00d0131022e006808a845b00341164111801a0442047c00d011d01160068044808700340214081801a02021dfc00d0b790ece00685a6828700340a143a9801a1522005c00d00150566006815884870034121409d801a02721c8c00d0e190e2e0068b5e866300341984369801a24521b1c00d15590cfe006846286730034267432b801a0caa136c00d098909260068b16832700342154161801a2c32098c00d15e1046e0068ad0814f003455440a1801a2a6204fc00d14dd025e00680a680af09ac1068662806f00341ea84ed09f2) (ReplayFast.packedGroup 6 0x30c4f1834b005a23743a4812f06d608c411c89c714ee02a462386d709620bba097cb0911ba1d2415580c3073a26a44f1802d025e08c411c89c714ee0cec0548e5f188e1b5c703871709d609a404d832e825f2c244f18397156627f2061c29f029200b453e812f0ec207244f18b09072e27f41a5839d1352030c53d829d138e08e41b5883f14ee09ac038429d87fe1d841a5893714760b0c01785cd0b7e172c14e883f0f9a2b0442b88fb0de21074550429d86960dac1188a770dae0a8a061c29f0aea0a74584839d13520e7c4b38063018629da097cb09073a26a41cf896713c628541e5812f14f60f4c3b680d1091e3b7450c898903d2019c14ec29d14a904be53b862314ee09ac1e5802d14fa1d5c4f18b09053e15d40e4839713fa0d2c1ce89a9073e259c0008a3b14aa018c1878e5f0916271c11c836b0f8220fc42387cd0b7e172c589881711f61df473a86bf11120b6430e812e8797072414643c987260d7413a43c38796329a1e0c26506a6091c59d837c805b00b41388a7707822f62016c3c302620d1442e871d0a4a29541858ae90e9a1d2c01681a7108215946c38690878721741e187710ede1a441e487b50616185405043c987861dbc3b886910e6a2c24138802d14ee3a0c52a43c396120b1c1e0c02d074329543118a76805b0e5c4fe839d13520e7c4b3885d13c6018c53b83a11d5602641a282ab1b520f044e38c9f0dae00b2061c9e3073a26a41cf896701863b7410d88e487830d14031857d092a28ec6d489c70dae397c38f86470ca202fc0718ad901f6362a1d0c4950e6a397c6d489c68733019c4c442ab90ba0a360a4874a84fb052459642258eba2b820b4c22b0f6501161e7816908a2084c04f400f84d60a340ab8bcb0d8e1dd435e827d001e0894022425f8b6e0caa069c65f0cc211ac1188ba50a9500ce3bc87350eaa1db43b4876b0b22034c1e482310da6008449480330496036434e83c3078228ac51089bb0cbe1d341a684d708d613cc1cc83a10e961e4c1b589f112b615d41f1883f108e0ffc1af8103030e215c56e812707560eb45fa854b055614b42d18453102210fa019c5910042001c019819b87ba3b7206ac25f10ed00ce1e487690ed60e3c06a86d301a61db43b387350ef205740cd820d073e197c2798793089a00ca06ac5910042001a015c02b01a9038e01580e2844f00ac11340df8056037a08fc02b023d06ae01581aa88a700ac699421f8056087a224c02b1549035e01580d6857f00ac15f444180563b8221fc02b124d10e60158e64885f00ac580442b8056354a210c02b1c6510760158d0c883300ac6d2440f805635a20fdc02b03f5103601587e6881700ac6b64409805611c2201c02b1aa910060158b3287f700ac26043f980561ee21fbc02b11210fd601587c887e700ac3f643f180561fa21f7c02b14990fae015888a87af00ac3e74251805630ea111c02b1865059e01587f681470ffc2bb8ab5020e172441f8847099a0ef4560885717da2b7405183ad1c12152c12e816708de334a00cc22304e9003e007801904a10f2e59d824687931dac3b484b901a60f243b587690e6a199433087930d3613cc74b43c98e6a1e1c60043c582460d7a1e1c0d913ad0ee64c48d05129d034e06987690ed611f41dc43c180422ae2069c7690ed611f42c887370e6a1a7432f86630f0a157401080d30ed21dac23e80d907731a541dc40c3846208e406189c687731dac3b487350cbe198c36f86e1071f00745c9400d801a3674043809e86f3254c01489ba86ef08ac6c3437182921d3a015c02b13bd0a5614a871c8173083405c42478d0a091a08ac4c7022906e63a281b8822f039408b409d882a0272030c57d00c100c62be803086db1a6465443638c3217e219ac6190bed0cbe30c85288657186430b43038c3217ea005c64300150bf6320800a85f318fc00542f58c8a002a108c2110015084e109800a8407080c0054205840a002a16ec5d900150b6e31d800a85ab18d400542d38a4e002a15ec63700150a86291800a8533183c005422b8c1a002a107c51d001507de2f5800a83d717a400541e58c66002a0cec59b001505262c2800a8163163c005407f841e002a015c02b039202c44b1807f144e00a44258a6080ff05240588963072e27e40f28a6100fe07ac442407f805601fc0ce89a50162258c52981e514c2299c19a800b0af6018c2818501094211ac15d8e6114d9079601581a98b020a7a0cec02b0539060e2cc800a829300ac18340b18056079203fc6a10e9a0e844b18279073a289c010804714e100ae0158e3714cd00ae4b1807f001602c4513802b005207d40238a610292389452941498a0a140c280857d0d0a018c2ef40b180fe002c4b180b10a0a141c281850100022ba44d28bfd14a615f43428063094a21ec5638b130ce63b2c12d826514e206a44fc407f8b0a02c43bc85070a0600040a48dc513f20d2c03f8b5318120e7434189a504ca19cc467890905f901fe6e289f90a0e140c538874b0e9e1a0c1ce89a504ca36e433983e711a621541c0812300fd05264b18a27005200845308a710e96229c0ea83a3114e14cc0a4838f048a12ac1c48182816329b40ce857503ee091452980b112c615f42bd800b14c214cc5a98491165229c47058021072e289a058c19d0aea02c462889a481630a640fb8a6d0456)))) (q (q (q (ReplayFast.packedGroup 6 0x1974177843109d627ac19785c7039500d60878997001e1a14596858113c603944f6802113ae283413e89d30d2a12544ec8e5f02ba03ec16086bf1abe27ac3ab85c70ef623d44808ac1105602a4018400f965a16044f1810f132e018c07289ed0042275c506857504fa274c34a849513b2247c135830f1cbe122c2b180fb006a27ac2e380370eae24a4007806d158200c40938061120223ec47f87d7103a228c4618c1d043a25dc01e846b0942150c0e980710a2a087c217840507e900f607289ed0042275c1e8826b17b209f434a810f092a015c0de86d51a0605fc3bb874106d2010401e819f089e082c1c5832f052901c62e3821d15821d5c03188a10942150c09e85150a261cb4315842f080a1e6c0ee82a90445018607289ed165a16040878495006a27ac3ab89e31d3a09f201bc7611d3a01c447a403580660c42018c0e513da00844eb803115d2265a018c91f13b203944f6810f01d600c440188bf100a1fcc3e88801159e1ffc563806304f215ec29f8375092a279c34a80350a2a00dc342830f0916128423582d905761afc4f587570b8e1dea01bc27906ea1254030848b061e02941328af502da1e6c05a403593ce247c4ec80e513da043c075803110022aac3ff8b13125215ec01089d701ea00d4237821d11f216ec08c89ea806b247c4ec80e513da24a4075810f00621ffc58989e701ea200455588030af600844eb8035027614bc61c89eb07a61db401b40358e8a0dfc1bd842f006a0d5c1aa8261081a2dac60c87bf101a05c207ac745020203d409d837f06f60294395825b08720a043018e1c82771d1420384030872392a018c0630af61d14018814d1aee040407a843906f6090c1c040eb829210ca028cdc505ae14cc58c8051055e04ec0758c5c85230f246ba427b84d6083419382c081cb10cc68980e504f6275a0f3c1e701f509ee2c0858b13c600a44aa40e595d20e5c4f380e504e202e442086d50d8e340a072cae9132e0e7c4aa839713a60524072858113c6171c4f3862313ba1d242ba82df0e8e099414c82910daa1b1c13d8ed91d2e24a43088b56852311ac132874713ba018c4f1829113aa0d4c0e5827f0e6a1cdc33082c104620a7412387a9104215cc5608c9a83971d1c342834519a21c7c3748511114a129c39681cb10f50a463b9841500aa0a443d986f5013218442868e9685332f2c14c89290ee6105414887b3013218441a2804d1a050a665e582650e8e1a141a9827b0cbe199c32387350462091c6ab882084f70d4c3ae86bf0daa340c3b886110f021ecc47a83e71b99079619d80fa825f1bd4151812e81cb27ac3b389e71abe1a5459680e516b605044f1802913ae111422583df0f6616c438f81e509da0d8a12fc58102f5037606e8530825f1b2c097424b83da03ea121cdaf080508de1ee80fa816302c43a7419785fe065a0e0c2b704e21c5c05081b08373078420381b8810f030c17c82f50532021a0dcc1270372180c0e041cf839e097a116c65306c21d02114c7590eb60faa108c07f08b1080e201840a839709940e541f78b9e34d20e1c4e309ba129a0d2c35d147905f600b80c305f905e63d4829901421c6a07dc0fb139e06940be81791cda26d20bcc9c70b0205e20dec20d05b104ee56685810a660e5c63440fb82fa03ec4dd802102760de44e38117139503ee4e580d9136a28340de89750c4626544db869502fa03ec01981a5137a270470487ff100a2b043e887f303860a6c19380331a3e0c242a882ba838715f4031834b00021a141328ca717ba37ec0b682f1046208d411e82231d9a294464941bd80660f7c3c6878f0bc21b3419241a5829205e20c8c39719b60e443a6417d92a6162c0bc417b8bba1dac29a885e82eb030c22b4147863a1d02088cc6d0581043616d845681cf11b42004091816214cc11b408f8422080c04b4085810a1102043c2a1012d0216191831b07ad01ce3b983d5021a37240b084270852081c27d40379abe1e3201acdaf074e0df4092825d0f75007e0cc801f0992134c0ba887f011a0f3c3658110803f0f3c00f8229006e05f401a80850eee05fc1168087011a0da40a34035833202440d2817b02ee21fc02089fb006a0ba415984ef019a025a01bc01f079e13dc04781c3071606440bf82b30486021200fc01f0dae2a2a00fc3cf003e2bcc04f833b0379007e01b808f03320f3c00f82e1013e104c04382e5033e0ed41dd804110fe043407380e104f602140fb84ed06560334257807304962a2a13dc5ad0ada15cc16f827b151500de0bf803701090b861e7801f0116115201bc19902f600dc43f41bd83322fcc17482e1011a0ae443f81bd01090a06106826b05010e860008c3e86530e842c8878b0f1a17cc1ef8a350652068a1d0c6c90742376454543a18bc2380a0d5c25503550c66063895f15690b5e3b88c8b01d10aae11581490ad50a8e3d882d3032504be37a8d87053204ba14ec65f09d61c52134c21f1e0508ee1f68dd2846f08ac2b5421385ae0b92102c695160d04be053871a81870814109809681530994031824702da2cfc11d83190642088a016c02d14fa278c584839f072e0e744b389fd13520d2c06180a9107e211456087d1107a329c50a8405025e271c19d83cf17fa2954123823114ee1a5436b81570e2e08dc170412f947610641d040a996120e744d4839713fa) (ReplayFast.packedGroup 6 0x1b54185871f0dfa147c04b40d58d0a040c2e3853f0e7a0d240d6823915de2d646218c55108e200441181e115ba0534143821d01a901462c0805080a70074029420988c2227c6b8420593e227f40148956800b001453b40538036004c02988c483bb1cdc1554005800a28ba0cdc76903b903ee0cd80fa81cf039c07d40a5814a03ea01cc2c30071008e01180fa803f007c07d407380e603ea022c04501f507b610980fa83d7081407d400d801a03ea04ec2c30139020604080fa83c7090407d41df85860e3a0eec21701f5074e11f80fa8117022c07d41cf83be03ea076c2c301d9034606880fa825304a407d41cb86da03ea0a1c14301f506fe57380fa837b2d5407d4199833203ea0c0c2c3030106b672f80fa834b367407d41a385862bda053c0a701f5064e63080fa82e32fcc07d416d8c7a03ea0b5c2b901f5023604680fa82cf0f8407d416585c603ea0aec2c304a5053e16183e4828b1b2c07d41418dba03ea09fc24f01f504f619b80fa82770f6c07d412f87aa03ea08fc05f1ac504663b58f0a821f1d5c0a241018b0200b207ac75d06a609945f0884d10a2206456787d107561e0416582c90509030e0618eab002e0af40bc40ef9c4a0802075c03312d5039e37283dd06760b9c46f406b80d6039c1cb8cfe81cf01ac4ad802100ba25c2035c06b1421032e1ef855e818b1d9c180406b92d600842c88971086e34a476e8695165a1b4c08b8dd90aea06c44b385bb12aa1bd437e85a5129e019474d83e301a601ac39e86530f6609d42b38394816b09c4144822b03a2361c39a87710a1e05ac147830a814b064c19e80a504e2083438b40a583260cf418a85250a3e091434a8bd90e2e0e2437a88830a1d01ae3b3806b025e25ac0a082dd014901ae4b587670836064c3ca8141169a1a54694811703da254403583628153083436a829c814b07ac287406d974601b203ec317063e1c7c038c6d701f501b64b38bfd12c215dc03889510b9a34a4036800f12ae1ca40a2407192ce2ff44b0857712b617340f7890f12ba003c74d820919b22cc443588bd088606fc6a5406d9c42255c133800e80d71d343a5827907460e1c1c4829305be220a032c94f1cf2047403283a912b501964b38065001e041c2dd8e790e9615d4019843700d638844ab82671da614ac423822d102a2b74146854b03de11ac24e81650da606c4069866718d61cf412683cd118a0f9c0d680ee80d710dc3a680650e9600cc1d18ec706b610941db87b30b121e242b0856704f6069458286fd04e901960198d1e8073068c010869d00661b4c6ec8edd03620f8c37a85a4804b17bc5b7402386760f3c22a4009951600845174005805225aa001ce2f04720c7c004806d000620d455a8b4b15be0012004c05900920c7c22181d71ce238bc21e80cb047201ac17d82f7001223f44228e75086a0dac078802506a20d3c5d385bf0b96171c2248a3b13e600e44ae4009809208e43e88835050a0b3416780650d0a008c27486c100fa1f8c3ef87e500e224146d3800880e327cc4ae839b060d00261fc875b044d000e024831f0886078c717843d019608e403683f107ae20d44168003001224141b587cd11f60084002406d9c5e0c7c22181e3009208e421e884515662ad40108166800b10f422181e300920fc44168003057e032c73a800502ce0024113875b04d21082004c3f1105a002425d842b056100160008ab50eba0d3432b811e800701240028003004a008c1b988450f9a20d447d82b11cea047a032c2cd059e008c27480648083160453d858b12de00a45198dbd1a32281400781030082075c7488801153a01ba020c58114f6162c4b78029146636f4007810315123464502806304f216242ba806d008208e42dd85c918562644423884517da205c3e88bff048e1894187848b0aca158c250893908d6108c16c406d801e25bc5448a7b005228cc68c8a0501f60f3c030899100da16ec006406d932203ec1a58103000200a45198a4b00de20fc4238ac117da2b7403d821d08160f9c6ce404f8206013c0928d9e80c3040c70485c910022aac254854b046211ac25e8666808300a45198a4b00c63464502800f00020d2c081823906de12a4423884d1002208c56e8e09029a01ec10e899107de102c1e88ca1050500f638e830b065e22a404d80c5170a09da01bc04712a100d65b28998806309b419c8334801f279c07289ed0042275c57480e513da00844eb800f029e2552007c997165a09f407289ed0042275c50689d30e8a1a54087849513b216044f1800f048a00dc01e8929006a191c39a873b0e7a010401881230ae617fc0e78061104220a45898bed183a25dc1e88b5b078e27ac1f38c6280c31a140318bdd015208c402bcc4701f5010634a8bcb01ca27b401089d7141a274c132810f0d0a018c596857504fa1d144ec891f10a2214c3e887f30fea2fb45ee816d161635dc11883171d0a1ba43758c470e3a0c2c07d85111a060c84253859f01cd00f613287450ec20d4c1ff883d07822134428823110321f44623816d027e03ea01bc99701ca27b401089d7141a274c0078265021e1a1459680630aea1d1434a846b006e1d841ff883d10a2213c3e887f3121205b425383170a22323438e403788d6003c596858113c6043c4cb80630aea09f407289ed0042275c50689d30d2a125449480350ca2)) (q (ReplayFast.packedGroup 6 0x1461d18bd9000900e6009800717fa1d9c00586a1007229440de816d16de059c2768363015a0cba01cc0290072001201ec255010900d64b7802914f5002e026801300160f2c1228149165a0244002401d92c200a452a401b812a09ba005c00b02d2067414f824503b9002e0ce829f048a07740ce829f048a0394009815b06ee0674596800b041e3582005c19d053e2cb41b8839b0036004c003800b03ae023c1248313084e1c6c4948b4702822344500400b8456002a00dc01b06e2004c0038047053e067405a895080370dc40098007008e091400d819d055608ac39b87af0ae21d2c38581550015006e4a88019829239a200bc6950d4226b2009c0170ece004c21b879501ca00d400d80191a56007200dc0170ee21dbc0098437009a0c344fb8d23041e0e5c20d8dc50722043400d4035806a00f4026c183172100f600b87710ede004c1868a59041e005c39a86950daa197c0bc84f302f900d61ba80e5002e1dcc49487670e6a004c5fe8a5d1822258401a80b3005900d62e38579020601bc11288470d7e2b7447c846b1e32296200ec7950032281200bc017068a09fa00bc013002e2bac34f874d002e004c1ce80a8802f2ff400b8bd9010d005e00b8271048a1bd47558013072e0e7c4fb896101ca09940288099010e00b434a806f107e2b041d081231106013418640178f62107c09880a1002e0b4c38e8695010d005e3d88131083e028401a8b630026005c4d1839d0d4200f4183401796c61ec4098841f014200d413c801d002e021a01ac69f03b5007602a8b6301ca1ec420f80a107ce24a400989f7194e213454e801d0d2a1c5c5f28070803b1ec420f80a1010d004e00980e4803705f43d582d508ad004e01a80870d2a004c36a871f0a3e13ac32f873504fd004e01a80870d2a02f41ce80c30dea007439a877117920314009801b067e01c432f401d81861bd401a80870d2a02f41ce80830a6e004c00d801d0e7a0cfc32f866303be01c2041c6fd092a02f401a80870d2a0714041871f01920b4c05f8ca5072e0e7400b8245073e111476e805101d2220c18185b3027203840cf4083813a125405e8397073a00d404380170d0a09141cf86d300e2184407b87b312520f9c222827d00a203a4441802d0b760c0c091808306be03d44b740c3817a0e5c1ce8035010e005c04e8695073e015438b86c700e208e406180c50c222d1a062c7350ee22f24009801b03be0cfc33140c38f6a1ebc1f387710a1e0f0c6624017965a069c138829301c615943d78017179209ca04ec035010e1a5405e839d013a09c415280e30d8e2104665409d817a0e741cf8951072e266401a80870d2a125412280c307ce04c404e8d8701aa1c7c28f80c481ab02746c383e712a21b54062cccb00a2220c1e2802c813b1a543d687170d8e0272061c0bd073a00d40438695056a027415a87b30d721dc466586d50e3e13ac32f409d8c2a18440d68cca806b02f41ce839f072e111c1a280a103ca112c19982b5038a027449480c3006a3b7406289511362332c30a86d5165a15d434a82b50f6a1ae43878661022a197c118802d08d613cc55a810302fa211c56e88f8818b0c5c11c8685036621143e8828b050a018c1328956806b26b46428034818709c45b440bd97b20c1c0438341135a1a145ec8087068226b40f28317060e1d341c881c7140102a65fe89a2810f039457489ad015230440438a890ece0b140688c85017a00d45fe8a58806b280401a834b12d6325412340bd858a0e5c0628dc4810f02f40438dc51401021e6088ae9135a02f4061802d12d6000405482b50f2e3584071826501aa1a7c28d842d06161c7c37486fd0d7e050427a8087190a12cc2e38cdd1ba2122c466872d0ce9035657489ad01520ad4608896b017a030c01687971ac2038c132834b039a000452c824500c615ec6fd81230ae215bc115852b1ba1030e6e280b2817b160405482b5017a1e5c0618d60817b10dc3ca801914020e5c0c880bd05aa005a061c0e305be036460881cd005a15d457489ad12d602a41a580d50282040434f874914b2115c03181d71892030a080c14115d226b40718265069630444b5800103a61c7c04b851b14b209fc30a80630e6e1c246fd40e384e2072418540d981520ad45748c1112d6026c05e83970e9228043cb8d6104960c2c13880d5935a0d2c6428aef108a1f44123866c817b30440e6802d0aea2ba44d680a912d6290c21b8795060e05d400c8dd10e5a16240718a58815302a405ccae9135902a620d8a01082a24a40988c1104f202a413881c910960a94185871d108200b435f82d31ac206ec0a28a890b8e039401a8c8518cd02a620d8a01082a24a41a983e717c2213454e80e515b600d61ba80b3039900660038779006a02a405c8a8b1a32072420d8397003235d41c980d50e72292200ccd19072e04dc0508cdb1c7e036437e8705075e0e2c05e801881b30e5c26185670e9d006620d839700320c043a740198e721dcc1c6814f03fa00640b240d588360a4205cc007052e02a65008035800e2cb450680d9140e02a401a810081532834138826b017221040548cf4806b28345ec839f12ae040c2e3857501b20b7c06a80f705a22d6462a88010a562ff42b9803519c903565068bd9073e036434a8bfd12ae26642ba89f7006a184430a8561014203546268cc5035b) (ReplayFast.packedGroup 6 0x10ea013c7730a7e31d4013898d00e604bc0cc88810226023401481f90326010a012c00500162ff452c85770e561ca40128afd00570044002800b17fa29642bb8a8918aa16ec2e4803b1319009639580110ee62ff452c80050a7e000c0058013000e03c4083898d199200940148a8900370f64783801a80531dcc3bc8027025e0664018808d03f2010c053820700d2067c066817f0a3e0cd2012c01100060304500858b0ee62ff452c800b0026001c01d8a89004a05dc0218027025e064a013c05119fa1a141f382c6804b09e43b980250c2a010c10380b7034204bc05d805102be058c34186850ad20222012c7730f663bf40b08cfd0071006e2a3803b0bc23582008c0030b16004200bce43000500464948013000e0014001800b1cd231643a5829f135a280418c80c70346213454e8acf1da6063c4c68a8902ce1422002c00317fa004c00d859715922cb414f80e5048a009415a800300362b2c0028013154e2ff42cb829f048a03945968ac9001614cc0a9812d1b9618540128eb70f5a1eac04b84c900220c141978365028e1c6a002c01b0006165c14f874b002e2cb45658a0104ca03941a58bfd048a1a0c5648013000e00a45f088510fa2009c214853302a600947568eb70ab600fc00280a7028a05ac0b240278036000c2cb829f15922cb40728bfd048a004c01340298036000c2cb829f165a03945fe82451592004c1f38027856a00962cb853302a6056c73b855b09e6358200ece370005006e0018e3714ed001618f80ae8007004c00d80050026001c0058025003600d400189e3007a26a44b381f517fa007403180370d0a046c0138067131224dc51d8029125206642be8c2d01e22f641d181430b4204fc44d402980ca2ad2013c0270026001c005801b0006278c01e89a912ce07d45fe801d00c600dc342811b048a08c40028bd90d2a01c43338157074601f4275869100a60e2444140278026001c0058025003600d400189e3007a26a44b381f517fa007403180370d0a046c000857d147624dc7388027157621a4435886d10e208c411a8a9d159e200c4618005020a07fc7488151037e08a43e383670056191c47384bf0fd5000e00980070016009400d80350b8e00f40148951006e2ff400e86850096039418f823900a22e9c48088731056000a025c013000e006c025803d00522ff401b8245000a2f6434a83a303a6029415a80530496025c0ac83af0c2a132a029c0530582184435c404b8d7e00f4009800700522544012801b006a002c2e3804b0f060c7c00289010daa1b1c4398053087a1dc4023c611106500f65fe8037048a004c003800b004a006c01a801d03aa0394487895d12ce15dc2e383bd008e361c01e87730f660f9c2148161084a0cc4102819501e23a6c084894f00aa16d435f8783000a23d436a8ac100a611dc091888280ab0d2c000851f019202fc029817f1106067c091812f06fe213454e8acf035500f60238d8701ca006c009800703aa259c0128bfd003a002c2bb80350b8e0ef44ae890f0d4224a40c780fd120204244398849156a08c401e813d009616d40f1832f09d6072c002404b80e2001201ec23b0079011e009800703aa009400d80350016259c2e38bfd003a15dc35085ff0c2a011c1988929031e23fc46186270a2216d438e86f50095011e02386f500961dcc00980070c22185402980430a3e0efa025c013000e006c00286d500a9011e3b98013000e006c35081b10f6210a4198800506161b1c4208052806f004c003800b004a006c01a8bfd003a09c40e480370ee606c415b81d10d7e17fc02381d50662259c38e85770b8e144470a8782808f00dc3b981d10096072400982ad0aca310201bc013060e01741d189290036004c02e820506a6001c1f4832d04b609c442083070392009401a81d505e60a3c22e80e30e2e06240a28052803702cc69481a9003624a40098007004a14fc5fe800b01ca0d3401b8047121e25844ae896f0d0a01440328ab515b608c411e823512d6079c0e7806d09060cfc067810a80cb1d741a68001107e1f3442b886d11f608ec5e18e2f16ce2a841eb83f50b9616fc1fb86490d5a239c06e83b080a308e418f836b108a1f343e8886d0007000c145404797462ff40d4824505da0094072800b0026001c6948037003624a45fe81f5069a160477b875d14b215f40318b1d138a310a00dc53f004a2ff40058013000e1dcc0598d29084a012c1ad82b50f6601945d1804700a2006c299841680a310943b98050808f011c07281f5190a01ac52e857d00c6019c61688f30ea101ae0fa8047068e345c43580ff01e62a745678aef01da0d3c5d3893f1486172c3df802a80cb2e8c4b540518b02020201cc12f016d00965fe879500a2045c12f8013000e014401c80250db2014a01cc0391252014437a8ec70165014600980050026001c5fe801d007224a4094800b0f2a1a545ad80e507b2019409981f5005208e41cc40398ece2ff40098007074a00e4035802900a2020c122800517b21a5468f8b5b0da606c40ac86f5010a1a441a1824a810b220c1c485b080a300e45fe81a9048a1e5408b8767159a14cc2c0856f02f6217c1c28389026a17bc15a83b2804b1e54772802500a500e60598013000e0e9401c896703aa0142041c7670026001c0e481c103a21b2436c80558c22014a01cc0130072))) (q (q (ReplayFast.packedGroup 5 0x6040a58d2f03160e0c19c81b502e608643de4013801207a42bc85c90022002c0078001073a0e5c49482d11a4a02ac6248b59107e211c394872d0092018c02d805f100220540a5818d0316076403a80190036079400982370336294434f81ed0e2d006e42b8c85054e0eac110825d05f6035a00cc45f01be21da00ac00903d200b42bc800b001e001474d85c90022000c34a80fb0da62d6c00b8239086a10c422584a90436034c41f884712521c5c400804900b6017c1358c6d102a2b740a582eb031607641c1840901ae0fbc1ac401180160e74004800317fa02e434a801113621b4c0198b5b0f16112c38f871709da0cbc04d8c6d17460b02008c00900160e740028951001e0044736802c80232e8c05c4009809a09f400c89ad02920044004800f002a006c016810300160e5c0008003151624fc5008a590696018c2bd829f048a09946fd8123024a15bc295873701a22a243ab81f3131a01fc0d283e70786329c11e884d15561fbc12b84e104a1006e0058015072e001410040158006001c01080da80130f2c00c800f04fa002c0018015072e002200ac27d0022002c00283a3051a1a7c00a8201005900566428259108a26b43e88a59048e2802008c00504fa25aa005c00b000a2f644b5400b8016004400d400b8016001c0148031005615ec00d800b0d061a5435081c9135a24fc5218063003a003c0818c85185a0964423884517da2b743e8814d04ae0a1c08f81af04c60fd40fd821f0029007601586a10d2a26b40318a430d0615ec00d80350016001c0f2801d004e003c022898d020624a42e981f316b2341462182250a5a21f441f81d703860fec42b84570d5a0f9c5da403580062f64545403182921d4a015cd2700360dc400289610023002c003800f1cda0042014c0b10059009e005800703ca04ec108401d8016001c0f280450466003a00dc74f02922f6400d8abd1359006e5668d2d17b2002c0038025131a00144b5802d1a4e296400e801b14a10076002896b00c600944c68579086200743b4876b1ac2039c0078239043500961ef811903761e3476b8214803b034400dc00f002f08e40904013825203440cd876b01ce0c32008cacd0059002e001843717b20022002ce3700063044004400381ca007400180171359000e00180050696210c5004005804a00443b98bfd14b20014001800b0026001c0138a890052006c4c640298026001c00580050022000c5fe8a59004a009c5448129063e2bbc3e6886d005216ec4238815107e2b1c1d2893f000207bc083818b0876063401581b707ce01dc3968185058a203c342819707e500a63b9803b16de26340dd81ef008e) (ReplayFast.packedGroup 4 0x27c0b88f0f1d2d006600180050012002c1cb800f002200b40098017002a24a400c801b12e2243c4ae801d12de171c01782390f81007600280eb0195006e4948019000a00240058397001e00440168013002e005400081030af201bc41f88471582215c5f68add1ade2fc41fe807b18320e0c1f883f51016103c00d83ff0de20eb4092816e803700242bc810300de211c56e8c19000220fc56083fd0f9a23ec42b800306522a442e38dd11d12168c0fb80f90d5a35f200cc003000a002c0048397001e00440168013002a005c4c9876107fe253c2bc8103122600041dc84cd107e211c09281271582215c5f68add17e20eb403d8c1902de202c1f84017886e255c4d3897907a20f7c49480931409005621b834b05a2321c4d340138012000c002800b072e003c0168013002a39b40168003000a002c0048397001e004c00a8dbd0af20044544862314ba005c030401592e2255c087896e8027002c00780051d3600b400485c900220e5c001801312e2243c4ae895701d60d2c0688239086a211c5fe8add12c215dc4b58c350da6028c1174013801e001474d802d002a004c00a800903d200b42bc80050016061c08e800f1d361724008839d074a04a41e988d508620574642843509f212a410d83bd108e0d8c400804900b2016c40a8add0b3e)) (q (ReplayFast.packedGroup 3 0x2a22000c02d0012006c2bc800b001e040c00c8003000a0e5c0088013002e005400085c70046007c006801d0eae018c2c682091e4e013c49f8235047a213440087bb00f6080a011cc8103e2315200ec009005a171c00d85790016003c0818019000600141cb80110026005c00a8001003e00343ab858d04121dec7938235047a23d448088fb109a200449f81b9114601ec2058405081100360f2801907a20014001869500e2022c38f87170046003404f841109da1494088401b8012000c0028971003a25bc01685c700320f440058397001e004c00a80110f8208c44b58239037e07ac34a862300e2015c0f2873d0ca2) (q (ReplayFast.packedGroup 2 0x39b44c8400180320024007802d0036000421880111cda003442c4011801e00b4004801b1cda006400084311511000635f8001001a0044369885880231afc000802515110036016800b001e006c081801907a2001400483970022004c00b800d047230ac42287d1048e0a7c0208edd0049003600c8129001a) (ReplayFast.packedGroup 1 0x18001000e0084002812a800300045d18001000a002c1cb80ee8003004c000898d00260004002894f00320024007802d00f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1724098 : (runProg 6 (evenMask 217) (s1724098,get4 s1724098 0) p1724098).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h50 h56 h58 h64 h90 h107 h120 h122 h123 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1724098 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3433,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z788,(R Z4044 u50 50),Z788,Z788⟩,Z1568,Z2385⟩,⟨⟨(R Z272 u5 5),Z3656,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z982,Z4148,Z982,Z982⟩,Z1757,(R Z2645 u123 123)⟩,⟨⟨Z455,Z3879,Z455,Z455⟩,Z1151,(R u37 (R u7 Z1962 7) 37),Z2850⟩,⟨⟨Z644,Z3967,Z644,Z644⟩,(R Z1365 u28 28),(R u124 (R u107 Z2252 107) 124),(R (R Z3183 u30 30) u58 58)⟩⟩,⟨⟨⟨Z35,Z3508,Z35,Z35⟩,⟨Z833,Z4065,Z833,Z833⟩,Z1590,Z2442⟩,⟨⟨(R u71 Z328 71),Z3708,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1023,Z1840,(R u124 (R u120 Z2691 120) 124)⟩,⟨⟨(R Z492 u90 90),(R Z3904 u90 90),(R Z492 u90 90),(R Z492 u90 90)⟩,Z1194,(R u120 Z2054 120),(R u57 Z2919 57)⟩,⟨⟨Z700,Z3986,Z700,Z700⟩,(R u124 Z1440 124),(R u37 Z2278 37),(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3564,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z887 u50 50),Z4090,(R Z887 u50 50),(R Z887 u50 50)⟩,(R (R Z1631 u28 28) u64 64),(R Z2485 u128 128)⟩,⟨⟨(R u71 Z365 71),Z3761,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1075 u69 69),(R u37 (R Z1888 u5 5) 37),Z2762⟩,⟨⟨Z550,(R Z3928 u50 50),Z550,Z550⟩,(R u120 Z1226 120),Z2122,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z728,Z4005,Z728,Z728⟩,Z1493,Z2335,Z3323⟩⟩,⟨⟨⟨Z159,Z3609,Z159,Z159⟩,⟨Z922,Z4114,Z922,Z922⟩,(R u37 (R u1 Z1678 1) 37),(R Z2589 u122 122)⟩,⟨⟨(R u65 Z415 65),Z3823,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1124,(R u37 Z1910 37),Z2797⟩,⟨⟨Z596,Z3948,Z596,Z596⟩,(R u121 Z1279 121),(R u107 Z2197 107),(R u57 Z3118 57)⟩,⟨⟨Z765,(R Z4024 u90 90),Z765,Z765⟩,Z1546,Z2365,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3439,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z796,Z4050,Z796,Z796⟩,Z1577,(R u107 Z2409 107)⟩,⟨⟨Z288,Z3663,Z288,Z288⟩,⟨(R Z995 u28 28),(R Z4156 u50 50),(R Z995 u28 28),(R Z995 u28 28)⟩,Z1763,(R u124 Z2675 124)⟩,⟨⟨Z460,Z3883,Z460,Z460⟩,(R u71 Z1167 71),(R u101 (R u71 Z1988 71) 101),(R u120 Z2889 120)⟩,⟨⟨Z653,Z3971,Z653,Z653⟩,Z1373,(R u124 (R u107 Z2257 107) 124),Z3204⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3514,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z847 65),Z4069,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1595,Z2457⟩,⟨⟨Z334,Z3715,Z334,Z334⟩,Z1030,Z1845,(R u37 Z2703 37)⟩,⟨⟨(R Z515 u43 43),Z3908,(R Z515 u43 43),(R Z515 u43 43)⟩,Z1209,Z2059,(R u57 Z2924 57)⟩,⟨⟨Z704,Z3990,Z704,Z704⟩,(R Z1468 u30 30),(R u37 Z2296 37),Z3251⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3570,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z902,Z4094,Z902,Z902⟩,Z1638,(R u57 Z2499 57)⟩,⟨⟨(R u71 Z369 71),Z3769,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1080,(R u101 Z1892 101),(R u120 Z2781 120)⟩,⟨⟨(R Z567 u28 28),Z3936,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1235,(R Z2142 u58 58),(R u124 Z3098 124)⟩,⟨⟨(R u71 Z740 71),Z4010,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1497,Z2342,Z3328⟩⟩,⟨⟨⟨Z178,Z3614,Z178,Z178⟩,⟨Z935,(R Z4121 u50 50),Z935,Z935⟩,(R u101 (R u65 Z1704 65) 101),Z2594⟩,⟨⟨(R u65 Z424 65),Z3835,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1128,(R u37 Z1915 37),Z2806⟩,⟨⟨Z605,Z3953,Z605,Z605⟩,(R (R Z1309 u28 28) u30 30),(R u107 Z2214 107),(R u121 Z3136 121)⟩,⟨⟨Z771,(R Z4029 u90 90),Z771,Z771⟩,Z1554,Z2369,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3449,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z802,Z4054,Z802,Z802⟩,Z1581,(R u107 Z2420 107)⟩,⟨⟨Z293,Z3670,Z293,Z293⟩,⟨Z1004,Z4167,Z1004,Z1004⟩,(R u107 Z1799 107),(R u124 Z2681 124)⟩,⟨⟨Z473,Z3896,Z473,Z473⟩,(R u71 Z1174 71),Z2011,(R u120 Z2897 120)⟩,⟨⟨Z680,Z3978,Z680,Z680⟩,(R Z1391 u123 123),Z2262,(R Z3209 u122 122)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3522,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z864,Z4074,Z864,Z864⟩,Z1603,(R Z2461 u64 64)⟩,⟨⟨(R u7 Z340 7),Z3752,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1049 u5 5),Z1855,(R u37 Z2716 37)⟩,⟨⟨(R u107 Z529 107),Z3915,(R u107 Z529 107),(R u107 Z529 107)⟩,(R u120 Z1215 120),(R Z2086 u43 43),(R u57 Z2928 57)⟩,⟨⟨(R u7 Z713 7),Z3997,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1472 u30 30),(R u101 Z2310 101),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3577,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z911 u90 90),Z4102,(R Z911 u90 90),(R Z911 u90 90)⟩,(R Z1654 u128 128),(R u121 Z2519 121)⟩,⟨⟨(R u1 Z389 1),Z3789,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1102 u30 30),(R u101 Z1899 101),Z2788⟩,⟨⟨(R Z572 u28 28),Z3940,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u57 Z1245 57),Z2154,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨⟨(R u71 Z748 71),Z4016,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1529,Z2347,Z3335⟩⟩,⟨⟨⟨Z190,Z3618,Z190,Z190⟩,⟨Z952,Z4130,Z952,Z952⟩,(R Z1735 u50 50),Z2616⟩,⟨⟨Z440,Z3866,Z440,Z440⟩,(R u7 Z1137 7),(R u101 Z1935 101),(R Z2829 u56 56)⟩,⟨⟨(R Z624 u5 5),Z3959,(R Z624 u5 5),(R Z624 u5 5)⟩,(R (R Z1313 u30 30) u58 58),(R (R u107 Z2221 107) u123 123),(R u121 Z3143 121)⟩,⟨⟨Z775,Z4035,Z775,Z775⟩,Z1558,Z2373,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3467,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z811,(R Z4059 u50 50),Z811,Z811⟩,Z1585,Z2435⟩,⟨⟨(R u71 Z320 71),Z3696,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1019,Z1828,(R u120 Z2686 120)⟩,⟨⟨Z484,Z3900,Z484,Z484⟩,Z1183,(R Z2035 u56 56),(R u120 Z2908 120)⟩,⟨⟨Z689,Z3982,Z689,Z689⟩,(R u124 Z1429 124),(R u124 Z2266 124),Z3230⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3540,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z875,Z4080,Z875,Z875⟩,Z1614,Z2472⟩,⟨⟨Z360,Z3757,Z360,Z360⟩,Z1058,Z1870,(R u101 Z2736 101)⟩,⟨⟨Z540,Z3922,Z540,Z540⟩,Z1222,(R u121 (R u107 Z2102 107) 121),(R u121 Z2941 121)⟩,⟨⟨(R u7 Z720 7),Z4001,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1487,Z2325,Z3318⟩⟩,⟨⟨⟨Z141,Z3591,Z141,Z141⟩,⟨(R Z916 u90 90),(R Z4108 u50 50),(R Z916 u90 90),(R Z916 u90 90)⟩,(R Z1658 u128 128),(R u121 Z2532 121)⟩,⟨⟨(R u1 Z402 1),Z3817,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1109,(R u37 Z1906 37),(R u120 Z2793 120)⟩,⟨⟨Z586,Z3944,Z586,Z586⟩,(R u57 Z1253 57),(R Z2166 u122 122),(R u57 Z3110 57)⟩,⟨⟨Z759,(R Z4020 u90 90),Z759,Z759⟩,Z1536,Z2358,Z3341⟩⟩,⟨⟨⟨Z264,Z3651,Z264,Z264⟩,⟨Z970,Z4135,Z970,Z970⟩,Z1753,Z2627⟩,⟨⟨Z450,Z3875,Z450,Z450⟩,(R u7 Z1145 7),(R u101 Z1939 101),(R u120 Z2837 120)⟩,⟨⟨Z629,Z3963,Z629,Z629⟩,Z1360,Z2236,Z3158⟩,⟨⟨Z780,Z4039,Z780,Z780⟩,Z1563,Z2377,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3434,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z791,Z4045,Z791,Z791⟩,Z1569,Z2392⟩,⟨⟨Z284,Z3658,Z284,Z284⟩,⟨(R Z991 u28 28),Z4151,(R Z991 u28 28),(R Z991 u28 28)⟩,Z1758,Z2647⟩,⟨⟨Z456,Z3880,Z456,Z456⟩,(R u71 Z1161 71),(R u37 (R u7 Z1971 7) 37),Z2858⟩,⟨⟨(R Z647 u69 69),Z3968,(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1366 u28 28),(R u107 Z2254 107),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3509,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z840 65),Z4066,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1591,Z2444⟩,⟨⟨(R u71 Z331 71),Z3710,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1024,Z1842,(R u120 Z2692 120)⟩,⟨⟨Z493,Z3905,Z493,Z493⟩,Z1196,Z2055,(R u57 Z2921 57)⟩,⟨⟨Z701,Z3987,Z701,Z701⟩,(R Z1441 u90 90),(R u37 Z2285 37),(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3566,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z891,(R Z4091 u50 50),Z891,Z891⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z2486 u128 128)⟩,⟨⟨(R u71 Z366 71),Z3762,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1076,(R u101 Z1889 101),Z2773⟩,⟨⟨Z551,Z3929,Z551,Z551⟩,(R u120 Z1227 120),(R Z2138 u58 58),(R u57 Z3010 57)⟩,⟨⟨(R u71 Z733 71),Z4006,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1494,Z2339,Z3324⟩⟩,⟨⟨⟨Z161,Z3610,Z161,Z161⟩,⟨Z924,Z4115,Z924,Z924⟩,(R u101 (R u65 Z1692 65) 101),(R Z2591 u122 122)⟩,⟨⟨(R u65 Z418 65),Z3825,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1125,(R u37 Z1911 37),Z2798⟩,⟨⟨Z598,Z3949,Z598,Z598⟩,(R u121 Z1280 121),(R u107 Z2198 107),(R u57 Z3123 57)⟩,⟨⟨Z768,(R Z4025 u90 90),Z768,Z768⟩,(R Z1547 u90 90),Z2366,Z3375⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3443,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z798,Z4051,Z798,Z798⟩,Z1578,Z2411⟩,⟨⟨Z289,Z3665,Z289,Z289⟩,⟨(R Z996 u28 28),(R Z4157 u50 50),(R Z996 u28 28),(R Z996 u28 28)⟩,Z1765,Z2677⟩,⟨⟨Z462,Z3884,Z462,Z462⟩,(R u71 Z1169 71),(R u101 (R u71 Z1997 71) 101),(R u120 Z2891 120)⟩,⟨⟨(R Z675 u30 30),Z3973,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1388,(R u124 (R u107 Z2259 107) 124),(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3515,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z849 65),Z4070,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1597,(R Z2458 u64 64)⟩,⟨⟨(R u7 Z335 7),Z3733,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1032,Z1847,(R u37 Z2706 37)⟩,⟨⟨(R Z519 u43 43),Z3909,(R Z519 u43 43),(R Z519 u43 43)⟩,Z1210,Z2064,(R u57 Z2925 57)⟩,⟨⟨Z705,Z3992,Z705,Z705⟩,(R Z1469 u30 30),Z2299,Z3253⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3572,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z903,Z4099,Z903,Z903⟩,Z1643,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z370 71),Z3784,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1083,(R u101 Z1895 101),(R u120 Z2783 120)⟩,⟨⟨(R Z569 u28 28),Z3937,(R Z569 u28 28),(R Z569 u28 28)⟩,(R u57 Z1239 57),(R Z2143 u58 58),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨⟨(R u71 Z742 71),(R Z4011 u50 50),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1498,Z2343,Z3331⟩⟩,⟨⟨⟨Z179,Z3615,Z179,Z179⟩,⟨Z945,Z4122,Z945,Z945⟩,Z1712,Z2604⟩,⟨⟨(R u65 Z427 65),Z3841,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1129,(R u101 Z1932 101),Z2817⟩,⟨⟨Z609,(R Z3954 u50 50),Z609,Z609⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R u107 Z2217 107) u123 123),(R u121 Z3137 121)⟩,⟨⟨Z772,(R Z4032 u90 90),Z772,Z772⟩,Z1555,Z2370,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3452,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z804,Z4055,Z804,Z804⟩,Z1582,Z2424⟩,⟨⟨(R Z296 u69 69),Z3689,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1005,Z1814,(R u124 Z2682 124)⟩,⟨⟨Z477,Z3897,Z477,Z477⟩,(R u71 Z1175 71),Z2022,(R u120 Z2898 120)⟩,⟨⟨Z682,Z3979,Z682,Z682⟩,(R Z1392 u123 123),(R u124 Z2263 124),(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨⟨Z61,Z3524,Z61,Z61⟩,⟨Z865,Z4077,Z865,Z865⟩,Z1604,Z2462⟩,⟨⟨(R u7 Z341 7),Z3753,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1051,Z1865,Z2722⟩,⟨⟨Z531,Z3916,Z531,Z531⟩,(R u120 Z1217 120),(R u121 (R u107 Z2093 107) 121),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u7 Z714 7),Z3998,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1476,(R u101 Z2311 101),(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3578,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z912 u90 90),Z4103,(R Z912 u90 90),(R Z912 u90 90)⟩,(R Z1655 u128 128),(R u121 Z2523 121)⟩,⟨⟨(R u1 Z392 1),Z3792,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1103,(R u101 Z1901 101),(R u120 Z2790 120)⟩,⟨⟨Z575,Z3941,Z575,Z575⟩,(R u57 Z1248 57),Z2156,(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩,⟨⟨(R u71 Z749 71),(R Z4017 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1530,Z2348,Z3337⟩⟩,⟨⟨⟨Z191,Z3619,Z191,Z191⟩,⟨Z964,Z4131,Z964,Z964⟩,Z1749,Z2619⟩,⟨⟨Z443,Z3868,Z443,Z443⟩,(R u7 Z1139 7),(R u101 Z1936 101),(R u120 Z2833 120)⟩,⟨⟨(R Z625 u5 5),Z3960,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R u107 Z2222 107) u123 123),(R u121 Z3144 121)⟩,⟨⟨Z776,Z4036,Z776,Z776⟩,Z1559,Z2374,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3469,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z814 1),Z4060,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1586,Z2436⟩,⟨⟨(R u71 Z321 71),Z3701,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1020,Z1830,(R u124 Z2687 124)⟩,⟨⟨(R Z487 u90 90),Z3901,(R Z487 u90 90),(R Z487 u90 90)⟩,Z1184,(R u120 Z2049 120),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z690,Z3983,Z690,Z690⟩,(R u124 Z1430 124),(R u124 Z2268 124),Z3231⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3545,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z876,Z4085,Z876,Z876⟩,(R (R Z1627 u28 28) u30 30),Z2474⟩,⟨⟨(R u71 Z361 71),Z3758,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1060,(R u37 Z1874 37),(R u101 Z2742 101)⟩,⟨⟨Z546,Z3925,Z546,Z546⟩,(R u120 Z1223 120),(R u121 (R u107 Z2106 107) 121),(R u121 Z2942 121)⟩,⟨⟨(R u7 Z722 7),Z4002,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1488,Z2329,Z3319⟩⟩,⟨⟨⟨Z155,Z3593,Z155,Z155⟩,⟨Z917,Z4109,Z917,Z917⟩,(R u37 (R u1 Z1666 1) 37),Z2537⟩,⟨⟨(R u1 Z404 1),Z3820,(R u1 Z404 1),(R u1 Z404 1)⟩,Z1113,(R u37 Z1907 37),(R u120 Z2794 120)⟩,⟨⟨Z588,Z3945,Z588,Z588⟩,(R u121 Z1274 121),(R Z2167 u122 122),(R u57 Z3111 57)⟩,⟨⟨Z761,(R Z4021 u90 90),Z761,Z761⟩,Z1540,Z2359,Z3352⟩⟩,⟨⟨⟨Z267,Z3652,Z267,Z267⟩,⟨Z971,Z4138,Z971,Z971⟩,Z1754,(R Z2641 u123 123)⟩,⟨⟨Z452,Z3876,Z452,Z452⟩,(R u7 Z1146 7),(R u101 Z1940 101),(R u120 Z2839 120)⟩,⟨⟨Z631,Z3964,Z631,Z631⟩,(R Z1362 u28 28),Z2238,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z782,Z4040,Z782,Z782⟩,Z1564,Z2378,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3436,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z794,Z4048,Z794,Z794⟩,Z1571,(R Z2404 u43 43)⟩,⟨⟨Z285,Z3660,Z285,Z285⟩,⟨(R Z992 u28 28),Z4152,(R Z992 u28 28),(R Z992 u28 28)⟩,Z1760,Z2657⟩,⟨⟨Z457,Z3881,Z457,Z457⟩,(R u71 Z1163 71),(R u37 (R u7 Z1973 7) 37),(R u120 Z2886 120)⟩,⟨⟨(R Z651 u69 69),Z3969,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1370,(R u124 (R u107 Z2255 107) 124),Z3192⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3510,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z843 65),Z4067,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1592,Z2450⟩,⟨⟨(R u71 Z332 71),Z3712,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1025,Z1843,(R u124 Z2693 124)⟩,⟨⟨Z496,Z3906,Z496,Z496⟩,Z1199,(R u120 Z2056 120),(R u57 Z2922 57)⟩,⟨⟨Z702,Z3988,Z702,Z702⟩,Z1447,(R u37 Z2291 37),(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3568,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z894,(R Z4092 u50 50),Z894,Z894⟩,Z1633,(R Z2487 u128 128)⟩,⟨⟨(R u71 Z367 71),Z3763,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1077,(R u101 Z1890 101),(R (R Z2776 u50 50) u56 56)⟩,⟨⟨Z553,Z3930,Z553,Z553⟩,(R u120 Z1228 120),(R Z2140 u58 58),(R u57 Z3012 57)⟩,⟨⟨(R u71 Z736 71),Z4007,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1495,Z2340,Z3325⟩⟩,⟨⟨⟨Z163,Z3612,Z163,Z163⟩,⟨Z926,Z4118,Z926,Z926⟩,(R u101 (R u65 Z1698 65) 101),(R Z2592 u122 122)⟩,⟨⟨(R u65 Z421 65),Z3830,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1126,(R u37 Z1912 37),Z2799⟩,⟨⟨Z599,Z3950,Z599,Z599⟩,(R Z1282 u90 90),(R u107 Z2201 107),(R u57 Z3124 57)⟩,⟨⟨Z769,(R Z4027 u90 90),Z769,Z769⟩,(R Z1551 u90 90),Z2367,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3445,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z799,Z4052,Z799,Z799⟩,Z1579,(R u107 Z2414 107)⟩,⟨⟨Z290,Z3666,Z290,Z290⟩,⟨Z998,Z4160,Z998,Z998⟩,(R Z1787 u43 43),(R u124 (R u120 Z2678 120) 124)⟩,⟨⟨Z467,Z3886,Z467,Z467⟩,(R u71 Z1171 71),(R u101 (R u71 Z1999 71) 101),(R u120 Z2892 120)⟩,⟨⟨(R Z678 u30 30),(R Z3974 u50 50),(R Z678 u30 30),(R Z678 u30 30)⟩,(R Z1389 u123 123),Z2260,(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3519,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z856 65),Z4072,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1598,(R Z2459 u64 64)⟩,⟨⟨(R u7 Z337 7),Z3746,(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1046 u5 5),Z1848,(R u37 Z2710 37)⟩,⟨⟨(R u107 Z523 107),Z3910,(R u107 Z523 107),(R u107 Z523 107)⟩,(R u120 Z1212 120),(R u57 Z2070 57),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z707 7),(R Z3993 u50 50),(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1470 u30 30),(R u101 Z2304 101),Z3257⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3574,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z906,Z4100,Z906,Z906⟩,Z1644,(R Z2511 u50 50)⟩,⟨⟨Z386,Z3786,Z386,Z386⟩,(R Z1097 u30 30),(R u101 Z1896 101),Z2784⟩,⟨⟨(R Z570 u28 28),Z3938,(R Z570 u28 28),(R Z570 u28 28)⟩,(R u57 Z1242 57),Z2145,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨⟨(R u71 Z745 71),Z4012,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1499,Z2345,Z3333⟩⟩,⟨⟨⟨Z182,Z3616,Z182,Z182⟩,⟨Z948,Z4128,Z948,Z948⟩,Z1723,Z2614⟩,⟨⟨(R u65 Z430 65),Z3854,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u7 Z1132 7),(R u101 Z1933 101),Z2821⟩,⟨⟨(R Z620 u5 5),Z3955,(R Z620 u5 5),(R Z620 u5 5)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R u107 Z2219 107) u123 123),(R u121 Z3138 121)⟩,⟨⟨Z773,(R Z4033 u90 90),Z773,Z773⟩,Z1556,Z2371,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3456,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z805,Z4056,Z805,Z805⟩,Z1583,(R u107 Z2427 107)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3690,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1007,Z1818,(R u124 (R u120 Z2684 120) 124)⟩,⟨⟨Z479,Z3898,Z479,Z479⟩,Z1177,Z2029,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z683,Z3980,Z683,Z683⟩,(R Z1393 u123 123),Z2264,Z3211⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3531,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z866,Z4078,Z866,Z866⟩,Z1605,Z2468⟩,⟨⟨(R u7 Z342 7),Z3754,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1053,Z1868,(R u101 Z2729 101)⟩,⟨⟨(R u107 Z535 107),Z3920,(R u107 Z535 107),(R u107 Z535 107)⟩,Z1220,(R u121 Z2096 121),(R u121 Z2939 121)⟩,⟨⟨(R u7 Z716 7),(R Z3999 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1484,(R u101 Z2316 101),(R (R Z3262 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3579,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z914 u90 90),Z4105,(R Z914 u90 90),(R Z914 u90 90)⟩,(R Z1656 u128 128),(R u121 Z2525 121)⟩,⟨⟨(R u1 Z395 1),Z3801,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1105,(R u101 (R Z1904 u69 69) 101),(R u120 Z2791 120)⟩,⟨⟨Z578,(R Z3942 u90 90),Z578,Z578⟩,(R u57 Z1250 57),Z2158,Z3105⟩,⟨⟨(R u71 Z751 71),(R Z4018 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1534,Z2353,Z3338⟩⟩,⟨⟨⟨Z247,Z3620,Z247,Z247⟩,⟨Z966,Z4133,Z966,Z966⟩,Z1750,Z2620⟩,⟨⟨Z444,Z3873,Z444,Z444⟩,(R u7 Z1141 7),(R u101 Z1937 101),(R u120 Z2834 120)⟩,⟨⟨Z626,Z3961,Z626,Z626⟩,Z1341,Z2223,(R u121 Z3149 121)⟩,⟨⟨Z777,Z4037,Z777,Z777⟩,Z1560,Z2375,Z3401⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3477,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z817 1),Z4063,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1588,Z2437⟩,⟨⟨(R u71 Z322 71),Z3706,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1021,Z1831,(R u124 Z2688 124)⟩,⟨⟨(R Z489 u90 90),Z3902,(R Z489 u90 90),(R Z489 u90 90)⟩,Z1187,(R u120 Z2051 120),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z693,Z3984,Z693,Z693⟩,(R u124 Z1438 124),(R u124 Z2269 124),(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3550,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z878,Z4086,Z878,Z878⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z2482 u128 128)⟩,⟨⟨(R u71 Z362 71),Z3759,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1064,(R u37 Z1876 37),Z2748⟩,⟨⟨Z547,Z3926,Z547,Z547⟩,(R u120 Z1224 120),(R u121 Z2109 121),(R u121 Z2943 121)⟩,⟨⟨(R u7 Z723 7),Z4003,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1489,Z2330,Z3321⟩⟩,⟨⟨⟨Z156,Z3596,Z156,Z156⟩,⟨Z919,Z4112,Z919,Z919⟩,(R u37 (R u1 Z1672 1) 37),Z2573⟩,⟨⟨(R u1 Z405 1),Z3821,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1121,(R u37 Z1908 37),(R u120 Z2795 120)⟩,⟨⟨Z589,Z3946,Z589,Z589⟩,(R u121 Z1276 121),(R Z2168 u122 122),(R u57 Z3112 57)⟩,⟨⟨Z762,(R Z4022 u90 90),Z762,Z762⟩,Z1541,Z2361,Z3359⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3653,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z973,Z4139,Z973,Z973⟩,Z1755,(R Z2642 u123 123)⟩,⟨⟨Z453,Z3877,Z453,Z453⟩,(R u7 Z1148 7),(R u101 Z1941 101),(R u120 Z2841 120)⟩,⟨⟨Z632,Z3965,Z632,Z632⟩,(R Z1363 u28 28),Z2241,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z785,Z4041,Z785,Z785⟩,Z1565,Z2381,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3437,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z795,Z4049,Z795,Z795⟩,Z1572,(R Z2408 u43 43)⟩,⟨⟨Z287,Z3661,Z287,Z287⟩,⟨(R Z994 u28 28),(R Z4153 u50 50),(R Z994 u28 28),(R Z994 u28 28)⟩,Z1761,(R u120 Z2674 120)⟩,⟨⟨Z459,Z3882,Z459,Z459⟩,(R u71 Z1165 71),(R u37 (R u7 Z1974 7) 37),(R u120 Z2888 120)⟩,⟨⟨Z652,Z3970,Z652,Z652⟩,Z1372,(R u107 Z2256 107),Z3193⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3512,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z845 65),Z4068,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1594,(R Z2456 u64 64)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3713,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1028,Z1844,Z2700⟩,⟨⟨Z499,Z3907,Z499,Z499⟩,(R Z1205 u56 56),(R u120 Z2057 120),(R u57 Z2923 57)⟩,⟨⟨Z703,Z3989,Z703,Z703⟩,Z1461,(R u37 Z2294 37),Z3237⟩⟩,⟨⟨⟨Z87,Z3569,Z87,Z87⟩,⟨Z897,Z4093,Z897,Z897⟩,Z1637,Z2488⟩,⟨⟨(R u71 Z368 71),Z3764,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1079,(R u101 Z1891 101),(R u120 Z2780 120)⟩,⟨⟨Z559,Z3935,Z559,Z559⟩,Z1229,(R Z2141 u58 58),(R u57 Z3014 57)⟩,⟨⟨(R u71 Z739 71),Z4008,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1496,Z2341,Z3327⟩⟩,⟨⟨⟨Z164,Z3613,Z164,Z164⟩,⟨Z932,(R Z4120 u50 50),Z932,Z932⟩,(R u101 (R u65 Z1703 65) 101),(R Z2593 u122 122)⟩,⟨⟨(R u65 Z422 65),Z3833,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1127,(R u37 Z1913 37),Z2804⟩,⟨⟨Z602,Z3951,Z602,Z602⟩,Z1296,(R u107 Z2203 107),(R u121 Z3132 121)⟩,⟨⟨Z770,(R (R Z4028 u50 50) u90 90),Z770,Z770⟩,Z1553,Z2368,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3446,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z800,Z4053,Z800,Z800⟩,Z1580,Z2418⟩,⟨⟨Z291,Z3668,Z291,Z291⟩,⟨Z1001,Z4161,Z1001,Z1001⟩,(R Z1791 u43 43),(R u120 Z2680 120)⟩,⟨⟨Z470,Z3895,Z470,Z470⟩,(R u71 Z1172 71),(R u101 (R u71 Z2000 71) 101),(R u120 Z2895 120)⟩,⟨⟨Z679,Z3975,Z679,Z679⟩,(R Z1390 u123 123),(R u124 Z2261 124),(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3521,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z859,(R Z4073 u50 50),Z859,Z859⟩,Z1600,(R Z2460 u64 64)⟩,⟨⟨(R u7 Z339 7),Z3749,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1048 u5 5),Z1853,(R u37 Z2712 37)⟩,⟨⟨(R u107 Z526 107),Z3914,(R u107 Z526 107),(R u107 Z526 107)⟩,Z1213,(R u57 Z2074 57),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z710 7),Z3994,(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1471 u30 30),(R u101 Z2307 101),(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3575,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z909,Z4101,Z909,Z909⟩,Z1649,(R u121 Z2516 121)⟩,⟨⟨Z387,Z3787,Z387,Z387⟩,(R Z1098 u30 30),(R u101 Z1898 101),Z2786⟩,⟨⟨(R Z571 u28 28),Z3939,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u57 Z1244 57),Z2147,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨⟨(R u71 Z746 71),Z4015,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1528,Z2346,Z3334⟩⟩,⟨⟨⟨Z188,Z3617,Z188,Z188⟩,⟨Z950,Z4129,Z950,Z950⟩,Z1727,Z2615⟩,⟨⟨Z436,Z3861,Z436,Z436⟩,(R u7 Z1135 7),(R u101 Z1934 101),Z2824⟩,⟨⟨(R Z621 u5 5),Z3958,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1312 u28 28) u58 58),(R (R u107 Z2220 107) u123 123),(R u121 Z3142 121)⟩,⟨⟨Z774,Z4034,Z774,Z774⟩,Z1557,Z2372,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3463,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z809,Z4058,Z809,Z809⟩,Z1584,Z2432⟩,⟨⟨(R u71 Z319 71),Z3691,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1018,Z1825,(R u120 Z2685 120)⟩,⟨⟨Z481,Z3899,Z481,Z481⟩,Z1182,(R Z2034 u56 56),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z685,(R Z3981 u90 90),Z685,Z685⟩,(R u124 Z1427 124),(R u124 Z2265 124),Z3228⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3534,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z869,Z4079,Z869,Z869⟩,Z1606,Z2470⟩,⟨⟨(R u7 Z344 7),Z3756,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1054,Z1869,(R u101 Z2732 101)⟩,⟨⟨(R u107 Z538 107),Z3921,(R u107 Z538 107),(R u107 Z538 107)⟩,(R u120 Z1221 120),(R u121 Z2100 121),(R u121 Z2940 121)⟩,⟨⟨(R u7 Z719 7),Z4000,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1485,(R u101 Z2317 101),Z3317⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3589,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z915 u90 90),Z4107,(R Z915 u90 90),(R Z915 u90 90)⟩,(R Z1657 u128 128),(R u121 Z2529 121)⟩,⟨⟨(R u1 Z398 1),Z3816,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1107,Z1905,(R u120 Z2792 120)⟩,⟨⟨Z584,Z3943,Z584,Z584⟩,(R u57 Z1251 57),(R Z2164 u122 122),(R u57 Z3106 57)⟩,⟨⟨Z758,(R Z4019 u90 90),Z758,Z758⟩,Z1535,Z2356,Z3339⟩⟩,⟨⟨⟨Z261,Z3632,Z261,Z261⟩,⟨Z969,(R Z4134 u50 50),Z969,Z969⟩,Z1752,Z2623⟩,⟨⟨Z446,Z3874,Z446,Z446⟩,(R u7 Z1143 7),(R u101 Z1938 101),(R u120 Z2836 120)⟩,⟨⟨Z628,(R Z3962 u90 90),Z628,Z628⟩,Z1358,Z2234,(R u121 Z3150 121)⟩,⟨⟨Z778,Z4038,Z778,Z778⟩,Z1562,Z2376,Z3412⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3488,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u1 Z823 1),Z4064,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1589,Z2439⟩,⟨⟨(R u71 Z327 71),Z3707,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1022,Z1837,(R u124 (R u120 Z2690 120) 124)⟩,⟨⟨(R Z490 u90 90),(R Z3903 u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,Z1193,(R u120 Z2053 120),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z699,Z3985,Z699,Z699⟩,(R u124 Z1439 124),Z2276,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3563,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z881,Z4089,Z881,Z881⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z2484 u128 128)⟩,⟨⟨(R u71 Z364 71),Z3760,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1072 u69 69),(R u37 Z1885 37),Z2753⟩,⟨⟨Z548,(R Z3927 u50 50),Z548,Z548⟩,Z1225,Z2117,(R u121 Z2944 121)⟩,⟨⟨(R u7 Z725 7),Z4004,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1490,Z2332,Z3322⟩⟩,⟨⟨⟨Z158,Z3608,Z158,Z158⟩,⟨Z921,Z4113,Z921,Z921⟩,(R u37 (R u1 Z1677 1) 37),(R Z2588 u122 122)⟩,⟨⟨Z410,Z3822,Z410,Z410⟩,Z1123,(R u37 Z1909 37),Z2796⟩,⟨⟨Z594,Z3947,Z594,Z594⟩,(R u121 Z1277 121),(R Z2169 u122 122),(R u57 Z3116 57)⟩,⟨⟨Z764,(R Z4023 u90 90),Z764,Z764⟩,Z1542,Z2362,Z3372⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3654,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z976,(R Z4147 u50 50),Z976,Z976⟩,Z1756,(R Z2644 u123 123)⟩,⟨⟨Z454,Z3878,Z454,Z454⟩,(R u7 Z1149 7),Z1957,Z2847⟩,⟨⟨Z635,Z3966,Z635,Z635⟩,(R Z1364 u28 28),(R u107 Z2250 107),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z787,Z4043,Z787,Z787⟩,Z1566,Z2382,Z3432⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1724098 ok1724098)
