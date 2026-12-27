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
private def s1723561 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 11068532859376786243596) (lf 1827015) (lf 3350935)) (node (lf 1140957193) (lf 12550824099) (lf 108203214782563847118569510) (lf 3441021)) (node (lf 981871590655615122) (lf 69823350956087) (lf 1007715) (lf 10469670940)) (node (lf 29140078338083) (lf 12027736546106338197510) (lf 3252619) (lf 138550948364346))) (node (node (lf 78582687194285503361908741) (lf 4228259887) (lf 68725987057755) (lf 3244363)) (node (lf 82814444134824463330082835) (lf 11437512780695877238806) (lf 7315742763) (lf 1105972)) (node (lf 2214846491) (lf 106115691372703) (lf 1908921) (lf 126455112319016)) (node (lf 94569275629700) (lf 1794255) (lf 3211535) (lf 786499))) (node (node (lf 22541666164741) (lf 35737416622125) (lf 69825498701855) (lf 3318163)) (node (lf 46732801122309) (lf 11585104751532957909034) (lf 139104127639725) (lf 16912449543)) (node (lf 53328528793629) (lf 35738356162593) (lf 17114816731) (lf 12885426228)) (node (lf 8486322024707295297670) (lf 15906480325) (lf 3195163) (lf 15436734566))) (node (node (lf 112710479126669) (lf 11879686289) (lf 7181492323) (lf 3457383)) (node (lf 1261025489527685140) (lf 103916399599773) (lf 17114718383) (lf 688152)) (node (lf 105563922088080) (lf 581699) (lf 2089087) (lf 12214460470)) (node (lf 32438613270563) (lf 12396576851988690042896) (lf 3522861) (lf 32438613270563)))) (node (node (node (lf 1597573) (lf 103915460059301) (lf 6241869851) (lf 3506497)) (node (lf 10805715085) (lf 169328347856932) (lf 1071984270166769830) (lf 3359103)) (node (lf 10478164982626875818004) (lf 34638576148511) (lf 811059) (lf 94569274638376)) (node (lf 3020234789) (lf 57729259986953) (lf 3350935) (lf 12885491776))) (node (node (lf 11074183301) (lf 4228243495) (lf 53332555767837) (lf 3211601)) (node (lf 7748434236364146507923) (lf 855785096552530086) (lf 16040943787) (lf 12483354682)) (node (lf 6375858207) (lf 105015911309487) (lf 8389615723) (lf 100067101294636)) (node (lf 30239724216359) (lf 1053962173398220994) (lf 3326223) (lf 17046683715))) (node (node (lf 40133852274697) (lf 35737416605713) (lf 140202699612319) (lf 3440993)) (node (lf 1237015) (lf 138001528610971) (lf 139104127393965) (lf 10469212184)) (node (lf 18143888220177) (lf 1441187619047604256) (lf 2072701) (lf 647220)) (node (lf 10920688686960707141640) (lf 8707854109071898083468) (lf 3391773) (lf 17047347326))) (node (node (lf 9961593105864873607174) (lf 7084346957107568115856) (lf 15772442787) (lf 3285391)) (node (lf 1269787) (lf 139101174472877) (lf 16040960177) (lf 17046683672)) (node (lf 2886000675) (lf 1728707) (lf 14093884496544902529086) (lf 126456051843126)) (node (lf 102815948431523) (lf 6107603027) (lf 3391797) (lf 102815948431523)))) (node (node (node (lf 1597587) (lf 6936768500368374268044) (lf 14967087323) (lf 3162439)) (node (lf 14027071633) (lf 169328347742228) (lf 57731273269289) (lf 196615)) (node (lf 121506840682651) (lf 69823216672815) (lf 2056403) (lf 105564391079976)) (node (lf 29140078338053) (lf 12101424440460528091144) (lf 3482023) (lf 12885688384))) (node (node (lf 188423) (lf 16040468655) (lf 51132995575837) (lf 3391829)) (node (lf 46732801122323) (lf 855784546461073558) (lf 7315742765) (lf 589831)) (node (lf 14966595743) (lf 140200551866527) (lf 8523833403) (lf 11543314476)) (node (lf 56628540203047) (lf 7315529805) (lf 3227927) (lf 688200))) (node (node (lf 92368641532038) (lf 106114751783085) (lf 1585320401457348688) (lf 3375461)) (node (lf 10256524826167014998022) (lf 9224227824150620029098) (lf 69826438324271) (lf 12214255640)) (node (lf 53330676293661) (lf 106115691389089) (lf 1711436586065690716) (lf 15435874356)) (node (lf 10920940892388331913224) (lf 909391) (lf 3375401) (lf 17046683732))) (node (node (lf 1695889) (lf 3557187619) (lf 1603338648525766692) (lf 3539315)) (node (lf 32437673615379) (lf 1135011022429847708) (lf 130857723297968) (lf 100066027552796)) (node (lf 11476967587) (lf 5704851525) (lf 115457101795695841518534718) (lf 12482797626)) (node (lf 1053937981860438178) (lf 1728659) (lf 3522869) (lf 1053937981860438178)))) (node (node (node (lf 4630585349) (lf 8707709974640019669132) (lf 14967070875) (lf 3408201)) (node (lf 1812111379) (lf 65424633159703) (lf 15638257833) (lf 11274616839)) (node (lf 8117414157133615939724) (lf 106115691405487) (lf 137454121795762) (lf 11274936360)) (node (lf 95119098552483) (lf 12175328519692063703106) (lf 3383707) (lf 589891))) (node (node (lf 1237127) (lf 12819226791) (lf 139103053652125) (lf 3539285)) (node (lf 29138736029701) (lf 105565532897448) (lf 7315497005) (lf 1106004)) (node (lf 14966579351) (lf 9371810785588751483038) (lf 16980599019) (lf 138550008840236)) (node (lf 127005875314855) (lf 7315628109) (lf 3424537) (lf 17046683720))) (node (node (lf 42334217805837) (lf 97318390276241) (lf 1585320401323032608) (lf 3506533)) (node (lf 819742003734659206) (lf 9224227823600260169882) (lf 16040943847) (lf 1597464)) (node (lf 53330676293649) (lf 869299194305052832) (lf 139105000063164) (lf 105565330604086)) (node (lf 8560118009301034123400) (lf 1958095) (lf 3522857) (lf 138553901154406))) (node (node (lf 1695903) (lf 3691405331) (lf 57731273252903) (lf 3219847)) (node (lf 120407194837147) (lf 35738356244511) (lf 1007735) (lf 13087506460)) (node (lf 1351717) (lf 5704818693) (lf 140203706269886) (lf 13893058618)) (node (lf 26941055131661) (lf 1531274456545771588) (lf 3359035) (lf 26941055131661))))) (node (node (node (node (lf 1106053) (lf 97318390292645) (lf 1826967) (lf 3375425)) (node (lf 3288473609) (lf 12550824083) (lf 108203214782563297027211302) (lf 3473789)) (node (lf 981886983952621714) (lf 69823350956079) (lf 1007699) (lf 10469769244)) (node (lf 3557072931) (lf 1035941177349128326) (lf 3285391) (lf 139650460008506))) (node (node (lf 10000343173) (lf 7449485359) (lf 68725718605909) (lf 3260747)) (node (lf 10134659219) (lf 11437512784544503480342) (lf 7449960491) (lf 12214255623)) (node (lf 2080595991) (lf 140200686117047) (lf 1900728) (lf 138549740404776)) (node (lf 1368103) (lf 1925327) (lf 3244303) (lf 1597536))) (node (node (lf 40133852209157) (lf 35737416622121) (lf 12913153249393756454942) (lf 3342687)) (node (lf 10470203538) (lf 11585104751532957909018) (lf 16980484301) (lf 16912539772)) (node (lf 35736342749209) (lf 1441187619047604256) (lf 17114816699) (lf 548916)) (node (lf 1384489) (lf 15906611405) (lf 3244315) (lf 16912449615))) (node (node (lf 95118293049477) (lf 12953460905) (lf 6913024035) (lf 3162479)) (node (lf 1261021641035644936) (lf 139100906021037) (lf 140203773452463) (lf 786456)) (node (lf 1335331) (lf 680003) (lf 69826975096895) (lf 13893025846)) (node (lf 58827831877675) (lf 12396644407632502292496) (lf 3178801) (lf 58827831877675)))) (node (node (node (lf 1204359) (lf 130303739125925) (lf 6376087579) (lf 3522881)) (node (lf 14026940557) (lf 169328347856916) (lf 1908841) (lf 3383707)) (node (lf 10478164982626875768844) (lf 69823216705591) (lf 679987) (lf 11274715176)) (node (lf 29139809902597) (lf 57729796874309) (lf 3416479) (lf 12885549120))) (node (node (lf 13221798021) (lf 7449468967) (lf 68725987057741) (lf 3342673)) (node (lf 1220629) (lf 855785096552530070) (lf 9224444023324234498218) (lf 12885426183)) (node (lf 10805829787) (lf 105015911309471) (lf 8389615707) (lf 102266124582956)) (node (lf 56628003282983) (lf 1679437) (lf 3358995) (lf 17047249022))) (node (node (lf 40134926082057) (lf 35737416572945) (lf 17114587295) (lf 3490145)) (node (lf 17044108140563) (lf 102816351084699) (lf 1135037413930401964) (lf 11274616856)) (node (lf 35736342732825) (lf 175926222913568) (lf 1711436586065690716) (lf 1695796)) (node (lf 10920940892388331929636) (lf 663631) (lf 3490077) (lf 786516))) (node (node (lf 1187975) (lf 1466419) (lf 7315726373) (lf 3342703)) (node (lf 32437673631771) (lf 139101174472861) (lf 16040927409) (lf 92369446043676)) (node (lf 6644097059) (lf 1859779) (lf 14093884496544902398014) (lf 138550679928886)) (node (lf 129205167038635) (lf 5704933395) (lf 3424565) (lf 129205167038635)))) (node (node (node (lf 1597603) (lf 8707709976289488486564) (lf 14832853203) (lf 3227975)) (node (lf 14027202705) (lf 1499191) (lf 7047028777) (lf 1105944)) (node (lf 86322065875085) (lf 69823216672799) (lf 2056371) (lf 11274838056)) (node (lf 3557138469) (lf 12101532526851584983048) (lf 3514795) (lf 126456722931776))) (node (node (lf 319495) (lf 11745452199) (lf 68725718556701) (lf 3424597)) (node (lf 15944596496389) (lf 12953526455) (lf 68726792478765) (lf 1105992)) (node (lf 10671579287) (lf 140200551833775) (lf 8255266875) (lf 13892943916)) (node (lf 100616656707747) (lf 6241755205) (lf 3277079) (lf 786504))) (node (node (lf 1155085) (lf 11879702701) (lf 12986944728738600452128) (lf 3391845)) (node (lf 10256632915856606773254) (lf 9224227824150620029082) (lf 69826438291503) (lf 12482723864)) (node (lf 35736342700049) (lf 106115557171377) (lf 208915598770268) (lf 16912449588)) (node (lf 101716705222823) (lf 1712335) (lf 3408169) (lf 15435874400))) (node (node (lf 1302663) (lf 3557187603) (lf 1603340847549022244) (lf 3252619)) (node (lf 10404368998033204142098) (lf 1564735) (lf 130857723101360) (lf 102265050841116)) (node (lf 15235063971) (lf 46734143692805) (lf 140204511707358) (lf 13087752250)) (node (lf 1053944579064430763) (lf 51132995625029) (lf 3359031) (lf 1053944579064430763)))) (node (node (node (lf 4630618117) (lf 8707709976289488437388) (lf 9224371956933029675162) (lf 3457353)) (node (lf 3422724115) (lf 11437260579116744491030) (lf 1908905) (lf 11275395112)) (node (lf 8117414155484147122316) (lf 106115691405471) (lf 8523800679) (lf 13892911144)) (node (lf 95119098552453) (lf 1695949) (lf 3326217) (lf 1597512))) (node (node (lf 1368199) (lf 16040452263) (lf 121510666272924) (lf 3277149)) (node (lf 46730922074117) (lf 1531963) (lf 68726792233005) (lf 786439)) (node (lf 14966841503) (lf 9371810785588483047582) (lf 16980599003) (lf 139649520484396)) (node (lf 127005338427555) (lf 14832771277) (lf 3473689) (lf 688207))) (node (node (lf 9887797121270329483268) (lf 11879686313) (lf 843875) (lf 3539301)) (node (lf 13745439023113) (lf 106115557187757) (lf 17114718443) (lf 589848)) (node (lf 106113677910173) (lf 869299194036617376) (lf 139104999932092) (lf 12214362166)) (node (lf 8560118009301034107016) (lf 1712209) (lf 3309867) (lf 139653412798566))) (node (node (lf 1695919) (lf 3959840803) (lf 108203214782563847118798918) (lf 3375485)) (node (lf 102814874558611) (lf 69823350956091) (lf 974947) (lf 10469572636)) (node (lf 24741763391523) (lf 97926090784102505085681668) (lf 1148555359906676926) (lf 12482936890)) (node (lf 59926672416811) (lf 1531274456545771540) (lf 3391803) (lf 59926672416811))))) (node (node (node (node (lf 1204357) (lf 97318390292621) (lf 122059885166742) (lf 3408193)) (node (lf 5435957257) (lf 837769598262853778) (lf 1071984270166999238) (lf 3506557)) (node (lf 1286173) (lf 69823350956063) (lf 1007667) (lf 126454307012636)) (node (lf 29140078370853) (lf 40136939708425) (lf 3293443) (lf 12885450816))) (node (node (lf 11074084997) (lf 3154468903) (lf 53332555767885) (lf 3342667)) (node (lf 10403094675) (lf 105015777091751) (lf 16040960235) (lf 12214919222)) (node (lf 4228112411) (lf 140200686117039) (lf 2056315) (lf 139649252048936)) (node (lf 30239321546787) (lf 1794243) (lf 3260687) (lf 15436636262))) (node (node (lf 40134925950981) (lf 35737416605737) (lf 12913288357382577569822) (lf 3375457)) (node (lf 10000416900) (lf 11585104749883086422042) (lf 16980484269) (lf 17046683655)) (node (lf 53328528793625) (lf 175926223028272) (lf 16846250171) (lf 1597492)) (node (lf 26940786663433) (lf 14832738445) (lf 3277083) (lf 16913129596))) (node (node (lf 112711552966797) (lf 11879653521) (lf 15772475619) (lf 3211631)) (node (lf 1261025489527685128) (lf 139100906021021) (lf 9372022478413690945710) (lf 15435874328)) (node (lf 2617548835) (lf 811075) (lf 69826438225983) (lf 12214501430)) (node (lf 10994736874783114616866) (lf 14027432081) (lf 3309873) (lf 10994736874783114616866)))) (node (node (node (lf 1335431) (lf 130304812916909) (lf 6107586587) (lf 3547567)) (node (lf 14026940553) (lf 1387137825643986964) (lf 7047274569) (lf 3408255)) (node (lf 88521223397525) (lf 69823216705583) (lf 13651140118577370775602) (lf 100066832859176)) (node (lf 3557105701) (lf 44535120437257) (lf 3449251) (lf 13893107776))) (node (node (lf 7231862348606289805445) (lf 11879702695) (lf 68725987057693) (lf 3227987)) (node (lf 29138736029715) (lf 828762948696850582) (lf 1941613) (lf 12886007872)) (node (lf 10805829783) (lf 140200551866551) (lf 8389615675) (lf 105564659515436)) (node (lf 56628540153895) (lf 5436448837) (lf 3490067) (lf 647240))) (node (node (lf 79791760605864921497911300) (lf 11215841098488869093392) (lf 53332690051105) (lf 3514795)) (node (lf 30238247673875) (lf 138001260044443) (lf 1957999) (lf 11543085080)) (node (lf 53328528777241) (lf 106115691421881) (lf 208915598884972) (lf 688180)) (node (lf 10920940888539839889416) (lf 647239) (lf 3522845) (lf 15435874388))) (node (node (lf 1302673) (lf 3691421747) (lf 1603340847951921220) (lf 3482023)) (node (lf 32437539397651) (lf 139100905906333) (lf 15906709681) (lf 94568469331996)) (node (lf 87650737709102135901454371) (lf 1613893) (lf 14093884496544365527102) (lf 139650191573046)) (node (lf 102816082649251) (lf 12470404363979179180050) (lf 3473717) (lf 102816082649251)))) (node (node (node (lf 873787397950718084) (lf 8707655931444491223180) (lf 16846135515) (lf 3260743)) (node (lf 7674638256168252833928) (lf 34638307581975) (lf 1908967) (lf 10469212167)) (node (lf 6936696433977169445004) (lf 96114251522628260181950494) (lf 1859763) (lf 13087604776)) (node (lf 3020201989) (lf 12101532530700077023240) (lf 3522821) (lf 138551351017536))) (node (node (lf 581639) (lf 12819226795) (lf 105181121531399715726917660) (lf 3473749)) (node (lf 29139004497941) (lf 12416639145) (lf 8389501005) (lf 1695879)) (node (lf 12819095707) (lf 140200551833759) (lf 8255135803) (lf 11543412780)) (node (lf 127004935774371) (lf 7315497029) (lf 3375385) (lf 15435874376))) (node (node (lf 24740957921293) (lf 11879702697) (lf 1585320401457348640) (lf 3424613)) (node (lf 12282159251) (lf 9224227824150619963546) (lf 13503516619794991923246) (lf 12885426200)) (node (lf 53328528744465) (lf 869299194305118384) (lf 139104127525053) (lf 17046683700)) (node (lf 8560118009301034123428) (lf 1695943) (lf 3424553) (lf 16912449632))) (node (node (lf 1433735) (lf 3959873587) (lf 1603340847951675428) (lf 3449251)) (node (lf 10404369013426501148690) (lf 35738356244535) (lf 130857454665904) (lf 105563585773596)) (node (lf 11476983971) (lf 4899512325) (lf 140204511707326) (lf 12482838586)) (node (lf 1053944579064422562) (lf 46734814781461) (lf 3408183) (lf 1053944579064422562)))) (node (node (node (lf 2483200005) (lf 3288719403) (lf 1810525) (lf 3490121)) (node (lf 1812127763) (lf 11437512784544503578662) (lf 1925227) (lf 11543830572)) (node (lf 8117414157133615890572) (lf 140200686117051) (lf 8523800631) (lf 11274977320)) (node (lf 94569275629730) (lf 1794253) (lf 3195149) (lf 688195))) (node (node (lf 1630343) (lf 16040583343) (lf 1826911) (lf 3244383)) (node (lf 46732801155093) (lf 34638576050203) (lf 16980484331) (lf 1106016)) (node (lf 1318945) (lf 9371806279240076607646) (lf 16980598971) (lf 12214255668)) (node (lf 6715398561535624495238) (lf 15906513101) (lf 3490073) (lf 1695828))) (node (node (lf 95117487743109) (lf 106114751766673) (lf 876643) (lf 3359079)) (node (lf 18143619768329) (lf 106115557187741) (lf 17114718439) (lf 647192)) (node (lf 106113677893777) (lf 869298094524989600) (lf 1139548160517701820) (lf 13087719478)) (node (lf 1400875) (lf 53331750395921) (lf 3440941) (lf 139654889193596))) (node (node (lf 927837191354318982) (lf 12550856883) (lf 108203214782563847118798886) (lf 3391869)) (node (lf 120409073885339) (lf 35738356211759) (lf 974931) (lf 10469629980)) (node (lf 29139809902627) (lf 1630279) (lf 3195139) (lf 12483035194)) (node (lf 59926672416781) (lf 1531270608053633044) (lf 3440955) (lf 59926672416781))))) (node (node (node (node (lf 1335429) (lf 130304007577771) (lf 1794139) (lf 3440961)) (node (lf 5436219409) (lf 1387137825643986964) (lf 1071984270166999206) (lf 3539325)) (node (lf 10477894764999764770828) (lf 34638576148527) (lf 811091) (lf 139648446742556)) (node (lf 24741763391493) (lf 44535120453641) (lf 3326211) (lf 13087801408))) (node (node (lf 10000375941) (lf 7449468971) (lf 68725987057749) (lf 3178833)) (node (lf 10403111059) (lf 7010591510958326464662) (lf 15906726059) (lf 12482723847)) (node (lf 4228112407) (lf 140200686117023) (lf 8523849851) (lf 11543150636)) (node (lf 56627600613411) (lf 1925339) (lf 3293455) (lf 16913031292))) (node (node (lf 22541666230281) (lf 26941055115281) (lf 17114587355) (lf 3408225)) (node (lf 10470203524) (lf 105015911211163) (lf 15906480301) (lf 17046757502)) (node (lf 53330676293663) (lf 175926223028256) (lf 16846119099) (lf 589876)) (node (lf 26940786647049) (lf 15906480269) (lf 3326235) (lf 17046683727))) (node (node (lf 918828891648401540) (lf 12953460881) (lf 15504007331) (lf 3260783)) (node (lf 1261025489527668744) (lf 106115557073053) (lf 16040960233) (lf 16912449560)) (node (lf 2885984291) (lf 1630403) (lf 14093884496544902529118) (lf 12214599734)) (node (lf 102816082665643) (lf 114912791199888) (lf 3375413) (lf 102816082665643)))) (node (node (node (lf 1335443) (lf 130303739076749) (lf 8255135771) (lf 3178821)) (node (lf 11879587985) (lf 1387137825643986964) (lf 7047274537) (lf 3473791)) (node (lf 88521223397517) (lf 69823216705567) (lf 2056419) (lf 102265856147496)) (node (lf 2751766533) (lf 57729796874249) (lf 3457285) (lf 12885590080))) (node (node (lf 73735) (lf 12819243183) (lf 68725718556749) (lf 3375445)) (node (lf 46730922074131) (lf 855785096552431766) (lf 8389501035) (lf 1597575)) (node (lf 12819112095) (lf 140200551866543) (lf 8523833451) (lf 13087637548)) (node (lf 56628540137507) (lf 6241787981) (lf 3211543) (lf 1695816))) (node (node (lf 92918464454789) (lf 97318524526761) (lf 53332689952801) (lf 3539297)) (node (lf 30238650343447) (lf 7010609527555859234970) (lf 69826438324327) (lf 426008)) (node (lf 53328528777233) (lf 106115691389105) (lf 208915598884956) (lf 786484)) (node (lf 10920940892388331929608) (lf 778319) (lf 3359011) (lf 16912449620))) (node (node (lf 1433745) (lf 3959857203) (lf 1603340847951921188) (lf 3359091)) (node (lf 50031738724379) (lf 864795044787617948) (lf 130857723298000) (lf 10469408796)) (node (lf 11208532131) (lf 5167980613) (lf 14093884494345342271550) (lf 105565599039546)) (node (lf 129205167055019) (lf 1794259) (lf 3506485) (lf 129205167055019)))) (node (node (node (lf 2483101701) (lf 8707709976289488486540) (lf 14832853147) (lf 3342663)) (node (lf 1543675923) (lf 65425170161687) (lf 15638257833) (lf 10470088732)) (node (lf 8117414157133615939732) (lf 106115691405495) (lf 1728691) (lf 11274879016)) (node (lf 3557072901) (lf 12101532530700077006856) (lf 3547567) (lf 139650862661696))) (node (node (lf 1122439) (lf 16040452267) (lf 139103053766813) (lf 3490133)) (node (lf 46731190542357) (lf 12953526441) (lf 8389500973) (lf 688135)) (node (lf 14966579355) (lf 7084410014100092207262) (lf 17114833147) (lf 11543511084)) (node (lf 100617059377319) (lf 5167947789) (lf 3408153) (lf 16912449608))) (node (node (lf 24740957888517) (lf 12953460911) (lf 1585320401457250336) (lf 3457381)) (node (lf 12282224791) (lf 9224218816401005428890) (lf 13503584176538449985582) (lf 548888)) (node (lf 53330676293657) (lf 869299194305118368) (lf 139105000063196) (lf 102266795671606)) (node (lf 8560081976655523119240) (lf 1827023) (lf 3457321) (lf 17046683744))) (node (node (lf 1433759) (lf 3691405347) (lf 1892455) (lf 3187075)) (node (lf 102815008792731) (lf 35738356244527) (lf 129757943038128) (lf 10469531676)) (node (lf 8338730055520019054755) (lf 5704884293) (lf 140204511576254) (lf 12482895930)) (node (lf 1417261) (lf 51132995510293) (lf 3473719) (lf 1417261)))) (node (node (node (lf 4630814725) (lf 3288719399) (lf 53332555817045) (lf 3195211)) (node (lf 5570256915) (lf 11437512784544503578646) (lf 7449976939) (lf 425991)) (node (lf 1302559) (lf 106115691372719) (lf 7986798647) (lf 11275075624)) (node (lf 92370051022980) (lf 1925325) (lf 3162383) (lf 1597524))) (node (node (lf 1122313) (lf 1450033) (lf 69825498701915) (lf 3277151)) (node (lf 46732801187861) (lf 11584834533905444192282) (lf 15906726061) (lf 15436144742)) (node (lf 18144022470681) (lf 1581121) (lf 17114816747) (lf 12482723892)) (node (lf 8486285992611741450374) (lf 14027432077) (lf 3522841) (lf 786511))) (node (node (lf 95118293082253) (lf 12953460909) (lf 811043) (lf 3408231)) (node (lf 10330320810210796666888) (lf 139101174472891) (lf 16040911023) (lf 1695768)) (node (lf 88521290514576) (lf 565315) (lf 139104060407996) (lf 12214403126)) (node (lf 32438747504683) (lf 53331750363153) (lf 3457325) (lf 32438747504683))) (node (node (lf 1187857) (lf 12282388643) (lf 108203214755541699262988326) (lf 3416479)) (node (lf 120409073868947) (lf 35738356211743) (lf 974899) (lf 13892812828)) (node (lf 2751766563) (lf 12027628456416746422278) (lf 3227907) (lf 126456320278586)) (node (lf 11068532859376786292772) (lf 1531274456545656852) (lf 3277119) (lf 11068532859376786292772))))))
set_option maxRecDepth 524288 in
private def p1723561 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17ae01c803b05610a9e2f5807d04fa00e401d82a68bd71de42f5493784fa0b842a281eb05a124d60c686ca92670eec1e184f2926301fc420492d8a8a12942ba492585ba24b4492492f87ea0fe2496c543063a0b7412b88b701ee0b3c1698281120e15d2495c4dd09e10cf6037806d06791aa605f86a89173149c2a745a58cd2169216ac4dd117223ea167c2d50a260b3a494c26d1189220620b8929022a018c4404929882a105c169492785b6249618e835882671a2c099492389b612fc2794921851a175c0e5491f917e175c14643f58a0e0fd4238491d899a13d248dc3d907aa12222b7c5270add24662668568863f0c8418f807c922f0b743784915807600f4244491384da20b219ac0bf0d910cce199833500f924461ec83d309e9243e13e82dd05a524362a7850307f1242e27e83fa921313fc27e88f88d5315bc14545eb8d5201f22b7c5eb0ade153a483c4a903e124160cc81e90421240e0f48176920309bc14748ff8d02152a47ec5270ad523ee26e848491f30a2c47bc83307f523d6216854e91e702d447746258c4a0e6241ac0bd11dd17a605e842701ce20d42f448f188b6123c45f88db08dd23be073883705152296452854e91db109c1fd48eb8a060fea448c0cf019a1fea432c18d10b709b4146463186e222422f4c5e90c62215e14686758a160fea2ebc8570bad195e12e825100f916fe43286568b7b216c2de45b98cea16e22cbc5970b7d16862d080688be720dc07345998be61664301834691d314dc2c587d08b2316442eb47ff8ffe07422eac6750ba9239605b88d691c30d243ffc7ff0ba91886310839891bb052c1a348db8ca6174a448c45b08d9162e29b87ab0f922244261858a90df02f43efc15701c118de05f85938852237a2c5c5370eaa162c05e86e88b1714dc46e87970a7214f43c187ab0f921d5447287070fbe157c176873b032609bc14585ef0b2618dc2f685910cae17a42c586050bce16642fc85250fae238429187b906e2236c1fe87250a0e0ad423986e90eda055c17a886f03f60b02470c48b11c2239e238850707f9239629b853d0f0623943aa48dd8a6e14e429e87830f561f243aa88dd0e0e02fc472c26f051617bc32686370fae10a4471c3ff11c30dc43dc48df86e20ffa46ec7df05d6157a46dc5e90b1616dc37488d982ae235246bc14d11ab012c07348d385d2157a311c0bd07f906ce0d982a88b070e642c1862291a3019410d48cf83520c1c14e48cd8c9a16f2465c34311931ffc2dc48c784de20b2462c51f035a0a72414c2e706aa0d741938828918700c401982a0918311bc280854c917f123c0d681ca917b06b424881cc834302f4148419d833a001c0d045ff882e040218ac069062a169433485fe91772064458425584aa01f245cc50f0ae921ce29b8872916f099c12b807c8463023c118807c916b116c23748b38cf215f2458c5270a9922be40c854c8adf19d4340456d8ade13e42b648ad8a620b02455c5010a0a22a623888a78fee0a22452c6810c6719d431948a38a3a0c2c14f48a18a0a153a44ec89d00fa03dc19582d2913b079c44e489f8c3e0e6244ec32905a1172e2c985ca865f0cbc198807c913707a416b48998a7a150c3ee431b86320c6a43fc2d305ae04bc43f4897849e01f244ac2e50ab5224e29b855a912314e429d83a8911f0bac2ad488d864a0c9c03e488b83b205bc0ed4889862e0aaa443c45b10bd221641983fc910720cc147488185060a0400a487f846a01f22e4c67f0b9121f61a5887b909e0a4243cc25b098a13da43bc25b03b521d619a82aa90e713742ba48718a6e155a30ac6690c2921be17a834290db150c16c486b8a4e21a625b854c90cf14b42a74855840221542a648658cda1a0a431c3230ae92186146885f8fee11c218dc31b00f9217632b866d0c69216e326868490b308bc097807c90af16442f645cd8b2e173242ac6830bbf19b42ef46538cfe194a429c4c50ab121462d785c18cf217022eec5eb0cea1772427c7e30c09204640885c88f3f1e7c00a484d8d721ef403e46558cea19523b9c7730d520052425c26303b1212629b8572908f197432248459006174209bc1370201210e2f9868b0b69210603483990b4219e430f480d901a0d2a41fc6090c971934325483988aa19f633e867f0c8d1a2641c8688907b10a40a884548cbb1a2c34441338cba11f206cc133014e036241dc1ad08f920e634586028be3165c2f848378bd220d633f85b69067205c2f7483182f2076a337c66f0a1920be02f821a8b53185c2c4c0690b1216a2416c185051120ae0c982889053057403e4827858215340fd8344904b1c5c411c2b710012086137881f831a0a2240ec157068d206e1378551051620662c68680902f164c31b481584de0a2a0b8c21b042e05c40fa4813901a0d1a408c67f0c09203e0ab83470a9e2036302880b8cfe19f2404c51f08b606240d6846f08fa1944403c68b0cb9201630188038d1617ca400c49b0a451ffe33a86068ffb042c084805701da03ac3fdc00100d215f433c85a08b0300042bfc5810afd1fe623787f78bda1fd633686568fe709bc14447f184da0a223f7c3ef08091fb6136828a8c17165c30547eb8cfe18c23f4c06d00de0cda3f3c001073215fc33986208b1b16342f547e58a5a15323f1c67f0bd11f8617082c7042d1f7e21b84390751) (ReplayFast.packedGroup 6 0x44004866282831d043a582e911a6156c4a884c1099214ec00980110cc1034636a889d0d9a1b8406882f306161ba42c585570aea133425684dd10121b92068c6cf113a1b3413a86e1105a179c2fc88030dbe1b7434886d70f3e227c36480bf01a2016421486e280b317bc2e585e70bf2042408580eb01de015402c85890ffa18940f085330581034644e86cd04ea20b42f388030cba2314372895d0dc6179c4018275118a1b942fc889d0d9a1e7c36e8691029e05042d285b301a21ba42c5834d892a1374291834d0ae9034613a85310af60b0c07680d092bb156c287852511d214742b486ad099a068c4adc495090d227e175855f0ab6149429c853b058603a408b8119004e0f1c00880c4913b1b7c174889c8bb7227c2ed87cf0dce1e0405e82f5102a1f8c302834712af055c3ea45db8bb61dec36980bd12ae1cac122818510fa055c3be495784da210c17689590de61f8c0a58605068e0c044a9c58b098a155a421c7791085176e13682f50bb6254c4ab8959105a1cd24abc2f50fc61814492834702ae1cda4a9c6cd124a18143f1882c8bb70a4c19f82b904da254c2ed895712b21c0405a828a92b302f4145495785ea1f8c30288dd068e055c381495385ea09b437089530d9202fc14585e7100623144aac94d0dc9254e36f82ed1139227e44f8752929f143c2b9489f929e176c44f484392a2210a44ec9511139176e17685da8727124c1c945db898a157a0f2c4a3000300042ed81e492a3156c2af85390a761324004494f8e7e0bd413a833f05261c9c15c89250c06200c4628751129b1254291461b8022004c30d492781e621440684925848a0d12485c30b0a3a09d42bd88a38b6a0a7244fc6cf0e9a1cfc37782f5016e052c46e86070b7223543a3489d8ab6157c29c853b0992220600980110cd1210e2ad855f0a7214ec2648773802600443b9464180260044320468b816e039c0708041008e1a2c214845907fe0f2c1af85b512160a72345c7a10f7e1f5c2da87a28c93156c2af85390a7613242ddc0130d1516d60d4884287171cfc1c586ee8b5310f42bb438b8e9e16a40a68429016e039c2da85b70b7616e440185f90b921fac2c8864902160ffc22a845900aa0d7c1e787470d3e0e2c0bd87fd060f0c1c3cf486d83be1fea421c1a511211eae07188430af51e9e1b983fe8b53012c3a342bf816e10a41ff835f08b20f2c018840f060e0afa0bdc1a502f60732218c3cd0b520e02207c0b7085211641ff83cb06be224215fc0cd016e09d42c3889103be0afc160840f0a0614cc1fd84310c491e960c481d08f47147414e479f84ea06a40ef829d09f20b023cdc2e100be08423c3c7a10f7e1aec3fd475d85c220ba3a2c1e90c3e004a397c26d0d5e0a2c38ac7e30be91be62a3841a8db309f4196886c8d7f0a0c14083a48d7303f42a388a28d6b09c413985808d3b151c34e82d2865703dc19582ce84a30b6c128825d063601f407b82ce8d670a0416b46af84da0a7a356c26d05391a7607f83a48d2f1ef40f481eb00121a2e00886708cff160425a86208cf3085c10884bf002600240cf467785c22202339c2e11139005635e80148cdb1b0c33646698d2619a2333c6a50ccd198e35686628cc31a8433046718d721e7a326c6bf0c99190634b86408c5b1b1c316461d8d36187230dc69d0c351806359860087531ad41d4436787aa0d9a1c0c3cd07010dfe1e6837e87030d841c0437f86c20dfa1d4c6af0751004e00983a8801300241d4401180220ea200ac7a3002919b63d380148cd31b6400a46678eba0052331c787002919863a280148c9b1e9400a46418df20052316c7ab0029187638a80148c371cbc00a46018f3600521d2c3a500290da61b4801486d70dac00a45878c02161a2e3c6010b8d166e300859a80d3190403440018c820002309c6690ccd0fb633983ec8b6319cc2d846118ce6184a306c679113d15f633c857c8b3b19e42ce45958cee16522fdc6770cc5178633b86108043183401045d98c1a17622e7c60d0bc116b633f85fa8b3f19342cf45ab8c9a18722c2c66d0b09169e33686608b4719b430d416d8d1605b2050c68b01411436338850c87db18b41f6416d8b9e05b2050c5ab0141167e2d680a080d3169c03445958b3e01a22c7c5a300d100862ca80208b0b163c01040018b0a00022c3c587000122061d28880921f243c49248918062224244ec27d11390e661e883989013123c404490f84be249a451c317121d15ee13a88a287db0d8c1f644d787a2135a1f0c3cb07c113561e884d4888b0f3c2224443879e110a1bdc35f06f50136017804c870300d41c0437f806a0dfa1f1c3cb07c5034e01880d281a300c406844e5865a15ea118c3d90461014601b805087cf0f4c1f341bf807606fa0dec03b0379070601d81c087070f64272436786ce0e0a483c237120d036601c80d892970c8c1ad494988b611f2459c8eb0a9d16962d280688b5f000445985ae8d5310cc354457b8a8615ea4a3c27304e2062c2c0457d8afa00024a2c4ad04250e4e1b88392928706b40e6494185860a2442cc5e70bf31a2c2fc466f811e2162332c68b0cdd094e130825300f9187e2a282d08aff00042bf85c287330e6426a861f0cf21992163c2c7042124fe06b82aa927b144c2bb4415882a10442bb46758cea0a2a49dc3c3078a085a49cc8190521)) (q (ReplayFast.packedGroup 6 0x1e043a980bd102a17bc2f688170fea1edc05e81c891bb09bc4ac46498c0a0d12309c3e9083e0fea065c30f0ad5016602c80cb0ef61b843b2874d04de184c3c7895f0c920acc2458735030a12543d887cd0512012c22d85e70bda17e42c887f503a211bc11f84ad03f60d6c2ab82f30a4a0b02309c77b0e9a09bc3708613031a228e42782888c27184c39a824506961dfe0ab87ca8b7700242dd46138f7a184c26282ed0aae1c0447482bf85f623720a0c2f3099a15d2065c059057e0504451896712c2254c0c6848b017a032c24a87750efe0dc422d837788e2196c32c85f1102e0a342858622819709bc4ac85e70bf217bc2f687f5102e02f40658149047e09bc24587310ebe125415987b506b6252c22d82f30f7211bc0fd88ac819709bc4ac85ed0fea16442f385f90be217bc24580bd03a2248401780410096011c0d187310ebe1eb43cc849505661ed422d847108de0ddc256855f0aae0bac289852511d21bec154851b05e6143416083e90195254e05e876f0e5a231c0c2895292c3259c4b18185034217b43fa85ef102e02f40a4896092cf02f4469876f04de06344a9828c92cb0acc2cfc35d06ae0c8432b40cb817a09bc0f081df03c6188431285810b120fac07680cb0b3d258e396895f0e5125863c4875f12bf0acc291414f8f1a053a4a9c5ef0bda205c3fa81490f1120de0d0883711a9254640a82fb1011228e05e88a3048a2544395818d102a17bc2f688170fea05243984951817a25444a9818d034217bc46688d50ee9254e05e88150fc618141a382fb12a52546262855f05da13b2320c0090c81228e05e88a302ae1df405e88150bda1f8c2c88605068a0bec2c58557098a1cdc3d981850096124c0e848c5806200bc07148a3831a21f2421c5d703a1202642783468ffb169c2f6479f830a21f2288c303060a163a0a0c059057e1cf444e85110e82050415982eb0e4e148c37781890916125405b87470ea20dc422d84710cb2205c1ff84290e9d1dde22d848f08dd1dce38a874e8a2322743a787470096124c38a86ef05da1c9c12281890ffe144238ac0b708521c5447247718cb611c238ac5b70fd6237a353c55f0d17156c25e84c30a7613a22edc74b0ff916160c4846e8a230d2c0ab874e89db055c0a5870289d31d8c00980090022199a227c0b708520fea226c04b0f110afe36986cf126a1fcc2f785ed102e1fd415f43958916116c36d838b86e211c215fc6dd0d221b5c37186db06e2124c23888e70a0e117422f80b101820fe42c382bd883e1094312405980b21d4c37387cf0f02063405e8275051a17bc2f688170fea05243db428788b611fa0e4c18d0293124c1b888e680b3176c02c876f0ef61b4c15e873f0e5609b405e8185051a179c2f785ed100623342e5864b0b22052417981c90f06162c2bb855b087a0bac37982870ef907263bb86a70a3a0c4c18881c905d61bcc15f877c869b00243b942bf81a2053421485a501c2115408485c5019a10fc07a41c985e6157c2ad83590a1e08fc0e482a1034606b43bf84ed09d2121a0e4c2950392012c3ba4149857a1cac0c2826d017a0a342f685df0bde16ac46685e70cba200c3bb87710292162c2ad855705d612b437989610efa0534214883501c2242402088a2829323143bf82bd0e561ddc3b8851d053e0a7406481a3035206943ba804b11aa0afc2ad82eb0de6052444880570b090afe28785110a4a15ac2b4843d099a1014243837d0efa122c2278394857b0ba442141f98e2a0a32068c04702aa039a02cc5db01a20e2c02c82f3061623a42ab84ad03f21e3c3e886490e6a15d426684dd10121f320fcc30b11d2155c2ad82f304ea25642f7864b03f20ba4175834d089a0af44748557095a23a43eb8575099a137440487d2857b061413a89590bde192c40b85cb119a179c2fc80bd029a10a441a80e102120fec0208047052a0afc15e850702d9113617584ad11d21c1c2ba895b099a2022050c3eb019a02821a6c73b0dda15dc21e8737050f0534214845483f30a4c15c87970aea139c291405984ea257c22688e90ab60ba402c87d10e6a061414385f5118a0d343e6405991d2155c256855b05d60ba413a80bd12b2179c2f785ed100617e446685df118a1a2c0c2879f12b601640fc84f90e5e1ab40d2895112c3091c02a820092a3033c066896100ae1e1a0fcc5df05860b0407580ed03c2254412381f912c116161b9858492c31e1c020858506e61eca4a8c4ad0402015402b895080b325642f7864b102e02f40a68429106a11541fd802f079e0d8c02c495b8e0e0d34382495181d603b43c3468b8dda1cdc4728730889b09d428e8531089a192439a8185050e17d42db868d118a1ab42b487cd034613343d8868b0ab60bac38080b511ae1f2a345c50f12b50a1e3de87e30b5a0a1c44f80b50e0119263de82e90c272544324444d8a62147413a80bd11a625642f385ef100617e432e88cd102e192c2b585690c261cc446a8737089a237a309c51d0d5a06a42bd80cf019a09d446285310ac222b416181e309aa184c205863f0b8a110c34580f28c371ccc261861a8d170534345461b8012186a469c4c511a5257e149878f057209d44ac85e7100623144a6879292bb0fac1fd438b82821d04393874d113a0bac1c5489d8e96157c2ad84bd098614ec3fec01300220024330414f8026) (q (ReplayFast.packedGroup 6 0x2fc05a86e091eb149c47a46ff8fc6202c14485050aa1190637f8640941b09bc2968940847308d411c8176850b004c1424a0b8e5206143864285802200241d4828506d12826475854a940f0c8c1aa4a058a5212bc2a6445f87fa141c236445d88ba117a501c4ad083a157a271c4e3064a15d2094c22108b2115404381290b1d087e111821f08f92806144850908e127fe0c1858093fb063423a49fb8872130c2ae423182ba08c24fcc25b11a108c60ad807c82630c8c1ab8355026208c2404c4dd0ae604ec2ba40dd81f2106a06dc0db01ba202414549f585fa0bfc2c485950bc627d4210842b0c4a09344fbc529096615324fac5950bc6153c2a985290a56210425d824c93e7055c1a540c78efa1dec369873f018e27ac3c049f18b7e22c24f7c0b9015a15f2344c8fd0d1220724f6c1a9034a1fea4f5c42711ed27a624a89e293cf055c4f2c42708a9278e26e82d511f6122423382390379211e2b5884708a92786257817f0fcd277e2fa89dd8fc6207a4edc54f0a9a0ee421086209157124c0c683711156061a4ecc24b02b20d2a4ebc0b5029617ce2f9829093ab0ad440049d385220a2448cc0b90d6921d62d0858f0afa1ad4056828a82730c8c45b84eb10c615e4289813910e904c60968131123120fe0ae815b063e20fa4e8c2b5137923de05e88f70d0e1a042f886330ce923de05e88a10a9e256428188f6938f063423a88ab039d20e641c854e8cfb19f42a7499f8422129c0fa4971933e0e5a4a3c28b128e0a4249ec67d08a1246649e82aa907f195c1aa47758cba2462395c97110391c3e41f845686ef0dd435a40c78da61dec06385231002122c38783770ee9031e36980c70ede1df44e382b50e7e1d5c136872b11d20c0440e86050fc625643bd472b938e0ad43ab873f04da1b4c3ba877b017a25642f785ed102e1fd43958557083a237a395c4ad098a1cac4e7c19306e2188c4e6c50708e5272626e85750ae60a942008488938f271c39f4837817a20da3bbc18d0eed26f624c852292e3213c145481f84da207a1bbc371137e1cfa063c6d313920ddc4de40c38186001406343778eea1dec4b889c909160dc41bb873e939714e42ac49c98e7e148c15b89c78da61c3c3ba877b138b124c1b889be938702f439749c183260a424dfc0bd06ed26f624d870e9377053407047ff8ffe0d2a4dcc7570a5a1daa4dbc2ff136b051c1a349b384da02f447689b190660a2a4d7c157106926b611c89ab847615d22cec3710926237c42e847484cb08cc13240178172005c07385b70fc61fac146801f0c4500660cb828c802f005c00c859c934f0a0c07d82d284cb05d40f8425584ca0952444c26d06020a7a442c27d11110dde0c683770a12141c2cec8850519016e084810b024a016c2ce85a08c230dfc308862086ef06341bb49978962265a13bc27704f215f2406c80d0aa525c605e873e8d07147c0d6847d099a25c414e440f84be0b9c1ac43f58b0a12dc0e7c7f50d0615320c7c8190511061e213854f0d021954319867b06e2124c46f89a713360fe425a84af0a1613f41f583f50c4a103c0c7858682f7012c248851f035a22f40bd82a1039e061c12388909353237440c88668b0b12dc2c249a786e2124c236850707f12696161809d05820b0c25080f30b8e18924d1c0b7029623524cdc3e90846266c2a749a18dde0b9c393499f8b4618d209fc0eb027e04224cec2b306460d5a407c427101d266e340863307f1262e1798578905f1efc4c5425d84ba20ba4ccc3eb07f9265e22e858482430be41a381210585233e13a88ce861309d40678308932b136c29f857288bf188422f85809327090c181834491cf194c3f58379031e239a4c8c0d301c9263e1f483f889a313442b4498d8d8a1ea4420498b8d761e8442049898496054c1a54145828a033c072498786460aaa4c2c1230585260e1b1835f07f1260646186a28b6b0a742da829e92ff054c2c7497d86fe11fa4bdc041031e07424bcc5030a6614d44b0862486130c2414f49778f8a004c00480110cd916ee3de85ba910314ec29c86df001222020a7c4c3029d25d629c853b0bb525ce06482aa92e30bcc2ba431386260c442d0496f8d6a1882440c6df0a7214ec440496d82a20d1a44fc961113d25ae17d892492d3107c22a4519806200bc072436b875e0eb41ff436986d20dac28c496787960f3c22b4963876a0ffa4b0c3fb07660ff244fc5830c7610d2443c36306be0ff242cc24305ee0d1234dc3eb0b5f16bc06940cb8a621104065440f82fe117c1fa866480b3016438787230d36103a1b6c10b07fe014c1b6802c8d37221c385459f8e361a6a207c70f0e3a167c38682750d961c44385840f017a162c2ad82eb05161bac2f788170c961c7c0a68429106a11641ff838d0e2d103e298830b0a3a1c7413a86cb0e1602f442c86eb05161cbc2f388030bf2197414e88ad0ad208ac0b48961017a0a2c2f7864b102e23bc38f87170086012420748598d961c7438580bd0e360a2c42c889e92c3053438f4953817a25422cfc70f0e161c74365859f0e22221e38f86cb0e3a02f440a87e30c0a1c6c0ab8951068e1c942c582f30aae15dc25e84c3088e1a6e0048013002218722cfc26f017a1c6c34d82b312be122c2cf8709092a064c38b872106e2221c147459f85d2167a0e4c2eb0dd5016602c87cf0dce) (ReplayFast.packedGroup 6 0x17e411a858d0cf60a242a681791289019e02988f711a61dac3ab873d015620542c686810ece272c030c4270ec9014e47b86a50ec61ca4029826700ce045c07480610eda243c1ac875705e603c43b58a350e1a1cf40c28a0c867b04943b440f191ee23a42ad406180a623dc033811d00c2045c133856101e21dac52b835909d203f419e40f18e5228d439e86d1141621ac34385f103421d92033c73d01e21db4033876b0e5202ac2ef42018b1a1a0443540f180ce1ca4055805304ce01fc47b86a50ec6243c1ac875713720bcc13788150bce17b42fc87f505820b0c0f181df03c203a408c80610116064c3b587290ec21a8c3ad84b71202102410084cb094a13d424584750766210407889ed0ebd080627984f709ba122c45a876880cf23dc35340538e7a21543ab87630d4a2504446876d0a62014c1a782f3040202ac47b826f102a179c2fc82c301d204640138067073e0f1c1df84f309ee20b424a838292830d64131870d040202ac39e8a0b052217bc2f688170fea1d940a4875e9177109c480485584021ca4523876b0ec61a94487876d01561cf42efc4b7032622ec14840538d4a1d8c029875706360d5a029c35d0ec61a94517876d0a62080439488f7047e098c45b870d06ae04d408c8053004e019c1e38a410ed612dc0c48854840323dc08b86a50ec6080418d80f7116e0d62100c5df11ee04741e38a410ed61d5c47b811d0bbe0efc1e38053022e1ca44a0813506b208fc13182010e1925063528763116e01f41ac882d847a13ca2efc8f7022e03a439486a50ec6177c45b835905e6223418d876d0eae14c439e819304de25022efc8f7023a045c02980f701f204d427487570e520d6411f82630e1a295c3b582018e7a282c137882d0bda177c25b820094af12f42af48f791ee1cf2517ca2f14ae056c45b4a5982aa011c0724a5786ba0d5c133888c94ab1c343af8a4f938a1b4251ac2b7149d272e352876310ce22e451a875683df0c6c0f782ce91ef272c3b286d1083a23da529c3e709e529463f58856949f098c1ae49cb93961daa480c4b703262402359c5450d6528d6487876c939710dc21c8a35139613a2526c2b7033928d61e18a34920314b448088190aa1292e4e2875e9493079c108461f8a8e03f416944a7894e187a523c53d0ab214f426184bd09d2291621b855a946b10dc2f5c4bd09d10fd625e8558833f16942d980d2824b116c3868729091e0fd208fc79d0f761adc0c6811f123217ac3028303060a26242c78a350d0e17c44e9411f831a070c0ab879d0f761adc28285250a5a14a429582890ef617bc2c685cb0c0e1a044f98989047e090c1228735023e210425a842b0aa5047e179811f05fe04943b2827d148a1c04170893705a20b4c07e85bb033e1d7626388d0833f07a40cf875d0ce129162168a0f02111d760f3884d03d629142dd45eb8fa20634179879d0f7a1eec35b89190c0a27cc4c4823f0486091439a8a470b1a1a04502854d0a9e12b425a842d08421c04420811f05f20bfc3bd876504fa150c17085eb05a619cc4d382d101fa1d740f48697148a19c2523c7d1031a0bcc3de87bb0d6e207c14887f305121d94507877b062a09ac3808543023e17ac17082d30ce6269c16880fd03d21a5c33884c711a229161f28004946b149c50288b10a9e12d4210884092331f8c40582910512246451c417d831605f42c044e389121214287846710c6138c0de4a2385e60bd42bb8543018d240e14084670332240a3d2c4930f4927e624789f89113147444449f988b6147c0d688650ffa11fa37cc4c7097e25da26cc1eb097e1364255461181fa1be21b0c3610c211a6e1b1869a814302bc05040ff801603fa1a6c5430a7e15041a6412992ce04a24f6c35f1469266e2468a22907f0b9c41f498d806627b2308c3cf0c211a6e018869a8e8b1f1c4c640598386016234ec2810e8918c626389f884f314ac4cd40a184f2028207fc54701fd186e246863084bb0b9c12e4431806a10c21b3c4c50c350d363bc834c807b00f41b345d785c2047408b806301f618b22dfc34506960bdc0ac858e80571f24004802a8b3305d40df41f984da02f40fc82a08793175c144420b83d60b5a104c4c10ab107c62cc86ac80bb16fc2a8402b8f92004c008862c804b116c246846e800b0174002802b004a0824101820b05a602541e48111020103fe07f8283001e00141d3869d03e20b5a1fec37107f9290e18b827d0551184621f86108653152402c831705be0d5a18fc31f127e01f20dbc27d036e0ca4154497192e20fe2520c2eb0872157a51fc04f03b528f605b8592850f12341434a3b891a116c1c543df87be056422c4a39940a276a51bc3df072d28d61b783750fcd28ce27884f5077a02441f34a318a860cb42ba4a2f86ba0d541928230945b00e4515c03b055d28a610a82f091f723ec26e8a27880215ca512c0bf0d9d288e2138a230c6124363f5880b1219288e2df8552944300e401d82ac836709fc0d9428f84de02f4213828e89a7146c18184d30ad1287e20e855a851f22cc14741f1846a07c250ec31706a9286e1928a1989c215d219ac2eb066a0a3a50bc3d907ae15ca1a0c42707f108760ac83410582059c10e87fa942b16942e2884101e614cc1614a138172010c0734a11884e153a459c5ef0b1a205c34088b2833f0014007819e941f)))) (q (q (ReplayFast.packedGroup 6 0x143c28a8467037a148c3a582a5031a22c416886870ef217c43f94173895a05ca10cc18d039905ce3a58173041b0e6c3e48a17069a08643e48a170a1e0f541ec8495090906d61d086f9095a0f4c1cd83d9041a06d43e48a1709ea0d3424a82198f82083c3a541b591621a0432a8911092a06d43e041f38e3607cc12d849b1221081e191857883ff0b6c1aa41f383e61c6a0fac249108107ce0f9849b1222074c40041f38e66081c3e084ad0e96116c0c981f308de196c2f881fe83e712343d74199874201ec1d181dd033213141b381f304ca07d20ffc9d50fe21d8a0fac4ad03ea1c6c0c481ff12361f0410c865b0bb2094c488823f078e22fc3b1425380f601c41e983d904d213d210cc1b50e3507fe38d84ad092a1f043d781b50312196c2ec81ff0f1a0f1c3b188bd00961b7a0ffc5cf031209140ff4207892e246a0fac49b095a24444ea823f0ec61d2c0c987f10bba07fa0ccc3a30736066426541d5856a07520ccc20712221f140cc81f5095a086424d871b0ec6094c34385f1103e1d2a129c71b0a9a14140f4874a847b27143a5421987ae0f6427287c90a4e126c38d874b039e1dda0fac7c107460e6c2658207092a24420ccc07b074607d40f98175040e1de425681990f821d2c1e983d9041e1c6c24d84f4841f06343bb87f70fe507a60c688a70eed06d63bb874a8333125448d4135887210dc0094125836a0b840f48135001a083c092832b047105ce4f88776826b0494170800d03d2083c09a825102e504d609282e1001a07a4107823d059219bc09a819904b2086407b83c0826b003411e82e1041e049409a82c90cde08fc17987110e1a094c07b811501561c2c1a2884f0fd90b260f48172847b0494170800d03d2083c16780f70473094c0b9413583d20b840068239026a0b3c07b82528473049417081e9041e05ce2638216826b049417081e9041e04d42638218826b0034337823f05e6070c09283ab02e60b841078179026a14942a182c90232045420e80ab047208f43a087930eb209b448f423d8386152411e83610ea21cf43a68755095e0cf21b0c18f0c910cf628d845b091e06b445f85d10ba6201c32e87eb08fe15ac46f8360824b0b840068007024a07a410780130d6603dc19e800d000e049425f8012854706343a8429b854613fc14d42d78bda16343fa8681118106d60da820f03d20034003812505c204d41c185450026131c16b8218863302f4213854b0d0e1a042f8863310ad0b5e0f4800d04a20664170849504a60cac15c852282e7083c0f4800d000e049417082d70432085c0bc816f02e6066411f825104a604d407b832b0a4a14f444c82cf0ed61d4c391879505e619bc18c851d022a1f64055849510ca121c3ba85e6878f0acc52143c18786046218cc30106310efe4e28788867727143dc4319917e211449442d787661be2107c00d000e04941708065041e1a720dac1b512050966006890504b2225a11ec23d05ae1cf438588f10ea10b5e1a286ff0c0908f6391876b11e21f6209ac28103d20b8416882d7026a083c0068007024a094c1df838284731c7c3a7876706321e42107c1e9001a001c09282e10502019402f801306360cbc23486b30a8a04d4339833b047208f410784aa877f07a40068007024a0b841408199120a1e6c032801308d21acc11c813500f90ece26484c100250e0e10b84c70cf10cf6129821686330d14427881e851f14dc0f7c5590786156a0f6ca5901c627bc2d041c986161e8a0ddc71f0e4610a40e4418f8fc6202c450828a824b0b8407e85470d7e226a078c0bd07f5018605d88e680a702bc4ae405186320b3a016c73d0ec6014c0ae86a5005a0c6c3ab888d0eda14c4118823d046a1b440ad88b711ee03c43b48051095a1a2c3b5854d0d0e17c446e876480a314c42af84f309e21dac24d83e7024a019410b402d91ee00b403080510e5205e43ab88d30e7a1dac3b386d1051e1d92028c05100c207dc526406180a200b43ab88f70e7a09bc0308729056e282c0c7855f0ed626e4144858d0d0221a20c7c75704de12b4345876b137222bc1444061805a1d5c39e826f00a223dc46989b911ee234c3b580530ece1d8c352815b116e057411882b70e1a0634144858d0d02063c25680610aa1063e10988d1046e294a033c427135100b602987630d4a056c45b835500a61a943b1823102b622dc033873d056e282c016815d03de1d9c09e88f7031e13a42a3887f148e09ac28b876b051218442f7843d0c9627943b2418f80a61d8c352815b116e08c4033802d059e07b4483852102ef13d41de84f081e31254519402d80a61a943b1823102b622dc03388f7005a01442af876b01d21db429382b701e213c424a833c81e31db429384df067903a62a18a1a80a3014c352876302b622dc1aa402d80a6043c07d80fd021a1a943b1823102b622dc03387290ece057409e80e909d2130c1e0876b0da20d5415b873d141606740788051005a199c0f682d10a1e14940bb81bb067903c614086670eca00b401f85e881d312b42a284a7097a09ac3b58a1b0e7a064c3b6818f1161019e0f382cf01fa043c074821680a7014c207806700a6097c47b86a50ec60c6c02f81190fc203f4074c4c7097e13a2033c8f700ce045c029811d00be1d5c469876b0e7a26e412f86a50ec6103c074826f05e604d4161807d0bfa) (ReplayFast.packedGroup 6 0x3c607881bb03a204d429181c906520b64098880104770c8c1b085130a86288415582a9080615e411d831f037e1664133816f09ce252c0ae808914510b6626f82d909b10ca63ca82d90f1d07260e487dd05b21f42078c13510020cac19481c911d206ec09a80f105d60d8426c83a1017a10a44844361864615dc20182ab055e09fc4d681be86570724474854903a213fc388878f0f1202f4484804b083a10a441a855b0dea04f41728058865307240dd81d1026a1e5c3ed851f0eda1ee440081c90fa202f427f87250096242441a841d027a0ca2098c323133a0d5404781310a262884154822d063d04c619188630aee04c42018a2a85330f5c1ea40f1839223a42ad841d0ab204d429182990656139c0c9886301e213620e8c1d104a71ecc27e84ff0f96094c0bec17d0f95074609a880103a109a62ad84c1086e16ea0e8c1bb02ae04d429184f9053207444f5871d0f761e7435b811f031a0d1c48c860483a313f427f838303a20d8438e41d182ae122c27f804b106a09a40e887cf0e6a1c0429b82ed06550e0e27e84ff0e2e1ec43da87b7017a23e40f4833b883a1542195c5590ab6139c25e8367082215ca14cc1c9052f1c9419d87d08377253409ac13509fa02f427f89590bde205c0dd88ed052d06ee0dd84ff026a25642f7881709fa0a5e0be87b283db111c3f741bb83760adc27f813512b213f42f7881703da05f43c441ed83760ad423484ff026a256427e85ef102e113c05e88f9083a184c4b08887119a2314437815703da05f43db41ed89fe25642c686070bde205c2f385f909fa14dc438855b098a05f427f875f0f5a1bec39880cf052e03341728343018e09041248a14826b06ec15b82b5038613e427f87650f1e1eec35b879d0f961ec40ab81ed0f9e0f641458289017202b40c1858114721a1c305859713e626dc1a38221052e04d443a41ed83760ad426c849908d214dc26e8809122a15cc12a88fb088e05dc23285ba839b1c0439a82ed10a506ee23484fd09fe0e0c15c81cd0e3a02f447c871f083a109c39181bb112507361c181cd053207b428f8a4a853309640e641ed839a02f427f89590bde205c27e88f9083a0e0c15c84690392113c19585370ab60bac4ad41cd87061d943dd86b70f3a063440f85ef0bda23342c887cb0f62012c2498145039a06a414c81a503d912ae3e9851f0ecd0e0e27e84ff0706139415984cb0f1e271425544cb8a2e152419584ff031a0a2426587ca8a2f139428b825909fa145c27f89590bde233405e88f9083a11a446c87b5065607a42a8c4ad10e1145e23484ff0f9a1f3c24781e90a6e12b43d88559009609a40e8870105da1cd2272c4fd09fe13941c1450f82fa1c5a272c4e50a4211a416a84dd0656100442444e5856613fc3c7818d0512163430384e50f96055c08f834689cb148423487cf0a6e27220e8c185048a074226fc7d90a3e1daa26cc7650a3e1f32265c58d02ae047c303834684d313fc13444ab8f121ed4159851f0ebd129e2538717091a1c82253c493091e1ed224bc1570e1e0d1a16ac2d509ba0a94244447f832606343844469839213f427f87b906c21f421ecc1570bde163446686070d0227cc1a3829713ea04d602480e480e301c409a412580e2049211cc07104710ece03883b2850b01c4142431f80e20c7a1ebc071107d04e60388138846301c411843d580e2259212ac07104a900260388008802301c400843d380e2195a128c07104a1004e0388012866701c4199432f80e20cba1e4c07111190f06038890e854f01c415343af80e222da1d1c07110510c6e038831a80fb01c403e43818ff20a22080c10107010e86378851f0e09040e08a811d082e040a1cdc065042224ec014811c839314740e487650ebe13f427f83608393146c1cd81c90e42126c28d839b03921c8415a8522873727440e484fd09fe0e0e38e871706c3094c0be402d8eb200b437840f189fe02f444184fd01e10766046809303b10d362b78288867b11942a284d885930fbc30841c983920b241df878e85b302f421389088593146c16c851d05910cae0c684fd09fe02f44e2828d0f6e1ecc2f7881711d90b663e689c50f690b26164875f138a1d92164c49512bd0ab604e80f310a2034a134c14b11e507260e487cb04b327143d942538c7217c44ac423d91b611c20e8c4ff079207420e4c18d0391083627c88390a9e158c40941c982ae072427f88a3069507260e4815709fe0a242f7858d0c96181c40e856303e711541d784568393092c12181570a3a13fc14485ef0b1a233432586070a32259c40e83050ac614442ca84570b62189c1f088d5009602b44c841bd8a7a156a0dac2fb068d066613e82ac82fb0dc4311417385be1562080c5870c2d029e0be86b501620a2a038c3d907a601c4277849b0e361ebc36f823d0f7901ee0c28290804f066c013821a80f309d40e4407183e6066425683a3073605cc39984cb00e212540da87c103861d2c3bb865b0c1617c446380c700f20bcc18b89250f1901e613e853d074201ec03c82d105b20b9408080a7001e06fc15841b5892a1d8c3e0874b04da07a2038c7330312070c256807b00e20f4c1ec84f5047e09a44af8763036a23c43e041b587aa01ec1ec84851236119c0de417383e6070c0cc84ad07aa0e8403d83d9098a1be40da820d02e61f0424a84851236)) (q (ReplayFast.packedGroup 6 0x3bc076823f02d61c7c24d89d509e21d9c266829d0ae205a4221863d0f6605f6509858082d71b8c46e85ef119a02f446a87b2820f1b8c05e873703aa1c0c27682ef0576041c180876713aa0d0438f4107817a0cec38f89d50ece09b44e187ed0bce16344018607053a0d0c12087b3017a1fb42f687f50bde205c2e588cd019e033413686bb0f421efc4778a13009222442d2818102d617140be837107d211cc07a81fd020d0cee122818510f60d0a138c3e907d603ca0eec0cb0dc609c439b83d910a61314276853d0a7614e42af877d002a237417d826f0bce16342fc8607115a0d0c0ee823f127509c637180bd03260a442f687f50bde205c3d9817d06e2141c1ff8a0308e5075608285e50efa0bec29886e3017a064c14885ed0fea17bc40b85e70bf2075412cc2590e3d075613781930f421efc4ea876713861ecc0be83710a0e0fa423984b9065504a64b084090869032e06580bd02ae254c06381d506020c1409482e305ca0cec30285b70c8e0d2c2ef87df01ce259c04185110b6209c437886ed06822754375433b817a1f8c1ea81a10852064c376412983aa0c1418080cb02ae254c063853d017a287c1ea86050b6e191c1a585df02521f7a138c4290c910756065801f82ae02f41a3872b0c06181430385050a1609b413882730cba1f8c3f585b90ad6188c0d085fd0bbe1f7c220801f0b5d054624c81b903a9032e06583010da20bec063833b05c60b940a886cc86770bec063853d10a60c0436886cd067605463648a0f02a20d0433b433b85f619bc06340cb81960cec17682e30d920e0c369433b81960cec36983830d92214c262855f087222021c1ca0f0705137e21c8437063d0cee26f80cb8d9a19cc364833b05ca032a19dc6cd0ce619d4065c6d306761b2c34886d70dba275406586d08cef275436546758cde1b24339ca0f085225b41ea86048cdf14f4333c9fb0ab6156421b84bd063d157621c84c90ab9195e3f18a50825304a42d8864981a6184613983488bfb0d8c1af879d0c461b5a2efc0310d6e21bc34840b1816226c42ef45e990be1fc22f2c53d05ca156c21b843907ea0052100c201105515f60c881810af917762e382bc89ff1a04205c6550c6627341fc40cb89fe14c41368301100617e432e88890586032c2b5809d0816249a27fc5e70c061fb44db80b10bb9051e2208146803303041bc801910660ffa1a4c0b109fd05660ac8349010e116200cc0c10031177e05889988adb0f441e7856c8bbb179c30187ed0fe20d140608181049209043fd424f849e29222e7c96d0ddd0f7626a83990cd60f742c4414f8ab210dc0a74599816225722c2c53d05c6214a2b7c2e50a7a156c0f78559086e12f42dd45638aa21c9c42984cb899622722a8c2ed0e4d145e4fd855b0ab210dc25e85da84170a0c07d820b0021029e29384270a9e1a1c30589930be2163c053809a89ff0fac47c44fd835a2522034c0690bca0932019c03100660a6a26fc53d10a502a614180a8899710e44ba43f186e21cc2054c3f101510ce624d8876833300e401d807300ea28b40cc833887031414280838089830b8c393446f88b6123c2c2417584fa05d2233c43f12d10f661768853098a14e429d855f087200521eac7e30fd619d2119c2330b310ac621c802a82eb0f54158817505a10f5615882d1046606fa1d0c3710ca61fac49788de828f051c22a4341848a1e7a19dc1850675026e29384270a9e1a1c2f8867b0cba0a24148809b04e203042be85810b42144422088fc86771fcc427896a866b1fcc063432b930a2692054c0fb015104c609885768653064c39b431f8012004c28b41bb889615e2098c44b00f903c619480f10656119c159831f0262148c40081ba86570e84078833b0dc2148c24c86cb126a1b6c19583710cb619642f88817066a1b9c37084fd06821b8a19ac0f109fa13fc29b833507a90cee078833b0dce0adc49a86cb0db61b8c370842709820caa19dc0f1056e24d436583a10db6124c29b80f109fe1b841b8832b0676196419a88170ab610741ec41cf839e11ba1d0c0f107422532260c85d07b10e8615983a0890b15cc200848487171504223857286530ca4078838b08cf1b4428f86e4871713041c580f10db6119c37386e109961b8a233c0f1093214dc26e8809122a15cc47d8255088e1194233817709bd145e008866889830ca426044fb8cee1842277c4f91421139621388fe898303c436882b90a3e25521eaca1f07f10ece29b8574812713bc04984f086530e2c19482b501e213fc370852309161b6c1b886e309961b9c29b833b07aa0a2c0c98a0f0d9a1b24176855b051e156421b84c10766137e00880090cd10cee27e84fb0bde17b440b87f507f20cec23644cb89f2109c45283d888d30b54291444f8db60dc437043d589f613fc454421d828e08721c5c38b07a90f6627e837107f10f5607883a18dd21474368438b865203c44e8831e865713ec195438382a22542195c49307150ca607884fb09fe1b2c36d86e1126a0dc424988a8863f1ba428d86e485b327ac36142ad8586058609182ac82370cb413e82b0822f045c08d812d0112058200ac0110012004c00a42d785ae0a22129c0c901c908ee0098600829f12f40a741d1866615dc2ba844b09c201f20e4c723026b04d43db40f181e2094a0ddc3610a6e08ea09ac9c50f9d) (q (ReplayFast.packedGroup 6 0x158419f8001003e032a0b4c031033d032e0b483010e7a27540658753084e149c33e40cb8d9e1d4c0ab84270e160c0c18287490e861a7c45c86870c16276406541698ea60566293880f0d9d032e2c4862b084e149c2338459019621041f084af02a30dc427f854a819712d406588fe829f24ec1e28933046e05c20a3c04b0f65045e44f88ea814718243258157022e028a09ac15701a2092c465411f87e611ca08bc441028e211c32387eb11d5028e22c84670c061814303865d0fd616e428c856d01ce0ffc1b5835f0145041e1a588110211028e1c680a281bf124c1d040cb875a0ec420540a387c218a4313860d0b2a14bc268401f803e00043a780a30e16032c00d830101ab275439e401b81aa1bbc21480b702ae0d1c30286070c1217243f585b90c96042c00d83fe81ab1c2c08282e50aa2031c29881570e921d0c34f834713aa180c304873d100617e432e864b04ea0c242bd8079019a15a423382c3115a08ac07981e30e8e17142e382bd07be1692065c00101461c2c3a7801f009b01644ea86ef0e7a0c043a38a3d0c72182c2e7401b80360132053c4370591028e00f80010e9e028c0ab87490d3e029c377842900b6268c3a3405b816e16dc2dc85c90fd6181c08583ff06960d1c4c9898900360edc122805a814f0b942a880c7048a0bec49286070baa1d1c02587a48147007c000874f01461bbc38a87468147000402cc4cb0a2d007e367800180021b543c8878f003e27ac3ca401f80021e443c786d5014e007c065841d08521bd404d876f06161d644ea818d0e21007e05380010f221b543c780bd003e1c444ea81a10eb217bc18588170ede028c20e842901361bd200fc001014e15243c8878f0daa02f4355878b003e1bd406a876f04de0c2c186830f051a17bc46680d10b1e16c406f841d0daa016409e88d50f11037e05e834901a61134071401f817a10a432b85b7003d035629e800105ca053c04d40a780021e4436a878f0d561e143c580a7019610742148425083e1bd404d876f0a6209bc46e85e70bde200c2fc88cd115a0b0c0c681670e2227543ac89c3053a0334184822501e628542e1878902aa05f2065c0bd031a1c444ea87590fda17bc40b80a2809b0ffc22c80e7010a0dac1c683e1009a166c31540a780021b543c8878f017a1e143c581a10bce17bc2fc865d102e184c1df871113aa1d6413689c3019e0334051841d08521bd404d876f0a620b0c456856901e6128c2ee40a391be1e2204dc53d1129009e2e085a0803f235c3c440018002007c37087cb0f9e055c04d82f306020bec3b280c7004e05e4053871d0146064c39a40a384fa0ad415580c9067200fc0518701016a23d42de80de814709f449b82e10c62187c2dd40278dc21f2c3e7809b06021d9417d80c704fa0c0c18282f30f761e7435b80a70e3a0ad40db82ab01961634303868113e623d445888b9047e1c04256841d08561084083873501aa0b8401380a30189041e4fb81f481ab1eec35b873500d20b8403f811701ee0a9a065c3010eca0bec17986e10f761e7435b89d30a2201fc49f82a6814f047c3e7409b8a4e1eec3ce86b7103a1a243018605087e19743f1880b0ad222c445c849f077218844e986210306065c33f86b5015a1caa00fc0010136007c3ea80a705e60c0417d8767018e032c0bc818d0e3e0ca413e82b50556032405e8339007e035438184ed0866037c0c785b681ab09f417089370c62187c00a40cb86021d9c17d80c704fa0bcc05e81a10bde163446686070196054c4c4887d0e3e020c15a897301bd032e2c686811172108c45883b90bce197418183050a4e1aec3df8589105e190c24f84430acd029e29386bb0f421efc05e80a70e3e03540d089590fda05e42848767020e1cdc12d81510fa6032c1a3834502a6050c03484d30d1a1a3c40585a7116211ac10f40cb8a4e180c302865d031e15a421784cf032e032a083c0d50326068206ac5270bce163432e86070d0215a41a38345116222e4111815302860ee424f8423105d029e35d87a10f7e029c0c681a0814f149c2f3858d0cba181c3408569068e264c4c488b11172050c2d083b9093e108c306401f8002026c4f5815705b2254c063801f05e60c043b5827d014e1c8c24d82b5036e06cc15580c910de16dc2dc87e30c0e06841a5893f01aa05e411f807d147e19b2053c9eb0269026e37186e7020e0bcc180830506061b44053849b056a066404d82fb018d026e0d986910dae1b7413e81b7055624fc06a807d04aa19a403f804f1062026a053c42711721a1c30586910dae1b7436589d9014d041e21388b90d0a192c34086330d0e182c33d865d0a4e1a4436b86dd11fa15a4220810703860d142cc81590446026c2d085950bc615f41264107884e22e433d865d11fa1104342864b0d0e182c34886d70dba1b2c4c98159014d032e3f1818f0516108c4b740a78136062c053400181961b843e58157020e031c29882fb04de06d430186050bf219743f188ad0ad2089c251879d0d6e20543f98183032e02b40c98000820f1f2c0ab856f0e0202d40b482e3020d05a62b78701016a14f40ab8853020f1cd40c9834105221c742c689d50c0e1d94180881c8197032c37187a10d76077408383d905c6131438184ed0efa237429882fb04de179c2f7858d100617e432e88cd0c0e22b4161834301d6) (ReplayFast.packedGroup 6 0x88c17286f108520f542db864708a60f6c26d84e90ebe130c46b81d186021c32053c15709da029c172828f0ab224b400a4017824e05ac2c68607069609b407885e71006230c2f7864b102e0bfc17e801b05e6021c2c58577087a02f42fe88ef0106005c309883d12ce11540f98841083a1274438809b088e130c3204017824e05ac2c68607069602f413688ef01060bfc17e82f3010e0ecc266801710e61f4a043c0530faa055c0298127017a074404382f50ed60aac46e41d180a6255c0e88053061e1dac09380bd04d62564155c5ef119a275439188d50f6d074617980530faa055c187876b024e02f436189d503a215dc2ba84030e46111c26d82ab068225dc29082210e710c3e093816b0b1a181c2f7864b102e23342f3880704da0bfc17e801b00a61f0c36080bd01e20bcc3ea815710de184c4d7834b052a020c2ca85890c4e190c222845703e615d426684dd07c21f641c3838f09010c0e3be82f50ecd0b66261843910e109e62ba855b082a07bc2ac84a503b908fe0f785eb0ab107761d481dc844707bc11f41278446049c179801b0b161d3c17a873d0d4207442bb8575088e136c2ed83e5098601b4350830110e21d1c3858439059109861f483fa83bb00440ee423f8ab21294274422380a61d4a053c447014d07162148108824f0bcc0298087018e15dc2ba84470896138426d87530d421d3c3a385db00fa0a3c26183e505ca0c0437787150e15021e29b85430f01014e00d80530eaa27ac3eb40538606071409385430a7e1504292830305261d2434f874f0e7e176c0ab842705ee0be41d588390a9e1a1c34086850c16165c319864b00a611640ab801b0696021c2d2859502d218fc31380e5088a09e41c683e0824f0c0c09381c593d627540e2871e84430f941308222838b0b643d941278e9e109c0ab86a106060bcc2bb857503a210f4223844b09b6176c093852d1071049e1f282f3060615d426e875100fe13342bb843d0e9e0a4c4f386471016193c2cb860b0c8a201c21381570d3e1d24350801b13e620e42778553047e088428084ad062a0c0427b81270e16122c07281c508f90c0e18182f506090c0e18282ff05fa031c2a182f3060614ac29485770aea136c270830f13d61af4223844b002a01f41d5807f105d0c3e21e86a10e921a7c3a1874f084e279c323880b121a112c2a9807d076a24c2181c3030609005e35d87bf0b12185c0b585ef119a179c403826d017a03c447780e1052a0334187850708c6005c3c3430f890611f41c4837e860b1cf44f587668607031c2a182f305fa0bfc18189eb02d61efc35e87a10d76163434085770aea1384225807d00fe0a42181c74f02ae109c2d488388603095417dc49b09ed04de20c8136857f10bc15f42658952099215fc4bb0aa50a460268a05108210bc25a8552851b202c02687eb0a9e154c48689830a520ed42c1404d8a5601320dbc1b708e109ee13d81e1115908de11b81b708e22784236424d8b021ad40c08288846f108c4c741f9817e0a420fac29d053e06c40d7889083c70634148413591ea02d449c40d580960a3200dc135067e035428e801b057d04d62b0833f026a0894385413583f207d419f81e305b2055c12680c7026a1d3407882be826b04d44a98236849b09340f142d98f9627143a742c98e2a1bba0f1c74703c61ec211bc237054d0afe2b080010e990af60c6849310862082153c5630ddd0a3612288e10f490a2e05a85f281ab158419f822501a909ce4ea8764849b158419f82250a7a093439384c110a509363a78157046f1c2c249804b046d036620280d9083508ee25d84b30c4908de0c4820c8457165431383e2844b03c40004223898e13da106c2450ffd07e60fc80f10ac20cfc000420b89260dbc25a89c683f307d43a687530e9e006c2138157041907d636780f100361b820f8c4b508d90276091809c83c703c400d41dd8012004c1b440b385ca0b8c3764005873a001202dc0b300b5067e28f819e800b01b4002405b86ea016a0eac3d107b906e607881f0836f0d9422e41b5824a175a0d9c0f10e5d02c613980b0833f123c27e419981e207e20cac0f11385063e176855c81470b84051418b81e21aba0c1c0f10d5905ce29e8172807300e406b807c82fb052c05b80e0822f140c08b416b84da25620acc011001208ea09ac9a311920afa099c9df1251041e0a1897e8197151c4d340a384161514008405b80ae065402180210ee10136211854e803f10341f580f48037158419f80010e9e0cfc2b080010d9e032c3a9801f00b6028c385801b0099028e19f85610002007c065875300b61b3c05186ef020e06242a841078ac20cfc00080cb0ea61b3c00f805b0146016437740a3820a02dc21485cf026a028a02dc6cf06021cf402d89d50e15016e17d873f060a0c0c18081570e921a7c09982e505c61bbc39380b70852016c122810701a2038404ec09d02d104ce0c482fb0e7e14f4429872681970cfc2b080010d9e149c4078561067e0004180873d060a0c0c09987490d9e007c15a80cb0e1504ce099833f0ac200040ac41338ac20cfc00082fb0e7e0c0439e827d05e60aa400f86cf02d61c2c0dc87510346055c22d84270a4e22e441c87470cf61594246813282d70c0418283030e92032e0ab842711721a1c340860b0b2e18cc4c489f300a6071c0b480e4803f))))) (q (q (q (ReplayFast.packedGroup 6 0x26c04285e70bde163440188cd0c0e0d0c12480710f621f3450981f4813714dc17982f5018e0b9404d81ef0ab210dc49685ba806700cc00a8764806700cc00a87348067020c01980ad802a1f3a019c0d500650216136882a8067055c1a38603100600cc30287e3002a1eec3ce874d03161fc405680cf03020924120808481ab00543dd86b70f3a1d3406a80ad82ae27cc30287e310161fc43f689f70302064405685810b0e276c295823b0fce10ac40640d585fe0bf412489f510320352012c4b70326009206ac7f103020212059c52d0bea200c2d6880b0c06209a042c7f1032221d2041c0150f9502061a38805031501a60cb89fe804f112406e401f884a107c1fb81b6802b006c00f80270036007c00a876d0eaa05ac2c68607103a1f5a029c07d065e286200fc053003e010e24a8127014e13742918401054a15e200fc0530526010c05b814b002a27540348429003e0d0c302860707aa16e43a389a30e15007e21480b7003e1fac1ea83ff06e21d1a00fc0b7029616dc0be80e70106007c3a387170f5a071c12181a1013a17bc2e581c4803f16dc32f8429016e052c4d187190e161c84078845b0b26129c00f406984b21d3a029c0690036046c029858b00e3125405384dd129a02040e9838b090a05dc28a846503b9014e038805280d3010c0a58069010a1c843da8751054620da042c015010a1d7c3a381330e2d021604287730e1501a602180b70296005403480f101661ecc3cc87ad0f6a1d7c214826d07aa23bc00c86050bea0d0c04181f4816702dc04287d30ed2164c043c83302d5021607880b702960054042842907aa181432f8343010e1d8422d8593091a007e10f801f0c71021e0b585ef102e28f2042c0f10f421efc042876680d3070c02180b70296005434f87490e8e1d4439e874f0a3e10a422d8593091a18bc31c8635100e182c2cb85cd0fea0d0c0be80e70216186c10f80cf009207f4034407181b61daa029c73d0e9e014c3a9404381aa021c02180710e0613b400a8293017a006c2c589d50dd60cec3768853098a02cc2ab86f3083a237413783d511f2179c2db850307d217e4156886e80e3021c00d858b0086045c06a80c711ba17bc40b88cd0bce17e41378293017a152400a8107118a17f420e88f911d60fa4161816110de03843df83d90e6e050c0a98070822f0b94196827d04f1041e00d858b0ab6026c17680c711ba17bc40b88cd0bce17e41378293017a00544ea825902ae21bc30981610586140c31183f10676143a038c26f00e20b0416181df0b4a171431d8271025223e2038c5330a6a045a021c0d501e2005403886f70dfa1bc4136816b0bce200c0c186fb0346029c3818705008626ba038c0d5010e051c19f801b0b1610dc21c8071050a136c25e810680e310dc21c841d017a0b942ac823f097a05ac0388009002217bc300881711bd051e043801b0b160cfc07cc09b10e20b6425e828507160fbc223841b09c215dc07c833681b309b4137875681ab03643a78157010e0a9c4ea870b002a03543a340d9810e1bbc16c801b0b160cfc02c82e501b210dc2aa828509b6041e4ca857502761fa419b822f14a5036600d858b10e212f42ed838b09ba00f41f7844701b1021e043875301b61dac4ea81c881b71f5400a826d032a036c4d74087810e051c4f580bd13aa1c7c08386050fc6078a083c14713d6275438f89eb0d761efc3d080bd002a26241a383450286090c08389470b1a1a041484147802a1d3c0ab880f068e14942968609018e192c19685a913cd049e24a8468810f021c08dc015060a014c3a7816b0bce200c0c181a3014f125426e8489090e10044a74087802a0c1402987b30e9e12ac3e987a10f7e1aec05e826d032a05ac06780cd0bce17bc40185ab102e010c0c188ef035e06c40a9878706e60ffc217822b072e11e41c8408582d609b42f388ef1006010e024804303e9020624a84dd144e278a029c01500a60f2c1e7849680a7005400d8157084e203c1a3850509f214ac30186050c12200c146864b053e18fc4f380cf0889005e13788f8802b005400d8017004f1d544ea8296803f02dc2cb80e7016e052c2cb85cd02fa042408580810139005e00d80150eda014c3ee82f50eaa09b405e87d702ae0bfc17e816b135e17bc2f685cb102e1fd400b84ad098a1ee44e7873a802f1e0c2c587c70d8a15642ab82e5083a1c1c47c81090216007c0408026802b0bcc043801702ae0ecc00d858b0aee111c27684db05b2005200bc127014e031c46e85ef0c96233413782f905ee005c149801b05e6021c2c58577087a046c4d7886f010a10742ad887105e60ecc25284ad018e09bc223814700120044009887313aa19340f4861c828f051c1b340858c22114c1e5808502d1051e19f81f705b20bba08dc0c711ba17bc46680bd01ce27540a3871e814f0bcc0938087002e029c00d858b0aee112c223827d04f20b8c17283b3017a21cc4ea84e109b607742618557083a0f542db886f0192046c13281bf0db2003c2ff40a780360bcc043858b024e005c053827d04f20b8c39b89d50e3e1ecc0c28836802f049c043801b05e6162c2bb83b3017a005c06382f511ba17bc223844b119a0c0c0ab86a509c2136c03e82850ebe0f9426188d503a1005e093808700360bcc2c58577087a0ecc05e80a7002e1a94223844b0ece) (ReplayFast.packedGroup 6 0x8ee1068840847308343124233841a1622118c20d0b4108be106858e845b0834485416f82de063a115c84502d1089e38089590d91000e001840f03bf017c03941d183be0d5c1ae832103a1089636680150e59088e273838a841b08343a4421f841a22aa052c48f0149042e1e6810a82d312440b4411d863a047210bc2b3129502d605a80e903b9083610687190dba1eb44e287ba841b126c29186dd03860adc3c5801b004e1f1a101c81f0ffa067a0d8c185041906860d881a08397080c0e5421188b60634248820986e217a20cdc74f0dc61f2c0cd8258840b126c4af419b8336208c3c841fd943604c200ec26f0a5a03c4433805b069a19ec40185f90cba007208ec0e9023a077405a419b83361b8a0fac1810ae907ce0e581d1040a03dc09341c784ea0c1c0bd419b80361f5c0ccc1c3004d04ee0c08572812715d42b984f1012604ec0a4822f038e0cda096c07305a5031615b819a811f0c5c50e8357045a04b4047806a814b06b422d826d01e202f40cc885b13f2248406785e70bda0dfc40385910c2e087c10c80470b11001e003800f0189000e00180a4821b000c0864155800605520a1c003028504c6001813082a7000c0a94129800604a2093c003024d0216001808480a3000c02840538006014a0f7c0030601079600184fa83c7000c11c41df80060f5a09cc00302710776001823083af000c12a41d580061afa0e8c00307a5073e00183a48397000c12841c780060cca0a4c003065d044600183c8816b000c1e0407d80060eba03ac003074501ce001831a80d7000c03e400580060b841dd83c300c603dc08883d30736086c3f081e7059a0b2c002807c806300c42d74037816a26ea006c0150ce1002e27083250af1000e01b800d0006002c334800d0016000c035807500e6213430e8661138a180206ac0d50291025e04b8148814f029c0a44043808605220bac47702e907064a68148837f11dc25341b988ee13620dbc47706c106c616a8148835f11dc11941ab867a05220d0c9e30291066e4de8148832f20240a4419593d205220c8c92b0291063e23b81be831711dc0e0418189ba052201ec477007904de24a814880770c7409b4037801a000c00580370076198c00d86c680770034001800b038600dc33180270d2500de24d803b006e0adc425417d884609820b4c04b128504de2a18574823b150c2ba8577023a241c16882cf050604da08ec00f050204dc16940a5823a0294093416785d208220b2c8b30fd905762138866822701a431040a58186043405280f7022603141e98029058e0d62086c10d00a1055615982988293052439087b50ea21b944e287cc82870b740aa815d04620c6c0a1415586ae05541ae4161898629020aac267063505260a488230f2504c61e4813082a708c402881e7021e085a0a8c26f058905260a487cc8297012c1454149802a1b920a3c4d50cd610fc22081d5073210ac22c81550b11028640188cf0b1e160407680a08287095c1aa412987a601f402f899f04b9049e17080510231046e0a6828a821710c40d68168809b27dc15f804d0c41017602e846e81d714c416188ad01d603b44364097892a1374271405d896e0172027c2e910a50076027801d061615ec03c88ad0ad2025c0b281e4820f091407c8015013217b43fa85910bce201c0c9826f01e2116c24781e908e2265c4bd81cb076a06ac1bd860f0bc217ec26b837f08f503e602582bc81cb0b5c1c08509039d037e22d8371092608f445e40018002037a06ac4dd146100060008788809301240aa80e48003041c15a87590daa1d043c7879101aa02f4085800102d617bc40b88df147a107407c86f48217041c3c8878f0f2a109c3a086d5017a0ad43ac8087810e237a083c80101bf1e243c787110e82271436a401f8926018432987eb01be0524057801e81cf02ec3d340dd90ca17b43fa85910926063422d89f9117a0e1423840db8b1a140c47f40d5844a1e5a05cc529095e152a054c4b702a10266137882a810b07ac128821680a30b8411881e700a1000607888e90a6e0002041c01b01031f4400a86e8809f0c3416082270ad100ce13686a8804f005438e80270066005429b804f067e214c262849b13aa0b8c438887900e30eec21d83e70fd21052027c2ed031e09a42ac4027813200543b280850f9e1c743ce86b70f7600cc0418027018e0bd43bf8070804f00543bf80150eca00540558083141e1c0417081250a86126c12d80b9010206e406481a3015219c4001819b00c618c40eb824f0422013c34b832f109a0fbc20a802681730b84092854305e6288c4d38575088e112c33884db09c221341108008810b021404cc01501a9021600a87cf002a020c3b287ed0b1a1a04303879d0d6e1eec3e5815713e60d1c17982f513ea031c03f85430aee15d422584e11099020e00a874c80e309bc29683470c0618142fc87e310160b0416188150fe6219c2a681670942026420480b90cfd00ce00a80d50065016e4338819102900ce0198083002a036c39a80150eca00540a585370f761e743d8874d00e203c413680b50f9a02140c9845b091a179c2f7805b11de17a44018807119a01241c281f501c20a5414340db802a1c0206ac9d50e39020e00a871d13aa020a04dc6210a56276a041c0150e6a00543b28015006614dc3dd879d0e9a03c4136808302ae)) (q (ReplayFast.packedGroup 6 0x1d742ed4007816a286c0ee813100da017c094800f000e040a072c25f00a9032e0cd874701531d4c29b869f01521c2c025874d002a1d0402780550312007c30c839306fa025c05cca3b0cb2205c51e86ef05d60162054c82303321d0204fc09f07d9028e13b823c8137149c2138189015101d638580190e2a015403a86ee812b065c0c084f100fa024a042c531058609ec05c407f83d21c5a039c50707d607c411b406b885e258a02bc32d02e9015602a82250e69015639388230e121b3439889c50e6900ae02b805504ea00aa032c19310c1018e1b8886080a317bc2f688170fea117a015c27b01d500a612a8249048208ba011c0e5095e1f8c329880b051228041bb809a8033062423788db02d100160928005073e0e9c051862d00c60b6c25f8084800b0b6c00281f300320434011802b0a8e03f4093805f00c607540964023824a019408c80fb01ee18b4014839b0046086c0f383bd012a01aa00cc00505b606d4028812b03ba043c07e81e703c600aa002c2db000a014406583c30056104c208801903ca077c08a401981960f0c015800500a21f4420e80ab0eaa1ba435c876d04da03c416d87a9003228d4207872505e601cc0c6807f0cae17d411f40cb85b603b412e807304be032a076c00500a21f4420e82db02f203b4039831700be1db408a80ab0eaa216c2f7881711c5001607e8005005503b616d81cb02a60d62002c12501f6001431640cb824a234410d821300c607ac31680cb0055020604088e90ab20bac0418796810312f407688e90102223c3cb40ed886e0ac2026c24d0099002e00587cf11d203b2005c7d100161dec2a180ed8e9a1d943e88203028204ca005c7d10a5a1d34137818d0d6e1e74005878f041e1fcc25a84af0bce16342fc86070d0203b412582430336219c0908421047503b63a686e101f21ec205cc0ed01de095a04cc2f9136900961ae821b04260224097820c80071d3401282b3056e1b843b2871d000606b404c85ed0b221ec402584910431026601282b70e3a0acc3b2881f0e99000e0cd800b0fa2000c3a6802505661d9413682b70e3a02643e780b904021cd205cc30b0a6209b435b879d03ee007421684210856207c2f3858d100617e4340857b049e1f9204cc13701321cd412f804f098a234c29c853b09ee0eec2dd409980061ec43a68025056e1c740c282b30eca002c3e8830b04da1b843ce804b0132124c2f385ed100617e42c887f5115a1e9412381fb045a0dd423a4003804a0adc38e86e10e9a1dec0cd80030f9e14f4027856f08fe1c040a6814b0f61000e0cd800b0fa21dec3a6802505661d9413682b70e3a1b840c68201026a1cd4380825f05ce000c207815300a203f411a40038ef61d3401282b30eca09b40cd800b0fa2080439a81ab0dc20adc38e818d026a1c041738527026e03c435b879d05e601cc1a8805f0442000c2dd841d082e045405588650bce17bc2c688030cba192c340818311fa15a405c81a9028d009601281c081d30abc13f818e804b009417986e10e9a002c3e880e90e3a04f43b2830b06221dec0a18701141e055439a825f03fd0556136879d00f6179c2f688030b2205ec3d8413d804a03a438e82f30e9a04f438081430ef609bc047873503d212dc3e782eb06aa0d5c0ad807c827b0094074871d02e21ec2074c2f30e9a002c3e8826309360d541ad813d04e61b84136830b0ef60b7416f87010f9e283c477803f03b6066c0bc8134804b0094411871c811f0b9c0aa40258dc21d3400587d1067e1ec4012818d03721d94047877b0a6203a40b88700837308ac49440e984de012c078818d01d21d940e88735118e07a42f385ed0bf2164416081fb0f4900963a681710e02050c17582e70ef61f3c39a88c70bda1fd401241718dc2012c3a6819b031a046a074c1ad04ea05a4422829c80171d34411871d02e20c8c3b281c702e20444133800b0f6205dc411852301d2025c1c58401132a16ea0b8c00b0372150429f85bb02e215e40bb844b00f905c60b882b30eca208c38e81c7899a080c0c041b982e20acc3b288230e3a07d42ba84cd040505c6005852281d30acc3b282b70e3a1b843a6804b092206b410c89dd0ba5002e29086e1033604dc24d871d0f6205c439a800b01d2012c0c4845b0916071c3b281b9035a22f42e88803100e11f434184cd04ea00ec3bd41c78016066c09b849b0e3a1ec40b8873501d204c41338189129604f40ee874d0273052c38040e98f3a14942a185370ef61f3c237805d0ca2196c21688030bf2176438081c703ba1d9409c894a801705c439a87b109361c7409b879d09c2002c1928a1b01d20ecc289877b0f9e11bc20186510cb6261c37088030bf217640e3876482e31ec424d871d026e097c0b882e704c21d34037807702be085a0b8c25f06ba0d5418e8111064a0244044892302e2088c11a426180ea1c043a6818d042e04f40a586e0842f085c1ad876505e604ca12cc52d103508d626384bf0b75083611a806a811f1e3c15983c7011e221204dc20d0135044e1068112838f08340e340a5841a02920a3c20d028d028610680a0809b083402640eb841a03aa00fc20d003d08de106823684af08343f3409d841a027212ac20d0b7d0876106821c84a308344c6424f841a0caa0bdc20d02f5061e1068186848b08344bc423f841a16d211ec20d0625) (q (ReplayFast.packedGroup 6 0x4c003800d000200c4028821100490146009800d000200c429b849b00a2018c04d807910e201dc0384051832612341b8845b0bd100a61268028807702b437340318db600543d8401990021b2a009c0190a6e004c19f8561000e00c40cd80110f6d00c60cd80070032150c06385410a7e208c29b80130e2e05643db83ab0db6000c21387990d6203c405e89b307aa09641f485f50b6e233c18480d1095e08ea00cc01904ce07f200cc013104a070c01880190302004c01d81b70ebd00c60e18013056600ec3af40198aea0c9c03e88630026006438b82b7093600c40e040198026218c2ba832700fa1d7c0e1803a8027001c41180130566000c037801300060dc4411803b069e01f40728353089602bc2bc80c70302116c0df8075017a0172009c8230382000c22d81bf011214dc00c806f0026014403a40898382000c4118a1b0262099c01d81b700df293c386403b80de1b6c03786cb000e000c249837100ea060409b8191007200ec1c584ad063e031c4fe80650fee231a037c007000602f404489c5011e116c2468051039214dc027819300dd023e0c08137032200e401d838b0b3e031c0cd8065097a22ec3914089800602f438b8865006a179c04b8181014e200c0d181830802262a01ac0bd13f200d40c680a480a302f413689c506e21a6438980b10fda21842f78051102e12bc25a817d022501d636589350db6037451d80bf0cb61b242f880b50669004e003800300261b2c3738537038201b436d86c9017e0372009c007000602f40e485370382013c0c9801300df28ec3fb885a8073060409b817680271b6c35880a50e2d004600085490022004c047801992be04dc19182b30072261c15780190a2626aa01cc95f0566035c03e894b140e01d427084e700720774044806e80eb100c103406f86460acc0db85130a860aa403781af02de01d200cc3230031023e39282b303821ee4374818d0566012c08d8707011e050c25b820f0f05004e000820500230004411800114aa000a004c013001100363ac8765002a1b42004c01100120034334405f8a7202a202ac05f00a900160028054811f023c02a40af83ee0472054c16700a9013e02780548147161402a409b90a60152046c1f701fd0216469805480f321e402a407785da015203ac21500a901ce0fb819c80df07dc1784065897e0152031c4c500a9018612d8054808b0b8402a40338a762912015c52700650086370819b00c61b24214806100aa14f4369801b0da209d429b86e9061622041d586910dae208c36581890db60dc4512859d07fe12c431786390bf200ac04280450041018e0b0888080c314f4440853900bf1324174825f029e234a00dc05f00360acc4aa401b80be1b5400d80430dd1017e4ea805f0daa257c24580650db6116c030853d11021b4c2618a410d921b3c13786e1141e018a030c05f0daa1b6c4ea806503361b840308659102e01b436486370d9d01b6175866680bf1b3c4ea893500be006c47486e9022e1b2437081f90bda01cc36d405f93aa24d4365848f08b61b4c41085ed0fea017a032c9350d9d01861ca895e80bf113c238405d84de019202cc89307ea137a024c083000100c627a817707ce0764037808d1116062a012c0270d95007e06980310b66118c0d3861512f9003e3a1869f000e1d5400d87410e8e003c09b80c512be1c2c39e86cf00961d340cd87150dde009406780cd0092016400f81891342017202cc3710a3a124c2fa861900f2233c1c98a3702150126003875500361d0400780c50e161d343a386cf03361c5437787430d3e031c16e80590ea6149c0c34025800e1d5400d8741001e0314385874d0e8e1b3c0cd87150dde04dc4af873d0e861a7c01280c700920b742fa805d80b20172012c04b0af61eac2fa85f7017602bc00f85a302fe04041c9400f8336017c29086cf00be126c3858747000e1d5400d87410d3e1d34012865f0b6e01b402a8061099a067c39e808f001d01ce3fa8a3a80db1b3c02f849b0e161d1c003875500361d0404d818901721d4a030c747091a1d341b8805f09361c2c367804b0d3e001c3aa801b0e82009430c839707b6097c27984ad098a186c3a986550a4e1392012c7eb0ca6007c51e861b02f2062425680551342097c012835480bf1b3c0cd80070eaa006c3a0895f0e7a116c3a3848d0a361d0c34f88230e9a1c2c38a804b0dde037c0c480551342097c02c8753084e017c036880707b6247441d4049800e1d5400d87410092208c385404983361d1c06380070eaa1d0c34f80490b6e007c0c480550b0a01763a9842700b90126025851d0092038c0a280bb015e094414d80a30541017624983710fd6194c030805c80db012c249837112e20e5c30c87eb0ca60184039405f89260dc4317865101ce017603983f8803303a44c3400f91ca1bba003c747000e1b3c054819a800f1d3436780190e8e001c00787410382066c2918801084e1c2c036835b06aa017c03780771436057c292810500ba2682036c07d09d606ea02fc70b06b6077416440198d9e1d34007874106461cf40888267064a001c3a381c10336200403a4007800e1d04007c74d002a1b3a003c8230e16066c3a385210386001c0c081a108020e2c4ca85790bb60d3c0bb40078d9e012c06582b30e7a006402a825f0e9a037c38a81790dde2684003853f0a82) (ReplayFast.packedGroup 5 0x122c38b83711476017432c80c7102e050c51e86ea801b0064005c0090002002c373802100da070402786c903121b6c3708a3b0cb2205c31b800e8017070c0058009000200343db81c1002a1bec0a182eb0066031c007826f00fe12b452085590a72056200ac1c10a3600240008003001e02dc214814d091e1e640c68035002626fc32b89c106f2197c2db85ef0c2200dc2e5801f02460712009c0a3009e017c29d805502b10036007800900022714001400b8012000400386e90fba200447480810e4a013c38387b90096062408d800e8013020c003c19b002600042b0801b006200ec0138009000e1b843a686b70f3a1c740ab804b092206c4006814b0e0200540638543008a082c005802300ae16dc1294015804a1fca006c0070e9a00240c6871c800f004c000801b0076002400a86cb0dae1a440cd8031043e001a004c027007a004c000819b003600ec0188199000e1a4436b86e1084e184402189950052150c2bb82f30662052419681d7001a05940558a0f01821b24004803905f5002613680f107ca0244045800901fa07b408a80c9008a0a7c2fa87e310160132014c007002600040cc86e1003600c40cd803b084e184436b8691004e031c296826f02ba016c33d86870d0a03042fc860b0be2192c04c87f30052018401c82fb07b6116410e806904a900a604c80288087004c0008199003600ec0cd86e1084e10f4225804303ae031c0ae86850c9611441ed805105f5010e02184db00a2150c0098001088e112c004805307ca07ba028c01b002600040cc86e1004e066c01d80390061010e2a180130002006c01d819b03321b84018849b004e024c01cc4ad1335009e00980010336006c01d8181026e009c2a18093032e04ec256843d007206640eb86e109ea109c1ed893d0aa500e60138543027603542008194804f004c0e080430572031c0098043001a09d400082f5014e068c0c0838b038204dc00d803b03321b3c0e98183007213c4059806500110096296826f01e2179c2c685f90c0e1a0404c885913b2219c3f2822f046610ac210823908c21284332809f0589006e009800100a2031c00d853705ca15bc00a80588037018c009845b000200c42468051018e028c0cd80270026018c000803100a2031c051819b1002001c0c9802500361b8438081570295006e00a821100361b42013c007032601bc013801b0dc20824368406f83860ae400d8157002a04e2028c537002600042b0805113aa006c00a803100c61c7402580150e9a063408389d70399014603180130002003417a82bb000e01443708133004d018e29b8013000204dc04a813b097a130c223800880a3)))) (q (q (ReplayFast.packedGroup 4 0xacc0078003001a00444f58003000e0004159800f001a0044009c2b70391004637486d100561b9a006c00f141e000c0cd842900120034010804f00f617bc40b88df0db500360078a0f000600340cd814d0006000408280c3001e283c2148009056e0aec05182df037a05cc039819300f60f0c32b811b0c2217bc21d85b7005e00fc02085cb102e101c04680e106da04242fe81cf024603d40b1857e801b066c0a684290012000400780f10566031c06c88dd002e20d41ea85e70bde140c283802f0096010402385b70b960384084813f001a004c2fc819303c20b040b681a504520272006c36301421a6a004c0030002003c15b86cb03361c5c159870d04da03c405e800d0e4600442f785ed0be2205c3fa88df0c6e0ff420e86eb0a06141c04282eb0326157c25680088023000415b86cb001e02f415987ed0e19003600082b70d96003c4f5819a8017001c0244009823e1432000c19b001a002400080030dae1a4400580110a4e005441181870d9500360cd800d001500460cd80070012000437480150016000c213800f002202f404340158016066c36d800d8012000400789eb0005002e0cd80090002000c005800d10021c8a006c00d0016003c0048001002a028c027805f104614ec02a859e802b02f40e0845b001200040c985231002) (ReplayFast.packedGroup 3 0x1a4436b801b0dce109c00e81850699006e010806c8033031c00b819b00020acc00780090006003400a801101e202f40b585e70bde200c2fc88cd102e2604467830901a2184c2fe8231046617041228019061615ec16180cd01e500660cd80bd02d617bc40b861301e2179c40183090b1a1a042fc800701021f7421389b3141209c4035815109421d1200bc0070002066c159800f0012000c0068011002a1c1c298830b0d9202f434a80f1044e06cc2f385ef019a033c40185f9119a205c46782c301a2184c07985c10461005619f86d1005a1bc416e82eb018e019c3b54011867e09b406c8917005900360cd80070002)) (q (ReplayFast.packedGroup 2 0x3c00c89c500110016001819b0032000400780bd0566002400680150022109c002891301b623e2002c19b000600640078017000e00240028527031a0c6200cc19b000e1ba400d86e70006109c00082b3001e003400882b7126a0d3200bc00703360004159800f0012000c00680150022031c00b80190dd2) (q (ReplayFast.packedGroup 1 0x271437d4001801e000c0cd801913d600040078019002e00140b98012800b12b400280190002003c15b81c9000e005c16e84c3097a00cc0ac40078006) (ReplayFast.packedGroup 0 0x58009001e000c00680010d92))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1723561 : (runProg 6 (evenMask 217) (s1723561,get4 s1723561 0) p1723561).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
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
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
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
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h50 h56 h58 h64 h90 h107 h108 h120 h122 h123 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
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
  have u44 := (R u108 Z2223 108)
  have u106 := (R u124 (R u108 (R u107 Z2252 107) 108) 124)
  have u112 := (R u124 (R u108 (R u107 Z2255 107) 108) 124)
  have u100 := (R u124 (R u108 (R u107 Z2257 107) 108) 124)
  have u76 := (R u124 (R u108 (R u107 Z2259 107) 108) 124)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1723561 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1102 u30 30),(R u108 (R u107 Z2201 107) 108),Z3613⟩,⟨(R u7 Z335 7),(R u121 Z1279 121),Z2619,Z3876⟩,⟨(R Z647 u69 69),Z1560,(R u57 Z2923 57),(R Z3971 u106 106)⟩,⟨Z869,(R Z1791 u43 43),Z3322,Z4063⟩⟩,⟨⟨Z61,(R u7 Z1137 7),Z2332,Z3665⟩,⟨Z410,(R Z1365 u28 28),(R u37 Z2710 37),(R Z3904 u90 90)⟩,⟨(R u7 Z707 7),Z1585,(R u124 (R u108 Z3098 108) 124),Z3994⟩,⟨(R (R Z916 u90 90) u114 114),(R u101 Z1895 101),Z3384,(R Z4089 u112 112)⟩⟩,⟨⟨Z155,Z1184,Z2392,Z3756⟩,⟨Z460,(R Z1469 u30 30),Z2788,Z3935⟩,⟨Z762,Z1614,(R u121 Z3143 121),(R Z4019 u90 90)⟩,⟨Z969,(R u101 Z1937 101),Z3443,Z4123⟩⟩,⟨⟨Z288,(R u120 Z1224 120),(R u57 Z2499 57),Z3789⟩,⟨(R (R Z569 u28 28) u44 44),Z1534,(R u120 Z2841 120),(R (R Z3951 u76 76) u106 106)⟩,⟨(R (R Z809 u76 76) u112 112),(R u37 (R u1 Z1672 1) 37),Z3211,Z4039⟩,⟨Z1028,(R Z2034 u56 56),Z3534,Z1028⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1107,(R u37 Z2285 37),Z3618⟩,⟨(R u71 Z362 71),(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z2645 u123 123),Z3880⟩,⟨(R Z675 u30 30),Z1565,(R u57 Z2927 57),Z3980⟩,⟨(R u50 Z877 50),Z1828,Z3328,(R Z4067 u100 100)⟩⟩,⟨⟨(R u65 Z69 65),(R u7 Z1146 7),Z2342,Z3690⟩,⟨Z436,(R Z1389 u123 123),(R u101 Z2742 101),Z3908⟩,⟨(R u7 Z725 7),Z1590,(R u57 Z3110 57),Z4000⟩,⟨Z922,(R u101 (R Z1904 u69 69) 101),Z3390,Z4101⟩⟩,⟨⟨Z159,Z1196,Z2424,Z3760⟩,⟨Z493,Z1489,Z2799,(R Z3939 u76 76)⟩,⟨Z769,(R (R Z1631 u28 28) u64 64),Z3158,(R Z4023 u90 90)⟩,⟨(R Z991 u28 28),Z1957,Z3452,Z4131⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1229,(R u121 Z2532 121),Z3823⟩,⟨Z599,Z1541,(R u120 Z2889 120),(R Z3959 u76 76)⟩,⟨(R u1 Z823 1),(R u101 (R u65 Z1703 65) 101),(R Z3233 u64 64),Z4045⟩,⟨Z1054,(R u57 Z2070 57),Z3564,Z1054⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1123,(R u101 Z2304 101),Z3642⟩,⟨(R u71 Z369 71),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2657,(R Z3895 u76 76)⟩,⟨Z682,Z1571,(R u121 Z2940 121),Z3984⟩,⟨Z881,(R Z1840 u44 44),Z3335,(R Z4072 u112 112)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u71 Z1165 71),Z2347,Z3708⟩,⟨Z450,(R Z1393 u123 123),(R u50 Z2760 50),(R Z3915 u100 100)⟩,⟨(R u71 Z740 71),Z1595,(R u57 Z3118 57),(R Z4005 u100 100)⟩,⟨Z935,(R u37 Z1908 37),Z3425,(R (R Z4105 u100 100) u106 106)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z1210,(R (R Z2456 u44 44) u64 64),Z3775⟩,⟨(R Z515 u43 43),Z1495,Z2821,(R Z3943 u76 76)⟩,⟨Z774,Z1638,(R (R Z3183 u30 30) u58 58),(R Z4029 u90 90)⟩,⟨(R Z996 u28 28),(R u37 (R u7 Z1974 7) 37),Z3508,(R Z4139 u106 106)⟩⟩,⟨⟨(R u71 Z322 71),(R u57 Z1244 57),(R (R u50 Z2565 50) u58 58),Z3841⟩,⟨Z611,(R Z1551 u90 90),(R (R u120 Z2907 120) u128 128),Z3963⟩,⟨(R u65 Z843 65),(R u50 Z1726 50),Z3237,Z4051⟩,⟨(R Z1072 u69 69),(R u121 (R u107 Z2106 107) 121),Z3570,(R Z1072 u69 69)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1127,(R u101 Z2317 101),Z3653⟩,⟨(R u1 Z392 1),Z1361,(R u124 Z2682 124),Z3899⟩,⟨Z702,Z1581,(R (R (R u121 Z2945 121) u122 122) u123 123),Z3988⟩,⟨Z891,(R u37 (R Z1888 u5 5) 37),Z3341,(R Z4079 u100 100)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1172 71),Z2375,Z3715⟩,⟨Z454,(R (R Z1441 u76 76) u90 90),(R u50 Z2772 50),(R Z3922 u106 106)⟩,⟨(R u71 Z749 71),Z1603,(R u121 Z3136 121),Z4015⟩,⟨Z952,(R u37 Z1913 37),Z3434,(R Z4113 u100 100)⟩⟩,⟨⟨Z267,Z1220,(R (R Z2461 u44 44) u64 64),Z3782⟩,⟨(R Z540 u76 76),Z1499,(R u120 Z2833 120),(R Z3947 u76 76)⟩,⟨Z778,(R Z1656 u128 128),(R (R Z3206 u122 122) u128 128),Z4035⟩,⟨Z1021,(R u101 (R u71 Z2000 71) 101),Z3515,Z4160⟩⟩,⟨⟨(R u71 Z331 71),(R u57 Z1251 57),Z2604,Z3868⟩,⟨Z629,Z1556,(R u57 Z2919 57),Z3967⟩,⟨Z864,(R u50 Z1732 50),(R (R Z3262 u123 123) u128 128),Z4055⟩,⟨Z1079,(R (R Z2138 u44 44) u58 58),Z3589,Z1079⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1103,(R u108 (R u107 Z2203 107) 108),Z3614⟩,⟨(R u7 Z340 7),(R u121 Z1280 121),Z2620,Z3877⟩,⟨(R Z651 u69 69),Z1562,(R u57 Z2924 57),(R Z3973 u112 112)⟩,⟨(R u50 Z873 50),(R Z1814 u100 100),Z3324,Z4064⟩⟩,⟨⟨(R u65 Z63 65),(R u7 Z1139 7),Z2335,Z3666⟩,⟨(R u65 Z415 65),(R Z1366 u28 28),(R u37 Z2716 37),Z3905⟩,⟨(R u7 Z716 7),Z1586,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),Z3997⟩,⟨Z917,(R u101 Z1896 101),Z3385,(R Z4090 u112 112)⟩⟩,⟨⟨Z156,Z1187,(R Z2404 u43 43),Z3757⟩,⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z1470 u30 30),(R u120 Z2793 120),Z3936⟩,⟨Z764,(R (R Z1627 u28 28) u30 30),(R u121 Z3144 121),(R Z4020 u90 90)⟩,⟨Z970,(R u101 Z1939 101),Z3445,Z4128⟩⟩,⟨⟨Z290,(R u120 Z1226 120),(R u57 Z2503 57),Z3818⟩,⟨(R (R Z570 u28 28) u44 44),Z1535,Z2850,(R (R Z3953 u76 76) u112 112)⟩,⟨Z811,(R u37 (R u1 Z1677 1) 37),Z3230,Z4040⟩,⟨Z1032,(R Z2035 u56 56),Z3545,Z1032⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1109,(R u37 Z2291 37),Z3619⟩,⟨(R u71 Z364 71),(R (R (R Z1311 u28 28) u30 30) u58 58),Z2647,Z3881⟩,⟨(R Z678 u30 30),Z1566,(R u57 Z2928 57),(R Z3981 u90 90)⟩,⟨Z878,Z1830,Z3331,Z4068⟩⟩,⟨⟨(R u65 Z71 65),(R u7 Z1148 7),Z2343,Z3696⟩,⟨Z440,(R Z1390 u123 123),Z2748,Z3909⟩,⟨(R u71 Z733 71),Z1591,(R u57 Z3111 57),Z4001⟩,⟨Z924,Z1905,Z3401,Z4102⟩⟩,⟨⟨Z161,Z1199,(R u107 Z2427 107),Z3762⟩,⟨Z494,Z1490,(R Z2804 u114 114),(R Z3940 u76 76)⟩,⟨Z770,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z3179 u58 58) u64 64),(R Z4024 u90 90)⟩,⟨(R Z992 u28 28),(R u37 (R u7 Z1962 7) 37),Z3456,(R (R Z4133 u106 106) u112 112)⟩⟩,⟨⟨(R u71 Z319 71),Z1235,(R u50 Z2554 50),Z3825⟩,⟨Z602,Z1542,(R u120 Z2892 120),Z3960⟩,⟨(R u1 Z827 1),(R u101 (R u65 Z1704 65) 101),(R Z3234 u64 64),Z4048⟩,⟨Z1058,(R u57 Z2074 57),Z3566,Z1058⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1124,(R u101 Z2307 101),Z3645⟩,⟨(R u71 Z370 71),Z1341,(R u50 Z2663 50),(R Z3896 u76 76)⟩,⟨Z683,Z1572,(R u121 Z2941 121),Z3985⟩,⟨(R u50 Z882 50),(R Z1842 u44 44),Z3337,Z4074⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u71 Z1167 71),Z2348,Z3710⟩,⟨Z451,(R u124 Z1427 124),Z2762,(R Z3916 u100 100)⟩,⟨(R u71 Z742 71),Z1597,(R u57 Z3123 57),Z4007⟩,⟨Z945,(R u37 Z1910 37),Z3427,(R (R Z4107 u100 100) u112 112)⟩⟩,⟨⟨Z247,(R u120 Z1212 120),(R Z2457 u44 44),Z3776⟩,⟨(R Z519 u43 43),Z1496,Z2824,(R Z3944 u76 76)⟩,⟨Z775,Z1643,(R (R (R Z3184 u30 30) u58 58) u64 64),(R Z4032 u90 90)⟩,⟨Z1001,(R u101 (R u71 Z1988 71) 101),Z3509,(R Z4148 u112 112)⟩⟩,⟨⟨(R u71 Z327 71),(R u57 Z1245 57),(R (R u50 Z2566 50) u58 58),Z3854⟩,⟨(R Z621 u5 5),Z1553,(R (R u120 Z2909 120) u128 128),Z3964⟩,⟨(R u65 Z847 65),Z1727,(R (R Z3258 u123 123) u128 128),Z4052⟩,⟨(R Z1073 u69 69),Z2122,Z3572,(R Z1073 u69 69)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1128,Z2325,Z3656⟩,⟨(R u1 Z395 1),(R Z1362 u28 28),(R u124 (R u120 Z2691 120) 124),Z3900⟩,⟨Z703,Z1582,(R u57 Z3010 57),Z3989⟩,⟨Z902,(R u101 Z1889 101),Z3359,(R Z4080 u100 100)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z1174 71),(R (R Z2377 u106 106) u112 112),Z3746⟩,⟨Z455,Z1447,Z2773,(R Z3925 u112 112)⟩,⟨(R u71 Z751 71),Z1604,(R u121 Z3137 121),Z4016⟩,⟨Z956,(R u101 Z1933 101),Z3436,(R Z4114 u106 106)⟩⟩,⟨⟨(R Z270 u5 5),(R u120 Z1221 120),(R u57 (R u50 Z2490 50) 57),Z3783⟩,⟨Z548,Z1528,(R u120 Z2834 120),(R (R Z3948 u76 76) u100 100)⟩,⟨Z787,(R Z1657 u128 128),(R (R Z3207 u122 122) u128 128),Z4036⟩,⟨Z1022,Z2011,Z3524,Z4161⟩⟩,⟨⟨(R u71 Z332 71),(R u57 Z1253 57),Z2615,Z3873⟩,⟨Z631,Z1557,(R u57 Z2920 57),(R Z3968 u100 100)⟩,⟨Z865,Z1734,(R Z3263 u123 123),(R Z4056 u106 106)⟩,⟨Z1080,(R (R Z2140 u44 44) u58 58),Z3591,Z1080⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1105,(R (R u107 Z2222 107) u123 123),Z3615⟩,⟨(R u7 Z341 7),(R Z1282 u90 90),(R Z2641 u123 123),Z3878⟩,⟨Z652,Z1563,(R u57 Z2925 57),Z3975⟩,⟨Z875,Z1822,Z3325,Z4065⟩⟩,⟨⟨(R u65 Z64 65),(R u7 Z1141 7),Z2340,Z3670⟩,⟨(R u65 Z418 65),Z1372,(R u101 Z2729 101),Z3906⟩,⟨(R u7 Z719 7),Z1588,Z3105,Z3998⟩,⟨Z919,(R u101 Z1898 101),Z3386,Z4094⟩⟩,⟨⟨Z157,Z1193,(R Z2408 u43 43),Z3758⟩,⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z1472 u30 30),(R u120 Z2794 120),Z3937⟩,⟨Z765,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u121 Z3149 121),(R Z4021 u90 90)⟩,⟨Z976,(R u101 Z1940 101),Z3446,Z4129⟩⟩,⟨⟨Z293,(R u120 Z1227 120),(R u121 Z2525 121),Z3820⟩,⟨(R (R Z571 u28 28) u44 44),Z1536,Z2858,(R Z3955 u76 76)⟩,⟨(R u1 Z814 1),(R u37 (R u1 Z1678 1) 37),Z3231,(R Z4041 u106 106)⟩,⟨(R Z1046 u5 5),(R u120 Z2053 120),Z3550,(R Z1046 u5 5)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1117,(R u37 Z2294 37),Z3620⟩,⟨(R u71 Z367 71),(R (R Z1312 u28 28) u58 58),(R u50 Z2650 50),Z3882⟩,⟨Z679,Z1568,(R (R u57 Z2929 57) u58 58),Z3982⟩,⟨(R u50 Z879 50),Z1831,Z3333,Z4069⟩⟩,⟨⟨Z87,(R u71 Z1161 71),Z2345,Z3701⟩,⟨Z443,(R Z1391 u123 123),Z2753,Z3910⟩,⟨(R u71 Z736 71),Z1592,(R u57 Z3112 57),Z4002⟩,⟨Z926,(R u37 Z1906 37),Z3408,(R Z4103 u100 100)⟩⟩,⟨⟨Z164,(R Z1205 u56 56),Z2439,Z3763⟩,⟨Z496,Z1493,Z2806,(R Z3941 u76 76)⟩,⟨Z771,Z1633,(R (R (R Z3180 u30 30) u58 58) u64 64),(R (R Z4025 u90 90) u106 106)⟩,⟨(R Z994 u28 28),(R u37 (R u7 Z1971 7) 37),Z3458,(R Z4135 u106 106)⟩⟩,⟨⟨(R u71 Z320 71),(R u57 Z1239 57),(R (R u50 Z2562 50) u58 58),Z3830⟩,⟨Z605,Z1546,(R u120 Z2898 120),Z3961⟩,⟨Z833,Z1712,(R Z3235 u64 64),Z4049⟩,⟨Z1060,(R Z2086 u43 43),Z3568,Z1060⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1125,(R u101 Z2310 101),Z3647⟩,⟨Z386,Z1358,(R u124 (R u120 Z2678 120) 124),Z3897⟩,⟨Z699,Z1579,(R u121 Z2943 121),Z3986⟩,⟨(R u50 Z883 50),(R Z1843 u44 44),Z3338,Z4077⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u71 Z1169 71),Z2353,Z3712⟩,⟨Z452,(R u124 Z1429 124),(R u50 Z2770 50),Z3920⟩,⟨(R u71 Z745 71),Z1598,(R u57 Z3124 57),(R Z4008 u106 106)⟩,⟨Z947,(R u37 Z1911 37),Z3432,(R Z4109 u100 100)⟩⟩,⟨⟨Z261,(R u120 Z1215 120),(R (R Z2458 u44 44) u64 64),Z3778⟩,⟨(R u107 Z535 107),Z1497,(R Z2829 u56 56),(R Z3945 u76 76)⟩,⟨Z776,(R Z1654 u128 128),Z3204,(R Z4033 u90 90)⟩,⟨Z1018,(R u101 (R u71 Z1997 71) 101),Z3510,(R Z4151 u112 112)⟩⟩,⟨⟨(R u71 Z328 71),(R u57 Z1248 57),(R (R u50 Z2567 50) u58 58),Z3861⟩,⟨(R Z625 u5 5),Z1554,(R (R u120 Z2910 120) u128 128),Z3965⟩,⟨(R u65 Z849 65),(R u50 Z1728 50),(R (R Z3259 u123 123) u128 128),(R Z4053 u100 100)⟩,⟨(R Z1075 u69 69),Z2126,Z3574,(R Z1075 u69 69)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u7 Z1132 7),Z2329,Z3658⟩,⟨(R u1 Z398 1),(R Z1363 u28 28),Z2700,Z3902⟩,⟨Z704,Z1583,(R u57 Z3012 57),(R Z3990 u106 106)⟩,⟨(R (R Z912 u90 90) u114 114),(R u101 Z1891 101),Z3373,(R Z4085 u106 106)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z1175 71),Z2382,Z3753⟩,⟨Z456,Z1461,(R u120 Z2781 120),(R Z3926 u112 112)⟩,⟨Z758,Z1605,(R u121 Z3138 121),(R Z4017 u90 90)⟩,⟨Z964,(R u101 Z1934 101),Z3437,(R Z4115 u106 106)⟩⟩,⟨⟨Z285,Z1222,(R u57 (R u50 Z2493 50) 57),Z3784⟩,⟨Z551,Z1529,(R u120 Z2837 120),(R Z3949 u76 76)⟩,⟨Z798,(R Z1658 u128 128),(R Z3209 u122 122),Z4037⟩,⟨Z1023,Z2026,Z3530,Z4167⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u121 Z1274 121),Z2616,Z3874⟩,⟨Z635,Z1558,(R u57 Z2921 57),Z3969⟩,⟨Z866,Z1765,Z3319,(R Z4058 u112 112)⟩,⟨Z1092,(R (R Z2141 u44 44) u58 58),Z3593,Z1092⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1106,Z2276,Z3616⟩,⟨(R u7 Z344 7),(R (R Z1309 u28 28) u30 30),(R Z2642 u123 123),Z3879⟩,⟨(R Z673 u30 30),Z1564,(R u57 Z2926 57),Z3979⟩,⟨Z876,Z1825,Z3327,Z4066⟩⟩,⟨⟨(R u65 Z66 65),(R u7 Z1145 7),Z2341,Z3689⟩,⟨(R u65 Z424 65),Z1388,(R u101 Z2736 101),Z3907⟩,⟨(R u7 Z722 7),Z1589,(R u57 Z3106 57),(R Z3999 u90 90)⟩,⟨Z921,(R u101 Z1901 101),Z3388,Z4100⟩⟩,⟨⟨Z158,Z1194,(R u107 Z2420 107),Z3759⟩,⟨(R (R (R Z492 u76 76) u90 90) u106 106),Z1487,(R u120 Z2795 120),Z3938⟩,⟨Z768,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u121 Z3150 121),(R (R Z4022 u90 90) u100 100)⟩,⟨Z982,(R u101 Z1941 101),Z3449,Z4130⟩⟩,⟨⟨(R Z296 u69 69),(R u120 Z1228 120),(R u121 Z2529 121),Z3822⟩,⟨(R (R Z572 u28 28) u44 44),Z1540,(R u120 Z2886 120),(R Z3958 u76 76)⟩,⟨(R u1 Z817 1),(R u101 (R u65 Z1698 65) 101),(R Z3232 u64 64),(R Z4043 u112 112)⟩,⟨Z1051,(R (R Z2059 u100 100) u112 112),Z3563,Z1051⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1121,(R u37 Z2296 37),Z3632⟩,⟨(R u71 Z368 71),(R (R Z1313 u30 30) u58 58),(R u50 Z2651 50),Z3884⟩,⟨Z680,Z1569,(R u121 Z2939 121),Z3983⟩,⟨(R u50 Z880 50),Z1837,Z3334,(R Z4070 u106 106)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u71 Z1163 71),Z2346,Z3707⟩,⟨Z444,(R Z1392 u123 123),(R u50 Z2758 50),Z3914⟩,⟨(R u71 Z739 71),Z1594,(R u57 Z3116 57),Z4004⟩,⟨Z932,(R u37 Z1907 37),Z3424,(R Z4104 u100 100)⟩⟩,⟨⟨Z179,Z1209,Z2444,Z3764⟩,⟨Z499,Z1494,Z2817,(R (R Z3942 u76 76) u90 90)⟩,⟨Z773,Z1637,(R (R (R Z3181 u30 30) u58 58) u64 64),(R (R Z4027 u90 90) u112 112)⟩,⟨(R Z995 u28 28),(R u37 (R u7 Z1973 7) 37),Z3477,(R Z4138 u106 106)⟩⟩,⟨⟨(R u71 Z321 71),(R u57 Z1242 57),(R (R u50 Z2563 50) u58 58),Z3833⟩,⟨Z609,(R Z1547 u90 90),(R (R u120 Z2906 120) u128 128),(R Z3962 u90 90)⟩,⟨(R u65 Z840 65),(R u50 Z1724 50),(R Z3236 u64 64),Z4050⟩,⟨Z1064,(R u121 (R u107 Z2102 107) 121),Z3569,Z1064⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1126,(R u101 Z2311 101),Z3651⟩,⟨(R u1 Z389 1),Z1360,(R u120 Z2680 120),Z3898⟩,⟨Z701,Z1580,(R u121 Z2944 121),(R Z3987 u100 100)⟩,⟨(R u50 Z884 50),(R Z1844 u44 44),Z3339,Z4078⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u71 Z1171 71),Z2365,Z3713⟩,⟨Z453,(R u124 Z1438 124),(R u50 Z2771 50),(R Z3921 u106 106)⟩,⟨(R u71 Z746 71),Z1600,(R u121 Z3132 121),(R Z4010 u112 112)⟩,⟨Z948,(R u37 Z1912 37),Z3433,(R Z4112 u100 100)⟩⟩,⟨⟨Z264,(R u120 Z1217 120),(R (R Z2460 u44 44) u64 64),Z3780⟩,⟨(R u107 Z538 107),Z1498,(R Z2830 u56 56),(R Z3946 u76 76)⟩,⟨Z777,(R Z1655 u128 128),(R (R Z3205 u122 122) u128 128),Z4034⟩,⟨Z1019,(R u101 (R u71 Z1999 71) 101),Z3512,(R Z4152 u112 112)⟩⟩,⟨⟨(R u71 Z330 71),(R u57 Z1250 57),Z2594,Z3866⟩,⟨Z628,Z1555,(R (R u120 Z2911 120) u128 128),Z3966⟩,⟨Z859,(R u50 Z1729 50),(R (R Z3260 u123 123) u128 128),Z4054⟩,⟨Z1076,Z2135,Z3577,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u7 Z1135 7),Z2330,Z3663⟩,⟨(R u1 Z405 1),(R Z1364 u28 28),(R u37 Z2703 37),(R Z3903 u90 90)⟩,⟨Z705,Z1584,(R u57 Z3014 57),(R Z3992 u112 112)⟩,⟨(R (R Z914 u90 90) u114 114),(R u101 Z1892 101),Z3382,(R Z4086 u106 106)⟩⟩,⟨⟨Z141,Z1182,Z2385,Z3754⟩,⟨Z459,(R Z1468 u30 30),(R u120 Z2783 120),Z3930⟩,⟨Z759,Z1606,(R u121 Z3142 121),(R Z4018 u90 90)⟩,⟨Z966,(R u101 Z1935 101),Z3439,(R Z4118 u112 112)⟩⟩,⟨⟨Z287,(R u120 Z1223 120),(R u57 (R u50 Z2497 50) 57),Z3786⟩,⟨(R Z567 u28 28),Z1530,(R u120 Z2839 120),(R Z3950 u76 76)⟩,⟨(R (R Z806 u76 76) u112 112),(R u37 (R u1 Z1666 1) 37),(R (R Z3210 u122 122) u128 128),(R Z4038 u100 100)⟩,⟨Z1025,Z2029,Z3531,Z1025⟩⟩,⟨⟨Z334,(R u121 Z1276 121),Z2618,Z3875⟩,⟨Z644,Z1559,(R u57 Z2922 57),Z3970⟩,⟨(R u50 Z868 50),(R Z1787 u43 43),Z3321,Z4060⟩,⟨(R Z1098 u30 30),(R (R Z2143 u44 44) u58 58),Z3610,(R Z1098 u30 30)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1723561 ok1723561)
