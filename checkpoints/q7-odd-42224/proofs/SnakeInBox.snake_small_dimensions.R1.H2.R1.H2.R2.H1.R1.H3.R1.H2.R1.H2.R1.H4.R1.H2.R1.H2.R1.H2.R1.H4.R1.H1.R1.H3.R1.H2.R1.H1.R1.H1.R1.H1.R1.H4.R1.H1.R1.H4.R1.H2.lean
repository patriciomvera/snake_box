import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s2295253 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16912539772) (lf 155653) (lf 155653)) (lf 26940786663461) (lf 7315496973) (lf 132507057627309)) (node (node (lf 1140957193) (lf 126455380754476) (lf 1140957193) (lf 1140957193)) (lf 16040452267) (lf 122060287959238) (lf 2039929)) (node (node (lf 14563877001) (lf 15033172047) (lf 14563877001) (lf 14563877001)) (lf 4228341803) (lf 139103053766813) (lf 3187075)) (node (lf 53330676293661) (lf 1153027620231053472) (lf 9445746396616225063072) (lf 3227975))) (node (node (node (lf 581639) (lf 126454038577176) (lf 581639) (lf 581639)) (lf 58827831861283) (lf 1712335) (lf 69826438324271)) (node (node (lf 7674638256168252833928) (lf 16644489336) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416572945) (lf 136904298930389) (lf 8389501021)) (node (node (lf 2214830101) (lf 138552693194836) (lf 2214830101) (lf 2214830101)) (lf 8389091357) (lf 69825498701915) (lf 3211535)) (node (lf 123708011454621) (lf 1630279) (lf 64878098825254) (lf 3277149))) (node (node (node (lf 756688309946753158) (lf 123155772080156) (lf 756688309946753158) (lf 756688309946753158)) (lf 3020251173) (lf 132506252353737) (lf 62129856946225)) (node (node (lf 46731190509573) (lf 12885450816) (lf 46731190509573) (lf 46731190509573)) (lf 132504104607917) (lf 6241869851) (lf 572022031244836926)) (node (node (lf 990879889489084556) (lf 139653412798566) (lf 990879889489084556) (lf 990879889489084556)) (lf 11732417495893935505438) (lf 122610245099679) (lf 3178785)) (node (lf 1351843) (lf 43985364631560) (lf 1080992019110232232) (lf 10200743943))) (node (node (node (lf 385031) (lf 123156577386536) (lf 385031) (lf 385031)) (lf 1062946280693858444) (lf 50583239802948) (lf 9445818464107209818288)) (node (node (lf 118209782210711) (lf 15435874371) (lf 118209782210711) (lf 118209782210711)) (lf 1499305) (lf 68725987057749) (lf 141304358772929)) (node (lf 10671579287) (lf 140200551866527) (lf 123710025212113) (lf 3178813)) (node (lf 94569275629730) (lf 1695949) (lf 8389501035) (lf 13422878792)))) (node (node (node (node (lf 1327238) (lf 92369177608216) (lf 1327238) (lf 1327238)) (lf 216195324652584968) (lf 14832738501) (lf 1080994218401956012)) (node (node (lf 5435957257) (lf 139649520484396) (lf 5435957257) (lf 5435957257)) (lf 8781505959783715651750) (lf 999917878962077846) (lf 8523849851)) (node (node (lf 10404224882845128286226) (lf 16107044943) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4501284809600976371738) (lf 139103322218701) (lf 3260675)) (node (lf 53330676293649) (lf 1613893) (lf 15705358498) (lf 3195211))) (node (node (node (lf 1630343) (lf 139648178307096) (lf 1630343) (lf 1630343)) (lf 96218878664867) (lf 1712209) (lf 110621361574202983892762670)) (node (node (lf 1812127763) (lf 12482797626) (lf 1812127763) (lf 1812127763)) (lf 91880723694654925561987088) (lf 136903762026649) (lf 17181941996)) (node (node (lf 88521223397525) (lf 131955757547606) (lf 88521223397525) (lf 88521223397525)) (lf 8388976669) (lf 69825498701855) (lf 3326223)) (node (lf 7084274890716363292816) (lf 98531217821735768159698950) (lf 131407277777095) (lf 3318163))) (node (node (node (lf 9887797112474236461060) (lf 138548935098396) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 7315234853) (lf 8855378520966094717072) (lf 62129789829168)) (node (node (lf 117108525703317) (lf 116561118134336) (lf 117108525703317) (lf 117108525703317)) (lf 132504104607889) (lf 4501428942933745877018) (lf 140754603065534)) (node (node (lf 2214846491) (lf 138555109113976) (lf 2214846491) (lf 2214846491)) (lf 106115691405487) (lf 9371954918371161129118) (lf 3227943)) (node (lf 1351717) (lf 8560262142083443769540) (lf 7449960491) (lf 11274616839))) (node (node (node (lf 9961593105864873607174) (lf 138549740404776) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228259887) (lf 50583239688212) (lf 974931)) (node (node (lf 18143619768341) (lf 17046683715) (lf 18143619768341) (lf 18143619768341)) (lf 12953510041) (lf 68725987057693) (lf 141304224686305)) (node (lf 14966841503) (lf 9371810785588483047582) (lf 141302345490593) (lf 3309885)) (node (lf 56628003282983) (lf 1925327) (lf 7584194605) (lf 14227767303)))) (node (node (node (node (lf 4630585349) (lf 105563317338136) (lf 4630585349) (lf 4630585349)) (lf 26391030824968) (lf 14832738445) (lf 1957999)) (node (node (lf 2951695242168969035784) (lf 13423263816) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 35737416622121) (lf 136903762043093) (lf 8523833451)) (node (node (lf 120407194837147) (lf 16912449615) (lf 120407194837147) (lf 120407194837147)) (lf 12752216218) (lf 121510330736797) (lf 3350935)) (node (lf 123705863954589) (lf 5704884293) (lf 7248314404) (lf 3342667))) (node (node (node (lf 22541666230281) (lf 102265050841116) (lf 22541666230281) (lf 22541666230281)) (lf 129204227498147) (lf 62128917192777) (lf 140203907735783)) (node (node (lf 3025491222364862709779) (lf 116560715481146) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 106114751783085) (lf 8265118743802991411352) (lf 2089087)) (node (node (lf 121506572230805) (lf 126458870415456) (lf 121506572230805) (lf 121506572230805)) (lf 1564735) (lf 105784551419033653416149022) (lf 3227927)) (node (lf 8265006124671490523280) (lf 1035945575865442438) (lf 1071984270166769830) (lf 3211631))) (node (node (node (lf 112711552966797) (lf 102265856147496) (lf 112711552966797) (lf 112711552966797)) (lf 95119232770189) (lf 5704933395) (lf 141303419363565)) (node (node (lf 1237015) (lf 131954281152576) (lf 1237015) (lf 1237015)) (lf 3959840787) (lf 122060556427418) (lf 141304359002361)) (node (lf 2080595991) (lf 106115691372703) (lf 53332690051153) (lf 3244331)) (node (lf 24741763391493) (lf 8560262142083443769480) (lf 15906726059) (lf 1490951))) (node (node (node (lf 1695889) (lf 105564659515436) (lf 1695889) (lf 1695889)) (lf 4228243495) (lf 118761551593620) (lf 679987)) (node (node (lf 144128933447761928) (lf 126457259802696) (lf 144128933447761928) (lf 144128933447761928)) (lf 2040001) (lf 105181121531399715726917660) (lf 141303956250817)) (node (lf 35736342749209) (lf 4362592289) (lf 123709622460577) (lf 3309887)) (node (lf 127004935774371) (lf 5436448837) (lf 8389500973) (lf 15033171975)))) (node (node (node (node (lf 1105927) (lf 13892780056) (lf 1105927) (lf 1105927)) (lf 32438613270563) (lf 663631) (lf 69826572574823)) (node (node (lf 11879456905) (lf 14362787926) (lf 11879456905) (lf 11879456905)) (lf 26941055115281) (lf 123709622509721) (lf 8255135803)) (node (node (lf 119857371906203) (lf 123159530176596) (lf 119857371906203) (lf 119857371906203)) (lf 4362559533) (lf 8265136760400524181660) (lf 3326217)) (node (lf 106113677893785) (lf 117111747322053) (lf 1892455) (lf 3293521))) (node (node (node (lf 79791760533807327459983364) (lf 10469629980) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 129205167022243) (lf 101553310987325458780586000) (lf 8855513644349823500462)) (node (node (lf 46731190509587) (lf 131953878499386) (lf 46731190509587) (lf 46731190509587)) (lf 106114751766697) (lf 1794139) (lf 572024230805094494)) (node (node (lf 121506840682637) (lf 139653010145376) (lf 121506840682637) (lf 121506840682637)) (lf 69823350956079) (lf 140202833862871) (lf 3195163)) (node (lf 2886000675) (lf 44535120453641) (lf 128108608430249) (lf 3342703))) (node (node (node (lf 253969) (lf 11274936360) (lf 253969) (lf 253969)) (lf 792728653582860428) (lf 51132995625029) (lf 141303419314353)) (node (node (lf 10256524826167014998022) (lf 1695811) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12819292311) (lf 53332555816989) (lf 141304358969585)) (node (lf 10805829787) (lf 105015911309487) (lf 53332622934096) (lf 3309873)) (node (lf 95119098552483) (lf 876623) (lf 1941613) (lf 12885426183))) (node (node (node (lf 1695903) (lf 13892943916) (lf 1695903) (lf 1695903)) (lf 12819243183) (lf 531476438915366982) (lf 8121147479)) (node (node (lf 17593863929864) (lf 139651399532616) (lf 17593863929864) (lf 17593863929864)) (lf 16711688361) (lf 139103322218715) (lf 9482770506747171569856)) (node (lf 35736342732825) (lf 12953575585) (lf 8302034753247350751392) (lf 3195205)) (node (lf 127005875364007) (lf 6241755205) (lf 132507057873069) (lf 16107233392))))) (node (node (node (node (node (lf 286725) (lf 17046683655) (lf 286725) (lf 286725)) (lf 22542605918217) (lf 3984911095072614285324) (lf 139104127393965)) (node (node (lf 5435957261) (lf 131952938975276) (lf 5435957261) (lf 5435957261)) (lf 12819226791) (lf 999917878962077846) (lf 17249018089)) (node (node (lf 1269787) (lf 15034081376) (lf 1269787) (lf 1269787)) (lf 4228341787) (lf 123709890928845) (lf 3195139)) (node (lf 35736342700049) (lf 565315) (lf 1925351) (lf 3260743))) (node (node (node (lf 1122439) (lf 131951596797976) (lf 1122439) (lf 1122439)) (lf 10994520702001000833058) (lf 1695943) (lf 69826438291503)) (node (node (lf 1543675923) (lf 16912924796) (lf 1543675923) (lf 1543675923)) (lf 62126769446953) (lf 123709622493337) (lf 68727664902236)) (node (node (lf 6241394717) (lf 139652204838996) (lf 6241394717) (lf 6241394717)) (lf 4362444829) (lf 53332690034719) (lf 3244303)) (node (lf 123705863905425) (lf 56630687899719) (lf 16040927463) (lf 3211615))) (node (node (node (lf 900812294652502150) (lf 126454307012636) (lf 900812294652502150) (lf 900812294652502150)) (lf 3288703013) (lf 132505178546321) (lf 62129856716849)) (node (node (lf 10182728842672787832836) (lf 109964048269376) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 132503030833297) (lf 6376087635) (lf 141304358756543)) (node (node (lf 990878240020267148) (lf 136355548954736) (lf 990878240020267148) (lf 990878240020267148)) (lf 11732696719620923834398) (lf 140202699612319) (lf 3211553)) (node (lf 11476983971) (lf 43985364615176) (lf 1117020816129196200) (lf 10201653272))) (node (node (node (lf 385055) (lf 126455112319016) (lf 385055) (lf 385055)) (lf 1433647) (lf 50583239802900) (lf 9445818464106941382832)) (node (node (lf 819742003801809030) (lf 16107044931) (lf 819742003801809030) (lf 819742003801809030)) (lf 1499289) (lf 53332555767837) (lf 141304224751857)) (node (lf 12819095707) (lf 140200551833775) (lf 141302345490653) (lf 3195197)) (node (lf 1368103) (lf 1794253) (lf 7315742765) (lf 1695751)))) (node (node (node (node (lf 872488965) (lf 94568200896536) (lf 872488965) (lf 872488965)) (lf 26391030841380) (lf 15906480325) (lf 9298240007368015970476)) (node (node (lf 3288604689) (lf 12483739706) (lf 3288604689) (lf 3288604689)) (lf 1450033) (lf 122060220711062) (lf 8389615723)) (node (node (lf 10404368998033204142098) (lf 16107823216) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015911211163) (lf 123709890863261) (lf 3285391)) (node (lf 87046200935750735069642768) (lf 5167980613) (lf 7315431461) (lf 3244363))) (node (node (node (lf 1122313) (lf 92369446043676) (lf 1122313) (lf 1122313)) (lf 102816082665643) (lf 53331750395977) (lf 132507192090855)) (node (node (lf 3422740499) (lf 109963645616186) (lf 3422740499) (lf 3422740499)) (lf 91882494582086001678942224) (lf 136904298930377) (lf 17181941980)) (node (node (lf 88521223397517) (lf 136353804124246) (lf 88521223397517) (lf 88521223397517)) (lf 1423172670513840156) (lf 69825364451415) (lf 3227925)) (node (lf 8265006124671624773784) (lf 127008023060679) (lf 16040911015) (lf 3342687))) (node (node (node (lf 9887797121270329483268) (lf 139648446742556) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3984712917445207425036) (lf 8855446076609906966672) (lf 62129789599792)) (node (node (lf 14295441557) (lf 117660629778496) (lf 14295441557) (lf 14295441557)) (lf 7084346957107568115856) (lf 14967087323) (lf 140754602934462)) (node (node (lf 2214846487) (lf 139654620758136) (lf 2214846487) (lf 2214846487)) (lf 106115691405471) (lf 9371954918370892693662) (lf 3309863)) (node (lf 24741763391523) (lf 7969930299079227113608) (lf 549499634927362090) (lf 11275395112))) (node (node (node (lf 1187975) (lf 139649252048936) (lf 1187975) (lf 1187975)) (lf 7449485359) (lf 120960776315076) (lf 974899)) (node (node (lf 13745439023113) (lf 13422420040) (lf 13745439023113) (lf 13745439023113)) (lf 12282306713) (lf 68725718556749) (lf 141304224686273)) (node (lf 1318945) (lf 9371806279240076607646) (lf 141302345474265) (lf 3326269)) (node (lf 10846892702916925472774) (lf 1925339) (lf 68727060930637) (lf 14228185172)))) (node (node (node (node (lf 2483200005) (lf 10201096216) (lf 2483200005) (lf 2483200005)) (lf 8560081976655523119240) (lf 15906480269) (lf 62129856929895)) (node (node (lf 10805715085) (lf 1491023) (lf 10805715085) (lf 10805715085)) (lf 62125695688745) (lf 119311441764505) (lf 8523833435)) (node (node (lf 120409073885339) (lf 16913129596) (lf 120409073885339) (lf 120409073885339)) (lf 104466155389082) (lf 139103053717661) (lf 3178761)) (node (lf 123705863954585) (lf 46734412128261) (lf 557092) (lf 3178833))) (node (node (node (lf 40133852274697) (lf 105563585773596) (lf 40133852274697) (lf 40133852274697)) (lf 129205167038635) (lf 53331750363153) (lf 132507192058031)) (node (node (lf 1220629) (lf 117660227125306) (lf 1220629) (lf 1220629)) (lf 132503030849709) (lf 9150593986187843240088) (lf 69827243663455)) (node (node (lf 121506572230797) (lf 131956428636256) (lf 121506572230797) (lf 121506572230797)) (lf 35738356244527) (lf 105785658223678075989245982) (lf 3277079)) (node (lf 1335331) (lf 1646665) (lf 136905372803303) (lf 3244399))) (node (node (node (lf 112160656195725) (lf 105564391079976) (lf 112160656195725) (lf 112160656195725)) (lf 130303739125925) (lf 6107619411) (lf 132507192107217)) (node (node (lf 17044108140563) (lf 136352327729216) (lf 17044108140563) (lf 17044108140563)) (lf 1378133375235407890) (lf 1810525) (lf 141304359002353)) (node (lf 4228112407) (lf 140200686117047) (lf 53332690051105) (lf 3260715)) (node (lf 3020234789) (lf 8560262142083443753096) (lf 1958123) (lf 1491079))) (node (node (node (lf 1302663) (lf 11543273516) (lf 1302663) (lf 1302663)) (lf 7449468967) (lf 120960574849172) (lf 67078128812082)) (node (node (lf 17593863946260) (lf 131954818023496) (lf 17593863946260) (lf 17593863946260)) (lf 1384601) (lf 105181121517887267174711324) (lf 141303956119745)) (node (lf 53328528793625) (lf 4362477601) (lf 141302345441441) (lf 3326271)) (node (lf 100617059377319) (lf 6241787981) (lf 7315497005) (lf 15033491552)))) (node (node (node (node (lf 73735) (lf 116558433779736) (lf 73735) (lf 73735)) (lf 58826892337187) (lf 647239) (lf 62129856897071)) (node (node (lf 14026940553) (lf 15033876576) (lf 14026940553) (lf 14026940553)) (lf 62125695672361) (lf 136903762043081) (lf 2072701)) (node (node (lf 119859250970779) (lf 126458065109076) (lf 119859250970779) (lf 119859250970779)) (lf 4362559517) (lf 9298154428528259072156) (lf 3178765)) (node (lf 123705863938201) (lf 13691846853) (lf 61029808136231) (lf 3342673))) (node (node (node (lf 79791760605864921497911300) (lf 13892812828) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1053937981860438178) (lf 101553901283135817486237712) (lf 9372026984762365821102)) (node (node (lf 15944596496389) (lf 136351925076026) (lf 15944596496389) (lf 15944596496389)) (lf 97318390276241) (lf 6376104027) (lf 572024230805094462)) (node (node (lf 121506572181645) (lf 131956831289446) (lf 121506572181645) (lf 121506572181645)) (lf 69823350956063) (lf 123710025162911) (lf 3244315)) (node (lf 3422871587) (lf 44535120437257) (lf 136905372803273) (lf 3252619))) (node (node (node (lf 385041) (lf 13892911144) (lf 385041) (lf 385041)) (lf 1062946280693907620) (lf 51132995624981) (lf 9445818464107210014928)) (node (node (lf 10256777031044749778950) (lf 14227767363) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 12282290327) (lf 68725718605909) (lf 141304358969569)) (node (lf 10805829783) (lf 105015911309471) (lf 53332622934048) (lf 3326257)) (node (lf 11342749859) (lf 876611) (lf 7584194667) (lf 12886007872))) (node (node (node (lf 1695919) (lf 116559775957036) (lf 1695919) (lf 1695919)) (lf 16040468655) (lf 531476438915366934) (lf 8523800679)) (node (node (lf 10805780631) (lf 14227767375) (lf 10805780631) (lf 10805780631)) (lf 1116998272919339160) (lf 123709890977949) (lf 9482770504547611443392)) (node (lf 53328528777241) (lf 17248559295) (lf 9445746397716005191840) (lf 3227973)) (node (lf 6715398561535624495238) (lf 7315497029) (lf 139104127639725) (lf 16643981319))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 17046757502) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26940786663433) (lf 14832771277) (lf 1135039063399416012)) (node (node (lf 2214731785) (lf 136350985551916) (lf 2214731785) (lf 2214731785)) (lf 16040452263) (lf 122060287959190) (lf 17249018073)) (node (node (lf 50031738724379) (lf 15435874383) (lf 50031738724379) (lf 50031738724379)) (lf 8254906427) (lf 139103322218709) (lf 3227907)) (node (lf 53328528744465) (lf 581699) (lf 1892515) (lf 3342663))) (node (node (node (lf 1237127) (lf 136349643374616) (lf 1237127) (lf 1237127)) (lf 10994736874783114616866) (lf 1827023) (lf 110620845065368920025317422)) (node (node (lf 1812111379) (lf 17047142526) (lf 1812111379) (lf 1812111379)) (lf 62125695639569) (lf 136903762026697) (lf 141304224653533)) (node (node (lf 6241361941) (lf 123159664394326) (lf 6241361941) (lf 6241361941)) (lf 8389140525) (lf 69825498701911) (lf 3260687)) (node (lf 123708011454617) (lf 98530627489893313900199942) (lf 15638257863) (lf 3244383))) (node (node (node (lf 1155085) (lf 131951865233436) (lf 1155085) (lf 1155085)) (lf 7315267629) (lf 132506252353681) (lf 62129722499121)) (node (node (lf 10182981046450943836164) (lf 12885549120) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 132504104607913) (lf 8255168603) (lf 140203773386943)) (node (node (lf 990879889489035404) (lf 138554572243056) (lf 990879889489035404) (lf 990879889489035404)) (lf 11732696719070832476190) (lf 140202699579551) (lf 3326241)) (node (lf 1368227) (lf 128107132035269) (lf 1925227) (lf 10469212167))) (node (node (node (lf 647199) (lf 131952670539816) (lf 647199) (lf 647199)) (lf 3288719403) (lf 46734747664404) (lf 9445818463007429755056)) (node (node (lf 963857191877664902) (lf 16643981379) (lf 963857191877664902) (lf 963857191877664902)) (lf 2039991) (lf 68725987057741) (lf 141304224751841)) (node (lf 14966579355) (lf 140200551833759) (lf 123710025179345) (lf 3244349)) (node (lf 25841275035683) (lf 1925325) (lf 8389533805) (lf 1105999)))) (node (node (node (node (lf 1409359877) (lf 12215058456) (lf 1409359877) (lf 1409359877)) (lf 22542538801160) (lf 13758931085) (lf 1135037413930401964)) (node (node (lf 5436088337) (lf 12886392896) (lf 5436088337) (lf 5436088337)) (lf 26941189365801) (lf 123709622509781) (lf 8389615707)) (node (node (lf 10404369013426501148690) (lf 16643981391) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 104466155389082) (lf 139103322218653) (lf 3293443)) (node (lf 87046201075363972919820304) (lf 5704851525) (lf 884804) (lf 3260747))) (node (node (node (lf 22541666164741) (lf 94568469331996) (lf 22541666164741) (lf 22541666164741)) (lf 129204361732267) (lf 62128917192781) (lf 140203907735787)) (node (node (lf 5570224147) (lf 12482895930) (lf 5570224147) (lf 5570224147)) (lf 91882494649641645491191824) (lf 123709622395033) (lf 140754468831452)) (node (node (lf 121506840682651) (lf 138552827412566) (lf 121506840682651) (lf 121506840682651)) (lf 1423205655862673436) (lf 69825364451359) (lf 3277077)) (node (lf 8265006124671624773776) (lf 963883583378350214) (lf 15503777959) (lf 3178861))) (node (node (node (lf 95118293082253) (lf 94569274638376) (lf 95118293082253) (lf 95118293082253)) (lf 97318390292621) (lf 5839167571) (lf 62129655382064)) (node (node (lf 14295474325) (lf 123158187999296) (lf 14295474325) (lf 14295474325)) (lf 8855301943827497287824) (lf 14832853147) (lf 1153061708313116862)) (node (node (lf 4228128799) (lf 139654889193596) (lf 4228128799) (lf 4228128799)) (lf 140200686117051) (lf 9371950412022486253726) (lf 3326247)) (node (lf 2751766563) (lf 8560226109437932765320) (lf 16040960235) (lf 11543085063))) (node (node (node (lf 1302673) (lf 12215222316) (lf 1302673) (lf 1302673)) (lf 4228243499) (lf 990910679573102740) (lf 1007699)) (node (node (lf 18143619768329) (lf 13893173320) (lf 18143619768329) (lf 18143619768329)) (lf 1581225) (lf 51132995575837) (lf 141304224555201)) (node (lf 18144022470681) (lf 1581121) (lf 123709890896033) (lf 3244351)) (node (lf 10847144907794660253702) (lf 128657491869900) (lf 68727060930605) (lf 14362001415)))) (node (node (node (node (lf 4630683653) (lf 109961363914776) (lf 4630683653) (lf 4630683653)) (lf 1400875) (lf 8707854109071898083468) (lf 69826572574827)) (node (node (lf 11879456909) (lf 1695926) (lf 11879456909) (lf 11879456909)) (lf 62126769446959) (lf 123709622509769) (lf 8523833403)) (node (node (lf 120409073901723) (lf 17046683727) (lf 120409073901723) (lf 120409073901723)) (lf 12550750362) (lf 139103053652125) (lf 3211529)) (node (lf 123708011454623) (lf 5704818693) (lf 7248314404) (lf 3211601))) (node (node (node (lf 40134926016521) (lf 10469531676) (lf 40134926016521) (lf 40134926016521)) (lf 102816082649251) (lf 62127843385361) (lf 140203907735727)) (node (node (lf 15944596496403) (lf 123157785346106) (lf 15944596496403) (lf 15944596496403)) (lf 132503030849705) (lf 9150562459341049888920) (lf 69827243663423)) (node (node (lf 88521223348365) (lf 136354475212896) (lf 88521223348365) (lf 88521223348365)) (lf 35738356244511) (lf 123710025195735) (lf 3326231)) (node (lf 2617548835) (lf 44535120453701) (lf 132506789404873) (lf 3285391))) (node (node (node (lf 112161729937549) (lf 11274838056) (lf 112161729937549) (lf 112161729937549)) (lf 130303739125901) (lf 5839151123) (lf 132507191877809)) (node (node (lf 47830433718291) (lf 138551351017536) (lf 47830433718291) (lf 47830433718291)) (lf 1351829) (lf 53332555817045) (lf 141304359002337)) (node (lf 6375596055) (lf 140200686117039) (lf 53332689952801) (lf 3309867)) (node (lf 2751766533) (lf 745549) (lf 16040943787) (lf 12482723847))) (node (node (node (lf 1433735) (lf 109962706092076) (lf 1433735) (lf 1433735)) (lf 7449600047) (lf 1761367) (lf 8523817079)) (node (node (lf 13745371906056) (lf 136352864600136) (lf 13745371906056) (lf 13745371906056)) (lf 2039977) (lf 105181121531399715324264476) (lf 141303419248833)) (node (lf 53330676293663) (lf 35738289045536) (lf 141302345375905) (lf 3350935)) (node (lf 100617059360931) (lf 7315529805) (lf 110016824881924623630434348) (lf 15436144742)))) (node (node (node (node (lf 188423) (lf 117657945423896) (lf 188423) (lf 188423)) (lf 58827831877675) (lf 778319) (lf 69826572574767)) (node (node (lf 11879587985) (lf 15436529766) (lf 11879587985) (lf 11879587985)) (lf 35737416605713) (lf 119311441666201) (lf 8389615725)) (node (node (lf 1286173) (lf 131955623329876) (lf 1286173) (lf 1286173)) (lf 8389140539) (lf 1826911) (lf 3195149)) (node (lf 106113677893777) (lf 14228717765) (lf 64878568857670) (lf 3178845))) (node (node (node (lf 110511187435657) (lf 116558702215196) (lf 110511187435657) (lf 110511187435657)) (lf 1053944579064422562) (lf 132506252353741) (lf 1974385)) (node (node (lf 46731190542357) (lf 138550948364346) (lf 46731190542357) (lf 46731190542357)) (lf 132503030833321) (lf 6241869907) (lf 572024230804963390)) (node (node (lf 720662262378037388) (lf 136354877866086) (lf 720662262378037388) (lf 720662262378037388)) (lf 69823216705583) (lf 140202833862815) (lf 3277083)) (node (lf 225203073663139875) (lf 43985364631620) (lf 132506789159081) (lf 3187075))) (node (node (node (lf 647185) (lf 116559507521576) (lf 647185) (lf 647185)) (lf 1062946280693907596) (lf 46734814781461) (lf 9445818464107210014896)) (node (node (lf 10256777031044682629126) (lf 14362001475) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 104465886920854) (lf 51133398294557) (lf 141304358904033)) (node (lf 12819112095) (lf 140200551866551) (lf 53332622835744) (lf 3277107)) (node (lf 11611185315) (lf 876635) (lf 68727060930667) (lf 1105987))) (node (node (node (lf 927837191354318982) (lf 117659287601196) (lf 927837191354318982) (lf 927837191354318982)) (lf 11745452199) (lf 531472590289027094) (lf 8523800663)) (node (node (lf 14563877013) (lf 14228774996) (lf 14563877013) (lf 14563877013)) (lf 1531963) (lf 139103053766869) (lf 9482761497348356702400)) (node (lf 35736342732817) (lf 12953460897) (lf 9445746397716005126304) (lf 3162439)) (node (lf 8486285992611741450374) (lf 5167947789) (lf 139104396091597) (lf 16644104312))))) (node (node (node (node (node (lf 1335431) (lf 85772107743256) (lf 1335431) (lf 1335431)) (lf 26940786647049) (lf 15906513101) (lf 1135039063399415980)) (node (node (lf 3288473609) (lf 138550008840236) (lf 3288473609) (lf 3288473609)) (lf 16040583343) (lf 118761685827734) (lf 140754200363224)) (node (node (lf 50031738707987) (lf 15436734566) (lf 50031738707987) (lf 50031738707987)) (lf 3959840811) (lf 123709890928797) (lf 3252619)) (node (lf 53330676293657) (lf 680003) (lf 1925283) (lf 3162443))) (node (node (node (lf 1368199) (lf 138548666662936) (lf 1368199) (lf 1368199)) (lf 10994736881380318601250) (lf 1958095) (lf 110621361578709332567638062)) (node (node (lf 3422724115) (lf 105565599039546) (lf 3422724115) (lf 3422724115)) (lf 62126769446929) (lf 119311307448473) (lf 140754468831452)) (node (node (lf 3394345040695296950284) (lf 126458199326806) (lf 3394345040695296950284) (lf 3394345040695296950284)) (lf 8389140509) (lf 53332690001951) (lf 3293455)) (node (lf 123708011454609) (lf 98531217785703672605851654) (lf 15638257831) (lf 3277151))) (node (node (node (lf 42334217805837) (lf 136349911810076) (lf 42334217805837) (lf 42334217805837)) (lf 3020201997) (lf 8855446076609906966728) (lf 62129789829200)) (node (node (lf 10537345173) (lf 13893107776) (lf 10537345173) (lf 10537345173)) (lf 132503030800529) (lf 6376087579) (lf 140754603065566)) (node (node (lf 1302559) (lf 139654083887216) (lf 1302559) (lf 1302559)) (lf 106115691405495) (lf 8265145767599913156766) (lf 3211559)) (node (lf 1400995) (lf 128107668971721) (lf 7449976939) (lf 10470088732))) (node (node (node (lf 647215) (lf 136350717116456) (lf 647215) (lf 647215)) (lf 3288719399) (lf 414377900465750036) (lf 1007735)) (node (node (lf 1253401) (lf 16912449603) (lf 1253401) (lf 1253401)) (lf 12953510057) (lf 53332555702301) (lf 141304224751809)) (node (lf 14966579351) (lf 9371810785588751483038) (lf 123710025113761) (lf 3277117)) (node (lf 56627600613411) (lf 1794255) (lf 7584194637) (lf 1695879)))) (node (node (node (node (lf 2483101701) (lf 102264782405656) (lf 2483101701) (lf 2483101701)) (lf 26391030841352) (lf 15906611405) (lf 1135039063399170220)) (node (node (lf 5436219409) (lf 1491011) (lf 5436219409) (lf 5436219409)) (lf 35737416622125) (lf 119311441764553) (lf 8389615675)) (node (node (lf 102815008792731) (lf 16644694136) (lf 102815008792731) (lf 102815008792731)) (lf 12752216234) (lf 139103053717709) (lf 3326211)) (node (lf 106113677910173) (lf 4899512325) (lf 884772) (lf 3293515))) (node (node (node (lf 40133852209157) (lf 12215091228) (lf 40133852209157) (lf 40133852209157)) (lf 102815948431523) (lf 53331750395921) (lf 132507192090799)) (node (node (lf 5570256915) (lf 13893058618) (lf 5570256915) (lf 5570256915)) (lf 97318524526761) (lf 9150593986187843240136) (lf 16980476124)) (node (node (lf 86322065875085) (lf 139652339056726) (lf 86322065875085) (lf 86322065875085)) (lf 1423205656265326620) (lf 69825364418591) (lf 3211543)) (node (lf 8265006124671624741008) (lf 1035941177416278150) (lf 131407143297191) (lf 3309933))) (node (node (node (lf 112710479126669) (lf 12215189544) (lf 112710479126669) (lf 112710479126669)) (lf 130304007577771) (lf 6107603027) (lf 132507192107241)) (node (node (lf 116558702772373) (lf 126456722931776) (lf 116558702772373) (lf 116558702772373)) (lf 3959840803) (lf 14967070875) (lf 140203706269886)) (node (lf 6375612447) (lf 106115691372719) (lf 1843297) (lf 3195179)) (node (lf 3020202019) (lf 8560262138234951729288) (lf 1941739) (lf 11543830572))) (node (node (node (lf 1433745) (lf 102266124582956) (lf 1433745) (lf 1433745)) (lf 7449468971) (lf 120960776315028) (lf 1007667)) (node (node (lf 18143619751945) (lf 123158724870216) (lf 18143619751945) (lf 18143619751945)) (lf 1581209) (lf 68725718556701) (lf 141303956250849)) (node (lf 35736342749213) (lf 4362592305) (lf 141302345474209) (lf 3277119)) (node (lf 10847144907794593103878) (lf 1679437) (lf 8389501005) (lf 14362402902)))) (node (node (node (node (lf 4630814725) (lf 10201194520) (lf 4630814725) (lf 4630814725)) (lf 32438747504683) (lf 1695823) (lf 62129856929839)) (node (node (lf 10805715081) (lf 14228570196) (lf 10805715081) (lf 10805715081)) (lf 35737416605737) (lf 136904298930391) (lf 8255266875)) (node (node (lf 102265185861787) (lf 17047347326) (lf 102265185861787) (lf 102265185861787)) (lf 104466155389082) (lf 9298167940976811344076) (lf 3227913)) (node (lf 88521223381137) (lf 97926090784102505085681668) (lf 7248314404) (lf 3244369))) (node (node (node (lf 40134926082057) (lf 109961632350236) (lf 40134926082057) (lf 40134926082057)) (lf 129205167055019) (lf 62128917192721) (lf 140203773485287)) (node (node (lf 46730922074131) (lf 126456320278586) (lf 46730922074131) (lf 46730922074131)) (lf 132504104607919) (lf 9150593986187843141784) (lf 69826438225983)) (node (node (lf 121506840682645) (lf 138553498501216) (lf 121506840682645) (lf 121506840682645)) (lf 69823350956091) (lf 140202833862875) (lf 3162395)) (node (lf 2885984291) (lf 40136939708425) (lf 132506789404841) (lf 3309935))) (node (node (node (lf 139271) (lf 109962437656616) (lf 139271) (lf 139271)) (lf 130303739076749) (lf 1744981) (lf 141303419347177)) (node (node (lf 47830836387863) (lf 139650862661696) (lf 47830836387863) (lf 47830836387863)) (lf 1343636) (lf 68725987057755) (lf 141304359002305)) (node (lf 6375858207) (lf 140200686117023) (lf 53332555735073) (lf 3178801)) (node (lf 3020201989) (lf 876621) (lf 1925291) (lf 12483354682))) (node (node (node (lf 1433759) (lf 11543371820) (lf 1433759) (lf 1433759)) (lf 11879702699) (lf 52232641372183) (lf 8121147495)) (node (node (lf 17593863946248) (lf 138551887888456) (lf 17593863946248) (lf 17593863946248)) (lf 2039961) (lf 123709890978005) (lf 9482770506747171700928)) (node (lf 18143888220177) (lf 12953575601) (lf 9445746397716005191888) (lf 3178821)) (node (lf 127005875298467) (lf 5436448781) (lf 139104396091627) (lf 16107044871)))) (node (node (node (node (lf 319495) (lf 123155503644696) (lf 319495) (lf 319495)) (lf 32438747488291) (lf 909391) (lf 69826438324327)) (node (node (lf 14027071633) (lf 16107618416) (lf 14027071633) (lf 14027071633)) (lf 62126769446957) (lf 123709622493385) (lf 8389615709)) (node (node (lf 18143888236565) (lf 136353669906516) (lf 18143888236565) (lf 18143888236565)) (lf 8389091373) (lf 53332690034775) (lf 3162383)) (node (lf 123705863938193) (lf 14228750533) (lf 64878568857638) (lf 3195229))) (node (node (node (lf 110512261243017) (lf 117658213859356) (lf 110512261243017) (lf 110512261243017)) (lf 1417261) (lf 132505178579089) (lf 62129856946257)) (node (node (lf 46730922074117) (lf 139650460008506) (lf 46730922074117) (lf 46730922074117)) (lf 106114751766673) (lf 8255152219) (lf 572024230268092478)) (node (node (lf 990879889489084564) (lf 138553901154406) (lf 990879889489084564) (lf 990879889489084564)) (lf 69823216705567) (lf 140202699612375) (lf 3326235)) (node (lf 11476967587) (lf 40136872591368) (lf 1117024664621465768) (lf 3219847))) (node (node (node (lf 253959) (lf 117659019165736) (lf 253959) (lf 253959)) (lf 1062944631225090188) (lf 51132995510293) (lf 8892402629997261095088)) (node (node (lf 118209782161559) (lf 15033172035) (lf 118209782161559) (lf 118209782161559)) (lf 1581239) (lf 53332555767885) (lf 141304358904001)) (node (lf 14966595743) (lf 140200551866543) (lf 53332488618016) (lf 3309875)) (node (lf 11611218085) (lf 12175328519692063703106) (lf 62129722712109) (lf 13422362631))) (node (node (node (lf 1187857) (lf 123156845821996) (lf 1187857) (lf 1187857)) (lf 12819226795) (lf 531476438915268630) (lf 7986798679)) (node (node (lf 14563942553) (lf 14362992726) (lf 14563942553) (lf 14563942553)) (lf 4228341811) (lf 121510733455517) (lf 3162371)) (node (lf 53328528777233) (lf 17248559281) (lf 9445746397715736690848) (lf 3211591)) (node (lf 1384489) (lf 7315628109) (lf 139104396091565) (lf 16912449543))))))
set_option maxRecDepth 524288 in
private def p2295253 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x112a223c421088d039601280e481c7009407141fd804e07f231cc4270c7107ee01381fa8a9310942a4463b884e18ea2a6c4250a99151e21285468a9710942a540438046010a584c131147d28a62128a28932700944c94acd8d9a2b342be4b078e661c96392806894670014519872e86831aec324829306811dbe228867286831ae43248157054a1dbc1a04b058a62267e1ef899f0f451c0e3818004960702cc09f4b01871a0efa57fc08904212bf6118825a95f718442cf4af989c21a8a57bc3e307d618124e4c09d13912bd629b86ca8b5f16bc16e46558a7a15f432a86cc95e70b0c159807c95e307040044aef889e19ca3c4c3df0c4a1e243df87b095db14742404aeb89961b2a574c40f08220972573c025004e0b7206fc0df09052a664578a9895cb1a243514405880a103c330497f86ba25fa571c5cd0d912b8616484450cc12b7e026897095bb096456dc5d915b307242c74ad7869a0c3a56ac52f0a56268a569c45d08c1260e1a6898295a301a438f87bd0e812b3e231866d158d2b3621486110c952b2e30c859e89130eac2444ac98d122b1e2f286a28edf1dbc03447258f6a1c92562c6751149260e4c182b6958704f42088054958313341884abf8cf2226255ec6010cc1261e4c38830957716d431886628a37047428d4ab98c5a17e43304ab780560f4255ac233061d117622e85929567109c21185b095631fd40044aaf8cc6199420785cd07d91e3633a878c8813102420283c886a308e418a434f86a20d3c03e4aad804e00a42d84aab869a0c441c0810f056d2aa629c8480954f1b2c552c36306ca01f2551c4270842198a550c66d08c12a7e226847c953b10c43264a9b81a2121254cc7d700f92a5e068851d09092a561c685929527076411782589523114c28f8478951f1a2435e46ff8f7a1bfc002477b8f761dea4d0c3df029a268238bc7bb0e2d26864d080688f231e441ef4a8d83c60b72545c48f08dd2a2627e84d0950f141c24f846c950b09f416e4a83816603e2540c33105b929fe06880f294fb13842314a7b8cda118a53cc38d0b1929de21883c294eb079c2d0430d821e0c324b0c2bf056201f2154c2a912c201a2539c17b0abd29c6066884a8e431c840344a6f87461672536c165023529ae028825e94d310ec533c0690f261ef438f4a65889a118a531c0bd14912986372893894bf10c42af478b8f160f7a52ec2a314b700dc1084a59889a118252bc38d0b2d2956015821094a7061c0794a5189c6292a527c5e90b1d29361c689c494970e342344a4982f6291e01b80f88f1b19dc4a041d183a20842385c3df0e161e32522c1e30b41290e0288260948300dc07a4a3f899a046251ec069068a1dbe39287b50edd0ad615a807c9477161400442b785920adc03e4a398bee28de2fe83ec8f0f0eac240427b813a09ec03e47018e021e1c1ef4a358c32149435f4a338f7e1c0a518c2a7086e1932517c311099e1b3a0d8c5cd0c760a1c140830e835706ac03681b0945b021c04283749457171c2c64a2982ca133c2a44a27889a11ea360c3bf01120ef235fc6c10cce1afa337c66b0cde1af2512c91d0dd224624b6c96d05ad288e37489c2944308bc1874a1f941201f450ec10f06b60c42504c22b1411286e29f84d09433134c2394a17842a0c3a50ac6190c8d284e2ec86ae94230eac2454a0f83be283606782d694171e241ef49e3819a278a504c359061d281e36886aa940b0c6445e4a03926e0c9443f4a0186be0d8403e49ff8daa27f629c86ca93f7143436a86aa93f308bc18a434b8192278a1a4c349069527de29286bc92ff25fc18749f582b205724eec33106e90576188831502ba2772157c2af00f927ce11a830e93e30d7c18749ef864a21a24f6c5bb0d0d27ae28686aa93d30d541ab807c93cf1b4434349e5845e096a4f1c51308dd27862c383ec93bf0cc418849dd84fe01f24edc1dd05ad2766171884e93af0b8440649d58c621b224e9c5ff0d4d1e0e3da8782862f08bc18b49d18756121a2d7c5af0d9d273e1918884939b0bac446434b869601f24e5c0270011272613c815d00f9271e37589c2938b113423249c38bfe1aa239cc7bf0e7127063fc8008937f1ff400442b9937e0ae415e88d0937f21c41628882937b134c23549bb8f9e00224dcc4e308d11d3e3df874e936f1fac47e807c936b1f6c00449b38fae00224d8c6d511991d4e3da8752935f0bbc4d6c2f310a526ae16286629353059408c49a788120e6a4d2c61b0c26268e03483df13431c844cfc7bf0f1126761c484709337141c23749998a261aaa4cbc4e30302156a4cac1c70011264e0b080e29323044c268498f8c3219224c6c5250ab5262e28986ae9313176435449878a1613ec1f6498580d200ec38f87bd0e25260e08783109303033416b497f845e00224bec04d04c11ca63c2871180d21c44394497b89d2156a4bcc2c1070125de1c4846492eb17c42c74973889a19ca4b8c26104ba06fc11e496f888a15f24b6c1dd00111c1e00280690e061efc3904705800a1c1c382496b81660b5a4b4c39112cf00141ef87050f761e2a4b2c5050d4d1c3e00287110e1d258e03482ab12c31c7c3de875692bf0c2c12e495d833e064403e495b8c6a1b224acc8ab11620e342304957837e00224aac5010a2a0fb24a9c42d09ce157a4a8c4d90a3e156a4a7c3191109) (ReplayFast.packedGroup 6 0x1c94399876f12e5072e33a8baf180e2fe45cc869517b605ec5e7833d0d7a1aec2a9862304de1884135846908c619c42288b5102161cec39e87370e161d841c983fd07f60cbc38281cb04952f3e33a8c0717f22e6434a8bdb0e422f3c33a8bf90d2a2f6c5cc87250e661c8438f876102f62ebc6038673089a114406e80f5005a1c0c5f18c07065e164c1c8858f0bc61de2577c21903720ab410547418cea301c5fc8b990d2a2f6c5e88721180a1d0407c802d15de303e16782d10e052bbe57787208e8319d45fc869517b62e645e8871f0e821c84603818d020a2f2a606c4770b3925ce4b980dc9817048c2314105889e041426e8bef099130265f7853095df301c5778bca980b19d45e88c0717f21a545ed8c04980f0e1c1c18464980b2e6439086950cea2f9a601c9010dd22422600cbff11ae1b4c4684bff8dae1bac4a34bfd8f4614c25fdc10b16a12fe634a8bdf067e03ca5fbc2a103060dd25fac17117e705540794bf18ef21e9c2988a6507f227125f7c44f0976118a5f6c3370d2a2f6c0c38b9314a60dd414887250e662fae06e8be985a21dba5f3cbaf17952f660c28bd897cb113c26a852109912f8e0e5832e97c311342288a339466037219fc69502aa0cfa5efc14d029e1af25eecad103192f6e20f841d0d712f6601882a5086e02425e9c2cf17a52f5e5d78b5b17961c825eac6950a520cfa5e9c1cd08ba19ca5b4c64d0c9210b45b44bd18d2a0cf430e86ba97972f2c5e7c671059e0b445e6c465072a1c0a5e5cbc9178b2ec45e28592979307340ea876f0e052f1e5d88597178b0e443bc46e78dce2f0e5df88669783216c1f64bbf85ca213a5dec9db0f751b9e37388a305ca25225ddc43b0ab92ee6443894f83ba282a373c6e7129d2ede30c867b0d712ed625c83ec9767157432186be9763176c2c74baf889e13542314bad8c2a2e8e2ed8648867f0cfc35e494f8d5622844a782df11a5253e45d8ba31286253c5d5c5ff0d5d2e8e45088bb1746253a5d4c67d12552e8e45d8b9f17452e9e03b8ba580da0b325d1c93d054620945ac80b3137e2df44a586d5126a061c0e2837506620b740688a529743013402049dd8d9e061c4ee4b9f8b0a26fa5cec1e301a20b725cdc8c707d92e6600e801b01e92a5e54b80f2972f0ce419d870c972b10ec38087928dcf1b9c3554b938d2a0cdc4fb4b918bb22cca5c7c38d07852e360c3817910812e2e44a83ec97130a8c5c3c18706e91b9e37186e705ca227a373c6e716f70b9444546e78dce2dec5c2c2e511192e0e05e84e308c52dee5b682e516f52e0634a89f696ff284c2c74b7d8cf6186434a83370d752dee15186d10dca226c4528187066e0dd25bcc3890b252dde2f4859696eb13545b9c4df0f212dc6214857c96df10cc2158b5c96db0b944064b6b942619225b4c6150ef127de33e89f696cf19ec30c86ba96cb07743f54b638e1a1df41d3449b8b76126a5b0c16302d213425afc0690e4a1d5439e822502160c225aec5210a52268a5adc031030a03e25acc9db137d2d5e10c81bc946f21e451b888296ab11442314b53892e1a1a581c1031605295e2f48a568937126c3434b518d2a1aec184826f0b9201a43db8624969f1c345a6cb490e092d2e18d8848969306cc5054b47904216143f54b45885a268a5a1c11b02812d0618c880a967f0a8c1ba4b3d875e16143cc4b3b839225aa59cc4130c112cde4248b35863622f254bca970ab52cce0e9858e9663106c39483a8965f06cc3814b2d83a6293a595c29f0c992ca62ec858e964f2c94416831910612c9618d832310dd2c8e0e982109643216442a8706963f237c48087f10e0d2c7638887aa8f3f1e3c3cf87068d871604361857896370b0437a8380963315ec2bc84410ded2c5e207840b08e52c56087835b06250c361ae830e85630ac415f8349061a01f2589c4cd06292c4611787dc961f08ac117877500f92c3612e85f907d92aae36f8aaa93eb01cc4fa4aaf8fe60022505c80100111fae3e180088fc31f4c00447dd8fd600223e3c7ef00111efe3e380088f7b201400447bb8f9600223dac7e100111ea63f383ec8f3f1f940044019803200223ccc02900111e3e3ee80088763108c1d843ad88460eb21d7c423075d1dd63f380088753106c1d443a788360e9a1d2c41b07490ea61c283a8874f0e141d343a5870a0e923b9c7750ee51dae3ba876a8eb71dd43ad474d8eea1d323a2c7750e891cfe3ba873e8e6b1dd439a47198eea1c621efc7a907bd01a63d48068800b1ea400247818f521e62384c7b50e111d263dd87488e631eec398472b8f761caa3bec7bb0f011de63df8a0a8e071efc38147638f7e1e7a3afc7bf0ef11d763df87628e3b1efc38e471f8f7a1c7a39bc7bd0e6d1c9e3de877c87bf1e3c1ef42d38ebe0b4a391c75d05a501a639380688e3f1c7c034470d8e4601a2002c70d00091c26384800495472a8c5574789883e1e220d8c427036127d603c89f4930b006c4c24987915e261a0f7c01f03dd07ae00f81ea81b3007406c41ed803e07b2313c41f0c4d10ee20c843a8c4b107c3124629883e18a2299c41d0a6514c620e8530872f0e0c1cb403b803600ea01cc01b00710ea601083a8874f00841d343a580420e9221cc4190871037600e80dc81b7007406d4b0b86ba1b3a13dc42704f50106011804088931084224444b8842)) (q (ReplayFast.packedGroup 6 0x22e440782a3030e2cfc45688a90faa1abc2ec8a310c9209d402f80b3017a02dc05f82d7106207240a2820b008a095c437824b037217243828751044d017e07981531479016e373805b00be30ca61ac11d019d30ce5a0881082ff05fc2af4b698c9a2da421b872096830b7c406405f80be208c18c8bab1015017e02f833706da1a5433a86b1102e1f04340863d05461bec2a78b7d0d762f4430a831b100e2d0419b867506361a541ba8bdf0d7a2fbc5c089730a6228b43d28c318422083c3a48c2f836a07ba615cbef08c62dce5e78b7280bf20a436b86d50da6204440f88230636201c02f8b418166204435782d7028a095c5a0405f90220a8c06d88170f82204c5d7805f0d5e17646158a310c9a19242168557185a09cc390870d0ef21d2430981ee985b082c007820e985706cc3f545578e061c1439086170f15017e40b87c11426017a06dc33502ea2cfa02fc2a30c9a28c4168845108c6155c59f8333060a0cd4181876f0e4a02c433c873301b5016e02f805a9853220c613c9db1381309610880ef06e9308e0d989b4984309ac35d4c1f806e083260cc4d50ab5304e00e801b01ed303e291855a97db08445f3c1c905ad2b6e21d855e80bf02cc3578adb05ad016e373805b00be00c45ad8ba31362072e0c180f880bf017c5838ba3039626c25d1c6d70dda24e24d8c9b111ad2c1e55f89470dd224e255fc6d50da624ca0e5c2a30982072c493c419083e192a260c33502e22cfa0e5c2a303961abc2ec864d065f0fcc1f88468842f2e640798b3f06662c1c60941cb865e2e641518c07042e05e426086710cda113c22881cb06661abc2ec86490c2e09bc3c883090e7e042a0e5c2a317321c7c39281cb0e66304c52044c182f20a8c603846308ca2fc4493869909822afc35785d90c922e8c13782730612083c16782d1006e1bfc0e54ba38e3e0e340e54abf85462fc4199871f0e42072c01b8a5b041e06d45f68702924f0a8c10c8b6a865f2e641518c070cd6199c334867708c62f3c10b817906e21abc2ec864904320f74260830904de01a43db8628843313c43d087250c2e1c2a10bcb990546291c59f83330e3e072e35787930bb210e4326405f865e301c5d781cb0cd6199c3348b83179e085c02f8173124e3004079815301a6054418480f9005a1abc10c85d90f2217245d882070c91249e19a817306ea03e41038b7e865f2f9c0c38c14842f072c3348bcf0cf22ebc603854f042e061c197876110061b4c3fb4761830e291c39dcc190e3e1c943c987a708761516299855c865f0db433c86810c7a0a8c37d80f3003a034418c86af06ea176419883330c921c8430887790d9e171419783e30c06104c593887d0282151408d432f8cee19e41978abf0a7e2e2a197c2dd15ce002421281f707da14fc4934217839619a45e78b8308ca118c33c86670cd6300410b832f0526303a197cb990e3e1d845d1421797322ebc60387790f221c843b5821d0aae03cc39d8c1d0612085c1974c1d852609c413a820b0b16192210ec2930c961934139858b0415072e5d78c071732072c0328173148e03cc07c815302aa034c0a8802d0aba156c27184df043a0dd41518c0588761e5c3ca87050ef21da6167869704420c2210ecc071802087434b87910ed61c3c0e68c050b1d08766038c1d0ce20c2410c8791043a088419780050ed108663b5870f04320cba60ecc07183619cc16787050eca2e8e5d18bb098371e443878bd7859e19ca0e5c1cb030e2f5c60cc291182f0ccc1ba4bd7830e305407c802d148e294c5cc8bd717f5305620c841d0ab92fee0c38baf180e1c7c39087250e1a1e4c3d3873318262f3c5fd86970ef1304e226845101b92fee5d78c07179e10ec2ae853317c719cc06a82cf0e092f5e0c38b99180e0a8c1ba83050d5e1764324841f17ad072e5d78c0717ce30045f18293181e072c3bc842d09be19341fd84688397072c3368bfa982309cc3254bfb975e301c5e787910ed60a4c5c18bfb0c9230162f4832e97f72ebc6038bcf05261e443b58b8304e6082c5d1c1d3065d072e3d1872f05262e645d78ba3089a11442998c05039600b45fd4c0f8c2e2daa5fdcbaf180e2fec3c84c0581ba03d25fdcc070e1e07940e6820a97470a4c5cc8baf180e11945e78bed17e219cc16787050f16185c5d14bf1805a005c1084bed85a219ca5f3c9150dae23125f1cb99175e301c3908be30cda1a5c5e7877897c72e643908b99180e2f9a0e5c42d09be156202dc6750d2a2f6c5cc8bf9180e016c1b683370d7a1aec5fb831b17de072c1c989730c4618845c085310f461ce43bc8bcf0ce211445fd4bcf88c60fe42324b81980e11344e2846307f22dce38587a109e125ce5f7871f0e4a1e743d38531089a271423183f909e10e4e19b8bf717f22e645f641cb8cea1a545ed86b10d0218f45e886150df61c84392854f17e1016e0e58b5b072619d401880f9011a022c02d8c071732083c32582110c3206d44b9867105a211940f780170e061d1a4b9c1b5180e1a545e487418e8e07ba0e5c74103960e4e1c988cd0dd223421c9c6ed0dd624ca0e5c675180e2fe45cc869517b62ebc0e580f301f200b41c9833d0d762e0413786210e760c2433882cf05a2118c3878b728e772ebc60380a901ba1cbc39c87790216137c4dc873787e2157a1c9cc070d2a2f6c3908c0f17b6) (ReplayFast.packedGroup 6 0xa8c26081071482296c1c681cd17c21192083c75105460c6c2608107176213c410541078546073410c83d5089e119410e858b0c92314c083820e843309dc10c426f842e1d4426087110a5e2f2c137844f03aa3162297c66d0d2e1a645e7879084df1d4426087210e1a085c5e58c5504dd085e3a884c1030e2cfc10b830585fe0c143394393929a1d4415184c11222239c3ff86670cd219e4232892d17e20e4c49b85390afa15ec21484950c96193447b85c7006e315c1074393914619dc49f818714a62cfc068833105ba07dc50541b5842206d410740af8dce016c49088bd015e25141c9852f11aa1bd436f8937129a19d45ea452f904e0e4c60280b3017a212409f8103028a051c02c89451002244c340836d066a05c45a483190516221c026807d05122d344a686f90d2a0cfc35e80f70a3a14bc01b892d11ee125458c4b4d817e02dc4a2891111ce1ffc36e8937150b2a1433686970d322d343cb878b18ce137c2304a85910e0a2c05f80b711ce1ffc5e987050f2e228c1b18c670b2616340e482070bb203dc12d80d11509319e1c8838d08be2b6a144c801122619ac33386750cee0c244a688a3127e0854552863503f20a22602c059128a244447387ff18c2253436e86df126e23540b98baf1866294c5fa8ba5148e03e40a8855b0aba00b41f98c0498c319d45fc4b49866a05c41ba4393904e2d241c980b7017e244447387ff18c2316c632c2a10522318a630c9451222239c3ff8675129a1b7c46a82a105222d3a5c0c59304420e442fa4393928a0e4c48887ff126e1bd436e88d5129a1d4414886750d2a0c6c19b876192e61af21c9c9110ffe2d6c3b08c5b16b6061c52982910726291c63080f896932514413891111ce1ffc5c080b7017e2d2449b86f50dba23544a686750d2a0cdc5fb83750d76318c0778273041d2d2641380bf016e2d24632803116760842540c36d17ee2a0417d4c65817e02dc48888e70ffe318c62d8c17830e305a631c7110e1a1c140e68bd30b261a5c34c83910f212d2648888e70ffe19d433b894d0dbe23540c3837506662d2438287030e1a1d1c0188bc983de083a5c0c9451222239c3ff8c63126e1bd436e88d5129a0c6c3a886750d2a0cdc35e86bb17de25cc13986211702082c61585310ce22f243d14c6392221ffc5ad876118c6316a62ac1cd18aa2f22631cb5b030e0e4c5298375148e03e41998c61805a2fea3b0cbaf128a24443ff86690cea19e45e7894d0ec21b7c46a441580a21052057c05b015e2cb44434c5f8c2e192262ecb9d041d02be02d80af18b52f2e3868721179602dc05f8bd30e09316e3ce88d4982302dc4b34ba5816e034c079479d85be228a278c79d04df113c62c41078d320f5401b803108721e5c3c987050e3e0b44083833304de0c2213bc5e70bb6162c3c8870f08a202dc23240af80b61b9c41388bd12420a8c18d88490d0218f41b686f70d621bf42a784c11226244447387ff015e13c425c844f18b2072413b8c1107d909de0288a4314d6050413b8ba50235316634c83dd07aa0a8c52d820b042200b40188c570c9610e43cb87930e3e0ccc0f28375184a1c1407682d1020e02c262bc27300d21c343db86290cee079c3398c5585a21c12629c6490c9a09cc627ca67087130462c38a0a89e30a8c2788bb114b6082c10880310f3b1e742f387790f2a1c8421c8c108f3b19245e382730e4113c615181c903aa073416b80b30ea208642f385db0b161c04234879d09e10866324864d065e08645aa855691f7244c1f640af8dce1a0431e86f70dfa176432486110b9e18141f184130282046c29e81630d9d016e373805b103602bc35540db809a27a2057c8b10d5e176406d89230cea23ec3f480af10f60c640e988c9189e165c37686eb123224745ea829b0c9a296c5f8842d086e0e5c3bd870c815f036c49185d911f6236c3f4823f0bfe24740578bb591922df616f8896844b23f41f640af8cea2f4434a868106da0cdc1518b7d0df60dd45fb86bd0c9a2eb42a781710e3e1e4c0578a5b0b2e0fc421c40af8e4a1e9c390874f0e1a1d243be869503aa073438281ef044a0b441078309006e03b408380af074e11f429840db91f623f43f486d70daa1b4c4648919123a0a8c0c380db06320c6c59f887b06620ccc35785d90c0617ec518864d0c921c8421686110ec61b3c28e855b176a13ca02dc05b0d55314614c821082ef00c40bb80f8989f1a5419e828d0d7609cc1054c4d8bfe180c625c90b07d9312633c8a26988f11042be4c45892a232a621c0310421310602689e9070130ee19886c880bf1474363405b8dce016c02f8c3a987f1c3c61ec1cd0b1d30ee4538c3785be222a619c173044f054c079405f901e017c11380b3017a02dc05f82d71062051461988b901660b5c4078c370d5d30e61988a8c986f072445688a90faa17f42ff805510de078403f8297036630943828b969867072445688a90faa0a8c1058c25042209c419d80310e421c0c617c1b31365089e11388b90d5e17642ff8b3310dd089e3a886b106da22b445487d50d0218f415186fb0a9e089c59f817102f2284c33a864d0c920cbc30a861d0e4225cc3bc86930d79089e3a888ad0faa284c19c82a30c9a19241978619044d1d4601881ca844f0cec1518b970e221d243cd8439006e296c617820e80bf22fc36a86d3116a))) (q (q (ReplayFast.packedGroup 6 0x19ac37a8aef85be227a335c2df11350d0e18e87d911822314468868f0d021a6c18f832110e220cc5f586a10bc217bc1a188cd0dba235c33a866b016602dc05f8bd3027e1c3c0818791089e1184264838d0a3a14ac4618c45163119ae2318469089e11441ca8791031a1c3c01881b5011603e21a1c7db118e1f6446088c50d02153c37c86b117f602cc05b80bf028a04fc0268051020619ac03e8263068600c40c2855f011e06d4108870f0b161e443b8c44f08c10d0e5fd80bf016e0d0c0b9855b0abe055429180f70ef200dc3ca843a8cd704445cd858713690d0e3908c6300d21c0c33587590ee207341a18aef06112fee5d78a6516b6292c3bc87950f4610ec2af855902e614ca5f5c3210fb2230446288d10d1e1a8c27084db09d6233436e88d70cea1d0c22cc4590f162f8e0c6803101f2022c0da82190e8b2fa4382418d8ef21e8c3c8874518c219d4224818d067a03cc07c86bd005a14c422680d51835116633a8bd90fb223044628bbd006203e404581b5060f083c10c858d08b219cc16883070e06172c3a3861f03dd2ef66308675177a2f6619e8bcb8c421aea5decbdd0e421c3407c802d18aa163a566c02f063a2b345da4b8f8c2a1aea5a7c4eb169b17ac3514b49854a02343264b2f883210742ac4b21870e0e0c2304ad98c9a296c21c4acd8e760c8434785e50d46138426d84eb150205263a18c3d1732301c0a44a858f2610e239dc68f0bca1a8c27084db09d61cec540c419083e191a39dc73b0e87117c2c6473b987a304c603873a8dcf2b6416b414981620a4c1528bdd02961b9c07a40b184321934324808d0e86052c0a48a4108721e5c38282d108a202c23a1c18d17ba1d0c30b87788e77291c07980f9005a00c432a86e7840e163a32ac64d0c9210e43cb87950f261c143bc80d30c2e1c7a224cb99180e268a144c8770f9a21cc4d1402f8dce016c0178850842f12542bd402f805e1aac434402f90ba21a401786eb10a60c645d5884c805f00bc0e5c853015f0b7c427402f901200bc0598bbd06322132017c36d10ca21a43e488590d0200bc35886750d2a2f4419b8c6106361bec35e854f12e628b40e5402f8f9621ac36a8861030e085c224802f169202bc18d828b053e217c415884d0d5e2ef430185fb1782002429f84d103ba04bc0e8c1c704b100be0e8818701f2294c5d788550f92216439287110f4e14bc144802f08621574299844d01aa2f5c59045458c261672224ca1314610a2638689850e62000400889c501b9085e0e8818701f22ebc42a87c910b21f2c334867908ca004435785d91462085c5fa8ba50aba10c401d8715165e002210bc011130a1c941dd87a70a89074614a8c16815f035c079405b80b602bc62d4107805a0742075c3810caa0ada057c6e700b6209c49080af100222f44898107042e02cc05e884901d601640a3833502e22d2418c828b110e04fc0a28103009a01f41448449129a1a545ea86bd126e147439d857c8893221c05e884901660514028828b0c7a112449b873b0afa2ae429b88fa889302fc05b891111ce1ffc54240eb904e02fc05b891111ce1ffc075894d0cea0cdc63280b3104e09be5f38c2481d7209c05f80b71222239c3ff826f18ca209c0598449126e03ac2be844111ee00dc5f6476183061c32075c51d0a7224b451380d101d603a4451820f18720dd2224c827017e02dc48888e70ffe061c60b83750662228c63180310727317407b426f904e02fc05b863d1002244c48888e70ffe19e433b892d114624fc318826f126e061c1c982a105221c7c38687930e0a07346338592872730ec1ba42178dce016c49080af020e209c45e8751042e051c5fa833502e22d246308a4701e603e4145894d11ee035c0a88207040a0e4c4968a470b260e44224855d126e1cec29c857c889323dc31e842908762aec3cb893f0efa110e1d285a0872720044898677127e2aec221828900f9085e373805b124202bc0838827117a24443ff821707261a5419b86bd0d761474224829104e6305c1078937006e15f422088f688931a5419b86bd06361d4439289730e66294c5c98bea87271b9c02d8921104e02bc08387ff122222f431e8217072624dc4a687511002244c39d857d0a7224b44e283950892098c18d831910921304443473b8852110447b84f1806e2e3a260c53d0a6e01f40268b428893244447387ff0e221c34390852f18aa2a5447b84410afa147429c892d089a2f8c51343938ea2061c5298a4701f200b45fd8291182d085e40089130cd219d433c8677179e253449688a3127e18c410b8a47030e24dc137c53912de2a943664217929a18c449687510c7a24443ff86c70a7224dc0c38baf0e75041e41388bd128a0c6c42484c11222239c3ff8681020e02cc05b80bf027e05140228b2d042e221c026826f126e0e4c4a68bd1066e2fdc6314393904e02fc05b82a31002244c48888e70ffe0e4c03e826318c600c40c1820f01ee078c0688a80872714f40b18acc84df02fc05b82a317b2305c63142178cf224b433a894d008a251418d8849165a221c028804d042e24dc29c857d0af6125422442178546130448888e70ffe2f6460b8b4e820f209c45e89450636130448887ff0ea2041c33a869517a20cdc10b8760820f209c45e89451222239c3ff8393042e0a8c1378107043300b40ea8210820f) (ReplayFast.packedGroup 6 0x203c45880eb116a052c2f085ef0d4200120a5c0571062015c458802f101e1a8c27584db10de229c169868104da26cc17d88af0fae052c4b78aa6829722bc3eb85390a7a1304072836303ea0b72075c8a7064a21bc1938831101e061c270855f0d460fd42f08005982202cc05b80bf028a04fc028804d020600144d940db8c5e1982002c6810366001417d408b80ae00bc453880f116222b445487d5054617943268c1b00ae203c45888a7115a22a43ea802f169e1a8c27084db0c2d019e2708ac680af00bc02b8b1880cb052c0aa855a80b31cd43d5405780ae2df402c406185aa098202ec17301ed016602b873f005d015e01782d300b201742f2832100ba176434785f100ca02cc3508aef00ce015c5ed84170fca20e459788771202245407580db0289015e19080650d1e01742ec85f101661a8405f85ef016e1784577806717a611641b68061089e022c230858b071a19cc39d82ff0d762a3c28e852b0a5a02c410f805700621c0c108872f0eb5087e6318b1f188e1f7a058c27304d6082a045c5f106060b7c60b882f10da1f4c44a814505823102033c6690cee2f8c23082df113a0e34448886d0c6216d4160865c80cb01742f785e10be21a3c045846308d21d3c334844f071a02c420d841f00ca019c5978bdb0b3a0a22058c463089e1d3c6038b990f16087c2248c6117f60f62045c6a100bb1a3c351831f0642138426d84eb0162022c3a1805c831b09ac3c4405d980e2e6461e8beb15b2063402e87458e8a1e2a0c6cbeb15b2301c5cc836d0fb62f6c0c6428988920a244808909122a23ac48282c108822aea3edcc0717321f6a56ccc07173219d43edcc050e75022e3a1808a87b31cec183ca410296291a045cb9907b60f641b68c3d0b1a0e3439d8675177a2f6401880f901160c1a39dc2df113e20bc43688a511361f4c44a889116360d542608c4688b30b7c44740b186da02c20a4c29318bd02c6540868f0d4613ac26d84e10642052439d4059805e1a3c16980b10bca116418e831f0642234441988710bc217bc02c84b9089e1184231838d0166230c0a2813f00a2040c5cd84c90a3a311c466852111ae085e31686c680b31f644628b210f161cc410f821700b200c43a780b7017e1c145e981b50cf21d6e0458acc8e9f00c423480f90b1612d60458210842f2c8446287910eb61e2c43887d913460ab410c8217016e308c382421791a223145908c6111ae2fec10b88cc843f2c8425a80b7017e1c1416781cd043d12d6590846308d22fac33884510b161c1410fc1e5043e06f222cc02f0d4202c21a1c7c5106a268a159cbe70b2502c6017868f05a61a8c18e831f0642138426d84eb118a23043ec8871106623343a180b111a2085c46b867508b1085e3ed88c7042e0acc214844109e2230a159c57d15720acc26042178d02085c2be857b0852110425a88c3006e29041e080d10742122a10bc5370a7a2e6c0288b4281631a3c18e86a309d6136c3a184e1119a0c843ec88c1118a1cec5a489b5036602c41498bdd18c2052c0a788d71482312446188cb0a72085a169c343101e22c401782d30e9e0db42f288b90dea1b7c45a88bf0d421a7445688a90be217842f78ad9017a298c0bd8177175e2e542af4ad9915a22a4418832b0ece1c2c5d78b0317c91d3e56c874f11712b6637a86df116a22fc2708ae48e9f22b445487d5187a2b64351866d0e9d2b6661e836d115a22a427784e10d3e136c27588b50dc222fc617829b03a62f1c108879500622b62617c32b0ece1d4c3858655975a185414982230b950b4e32a8343114e203c458802f0d020c9c192869d0d4220c443785e50bc217bc45c8c1105f602cc0a28051027e040c02688b1017e02dc6178005915a22a43ea88af0fae1c3c002879105a612e422783ed099214743398675117e18b455286ce982322b445487d508c62fac22784510f2230bc3874655868600bc45888a7101e22b445487d5064a30f432a866d0d3e1d3e345868d0b1a118c00a83911821195640786551172229c35184e109b613ac45a86dd04db22fc3a18c3d0cea22b445487d50ea22fac13687910ef21c3c4d9874f0e420ce435d8623187d1d3e0b88ba484db22b43ea89b3188a172c35c86bb04da2fd4111874f0e41311630f8c3f8b0a22da32ac80f114e0a8c32688ad11521f5432a8c1b8cda1a7c345868d08c2118c00a83f1016e30fc3c846558d361a0431e86fd0d462d3c26d880f114e153c45688a90faa185e1518649043230f430b80b708be1c3c51587908c2f30f415182190c9219343a88c050caa10e407987950f3605c43bc86170e2130161c68a41148e11940a58be0868700bc1a18b1996822c625f5c39503aa164a58cc31d10212b3606e80f6868700bc566834316fa1cfe18e88c886870d0c58c868f17d60c843508c050e7e02fc05b8b2f183530ee3ac82ac98730f7c3d74c1b8d422c8418f836d0d1e17bc57786df17c62f4c60b830300c31e443ad870f0036007c02b8061055a083a181c68f0a422f941818a8e982f0b7c4524be385be2b1239fcb211732118c23486710cd2113c22883fb17c62cbc5ad87910e7e2fec1ca8bd50e1e268c085833d043e0c22602c5e117d71a3c35184e116312f8e1b68b99180e2fac37a86e11212251c5f1878a97d7301c5cc836d120224cc3c586df12722f8e33a8be29633)) (q (ReplayFast.packedGroup 6 0x197618f886c878b0f141e3c2f111410f166888d13078a25e4436831f1a32222a1e2cd110b8a14442838d131a16134c3e98895078a0adc16082c902c6015409e43c586622b1444d88a50d12224c3e8888f05de0bb4406884f15ca176454786bb0a4214a4308865d0cc210a42af8185078a11c41e38891006e0f0c1fd82d71346072405843c588520e241e287e5112108de1a482370625346618782390fc108b6116825c9a2f13ec2858b8a9a17342c687c1c70fc1342e685886d02623414451831f1a1d345618f888a9a27228c3758d009a23144427f8b8a9a1f0c544454d0b9a16343c2ff82850bfe228c2ec84d30d45343e160813b04ba0984686c1bf0fc1342e160813b1a1a342c12e4d0d881e17e45c58b131a1708bc3f04d0982260c42683c5d1061d34163758d038d5634063548c8d0a0217dc5c54cff819a33f616b8cfb83ba1f8267cc0cd08e533de05180dc999f1c9439980dc999b2c441874ad1806e03da0c5cad103150a0e14182dc98e318042fc88fa982310646084c53803e314a615c03118e12f866038c2a86070d3418147df870e1f7a5bbc1d316ed1d3e1c2874e8c1f0e1c5f046078c0e0f94307434197b60d02655c4191955314e4938c5292e710744b9426d924e09b2615c41d18550c0e21383028aaf107c2ab4c938706333a5b7c41d16dd319633e8ccc98af107c62b4b0388322c0a56ac41d18c918be00e862e8d33107456a41058d3204123cfc0190f3d2d7620e8b5c8e9f10743a74c898706324a229c38708a52f8600e8be0868720e41a1405b83fe016a2ddc601191102662dd80988b6700a42d94b57859e2d5a4adc6df12b52f963498be4966300845984a37974628da4fac06d13e933d606687dc989b031c3f54ba38bf631324d8cba3136133ce37589d299e321e41f64cef915e0fb2676c90f07d90ec601483b0875f00a41d748bb96f622ea675c44f08a21c3c3c2879119d30e942a24ce78546082a672c6e31385338e119831499c317ec3544cdf922e0fb2655c645195533760df823a973f2e7c49e4cdb861e08bc4df474f8a4a14843a74cd9804a00a42434cd789a61aba1d6c0290759335628a86ac99a70e6c2394cd1886606242af4ccf87160e3c4b34ccd8a4a27dc336847899970d743644905850e241431c48eb91d611c2664c3211065331e01583cc998b19ec19c8cc38c461aea660c68916cd32fe0ed87ea997b076c4dd4cbb83b61f8265cc40b073d131e464829f10f50436263810c996f076c505495b86aa256a65ac5e50b1d32ce29486bc996319ec5654caf87c210842118cad873e0f22655cb030c86172a654c16101c9329e2778a64907720ec1f64ca5874619f42ce4ca3891a14143834a39921e28e22dcc5b9075616c2650c423084a122a64fc0090f8e1e64012848a993b1ea40044c9b884e10943634afd8bf22bf264cca7b0d45325e26c85210ab530de61b846a992b0484092855e933b26742c94c938dfe32463bb8396991f1d2438649658bfe25924eac6d313a9323628a85fd0d5d321e0ce8c86991722bc4aa4c89857a290a643c18f00f93216247848095872b0c09f4c838bee1aa2640c08718ff02243264c7d8a721b743634c7b811202142ae4c79895a127c00241118222134263bc0bd14c931d615e865c98e71c2c3d3853298e3061407b4c5f89a6317a551c5e50b191bbe0c382d389c2156a04cc4ab0dde11041e88041012e0264169857f09962a8a071c49101c531be2f081cd12cd31b63088c6b8bca1922634c0b7017e1c0a633c0b50e09266e066899a98cb149c28f89a293db12944f64c6385b21212630c3390676268a62fc38908e531661d1867f0b41315e30e8615134531560bd897a988f03e407b80b701b931160598a9698830e244de40d98146036260dc67b183530fe33e861914dd30de1c4858c83ef07dc16e4c2f88621572071c48701c61202611c6030d5d038e0b380e2983718642ce4c118c862c0c34886ba980b1c7c38d804896a71a445a94bfb889a11e25f1c339052a0dd25ecc4d314252f1e05580d8977b18645b386bf0d222d725a9c69313451f5e2c9802b0fad2d26390875d06592d1627e846e96331a4c35c4b03886e2d1256fc20701f12b664c48a78958f17a43244abd881e1aaa55dc4d30d552a9e2fd83ec934f061c52349a58dca2d4a4b7c5050dca1aaa482c5cd0d5123ae4d3846e90ef0f8c1cd47e5806e0f0a142c88b0d1e228a141c283050a1b223efc669089a11442d087030fb71dfc1d242c784fa0b1a343ca2114150b1e0e1823a856b0b1c15a45b38dde1a1c2d985bb075d1f5e1c483ca8eb70b94451474f874a1cee3be878a8e53167c2ce81e90e520e92383c39b08d502ee01680bb01f11a7e2f18b3288a7114c22a89668c5f035c06a87068c2f0e5c3af8714887f0b0c21f8abc8983032c16b44598d461a2c346879087b319f429286b886070a1c16089e90c5a2b7a169c6ef088212ac2c04289817a05e4523426d8c9a192421b842d1349087e270844d0cfa149453e847b01d2156a100c1dd136907d633d86490402167a0a5c57d078e15ea02bc18709c2157c23083f10875001602b8c37000903ae2f88b32811701340a2400580ae203c45888ad11521f5401780050cda1a7c345868d0d3a118c23080b7017e30f44b4400580ae022c45c802f114e0c9443783271062) (ReplayFast.packedGroup 6 0x1a8c274895e9637176421084270cc60b0458d4ba795c2176448583e716aa2e8c6388ba7122e2b16463858f0392311c5628894988f27a448186dd19352e9e48583e715c22d545d18c71118e176446c8423082e0fa421083e10d120c9c41d8c3d0d462b0c2c78cc50b1a07240ea838913d2260448188fd14f2117c4768caf092a0f3425688ff0056206407a87510c5d2d562ec8b1b966621e258ac1c503f92c360fe82dc95ff0b9444a4ae190b62b761708894958b0f9c1f4842507c2109c347868919de2c2c48b4ac3920e16143ba4abd864a21e253ec3310d9d29563698c9a8de31ac41b4423d80f60fa411e81c7047508f64f9823c8297216c344859911b2105c1f383e9084210941f085c3064e260c41d88fd198a163c2c68c3d0d4627a40ea84d308be240c0a58577092a05ac0cd88ff10321d4437849e194f227824f9c22f0ee927a657c89e191fa260e1f383e907c20c9c4afc98110751e3664d8916847b01ec1f481c704791c4e280899088b3071c18743178dca27aa158c2af000e01f40878ac2855f161407d427990d6218c4c7886481f7001c117898313c209e458a82af0e2603ea157caf30c02097207dc983045e09e458a830d13c227e434d87e5062e0abc0ee825904be0b9414585d9081e101c37b82b108b2247449d89470cf61a2457c893301f61b0e0b5837488b31164491894b0f1a0dd40b5814501f602cc361893888b31a245b3891b127a1e341ba8af902d603ec49842b1919e235c66088d084f309e4157c22f1306001c15889e884f32784003822f130628844f989c904f20764157825f021e295213cc84f04f2257c44f427983fe27841f789f90fca001c1178983036618f40ee825904be2e9c2ec840f080e0b5c1878315016604a4063827905f611642c746c389c2326222cc1d5112e11642288a7d14f2226c361889088b3223c3e8870f111e224c53c845911221384361889a93c30c5c4f040fb8afa160428e854d151e12544918a7911f103960fb80fb01c92a4e1c688908d8712ac3614a55881e0502389c33114411bfe37f871293f30c5c52a89f9134231c44a249f9845e260c4fc4a5594aa08bc4c1830d062e228c4d089f894ab08bc4c18aab0516070452a4a85871a1c045424a55862e08bc4c1825f0bb226844a686490c32161449f42bb94aa0282157c00715260aec1574aab95ba0972553c9430bca25224afc22f061e0c540b18983000e0c5c579895e93f3070412f49f3845e27a60e0825893070c5c4c149a18c062a9a4c1c05113c1257e12e860116191f960ee898084f309e415883688e8317942cb46f18c5e03ca32ec6d109e32af43544405929624d436e8942878b04fc0a1809300a90de627e850f17150c5e08989f8860702dc5aa418f8d26148435c863f0ab10186381874080bf017c1bc818f00c20f12116c74f0b390186030888b063e3414451418f80be1f4c44a8c87031e0adc68288a3045a21b416b81350fc20a161148258845b018468a4139811e2bfa030c7d3112a017c09c8c8680bf017c3e98895045a0b0467988a306062aac4528689080a2c6c44d8cff112e2be42ec831700c20514028828480c304bc0304317862e1f82202c303045a0b0402f87d3112a0d24026814112be044c30085f91715010e02180a086070bb442782ef045a0bc4450805f19fe0012142c1131a322e2a116c86d1a0a228c2f882ed1666213a09cc9f30fc1017e68981390342342c285805f112a1f4c15b82c1059221b418f80551116043c09e405f8272068437a8d1300be225c269838105e20bbc176833111422034427822d114a2b143448ae50bb21aec3088661085211042788890845b04e437a81a10702345c68987d3112a2aac31689e911162b842fc865c8273017c44b8d130d361f4c44a889b0272229436f822d0de20d344458285080a2be418f85d9060621b2202c69b080a145c26586c68de31b7c1c08c870c6a1b3426584050a2d08b63e988950582260c68a886c827304e40ccc2ed109d04e668986891136066417888a100be225c3588ac509a62b942ec869b1a1604741b687d3112a224c3e8888f0be217bc2f0886d058204e468e897905de1e44198880d0ed62a3c35d832b0a521844330842905ae157c0e4818519f6268a09cc2c109a605ac64381390abe097421482810cc106663f2889b00be225c68984d30fa6225444987d1111e2b942f085ef045a213c378816b0332321c2af855b101a098c29085290a4a2d743c580890e62311a116c1df04591bc668987e509a61bc4450805f15ca17bc685836d13420bbc40649a18d36225c44d86b1158a347410f84d315ca178434488930fa2223c688878b0e6226842948b5d030a00c462349a18ab61af40c289a09a3b12e45f285170206104409e4d1189a6226c57285e10d622b143448d1b0a42344268dc6bd04ea1ae2688c6b1158a134c57281c9023a224c44787910ed633ec2f8832a99f71a244adc33d01621aea3f2cd0b05ad1ede01880f6845b17c4436405f9a16344c688805f045a222c16b831f078b33ec436423780d21eda116c37b1a31067601b889080bf344468984d30fa6225402f818f190e067409c812d056e08dc445895b114a2b9418f85d9045a21b202fc50711363444689869b09a61f4c44a83c5155618b444582850fca1a8c2ec86610852017c2ac47e58582)))) (q (q (q (ReplayFast.packedGroup 6 0x156a1f3cbd90abd0f86008898480e32b74038417f886e05fa185c70f0f090b364c9848a80e301c442d41fb874611e2038c89500e207ec1f383e907c20b7c463831d064a33bc43c89f30629029e1c8858c80f70e242cb407984e2082a038c3e700f2046421381fb014e108406383e907ce0f842128cef0d3618f418582d705de257c30580a703f607fc31e807b00e2231c16683250845109e21080c707d20f9c1f0842519de0b5c213830e884b0f9c03c82fd023510861f380790842046a062c7090e5a0312210c42116361092213c07b07d2109a212c425061d109e0df895f0475109646381fb13e62af2210c819014e07fc31e807b00e20cc41858421118e0b3405382a303f60f9c1f483e1064a0dd443c81791076257c16b812f04b1108e43c895f04b510861a3889483f707ec44a42db824a04842ad41fb83f6278211ec5d9049507ee0fd83e907ce0f8419882db122e0cdc677823d061d105e08e811883f7244c44a81fb0a9e2bfc48780a70546236420b83e707d2108421283e1084e155458589170cea108c40c8b3f02d605c40c18179107614342bc878d11fa154c47f849511da00dc10781b50cb21aec324864b0d7e1a4434983f51609196605387e3082e19623c6c0a70fc6105c24f86af11da176401b8649041e06d432cc6190c3a323c0f74553922622540fd83e107ce0fa42aa84231032029c59f8179107614340c18171084e1094585891714262bfc4878895014e2fac33a891303f6153c15188d90fc6105c3248c3d0c3a18bc3908a2718d225ca211c1fb014e2cfc21184a3093212b447e88ff11da19641c685530b191dd60908c0a8cb30f9c1f483e109a6143453281211075108e0b583e707d2108421283e1084615e447f84d30a1a141441d865911f9108e211842501bd15564578913112a07ec57f890f014e07fc1f383e9084210941f08b3f02d60c6c41d850d0af231e447682e31032016c2aa8a5c83f70b8c0538903054610942138819170e0cc43678aff014e0a8c4818819170e0cc41b6863d07ce0fa41f089170df60cdc6778311061e01e435586a9190e2c240fd46598242299202ec0d700b9154e05385d90bca1abc48942db884a109c36742cb987a07ba129c1c103c107ee12982d68297070c0fd40a795fe1dd416584270842052c48585530cb6197c05382db120620641458425084e0b0446389dd0df10b6e4898abd06fe231a053c2cb1226109c210814b1216154c32d86f5118e2af40a5890b0842109c2a9865f057a196c37a88c70eea20641658913121e0bec05388fd12be260a053c4270842052c485865b0dea231c3c6865f057a216c36e89170d120a2c46c87e30846105c21280a711fe0b6c4838cc519420344240849511da00dc52080f717be060c0da8c690e410b6e211842515660b6c24540a78dea231c18e878d057a216c36e89170d120a2c226865911da2b0c2118421043219cc623820b041e07340158b55079a029c4bb4c4783ce2d5405380ab060603d435082030b1d2d5646c87e30e471c243914659806e083c0f18ab3120e0e8c58042cb8aa6052c4858421084e197c32d86eb0da61ba44818917118e0a2c16588af066e2e1c3ba88188597154c0a5890b0842109c32f865b0dd61ba448188c70516196440c818706ea0cc444a8b5500f601c417082ca96ab0c440a580790d5e2c245aa46598296242c21084270cbe196c37586d30dd2240c463828b00f601e432c833106d232bc1ba477585c6225232cc4270842052c485865b0dd61b4c3ba88c707ce0fa41f088790646311c41d45538aa6244c32c814b12161ba43544ae18a1a1ab232cc55315c2326c32c889494ab1b4c354477594421dd24f4c45f0b251f9e1b886bc8cb3242c4898a55122e244c481836d02960f9c03d807900e20fa41f08659115e0c6c19b883b12be0b5c4c082e305c220640d78b87005e0a2c09d89708cb3052c48587e700f201c4354865912be27a2657c18705c6206264dcae11216154c489890306da052c1f3807b00f20fa41f0887906320c8c677883b0d521abc3698c471032061c643833106d20dd414b82e110b5321e03d807907d20c3c188823b161206fc16b4c4780f601e41f480c705ae0b8c1b48cdd061d154e485855312062b840a587e707ce01e403883e9084210941f08325063a0c9c43c8cef10762d5416a8b0f04b6097c32c813b026a15f25aac95f05ad1e3633a878d0dba245a2aac1c91301154e570814b1216154c48b855516a92e9e0c4871096ab0f9c1f483e1064a0c7443c8cef12be1f9c03c807113d32c3c12d45558cb2326a2a9c54f15c21a6c1b6814b1216108421386b10df21984487832510f20af442d855312be2254171881912d62d6a2a9c3e907ce0f84193883b064a21e4145868911b21f8c2a983750672257c4c089e911fa17bc2f08b5d05a5154e344867511b21f8c20b8371030e2a3c4fb86bb0a42154c2aa8ae50bde17845ae878b198a02c4139877d0e2e0ea40ea858b041e0ef401c4ae193c22252562c1d30415278616f88c692bf07743ba414b95c22d5457f8ae11636231c485895f0cae07fc2ec83e7174631c42c781c913c2241c562814b122d27862c781c90b6a2784476478d8cea1e3258dc2df1129257e57085d912162e9c58d86df0dea1bac48b891312061a2457c88fd07ce0fa41f0858f0392) (ReplayFast.packedGroup 6 0x20bc3808b931116031c16b80d90662343206cc8970a4a036467f470185c620bc38088a309530c7419284a88e030b8c41787010662361406382d71a1b34341874aed81023012396c8fd10d91c061718899112e213c07e80c70e5a1c0444e83ab15da33fe449888f0fa21af435f86910d260b5c15981c9072202c43c88789174e2cfa380c3b3018e0b8c449888f0fa21c042494c398b1e164c1c8874f987217d2380c5210d36224c44787d105ae07242c785930bb20e4435786a91a261bec2e2863d0e9e1e4438085a10f5a07a42fa8ba7052e0dd2396c2e3112e22440638d808953355c44544938d7a1afc33686910d26188c30c8d4d02ea34fa07ec2e311360b8c44682e30e5a03f424984a9105e060444c85250ab625ec26988a31a620c8c4364cd3854205f41ba4ba782ea2e9a4e4c32711451cb6171888d01fa0b8c39688a3064a33fc436472d81fa144c06484a701fe1abc0a2841319a51c264e4884c86170c2c1d340c3871a2b4c5258461039a075422887090e5a030a69fc1890e222d4c5ba8559178f0fc423040fd81fa2ace171889a944f0e4452c83ff0b2d1cee0898d46831702340c540fd85ee03f2395c6a90c062aca257c5fb10d903f617180fd1119080635788d4820321c410082d6802711843c5801308a21cac06140fd8202166417180e701fa11d429284af07661cec19d83390fa2223c4498897089a289c69f83a716c61dfc3c281890e6a2f1a39dc0fd08ea12bc08082e30e7534ee0a286af0826015239dc3b30b32225c23a8d3b1a7e27dc20d83a70d221a4c39d877f09be1de26abc9e110d9352e0ee89be8caf276c3e3449d871a21d2080c2e3113a0b8c44682e301fa213c23a83b1095e149408082e301ce12741b888a10fa2225c6a58d5709a6228c55d855d0d5e1bec2148cb90cae0f3224ec0e701b3149423f89f718ca19b423d80d9112d03f617180fd1122127444c40fd81fa360a6c2c3371115360e17188971b030e341594d7f863622fa6bec6a90c0617ec6bdc6ab09fa0fb26bcc51d06621af26bbc0cb11d527e627e89f89aeb054c23d4bc7978e350207dc88101f62ac246eca2909090a6614c88dc9ae710a42af4d718a4230626b7c3950b2535562928d549adb1c0c6b5c74703d535a61d183be9acf1aec662861f16b93596359859e9ac70c6c45d4d61864e212a6afc32310fd357627889331ab717dc5004d5589c235526acc44d03f5244e03f89129aaf13846a54d55951e354e1b8855a91bb31ec1084387870a0e1c46e852508f13546042818a9a9f145466f4a35838607f241bc3a3106d11fe00e802108fd036620d8385089a149451a89f70d7e1a44349862301b2106c1ba85551a9a0a441d1878881b305d40c48b530e4a2f3c39980d89a9b0dd42aa855d05422e5201ec0230079352e597833b0a4a2994624855b01b206246a4c731172d07160e282dc83870b740e1830e9a8f140409f41fd85ba0c3c13e81fc9a8b22d46a1c2af155d35062ad855509aa1de25e3c69113ee0cec5e386729a7f14945fd4b6388362d8a69ecd3310f534ee1c28c6511b91fb600e8021153e1fb239dc52513ee319452c85590d221a4c1d383f10e7529462718a5115a602e40608d39839a1c1269bc70d172e0a441ba4d3589a634c669886aa9a670abc3ee4d318d5e17fc37d4ad3871a2b4c5254d2f82ea156a696c327124134ae03f807c9a53346c3c486b883f307e41ac82dc97532ea44a54d2794421faa692c58307d9348e29f86ce98eb10a41e145b78b6e31d21a5c49306952aa60358008934b21fc2d4c5fb07d9125e24b8539134a34542d48aa89a43171456a403d807a01f268fc5470d9d19f6452867d1131347628488d89a33233c2c289b491ff1aac27886a9109623fc4444d178c0614543574d158daa1b1a689c5010a2a2e2a676c5010a2a33b2688c86d0bf60de263cc4ff18f1342e36986aa9a0b044c1f64cfb86ba0b72212c45708461092679c3c919bb0e641f64caf99520b72650c6af1937143c647c4fd19bd017e02f889e990f10ec2ac4c798a220fb2623c1b30011302e31683ec9637110458d4bab80560f2a5aac6d50dba251258dc6310b6a196a582c5850f752bfe06880f695e71b4c4cc4add8c6a01f2561c9190a1a20f255ec9390a1a212a559c6ab0bf614041124aa582a603da483c90710e129865528a6112992a9636886db126d287e6548310940314041f649f98a1e2e6a4f9c7ab0a65278615787e093bb157c25d853293930abc3dd4955855e1ef2038c07112a90ac603882b0855f01c415740fb80e203ea4d0c0711341260e03889f8856b01c415a496180e225821f6c07107d90d3e038834e92ef01c44e4495f80e22a924aec0711401245e0388af2856f01c415b415d80e20572489c071143d0d26038834880fb01c403e490f80e22572485c071055e0022483c071055e26d2481c071055e282a47fc5010bf6337a47eca210fc123b6573800891b32b0464e48c780e2212c15787bc915f13f42878cec8c770a0431d48958b0a1f8243cc40b0d5d206640c88ba90b719ec5cf481980e20abc4df4041812e01023f1c389079d1e362c1893e8cb30fd41f885948c17247c4238513129115562ad83f30ab9154e2e3858e884f1cc406e44259242212428884ff11f5108e28984fd0a1e20ea210c949110a2eac4a143e999ae)) (q (ReplayFast.packedGroup 6 0x3cc07c8c7b0a4a03743b7c0ab0edd1ace05586728c8708b40c38c1307ae1a6c312c33b030e0c0c60a855b0abe149431280bd01e603e406e80891a9118960c3855b0a4a157c181833b066e189404480f701ba0cb43ae872e8c4b061c60a833906760cdc5a443db9bd6219a1ebc3d7045a061c34d8c1306ea0f6c31282ab06460a7c42246259ae2366427184df106a2ecc42242ab830e35c46cc8b210abe0aac2168bb287b708b40c3837507b60916122858e87b718f4116818718260f5c34d82ab09a6138c698882c8557061c6b88d9916420aac697855f1b3a02f44dc832f01f20eec5a843d7845a0f6c1eb4595853e2e1a1ebc6fb030e304c55d818706ea047434d82ab052e0a7c5698acc8557061c2ad85250abe34bc5908d9d1ae20dd46cc85950d76190c155826b1a6e1c843be87310eba0f5c01b8de306590f5e6cc872116422d441eb83f10c4a0e946f24595964219b45e38de887b70f6c68684df045a061c0ff863d023a36641ba8ded1b3e1acc122828f179614a42ca845f072a261407c4bcb9be22f2a6cfc18706ea366426984df182607fc31e8def0d7a1aec294826b12c628b46cf80f89bdb08b40c3837507b634340ff863d023a37b41228a789be30e0c2ca4ded830e0dd46cc84df09a6304c6f786bd0d7614a42a8826b12c628b46f680f89bdf1a6c6f48d3110e5343611683db15a634326f5c2e1114134360c38c1303fe18f4566cd9d030e0dd42ad85250abe34bc6b88d9906062c845a883f1065e118405f866d0d7609ac38689850f131cc45664713991a0fb21edc63d045a061c1ed83751ae237ac6f784d309be1e2428e85290e261acc686471390aa1f2442c863d023a1a6c3898c219bd230844b14def9ae221543e488590c7a34bc2af8d9d0cb22d426f5c22d030e0f6c6b8837510aa1f2442c863d1bd6134c26f87890a3a14a468686b30e270c6414788510e26268a686cd3110991e2626f88550f92216435f86bd04d61a4468687889bd70dd442a87c910b2047434d855b0abe14742158deb06320a3c4288b6f0e271c4c2e28c8d178137ae69782ab0d7637a634a86910d260cb46f3c76b0f21367e22f8d9e9acf0c6445d4bcb982a157435e843b0d2235043ca4b5188761e543c987790e3e1a445e5473d852e2c8a1edc22d030e3054609811d0d360dd414b82910542379c26f8deb1bde14a439287110ece37a41968187182618f434d8187182a14a438f87ad07b6042e0c38c150a521c9439e870d0e621c842928d711ace2fa40858b51059e037463480f29bdf305431e869b0aba10ec3ca87930eba1c7c5ea832c9bd708b46f3818706ea0a5c60a811d1bd6154401b89a71bdb117c1e14deb8d3637ac35e8695065937ae3b586bd1bd3134c3488d3110e62dd26f3c18706ea0a841488c15182618f4697855f0e3e1e4c5698659087537962348a7518d10f6e1ed85f50b1d378e5f48acc801b0cec0c38be30ab6157c1818a5f0a4a10dc5cb873101ba03dc079800d13092ece1ba82a7176537866b38820845b03641168ddf93ae2022116c0d9045a0cc419b880f09270c3c0e387ea845b036440f87c11026205c34d8a95168e08b42494b6596ca202a6eec80b13b61faa643c71116ba1e6c6434ddb8bd6315a6ecc6031735375e138859e9bab11a42af80f901120cbc1dd843b00761c643cd4dd3871a230a6e2c4df1b89374619388408c4318843c54dcf805a03e26e4c6ab09e237226e6c2550629372e6a188409b932b0428c4dc794421efa64ecd17055e2ad41888113193937161c884689b870a9c1ba4dc189be10b42af4bb397c60dd46a68529176536fe697860f08c536f668b8d049ab7356c3544dbb96a6268c62b85ca982334bc608855e9b73261401d80d30dfd36de38a803a9b6b0aac35d4be18cda1a445f04db38d26148435e4d538d2614846a986bc92ab255444448c791120c9c4634db1987a1a7433940d981b207c617188a483b307640f882129b5f1bec6d6c5fd1b2536ae18d88409b53227444f8899187e22426d3c60b19fd369642483251059368e192886c9b4317a42188b2a8b2f117c2cb4d9f94261652697c5291a5d0aae1ba855f04d60aaa6cec18906ea023c2af4d9b849216326ccc41f083a1afa6cbc3830b25036617980d89b2b0c8c4204d938bee0fb26c8c32710820c9443f8d45863a351206cc0d91565363e43f8d8d93b62aba6c5c327105d046618781190629189658186250f121ee421787109b130c744284d87929220661938819108d28161928a0486d3221c18e886e81fb01bc1b440d981b203f40658d8388e236061c482b29aaf0fd43a74d4d98ae2d4c35d411982c604625ecc6ab09e21aa428085f70449165e5ec85969a8f0abc4e04d3f8bee28da06cc2f701b1340e672889e94a31b8c68140d985c6223417180d9109d0aae047806918221d6415540d994a203624f2c1dd13c92946171889714a2344e1988c399b0a0c8c3964a51932e14a40c084e30abe224c44787d119a62cfc1ba8d3705221c443cd8a5108760e441fa858c845b14842c9838d072208b435d8b671ace187c61c86b383120a741ba422d8d221acc1164d0d8d3618642c78c390bb217cc357879109a62e9c2ad4819864a221418e881899ff34c44424c2d863a34cc4584039841e30b401c4b93864a26ea380c9db1561036617180e7109e) (ReplayFast.packedGroup 6 0xcc408586b106da216407c800f001a134c27186ab0d5e20ac37d85fd1a0e044c5e0400d830e00346ea4c4391460b844344be18d62042c00983310926061c60981c916070b5c0598187182a061c2e3833b06720cdc5298b5b0e421d740e981cd065a138c6df449386da0364249472d83a6202a10dc33716f60bd4172884f0662074c396401389c21a240858013030e304c10d83250556177e0c381c905ae02cc2ef421b8026042c0e48325064e0cdc5818be1043530161708d8497c3116c5b4c2e10e112c0e16b80b306760ce427086891aaa2d6c529830317b627ba2efc5df01f12b4619283270e11004e270810b0d620db406c8813102e2b941938d530b1617842f7801308d1285e1578c4d05ad177e1038b8682171ac41b6810b0bbd27be00e8cce8c4b07743dd410b8d620db408585eb85ca0c9c417832510da1f4c18e890b16f5177e08580450eb5171e05f8dce8b6f0abc3f54209988e31a2085c0d9008a1be408582090b6e0c9410f45b793ae061c60985b709c21a240c3833906762be45ed8d5516420c0c27086248b6f0cdc44385c7117a138c48188488413082420e8187048a0dd220ec325104d08260ff8209030e304c10f868909c20aae35e8521083a2c845f0421f85c2228a104c8130f82209c405868909c22be42ec8a8f0d7636746a98d2f0c22376c41185b70bde3782085c0d9008a042c155821f13de0c9414b818718260ce419d833111ce244445185df0bd600c46158b9d041117ae19b88bd1222239c19c833b0e2217ac34f8b748bd70a5c0c383310606157c2ad85250bd60fd41fb8a170495177e6b88b691b8208442ef80311345087e19b821f10d21e26428832708b518966b8855f15a217bc2f080890f121e2a10fc21f09c60c9c2e3c1871826189210fc1871826087c2e34ad189c21a246b885dd1346244e2f086a28bbb17bc351421f89c21a240c3833906762be41b78bdb043e0c0c5908d710abe0fd42ee8c430bd70ce419d8b970e221cc43cd80dd15a210ea2eec5dd1605171e0c38c1306720cec19b89111002221c42488a3117a0cb43b389130e490aae19c833b102e204c3e0882710121a242708af906e20dbc2af83f50bca2b4c2f082110112321a085c0d9008a1be4602810b064a21a414b8b868217061c60985c70216138c19382aa8b8f21a442a88590d12138435e852117c1042e2f58b8705160a8414885c70215308618e88ba8217061c6098d9918421aec308810b063a33f445c410b830e304c6cc8c210d7a14a4392876711ce0aac19684df0215171e17e8b8705220a8414581871826366461086bb0d7a184429487250ece0cb42e38cfd11c5171e27086bd0d762e1c14882a1030e304c57c85c716ba0fd42af4cfd89c22be42ec8d730cc1308634488e70556137c6f445eb830e304c5c4886910aa21643448af90d7a17ac2908bb2980b205c40987c1104e202434484e115f2354c35d8d9d1a5e376c2e38ad30bde02c46434be19a5e36d2022c045038608b6172889a8387011411681c31abe109e05e87f1120234c4269830308c629ec532844f084e2dbe4308b1d85c2226a213c17901e605dc58e833b084e2e5a58ec3750d7a0a445fa8b1d0a61070e022822d16de226c1708be106320cc445a830f180a0dc407980d103862aba602c0b305ae06fc5574be18fe2237c480869b10c20a5c1ba818302e22f2c60280ef17c2165435d4c05842221825e5c6bd0cda1a44349821101de2dce5b98a7a96df01145b7889a978f28b44b94b6f808a21fc6e588b5066e011443f8dcb116a1a541708861045a1fc434d86bb0d7a0a741ba818302e2165610880b101de25ca14ec6950d7a0b8443087f10d360a841488d8f01662fd44b94045808a08b414e859506620cdc5bd8b51861e0b946874595864616525a4c31916f51656172859514a3227c528882e959b0a7c1ba429d808a0a74198833716f61cb6172872c853b08b414e80448ecb3664610471b85ea213a384c86d0c872784417459799fa21b222dc709105510be39883d7860603721dcc2a3109d0a765c382e505ea08f642782a30107340c436404985c2219a022c3d7045a061c06c8c130b2e020c1b784e309a60cdc1988187009201140598b5b01f202040dc821b83da3612022c3370662061c0228d8505c2310c428404580fe08fc0dc830f0d5e0b5c02280811a0e06fc07b82c70476034403b81af028a0b744174049830e305426a84df09c6134c19c833b066e0cc402480f90892002c0dc8d850d3e07b617088508017002c602404986760ce438f871b0e42134c19b8331017e116c02481b91b0a22a45a98c6905c219cc42881bb041506e618786af042a08f2041c597045a0f5c0c38c1306762c841818c151ae2156c2af8525037210bc14e8089010603e407b80dd0e5e1de4634821b0bc6092a0dcc1870ab61adc292855f182a0c0c590833906762e5c39087310e92037452980f7017e31a40dc8297130a0eec5b783b908c2086c0f641b9830e305419d83390e422c84181855b0a4a2e5c39880dd14a631a405f80bd01ee1c7c38d87110f361d2435b855f0c8610ac1fb83f5130a092c0dc820a8c872c845ae80490436092c2ef843b006e0eec1dc846103db167433881ed0379165e34d822d030e0f5c19b833b0672304c32184e309a630545a484df065a37bc3b287310b2e))) (q (q (ReplayFast.packedGroup 6 0x17fc638427d881a0e6a0a5c27d0295062e006854f100e202428682a306ea205c40987c10d361abc2ec86490c9a18740c58d3717bd295e0f784c905c6295a053c5e7014d295e52b82e11011295e08e800d0546334c1918375101604840b78a5709f22d3c119811894af205c40987c10d5e176430185fb0c9219341f6861d09720cbc6a644c983de003419883370992295c44588fd905e20340cd850d11fa031c35781451a0e2ce252bc2e114ad2da628686ae94af0cdc5b484c903de00341b7833106760b8c52b432d86760ce419b87250ece2cb41964a578622153c40388090a1a342435785d91a0e19346de83ed10160fbc0e9820b0422295c0448c52899313246894ce78036007c3e482a3041d3036324864b07ea10e2264c33709922da6171880e89930b8c19184c910152d3e2848aba89930cc469344018e4a1e9c5218c090d72132462b84ed065e049c200864c8993113c26e84c8948719b4521461596e61af45fa8ce683df18540f788a294872f3c5a941ef85c207ba50fc179017a03ca50bc179017a303407946158c2a287a3a1c25b148608ac11987a9121d185650b8b690d122f6c5478b4f0d76185430e8d4517de17943a18ae497df2fd45f784489a8b060c6e14b6983de30140f78325064e2da250bc1ef05e6285c6a1c31d101d285e0f78327100e0c9440581df142d2dce348869316e5339e35d86bd0c3a25ca5b9c66d16e507be67381ef128a350c43487ff11ce24446a285949a931d9431080ef0c9a25cc1248bca8b2b0a8c1ba818302e205e4006854f1a6e1aec35e861d12e6165402281cd18d1351648888e70ffe228c165c33b06720a8c1988371072600c4390875d172e1d242e38337175a351419681d30bd20b2c1054d45972e0cec19880bd01e6034416e81e304160734382860f06062f3c26e8c609a8707bc69a4d379a6e179c2f48de89a6f2ccc326858d07e237a269ac82719fb0b8c45141ef83de287a56fc6a30b1a163c22f8ade973b0c7467e4b71973a03da0f7c1ef0f130c9418e878881f703ec45b46438c8621b22efc01b1aa107be6738689169e0a8c5ed86b1062e0db437b800d03de1af41ba851d02d61794572864d09a62dc20f7c2a3175a0ce415185e515ca1cb461e864d09b61e443a681ef041e006c04485de9a1f186415186490c960fd45b38cc506760aac1c281c906e2343654182d69a07351c19b88b899fb116c42846438c86222a673cce719fa00342a788690ffe239c4888945054618645f58acb175a192c32481e903ce0fd468186930f161de413b8705008a2e941c24d0387ea2d9c5db833b070a162c13b844f0976118267eccfd143f0c944418327108a0c746a388b88bbb13ac2ee41fd943e07f267ec6890b321ac42f28d0319fa09e2681c5e50c320a8c3244ce799ce228c44f86890c32340c1b786ba9a0717944c74ce799ce0b8c4134ce799ce1a2430c8c6b19fb0dbc5b34ce785c6208a667c17906e932f62e78588808b05c402245b38e9207aa18bc00d0b661b94563831698bb1aa45e485fb0d5613e45e043178b66003462e8b7b0dca0c5a62ec6e513d61aac35484f10b5313e42d48c4f8c12174408c431786360c5c5f0cb27179228b63558a2d0d512f2628486030d592ece37282e5095d2dbe3018b8a895f27ac35586a909e220bc27c8b8b064612ba581c3311b0a0c4418786ab0d5213c426685d117152b1e35486ab09e217dc55dc4f907d928b62fd8a0389f220ea2d9c5eb0eb512ae0cf815c813312ac2d9809881f703ec421498385ca0bdc406476182e21d823b2c1b517911cb61c1858c8d4f08ac312c90f0281188600d80ef065e0aaa2efc2a3175a3182213cd0911f503c662e80f0870b0a8c673821103d20aae0188037189d0a7628486a6847b0a7c563422d8dd21aac35484f91471086e1c2859c8217042c0e1c1df1979042e312884c8027352c442400d801a004c5b7404583061c82009c36d0d6200340228013064a24dc0e981c280270db435880d9001a011449a881f002607fc22b887f021624dc0e18427039221046e582d7116a0bec557829d001e0dd40b58004821700346a28dd0808b003411640138026003402281d310fd01161b686b101b2003444d8337116a0b9440f8dcb064e109c49b4013801a1ac41b68045126e0cdc45a83271082350c501400d801a2f9c085400d8216004c006821b047a061c60980b31b32177c60382aa8bbf061c12183748557061c6b8837501f228b415584e309be37a45d986bd0a521d92155ca7b055508f6085800d0bbe086e1b686b101b2377c1b686b101b2004c006810b03920b5c11e8807189a086c396880e84370db435880d90216072400988270436003416b823d100e3134059869517aa0c6435d880b1a6a06cc5d7881710261f046ce846908c6005c22887030e0a1c841c886208e5b260c396449382620d44038423d8166205c40987c1137206042718cd3002e34bc2318d3708a234e210dc21b001a042c24982e505ea2e1c121823c89270b9400988a284370db435880d916d9003e09d850100e22684118825e801b004c08581c90d620db406c8337001a203c6c287d505c22c0c428400d86da1ac4085801304360cc40e48493030e304c5f08c4306220b5c0598ccf05c2224c07c800f001a134c2718abb0d5e20bc37d85fd1a0e3412667c1871826) (ReplayFast.packedGroup 6 0x177e1578cf48b7317fc57045b790f6165e699883c89db31c440544898b6e203a200c6ab0a1e13f464183ec87df268435743e1863a20c2010c021003e16821dcc983029e20920d8c00d0066062e116894281fb17bc2c640fb82a202a44f74033831600cc07d83e1180a03f40d8421b85c2086c43640fd81660b8444583190b2d03ee1f08033031619d407e800d01f60ee434d80e708ae20ac428850d066e00bc0d8816b01660dd416b829f02150f8601980fb06870c6c0dcc85102df0b8444540338372062c019816f036202cc13cc2e103f332ec16b41b181fa2e6460381b0837309e407d8b04836303f433a8d451b3200342a783b90d3618520b7c03304f20ee40c5867501fa003407d863d0d620cc419d833906220c3c0dc82e10fa6224c417888f0e121434087823f14261abc65d81b11a0e0b5c16380b30fc2163453c816f036608d41ca889100fa16e403f862f113106e618788590f9220ac427850d1a121abc22d85d91a0e08fc14f8bc1058e0fbc20982dd01a205bc05980bf05ae05140e4816b03722bb407b416f81e603d42c68a7903060f82019c2790772062c33a80fd001a03ec0738457023a05e405e8a1f17c6304c60380d1006635141ba829f02de07e41708a0f10d907e64268c5d10be0d0c35785fb0bbd05be05e80d702de2992019c0fd031619d450f80d1017a301c0bc80f918262f8c13c800d0a9e0cc419d8311061e040c0fc82e10fa6224c276889906de0c8c436822b080201fc019807d1122059424a848889db0ee407e833103f20b841878215067602f4603817901f2304c5f1844d14ca2f3c26984dd0d5e17641b7889318fe36ea0fcc3b906620c44187833b01fa062c33a8a1f01a205e46098be304f2003407d884f03f207dc2768323109a2ad468e85df8d5e17643018bc10b1a0e3429a8a1110ad13b63e58859042a02f4603885f089a29942c18bcf09a6137411d86af0c0617645e08dbb022a34aa13cc3b9031619d400680fb09da09e41708709113a20bc14f86190a1a2daa13cc63d0d6209e22cac30f0a63175c0e3858884f320ac28686af08b6176414f827889db03f405e8c0702f2304c5f1859509da36646a282e1113a186429844ed8b2a13b423a80fd031619d405e8c0702f203e46098be3001a153c198833b0622040c1708893113a18641b7864b011210022cac0fd143e034405e8c0702f2304c5f180fb109e21644318619146a0cc46a2853196ce1afc5fa8a4289db03f450f853109da0b8444e88991836186423b86be89db03f450f80fb10be035c276453186de0cec27683b906620c3c07e818b0cea02f400683230a621abc269850909f229941f6823310f914c62ec82e1131e2272276c18b0cea03f405e8c0702f2304c5f183b901f618f4358885910be218c532861909a61abc50b85d9176e09e41538a428687158c2b584848437077c16b418b8316228407d871a83170b9402480fb81fa039c1b681ff01f6062c34082fa831703ec07e82a30316226c5c380fb11420cc45a88d84831703ec1dc8bb3114103ee0c5800d0a9e086c59f8d9903fe339c07d859909da17641dc8b69068513b607e817105461934324861d0ec2188461843438772086c07e81ff19ce366459f81790d3620d42ca40fb81fa07fc6738d99167e060c0b88179001a153c15183b901f6143428484f9108620ec30c8d0f0b8a192432586bf0d26199c1fa81e9068503ee07e8b3f02d60ee434d80e708ae016c15180fd03fe339c6cc8b3f030605c40bc800d0a9e0ee434d82fd0d5e176432486190c3a238407d87610e923522264c1d314b90cb61a880088117243c04542cb8546333a10dc21b0b320ce419880fd054607fc67389270596132401882a3124e0ee434d832c89930e4c3b287490ec10b2e15180fd124e07fc67383b90d3602f460382ca870b272c16e421b877207fc07e82a30d36339c493821b11c20b2a10dc2a301fa249c19c833b001a153c30c821b0c92192c68783f5070a2d4c0e4846792d61d421dcc3b90c7a07bc33a88a318420ee456888a2877318f40f7818b8cea19ec1728b9e81fb062c07e8675029e0bdc0c5c0fd101a19d40bec2e51049053e17188a082430c9c40340fd831603f4233880c81fb03f41518121031600342a7863d099220bc449880d11161a5435e8bd106ea053c2ef80c717d903f631e81ef0242062c00686b106da20bc406819b0a1a23f406386af028a0b5c09f8257021e03f469d416f89ba13b45ec4121831618f42648d2707720dd40be8d27031618f426483750242048c0b7846785e6213a0b7c16f0c7a1324006854f14ca119c30e8d3688cf366435f86bb0c92192c33686910d260fd423385310706267a69bc1ff19ce29940b7863d09923664006854f0e221eac6048a7b0d79349e0c5880c9a2708bc08c43b985e60ee2675c6190479062e171818a94af22042c289ba8317003431e84c903de115c0c58a57100e143434d82e11012321e01782a30d85295e0c5831b101d062e31e81ef14ae1324170818a98e316dc4034419889a31c21c2c41907090aae20c82aa8017006c0054b2f965e321a638c66919d52f666cc8d4c96e71a245b94b63982a3502155c01b05552b1e3748ac6810310646ab400b8102002a002c1ff00092d3e4cc8bd88ccf199c6b24b398cfe356258dc02116c5205e36e8b1a881b)) (q (ReplayFast.packedGroup 6 0x18342098141009219d4006819f064a26ec003815c81170c9400c80490cea07bc126884d0d12003418b80b31376001c18883310d761844045878d056a0d6c436408b893a022c43a438589a20fb218bc10b05ad0aee1a880071a120c4c1f682350a161892126c24d064a26ec05987cd06220cc4135c8950b0a2202126c1ff05ae07840df83148267012433a86890d66008a00cc01908ae039c3df80cf13b504b62a5859318de1632011c75117d60cec19c837101e60e744f74019809219d40f780230bf2180448181331a0a01242ec8ae509a619d43448bdb055e08fc0068033025a00641988a8f0d7637340a0814302d602cc1ba80f917ea09ac0438962826718042fc8d050092176457284d30d1219d4006812d066237340a0816b15be0dd2096cd0906261ea412a86a68047012433a81ef0046240c096823f02160abc3dd82bd04c204ec16b412d809219d426983031642003428582af08ae1a245728bdb049a04b4099810f073e00643cc8beb0bba178415d8a8f0d761474308896f0b160e3405887b510f21104612828b05420dcc33086990ad61f1c1e5848300562bfa15dc0490cea003428584fb06620dbc55a87a9122e09741308b0f0392111415d424d809219d43448bdb09a62b940ff83031642003428582af08ae039c1cf80190f322fac2ee85e1049a2a3c35d861112de162c1c680b10f6a21e422080b3184a0a2c330856f0ad604f45d083ca849b012433a8beb0f32134c181800d06620cec19c836f06e20c5c1c9802b006e00c43da879f08820f340e685b50416079c5584023855e08fc024867503de240c011824d0226043c08587bb0b760af412d897d04661ea4587424d8d120abc11f80490cea00344ef86bb0c22042c4b587bb057a1e343da838d011729e4350846880470abc0248675001a008c1988371070a02cc3f08ae71a120934087808b061d09361898143027e09441268742870b03cc0688384873b301c532862f0d4230f21c2c2af070a1f82011c689009219d40068a8f0d7614743088023173222544c882af08ae2ac42c1890b0f522ab420a85b50739008e1578019009219d434482af0bba1e3c3cc80bf016e1aec5478bdb001a242c011896f07120e3422f87b515ca11041e585e10b16125405887c70d3200c4150821092df152c515878b1a72164a045c22b01162c3a470c6e913d5237613f8624912b012433a86890d762a3c662861f10f3012433a868917b600342a7875117ea1c945f787a709d62994604485b863a26ca1b4ca0506d120666c488688ffb161c1f6478d888216f432f477181321292371c2e3112d16e61f8858c845b2194374884d0b7220aa04cc099045912a65a983910be61632116c22d0dc612a238dc6e90b711b8e019889f0dd212ba305c78d11f5152e26d87708953272445184a9105d0ee635484f10d5617dc501409985c6026411680330771026617188270132350a252c89705c6206a1dccac710450c5e6c28331064e20bc19284fb0a1621b455a8b8a845b012433a86b106da0364006881a8133209c192832709d9020e5ed877917fa34a2024c09911420c5c11684570d360264358836d0092182c1dc8cff0132012442383b9062e1a6c11684570c16020c358836d1ace03344cc8a1d0d5e1bec51c8b451322123c2a543b981060264116849f094a012602483b88b2b15742aa843a8773026418b822d0ffa1ac41b68323110a34c446e88ae831722143558ce1115d012604c8317031602641dc82a300910ee62ca8ccf0771165604c8595139d08b604c891f0066250c18b822d10b600320efc1df05f5165604c8331066e336c45d44a59336211a24dc3a514e90c5e04c89491032026617a82e5109e225418b871b010621e40418317094a1c6c4f183b905ca02645c6849b167e227a24dc3310b2a361218bc2e501061c6c18b875b0dc6126a04cc71b01060ee4073809912de0b943ad48dd8b0e002243cc6e313d91d6e47088968d070c9c416442185ea02620d8ca9b01e5020e2108083036223d41dc8867006e24d40c38a4701660b5c0e48d4b04220a5c44241b1810623f411689430066247c0d8848d0a0a11ac43c8ca2836306c4210c0831bd506c6041868311fa1ac45d481b108ae1a6c1b6842111760c6c18c8da68843020c4338683126a23f41dc8187125623d43588ba9036214943ad8943006e1a6c39e8885084217fc45785830a4a23d43fe893d0b863294450855d0c2210a432f8ab506b6245a3adc3b9030e020c61788f48d0723f404188f5125608b44a18c3f173d0eb62398b17073506c604188fd0362247a041c2f50105052e2e8831481072efc0a588fd0c7a0b94041414b87720eb40a5868301ce23742488cd905ca1d6a46ec8dd123a0b9447048dd80660a8c5c389188d072ecc47e43ad91fa0eb41dc467d863620ba31dc187113516c61518b8d06e90eb618b896f05ca224444c889b030e1494617808394a20c8c04143178d620b9433e8317112d052e47e83b9066e22ec17a80e702960cc435882e506220eb44c986e50d0a23721d6c2e51605052e1d683310d620b94581830f0dc61a0c0a58da90b62175c31d49cb932613424cfc4731307072403d48fd8e36361a470c033113d1d6e59e80e28e371d6c18e88bb05ca2b421dfc58b077d105621e860108291c2643d8327185a20f230ac2e5112d) (ReplayFast.packedGroup 6 0xb5a000c8930fa21c443d580e7016603cc4f782fb000207fc254408b80320cc4044822304d60dc41b78131050a022c45a88ad0faa22e4170885107ce12ac51e827504e2192410585d90392092435782d710de003c4d944ab82ae30cc2ad80b308be0aca140c2811a3d022e1988459011504c6098888a895303e45d789850a6630ba1f3c43707ce28c2098c01906620224111826b06de0db407383d70da21b4c44d813103fe0bea098c89f0fa2224c3e983310622043c187884f19760b5c05987e1026208d4509807d00fe30cc51e82750c9109ae36a89ff13d609ac41f831b1165127653f8a3484470dc4044833109521274111836889530224451449d861e20044ca44158bfa3352019c331082a120c36586c90a3a12744ea863500660344624449d9266265c4224483889a1b4c55f8b831089109e36486ab15d60f3220ac6d506622bd436483cd89e20f3435443d78d921aac27886a90a020f362e683ec85030c3c68485d50502071c11d83b99a2e0fb21c2c6d3113d0d6e22684571b9222d45c1883086b31aac3548359117217dc64543598d561aa4683807086a317541408638867f1fec47284d319da34842ad432d861e071c4df429d8bfa0a72158ca5f0ab60c0c29989ef05622eba15dc1cd036a2f1407782b5889e118a158c0f7017e2612142c6d3191a342c3648aeb1815089e4ff8abf044e24ca13fc8490a1624da111c94f05ae282c0598a7f0389000e03487550e4a1e9c386871701f22ebc13f8533044630bc001803a850702cc18b427f8e4a1e9c5d780f9180e14cc2ae8c2f130a0044232866d195509ae49686d509e21aa4355830f0ba22aea116c687110d089e36586c909e214fc60541f38b5628d20f7c14d044d05be0a98157189102260b7808900320c7445f4089863a08b40f7868102de1a6c198801906da1f5445681f3116a061c270855f0dde14740ab86cb0d9e1bf43088631116e19dc2cf81e304e20b7451e80d1011203da0f9c22d06622b9c0b7869b04d607cc131827504d20c9c1b4883104fe31ac45c427f8dba09343648af5009a0b0c31689710c0233ba135c1ef02de0cc40a98157189222cc4fe85390dba1b3c45c861106de31aa0f9c16f115a1f54116833100322b9c0f780e7147a0d1403f81830eda1cc412688b9054e09ac459827f03e631b436741f388ae14742b485630a7a3124002807d01a221440f982dc84ff1b2c28e853d189201f4068828284d711d429c86cf0c22192c32480890d420f5c07b424d8dba1b2c364853d15b908b618e816f111500ce01982dc83df05bc610404f8a16013c5a141db899e26a20b7c33102560cc41878325038e26ea0aecdc7105904ce5858a2f135104ae510808b91da1f82019c2e1162900660248675001a00cc00c8323025604cc045815d11061ba435586a909f234fa0aeca23004504ce18d8b25144622e2045c12b00320c8c0248675001a00cc563890911062194045833114422702045c019017a301c0bc80f906460c9c045412b8032287c068832702ba21a4099812b03920cc41b7820b151a228a0aec019064e087a099c019023a115c0738a0c825700641938911017a301c0bc80f90646022e0198375040e0a442c9839101161a44349874f0b1d022e02486750b260e443a886bb0d7a154c5f74019809219d400680330032022c4228831063a21243748be0811700640248675001a00cc04588e111720c64441812b0166309a095c033009219d400680190116238445c83191106008c0248675001a022c286869b0032115c073802f02d603cc6038c130a9e00cc11f822d0ea21c6c48488b91a062dcc19f86bd06ea0a444b9408b8256022c10f412b809219d400c808b10020da40f7800d08ae039c434812b03ba04cc0028191121e245c1148259026a0b5a099c4fb0a161ff2095ca0b0117012400c831d0cea0da40f7800d011604ac18e816e82570774003845701ce21444ed812b000a064409a890f122e0a12095c587130d022e42d8019809219d400680330032022c42286e90771022e00c869b009219d4006854f006627ac3748c0311c61fdc6a3888301160156432802385c2227a00cc0191b4a006402a80231222239c3ff88871886022e0248675001a153c14b81d3042200c40458c2506ea2dcc0b88bcb0d7602c44b9408b80920a5c33a81d3042200c4105869f17d60cec19c83710952022c61e81bb0be619cc22789a281170cec19c8721172e012433a8c690e0a1dbc0794023864a022c05989bb00462134170886c80470c943e6826b009219d43448bdb06e2008c07984510265022e19280490cea044c006812b011633c428581451376012433a800d000e076c487408b864a022a095c325022604ac0ae804f13760ac40edc235061e0d6412681db05ad0936024868106da039c17d415d864a33c4045c587137501560248675001a153c045891111ce1ffc400805502ba02cc5058b7306a20aec19886bd17ea0934285814102d6243c07c8263178d093640088fb062a13ec46e415d895604f202ac019011620044738911009219d4006854f00aa02cc505813b16e605740278311062a09fc03e835b114505761a884271af20e120a5ccb705ad015640080490cea003402a850b009e057409f40559002012433a800d00aa067c09f84fb065a23ea045c0190116176457284d30296))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbd443388fd000227ec0f189351712250a1e7ca1316650bd617a8dea87271b4c4e143858a7e12121b8c4d319310dbe3558bc90bf613e466f435b817a329a1acc6db0a7227fc4828d14853b0a7429c821707da13e43554345800e327a19fc3ed0bee24ca182c649187a186c182432d8b9e0fb2182c70512ce148c3864301830e297c2698a1314f10ac636984151ab6342a144c6d5105a197451642818b3e17240de424d92be0932135c1cd0e05089e6348bcc83fb13ec55c88fa82df0b84430404f87c6013a0a9c2e110c9022617087ca80030a24000407f85ca2292000c37106de01fc2268019011200044a6894b02de07f40a980bd1706045407c89c5179e2c1c2ec88a505c221ac3268c1d0555054e0008019129601fc33c844d08ea02244a680e704d6054c18288be82a7212c19881530662212c68486af0a2a0a0466f41539a120c441878d071952337c16e8603058d045635784d314c901fe144837106de00640448001129a07f411386a50bb2201448a880306620db4158884b063602f419188bf11120c441878d071a6217fc301822b0a9e251c66f811501e601f40a9807f0b1a29e43268649072210e413a8a66856300640448001129a07f411386a5100a115c1b680e704d60b8443582b1117e00bc18c88891a6217ec301856919be1344004812913b50ac60008019011225342ec83311a12341c66f860316662222113c22705130b94135422780320cc40008089129a089c2a786af06e224bc13582e110d60a2418d80bd117e0c445148a6311f203cc0688a1114690a2600c8001066202244a681fd0a9e09ac170886b06da1bec269837106de23a448a8803109632342808cdf050222fc199833517d60c0c1428393016600c416b870d0392160c382820b03ce2502142c0f316b627ba140c331061e08e43de426b8002006445242278d5e24e410484f90a120c6c1918cdf117e2ad44444209957a1aba0fec019000202244a68457066208240fe88bf04470c6418d88fe8413000400c8089129a27ac4258331041235fa0fec3111b92044c27881fd0d51082635584f10d5213e40fecd0719bd07ce36989d2838b1a5c3394033817a138c5324001844600042268371066201640f982270cf20c14198837103fa11340198227170620d460a8c1302de00641b7845701ce20bc17082090389089e0fe847501ce211c18d8323117622141888ca901160b8467d8a350b561b3c28e89968117115c1b680e7011507f60fe82fd0636210436a8be083fb11d422b80e7044e12cc42088b5064602f450f887f138a03e4068889b05c228841c4802b19f621840fe85a7051216b41e788ee844f1b5435586a909e2134c27c8a65017a2b8c41d40338662115c113854f04d6120c019867d06b509ae423894306361b4c6e488ba844f0cc455f842683e7088c000801903e60a041358679089a0c14198847513f6089c33c8371182a1fb40b7836f07ce28f413a86490bb21abc2698c8b0ab614742e986ce850319e4226830513f611d419883590da60e1445c8a1d1a120a02135c67913f61134198826b060a22d2135c9fb08ea089e1888d09021e0a020f9c22313f60cc402c800106e224d40f1894303e622ec18c8333110a2284170886711ca24346e082270d5e17645ac80b307ce171c5298c3d0c5d089e269833f03ef10dc2af41f38662088c02c832c83c71b4c35586a90a0228e20e2c371147a0d1421b8a310ee6157c2ed8b7480b31b44213400180020cc4044822304d6039c0e28059124a20fc18d8323132e22cc43e851d06220b8451086cf195207f42d582dc80b30cc41118001038a022413584270da62b9c1b680e703560dc422b82e100b20bf418d8333066a00bc3e28839106a2104422882b09a6157c21b85c706061c34623870480b30cc4111800100320224135837103c622d441880bd09c6265c02c80f283c70714198822305c200041b881df03c607dc05e899701e6147406886cf03e60b720fbc371182a0cc411181df00320b841b7845701ce1f141f381f7041320ac138820b039228320fbc4ab1479078e00c8331011209ac1b8836f0fe224044208861017a03cc0f785c70ea228f4138820b039a3074307846483bf109c3698227108a0c8c05e89971106147455a8a090d9e03cc31c80d10b5e122a0e2c33104460064044826b0002226c41780bd09c6287c4cb805998662ebc18180dd00b214ca045ca0f05f500061988089044609ac1b8836f01160bf4180831905fe0ccc19a80890662000457381df03c621f40e2865683c700640008ae705c20a141eb83e70562078c4b681c5816603cc00480d10389078e1c98037124e304c390887303ee0b5c0e4820b03c60b74068820901e507de4398c130e42370405980f3175e0024068877903ee220433b86130e510ac64938c130e221eac42a884d0562345c2698b750d5e17142ec83ed0c92184469143d7924e304c170886110fe171c1c98d17006200dc38f87110f261ee460686111a460fb42e285fb0c521abc2698303163e07340f381bc850b0b8414282270fee242443285c7072600c401b871f0e221e4c3d58c29016627040798baf0366183c124c533179e2eea0efc3d70da2115c073892b110a0b845ac89bf03ba003c357802f134204a450d400180320db4073886d11360a141eb889f0da20f9c000813183be) (ReplayFast.packedGroup 6 0xc0218b27009e0e4c02b8b8d000202fc18d8845167e03a610b882e817f000445c8b3f0371015e59386d517922f8435586a9063613e42fd8cee808b150c088404380ae000c027869b0002115c07389fb008605ac0c1818706e605bc0a388df1202016c26985150a020fb42e28045017e02cc13740bf88c611a4053844f150a0872022c30306e608640c387f11202237c0c18171008a0aec58f4043809e27ec02b80030002010c59f8acd02de07b402e82e110aa1f241ba8d45052a0a0c07c80bf0ce20b44167846500220e341138db6817f37043e4885510b2345c00080f301f22ebc0fe83ed0a021abc18085d90b1a004401d89850e2a1c640a880d30e062f1429781b706110176170884c8087013c4fd805700061a6c0218001028e077c45c88e312121fdc0a9831901d202cc05f82d706ea2fdc0e4829113d2117456980fb0ab6157c23080f702aa0fc45344057809e27ec31d80570086013c0da805d182a37040008375052a304c6a28d17167e1a041b680e7026202cc07980f903fa1f840d98b8b180e140435785d914f216341ca8db883fb30542e285fb17de0fa20dac1b5009d077e3698d0b0d5214042fb83d70632322a099cab507d9000e027813306ba109c36a8003030e11645574003809e0064099835d05c2109c36a82fd000207f40ef8b3f159a085c05e886110b21f242718a6501e60dd46a28065052a000a10bc2e11055077e000804f02660d740fe84270da6120c0ef892883fb047417081fd167e2b3422d41fd86ba342421386d302a60dd414b888307ae0abc68b8ab511b21aba099c13303fa05e441741fd80020dd4073836d00861a04099821700ba04c40598295054e07f4449882f09c603cc5328303051107f60fe889a842f013c10b8393113d085e000886d041f078c1ba41fd809e1b542574133809e04cc0c381b593f6226a0a3cabf028e1aaa02bc057009d051e6ae86a882672784027805700bb00041ba829f10d9015e44f8d0b0da63402027c04f00ae2cdc02cc32707c1015e027800100ae21240bc80bd00b20d7418882e110d22cfc4a2849d06ba18c40994059809e228c02bc327064a20b46c5835d1b8d013e02c8057117a1ffc473891104aa0da411f804300020db4073804f126e061c1708869167e0dd45fb85c705160a4407480b701f603dc076844d0cf201743178bd70e3e073461e86970f5a289c2fa40fb816e081c102803708ba03ec4f4855b0abe118429183f10876163c3cb80810e0a088416781bc81f71c7c39087ad0e060b3c61e8b81037903b622b828913de134c22f8147005e16342c981af0bb207244be40e9830e00041ba82910b8e2fdc07980e9089a19e406b862f0e2214bc5eb40e9830e03cc523800106ea0a442e38bf7167e006407d80e9174a01945fa84df0aba10ec3cb87950e0a1da45b140e9975e291c14287250e3e11443d387930491013e02c8057117a09541b4811d0002115c073854f01d221a40278b3f054605ac0b8818300b6134c28584fb11f617140768a6514b203bc612820f0b160e441c68c5281db000459f818302e20a8c2a787ff11ce244411f892d0a7203b40778c25036a083c634877f0f2a1c8413981e90c9230341d483be81db0c0c3ff891108c611a453d86710cd2113c5f880ed148223dc24a848107420eac49f85a103d2079c5af40ed81da06d4307404f900225145aa824d00da067c161844500b6013c0fe40e985c2095202bc05904aa000418e87d5115222b4170885101d22fdc45a818709c22e1c59f85c706060a4410b805701ee0194144871f089a29643c9824480af0a4427083030002061c59f86ef040e00dc22e805708c21e5c3ca879307221c1438f8c3d0a4617843bc428980ca27ba10bc31d00022e1c14884e106061bbc0c38bf7115a294c14e8bf513dd03a618e8059008609541708851023a115c07382cb02d60dcc00284d3130e171417a85e511721b7414482171166147453280e918910bd618188ad11521f5464c86a3017e03bc336868d036a25a423042cb8086016418e88ad11521f5412a800108ae039c1ba828b05c2214459f8bf7052222e436e82891166113433c829d016e0b2c61e8db10bb21a840dd89590882205c3308afb116d0b2e33c85c70e0618bc3bf80f718922a7c10280370a3a0e9c57d86c6853b0c7400083750522171c5fb88ad073a03ca144c6dd023a14e463e89fd042e18d41b289871532067c002425580b2228c127c31d111509161c6805683c7090c122405980b20abc0048025004e33ec3e9405980b20b846d188a280b30164021868106da039c004845906ba0bea02cc00717262002021c043059623f40f182f5000222ec593831906363394144882b0b622112021c2cb11fa078c36886ab0cba0bd4000845701ce01641af835d0086093c5c6851907d6133418a81c70476339444f8b3f109d093e36886a90d56197421085a8808723f40f1805905961b4435486ab0cba0bd422b836d01ce010c12785190962132c4f386c70c9e168c2e0424f91fa078c02c835d0da212ba021c35f0da21aa4355865d08ea0a740d5851907d6132c2668315068a071c4ae823b19ca0954127844700850a76368829d092e0d621ebcba3146e17dc44142cb91fa078c36886ab0a021aa432e832c83c70bd447e800110ce078c4238323110a0e4c165894283c7)) (q (ReplayFast.packedGroup 6 0xb8c3f58001136e030c3df817901122cfc3fc8243147e13f428783ed19c60932121c6af0bb217fc59987ce81870944400806b00ea01cc0038025004e0b741a389b505c61fac00089b70a261abc2ec8cfb100a0124340833101862abc69881870f9e0dd4121858e818709444008007004a009c16e8347136a0b8c3f580010662030c3fc808900d601d40398007136a1fac00089b703fe2cfc0b58981019a078439d824484a30b8c012802719f6201400382dd068e26d434487ef066201d4039806b0fd600044db89f70fe60c9c3df85071302033423981c916f1093619187ce849310dc152864c848b0ee42fd898a81f7315c07d8648846f0f8c111c113078901ee03d889c843b1a3426b86a2837b13f46c940d989de2b2203dc2df00f6092448d40998002026203dc2e1119e01ec06588210446210c55880d91262218c0bc8327127e0c6c19188b7110228840de8331167e24ea03dc245119e0364498821d127e141411b88430e020b5c17088810392218c14b8a5b11e21abc54385d900f508de11b82d6843b1c04170888101d6218a06cc8cf05ca24f42a7824d0cea003448d80d9127e0c9c421898105c2087443140d985c2218c467824d0d62153c172893d0cea0364410800d1236094442180cd0a261c04440829706322e1c45b83310d5634243578d070e261bea128c2e5127a093433a88cf0a9e1ac4006891b023a0c8c18d8881116e34c427e8d13156109364a088cf0492093448d4237864608da126c05710861fd4191831b110225fc45b421d843a03ac4404249919e0004122c2e3104108e62ec8590846f08744404223819a031c48d8001104108760ee8ab0837b1ba44b240c38dd22d3a05fc47b08f20354185406380c6235405f88c90186229c3478af88187235405f88c909c2018c08e88c511820bf457c866d0d161a3423080eb0722379c195406391aa018c2f8887080c7235405f88c909c21f6446288c100c6030c4088beb0d3a0c0c10e40c389c2047407380c280c723542f288d50bc206f42f78062837b02fc5f588c880f30b8c446406380c626d406389da80c701e4358823f017e232446a811d0fb22314460881109c20c0c096858b0442018c0de82ad0422088c21d8b950f262ebc38f80ef181d088e2af8173046d06f63ab87590e3e1e040b98ada80c71384110830300c6088c1328267041a08dc21d87970f2a1c143ae81bd059e0caa11bc5590abe03bc5d78a6518e5088e1108303041608440f289670e0a2ebc3cb80ef15b501e646a80bf119213842a787d9118a230446b86750d120364408830317d617740a985e5043a04b42c58221044602c435d826900f1088e2708b2f16ba05cc1694221830a00c42af808f042108762ee838d025902fe05f817110e108262c88c5f15c902fe46a81ff047e02fc4ba41fd970a234a0f6c4cf14d9077e0db8870837311ac1cc87fc836f17ec6ec41b587422eaa0c1c907106505c63f289b482df13842f886a282b72ccc42941538d16244a0a8c77b0f2d053640581478912201a0a1c981100d046e11c830e822b0124491800110510446600899881f71ae435f826916a502fe438808b83a6214a02bc057008b0b8c07d86af0116173c02283ec811703ec35780cd162d011607d86ab0daa1abc4c08d0b05be03341f186090382095c022814480af045402b81110fca046c07d80cd08e621dc13e80bf0115044616f81108237127c4cd405781f6033402b847308de123c13e811507360f8c0a1814502b2046a08ac35d13022b9c578405785c2015c129898081db070416b405781f6033416f87e51302015c0a28251061a03b44a7411186d22354438831f114d03ee2888981038213fc28982df07da175c1868a0b01db216c4da408b8236050a02bc2e101160b8c16f805700ee0d940ad8b0c817f01cc004408b85ca0b8c066808b096e23aa045c58305c6033416f8c790b0611cc1cc804587da011402bcaa9035d013e0a68aa48087107c11b8626803313f45e040038a7e272c1c240018006000400c808b1272061c1ba80570032000c0458939030e010c45f831d129a088c1b6831911121a0469884d30636013c42582e110d6156c18185c71a2e140466f85c50df618f447489151006039c14582a1052202fc05982d7039203ec22e80f708c203b41c88ad4817f00640018043117e0c744a6831b1096013c170886b05220a84045893906da0c6444480570d0234c426981870abe345c2808cdf065e07f2045c0190006010c45f831d129a088c18d884b0002115c073854f0a1a2c1c02782e1190e21aa021c00300020064021884b02f20c9c05e8323129a2224045893906ea013c170886b167e334c14889470bfe04542718019000624541818289143d022e00c80030086212c193894d064622240bc80011446251c59f886b05c2000c00c804310960c8c4448327129a02fc372808a817f0dbc3544043800600644aa80190006013c170886b00020a5c0218b871271010e00c80030086253402782e110d60a5c08e89150002153c4f58209160e176459f81710c9a192408882d7039202fc10841118032000c021894d13d6013c170886b0a9e2c1c14b811d041217643268001167e060c0b880b3065e0a5c2648c53158902fe058862080870064001804280af0064001894b05ca013e00c80031149010e19289548007) (ReplayFast.packedGroup 6 0x229c0ee81b30166176409788cb0a8212e42a4820106fe113446087d90d1e17842f78b8511a619e423283950e8915062ec89b503ba1502097c5d9136a07742a788d1025e150612682a70b0e29ac1f6412f936a077412682a704b6097c185812f02761504268454f8bb2153c2f288d48a9f153c4da454b81ca07ce170888c81cb031c2a3845700021dc43f5882903ba0abc2a985d90a96209c00786ab03e626841e2882313ae1dc44148827140e12e440787c11026202417d802f054605ac32483750c220cc419a8d230d9e09b40af80e48aa7000406387eb0a9e152c413454f83ba003c357454b8002031c3f582af1a85152609d81c704bd151e405800110e11516190888a879314cc1bf87a50f461df46748778846b095c24a83c882b311041ce84af04ae021c679411789521324004846f0a72134406580cd02b2045c0d4807d046a2b5a2a1c4a907d914f62138421098d14ee12b8c848a73132404f84c68a2f106c28b453588361ab228ccc830a310dfe29a80070cee0dfa29ac535121914de1d385108a6b0b94449453188821992297c0cb07c211ba28cc6ab09e2145e25583ec80f7106c255807a8a230f8435542b780fa0adc12a866281f72a0407d450d803e35b2285c3e1158514262a786f88967153c25941ad8a9e06b20d7c54f035d141e2a785188a0b153c28b44b78a9e12da281c54f0df513ee2a786fc8897153c22541ab8a9e06aa27cc54f0a9113de2a78546801b15fc00644df8af20032267c57d001913262bd800c898f15dc00644b18b0200320d1c1a30019069e0d3800c832306440064193832600320cac195001912be29a800c895b13ec00644ab89f20032254c4f7001906960d2800c891b123400644a38ae6003224cc4990019125624a800c894312b4006449f8aca003224ec56d0019125e2b8800c888b111400644898ace0032243c57500191106220800c8907158400644818a76003223cc5690019116629e800c888f14dc006443d8a72003221cc5630019109e21e800c8843140c006441f8a16003220dc5090019105636e800c8827141c006419b833600320cfc19f0019102e286800c880f1bd400643e98ad600321f3c4a300190f86282800c87af1ba400643c58daa00321e0c6f300190efe370800c8763128400641a1834200321d7c6e500190eae36d800c874f1bb4006439d893e00321ccc309061d0e1601b83c086ff106c20f859c86fb131c48e437b91121aa427886ab0bf6323a1bbc1ef19650dce35b855a86df276c004400d801a19ac466400d9b2200321b4c1e70efe110a1b3c5450b4216743c582730b6505461f8839702a210e21afc29b067f074c52d422387c613fc111400d801a24d41b3800d06be233402483690c7a000419f891886d3003449a835f119a01245308369126e266449c836f10fe281c32e86a909fa313c5a44369801a24d41af836911990dbe006893506be23340248a61126e24e411f8a070cba1aa44d284fd06d32464000836785ee207a1afc00d05e224d21acc5cf0d5108de5c886a8801b226c00682df119900361ac88b5046e003443f8d8d019a36aa1acc237126e003443f836d163a1a041ac8aaf14420d2417d835d09fa34c21acc237001a21fc0658d8c86a31dd41ba423792320004559881e83830704004400d913600346ca82e300ae207c0008918801b08fc1b68681126e24e433a800d12320c6445a8d95019a144c4cc898b046e36ba1a7c23b0d8d0cfe499893712722c1c68586a909e213f419f4313854e0c32137c35d04dd0bd606a80f485070a0c45c82f511a227044a389450d12173c2ec834f019a0b544228607045e18142078413080e09641bb837f06fa0c4c35181db09d215f4499434f93b6181a1a4c22f055e046217ac8b911a2173c17a86ab1382071c1bd830e85eb143c27e8c4a8507234445c82f515ad001e0038282868f001c4b04345800e0d3a197c00712ed0c7e003895c8617001c48b427b800e09ea15bc007056d0c26003834880fb001c03e4301800e255a17ac1c713810b762f2891c803b007451942d3911a017e02f882e859714a45ef855a8207040c4ef4009800e002215dc5e514f10ab633a8048854f1664298429d8b320d4203dcd2500f50a263c3807a850b166465e41d983b201ea141ca3b00f509be2cc8a3481cb039403d4269942201ea132c9d100f5095e1d5807a84ab18cc03d42538c6e01ea128c62b00f509362c2807a848b16642e142438b6a01ea11dc63100f5030e2d2807a811316642c440878b0601ea03ac599076101ce2cc85be80d716641d740458816103c235402989b60ad2013c7670655009610580870419005e2c780170b19001e11d802905fa1f4c03a8073004e009400386b10111001e00389b50fa601143ee800105c61f0a022c0070f7a26d403580290fa60114061423b85be1f4a061c31b0f7d02261b382dc80d7200401482fd0fa601d4039806b004e001c01282e305ba1fac16f89b506ce00044db8057064e1efa014c7d300ea01cc0358029004e001c0128a9919f6201416e8331068e26d402486750112030c400848b0a3a2a3a061c089004a009c67d8805000e0b741a389b500921a0403a807300d600a417187eb000226dc243848d091628a42a483eb099634c411d831481130094013800705ba0d1c4da833100ea01cc03582511002))) (q (q (ReplayFast.packedGroup 6 0x73c1c7847d0ec613cc668845488fb09cc6b54373865e0d4413d87b10f42158c31384f306e6319222ac67707461674139802101da14343a5845500d211f40aa81fa8c6333442b6462f9b36164a315c4d508c10d2e434885f101220ac1a5885c8c53208c413881b10522bcc403462588c21144227856e8c4309d46eb4617804216842ce827316ba189c02187b10a460cba060c5f30bc60e3459080c08aff06442bf4615911a0b840ad46138a2633e221ac4350c99181e2748a7289ef059427b41f7831207da302c1d10ebe16342fec397002a004407c45d187ae14422a3c3a70d5914c612986ce88cf054c35185ef04f5017602e886c85531a2c346814881fb114407e812c811f19240478646850b1104250800c84df06bc648405d85be01720edc4070a61023e04782a88383123423540ed8b3a168413981ea80bb17440ed854710f621c40e0887514ae03b405980cd105a05e4523805c81db03b415388710a8e21ec142808907d61abc289882d0636046443741db85c6202a0e0c1c1001221c42a3887b0c0a09bc247824d023a0c6c43782a7062a0c3c0ed8c6284df06cc43e824d0a8e21ec43882e305c218142338889101605e408e82d7016603cc068826f164d119e426880b10e205e443984670bae17f42a5896b01e518164c0882c8bfb05e405d45d78c4607a419c8cc50cce1afa2e8c871110e1a0c2a3887b038226022e7c39d08dd151e17185468b93060452f45c389fa11aa2e0c2ed10cd05860b084d087a316f401f84a107a1068e1f086ae8327068c0c9807c8b7f0d7468445bb873a16d622084b0896b00c425a80f68b670e9c35545b18882196a031c063106516b64d785ac811b02342ad45af8dd6006635486ab09e217dc00c44018dd610022d6c81105da2022046c08d0ab103d617e8004810b03cc04280f48b570bdc08a45a98fca0022088c63d0b4621ac08885a783e220a22d2c5011a9d168e17088a48b330ec423743bd87460e3459c8a9f18b2167453c86c1077a05541398a2b0c7e010a2cbc5bd08820f4a2c4c5f30bc61622060c46108d2113c22880c108ba16260e7856e8b0b333443d45818a3a10a4263457f833e01f21a7c447069d0df62b8855e81f70df442e80fb040221ec17688c9064a2484191858086fb080443d81d30b1e17642f8857e820f1f5c10840fb81f6185448f40fb912e0b7c2c288b1123a080443d85e90fd2236c464837d05c2217432686490c22332c49186750ee205441928b87064628c40c3842d0d6e0cec41e80fb020e156a14dc64904ea04d20a8c5e903a60a6c10885910c9a320400883bb02a11616100887b06322ed22bfc6a912410ab62a58566844b07243a04201840222c411289210e5620f444b82df0636232214ac31d1161089644b820111620b7c39f4201976a089449187e911b60ab42bf892104021aac39589c309722b0426984ab107a2474198818106ea0a546084583854e0c5227ac4ab0d55089611286cb06ba225a112c22516220c5214cc30b0cc106560ca81a700f9089669981da8403248435484f10bf60892083c4bb0d260f5449084d3023a0ab43f482970ee208040e987a109ea0a6435e810714b614d43bd86af072e08e2100c297055a1fa40e986bd1a36084419d820100621dc22bdc91d144a1aa435584f10bee15ea2bec3c50af90f4622083d08b032d3c41e45318b7a14c22bfc3270b2d15f628586aa8af712ac112442784aa197a1cfc4b1084e1c1a15bc4410486125412b82b7046a12c4204839e856f101c0d38195056d056612b8c85048605622bcc3f50be904462bb8923128e03340888c8d131617fc2fb888919be088c18c88be8aef251c0008c01046e270c44442c9834e0b241c04575872e1dec0a4403b8c2e00ea2b9c0cb13b515062fd8b6e86ff10842548b8a810b02142a0436786fe0d9a2b8c37f17290c161bf8304825b0dfc096456f86fe259a2b6c37f18c115ae1bf87608ad30dfc5b9456786fe27ba005c37f001515961bf8b528ac70dfc5d3441986fe1062154c37f055115861bf8c928aa70dfc5ba454f86fe2ef2229c37f08a5152e1bf862e8a930dfc394427786fe09da2a0c37f17b914d61bf8b9688f30dfc4d1444986fe2f121efc37f08910dc61bf83de86a30dfc385432f86fe1de213dc37f0f21089e1bf871084030dfc39241d186fe1c82034c37f00d106be1bf871e82930dfc3c5413786fe1c3209ac37f147904be21384b081af0e9c29a409d889a0d42007c0c70a8e03942a58853136a0abc0ee80c70166115c097809d001e23540fe845706e2001204ec09d10a604dc06b8b8511a60fbc03140d7826a04bc4da81dd0322067c03e822904b20a2c185832f04f6093406b86cf08f21b2206bc8d1131e235a04ec9b503ba031c06b88cb029204dc094809d095e134204ec129026a04dc268815f035e02740e8414990a626d40ee80c708ae0804007806303f9003e157800f0291080642989b5055e031c2568b85000a234a0a4c69b005d035e1bf80c71022113442989b5055e06cc46080b308ae035c5c288d300c611942568395000a05ac0c8819f01e603e403e803104c618ba06bc4b9025e214c4da82af03ba06cc46080c710221f6405984570d36003c357802f0bfe05ac468837f089a2994079846507f2035406b8395044e259c07c814900621c82097c9b5055e) (ReplayFast.packedGroup 6 0x16a402e41b7836e0172301cd7d00b912ee25d805c8a83150402e4299853201722efc5df00b91806611805c8403080402e45738ae601721a4c34900b917fe4e3805c83b3076402e45fb99c201721f7c3ef00b90e4e1c9805c87730ee402e45f999c601722f6cd1700b90abe157805c881b103402e45cb8fca01722dfcaab00b91676510805c858f2bf402e423f847e0b1a2cdc97900b90d1e1a3805c8b032ba402e430b861601722b1cab500b9148e504805c8a33276c02e404d809a0172114c22900b90b0e161805c846708cc02e42318462017227bc5fb00b913d611f860c89e708fc304422f845e01720f0c23f03c1097e12f805c84bb097402e405180a20172276c60300b9096e12d805c84c3098402e44dd8bf20172262c60100b9130e2ff805c83bb077402e42bd857a017215fc2bf00b908ae115882305c6227a12cc03118a108ae48e8001023f2bbc468410993ca0172052c22b00b9023612c805c802b113c29086930cea1ae430e8be505960bac5d7862b011a156c09b8739002a047c052870517ae0422249c691171d11561e28a250c32248a1b7c0cb06dd10fe1258826836f1aa435584ab036d0ff64ee855c86b320dc41f406980d230ea158c0bd02ee118c5e784dd07bd0a7e113879a853b0c44187829d145e13dc367424b82fa2032060c38d018216320bec00b02f908f60a38810842b11240e8400b80160b7c408400b80160c6c00581471052203c1ae812b8646046e095805c80e309c409a400b85c22024048880700160cc410a880f193a017408d8071079d046e08d87ea842b201c0a3882900ae206c1b684c282eb270c02e409181221aac04883590a2d02461e283a710520244408413387ae1462098c4f507d903962ec85ff16660172058c43f00b9002e3408807028e20a41b68455101e039424982b105ae208c005805d0262345c2df835d0265002e0e4814710520db414f837502ea32fc40482fb061a08442f4823d042a092c2c880b107fa002a249c82708aa203c19284ec883b0e4455085dc81cb0db4066881b01ca1074066881b01662ebc1b680e5189a051c41487c110260ac4411829f06ea05d42498a1304da093222ac80706da115440d84c389860c6407244c38632377222ac807028e20a402b80cd0d020db418c8223826201720a3c455104e02443b880490d021ac41b68147047e0c64191880f100e26640668223131636b4281414788aa209c04880490d021dc4358836d00ba130c407831b100e144c0a344c380ba1154413809100921a043b886b106da1fac1a484fd028f1aac35785ff0a050246261805d0122209c18e8327028d130e20e8091968e1dc422b84c31046186411e805d09760e740488c3f1029130e2e88770897f074c2c944bd87c20f5c4e9805c89770f840d18c230bb217ec1f6847d8b1a0e242e14455864a110e18e83270299108e33b859c874711041d143b58c3210c421b842d0086108c65886bf0d7207a433686910aca167419783b50fb5108e30c8431086e1494294854884ff12b413f417182e201721eec00101f505c60b883dd16f616a418e8b4a82e30f740b88b7a87bb00241178b13069105c617888d502e233220cec19d109d09fe1ee841b04fd0f7647d840b10750eee2f68648876b149c6ba43a3832600320c7c4d7031e08721b9c4e516990d2e620858c85d7346c04681d08583037400e873303ce1e0c221428f83ce2b2a123c38d17d6091a07ecbeb01f9091e07e846084830b0402e42358d121a8c32386b909a616020f5c08d1a362cba0e7c2210ae106262208243046903b602e883d0d56338421140919036123440e4035864600d4147809103a607a410540918cee18bc1c4838d06e600d4147862106ea061c192834b01da0bac04840ed904e206c309880681230bcc40640358c5e0e2c1c683830cee008401a859d076a0edc39e80ed0e8e14342af83a3064a13cc3d083510bc6163c0e781e3048e0dd4048845503a103b633b862f006a16741da837307160e341c1802101da07ac3a4874d048209ec1d18175031204da1d1c47d0abd07ae33b80210c5e0e0c1c6838b06e600d42ce83b501da0edc39e859f03d619cc1d1832f0483178c2e582410b1d03b63b180ed065e1a2c34884f30abe15640ba856313e50e8e26184bd0ab107ae0dd81ea81db131425f85588087148458c40358c5e0e2c1c186770042368407681d30d3e0a5c1058b230b3600d41dd86170aba05d402184bb08f103b66d0867700420e8c1ee80ed02ea0624021852109771a4c3f340ed8c5e3684107867709760f7401086310e92148c02186b70d6a156c2ae84bd076a19cc2d081bb01d9148e33b852308aa156c2ae84bf097a0ed433981bb0b4118c63d985350c4d12ee668843308fb12ec2ae43a39b4219dc317838307160c941c6802103c60e8c19783510f6214343d0862706ea13cc31843a38c5e0e341b9867707160c940f180210bc6187c2c781cf048e11f43a387a30a1a0dd422a81d10a660e8a22ac15708aa1572286c1750312074223ec61f00421d8c2798cd108fa05d42b181370f561d2429984550ab111f62ad837502ae089c4f94455876a03b21d1c43318f602421b9c3250cee31641d1859d04e62a44317838b071a0e0c0108da106e61a7c33b8da1004218bc1c1838d07160e8c2ce8a9118b209cc1b985e30b1e)) (q (ReplayFast.packedGroup 6 0x1abc30085d909ee11f466f407f80fe252a02cc36d135d00d60e6856e805b0a044198059109600b41928849006a001c675884507ae0c7c17a40358f8a0b94423831f1066001c016805910960dc440380e9030e00d40e98b33052e12fc5c382590be617f43bd853480b300b44198325109201642ec85e914aa211202cc02d166603a2016c217106206e418f883d042e20c41b8882f05c220ac1728847106602ac424880700b2001c3448cc5015a17bc2f0802d0cee20d43e28bf70d7a147434c883f091a121416c815c842f02ac30b884880b3212c05588491066001c417831300b103b60848008815b20cc0558849063a20c4004822f015a212c186882e815b0c7c41e883301562124003858f03920b5c00481b301660d64403858d0712005c01688350f8a1a2466286a309a60fe40e0883f105e0b8441587510a96290407983970ef615aa055c02d0156130c07640ab805a0c7c28586ae805b20bc18f883d005a002410b80ab0b0e1092055c833063e20f405580cb100e02cc0c380f9005a212400388350f8a0fbc35784b90bb2130c2c78845040e2cfc0f7826c815702ac1b882e5044502ae419802d06e2201c0c38849063e20f400388350f8a085c16b81c90b1e164c2ec83fb071211cc26984250ab608842e2851d0d5202ac42586d3108a174c53e8b3e8157175c5ae402d805a0dc4403402d875620cc02c82e5000e20d43e280e7005a0b5c10d822306260724415884b0b1e1a2466285e10bde1a8419782211a5e0742016c833030e0b944238059000e19dc41a80b3001203cc07c81b3045e20bc170882b0ea200b4055830d109502ae3448377198a152c00e80ab015a19ca1d5c83300b212e4319437185c620ba1acc31f098220f2076c31f01da15f4422831f107a0b94003884b0a0612ec60d848d073a0d62076c31f01d90cae33a8bd0863f20bc140883300020b8c40342cf8a3e306213dc32b0ed609ea140c2df105d08165eb8c3d059e079c0e6844f0b260fec5ab8281009f17d41b887ae808719dc30c8cb1076a010c0f4864b142a0a9410285db0bce153c0278478850f0a1c0c942e585ca20ba17ac511107901a62198c1f14b6099c03442e985d20b4a178cad517f611ec0328b1a853b13141f640d381a60c7c4a64111816a0bd2071c48d038212c41c48c7481a718f407189230aee21ac0698111109605e446b82e71149038e0698111109605ec0bc89b10a21034e474863d053a0bc407180d307aa0eac4a681111096139c2af80810b710eae07180d3053a13942af81cf87ea16e2071c2f101c6248c1d581cf12990eae2e284c31941073e0718923053a17842c681530712134c2748a7108e5038e31e829d0b4621ac2bb894d09c2054a069c63d053a168c43588e910060eac06985770b8e2534270855f060615bc2708247039a073a069c2f11246034c45280e309210f760aa853281a723a431e829d05e20eac1b887af06a21e9c2d1886b100625342fa8111109602ec61e856f016a03545ad8a4701e615c406983fc87570bc414e88a507ba253426b855b0a3e24bc1d589230002124616f88d68757168c1d5886a87bb0bc414e85a310d618f408885771096248c26c8951125e0eae1d580b301290eae5238a97091e23e2178c2f10b4621ac1d585f1129a044442580bb0c7a15dc49185f303a6200c47c87bd03660f74497848f0b260e24235858719350f7606a8c890b25035606a80b501e50ec6247899c8757168c599886a85e3168c43580370e7a06f214ec29d129a0eac178832910950a762e8829c87570a7418f84bd12990c7e60b88d71ac20bc614e8111129a229416f88d7064a16a214ec923000206f660b88d682e305c434082f1170a012414e81bd10950a761788b8502e21a0402481110d0201242f5894c837b0c8c001417185ee0b940b882f1170a17ac451417182e21b6450386a90cba06f20b8c2f102e1071e4138001124105c61728120819f0e3409640b988a202e4231400f8a320bbc4da400385e2000c0b880fb012a003c17b80ce83730cc408d41718006025417881710da206e449088c905ee1a0461a883d0bbe30820dcc00305ee0bc42d5809482e3000c17b82f1012a1a042d586088243223444b81198002203208bc6a909ee27e2001c0030c5d04564a680e38012172c6b0400380061a04024807e8007000c04ac5190011000e00182e5019a20bc19388a30d5234445034003800e1b440b881170196002404a82e50922038c0358003037102563408007022a1b440b881170012071c0ee80cd0db2048414e8119063e2bdc084809504bd048645d80591695045e342846e822b0bc408a83ab05ee045c2888b6d07ba06da08bc62f0c6204541d5812101f6166442486811ac604541d5812101f60ec408b86328c6304541d5812101f60ec408b86810c6222ec319c3490011045e22381168c630c74317412185ca0bc409080011119048631882f7104e0bdc178881105ae003c090463185ee2d921d7c5fb0d5612ac20d8bc0822b1a043178049075e0bdc08a859910960c9c288894c8c5f0bc45c243c1845e00221d7c3c1075e2e122d5c00f019d0ebe34083af08ae16aa1d7c68100920ebc4a689230b323582315c03715051876190800f1065185e18e8cc88c1b07740044609822a23222ccc413019a16621b7c457045501761b7805c8b53) (ReplayFast.packedGroup 6 0x324069846c89d70e4c2c644d986ba01fa022c0450e0d045e08b86aa89ab129450944bd893a12f2260c611087910660438b9a851f0a3c20c44bf809a028225ec377173507c61bb81f086cb0d94446449f89ba0a620d6c39d093e19840d68664897718441e2823a895f109c03e41ad848a08ea08ec11d035906ae08e8506835304740d4413d823a06aa029c11d00a500b609e802c82830504016413f827e00b20c8c1910059067e0cf802c8817102c016441f883e00b2256c4ad00590136026802c827704ec0164129825200b20cbc19700591296289802c818f031c016405180a200b224ec5150059044e089802c821f043c01644918d62140a1b5c6b106d5120635886f688ff1ac427c447b8d62153203fc6cf00fd1166363807e88ab1b2c03f44478d9201fa21ec6cd00fd10ce22c807e877f0efc03f425384a601fa1b0c36100fd0d5e1ab807e86ab0d5403f436386c601fa1b2c36500fd10b629f807e869b0d3403f435386a601fa213c63500fd1096316807e847708ec03f441d8d8a01fa1aec35d00fd106e36f807e882b1b4c03f44138dae01fa202c6d100fd0bae16582ea817f11fc05f43f996421892042cb9901090fde010854887e7000c17d43bd8cfe0ef2111c00304450f56275841c878b19fc53743b98cee167a1d1c159056d0e4e1c18574866b12841d1428f8cf60a3a01dc4e30b910046008803a86671a2435d41fb8cf207ea162c1330455076e16281da855712ac2d940138006004a0a7c17114710266001814e805f02640174295805e2322132c6a909ee145a113c57f0059073e223807e81c30384240848481e3143c30040e5878a01fa052c6950cea256a03dc0a500fd00be072822b00f600bc03f80fb064a1b4c49040e587aa2cb403d40a5814a27c203dc4a500f6000c48f407b805e01fc38489210726248403d802f00fe0f1407d407b845601ec07280f08207055c16d81ee81e3061c59f83d481cb0cc42c2407b924201ec2ed85e70bb200bc03f80fb078a061c45888db0fd21abc2698a5f03ee156c2af851d0c8a18fc1ba831b06620cd4199802d044e2b54280878507720e94211853080f700bc03f80fb078a22c43f483d51462061c1518b870c9a2a7419a8333085a1812017c07b064a00ba03dc36d005e1a6c02486810d6203ec37b863d0a12099414a402f87aa248407d83f901ca15ec017864d0c96176422a807b0d5d00be49080e50af605443068921005e22c402487710d020fe4072857b02a2040c07381ff06da0b5c17d80b30bbe00b40bc837517c60cc419d82ab01e1040e2f3864d07e60fdc32c81c905ae02cc2ef802d02f20dd4081812681cb0fe449080fb0d62012434087710fd20db40c38503170e18f419c833b01ca073c1fe40e58abe134c07286ae87fb0ff40e482d70166269c3a8829e87fb296c1088031053d0fe649080fb0ee21fa4151829705220a841158a250986061c35784d3131a34bc2af81af0f260fbc32c83d708750fbe0e482071a190f5e01b8a4701ee028c2b3402f8ee2012417e802f07ab21741a7c2e1112d00be0ff80e711620cdc358868106da03ec18d802d07aa18f41518503069e1b0c01743d591620c6c016831912420cdc33a80fb0fd208ac51284c3030e2f546d98bf7170e0a440d781d10f5a335c2af89210456130c46d86af0bda14041f685c5065e15e42dc4265845634f401681331a59095e20a807e803f123c121853b04ae099428e80d10aba03dc2148ab68037006c00f820c876b10f403f401589aa00521d5c42907090b2620382c8828b051401642b7880e0ada14fc29f08750e5e24a84af00190dee25784de86ef140401643718616109c03e427f84fe00b21afc68907b103a620980e886b313fc016434f8816104c18fc1c711a90c4e44b889906b62032186c1710c7a101c112840484ab05c43328661048a095217ac40b005a134c63b809083af075c2c440db832a127406d42e58bc6163a082c0bd02090b66429800110b909fe08e827e855f234c140c06310a509b63ad888c844b012446941cb88e60b5c1c48224837b05c402a40cd819a00b202bc8691012015c0e5884f05be214c0008327037a21720e5c10b05aa072403f86890be22be4104885c80af21a40e58809177e0db4000832705f6217402b802c84730d3c03f41f183be1aa20ecc1d90011066e0cd802c8263280401641158bf60454098408f8c42055c04740c9819200b20dcc185190203e20d0c2af0059034e209802c80ff168c435807f11f206e40f888d701a60e340d082ef105215dc01b82390bf61aac27885a519be00b453184aa847329dc1d341a180fe23e4069838d03e2235c0dc85a310d606845bb8bfe8343168c43581d30372034c03f88f9071a08e435440d383e2235c49181a100fe23e42d1886b01a6251c1af80d3128e168c435807f11f200dc0dc81f111ae0dec1d38a77071209b4309802c84db29240bd80b31432297a0f8c07f11f2168c43581f11052034c0008947124629740e482d7042f02cc0668a4702f200b20dec981005906e62d1886b129a305c46b831d117e03ac463407f80fe06f20d0c2ef105105760d0802c80ff01fc49180010b4d045620d860081d30c9c016407f8b4621ac0f8882901a6251c596807f022902b619380ab8b5200b203fc07f03e220a4069836d0d020dec281839d07c2)))) (q (q (q (ReplayFast.packedGroup 6 0x22ac428820f042f032c10b8146841f0cc416b82e30392051c0bc8203806e2dc460f41f9805e033425283ad0d5d059618082d6827f00bc101833105c230e2070c0e105c2024c0708165005e0124340836d05e6051c0fc820f027e05662528158827f012417981470636061c1ba828b0d020db4004858711160de4084813f0d5507e61988d85025603340fc4219894a03345454203819a09e2070c09301c2059601781a30bb20f841ce8c3681c3012404980e1028e00bc340836d030e05944c684d30d561abc24885d909860c8c0d7c0cd133e0b5a0b2c049005e1a041b681650636129418c815882cb001c07083b3005e05940a38049030e304c22b8675070e217c4598043125206bc16b81c90b1e164c2ec83fb0bfa1abc3af84d30f2a157c110843a835f002406683230692130c27e86ae82cb123c6c180b3019a0c8c0a3818700921a041b68a9709a6056635586af027f130c24840ed8c32001a070c0ed01c200bc25380cb168a0124340836d0646129423686ab0d5e33742fb849081db00bc253852e81c30174017409399fa080c47b821f10d200bc1b68827035e0e7409f894501da1104496815902ca0c6c19188bd07e6148c07082a700fa0c2c2df83150126360c0048b0906f60d220b2c0cd01a62a2a09fc39d08ae0544151825102f20c6c1ba88bd066208b2076c82708ea23dc43481af073a2514220821901da0dd40b58179019a034c1ac84df027e059423d40ed873a209c4348251063622f414b839d04a205e414583ef0b1e17640764251819a13fa10cc86906620cdc45188bd043211d41888ca904a2074c08d4251951a082a10cc337117a0cc414b811a835f239c3ff818704a20ce419d81af0a4a15742aa821907fa0a8414f421986760ce4024867500860a8c21b8bad16362a442b641af8092239c3ff81af0086001a0d7c92d0676061c02488f711ce1ffc33a8945003e06bc3a88c2b0542028c10c82c0835f0cec19c80490cea06bc1fb87930d6e1652128c18711ee239c5fb8b87167e0944496848f07de0ec42c980b3071226f454b4251809219d46d9852505e227da101c02f043e21a467e8827042e087c4348cfd104e00dc39e81e997720b5a0d2c473020f09f40a240c18266115c06084a10f3a0c7a060c13308ae06941f283eb0a361104060810703ae01d4283813303d1041e22b84410266041c03a850703d3235418f802f0336095c1da800c820f04cc2de8869020e141c46a410783a6110414b8106834b115c22080c1026605c44a484d304fe06943088423074207a40eb85bd10d2228c0e98107052e0b7c46a41e9894212544138c771259075e2048cac834b134c0b381a5026605c44a4827f018202e412b844111ce1ffc31e865b0cc216f4145886903a62ccc5f5869f041617cc0f381e90ade1c0c15a87b1017a189c413842309420e8408341a58266115c0178c5a818304cc3ff84d3034a24840eb823b04a200bc46a827f018223dc1d1892d14ca02f4177882683af04cc0d2892111ce1ffc0b384d3040600bc46a8407083223dc28b838d08c211a4227845103ae1172101c133034a24840b384d304ae106447b838d14b2144c49641a582661084254860a82cf0cb421c85d909a604cc254802f02ce101c2424167887217642698ae502ce10e4254802f099604cc46a8203034a0a12101c4390bb2134c57284a90bb204cc28b4167895210e42ec84d30266059c572851682cf12a421c85d909a604cc0b38ae51241059e21c85d909a604cc287816715ca209a0b3c441095a0fac21c840f0bb2134c09980bd099a100c0b3866309ea09020b3cae5026621a43ff84410766090c0b3858f072e2fac0e6816b01f2118c10187de8873133412b843906590d8e1b184468a2f23dc53c89208a270ed422c450b869a1152206c5d909a62b9409984d3080e142c07d84a9081a0bb4434440d8bb2144c599840c8a271764572450b8bb2134c0998ae50a15133620785cd0a86133416f85cd081e2e2c328851301f5145616f88a08a2712b428984cd05de0b7c32986510bb2134c40680bd15ca109c0ca8a6511320e5c54984688a271334283c2df0266228a266c5cd081e04cc28982e30a86228c28982e30b9a103c26684ad1715133628982e3081e04cc28d84cb099a194c32885d906420c9c453850706220a1c00645138b9a194420785d909a604cc1f684cd095212b407d850f04760c7c19383210b06229a287c23d00021212285ca7911ed142619088a68a0f0f9c25080fb0a0729e4448448595ca235221cc4cb08b10d561ab835500f9100e2de8441080e26aa1f4c25708b10dae1a98454865b103c19642c98882090c1e9406d80de01b41b582c882cf2b94532892c82c3059c0b042f18aba15543488570808f17cc27380470716100a107c187041d08ce468813311a9085624683b5090907963ec8a9511862ec41198beb11821abc26983030442164c1c882151196113453282f10526082c10881e501de0b3c2b742158d5e134c10a817b017a156c07982f58a3a03441344233970a234c33486771706085611986ae820b2f4405e810502ee2fe410a428981ce0fa421c82f50512232a280c40b0d5d0dc60c8819f06e1106612185b0825f0f9c27c80d3025e16ec1cd423386ee127420c416384660fac2fc830f02c6105a1acc35908dd13fe069846e89f3) (ReplayFast.packedGroup 6 0xdb4050811901f505460a0880d05be00f20a5c15d0701050e44f842506fd0506177803c8237179408cc00509a6044a083c28b068e192421984c080f70efc1a6807b032a08fa060c03d05be0f1a050c03d013b057408340978006145201ec09d04a200f410f8097064e030405080e7013a00f408ac2e101bd0396066814a814302844138097064a025c0508827013a00f40e183270285038600183da81bf033411140c1864a025a04ec0a1012e00f4170809c81430bcc01e409d82320a5204bc1f30079014605e8ace807b025c01e88530646014204bc03d012e21a407283ae812f00f40a8885280ef13dc5e0403d80a2025c191807702be025c028803d01ca026201ec15f007a014404b80770a22026603e8b3480ef014404b807706460fca03ec35d023501de01e815f04a233f201ec097052a000401e8051064e030201ec09700a200f4072832719f900f614a809700a2057c04e82c5045600f42898499076a109c11d88a301be0cd4035403d925a0c8c18d88bd00f6064c07088f7088201dc01e8335013201f418581cf0336028420888fa813b027424c83b5063604540a0845909560f3208ac3b5117a11541ae88a2813b0c8c1518115063624b445e809d066211541888433039e105a070c38d01c229320afc09702a30c9c02840e1824a296204bc09711aa04cc46880e5165a06da04bc09704ae054204bc07910220144070829502a2025c1da8215091a14f40af83ed0952058426485390351057e2128512812f054402880791022038414a80eb033e06b41ce84410b76131c0af81cf0352025c0d884250476337403a83ca8363127c12e41ad80a201e440880e1052a0544465819f170a230c0d881ad09760fa20d6c433039e0c2c0d684dd053906c6461846f0166291c0b5839e833f108425483ed084a11640cdc4250866120c24f415182a223420c8c35d0b3905460288079196a022c5c28321136a229c11782fb06ba0c3a070c4ef017a2b3c468825714ca232c1da88c10fb2091c4618495159e234453288cb11821f6412388c3088200340b581b080ef01dc070414181ca0ed428984c9050e115204cc4a10b69014604c805110120b6406682d7039205044ba825110d10506028809910120b6406980cd04a2050462181cb00a9014604c805103220a5c07580c100020a5406981510266033419f85cf11ed05460c8809900a203ac0608001052a09440a889448323064411688d4832303ac028414184ae034c066846f020e0e7424b8191033e0eb425782988183024441340518132014406080fd81560a52060c4570002024418f831d0299014611680c1013223540f5825700a20a5406980cd08de093c0cd810680a3095c22b825504f2072407e88c3088201440c8819f00fa109c1b1812080a3095c2678433039e0c2c4da81a1058e07b41f68051028103f61c68279039223043ec82d7016603f4232427984ae2a54461844104f206440cf807d084e2ca414c427984aa115c09741018166040212ac25709a612b420f816707da109428988cb14b20e344618441053210cc1b2843c849f034c12b85bb08820e740c8819f098e01f40e78427093e0a642628b9a83d7026406088d103d60a540698239819a072a0f5c5e51182115c08984d3196a07240978191033e01f403d88a70c3a0b5a097c1830009030604c822d018204bc14a830d01a603342378107073a066e24b8191033e0eb40f5412f81820a5406980cd00060b5c2398aa7130503060fe80010006209204cc0990472093c04c819b04aa095c060812f0529030612b82790942110406084b084f304cc0e98a9511ed0956116824f03a60264527894484a30394288424f813208b406381e8847308b4434409980f20c9404c829507ce094204cc0790132066c12a82570472128422084b1001a059c219830b0532109c01e84bf00f908e634082e30a06176412782570472043c12284450586199211cc23b04ae021c087823904bb02c41f6425588ae08ac063814597ce32d2087c07b021e01f2064c19b0191044e2c686a302a60e44346868f04f5026604c82f7064a234a070c433066901361ae8562805b01340a2802d022614141e085808193034c1f380c901c108fe22a838108660d1a116c40b01ca1aaa098c413026108861608268842f133c0b38660820f033412880d308e60e740834085810a2f7c079420f8c320eea0fcc23f195d07ae03e830b04a9043e1b0810e82631aa435584f109ee04c20e0c41502e9043e08783108347014c12e4179859607aa0b2c17b0ab504fe0bd898c808f10ac023412b874a108a085c03714ed038608384f8808b1234022409387e20e4a037c09301c207e409580e1012600bc1b6806f0686334c0858217027e060418d83750522059411e82e3111505960c08037148e03dc16d81550a4a0f5a09fc13307c211bc1f3814702f20c6c59f88b882170c6c455406f82560384049802f00921a041b6813f064603c41cd811b02ca0154301849107c2068c02e81c109ee051c004810b07da05e41178b6106ea0a2c046805300de1bc4170824d10ae30fc42f4165812600bc19184c30d5e13f4319413f86460384049812b005e002428c85730692051c27e81790d5e2cfc261821711e504ae0708093005e0cc409f812b1122213c6c2830f042e0592095c1f9066204ac0fc8337005e)) (q (ReplayFast.packedGroup 6 0x203409080f100020b5c05980090b0e0fb4126837900e603e44a986af076617640dc80110b1901f60ff80e080ef006417982e1022a0482039c00d00d601cc21682cd151101d60ba802280e712dc3834035806a087c00c4035805a00d4000829501ce0064026c327022900d600c803505e6209a01ac02d00320bcc221402d83e60066006802d006a01cc16c804d0032214c5df82d901ce0c8c18c85e9094a03344288b2b0d5e0bec218885715160222026c03510a6003403982d9005a061c07381c107e602ac078805512a601d435784fd1782013418d885080eb214c5df8867038201540c3800110aa176401c8a310972163c0e4858d05ae02cc00480f90366093400883b70cee0d9a00cc055082a0062039c03513b2202201cc4ed00ed00d60168039006a2cb4039800106460a5425283ce80e7300411b403b83a602f42c9839109c6298c0bd8177175e0b941be40358072039c01680350076000414a81c107e602ac18d807d117100ee0e088d0806b00e4006803b005a00d40008187167e0a8c673829501e201cc081831b00ea1abc2ec8a31053501d619884d309fa05940bf83ed0a3a04d403f827504e20ee41294073807200d400080fc806b00e4006802d006a01cc0bd80751196025426986af0bb2077c2c7858d03920e2416b85c30166123c52388c2812b05ec52f88c3091e31146c1407582f6254c05d84570fb2254406a80750d5e176461e858f0b1a0724644862b05ad01d63ec84571182134c4fc8a5f0b8a15bc1c981cd0b2501ce25286af0bb206ba01ac8c10072003414a803502f6254c05e8a630066138c5c18baf01e6230c46581650cd20344032851d079209a201ac02d001a00e401d80e7052a18f4340805f006a11d468c8073012a12f435280750b8a02640e482d7136a04ec118825e813305cc0c2867711821f642c98a950b1e0e441fb86410c36084423c80ef175d025609786af0bb2077c2c7842d0392134409482d680eb37043ec88c117d6134c25e8a5f0abe0c0c2ad85c5118610dc03a81cd07de0fe42c5830480eb10a42c9858f071218fc322842304220e846634035805a00e401d800d052a039c3ec863d0d0212cc465803500e60ef403a88c3012a134c24e81d714b2112c04d87e2812b003431e812f0c0232b404f844a806b0a5402f80e7006a05ac09784d30d4a299459d81e4806b19e43ec88c100be2fac6e082cf006a1abc2ec8c3d012a0fbc2c74095889a19243268431086e02fc2a885270606155a01ac8c10fb2134c25e86a50606171401a81e480bf07c4355403b807200b40fe8001052a017c04c803b0646000c0c5405f807207f4016805f064607f415181d314b6000414a80e7094a1aac357840505f623d410c8319117602261ae8d07061e07e4188405f807207f40008295005a039c1f980ab000e017c35784f7011206446b1405f800622bc0268d628073017c01c8323005a00e40e9869b165a025422b84a5019a18a435785d90b220e2423684a701fe069204ac22b00e3105402ec6ab09e21aa41bb8d928077026435586a906ee12940a7836f052900e60168039052a01740be83f28073017c016800d08ae070411582a319ce02540c084e3132e02e401d8b3f03ee2fac590831b02ae01c41058039039a1bfa04ac02d012a0b8c0be409580060bec06380948133101420a8942805b003401680e700ae028446a80ad064602b4050802d11aa039c04c83f2815b028401688d5001a039c18f80cd015a0a5c50282d7170e0cc418781bf03c102b6073831f019a07a2050c0a1064e00b40508001052a03ac0554093843a157c0a980930b19004e066801305ad028601680e7001a2e1415780eb06423154453851d05f613641ae804d0b3a1154044823b09f501ee274817b0abe054c05e8a6300a20f5401481770ae100b6016807b10d2202406582d7039225d4065831681230c945ce407b9a6a017c01680eb0159017e03c8810801f032c007402d80be01ec016800d01220c9418e82e3027a053202fc8a3111a00b40068121063a0c9402f888b021e27d408e405f864e065a01ec8a102e2227a016c05f005a0b8c404402d80be01ec14a800d012200f4075831d04560b8c016880e81230b8c18f407b85c6204202fc00d111a017c115807b10d20c9418e802d10a101ee03d88a2805b0c9c016407b863a03ac1158327111600b608781a1058600b406387ea80bf0034446805f10d20c94193845b1031017e4468295114600f615184e1057617941ea8ce71642054c57c821d03ee1924154832f0e2e00e413984790a1a156c0ab8b3e801b00f4176800d026600f41df85110282024435486ab01f613c44c484d3081602f4532805f09e617342898b3310bd017e1df8264801b00f4176803d05be228c01e80af01d6003401e83bf00be0dac427405f877e10cc1a3805f02960c8403d885080bf0d4c427400d807a03040a880a105be00f41df800d08aa0efc21981cf068e0e040ca8489113e109c14c849f098a2e2a006c0e70d0200f41df835706aa0d1c0d3805f113e11140588217001a133c11d8167028619941228495062502c622281cf083a02c424f8b8a80bf017c01e40a1807a0b7c2f2803d0142041c03d8544820f00f41df8107029502860608151007a0d34445832101ce0282028c4ef00a102862f2872d007a0d540d3834d077e) (ReplayFast.packedGroup 6 0x114c29581fa8013017401d8001001212a421080e906422e6c0b188a680130174193803b00ba01b44688077000211bc16a8009008a08bc23583890b1a1764084825f0586014a036c03f00ba1794038800680bb00ec006806f11aa0f84119803f136a1abc12685d900e10136184859a80770bbc01d404587c60d2201dc001012e0114026809d00ba003400082df00fa227c12084070076110403684a90842059c33081a306421754677407d85be01f4120803b02ce04243f0407d85fa0db44e08283045e042415f839880bb0b7c406803f001a0114026868103fe0004448819d113e0904203807d00fe01741bf840d0642036c44583810612021c22282450cc901fe026889f080e0004120803f001a011433a8a47148205ac1c08331151e0ccc28e8611042e10a41c283c308ee0e2444c848d08e101f6026889f080e0004120803f001a011433a80b3148e29043f0816b03ba0e04163833106fe2a3c071851d1132133c23b83aa80bb11cc1c480b305650136022804d073a0172038c00d0c3207d42c7405d8bca00341a58ae4809b013404e4059854a10d2026c04505be1794006803f15ca048c092880d148e2242022c2df00e100fe006803f008a0134429806f0bca2b9419384d3047101360578045801a01340228049809207f2022c04d008a00fc02e805880ef0c9c284405d8d02003431e869b0902179433a839d01da08d202cc00d009a01141ce800100de23541f086af0bb211f40ef404d85f21704173803f00ee0db402e4045808a0f9c6bb404580020034022836d009a01ba022c05900ee23541f088c3001a00fc3578045119630fc003407785ce01c629b88a280b3016403881fc80b300fc03b87d900b2346203bc03f05ce01763e8800700b3003433a85e50d12000430c8cc1011e2eda01dc03b080e09042dd8009032a069c0ee8229011a096c2628052807f00fc02c805d0f12214a02ec0af007f01540de8001001a0af417682250cea01741f380770b7a00fc1e8859707420e240ec859303922914109407780ba016403b8327019101de17689cd00b901ce308812a80bb0bb402c82e100020134446405980aa04cc006806f046621a4099807e807b00d434d803d00e6016401ec00d005e214c006802f03e500d602a803512420a5437580fa806b0154006802f000200d443485ff10a500d602a82f3006a00f403f403580020ae402a800d11aa08f426181c304c200d416b813b0d5d00f637581750003001c006803d0002078c107403d807a008c006806f008f07cc429403d83a6293c000402d87522cc43bf8c69060d0006016832900fa000201dc40702ba034c2dd4001805a000419480770059000601d8001005a17c430a403b807a00ec40480eb005900ee177803a807b0bb401dc00d047a00b42f882f3064a056a016c02d001a01bc119803b045614dc4a2403b805a04cc006806f0f3a08ca016c02d00760c94468832900f900ee016800d00de047a016c02d065200ec016803d00ba024c023808b0132001c0e9817b001a19d40108c970176164c1c18094813316bc434408b81f61bac4904047812600b402e817b001a01bc01d88c10fb2022c42980bb04b21a7c64b888d012a0264461833f008e080c146818d06622d7435f4099801a05ec64b80bb052a0ecc00f88cb027e139c1c98592812b1a7c59985930be605241c98c1f1492079c633409385da003403781f280bb00ec02e82ef10361004413405d801a01bc02e403b812600b42718b21007600d2049c02d065210fc177800d08ae00bc460802d0126025401d8852812b00b404981ff006b02f44dc83950069024e0068457005e017603c823c805b01f402e802d00ef0a540668be712e90176006802d0d1205ba016c00d005a01bc03b402d801a01bc46a82d3012600b414a84a516fd00b6006806f11aa01741698d1901261f64460803d001a19d42c785d90be6178c6b78a9505c2214c12c86af09a60c0c016409385c2022a032cd8108e501760328093104e1bac02e409385de0196006806f047a0b8c169403d801a012401e81fc806b05ec27180bd1ba900b601682cb02f22cbc292862307ed00b634985710ade15640f386668023102c2d9400d801a004404a80ab005a00d4274817b017601942f28051013101960bd897b0a3a0c8416f889f1116106c285404b8c0e05ec4bd84e9064202ec5248b5b01e6019404985ef08761e5438e87390096049c054810c806b003404a8011006a027c0a2836d0bca026c0668b7c8137138404d40ab802202861778b40813f01f4008409b8e5a044a04cca5f01250256008879d002200d400684130bf61aac2788095026235ec0bd84d3040206ac05e80330972059407983dd02aa10bc3d2409580220bbc12540898006228203fc2e7114501f61b68076806b004401a802d00fa0ca43ce407d83a601f44ba8b2d128901f61b6863d00ef0b7c169407385da015a038c2ed178500f616f803c806b004420986a90bb22ccc016c01100470b7c0cc4019817a138c0bd803302ca03cc17a88ca802300640f9802306460042011c02d004600d4008801903fe01c402a85e900e612940d7407584de1632039c2950002092a01ac011003200b4011832501ca071a011c2f30031004600c80350022008c20a8074802300b401a801903fe003403b818100fa1a0417982e10386))) (q (q (ReplayFast.packedGroup 6 0x8c006802f0fb2230433a8005006a00b45f58183114e1a545ea8031040a2fa43818015003a30ac0e8833d198500560068457005e004446080030cea0014011800b006a00040c188a70d2a1f64018820517d62fa4381870f0a4a0f6400a82ea8063003422b802f00223462016c029001a0044015c2e3047900a60068457005e0044446401b8a3a14a4068822080230b7c00840158c3e154a008c0290002115c00585ff0455002e0068457005e002c008801500330b84429401585be0046006863d08ae09b4176884f0017002c0068003000a18f4340802308ae00bc000801111821f6446a849100862b6402f80191185004616f800b00222e6459d801a802300446cb8b3b180d00460068003000a002c5f58015005a004427180b902f602f40198165005603cc294872f01b900b600680030cea00140058043002a2fac5e88bd5005a112401581cd04ee114405b82d1049207146e283de805b1d1c0e88031054a1d92008c0010c85002e00880030046002c1718010805709ac224401180460044177843e8023003431e845704d9002e00588268007000c00840298046228a008c8a1001a115c01780108047008c001c0010005008e01481ff0d36003422b802f000a00ac01182af118201ec11e4023805600a400284e11642008c03d8005001a13840118321000200b41208ae50bb2203c01cc1090fd5008e16f8022805b0014006868900ce0dba015c00d08ae00bc1778078805300343448457000a019c01e4025800a003416d8c950a4204e42b84023800a0034344806708ae00bc169400995920032002c00100060014450800d001200bc002801185be07f2002c0050012004437140058052002400880010b6e008c014800900220a540ae800d004a248400284d301f62b9420382dc804b0a540ae840b0009008e008800910ba0044004834e8023008c008800d001200bc03c402380520004011800d00220024017818280470034008823d0046002433a8beb005e1f644608029114e1a5401683d500560014269841f095a1a8c0a98303048e0fb4096858b014a021c01f802508ba15bc382867305fe19bc296852b026e0b0425a402b80220034004802f005a229c000861d0dce00440068009005e008c46087d9047a19d45f5802d07aa05ac01c88c30052089c131802b0456229c34a80010bb2178401d8be9025a162c012856f0e0a113c33982ff0cde14b4295813705821eda012c00d0d2a19d40f38bd717a600942278bf907bd00ee220824306e100e606780b7148d00ae0068009005e00444608023047a19d4453802d0d2a2fac0148001196a0cac2f2811b039a044c0b58aa308be2fe401580f917d200c4156402d80220034004802f114e008c11e81ff17d61f644608029000208cc46a832b0816016c0db816b0946121c02080390bb232e461e8071005a230c1e580c307a500b601b8059160203dc2a5802c807300a42804011807600e4008800904560034014815d0cea0004120840707020134198844506662a3c308851d042d00ee0048029007200ec006802f05d100ee01c8011001a008c014815d000219d4004802f000a08ac0b38241080e052c19883330c221984222834505a500e6008800d0d12008c2ee802902ba002401785e515ca1cb461e84d309b6009c17780f4804f00040138001001a1d4c32a835080230b7c0148011114500ae33a85690109008e0068009005e008c42982e1001a008c004802f10a60bcc0904029805200245be802a805300ac01d82df101a00e42778029001a01145f58ae50bde17843448675017a2e641ad830316420ad4525803f010634a40b68bf2808b011401cc02b00020b7c45183a7055617ec2a080d7171500a60068009005e16b402383b3007213bc006802b0012000405e8ae50bb217942f085ef00aa2c841ad80290482101c22081db10be0cbc33082b70efe01ca023c03b007213bc01582ed1012011c42b40398056000402883a704ca0aac2a382ed0071014643482ed0055011e05e8a4a80770bbc015c03b00560034004802f135900ae01d8009001a00ac31e82e304d9011606c800c80570034004802f052a08ac11984ef15ca002414a84ef001a1a24017867506422fac2f785e100761f6446080b9019e04b446183890b161284220804503120b24465802b089a0844106867304ce06ec030404589de2fac05c812d0712033c00686890cea00fc22e86730e4606ec10681b50b4100fe53280290ade0cbc1b4403b8012003401780010076214c61a821a8077003411e8009052a00bc01d8233000223540db80bd17d600fc269846308d2029c6e987d911820ecc1478288807f003411e8009052a00bc01d8233017a05dc5f588d50fb2230433a8001007e0bf435785d903be30f42c684b90722011405e867502da07bc5d284930add01163ec88c118ae0d0432482930ac900fe006823d052a02f45f5802f0fb2230433a805b114e05ac0828bd117f203e407981cd040e183c5d682b080770034004802f047a011c004829509de003405e802f0fb2230433a805114ca2b9411588cb0bc217bc5f5824706060ad423488c3065e15bc1c4877f09360622004c00d0076012400480d3019a0192004c05d064e00fc006803b00120f9c11e87d9091a232c1ce88c3006e044468c8037001a0f1462c8d690c3e079c1c785610716) (ReplayFast.packedGroup 4 0x5ec02580bb0abe304c64b82cb016a15bc0e680690049002e006800b009200441c18003052a033415940118006002c14a8005000200343408159003a0b8c00380130022002c00a8005001a19d40018147030e163c57284d709ca008400b858d0046006c01b89a7039a03dc05180c48037002c00182950002045400d4023801a001400183930bfa187c3bb842306be1c9c1d2401b80ae0012008c01300160054006801d003600ac0068005030e304c350898d0ab61484008833905222e1a00dc00b002a0074170801a803b1a04001800b052a0014000800d02b2002c00a800500020074031831d0c850076006800b003a08f400a82f3003500760058003052a000407380de8027002c0018295000a000400982808037002c0488852802b003403788d48027033410d400b85be223c16f8003112e002c25281af09aa002a008c00d0cea001434486a30bde0b2c0a9846708f21cd46158cf716b5002e16f80110016228c0cc800d0d120284002867506da000c16987d10bca00240c78373019a30f4124820909a611cc01381d507122f445ea810b00e9004600580010025002e44b8003800a003422b802f0046000c33a800b006a0044460801509c602e45f5802905c608f4531817b017a04fc461855b01e6006c46540158002000c22b800b0022)) (q (ReplayFast.packedGroup 3 0x80c0b4847e8013000446a88d109860014005817b002e006400484e70e6e163200cc0030002013c27540178b8a27e435740158002004446a800d000a0b84429823d001600540808a48802b0004261800d000a002c0bd88c3003e232c66b813e8023003411e80110031004e16f800680230034002800b09d2181c572815307ea0042003c00711190026002800b02f6003464b8001009e02041ff855e800f0024125800d000a06640008009001605ec6098007008617fc44f400991462234005800509d20024006800103320c8457285d90bc217bc0088823101e090401c4011800a0034005867509d2002434480030002) (q (ReplayFast.packedGroup 2 0xb7c002888f00050016006800b064e01ba001c003000a1b8c000800f000b000c003800505be0a52002c0070d020014000800d0026004446a80090c7a124408b4009800a003411e800b02f6004446a82e110a6325c05d868111a2005400483b3149200dc03580b301ee0b5c6c180d1039212dc5bf848b09fa) (ReplayFast.packedGroup 0 0x2003400182df0091000600180010111000e00280031182)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2295253 : (runProg 6 (evenMask 217) (s2295253,get4 s2295253 0) p2295253).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  intro h26 h27 h28 h30 h44 h50 h52 h58 h64 h66 h73 h90 h92 h113 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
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
  have good : Claims4 f s2295253 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3936,(R u1 Z5 1),(R u1 Z5 1)⟩,Z971,(R u37 Z1915 37),Z2795⟩,⟨⟨(R u7 Z335 7),Z4012,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u71 Z1171 71),(R (R Z2217 u105 105) u123 123),Z3052⟩,⟨⟨(R u92 Z592 92),Z4118,(R u92 Z592 92),(R u92 Z592 92)⟩,(R u30 Z1449 30),Z2365,Z3318⟩,⟨Z774,(R Z1656 u94 94),Z2487,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3955,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1041,(R u101 (R u71 Z1988 71) 101),Z2821⟩,⟨⟨Z386,(R Z4047 u27 27),Z386,Z386⟩,Z1199,Z2261,(R u30 Z3178 30)⟩,⟨⟨(R u30 Z664 30),Z4138,(R u30 Z664 30),(R u30 Z664 30)⟩,(R u30 Z1510 30),Z2385,Z3384⟩,⟨Z800,Z1765,(R (R (R Z2618 u49 49) u52 52) u179 179),Z3746⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3973,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u30 Z1081 30),Z2054,Z2863⟩,⟨⟨Z458,Z4065,Z458,Z458⟩,Z1223,(R u37 Z2285 37),(R (R Z3236 u64 64) u191 191)⟩,⟨⟨(R Z702 u94 94),Z4161,(R Z702 u94 94),(R Z702 u94 94)⟩,(R Z1574 u27 27),Z2421,Z3469⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R (R Z1843 u44 44) u52 52) u164 164),(R Z2696 u114 114),Z3895⟩⟩,⟨⟨⟨(R u7 Z312 7),Z3992,(R u7 Z312 7),(R u7 Z312 7)⟩,(R Z1128 u94 94),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2909⟩,⟨⟨Z538,Z4093,Z538,Z538⟩,(R u92 (R u90 Z1422 90) 92),Z2341,Z3300⟩,⟨(R u71 Z742 71),Z1595,Z2463,Z3598⟩,⟨(R (R Z913 u66 66) u114 114),(R u101 Z1889 101),(R u50 Z2758 50),Z3916⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z3940,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,(R (R Z991 u28 28) u148 148),(R u101 Z1936 101),(R Z2802 u114 114)⟩,⟨⟨(R u7 Z341 7),Z4016,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1177,(R Z2221 u123 123),(R u57 Z3106 57)⟩,⟨⟨(R Z620 u5 5),Z4124,(R Z620 u5 5),(R Z620 u5 5)⟩,(R Z1473 u157 157),Z2369,Z3323⟩,⟨Z778,Z1712,(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3959,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1050,Z2011,Z2832⟩,⟨⟨(R u1 Z398 1),Z4051,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1203,Z2265,(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨⟨Z679,Z4143,Z679,Z679⟩,(R u30 Z1520 30),Z2392,Z3390⟩,⟨Z805,Z1791,Z2626,Z3756⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3978,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u30 Z1094 30),Z2060,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z479,Z4070,Z479,Z479⟩,Z1228,(R Z2299 u173 173),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u7 Z707 7),Z4165,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1581,Z2432,Z3501⟩,⟨Z864,Z1865,(R u37 Z2716 37),Z3899⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3997,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1137 7),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z2921 57)⟩,⟨⟨Z547,Z4101,Z547,Z547⟩,(R u92 Z1426 92),Z2345,Z3304⟩,⟨(R u71 Z751 71),Z1604,Z2471,Z3603⟩,⟨Z924,(R u101 Z1896 101),(R u50 Z2766 50),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3945,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R (R Z996 u28 28) u52 52) u148 148),(R u101 Z1940 101),Z2806⟩,⟨⟨(R Z360 u136 136),(R Z4038 u27 27),(R Z360 u136 136),(R Z360 u136 136)⟩,Z1187,Z2252,(R u57 Z3116 57)⟩,⟨⟨Z629,Z4128,Z629,Z629⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2373,Z3328⟩,⟨Z788,(R u50 Z1729 50),(R (R (R u50 (R Z2564 u49 49) 50) u52 52) u178 178),Z3670⟩⟩,⟨⟨⟨Z158,Z3964,Z158,Z158⟩,Z1056,Z2028,Z2837⟩,⟨⟨(R Z410 u137 137),Z4056,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1210,Z2271,Z3211⟩,⟨⟨Z685,Z4148,Z685,Z685⟩,Z1553,Z2404,Z3425⟩,⟨Z810,(R Z1817 u97 97),(R Z2645 u123 123),Z3820⟩⟩,⟨⟨⟨Z293,Z3983,Z293,Z293⟩,Z1108,(R u57 Z2074 57),Z2887⟩,⟨⟨Z493,Z4075,Z493,Z493⟩,(R u57 Z1254 57),(R (R Z2325 u105 105) u125 125),Z3291⟩,⟨(R u7 Z716 7),Z1585,Z2437,Z3521⟩,⟨Z876,Z1869,(R u101 Z2736 101),(R Z3905 u27 27)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4002,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1146 7),(R (R Z2167 u105 105) u122 122),(R u57 Z2928 57)⟩,⟨⟨(R (R Z567 u28 28) u140 140),Z4109,(R (R Z567 u28 28) u140 140),(R (R Z567 u28 28) u140 140)⟩,(R u92 (R u90 Z1433 90) 92),Z2353,Z3308⟩,⟨Z764,(R u30 Z1609 30),Z2479,Z3611⟩,⟨Z947,(R u37 Z1906 37),(R u50 Z2771 50),Z3925⟩⟩⟩,⟨⟨⟨⟨Z88,Z3950,Z88,Z88⟩,Z1028,(R u37 (R u7 Z1962 7) 37),Z2811⟩,⟨⟨(R u71 Z366 71),(R Z4042 u27 27),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1194,Z2256,(R u57 Z3124 57)⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4133,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,(R u30 Z1502 30),Z2377,Z3359⟩,⟨Z796,Z1749,Z2594,Z3694⟩⟩,⟨⟨⟨Z163,Z3969,Z163,Z163⟩,Z1067,Z2033,Z2855⟩,⟨⟨Z447,Z4061,Z447,Z447⟩,Z1219,Z2276,(R (R Z3232 u64 64) u191 191)⟩,⟨⟨Z693,Z4152,Z693,Z693⟩,Z1562,Z2414,Z3443⟩,⟨(R u1 Z823 1),Z1825,Z2683,Z3825⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3988,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1123 u94 94),Z2122,Z2903⟩,⟨⟨(R Z514 u27 27),Z4082,(R Z514 u27 27),(R Z514 u27 27)⟩,(R u92 Z1373 92),Z2333,Z3295⟩,⟨(R u71 Z733 71),Z1590,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3550⟩,⟨Z891,(R u37 Z1880 37),Z2753,Z3909⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4007,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1163 71),(R (R Z2191 u44 44) u171 171),(R u57 Z3002 57)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4113,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R u92 Z1438 92),Z2358,Z3313⟩,⟨Z770,(R u92 Z1638 92),Z2483,Z3633⟩,⟨Z961,(R u37 Z1910 37),Z2783,Z3932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3937,(R u1 Z6 1),(R u1 Z6 1)⟩,Z973,(R Z1931 u166 166),Z2799⟩,⟨⟨(R u7 Z338 7),Z4013,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u71 Z1172 71),(R Z2218 u105 105),(R u92 Z3096 92)⟩,⟨⟨Z599,Z4119,Z599,Z599⟩,(R u30 Z1450 30),Z2366,Z3319⟩,⟨Z775,(R u37 (R u1 Z1666 1) 37),(R u121 (R u113 Z2525 113) 121),Z3647⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3956,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1044 u5 5),(R u101 (R u71 Z1997 71) 101),Z2824⟩,⟨⟨(R u1 Z389 1),(R Z4048 u27 27),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1200,Z2262,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨(R u30 Z668 30),Z4139,(R u30 Z668 30),(R u30 Z668 30)⟩,(R u30 Z1514 30),Z2386,Z3385⟩,⟨Z802,Z1773,(R u113 Z2621 113),Z3752⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3975,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u30 Z1087 30),Z2056,Z2869⟩,⟨⟨(R Z461 u26 26),Z4067,(R Z461 u26 26),(R Z461 u26 26)⟩,Z1224,(R u37 Z2287 37),Z3247⟩,⟨⟨(R Z703 u94 94),Z4162,(R Z703 u94 94),(R Z703 u94 94)⟩,(R Z1578 u27 27),Z2424,Z3470⟩,⟨(R u65 Z849 65),(R (R (R Z1844 u44 44) u52 52) u164 164),(R Z2697 u114 114),Z3896⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3994,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1129,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2910⟩,⟨⟨(R Z540 u73 73),Z4095,(R Z540 u73 73),(R Z540 u73 73)⟩,(R u92 (R u90 Z1423 90) 92),Z2342,Z3301⟩,⟨(R u71 Z745 71),Z1597,Z2464,Z3599⟩,⟨Z917,(R u101 Z1891 101),(R u50 Z2760 50),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3941,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R (R Z992 u28 28) u52 52) u148 148),(R u101 Z1937 101),Z2803⟩,⟨⟨(R u7 Z342 7),(R Z4034 u27 27),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1182,(R (R Z2222 u105 105) u123 123),(R u57 Z3110 57)⟩,⟨⟨(R Z621 u5 5),Z4125,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1487,Z2370,Z3324⟩,⟨Z780,(R u50 Z1724 50),(R u50 Z2560 50),Z3665⟩⟩,⟨⟨⟨Z141,Z3960,Z141,Z141⟩,Z1051,Z2022,Z2833⟩,⟨⟨(R u1 Z401 1),Z4053,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1205,Z2266,(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨⟨Z680,Z4144,Z680,Z680⟩,(R u30 (R Z1521 u26 26) 30),Z2394,Z3415⟩,⟨Z807,Z1799,(R u113 Z2633 113),Z3757⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3979,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1099 u150 150),Z2061,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u90 Z482 90),Z4071,(R u90 Z482 90),(R u90 Z482 90)⟩,Z1229,(R u101 Z2304 101),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u7 Z710 7),Z4166,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1582,Z2433,Z3505⟩,⟨Z865,Z1866,(R (R Z2722 u49 49) u181 181),Z3900⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3998,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1139 7),(R (R Z2164 u105 105) u122 122),(R u57 Z2922 57)⟩,⟨⟨Z548,Z4103,Z548,Z548⟩,(R u92 Z1428 92),Z2346,Z3305⟩,⟨Z758,Z1605,Z2473,Z3604⟩,⟨(R Z938 u27 27),(R u101 Z1901 101),Z2767,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3946,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1019,(R u101 Z1941 101),Z2807⟩,⟨⟨(R u71 Z362 71),(R Z4039 u27 27),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1189,Z2253,(R u57 Z3117 57)⟩,⟨⟨Z635,Z4129,Z635,Z635⟩,(R (R Z1497 u94 94) u125 125),Z2374,Z3351⟩,⟨Z791,Z1730,(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z3689⟩⟩,⟨⟨⟨Z159,Z3965,Z159,Z159⟩,Z1058,Z2029,Z2839⟩,⟨⟨Z440,Z4057,Z440,Z440⟩,Z1212,Z2272,Z3225⟩,⟨⟨Z687,Z4149,Z687,Z687⟩,Z1555,Z2408,Z3427⟩,⟨Z811,Z1818,Z2678,Z3821⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3984,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1109,(R u57 Z2076 57),Z2888⟩,⟨⟨Z494,Z4076,Z494,Z494⟩,(R (R Z1256 u26 26) u27 27),Z2329,Z3292⟩,⟨(R u7 Z722 7),Z1586,Z2439,Z3522⟩,⟨(R u50 Z877 50),Z1870,(R u113 (R u101 Z2738 101) 113),(R Z3906 u27 27)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4003,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1148 7),(R (R Z2168 u105 105) u122 122),(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u185 185)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4110,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R u92 (R u90 Z1434 90) 92),Z2354,Z3309⟩,⟨Z765,(R u30 Z1620 30),Z2480,Z3612⟩,⟨Z948,(R u37 Z1907 37),(R u50 Z2772 50),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3951,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1030,(R u37 (R u7 Z1971 7) 37),Z2813⟩,⟨⟨(R u71 Z367 71),(R Z4043 u27 27),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1195,Z2257,Z3158⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4135,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,(R u30 Z1503 30),Z2380,Z3372⟩,⟨Z797,(R (R (R Z1761 u66 66) u97 97) u114 114),Z2613,Z3696⟩⟩,⟨⟨⟨Z164,Z3970,Z164,Z164⟩,(R Z1072 u69 69),Z2034,Z2856⟩,⟨⟨Z451,Z4062,Z451,Z451⟩,Z1220,(R u37 Z2278 37),(R (R Z3233 u64 64) u191 191)⟩,⟨⟨Z696,Z4158,Z696,Z696⟩,Z1563,Z2415,Z3445⟩,⟨(R u1 Z825 1),Z1831,Z2690,Z3854⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3989,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1124 u94 94),Z2124,Z2906⟩,⟨⟨(R Z518 u27 27),Z4085,(R Z518 u27 27),(R Z518 u27 27)⟩,(R u92 Z1375 92),Z2335,Z3296⟩,⟨(R u71 Z736 71),Z1591,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3551⟩,⟨(R u90 Z892 90),(R u37 Z1883 37),(R u50 Z2754 50),Z3910⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4008,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1165 71),(R (R Z2193 u44 44) u171 171),(R u57 Z3010 57)⟩,⟨⟨(R u92 Z578 92),Z4114,(R u92 Z578 92),(R u92 Z578 92)⟩,(R u92 Z1445 92),Z2359,Z3315⟩,⟨Z771,(R u92 Z1639 92),Z2484,Z3635⟩,⟨Z964,(R u37 Z1911 37),Z2788,Z3933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3938,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z976,(R u101 Z1933 101),(R Z2800 u114 114)⟩,⟨⟨(R u7 Z339 7),Z4014,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1174 71),(R (R Z2219 u105 105) u123 123),(R u92 Z3097 92)⟩,⟨⟨Z609,Z4122,Z609,Z609⟩,(R u30 Z1451 30),Z2367,Z3321⟩,⟨Z776,(R u37 (R u1 Z1672 1) 37),(R u121 (R u113 Z2529 113) 121),Z3651⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3957,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1046 u5 5),(R u101 (R u71 Z1999 71) 101),Z2829⟩,⟨⟨(R u1 Z392 1),(R Z4049 u27 27),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1201,Z2263,Z3198⟩,⟨⟨(R u30 Z671 30),Z4140,(R u30 Z671 30),(R u30 Z671 30)⟩,(R u30 Z1515 30),Z2388,Z3386⟩,⟨Z803,Z1787,(R u113 Z2623 113),Z3753⟩⟩,⟨⟨⟨Z247,Z3976,Z247,Z247⟩,(R u30 Z1091 30),Z2057,Z2875⟩,⟨⟨(R Z465 u26 26),Z4068,(R Z465 u26 26),(R Z465 u26 26)⟩,Z1226,(R u37 Z2290 37),Z3257⟩,⟨⟨(R Z704 u94 94),Z4163,(R Z704 u94 94),(R Z704 u94 94)⟩,(R Z1579 u27 27),Z2427,Z3475⟩,⟨(R u113 (R u65 Z853 65) 113),Z1856,Z2700,Z3897⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3995,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1132 7),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2911⟩,⟨⟨(R Z541 u73 73),Z4097,(R Z541 u73 73),(R Z541 u73 73)⟩,(R u92 (R u90 Z1424 90) 92),Z2343,Z3302⟩,⟨(R u71 Z746 71),Z1598,Z2466,Z3601⟩,⟨Z918,(R u101 Z1892 101),(R u50 Z2764 50),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3943 u27 27),(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R (R Z994 u28 28) u52 52) u148 148),(R u101 Z1938 101),(R Z2804 u114 114)⟩,⟨⟨(R u7 Z343 7),(R Z4035 u27 27),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1183,Z2250,(R u57 Z3111 57)⟩,⟨⟨(R Z625 u5 5),Z4126,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R Z1494 u89 89) u94 94),Z2371,Z3325⟩,⟨Z782,(R u50 Z1726 50),(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z3666⟩⟩,⟨⟨⟨Z155,Z3961,Z155,Z155⟩,Z1053,Z2025,Z2834⟩,⟨⟨(R u1 Z402 1),Z4054,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1206,Z2267,(R (R Z3208 u94 94) u125 125)⟩,⟨⟨Z682,Z4145,Z682,Z682⟩,(R u30 (R Z1525 u26 26) 30),Z2398,Z3417⟩,⟨Z808,(R Z1813 u97 97),(R u113 Z2636 113),Z3810⟩⟩,⟨⟨⟨Z287,Z3980,Z287,Z287⟩,Z1105,(R u57 Z2067 57),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u90 Z485 90),Z4072,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1233,(R u101 Z2311 101),(R Z3262 u123 123)⟩,⟨⟨(R u7 Z713 7),Z4167,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1583,Z2434,Z3506⟩,⟨(R u50 Z868 50),Z1867,(R u101 Z2729 101),Z3901⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4000 u27 27),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1143 7),(R Z2165 u105 105),(R u57 Z2924 57)⟩,⟨⟨Z551,Z4104,Z551,Z551⟩,(R u92 (R u90 Z1431 90) 92),Z2347,Z3306⟩,⟨Z759,Z1606,Z2476,Z3609⟩,⟨(R Z942 u27 27),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2768,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3948,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1023,Z1957,Z2808⟩,⟨⟨(R u71 Z363 71),(R Z4040 u27 27),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1191,Z2254,(R u57 Z3118 57)⟩,⟨⟨Z641,Z4130,Z641,Z641⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2375,Z3352⟩,⟨Z794,(R u50 Z1732 50),(R (R (R u50 (R Z2566 u49 49) 50) u58 58) u178 178),Z3690⟩⟩,⟨⟨⟨Z160,Z3966,Z160,Z160⟩,Z1060,Z2030,Z2841⟩,⟨⟨Z441,Z4058,Z441,Z441⟩,Z1215,Z2273,Z3226⟩,⟨⟨Z689,Z4150,Z689,Z689⟩,Z1556,Z2409,Z3430⟩,⟨(R u1 Z814 1),Z1819,Z2679,Z3823⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3985,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1112,(R u57 Z2080 57),Z2895⟩,⟨⟨Z497,Z4077,Z497,Z497⟩,(R u92 (R u90 Z1328 90) 92),Z2330,Z3293⟩,⟨(R u7 Z723 7),Z1588,Z2444,Z3524⟩,⟨(R u50 Z880 50),(R u37 Z1875 37),(R u101 Z2742 101),Z3907⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4005,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1149 7),Z2170,(R u57 Z3000 57)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4111,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R u92 (R u90 Z1435 90) 92),Z2355,Z3310⟩,⟨Z768,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2481,Z3613⟩,⟨Z954,(R u37 Z1908 37),Z2777,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3952,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1032,(R u37 (R u7 Z1973 7) 37),Z2815⟩,⟨⟨(R u71 Z368 71),(R Z4045 u27 27),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1196,Z2258,(R u30 Z3167 30)⟩,⟨⟨Z652,Z4136,Z652,Z652⟩,(R u30 Z1504 30),Z2382,Z3373⟩,⟨Z798,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z2615 u49 49) u52 52) u179 179),Z3742⟩⟩,⟨⟨⟨Z185,Z3971,Z185,Z185⟩,(R Z1075 u69 69),Z2051,Z2859⟩,⟨⟨Z453,Z4063,Z453,Z453⟩,Z1221,(R u37 Z2281 37),(R (R Z3234 u64 64) u191 191)⟩,⟨⟨(R Z699 u94 94),Z4159,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1568,Z2418,Z3446⟩,⟨(R (R Z833 u49 49) u145 145),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2692,Z3866⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3990,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1126 u94 94),Z2126,Z2907⟩,⟨⟨(R Z519 u27 27),Z4087,(R Z519 u27 27),(R Z519 u27 27)⟩,(R (R Z1393 u89 89) u123 123),Z2336,Z3298⟩,⟨(R u71 Z739 71),Z1592,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3559⟩,⟨(R u90 Z895 90),(R u37 Z1885 37),Z2755,Z3913⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4009,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1167 71),(R (R Z2194 u44 44) u171 171),(R u57 Z3011 57)⟩,⟨⟨(R u92 Z588 92),Z4115,(R u92 Z588 92),(R u92 Z588 92)⟩,Z1447,Z2361,Z3316⟩,⟨Z772,(R u92 Z1649 92),Z2485,Z3642⟩,⟨Z966,(R u37 Z1912 37),Z2793,Z3934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3939,(R u65 Z26 65),(R u65 Z26 65)⟩,Z982,(R u101 Z1934 101),(R Z2801 u114 114)⟩,⟨⟨(R u7 Z340 7),Z4015,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1175 71),(R (R Z2220 u105 105) u123 123),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z618,Z4123,Z618,Z618⟩,(R u30 Z1452 30),Z2368,Z3322⟩,⟨Z777,(R u37 (R u1 Z1677 1) 37),(R u121 (R u113 Z2532 113) 121),Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3958,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1049 u5 5),(R u101 (R u71 Z2000 71) 101),Z2830⟩,⟨⟨(R u1 Z395 1),Z4050,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1202,Z2264,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R Z674 u142 142),Z4142,(R Z674 u142 142),(R Z674 u142 142)⟩,(R u30 Z1516 30),Z2389,Z3388⟩,⟨Z804,Z1788,(R u113 Z2624 113),Z3754⟩⟩,⟨⟨⟨Z267,Z3977,Z267,Z267⟩,(R u30 Z1093 30),Z2058,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u90 Z478 90),Z4069,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1227,(R u37 Z2291 37),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z705,Z4164,Z705,Z705⟩,Z1580,Z2430,Z3500⟩,⟨(R u113 (R u65 Z856 65) 113),Z1861,(R u37 Z2703 37),Z3898⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3996,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1135 7),(R (R Z2142 u58 58) u170 170),(R u57 Z2919 57)⟩,⟨⟨Z546,Z4099,Z546,Z546⟩,(R u92 Z1425 92),Z2344,Z3303⟩,⟨(R u71 Z749 71),Z1603,Z2470,Z3602⟩,⟨Z921,(R u101 Z1895 101),(R u50 Z2765 50),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3944,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R (R Z995 u28 28) u52 52) u148 148),(R u101 Z1939 101),(R Z2805 u114 114)⟩,⟨⟨(R u7 Z344 7),(R Z4036 u27 27),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1184,Z2251,(R u57 Z3112 57)⟩,⟨⟨Z628,Z4127,Z628,Z628⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2372,Z3327⟩,⟨Z787,(R u50 Z1728 50),(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),Z3668⟩⟩,⟨⟨⟨Z156,(R Z3963 u27 27),Z156,Z156⟩,Z1054,Z2026,Z2836⟩,⟨⟨(R u1 Z405 1),Z4055,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1209,Z2270,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨Z683,Z4146,Z683,Z683⟩,(R u30 (R Z1526 u26 26) 30),Z2401,Z3424⟩,⟨Z809,(R Z1814 u97 97),Z2639,Z3816⟩⟩,⟨⟨⟨Z288,(R Z3982 u27 27),Z288,Z288⟩,Z1106,(R u57 Z2070 57),Z2886⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z4074,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,(R u57 Z1253 57),(R u101 Z2317 101),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u7 Z714 7),Z1584,Z2435,Z3519⟩,⟨(R u50 Z871 50),Z1868,(R u113 (R u101 Z2732 101) 113),Z3902⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4001,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1145 7),(R (R Z2166 u105 105) u122 122),(R u57 Z2925 57)⟩,⟨⟨Z557,Z4107,Z557,Z557⟩,(R u92 (R u90 Z1432 90) 92),Z2348,Z3307⟩,⟨Z761,(R u30 Z1608 30),Z2477,Z3610⟩,⟨(R Z943 u27 27),Z1905,(R u50 Z2770 50),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3949,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1025,Z1958,Z2810⟩,⟨⟨(R u71 Z365 71),(R Z4041 u27 27),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1193,Z2255,(R u57 Z3123 57)⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z4131,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,(R (R Z1499 u89 89) u125 125),Z2376,Z3353⟩,⟨Z795,Z1734,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3691⟩⟩,⟨⟨⟨Z161,Z3968,Z161,Z161⟩,Z1064,Z2031,Z2843⟩,⟨⟨Z444,Z4060,Z444,Z444⟩,Z1217,Z2274,Z3231⟩,⟨⟨Z691,Z4151,Z691,Z691⟩,Z1557,Z2411,Z3441⟩,⟨(R u1 Z817 1),Z1822,Z2680,Z3824⟩⟩,⟨⟨⟨(R u7 Z303 7),Z3987,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1121,Z2117,Z2896⟩,⟨⟨Z500,Z4078,Z500,Z500⟩,(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),Z2332,Z3294⟩,⟨(R u7 Z725 7),Z1589,Z2450,Z3545⟩,⟨(R u50 Z883 50),(R u37 Z1876 37),(R u113 (R u101 Z2745 101) 113),Z3908⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4006,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1158 71),Z2188,(R u57 Z3001 57)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4112,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R u92 (R u90 Z1436 90) 92),Z2356,Z3312⟩,⟨Z769,(R u92 Z1637 92),Z2482,Z3632⟩,⟨Z958,(R u37 Z1909 37),Z2781,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3953,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1034,(R u37 (R u7 Z1974 7) 37),Z2817⟩,⟨⟨(R u71 Z369 71),(R Z4046 u27 27),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1197,Z2260,(R u30 Z3168 30)⟩,⟨⟨Z653,Z4137,Z653,Z653⟩,(R u30 Z1509 30),Z2383,Z3382⟩,⟨Z799,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z2616 u49 49) u52 52) u179 179),Z3743⟩⟩,⟨⟨⟨Z187,Z3972,Z187,Z187⟩,Z1076,Z2053,Z2862⟩,⟨⟨Z455,Z4064,Z455,Z455⟩,Z1222,(R u37 Z2284 37),(R (R Z3235 u64 64) u191 191)⟩,⟨⟨(R Z701 u94 94),Z4160,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1569,Z2420,Z3449⟩,⟨(R u65 Z843 65),(R (R (R Z1842 u44 44) u52 52) u164 164),(R Z2695 u114 114),Z3868⟩⟩,⟨⟨⟨(R u7 Z311 7),Z3991,(R u7 Z311 7),(R u7 Z311 7)⟩,(R Z1127 u94 94),Z2135,Z2908⟩,⟨⟨Z529,Z4089,Z529,Z529⟩,(R u92 (R u90 Z1421 90) 92),Z2340,Z3299⟩,⟨(R u71 Z740 71),Z1594,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3560⟩,⟨(R u90 Z901 90),(R u37 (R Z1888 u5 5) 37),Z2757,Z3915⟩⟩,⟨⟨⟨Z334,Z4010,Z334,Z334⟩,(R u71 Z1169 71),(R (R Z2195 u44 44) u171 171),(R u57 Z3013 57)⟩,⟨⟨(R u92 Z591 92),Z4117,(R u92 Z591 92),(R u92 Z591 92)⟩,(R u30 Z1448 30),Z2362,Z3317⟩,⟨Z773,(R u92 Z1650 92),Z2486,Z3644⟩,⟨Z970,(R u37 Z1913 37),Z2794,Z3935⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2295253 ok2295253)
