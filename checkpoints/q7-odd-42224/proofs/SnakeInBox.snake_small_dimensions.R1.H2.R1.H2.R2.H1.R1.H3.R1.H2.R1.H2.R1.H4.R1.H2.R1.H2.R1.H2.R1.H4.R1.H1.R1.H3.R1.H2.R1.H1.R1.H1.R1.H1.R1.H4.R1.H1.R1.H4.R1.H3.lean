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
private def s2295883 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 105564391079976) (lf 155653) (lf 155653)) (lf 26391030824968) (lf 1958095) (lf 9372022478413690945710)) (node (node (lf 5436088337) (lf 136352327729216) (lf 5436088337) (lf 5436088337)) (lf 91880723694654925561987088) (lf 136904298930389) (lf 572022031244836926)) (node (lf 7969714099905612644488) (lf 8389091357) (lf 69825498701915) (lf 3244321)) (node (lf 123705863954585) (lf 14228750533) (lf 132506789404841) (lf 11543085063))) (node (node (node (lf 1122439) (lf 11543273516) (lf 1122439) (lf 1122439)) (lf 102816082649251) (lf 132505178546321) (lf 8892402629997261095088)) (node (node (lf 3025491222364862709779) (lf 123158724870216) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 132504104607913) (lf 8255152219) (lf 141304358904001)) (node (lf 3394345040695296950284) (lf 69823216705583) (lf 140202699579551) (lf 3326271)) (node (lf 1335331) (lf 43985364615176) (lf 15906726059) (lf 15033171975))) (node (node (node (lf 110512261177481) (lf 1491023) (lf 110512261177481) (lf 110512261177481)) (lf 1062946280693907620) (lf 46734747664404) (lf 7986798679)) (node (node (lf 117108525703317) (lf 16912449615) (lf 117108525703317) (lf 117108525703317)) (lf 12953510041) (lf 68725987057741) (lf 9482761497348356702400)) (node (lf 6375612447) (lf 140200551866543) (lf 123710025179345) (lf 3211601)) (node (lf 3020234789) (lf 1794253) (lf 110016824881924623630434348) (lf 105563317338136))) (node (node (node (lf 1302673) (lf 117660227125306) (lf 1302673) (lf 1302673)) (lf 12819226791) (lf 999917878962077846) (lf 8389501021)) (node (node (lf 963870386419851398) (lf 139652339056726) (lf 963870386419851398) (lf 963870386419851398)) (lf 4501284809600976371738) (lf 139103322218709) (lf 3178765)) (node (lf 53330676293663) (lf 17248559281) (lf 7315431461) (lf 3195245)) (node (lf 127004935774371) (lf 15906513101) (lf 69826572574767) (lf 105563585773596)))) (node (node (node (node (lf 1327238) (lf 13892911144) (lf 1327238) (lf 1327238)) (lf 15637749927) (lf 53331750395921) (lf 62129856716849)) (node (node (lf 11879456909) (lf 1695811) (lf 11879456909) (lf 11879456909)) (lf 106114751783085) (lf 136903762026649) (lf 140754603065566)) (node (lf 10404369013426501148690) (lf 4362444829) (lf 69825498701855) (lf 3309867)) (node (lf 123705863938201) (lf 98531217785703672605851654) (lf 136905372803273) (lf 12482723847))) (node (node (node (lf 1122313) (lf 116559775957036) (lf 1122313) (lf 1122313)) (lf 1053944579064422562) (lf 5839167571) (lf 1007735)) (node (node (lf 46730922074131) (lf 138551887888456) (lf 46730922074131) (lf 46730922074131)) (lf 417827) (lf 14832853147) (lf 141304224751809)) (node (lf 121506572230805) (lf 106115691405495) (lf 9371950412022486253726) (lf 3227973)) (node (lf 11476967587) (lf 128106595147913) (lf 7584194667) (lf 16107044871))) (node (node (node (lf 9887797121270329483268) (lf 15033876576) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1433647) (lf 990910679573102740) (lf 140754200363224)) (node (node (lf 14228357269) (lf 117661971955796) (lf 14228357269) (lf 14228357269)) (lf 16711606425) (lf 51132995575837) (lf 3227907)) (node (lf 6375858207) (lf 9371810785588751483038) (lf 123709890961569) (lf 3277139)) (node (lf 368677) (lf 1925339) (lf 139104396091597) (lf 116558433779736))) (node (node (node (lf 1433735) (lf 136351925076026) (lf 1433735) (lf 1433735)) (lf 1450033) (lf 122060220711062) (lf 17181941996)) (node (node (lf 17593863946260) (lf 138553498501216) (lf 17593863946260) (lf 17593863946260)) (lf 12752216218) (lf 139103322218653) (lf 3244303)) (node (lf 53328528777233) (lf 581699) (lf 7248314404) (lf 3211631)) (node (lf 127005875298467) (lf 15906611405) (lf 110621361578709332567638062) (lf 13892812828)))) (node (node (node (node (lf 4630585349) (lf 126455112319016) (lf 4630585349) (lf 4630585349)) (lf 8560081976655523119240) (lf 101553310987325458780586000) (lf 62129789599792)) (node (node (lf 11879587985) (lf 15435874371) (lf 11879587985) (lf 11879587985)) (lf 132504104607919) (lf 136903761928345) (lf 140203706269886)) (node (lf 120409073901723) (lf 1024045) (lf 105785658223678075989245982) (lf 3309873)) (node (lf 106113677861009) (lf 1035941177416278150) (lf 1117020816129196200) (lf 13422362631))) (node (node (node (lf 22541666230281) (lf 131952938975276) (lf 22541666230281) (lf 22541666230281)) (lf 7315234853) (lf 5839151123) (lf 1007667)) (node (node (lf 1946361877) (lf 14362992726) (lf 1946361877) (lf 1946361877)) (lf 417829) (lf 53332555817045) (lf 141303956250849)) (node (lf 720662262378037388) (lf 106115691372719) (lf 53332689952801) (lf 3342663)) (node (lf 1400995) (lf 8560226109437932765320) (lf 8389533805) (lf 16912539772))) (node (node (node (lf 112711552966797) (lf 16912924796) (lf 112711552966797) (lf 112711552966797)) (lf 4228243499) (lf 1761367) (lf 8389615675)) (node (node (lf 47830836387863) (lf 136353669906516) (lf 47830836387863) (lf 47830836387863)) (lf 16711491737) (lf 105181121517887267174711324) (lf 3293443)) (node (lf 12819095707) (lf 4362592289) (lf 9445746397716005191840) (lf 3277149)) (node (lf 11275640994) (lf 6241787981) (lf 1135039063399416012) (lf 131951596797976))) (node (node (node (lf 927837191354318982) (lf 109964048269376) (lf 927837191354318982) (lf 927837191354318982)) (lf 35737416605737) (lf 119311441764505) (lf 2089087)) (node (node (lf 10268893333) (lf 138553901154406) (lf 10268893333) (lf 10268893333)) (lf 532539) (lf 139103053652125) (lf 3211543)) (node (lf 53330676293657) (lf 5167980613) (lf 64878568857638) (lf 3187075)) (node (lf 1384489) (lf 1695823) (lf 140203907735783) (lf 126454307012636)))) (node (node (node (node (lf 73735) (lf 139649252048936) (lf 73735) (lf 73735)) (lf 10994736874783114616866) (lf 123709085556881) (lf 141303419314353)) (node (node (lf 1543675923) (lf 17046683715) (lf 1543675923) (lf 1543675923)) (lf 106114751766673) (lf 9150593986187708924056) (lf 141304359002305)) (node (lf 18143888236565) (lf 1564735) (lf 123710025162911) (lf 3326269)) (node (lf 8265006124671624773784) (lf 44535120453641) (lf 7449960491) (lf 14227767303))) (node (node (node (lf 79790579942186610048679940) (lf 12483739706) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 130303739125901) (lf 46734814781461) (lf 8121147495)) (node (node (lf 5704458261) (lf 15436734566) (lf 5704458261) (lf 5704458261)) (lf 12819292311) (lf 51133398294557) (lf 9482770506747171700928)) (node (lf 990879889489035404) (lf 140200686117023) (lf 53332622835744) (lf 3260747)) (node (lf 3020202019) (lf 745549) (lf 68727060930605) (lf 92369177608216))) (node (node (node (lf 385041) (lf 109963645616186) (lf 385041) (lf 385041)) (lf 12819243183) (lf 531476438915366934) (lf 8255266875)) (node (node (lf 118209782161559) (lf 126458199326806) (lf 118209782161559) (lf 118209782161559)) (lf 136352328122520) (lf 139103053766869) (lf 3211529)) (node (lf 1318945) (lf 12953575585) (lf 1925351) (lf 3277151)) (node (lf 56628003282983) (lf 7315497029) (lf 62129856929895) (lf 92369446043676))) (node (node (node (lf 2214731785) (lf 117660629778496) (lf 2214731785) (lf 2214731785)) (lf 35737416572945) (lf 136903762043081) (lf 572024230805094494)) (node (node (lf 10268876937) (lf 139654083887216) (lf 10268876937) (lf 10268876937)) (lf 483373) (lf 9298154428528259072156) (lf 3195163)) (node (lf 87046201075363972919820304) (lf 5704818693) (lf 16040911015) (lf 10469212167)) (node (lf 26940786647049) (lf 909391) (lf 140203773452463) (lf 139648446742556))))) (node (node (node (node (node (lf 286725) (lf 11274838056) (lf 286725) (lf 286725)) (lf 11342766245) (lf 1712209) (lf 1974385)) (node (node (lf 5436219409) (lf 138551351017536) (lf 5436219409) (lf 5436219409)) (lf 91882494582086001678942224) (lf 123709622493337) (lf 141304358887615)) (node (lf 1269787) (lf 532525) (lf 53332690034719) (lf 3211559)) (node (lf 123708011454623) (lf 1630279) (lf 136904835915977) (lf 11543830572))) (node (node (node (lf 1237127) (lf 109962706092076) (lf 1237127) (lf 1237127)) (lf 129205167055019) (lf 132506252353681) (lf 9445818464107209818288)) (node (node (lf 1220629) (lf 126457259802696) (lf 1220629) (lf 1220629)) (lf 132503030800529) (lf 8255168603) (lf 141304358772929)) (node (lf 88521223397517) (lf 69823216705567) (lf 8265145767599913156766) (lf 3350935)) (node (lf 2617548835) (lf 119310502125765) (lf 16040943787) (lf 15033491552))) (node (node (node (lf 110512261243017) (lf 1695926) (lf 110512261243017) (lf 110512261243017)) (lf 1062946280693907596) (lf 414377900465750036) (lf 2039929)) (node (node (lf 10470228117) (lf 16913129596) (lf 10470228117) (lf 10470228117)) (lf 16711688375) (lf 53332555702301) (lf 3162371)) (node (lf 2080595991) (lf 140200551866527) (lf 141302345490641) (lf 3244369)) (node (lf 2751766533) (lf 1925325) (lf 139104396091627) (lf 10201096216))) (node (node (node (lf 1433745) (lf 123157785346106) (lf 1433745) (lf 1433745)) (lf 16040452263) (lf 122060287959190) (lf 68727664902236)) (node (node (lf 1253401) (lf 126458870415456) (lf 1253401) (lf 1253401)) (lf 105015911211163) (lf 123709890928797) (lf 3244301)) (node (lf 18143888220177) (lf 17248559265) (lf 884804) (lf 3244397)) (node (lf 100617059377319) (lf 14832738501) (lf 69826438324327) (lf 10469531676)))) (node (node (node (node (lf 872488965) (lf 116559507521576) (lf 872488965) (lf 872488965)) (lf 11342749833) (lf 62128917192777) (lf 62129722499121)) (node (node (lf 10805715081) (lf 14227767363) (lf 10805715081) (lf 10805715081)) (lf 132503030849709) (lf 136904298930377) (lf 140754603065534)) (node (lf 102815008792731) (lf 8389140525) (lf 69825364451415) (lf 3178801)) (node (lf 106113677893777) (lf 98531217821735768159698950) (lf 136905372803241) (lf 12483354682))) (node (node (node (lf 13745036271621) (lf 117659287601196) (lf 13745036271621) (lf 13745036271621)) (lf 1417261) (lf 6107603027) (lf 974931)) (node (node (lf 46731190509587) (lf 139651399532616) (lf 46731190509587) (lf 46731190509587)) (lf 417811) (lf 14967070875) (lf 141304224686305)) (node (lf 121506572230797) (lf 106115691405487) (lf 1843297) (lf 3162439)) (node (lf 1351843) (lf 114912455598217) (lf 68727060930667) (lf 16107233392))) (node (node (node (lf 95118293082253) (lf 15436529766) (lf 95118293082253) (lf 95118293082253)) (lf 3288719399) (lf 120960776315028) (lf 8523849851)) (node (node (lf 1237015) (lf 123159530176596) (lf 1237015) (lf 1237015)) (lf 12953395353) (lf 68725718556701) (lf 3252619)) (node (lf 12819112095) (lf 9371810785588483047582) (lf 141302345441441) (lf 3342675)) (node (lf 3020201989) (lf 128657491869900) (lf 139104396091565) (lf 117657945423896))) (node (node (node (lf 1433759) (lf 138550948364346) (lf 1433759) (lf 1433759)) (lf 35737416622121) (lf 123709622509781) (lf 17181941980)) (node (node (lf 13745371906056) (lf 139653010145376) (lf 13745371906056) (lf 13745371906056)) (lf 104466155389082) (lf 139103053717709) (lf 3260687)) (node (lf 53330676293661) (lf 680003) (lf 7248314404) (lf 3285391)) (node (lf 127005875364007) (lf 14832738445) (lf 110621361574202983892762670) (lf 116558702215196)))) (node (node (node (node (lf 4630618117) (lf 131952670539816) (lf 4630618117) (lf 4630618117)) (lf 1400875) (lf 101553901283135817486237712) (lf 62129655382064)) (node (node (lf 14027071633) (lf 16107044931) (lf 14027071633) (lf 14027071633)) (lf 106114751766697) (lf 9150593986187843240136) (lf 141304359002361)) (node (lf 119857371906203) (lf 1024029) (lf 123710025195735) (lf 3244349)) (node (lf 123705863905425) (lf 1035945575865442438) (lf 1117024664621220008) (lf 13422878792))) (node (node (node (lf 40133852274697) (lf 136350985551916) (lf 40133852274697) (lf 40133852274697)) (lf 97318390292621) (lf 102157552558725185994768402) (lf 679987)) (node (node (lf 46731190542357) (lf 15033172047) (lf 46731190542357) (lf 46731190542357)) (lf 417813) (lf 68725987057755) (lf 141303956250817)) (node (lf 990879889489084564) (lf 106115691372703) (lf 53332555735073) (lf 3162443)) (node (lf 1351717) (lf 8560262138234951729288) (lf 7584194637) (lf 17046683655))) (node (node (node (lf 112160656195725) (lf 17047142526) (lf 112160656195725) (lf 112160656195725)) (lf 4228243495) (lf 52232641470487) (lf 8523833451)) (node (node (lf 10256524826167014998022) (lf 138552693194836) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 105565331456152) (lf 123709890978005) (lf 3326211)) (node (lf 14966579355) (lf 4362477601) (lf 9445746397716005126304) (lf 3342685)) (node (lf 1368103) (lf 7315529805) (lf 1080994218401956012) (lf 136349643374616))) (node (node (node (lf 1187857) (lf 12885549120) (lf 1187857) (lf 1187857)) (lf 62125695672361) (lf 123709622509769) (lf 69827243663423)) (node (node (lf 119307280507029) (lf 139653412798566) (lf 119307280507029) (lf 119307280507029)) (lf 4362559533) (lf 9298167940976811344076) (lf 3227927)) (node (lf 53330676293649) (lf 5704851525) (lf 64878098825254) (lf 3219847)) (node (lf 26940786663461) (lf 663631) (lf 132507192058031) (lf 131951865233436)))) (node (node (node (node (lf 188423) (lf 12215222316) (lf 188423) (lf 188423)) (lf 102816082665643) (lf 132505178579089) (lf 132506789224625)) (node (node (lf 1812111379) (lf 13893173320) (lf 1812111379) (lf 1812111379)) (lf 132504104607917) (lf 1794139) (lf 141304358969585)) (node (lf 2214830101) (lf 69823350956091) (lf 140202833862815) (lf 3211583)) (node (lf 8265006124671624773776) (lf 44535120437257) (lf 549499634927362090) (lf 14228185172))) (node (node (node (lf 79791760533807327459983364) (lf 12886392896) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 130304007577741) (lf 51132995510293) (lf 8121147479)) (node (node (lf 46731190509573) (lf 16107044943) (lf 46731190509573) (lf 46731190509573)) (lf 12282290327) (lf 53332555767885) (lf 9482770506747171569856)) (node (lf 1302559) (lf 105015911309487) (lf 53332488618016) (lf 3293515)) (node (lf 3020202019) (lf 876635) (lf 8389501005) (lf 94568200896536))) (node (node (node (lf 385031) (lf 12482895930) (lf 385031) (lf 385031)) (lf 11745452199) (lf 531472590289027094) (lf 8255135803)) (node (node (lf 118209782210711) (lf 131955757547606) (lf 118209782210711) (lf 118209782210711)) (lf 1531963) (lf 121510733455517) (lf 3227913)) (node (lf 53328528793629) (lf 17248559295) (lf 1892515) (lf 3318163)) (node (lf 10846892702916925472774) (lf 7315628109) (lf 69826572574827) (lf 94568469331996))) (node (node (node (lf 3288473609) (lf 123158187999296) (lf 3288473609) (lf 3288473609)) (lf 62126769446953) (lf 119311441666201) (lf 572024230805094462)) (node (node (lf 14563877013) (lf 138555109113976) (lf 14563877013) (lf 14563877013)) (lf 483357) (lf 9298167940976408625308) (lf 3244315)) (node (lf 88521357631641) (lf 97926090784102505085681668) (lf 1071984270166769830) (lf 10470088732)) (node (lf 26391030841380) (lf 1712335) (lf 9372026984762366017742) (lf 94569274638376))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 109962437656616) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879653543) (lf 53331750395977) (lf 62129856946257)) (node (node (lf 9731940489) (lf 139650862661696) (lf 9731940489) (lf 9731940489)) (lf 91882494649641645491191824) (lf 136903762026697) (lf 141304358756543)) (node (lf 10404224882845128286226) (lf 532509) (lf 69825498701911) (lf 3227943)) (node (lf 88521223381137) (lf 56630687899719) (lf 136904835915945) (lf 1490951))) (node (node (node (lf 1368199) (lf 11543371820) (lf 1368199) (lf 1368199)) (lf 129205167022243) (lf 8265082710607389065360) (lf 9445818464106941382832)) (node (node (lf 15944596496403) (lf 131954818023496) (lf 15944596496403) (lf 15944596496403)) (lf 132504104607889) (lf 4501428942933745877018) (lf 141304224751857)) (node (lf 121506840682651) (lf 11732417495893935505438) (lf 9371954918371161129118) (lf 3178821)) (node (lf 225203073663139875) (lf 110514274869385) (lf 1925291) (lf 15435874311))) (node (node (node (lf 756688309946753158) (lf 14228570196) (lf 756688309946753158) (lf 756688309946753158)) (lf 1062944631225090188) (lf 50583239688212) (lf 17249018089)) (node (node (lf 116558702772373) (lf 17046683727) (lf 116558702772373) (lf 116558702772373)) (lf 12282306713) (lf 68725987057693) (lf 3187075)) (node (lf 4228112407) (lf 140200551833775) (lf 123710025113761) (lf 3342673)) (node (lf 335909) (lf 1794255) (lf 132507057873069) (lf 109961363914776))) (node (node (node (lf 1695889) (lf 126456320278586) (lf 1695889) (lf 1695889)) (lf 16040583343) (lf 118761685827734) (lf 141304224653533)) (node (node (lf 13745439023113) (lf 131956428636256) (lf 13745439023113) (lf 13745439023113)) (lf 104466155389082) (lf 139103322218701) (lf 3162383)) (node (lf 35736342732825) (lf 1153027620231053472) (lf 884772) (lf 3309933)) (node (lf 127005875314855) (lf 15906480325) (lf 69826438291503) (lf 109961632350236)))) (node (node (node (node (lf 1409359877) (lf 117659019165736) (lf 1409359877) (lf 1409359877)) (lf 15637749925) (lf 53331750363153) (lf 62129789829200)) (node (node (lf 11879456905) (lf 14362001475) (lf 11879456905) (lf 11879456905)) (lf 106114751783081) (lf 123709622395033) (lf 140754602934462)) (node (lf 120407194837147) (lf 8389140509) (lf 69825364418591) (lf 3211569)) (node (lf 123705863938193) (lf 127008023060679) (lf 132506789159081) (lf 12885426183))) (node (node (node (lf 22541129293829) (lf 123156845821996) (lf 22541129293829) (lf 22541129293829)) (lf 3288703013) (lf 5704933395) (lf 974899)) (node (node (lf 5704425491) (lf 14228774996) (lf 5704425491) (lf 5704425491)) (lf 3959840803) (lf 122060556427418) (lf 141304224686273)) (node (lf 121506840682637) (lf 106115691405471) (lf 53332690051153) (lf 3211591)) (node (lf 11476983971) (lf 8560262142083443769540) (lf 8389501035) (lf 16644104312))) (node (node (node (lf 112710479126669) (lf 16107618416) (lf 112710479126669) (lf 112710479126669)) (lf 4228259887) (lf 118761551593620) (lf 8389615723)) (node (node (lf 17044108140563) (lf 126458065109076) (lf 17044108140563) (lf 17044108140563)) (lf 16711688361) (lf 105180088500219139439820828) (lf 3260675)) (node (lf 14966595743) (lf 1581121) (lf 9445746397716005191888) (lf 3178845)) (node (lf 303109) (lf 1679437) (lf 132507057627309) (lf 123155503644696))) (node (node (node (lf 1695903) (lf 139650460008506) (lf 1695903) (lf 1695903)) (lf 62125695688745) (lf 119311441764553) (lf 140754468831452)) (node (node (lf 17593863946248) (lf 131956831289446) (lf 17593863946248) (lf 17593863946248)) (lf 12550750362) (lf 121510330736797) (lf 3293455)) (node (lf 35736342700049) (lf 1613893) (lf 1892455) (lf 3342703)) (node (lf 6715398561535624495238) (lf 15906480269) (lf 132507192090855) (lf 117658213859356)))) (node (node (node (node (lf 4630683653) (lf 136350717116456) (lf 4630683653) (lf 4630683653)) (lf 32438613270563) (lf 132505178579145) (lf 132507192107241)) (node (node (lf 14027202705) (lf 16643981379) (lf 14027202705) (lf 14027202705)) (lf 97318390276241) (lf 9150593986187843240088) (lf 141304359002353)) (node (lf 119859250970779) (lf 8388976669) (lf 140202833862875) (lf 3277117)) (node (lf 123708011454617) (lf 1646665) (lf 1925227) (lf 1695751))) (node (node (node (lf 40134926016521) (lf 138550008840236) (lf 40134926016521) (lf 40134926016521)) (lf 130304007577771) (lf 1744981) (lf 67078128812082)) (node (node (lf 1677893637) (lf 15034081376) (lf 1677893637) (lf 1677893637)) (lf 303125) (lf 53332555816989) (lf 141303956119745)) (node (lf 990879889489084556) (lf 140200686117047) (lf 53332622934096) (lf 3195211)) (node (lf 2751766563) (lf 8560262142083443769480) (lf 7584194605) (lf 17046757502))) (node (node (node (lf 139271) (lf 105565599039546) (lf 139271) (lf 139271)) (lf 7449468967) (lf 47834326425623) (lf 8523833435)) (node (node (lf 10256777031044682629126) (lf 139652204838996) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 136352328237224) (lf 139103322218715) (lf 3350935)) (node (lf 14966579351) (lf 35738289045536) (lf 9445746397715736690848) (lf 3211615)) (node (lf 25841275035683) (lf 5436448781) (lf 1135037413930401964) (lf 138548666662936))) (node (node (node (lf 1140957193) (lf 13893107776) (lf 1140957193) (lf 1140957193)) (lf 62126769446957) (lf 136904298930391) (lf 69827243532351)) (node (node (lf 10805780631) (lf 136355548954736) (lf 10805780631) (lf 10805780631)) (lf 4362559517) (lf 8265136760400524181660) (lf 3277079)) (node (lf 87045020344130017658339344) (lf 4899512325) (lf 15638257863) (lf 10200743943)) (node (lf 22542605918217) (lf 647239) (lf 140203907735727) (lf 136349911810076)))) (node (node (node (node (lf 319495) (lf 102266124582956) (lf 319495) (lf 319495)) (lf 102815948431523) (lf 132506252353737) (lf 9445818464107210014928)) (node (node (lf 3422740499) (lf 116561655005256) (lf 3422740499) (lf 3422740499)) (lf 132503030833297) (lf 6376104027) (lf 141304358969537)) (node (lf 6241394717) (lf 69823350956079) (lf 140202699612375) (lf 3244351)) (node (lf 8265006124671624741008) (lf 43985364631620) (lf 16040960235) (lf 14362001415))) (node (node (node (lf 79791760605864921497911300) (lf 1491011) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 130303739076749) (lf 50583239802948) (lf 8523800679)) (node (node (lf 5704491029) (lf 16107823216) (lf 5704491029) (lf 5704491029)) (lf 104465886920854) (lf 68725987057749) (lf 9482770506746634698944)) (node (lf 2214846487) (lf 105015911309471) (lf 123710025212113) (lf 3342667)) (node (lf 303139) (lf 12175328519692063703106) (lf 8389500973) (lf 12215058456))) (node (node (node (lf 9961593105864873607174) (lf 13893058618) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819226795) (lf 531476438915268630) (lf 2072701)) (node (node (lf 819742003801809030) (lf 136353804124246) (lf 819742003801809030) (lf 819742003801809030)) (lf 8254873643) (lf 139103053766813) (lf 3260681)) (node (lf 35736342749209) (lf 141300197744801) (lf 1925283) (lf 3342687)) (node (lf 10847144907794593103878) (lf 14027432133) (lf 69826572574823) (lf 12215091228))) (node (node (node (lf 5435957257) (lf 126456722931776) (lf 5435957257) (lf 5435957257)) (lf 62125695639569) (lf 136903762043033) (lf 572024230804963390)) (node (node (lf 14563942553) (lf 139654620758136) (lf 14563942553) (lf 14563942553)) (lf 1024059) (lf 1826911) (lf 3277083)) (node (lf 106113677910173) (lf 117111747322053) (lf 136905372803303) (lf 11274616839)) (node (lf 22542538801160) (lf 1695943) (lf 8855513644349823500462) (lf 12215189544))))) (node (node (node (node (node (lf 1335431) (lf 11274936360) (lf 1335431) (lf 1335431)) (lf 11342766217) (lf 62128917192781) (lf 62129856946225)) (node (node (lf 10805715085) (lf 13422362691) (lf 10805715085) (lf 10805715085)) (lf 97318524526761) (lf 119311307448473) (lf 140203773386943)) (node (lf 10404368998033204142098) (lf 1024065) (lf 53332690001951) (lf 3326247)) (node (lf 106113677893785) (lf 98530627489893313900199942) (lf 128108608430249) (lf 1491079))) (node (node (node (lf 1630343) (lf 13892943916) (lf 1630343) (lf 1630343)) (lf 1053937981860438178) (lf 8855446076609906966672) (lf 9445818463007429755056)) (node (node (lf 1677893651) (lf 136352864600136) (lf 1677893651) (lf 1677893651)) (lf 483379) (lf 14967087323) (lf 141304224751841)) (node (lf 86322065875085) (lf 11732696719070832476190) (lf 9371954918370892693662) (lf 3195205)) (node (lf 11208532131) (lf 114912455614601) (lf 1941613) (lf 15436144742))) (node (node (node (lf 1155085) (lf 14362787926) (lf 1155085) (lf 1155085)) (lf 1062946280693858444) (lf 120960776315076) (lf 17249018073)) (node (node (lf 14228324501) (lf 17047347326) (lf 14228324501) (lf 14228324501)) (lf 16711606441) (lf 68725718556749) (lf 3195139)) (node (lf 6375596055) (lf 140200551833759) (lf 141302345490593) (lf 3227987)) (node (lf 2751766533) (lf 1925327) (lf 139104127639725) (lf 13892780056))) (node (node (node (lf 1302663) (lf 131953878499386) (lf 1302663) (lf 1302663)) (lf 8781505959783715651750) (lf 999917878962077846) (lf 140754468831452)) (node (node (lf 18143619751945) (lf 136354475212896) (lf 18143619751945) (lf 18143619751945)) (lf 12752216234) (lf 123709890863261) (lf 3211535)) (node (lf 53328528777241) (lf 565315) (lf 557092) (lf 3162479)) (node (lf 100617059360931) (lf 13758931085) (lf 110620845065368920025317422) (lf 10469629980)))) (node (node (node (node (lf 2483101701) (lf 123156577386536) (lf 2483101701) (lf 2483101701)) (lf 15637749897) (lf 62128917192721) (lf 62129789829168)) (node (node (lf 14026940553) (lf 15033172035) (lf 14026940553) (lf 14026940553)) (lf 132503030849705) (lf 136904298930329) (lf 1153061708313116862)) (node (lf 120409073885339) (lf 368669) (lf 105784551419033653416149022) (lf 3244337)) (node (lf 123708011454621) (lf 963883583378350214) (lf 136904835670185) (lf 12886007872))) (node (node (node (lf 22541666164741) (lf 126455380754476) (lf 22541666164741) (lf 22541666164741)) (lf 7315267629) (lf 6107619411) (lf 1007699)) (node (node (lf 15944596496389) (lf 14362001487) (lf 15944596496389) (lf 15944596496389)) (lf 3959840787) (lf 1810525) (lf 141304224555201)) (node (lf 121506572181645) (lf 140200686117051) (lf 53332690051105) (lf 3227975)) (node (lf 1368227) (lf 7969930299079227113608) (lf 7315742765) (lf 16912449543))) (node (node (node (lf 112711552868493) (lf 16644489336) (lf 112711552868493) (lf 112711552868493)) (lf 7449485359) (lf 120960574849172) (lf 8389615707)) (node (node (lf 47830433718291) (lf 131955623329876) (lf 47830433718291) (lf 47830433718291)) (lf 16711688345) (lf 105181121531399715726917660) (lf 3285391)) (node (lf 10671579287) (lf 4362592305) (lf 8302034753247350751392) (lf 3244381)) (node (lf 95119098552483) (lf 5436448837) (lf 139104127393965) (lf 126454038577176))) (node (node (node (lf 1695919) (lf 12885450816) (lf 1695919) (lf 1695919)) (lf 62126769446959) (lf 136903762043093) (lf 16980476124)) (node (node (lf 17593863929864) (lf 136354877866086) (lf 17593863929864) (lf 17593863929864)) (lf 104466155389082) (lf 139103053717661) (lf 3326223)) (node (lf 53328528744465) (lf 46734412161093) (lf 64878568857670) (lf 3252619)) (node (lf 8486285992611741450374) (lf 8707854109071898083468) (lf 140203907735787) (lf 123155772080156)))) (node (node (node (node (lf 4630814725) (lf 138549740404776) (lf 4630814725) (lf 4630814725)) (lf 10994520702001000833058) (lf 132506252353741) (lf 132507192107185)) (node (node (lf 7674638256168252833928) (lf 16912449603) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030833321) (lf 9150562459341049888920) (lf 141304359002337)) (node (lf 1286173) (lf 11658900736126495326236) (lf 140202833862871) (lf 3309885)) (node (lf 123708011454609) (lf 44535120453701) (lf 7449976939) (lf 1695879))) (node (node (node (lf 40134926082057) (lf 139649520484396) (lf 40134926082057) (lf 40134926082057)) (lf 95119232770189) (lf 51132995625029) (lf 8523817079)) (node (node (lf 46730922074117) (lf 15435874383) (lf 46730922074117) (lf 46730922074117)) (lf 3355738132) (lf 68725718605909) (lf 141303419248833)) (node (lf 990878240020267148) (lf 140200686117039) (lf 53332622934048) (lf 3244363)) (node (lf 2751766563) (lf 8560262142083443753096) (lf 68727060930637) (lf 85772107743256))) (node (node (node (lf 253969) (lf 12482797626) (lf 253969) (lf 253969)) (lf 7449600047) (lf 531476438915366982) (lf 8523833403)) (node (node (lf 100615985504407) (lf 123159664394326) (lf 100615985504407) (lf 100615985504407)) (lf 136351657033880) (lf 123709890977949) (lf 3178761)) (node (lf 14966841503) (lf 12953575601) (lf 9445746396616225063072) (lf 3244383)) (node (lf 56627600613411) (lf 6241755205) (lf 1957999) (lf 139648178307096))) (node (node (node (lf 5435957261) (lf 116561118134336) (lf 5435957261) (lf 5435957261)) (lf 62125695672337) (lf 123709622509721) (lf 69826975096895)) (node (node (lf 14563877015) (lf 138554572243056) (lf 14563877015) (lf 14563877015)) (lf 8389140539) (lf 9298167940976811344028) (lf 3326231)) (node (lf 87046200935750735069642768) (lf 5704884293) (lf 16040911047) (lf 10201653272)) (node (lf 26940786663433) (lf 778319) (lf 140203773485287) (lf 138548935098396)))) (node (node (node (node (lf 581639) (lf 105564659515436) (lf 581639) (lf 581639)) (lf 129205167038635) (lf 123709085524113) (lf 9445818464107210014896)) (node (node (lf 5570224147) (lf 117661166649416) (lf 5570224147) (lf 5570224147)) (lf 106114751733905) (lf 6241869907) (lf 141304358904033)) (node (lf 6241361941) (lf 69823350956063) (lf 140202699612319) (lf 3277119)) (node (lf 8265006124671490523280) (lf 43985364631560) (lf 1941739) (lf 14362402902))) (node (node (node (lf 110511187435657) (lf 13423263816) (lf 110511187435657) (lf 110511187435657)) (lf 792728653582860428) (lf 50583239802900) (lf 8523800663)) (node (node (lf 5704425477) (lf 16644694136) (lf 5704425477) (lf 5704425477)) (lf 12953510057) (lf 53332555767837) (lf 9482770504547611443392)) (node (lf 4228128799) (lf 140200551866551) (lf 141302345490653) (lf 3178833)) (node (lf 3020234789) (lf 1695949) (lf 7315497005) (lf 102264782405656))) (node (node (node (lf 1187975) (lf 116560715481146) (lf 1187975) (lf 1187975)) (lf 16040452267) (lf 122060287959238) (lf 8389615709)) (node (node (lf 963857191877664902) (lf 138552827412566) (lf 963857191877664902) (lf 963857191877664902)) (lf 8254873627) (lf 123709890928845) (lf 3326217)) (node (lf 53328528793625) (lf 12953460897) (lf 15705358498) (lf 3178861)) (node (lf 100616656707747) (lf 14832771277) (lf 62129856897071) (lf 102265050841116))) (node (node (node (lf 3288604689) (lf 131954281152576) (lf 3288604689) (lf 3288604689)) (lf 62126769446929) (lf 123709622493385) (lf 572024230268092478)) (node (node (lf 14563877001) (lf 139654889193596) (lf 14563877001) (lf 14563877001)) (lf 8389091373) (lf 53332690034775) (lf 3178785)) (node (lf 123705863954589) (lf 13691846853) (lf 132506789404873) (lf 11275395112)) (node (lf 26391030841352) (lf 1827023) (lf 9372026984762365821102) (lf 102265856147496))))))
set_option maxRecDepth 524288 in
private def p2295883 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x63c2aa848d05ad2a562f785c50c452a4e4ca807105120d92548c855151f087c1734a8d86261f82545c12b05d910e621c8566951310041fe857a95071e9c00449f18c6e18ec50688c70fae23842bf89f115052a1e312862707d216741e54a85830e065427b4a8388f60e341f184f3094e117a506c637141927c6246838d13e20f8e1f183df07590cc6199833100e12a0619487fe94ff0cbc17483650216279a1a3c9330fb10a7e05e8a2e851b0a7c1464345868a0d1c038490d8786243253ec40107f6189253dc1c90ac929e6317843c94ef10a422d44fb8046002227bc4fb078213da53ac78b00e129ce27e846294e30dcc2b34a6f801229b60e7821d047d13fe21784ff08ad29ae325867c94d3012c0c281388d871dc436180048e531dbc39446db8ede1b6a533c4910b1e010c1db4a65856a1592531c30711091cf639e83bc94c307141004a5f83a60af252ec303106d296e236898e840f081c15e4a5985e221b252bc4d909592956206839e94a702e40774a5186e61102527c0430765293625e843e93e30e344f789f0949718bc21f4a4986e6158a523c40b0741291615b8a438c6610fa520c4fd08d128fe08582e4947b0a64144807092170a04485805c9477059c29d46e78dce017251cc3850add28de0a98114946b160c3244a3380ba1cfc3b886e49463173c5024a2f885210fa516c0b3142528ae205853a94531cdc1de4a2784f6289601b8200944710a421e4a2181b2119250fc3730ad528760b880e8943702f425f8a14943316d42b24a1786e6258250ac3730889284e0b38a11806e03ba507c6a90cd9283631c88f2941702e42204a098b1a189a39cc7510d9f0ef43678738940f074c2b94a0580a2091a501c25b035a08a2500c03701d527fe205839e93fb136422749fb86520ba24fcc3e90b420f2a4fbc4a9022527d602e832713e71bac3b5871e93e315641e549ef8a26117a147c28f00e127b63bd89eb8ab600224f4c33512ed279e152829100e1279619b868a93c7170c4f0c5c907951cce06c84628d8b1b1439983bc93bf1774282862893bb1dcc36349cb84fe103c309419f85d212ac3484199833201840cf49b780f601e41aa468182a612ac292467f88521162314c6810c5219fa4d9c62d0c6219f24c0c48d13650b5610e82e6801b26dc006802d00561ee403989cb0fb22604321877f1012200416a82f106061ffc3fd89db939201c44ebc10b067a0ba24e5c77f10120c1417d88010ffe0cb4173830f12561fea4e4c21b139526de016800d00561ee440a82c90ff9269e10d89a680a71774306400d8056014c006800f00e627243e087c70eee275c3db89b70f7e276615382b693af1f1c3bb82fb061e1efc3dd832d135527562d3866e93a71a6433449d1871a11a24e7c2e502fa086c03849c98056014c03989c8939b1cd41de49c98f8e1ddc18287b705e20c0c3df87bb1392042c038821b0f7a272e19d82e693931ddc3e382ed05d2086c038833d0f79271e28d868c938b1a4c33549c385e621aa029c05312dd270641c82f9103526fe1a0834300e126de19689b6937b1a5c4ddc5170d1926de4d289a2934f042c038405380a601cc03c807b058a1e1c4d349a989d21a5c33549a786060b144db8843135201c440d821b134e0b9a4d4c10b1352206a4dcc21d05d926de17882c5107126d6060898e9367062408049af88ca1e7a029c9af00a60b2c3f0405380e626bc16582fb10aa0c3c40f878f10ea014c4d4432d86560cb24d8c5050cf926be16289ad860a1f724d5c92b05cd269e18c835480a700240e7821d05ce014c0a889a6935324ac176498785d20bb40a58986934f0a1c03849a58012088611082e6934724bc03849a186820b9a4cfc0c1020126762c48648933713a4335499989d2062420e848d0aad265e18182f11039265619b833900e1264e18387d493230c0c1838834931f13bc225498d8aba0f2a4c5c31905d1262618388fa930f09740384985860620ca4c1c80113030b043fe497f87c60e024bec4af0ccd25ee14b85cb0c4d25e61f283e30ccd25de2f8868a92eb172c3334973843a0bba4b8c38d08c925be165896d858a20ea4b5c3350d15014e11f824107da014a196c32d00e125a6012800892cf09640a5807092cb0fec1fe83b4851b0a340384963876a0ecc1ee8380819310d40644961885211024afc5cb0cd11be63b986f892bb1eac004495b8f5a00224acc95905260a5c43f4959903e0a8441849578f0600224aac4bf0889254e3cd88ad00e125463c78008929f1e2c004494d8d2e21ea4a5c49108f623724a4c2a10c49251e0a981128bbf177c2ec894580ba0ef437389438ee61cd24a0c4e3089524fe277866a927b12fc0b585369277043c25649398a0a14da49bc4ef0cdd24d62d386689267139c26b83ca9263017401e86e50ee21b5a497c10b05d124b611f892b843a0022494c04b048d1bbe39886d580ba1b5437749278096025a492c29b06c9248e0c1819700e124861238243035208a248fc4d309be0f2a48ec4230aa5246e002805d0d8e1dcc3734919800a1b2e36586c8922f0bc442c491589b213ac1e54913800a0ef436489118ede1cda487c4e10ccd24361e484f88da7001436a86d292171b943b8870a92130b8c1214907831a05fc0384905831e0d92481c5f50d15240626e84f10795130e20384c30a75) (ReplayFast.packedGroup 6 0x13ce11e835709e60afc17e87ff058212bc3df8ae181722b0e0e28a44956718dc3d5c2fd10d913ce25784350cba0ca454b84f307d22acc3d5829b058228145638776956b02e45224ab38cba10d44f88a6f0532276a537c65d086a0ca454b82bf09e60fac1f48243140a06a40e8435795be08f43c78ab5110a0d5c2578ab686af2b7c11e8ae1110a192c32e86430d7621fc3c7843513e212bc33185a714de21c455986370c96197421a89f115860d5c54b84f307860f7c1f58a870c46090c2bf825f0c0129be11e887f0f1e197421a89f114de2ace14e828b00e20cf45594a6f895e2b84442864b0c6e198c2d3823d0cba190c35d887f0f1e10d44f88ac306ae2a5c2798a6f14090d5e18c833b067a19ec03885d70096188c049835695c31e3c11e8ab515bf0bf442a4ab5867e26aa11ec311047a206a24cc59d0d1508f624c823d107620fc5508a9f10861e1c55a88431266087c5458a85047e169c0d98a1e95bb08fc56dc5a715b306cc2b24ad7865e0b9a567ca45087e070c0da842d0856244a565c50d0a16251255fc32f0d462b3c5494ab585320a24038832d15652a16499821f1516090a537c1b3139f29141b98439087912661888499103526be27e85d70d21126624c8aa08dff1bfc02e49a78a6a0e5c22b4499907612643c3865d086a0a6414484f713e2273c5654499847a20ec21a8643150a12644d38023004e1e8c3bb80b9149a10a44d749a78cba10d427b8ac30c86273c4d3804b14de0b5a542c83b0f0e197421a84f7150a273c55a8a97009613cc1f48abb8012087412149cf8cba10d44f88abb0659268e02e81750dff1b943b886fe925724ac1204357921204c211ec311095e20ec11e89a306ae2afc41889cf0f752afe2578abf06261edc4e787f2957f12bc3c388430f7a24cc05c82fd1072291455f8acd85320a24038832d02160bac10f8932957f087c21f81b3048218bc55f49cf8172152621f862f15610d5e40d8a9f095e08f432e8435150a12342a483571541260620185d70c21152645e89cf0d462b321abc54905120a641ab80e313022b2a567c6a3138d260608b8980939f0ffc1fd85548a9315244e78ace95ab0c4c17e87de959f197421a8a85047a0d943518ace95a70c4c3fc4acf895e0c4c3f98ab70ff1273e56789ce930326044998129043e0baa4e7c549120a1a8c11e89ce95a30bf442e49cf895e0bf44e74acf8a922414351823d095e2aac45e8acd956e231a557c5dd0ae12aae54789328a9308f42a44467871a119a2a4c65d086a152417e8313155e2af45554aaf8626038c5578ac313012af61df83c509f12abe25782fd0cba10d42a48843132a0cb44e7c867156e21b22a4c48d150a107c01f8549094e0d6c2aa49a3862220ec55789a31035269605c843e93472af44d282fd0cba10d427b89f1139e0a243c389a310712b263628724939f2af44d28787139d269632e843509ee190c0c5829900962b244d24abd8cba10d44f88abd1577197421a84f700c6062c14c804b158604c425484f307860fa44848920955f0c44557881a956f192c558c5b10cc52abe41d8ab1155e2adc1448aba95972acc0384abb8f0e0bf432e843513e213dc03888391567042c5594ab78f0e2ada4f9c9f300b91bae3b586ea956f197421a883b15622abc5428ab695632abc3c38ab0955f197421a84f7150a0a6401f804b134b025c1ef84f3095204c432e8435158613da11ec643047a269440d8abb00422abc5648aca955f08f440d8abb0042197421a89f1155e269440d8abb0c862b2602082d6957708f44d2865d086a27c427b864315762af456482d695970a6c4e74ac98cba10d427b8abb053612bc2c689cf004a1ddc1088ac781722b160d98a44939f197421a84f705fa2b0c41c89a789ee27c44d38125139d2b0e25780a3025e291421f81b30c5e2b061238abf8b4e198a55ec787155d2aee14d818b0aed2ae631b8852934b08f455c8021007e2ac455d865d086a13dc17e881d00422a5c27983eb007e2a144f880f90262042c4d28070957708f455c8021007e2ac432e8435150a0a6c55b4ab9903608f43c3865d086a2a1414d84f70aee2ac455bcaa1156b13dc4d38129156725cc00449a7952e269c1f484f29563197421a89f1155f0cb4550c2fd1071269e4f884f7152e13cc1f58131134e090a54bc4a905d127c61df83c509e5249e31d88468af3218c436850510c115de2108926847b190c21a865d0d6e1074550881b05362a5c11e8aad01c62a14246857913e2155401f84fd0aed2ab632182d695571dec19687de9553173431145798536107435b865d01c62a1424689f10aaa13f425385490aef0bf41b2831914d61ed4196886c8a93025c1f5804b09f108f632e84350c861adc54b829b083a163431386250b8a08f42bb8021083a1adc3128549150e12a425385551246099412f831305fa0bac55145498a920c4c17e8365065a2a8a2bbc65d086a1adc14d8643152e10742c6862707d210d42bc847307020ec431280270aee0e4a2bcc381076d08f603181970082180404b823d0af20842550caa110352a9e18987da954b0cbc1b24aa392661f7a4c0c02300421dec4c0877695431adc20e829b152a197421a8643152e24cc54fc3130fb92a760e28564953705641b24a97877e0f1454b8a99822e13e254bc41d05360ffc53e87e90b1a)) (q (ReplayFast.packedGroup 6 0x1bca397c76f0e5d1d263b989cc8d8f1dcc36347478ee61d82393c7730e4d1b963b886e48e771dc43b3472b8ee21caa219c74708651bb63a584328dd31d2421943bd8e760ef202ec6ed00b91b96372805c8da31ba402e40058da20012366c6cd0009244653e8a8686af0fe41ab4907803224c23b4c47912e1077600e81dc83b700740ed40d38036034a219c36b086517a61fc85e888270fcc20945e787f2179a2f5c3f90bd514461fb85108a1f0fdc287437b86ce0dea01ec019007900ee00c803a8073006401c438b803e0e2a1c4c01f07110e1e00f838688230fcc20840d580360352364c33f0d2101160108044884b0fec212442787f6109a06fc02301bd038601180e081bb008c06e41ef804a07ba2fec4010bf907b601281ec8a4b0ffc29245fb880217ea2ffc4010bfd14a61ff85288a470ffc291452787fe149a300c4010c011a0609489f689ef0ffc3404237932a08da199c4bd15cd0b9617e885710b62bac32586610ed2183a11bc6a30a361a3c4c08552811308dc56a83130d92022419482bf06ca241c16d82370f6e1f6405c82e50ff218dc32587b701721f9c3f187790666250c3f943338f6e02e435b84f70fdd0b963f387e30ef21a8c17287ef06661fca483c08905821b223d5c38d149d1da62ed89f31222241a375c6eb00b91b2e00289dd0de11b2611b8a9e866712f457642e58d422a9211bc23715a21b2c11b87c7017222243ca83f107fe1004172808905b60ca41b282bf10121a44463864b0c6e0ccc45a86b7117a2bbc36486610e6d0cce495814a846f0b940448435047a1b2c11b8769125a0d943518ab305ca022421a823d0d9608dc3b482bf125a0d9435183330f560bf432588570f12216c3df88670ffe02e44a1c6c90e6e16ac3308a908e6f19ec307826d12851b2605c864b0bb617842ee86c90ede1cdc48384450cc60f645674907896e241a364c0b90d921c144f9863305560aa4505800503ba00bc00b81fc93e71b2415b81c3036a00144b3c42d0c69250e33c860f029209f448ec9f306490cce35b836506660cc4025891d026a12ac08a492d846e0b943658089057e0bf43df88630ffe02e427b47698ed20cc211bc2e50d96022411e8435065208da172c84305c924ae0d98a4d0c5e13cc2d3892a921b143c1de89430ea91b1e36380048d97022436582c11085241e26383bc8d97022416082e585ca2a8227bc1c502950b9617289aa89e712f433142e5811208f41728aa0868f0f041e485d085cb0cb402581351212169c0258ad9068d052e25e8a448113022454640958122259a044c14b0112024441d878f10ea0bf44ed885481132b7c3c789ab151a2b7c0a58259063220ec3c78875047a190c32e833f067a221414580710c6e1ae404480950272028c53584fd0aa621ec25e8ac50d95052e56f83130fc20b9441d878f10ea052c25e887b031a276a0a5c4f70f82052c3c78ab5036624ac279892c82972b7c172814b09ee1f0418987e110761e3c43a833f0676221403889070c96021c43d84bd156a06cc56042e589ee1e3c43a823d086a0c4c3f0890d15be08de54789f90aee014411b83cb021e0b924fcc92b09e615da486c4f710761e3c43a823d086a2b7c19d833d00e21da602585768e6b145434644f795be13dc41d8a8d0f1e21d40c289da89ef2a343c789ab10761e3c43a823d06760cf4038804b09ee2b6c1a346cb90ea1e3c145887f10e621bc3c684bd149a18bc33185a70b5616dc1228acf0436200414a80708aef031c09c428b853a0a2c03844f98f1e26aa27bc04b157513ce11c82e6879b00fc2bb4361885618d21afc107000a1b2c37d4357877a179c39a87730ed10d1e09a82e3047d08f6188823d068e207c1ab82bf0ff50d5e16084af15c21eea1a3c23d06ae0d8456a84f306be197421a84f7157a13cc144829905820a6c1498a75152e13e41e68347120a2afc56943478626197421a8abd121a13dc25787790fc61f9c3f983470f6e02e457489f0938f129c34643eb87d20fac12144f395aa0b04279865d086a12bc54b84f907d20fac12381b3156a0c4c3db49058046009415e44f386522b521b0ca8d06af08f41ab84f305fa12bc482829b05260a2414c8a7506c210041608aef0d461a2a230c0d908c10d864828289053229d41b08aab0f150d86482829b05260a2414c8a7505822a1405c836113f2045c0388acd138e2a8a53ac32906660bf4499c85d14e924162578933120a1a8c35b82bf05822bbc17e8ae495df0fc43ca8889117a231c3e3880901722bae57589f095cb045c4fc8a8501722aac551c4af10ae1e2442d886d0ffe2a8c2ca89f1152316dc5674a8595561efa4fccaab10cd24ce17e832909ae12bc42e878b0662012c16087bf017229140d9824713f208fa279c35710ea24cc54284f304b208f42578a91053a21fc56f833f156e2212548c78f10ea08f4038833d15bd13ce1ab8875126613cc542c2fd152129be2f7868a89e70d5c11e84af09e6169c4f88885067e2b7a4f8c64b0cc513ce43a8a8515bd0d5e11e835709e629bc57284af15de0a6432e843513e2276a578c1c50f712b96572802500460ca415e4a6f89e60d5c11e84af14de2bbe15f82c115ce0bf44314ae795ce02e417e88570f12216c3ff8aed949a18bc3318aeb8b6e2ba62d58ace95cf0bf43df4ae585fa1e2a571c5f10af5) (ReplayFast.packedGroup 6 0x2e442d88570f1221743c58bed10ce0c44199881d10c602243518269147a21b4309860f027618dc4f88b9b0bb6178417284b7128a0ac45de4bed8d6e1a84431886d097a27c25f5ca290e5e2514286838697d30de40e3856697cf0bdc3e04be585fa00325f1c6e700ba1b1c388828517b12f8606a80ec97bf1d0420947398bb619ea266c73909992e4e26385b78b6e198a585c3f307ee14d2549c36b06ce10f2385c3f307f21832179cb3717022512006cb0b17a600343ff4281866a26ea006c00d0cd6205a006c80b102e0034356880105e62d1c3fd400d8f72205c40982f110021a643578819101e02e431b8b6b16ca200c3be880716a60a9c15b82f9050205bc077800d00f62c1c0de8bcc85032d4c31b8b6b16ca195c37386e50e160a045c987490bb6184433c840b0a6218dc5b280ef152603a22ecc5d90add2a4e36889070de60004008896101a908de11b8a9297bb05b43684bdb805e071c1004bd98402068c0ff4bd782ba0d525eac25503fd2f4e5dc87d511a62cd44354bd1815203340744bcf94be07fa5e6c5b30b52158439e86d3085a02a42204a338c1e184c12a8a3308212f2e46183ca979313f433e4bc7915a0f2a5e2cb3b0b9221fa0b1c03102c603ba5e1c5cb0b9e2f0645e83ca977f18ec33f4bbd806208025ddc27304f6207a5dcc66f176f169c54e4bb5836e15925d9c15f176305140744ba380622e8a5d7c1690a752c1e3098b07081e1b9a5d6c967087e2eae5c68b8a975300dc0fe4ba7896214da5d2c01b003203b2281c5030a6d2e8e0b680ee97431a6435788ea929b25344424b9f87e60fe43084b9d82ba2b125cdc3d1079e111238bc26d04a6095c0fd85610c1d0016002871697331cf43698b97855a18d25cac3f307ee14e25c9c4070976184c5c8c3d908892e3e20384bb0a692e3621f83d708812e2e3678751099d2e264b386e50dd61d343ac850f0852258421f83d7099d2e1e38181dc970b1abc35688e49707047421f4b8186d60d9c2204b7f96fe221434a887e96ff1a6435688f89697195c0a08b4b01d12df61a682d896f705740a380e892cf10ac24e843e855f0abc4b34b798a0a03525bbc42b096214042524b75854e2bfa5b9c429085a1b2e36580d49697195c0a38b4a828304fc0a0867c96e31bfc0bc4b6f87f20fdc33c4b6d86d618d25b4c2ad16d12dae32b850916952da60db8b67887218d2583c6130c1e101c5834b658cae0c842f0867a96bf2d542b383770e912c2e5858b5f10292d8e40483ca96bf1ff45af87fe96c316cc5144b5f85860bc44004b5d839a159a585cb0b10a221ac47d82c316b70bc44414b4d85862142585cb0b169a21a25a4cb4908252d662ee863d0cf12d5e29c86090c512d562d4856496a710ac258843e96a30d6c15e4b4f8bb616a43074b4d91a22cd43e94b4b864619f25a4c6f70e892d1e2e5866e9663156c4ad4b0b9616217c598866a968b0bc442f4b318d520bc443b4ac995920dea585cb3116152d0e0e98b4181960af259fc81f167b0b0c40d4b3b90ea0f2a59cc2f110cd2cde00d801901d52cc633586a90d4a2cc443382f110fd2cc63548b31166a215258dcb1b08c92cd61538b2c96631a4c35380b905e21e2442b885b10c621b40b8827b038a2984017803116622cce52782b696630d54597c31d063e1b42596c0b915fd2cae20986c50e7d2ca632b831b13612c9e2d38abc964b16742fe4b2382e205943f74b2190860f2a58fc27b163b05c41aa4b1b81b6149422f4b19816612fc21f4b178cae26c258ac9d50ac92c4e32b8b0285770aec2324b1186da159a585c7bf161619aa587c4b109761cf2586c68b0b4e175c3074b0b8d520bc43e04b09881a101457c4b078bb61d22582c36d07060e724d8c63f13612c0e31e85dd0cf52b962c48ae4960307145384aff838a0ada57ec4030c252bee34c866a95f31404284894495ef00c40b780ee842b08540d24af5805e07f24f0c82713c220c2579c42d087d2bbe354869311092bb6355866c95d70bc44354ae988ea1922573c58315cb11e43244ae18ab61e4a56dca730cf906860d0879295b31f3c567c55b0eed2b362038944843300143848218958b09ec1aa4ac18ab61d2a55fc2f50f6d27fe01b89fe957b07042b2438b87ea1bbc1c54abb83822862559c5830fe12aae13a8612954b169c2b24aa395461f6c17987de95470bd4184881c953f1a94548c57d0c912a36354866a950f070410040e1829e0382542c88f11661e8448d4a7f8daa1d7253ec03f0842025a53ac10f13f5293e15482ab1231044608889fa947f042c19e82ea93f30cfc17349f385120a644e649dd8a02141436786e90c6927361968a3f00e1265625482ec930307143ec4943843a1dca498c21b043a1c8c038492d848617141e5492b843a25423cfc6a114fd1e6e3d180088f271ec400447778eee00223bdc78700111dce3cd80088ee31e7c004476f8ef600223b5c7b500111d9e3bf80088ec31e4c004475b8f2e0f2a3a5c02700110e4e1fe8392871f0ff41c7439187fa0e42391c79700110e2e1fa838a87130fd41c4438787ea0e1a1c5c36907150e261b48388870f0da41c347218e461c8238cc7230e311c1e39187068def1c8c37b46df8e461b7a1dec75b077901763ad805c800b1d6c00246cd8ed61b3236ec76b0db910ce3b784328e0b1dbc38246f38ede))) (q (q (ReplayFast.packedGroup 6 0x18f418e8cf18bca19ea213c3e1084d33be3258b0299db0f941c04ceb91a61a944674ce9906a1a4c41b4ce790ee09d44144ce599ca1acc35488f699cb21fc352888299c721dc35488d299c30cdc4814cdf8b62159266ec5090cf9336e31e8aae8c0316743004cd9877e0fec1fe8cd787020eb2221c36b06ce110a304cacd0c12166a0a7c14f01bd335606084870891334e2658a2e85cb0b944658b01101d334605e80b10f91301e1898c06999f008c4f54ccd8fd20f2a665c3850c7e15ba664c46b09c22fea4f1c8bf13c5331e2c3838d0af52f263178bc9095933163ad8008998710041ff86889983292c3314cbf838a0aac05382b6979b15845e6842b088132ae6558838896b12d42808536995732ac18282bf10a932f62d38562997730f42234cb9814631da658c6990d1932be2da8a7a995732ac3df80b10ffe07143c48857195e218c0b382b7142602bc31982a9055615942b38b19196132be65587bf0ffe07141828855062621ac3578caf10be32de55a84af196b2edc3364cb38bde25aa588cb11088d32c61ec8cac995f0c3c48a881c995b1b0c392837a99570c1442a82c1107127962fc89e499530e3423d8a20994f159c2b283d906f53296126853b0a6e020c0a486d099471c143684ca1849e092c2b849778d2a25da4bdc6ab12f5327e0de8918993b07142b54c9b89e217243374c978316325a64cc85d1201325e0be8070992b11b422f4c938b8619a2648c1090241323e03d807d0c25323603e80790a71322e08684ac991311bc2254c87870a1172642c16f01d91ac60b884bd0a6d16e624586b1083a0ed4022808b011a16e42aa84a71221320e2eb8c818b62183a63fc0a9016e1b1a15dc2bb10712676242899c98fb16c454e4c7b949e18d263cc1c503f531de1b6844e98eb12142254c73870a19042b94c718bc2176c4a24c6f885202e45264c6d8816014a635c40512890aee15d82c310a931a604c80d298cf18f46324c5d8c7e177451c42bb85760c1c4354c438782129c5fd4c3d86da158a0f4c1e9057930b6205853885770aec41c40dd88ca037422f4c25888e0dfc4bfc5cf0cdd0aee6128c2d10aa30f415d864710c60b1c16487ff0f7e30ac05180b90162217c4c787de8577317442c8c3d0c8e19143528867185a2154621827b10720c143ef8c6710ca0e344bf85d7057615ea4bfc6110c1e100c2d383ad0cde13bc4bf4c67985a215461e86a510ce3174621827b184a218c349886d18ce0c7c228878910b61774308863d0bba103c3774c67985a215461e86a510ce310c13d8c2510c620e41648b1d0f7d03760aa80dc98cb17742b74c5f8c122b34329867a98bb30f43528867185a215462f885918ba0e0c61e869310da218431f8c250af2319462c885e98cb21846128c3d0d2615e462e838310da18fc3528867185a2154431865d0f12216c21a8c65063e0c7441c82c90f7e05c429c8537060a103c20386e50e9a13fc2684c65987a1a4c43686a510ce30b442a8c2510c61e2442b885b18c1318e27789d498bb30f43498c250af2191c32286a5185a215462e82c9107131861aa8629136205840b985e10bb619544a28b07159a0f6c29a4c5d90ce317462fc27b1887310c3ff4c5d90c61efc0b88839058e1ffc62e802914c1317643183b518b7100c29c4c4f8ca6313a62cc42908ad315e18e8c5584de0d525b0c5a916c1314e04e80d298a3177458186290ca62be2627c655128931361b8839c9817159c0148c0a989713642254c498caa19e2566c40f1599311e0588a12988b24d45244c3d985a215418289970fbe19a42e38c3c98870b1c41c4c418b6a183a61fc4d90cd528d62428a34987b217433585cf186130ee1f4866a9873141429a4c37926a159261ac4af0cd530ce237898e800b001418b4c3189ba0f2a612cc25185b0b0c41c4c25984a30b442a885d09ca13a426a83cb0b8e2a8a617c5c7079530b63538668922b19a433585c7122930ae0b88a1095d31a9c574491590ba2452614c16701d1309e2708c258d4e19aa611c59d0cd130864bc837e983f0f041bf4c1d89c219aa60dc8390ca22142131c46f08bd098613082630d1530663158429085a15cc3638c178e5a0e1a60ac41507dd0a8e12d82a29827073415b4c11801e0ada607c2d50f250a8e0d68226851f0a8c1474c0d8d6219242be85890721302e1b683ae981321441618c07860a220a602c3870e5e28a2601c1c50acd1bbe2b8856f03b21bba600c5b317ff16a448946ef8dde0e1a5fec0c108952fee1bf8446815f00bc05780ee97cb16bc55e491b81a2033c48d4aa986f61c9c36c4a33853a106c554478b8c7e141433c45df888a2d4c1b789448b731ac420e848b0aad0cce309860f081e101c2ef41f38c7a183c0f9857085cb22841c688d6846f00342dc8be510be1efc18388550172216c3c4885d0f160c4440e808904d20a6c14c8a3d10ce04ec1998863046e21b4325863717260b9431982b1087e289410081fb0cc200c45194bf9885a11025fbc5bd15792ac625e8ab097eb04f40a38536886710cc31a4bf382be03b25f8c255049e07ea5f7c24f06ad2fb62f78688977b1de43f189448b7300345f2878b10be0c1c42a8bbd0b72219c188881d14870a6c04445b990aa1efc05c87890f1616e4199881d10c60224351826910da18dc172866114852ef63df830710aa) (ReplayFast.packedGroup 6 0x23c213408b811601bc0368671069a0b1c1a582d50b1f0c0c41343e18d4e266a045c08b0aba2972045c3eb179a13c4353866f0b4e0fb41f283e1035e06ac0d882e705da042c0458647088d022e1a68a1f000e163c53380c70272067404a808a943f0d3450f85dd0c1e09d46738a491045287e41788cd1146072450f4a5d8796043c0d882ec9383263451f83eb138128fe20083ff118e1a4c34449cd860620ba4e0c98d0c0629743498c3b0cd215742e9498d91860fac41a81b105ce0c0c441832910a10fae2ad80f9800e0874695898d07d628fc2fd8d4101f117ee14585cd048503e610e83eb13f226341e18d310bf603e418389c081f30ca407c49c190fa352443f43eb931a0f0c6988007043a34ac4e089f315ae090c2e685fb01f20c646aa884c81f30874695800713e608fc0d3898d04860f841f589b904ce273464b8097027203e406349c195ba34c24c6c9c1131935564258cef10a5354e2458583076d354611e88769a9f11e41c6858312c5350618c82d49a6b2a4c05686c68d871b0c36b4d3381721f4a698c9c11a6234cc6178b6d11ed34ce10e8d2b1a8134c6698821d1a5627e44e08851185e3502698c21d1a5629b413481ab1382087469582450b4e30bc47f860f0bba156c4784add860e20ea4dcc9b905a929b656e8242937334ac10e8d351372001c10e8d2b1a6227cc0d582450b4e353c2b249b99a56001c536829504b234cc4dc4d4f838a34f26a6c1c51025352e183887c9a9333bc5314d4789c6153a6a2c30710a1350e10e82e705da0544695800713820a2c4964d418356091269fc64b136134e669c83549a7b205c69dc307100134e60b889929a6f087469ac1ab047d34ae4e08d2a9a6705440384d31938213bc3378c2f8b9e30ba695c051131924b612185cd125933061be84ed088d30ee3498bcd987619a252ac03514a92e1e26c84eb1641270608789b892e702e46098bcd056d02a60548af2921309f41368af886b3195428086790c0a14d2112c6c7170d088619582ea824b08941ac82211382088441c81251981109631283e10c3d08863c38843044a088464b4225824a0d34212829b1a5221446958909124a1acc427878701122114698805112e608940994973824e25cc3bd4d318272030416b8a6d0ef524266958425053604943c38843065a012c09a8909021e17342e28b209a5720e40928425198334a4642c2fd10a1089608782251641109640d8d2b07bf0c444284223821e04d2110c2210ef504b633e82570cf104a6195812c824b0f7c69a8125044604a42128365132a2a843c38843065a012c098890909520fa45904425853626521efc125044634d43c3884305fa0c4441c881b053624942e2821f190a0cb2111cd35069a1e1c42186b3109e08f44228d3304460bf4188883910360a6c2e2821f0486012c4e642239a6a0d34359884f047a211469980630f0e210c17e8839065a04b611182e6824b34d41a687871086325c0c58125025a1acc427823d108a0f7c699412d9a6a1e1c4218c97024a062c09683df95420cb411182ea825b34d40c387bd095e34cc42280b9025a169c660412d9a6a0d346998845047a213c0c787871086325c0be89e7024a04b40c583df1a62188c30f8589084934c6132825f04860bac4e043df8f0e210c64b817d13ce34d41ef862304be0fac4ca422585ce08943bd49958622206a094c12903621dea094c995103604a4695885105fe34c269ac8510d5a343a699c4ed09b62c82698c2ed107126564ca8d310b96306c2e588510b4e12bc3314d31853604bc121824703521dea4cac29b025e26546988242932b0fa42e28b21132a34c610e877a9a5f043c1744d2d8b420b9a695c6ad0cd6343e3348c9b09ba170c5904c858096090a4f2c1c3036a24620f6c57b0ab625ac4f281ec98bf141422b8c8d071200ec36f87308dff1bfc0bb4bad8cf6176c5d6408b81160842130c26105792db62e685c5179527765b689dc87e70fcc62f4c61806232125d6cb81175930661b58c1897d70da45f54b9986d2343a5b9c36b16e527761fb89dc96df1414630473786ce2e62304cb6f0e6d177e1f986088887110c2ef4b8987ee2e22199cb9f06652eb61fb8bac97d70fdc5f54ca5972a32925e4c62b17912c261fb8b0899fb18fc67e4c7187f231c2566c3f31599246e00d891a982302fc6084acb87ee2b2a57cc3f715f1343e1fb8d0e995b0d9c6564b7380362dca5dec7e7177916e62c485b8981b009c6064215855a0852670c6a119c12f0e1838ade96ef19545bb438b803e0e2a4f0c9e11743171c5e1494d97422532694c6ad12e9349e41383ca9a4b21741e54d23917e0f2a1c9c02707250e46013839090d30aec4344d1f885610b43698d1e9a4306b40f74d1f8e621cf42ecc3870bb1347613d81fa9a371a944af4d19843e0bb268bc5c70cd10dd61ba8b5c9a2b231c1e546098c161822689c5c70cd9344659888ee9a1f14142808c049a1b2adc40b84d909d615645b14c1f8b4e1832582c39508de307c5828446983f11bc58d8c1f088d342e2578a149a13008c01384649a0f12bc3374bcd837a2f321c7c027071d3416278866c9887098c6218b1a9a070dfc2274d01881a05cc29d4cff881a14e267ec505136218bc22b4cfb82ae11a267cc64b0cf1180631386010c4933de19f868a99eb0bf417c883499e7)) (q (ReplayFast.packedGroup 6 0x19141df83c5078e2a2c13187c70b162b140b28ccd09d205b40ae840107fe1b2446389d5008a22fc421858b17d218dc46186450a5609ec444879507e2183c5da85e112361b9c33f8c7f1711098e322858b158a098c2418477091a22b4458889b08c20dcc6b785629707046c5c14461878a0f1c1df84af09d228bc08d8ccc84c705641e283c707f60ffc1df84610a9e22c425784e909c2333413188ac88c30ff41ff84608c8b2a2c2c5827b17e6191445a88890f2a0ff41f883ff08021b244638b6f1aad2fce1e383c5077e0c646ac88c7063634941748103063e0c74022834d0b16180c35f88b504f622243ca83f1060a333449f88ad16ee24d45834645808a0d340f882d88b1f02e40744263823628ba022c8430b1e35d402283fd07fe098c456858f0c8a21d435488c31aca13cc2c7864510ea1aa46bd88c28c8b01146a487c707fa0ffc13188ad0a56163c32280b9078a30ac44d847916351916349869d198501162c783ff0802359c45882c90b1e07c46bf8bf3113619140224cd98c5e2d62022c04519b12fce6bc85050c7e0b243e38d5d0b1e162c44483f11afa21d435488c3038a359425984c10cf217842ed8749006e162c3ca83f1144a09f437380d117e535fe323858e9afb05c46164d7b8b62162a6bccd750b1d35762c78d751af235744618d650cc5357616487c71aba231c282858f0d5221d40b885369af30b243e3858f0b1616c446186a70d521a4c45a8875118e05c449c4d75916a1a9c35a8cc29adf162c2d385b10cde230a6aec58f07fe10046ae4d67918e3576349869d0d922f0c4614d5987fe10043484d4987fa0ffc23e846099f327945144a1f860a21d24d3c5051279163e421858f058621d22c7c58f143d24c65db86688b1f0c1c321858f06320c6c434879700da019445ec30305ce24c4413458f91860f141e383bf0b1e22d418283e11999163e421858b04f62c7416487c68b17163c2c587c70592210a2c5ccf910ea163c45e858b0d4a269a2c5c58f1a9222f41fd84010c3a188c2c5858904d2202444d8d2b806e298267ccd670b1d330e6ae88c2934f0c1c461458f917a269c6a483fb080218842c788c3060e0c4443a829b104d163e4d38d49117a0fec200861d0d5a21d42c78a8b85e221722c7c9a71a9222f41fd84010c421874356887504d20f141e383bf0b1e0a5c4048305199a330c18c835502b219bc13483fd07f612bc27788ad19f22a2c09882e3048a06cc5228201087200a421e836d1a552a2e1198a8a99f31e5c03680650d0224c41764cc388020fec6a488bd0c3a1ab4391858f8b1e21d24d3cd6f1186269c6a488bd0d5619a2543c4e90cd9269e45f8d6f150e35d44d388428e470b5439149a7918635241fe83ff19f206cc4d3866f1ab212bc1e283c7077e2ad445684ef060a33324d3ccf9117a22d466188c7116214146bc853702e2269a6bccd491a0d35de2828d5593660adc5a4c43b0acd269e45a88b10a0a0f1c1e283bf117a355429b817302d6058466689a70c5e0d4433e49a78a6a06cc45e8d551a92116433784ef115a29145118c69079e269c5a44cf9878e0f141df88bd05e234946a48d771a9233e26bbc6190cd135d62c78a869ae700ec36d86d09adf0c1c5434d6387fa0ffc235845e99f31e5c036806512620902543cd49117a0fec2008875150e202415086230d5a230c40483c5078e0efc18882fd104e34943cb806d00ca1c8c49881cf04812a1e45f8a8710852b5e0e081fa950f21d445e82c10f8e2b5c45a8a87116218ec6b188c70a0a35bc35688c31aca34fc67c812d1ae6029c17e850511121e546ba8057006205bc19285390e3a020c4f282009aeb141445e888907e235d40af80d10a6e14e407684b3098200dc44d84130afe1d0445c85e30e9135d63ca83f1123935ce3ca83f115ee0bf45d9891c9adf352445e83fb0802188c14d8827062219a44614d6387fe10043508d62950f21d416087c715ae22d454388ad10ea352445e80b91ade209c0df814b11861ab46b8c97d156935be43a8d49117a1e5c1fd84010536188c35688c306c60222543c87511121e541fe83f107fe117c234846d0196226c01b8a871186280463080ed02be029c05a831117c60ad46b5c201049607f2543c0371a9222f41fd84010d5a188c134829b150e209a56bc8bd07f6352420086b70c460a6c41382c10f8e0f141e383ff077e2b5c46189c1199a19b425784e1115a02cc0df8a4495af1adc14d88271ad6231c2de8ad69aaf355c4584d6d8c6e287a6aac6371aa935ae1ff84011ac535265db8d489ad306bc0f74965838a07f2022c065090a01144b24d678586210a6a4c8bd101235241e28ba11ac22db26b2c3c5078e0ffc1df84010ca2192c69286c9118d358e19a868e9ac30c1c43a82bf1085357e45c855b0e45357618388749ab707944214d598f8e355e06c84689aab330c4634d4999da209a6a0c3191a7d34ae1d883731135330e34a8cc299db169c53d4ce78d92210a114c06f078e08a4113c1b1044d2b5e32583c5078e0fec1ff83bf0cc60c542578ccd031e154a114ca5d0451299e52f81fc94bb08743914a1f9986231a114c06f078e06c411449c18d5e063c2748552931b0cbc34c868e92c712bc27789a51159109e34c8cc28117022c16382cd1075022e4c6855b011627021a5c4dd1275023e67683ad12c6) (ReplayFast.packedGroup 6 0xb9427d863d0c7e08a41e385838c5a2bfa1e3c0a301720f1a114c2290c7e18b442e87e9088e160c59688ca8b07217431f82290fd2160c22386a715ce18b40e28875113a222605c82b690eb2c0418283e10fd5160e114863f11ae1a9c32483050b061fb444f8b01127e23223f4c87508ea1fa243ac8d70902122c4648b01113d21761b68c02908725e466447c78ab61e6a27dc63d0c6e3442172c2290c7e18dc17284fb0f8e239c2748809860a1fd23e3c2290c7e1f1c46b87e988de11e44658b0111411f1e23a84e90f2f0c143f644fb91f623a423a88de85cb18f417284fb11e20c143fb84e709ae15645e544fb89ca135427084e90c7a18dc27d88ef0ab2348a27dc6a70c9213ec1828ab30fc913ee01b8677153e13ec13d87959602233a33bc3050fe113ee10081f1060a2602172c22903e218fc31e867111c623a442484fb060a1fbc27788d705ca2c6a27dc4dd07f70c143f743c791b232244664229838a18fc31e863709f6028c05c80b1060e0c0c1fd82290b160f1c1e486450cee13bc3f687f10fe61c162378a9e8cef33ac4148ba10cd119162ac88f08803214442284ef0fb90fee1fd84fb0172028c20084af02e20fec58e86770a6d100651386030a560d3431f863d0c6e19c453080290802234435f811a880310044648c75113d100664488cd1a9e22721fdc3fb08020f4e1e983cf0ad1162e46887f509de23ea27dc62d056d10060b8827104f60c1c31682b70c6e18fc05180b9045212bc29d43ff8a6e0f4429c43fb84f209ec135827102e218b4183830507f60ada1fec5970ac90fee31b863f014602e411484af078e16541fd85370a02142457c8bbd0f5e13bc3cc43fb912a22343f1888b1866225a1e3c3f1078a0f1c46843f191a61fdc27684db17950f1e1e28ceb1052257c46743c589de13642758ccc845308a4113866b19d61a9464488da845323ec4198b4711e9089e46f8c8911a505962ad846d09f625c208dc307060a23ec49f87f480cb0dcc5054045808a059445f80650c7a046a0b2c0450c8a230c1138d6d0c6e2174463869912c501b66838536808b011445f83c7058e210a032c645147e230a022c80910ea19144618065008a13bc18287e8808b1914461866f0b4e011411488090632162c32186451186180c1ff840107fa19aa022c06d0452019440488750b16191446180450f2a0fc41fd83ff08fe153434b88c7063a210c0b288b90aca17740de85710c1e076c13f8705165d01b61e2806d0fd10f164048a1e80db08a418c8065101221d432288c307fe10041e2806d118e1a5c34743c580ca19144618229063220242c586430c060f121fec6910d7d0f1649f8d590d7d01b618d884300da2172114c8430b161914461880910ea019418287e909de0bc442e866f0b4e24fc32186030f2a0fec1ff84010d92231c35f806d072a11fc6a3815906aa315c13f816511722c0c2ee8c670ca61954314860d0ac60f3c5f54165878e161c1e2406d9ac622c420083ff0d92231c2c5889b18ba357a032c80910ea1e5c0368065138221740b28319117905960b288ad0b1622243ca83f104520ff42208633085610b415b8c130ac606f460043fd915a0594114858b1162270442e888907e20ffc200837306ee0de444d83fd056206f445a86350f8e22e442186c9118e194c32a8c0518cd1f1e1e384010f8d22d644d88b1078e162c444879507e2100468f88b90f8f356c66343fd915a0de41bb858b11121e541f883ff08020adc5aa88430c62293c3648a29118e259c33e422991620f1c1fe83fb01720ad43e3856706da0dcc44d847b00860eba0b2c8ad0452059445a8a5d856a159a45ac16506da02e43e389c110ba0f1c2c583fd07f60ffc20088430d92231c1b9889b00860ec41d78587091a22e44ef88b482cb10a44e0885d101221d41ff840108820c141b9816508522e3421f858b0c8a297433e89b117592976322858b11120fc432986550e921b3c3968751099e277c1c48cfc84530c644e0822910b92706404896385e221d2486c40f175d1c6638c8316904f1b4c398480990860afc1e3472385260222322cd61078d046e45c811b10850f1e0228808878b011440481e515110efe1c284568237011440481e50b0a2a22022c843023601141e283c7077e1c8c43a82f70616349432288268e47046c02289fb15a1191652e82ec88c30ddc2b1445386da15aa213c4530c69089e1ff84010c6e059667388c682370f140368115008a046c413830710ea1184421411b86220116022884280df047c08d8536808b059443a804505821f1a022c8c302ca21d421388c70b16011445f806f10ba18dc5b2816510ea230c444879507e20f141e383fb07fe0efc17d8ccd138222d45b58227095e13bc4b188ad085a2ad405c89e515ee1b42113c1c51ade1592037c16510ea01bc1e3832905ce089c0b2887508c30ca4391416582ca0f1c1e283bf06323564463831b1a4a08a611482e684c7045c08941659186210c322852b008a22fc2c5827b11120fc41e283c707f60ffc1df840115161b24463863704c61f1c562815902ba05b40b28ccd09d2153c61588ad08c222c4239889b006e07fc5ec8bf30cf6183c30886290ca619541e9890c97e7162c3ca83f117e530ae2c5879507e211fc337889b0b4e00dc30781ff17b22fce2ee85e119460772230c8c31086)))) (q (q (q (ReplayFast.packedGroup 6 0x25e416c4c97868a1a343458521191317d40384c85915231fe58088d298eb2fac2b24c57919613a43f54c358cd6171c26e8bc6986713742e38b62986305140764c2f96b6207a615c33f181d30964d5886895130c645444c218ab22f1a602c4dd079530062758b3a97e715942d389d2844f13841134beb839207143fd4be387d61dea5ecc3eb0ecd2ef62778c2492030fac3b54045808a24021f5c04507d503e602280f88bf701142fd428d808a0a325d7c045185d24b6022892c975b01146a1491f808a247a582c0451a6126e602289b895d3011464b428f808a0a3a51ec045147927ce02289f2879701141e54331808a0cc204ac04501290d160228344937f01144df479f808a1e7a145c0450515279e02289e6924701144914987808a261a4edc04513b50cb6022832c80e301140384a4d808a0fac004497992f20b1c1668a4d10762a5e181881a949b29344bc82cd058e190c5748b05152d2d6e02283eb12a12d1e6a588f0960b01145268979059a0b1c5748a6307d62c1458dc04507d61e4a582c30712a12b7656e885095d301143498c3b0cd619a42e38c310fba0c1441d4a918b8e3452526c979058e29324cac55b0ed525e64bc8a9115d226544284aef906e0c4447f4ae9952225e43218ae9190a21a2574c0e315220b4c0478ae9065e214a574ca9115652b9e3fe889510892ace16a877a952325e41618ab315222b464c888830622207a559c643152f21a45e18b5a952301144bc82c314c6023c513833f07d62a2e482800895130c1c6074a63980e1fdc18387e0944f298c47f49798c86038c4bc82d30d5219ac2578a89151621a417c82fb0fb624fc513882895172a24071897905a61aa43348bcd0cd62a2c19780450932271c1e54a8b811e19ac2578837061e1fe449f8a2711a92a2602280e312f20b4c3548669179a19ac32185c7149a2a2443483cb05f613743ee4a89865e271c16a8cc4949b023c4294a35952e33124bcc08f058625e451a4a3f8cd62f3433483e109aa33342e387da946b190c4428aef187619ac3348a351676171c2d0881f13f20be44344a35938e137419f88c70fc125e632e8643011e0c0c178886912f233a441b866b179a19a419f89f9138e16846934979811e190c1788869060a25e419f89ab808a1fe41f5876a92f3190c1788869120a26aa4b1c4ef078a087c3ed48c38172287227dc86906060c1441987f509d219bc2e385cf1a46144c49d408f811e13ea113cc21088d023e113808f11862142047c227011e18fc423846f108a02e423a88490c562932461c227011e18fc423846f108a191c61a8a269173156c3b94843860e237a113c2c7044d16161788868845316a44a24227844e023c31f880d08f2201423789631015023e113863f0c7a08a442588470ffa161404782cd10762ba46a2408f908608a442280b90c5621240478a4d10a1023e4218229108a18f442582270ffa161431f88470c562a7c51384af0cde023c032883e811f0e340474229844e18f4461863f044e22e41148843058e25e44054a278c56269250fc80113830bc43ff4979900a258e3158064908718f4421884b117b156c3bd4843844e18f4461822710860b1c4098a9f058634f2421c227108622f43fe82cd1076258c27189ac92c722f411387fd0c7a212c2c282cd107619244218603086a19c435e865d060a100245ec63d044e22f446148d7860a1f6245ec2c7108612bc1138d0c908718f431f82271172038c22388bd1086212c3fe85850c920b3441d88d70d4e351246bc2270ffa0b341ca86030ce21af41bf83e50cdd210e31e82271186235c16180e30c7a089c31f88b9117a0e5442189630b0a34f2421c4470d4e210a4b1c649058e1a9c69e490f860e205a46bc63d044e230c31e863f044e22e4223867101c622f41ca860306fe0f0458d83e50aea19c432482c30cde1af245ec8bd109620fc1c680dc917b22f4461c2c7102122f61638165100922e64068875858e211a3b4cc6101da057c5f1470586260bf43fa86b385ca21a2113c637044e18f4688457d8c5a0f1e45c844a844f0f1c113863d0afa1c1445e88750c7e1da423782c3109a1acc54848bd8c7e18f443e8879038a22f445fc3130fc2136c2768559167522f63168c891173028c15b48ad85fa21a2382cc7d0afb0f1c113863f0c7a22c44568705117215f4161884c8e0b21e4441870510fd22b631e863f044e0f1c45888ad072a22f446188bf058621442708848917f18fc31e88b1115a0e5446188bf08de111c1bf83e50586214442486a9121d230e43c888310f611bc35384e11086111a45ec63f044e0f1c31e88b1115a00dc21a840b117a230c46b8c470801235e16188bc918f0bec43448c3917e11bc223836d074122fe31f8a8d11bd22e63b4846f1172192245ec6710c7e089c1e3863d116222b4205852b0c5a20ec43c8883038a2c1427787e101620ada458c84b058621f2456c8b1146a22b445cc6a9169922c64588870915b21e40b28870878f22b41e38895116b0b0c42248b1858620fa456c3c7044e18fc31e887d10f221dc580822910e1226e5808870912b02e42c148758586212a3f4c83f160221123cac79511491da61618846878f071431b88d10c5a2222172c04507d6256a113c307044d08a66678768844f18fc31b862d05ca08a447d81c5056e028c05c82268453) (ReplayFast.packedGroup 6 0x46c49389950c760c1418182f10fda20ac43080c109de0cfc4828d4e9adb2bac6158ad09ac706140804995823618dc4ca411b811e358c3e9811b0582213a6b2cd651065359e28e86909acb0b943fa4d638236023c16782c30f79356641985cd0b8a348a4a5c51d0d11046e08d8881060a0c0c17887f5106621a4172811b9296023c08d82d10f792b3e0478ace98671f6461987fa8237252c3fe811b1076071418388510d2630da4a5c08f12961f4c162894b1102046c6ac8d63011e1f4c06c8d64879b0a740c283cc9acb0c1418182f10fea20cc43480f9139207bc44a4d6392962cc26acc94b1662248a6abc5c70795352e4678a711149252e047894b05921f026a4c03f00e1252e08d894b059235624a5c08f0d260b246ab411b823622f4429863d1095237626e8d1489f7214c31f88468237023c08d82c7058a1f4a08dcd491102046c4c488fd0c7e237417884fa8237352444089891a9222046b181d111fa18fc46e8815011e1f4c0e2811b129611c44538a7111a1046e47a88e7011e1f4c47e863f11ba036431e88ef023623442328383071a229c2058d4a9ac7352444086bf03a319743d6830506060bc43fa883310d22c142e589db053a07444944d6190fa357e2ad89509abb0e445104d5b860e2c6a6acc08f1325355e182830305e21edc3dd87bf07d619ac5e6866909ba171c662499393261f026a7ca6913b5352604782c91a91352e1b9839c9a931f046a3c305060e0c0c17887b70f761efc6a1cb050eed33062e784f10cdd2b8e2c08ae297e7171c6914aeb97862bac4414ae795a2220c1788cc083db220418381ec92f32fcc475c30505e21f7a0f6cae71101023e0f689790c72023c4758d3d857e212a475c8eb011f25e431c808f19cf21f4664c307060a0c0c17887f1105e21945828a829983303c4354c1d90ee0c1c469408f917a3074047833f13d6001c4a88ca785e2253a5a2cb4510ed307660e88bc994713742788b20983b24144f54bf390aa0bec3f0497983da25e44278bf3057e22025f9c97916830c1c573c30506060bc43fa883310d22b4e582895a93df092448349d385fa2192491c9230c7218ec46c492391ba190447748eb91d622f248fc6691036171c5c348eb857e07b21d1c44b0746113a472c6950cd5238627583ca91b7043c1e5472792762e82200c85110721f74200881b0cde173c2e38727164122661eb839c912b0cfc15e47a9886a0f141f84769875a0df61be83ca8e83173c2e3856307960db44fe47278a3a24ea047c08f12f223f44ca8a0c8afb11b4660428189b234520f6c1ed12f2339a0f6cca3069a07b4140857d0d461da43938639047a1d0419a89271096211428b891f0bee1a223a0c7410e4d1da665181ed0afa1a8c3b48335066e1ea449387870a2e248c2a8846b15cd1ea64bc884e8ed3328c0f6857d0502274c3a0c6a3137618ec31c88d9038a337c46d472792f218b2382c8f5124a20ca316c3110e0a20ca2bec28103da328c047862d0afa138c569462d811e225446a457d811e25e447e863b11c22834235857d0e4e144c4f78383071a22ac01b862d0a9a100c1cf4727811e25e447e863b11c211ac68a862d0b06028c05884490ff20f740c785568c5b023c0e286b719be23e22bec08f12f223f42ac8a0c850307b4651857d0d4618b431d82810d461c9c28b8c1d13760cd419c8337108a1e1c580892300e220fc20f84730aa91c9e39384e50d4619aa316c6a312f223ec31688dd13760cd4427462d8d4625e432088ef109e0cd44b587350bee348c272866a8afb07b44bc808f0c5a23f447f863b038a23842be888911a915f6270846b0af91c9e351863b0c72249c46c833512d61cd42fb83ca8503214414088de83db225444c89d303da1c9c47587ea8e4f328c31c88cd108a27a446781c518fa159446985a70d3219b4682896b09ba17dc5e341ed93a618e45f9874103da0c4c3f841ed93a62fcc3a08c7d1132328c0f6884913d223920f6cca311b60c4c0f687270fb91d065f9889913a618e4651874111c621244f48c7d11c91d065f9889913a618e4651874110960cd4188882f18fa23b43508ce1124a2414574474193a62fcc44c8ca31992236c0f68727024b0494426472799460d3419a89e91a9a1ea445d8893114a0c442c18037016a029c10081fd03a6092c5a0876883db328c1ca846d071a07b44b8845f1a9a032c27e8583016a318465385650e4e16ec33087411a63104c29a48db8c76249c4f488da999331f45f9c89913a62fcc664858301621fda664c117038a18e447885830146159c1b6855907e2113a5f9cca3038a2fca55cc5ef079523ae05885829133023c46a808f13a623ac55c88c511321ecc651834d199223fc6988d3d115600dc0e2831106ea32fc10081fd05fa074c125886d0ed20ca45a04d3d811e274c31d88e102ca2832698c08f199231f447f4cc9811e07142c180b119861fe24e9c89512f2328c4688cc9011e25e447e8699127e274c69887f50b8e0c3c41941ed8d420e342f8857f03d927a635089e8999323ec18982fd06221fd44348cc9106534c63358bcd09b2348a60ec6971839343646c855b0ee1341e617885499d72114414885f128627e2610c4f109ba3082673c8150c72333e408855b0ecd33264dc895a978b21fc2e18bc4922f20fc19f8916998713bc58a4ca381c6)) (q (ReplayFast.packedGroup 6 0x3f407d803508f60e4408dccff132e046c0d782bc823706ac08d8cfb0691046e12e82590482167c23484f7023533fe67f8d83857a06b41734cff93ae001c19d80710aba046c022810f027201341e54b1b89ee11a250fc7eb16021f923b0c47b08e21dcc580876083df0af4173825b03dd22fe2828bbe913719ec314864b0a0a237a01ac2c500691d4e25f829e81ef05a467f4035943e03dc43d88010c8600d453187e1061e207c6c18877013b12fc05e8ac2806b287c07b887b110a20043c688730c8615b408b809d10ee11c4243887910e2141401a8c2d0a6e0ffc29c840d1136215417e86570f1604b43a98b6b0da91d4e3a9876d09a20eec2f3489b88e203f444d403590f6221443c8505022e1e3443980e302b2226c42a8657025a00d45b589a2806b01fc01a8a60913721ec44280c111362b4444188bf1371226e277893f02661afc337810f0c062f1204eca1f01ee21ec442880110de21cc2b680e3013a2c6c1ca847b10f2141462c8bbf07121cb439888af0dee1c8432989b1025a051419282af01a5027650f887b110a15b4071889b072a11ec43c850518b22efc1c4813d0e621bdc63480d3013a2bfa07bc0f71b230bc443183050fde363e1818d8d905a35061f5879a915f14dc1ff84b10e9103de07b848708f60e5450f856d01c622bc1fec3050fd61fe43f187e70fda141462c8bbf07121cb4398872f0dee350429b83ff09621d24329898107fa1e2a62cc50518b122be07b82f1060622bc3da886d149a20da457c30305e2287c243847b072a15b407188af100e200c40587ff101a1fec2828429177e115c1c4872d0e621cbc37b8d411b1e14dc1ff831909621d2432989b0915f0c0c1788487115e362642f8d7f105122be1788a1f08f60e542b680e3115e218442b885b0af23622457c0e30ada287c1ca847b1b1622bc6c7831914ee36326c7c47b0b0614145df80cb057a00945264d8d958a0d542c18505136218a41ff86530caa2fba457c79d06a229dc6c683f519fa22ba53bc36919fa22323cec01b003e29dc3ce4d8d86a205cc0b08d8d097614bc33e8629189e07145f84d8d82e605841a981c5072a291410081fb017e00ec36c86d71a6a07543724d8b860620ac41088250a0a36262148bbf08ae361e1c4872d0e621cbc37b8d4118a714dc1ff84b10e92194c4d8831f18a618d26a0c42902c20d4463489b116a62e343298a2881ef03dc6a08a629b0b1fb459487de9a8303dc6a08a1e9b0733ac2024d818da22cbc13583549a83190c6a089a719d619ac33786bf0b4e172c63a4ceb89b233aa6b6c3050fb50e66321830506061fac3f287d90fc61de43f387db08e21fb41cc8bd5895e10166b6866a8733141468085350a6e10141a9816106a226c467e8629189e0e645ea4d41860a1f9458087d881ef03dc57580f71af526e606089b914d2276c01180250f621dc46a082bc9aff0fac3b94d7b9ab626426bac82b1652207207bca1f01ee2c6c6ba4d7989de2ee26bac643168a24564cb82f109de35b448a40f79636287c321830301ed295e405847109de24fc293866f0d7e170c2e48b63021e295a6b7c4ef127e35b633785cb0d7d03de4eb80fb01fa03dc0f58c2109de24fc099866f0d7e043c2e1860313c130864a98829184229a25d6c9c105e22c0442c4b318b96090a58dc55b0ec22c043b34acf82c214da50fc2c91661283618287f8934f0c143f54995913e269c3f24977860a0c0c3ed4923901a202c4d387d891930c0c3fd48bd963620d22c1c3eb0ee1100649e88d083d707ac19d82bc82370114099408f8236100431c884b011e1f3c160811b0c72100404787cf10960b1408d8639080221f432189231096023c3e780d9141a204445e88ed119223342c180bd0fe20bc4181886513f220bc5d68895043607ba464c401023618e443e8a0d1192046c32184011246023c31c87cf08e226d433b48bd8802046c31c881104f6190c491884b011e1f3c06c8a0d060a1fc41788865067e225448281d303f606fc41780f913b6018c0f74401917a2b3c1608acf058a26544bb833f0802287a4bbcacf12ee036420082c503d21d9a4bbc977159d352e178886092ef046c31d8401058a2032200c8bd08020b04567484389e2013409c47e985e21efa200c7e91086100404787c1122f11ec4388471160221da3f4c995060e1fa45758ad118562b723f4c843080235b423d84710fd2071442184011ada11ec23889951ade352c4bb833f122e29c45a24d6f9ada210c06c840108f611c4178899504f607ec0e98895168a29c442c4d6d85e20c0c4ca808f0f7a1eec3df8d5f867e347616a87769087046c31d88791086197408d863b10f20c1418182f11ade1fb2464c8c915b9328e2e783ca8803357c2008add08022654464c3071ad9100620088c9159e34740e28583017a1f742b285a70ab2328c3374d1d85e203644ca8ca9038a29c442c8917112a25dc0e98d1d11491006567899508020c1c1828c1d15ba298c5758ad10f62030419f8a8f07e2353a675c4eb0ab20f2a493c44b095e14da200c65d11922654182830305e210045678305132a0c0c1788ceb124e23ac3f9833f12ed33ae4ca8acf06060bc406c827b124e23ac63c81d31129249e4da8cea91932b3c08d863b124e23242c180bd0fda0bc418383031adf21844158b050ee1249e08d863b1086) (ReplayFast.packedGroup 6 0x4040a6846283530e0c3a581a9060e0c143fb830318ca1f6c59887f280d700d412e8361006a0f0406c82590ada03640358d6905790f0601a856d1aba079c01a856d1aba036421a810102b205ec23184fd0a4a0f041c08c5b076d0e9e2e5824684b3055c23141e781b200d423281ab074e1d2c0f382bd04b2099419d830705e221ac1818c65103a219c2e5862086c30e0c510425d806a15b46ae825d0752288212ec03501b204040ac817b030a11941c1802700e21d2c0f382bd012a097419d82f1132e2bac1818c6510ce172c12081b306c20de42b34361860e15942b785730ace2e542f1801d06ce0ddc2e087630ebe293c362865506c112461818830806b0b1401a44898d8e1c0c0ed447d8ca61d6c5fa813d097622bc5ef85388877178c3c544318c52177418183050cde1fcc2e587da81e70c1c3fb40d381f21dc201ac03501a603cc440888510f621f423e8491091221e4438839910ed03ce06980f30592239a1fdc5c3180903ce06980f305922622079c0d301e60b2447e43cd8b862372079c0d3006a03cc40a881108fa1244244880d100a0e6440540f381a600d407983cd060a1fd424487ea879b0c1418187f50fe21f6c23e84910fda265462e825b9a361fca079c0d301e5074612d8d2081e700d4178830310d20744079848910520e7607c877281e700d407981d109220e720e8c1d10d7e24c21cec4350592124a1ccc38518b103ce23e847b11de074445388f504f6102c2ee861081a700d406980f3110a21ec44183131106192c43e878d10de21cc07182fd073221e42828d3f0f1604b41b485e3098212f4259874910ee1c6c2438325079a21c21ccc64b0f1a21cc07180d908e211ec43b8391097a29041b4c12d0a6e14d40a08081134503ce06980f314c507be646820081f703dc46f88a90a0a0e146658cfd09fe29542f185e5063e25141a883fe81ef0da41b5888d0a0a115a079c0d3060e00d44c88aeb01f21e4a069c03501c603cc439878d110a21ec43e80fb0fc207bc43c85050ea621dc2438871070a332c07b845d08ae179431784311362051437586f501a507be3f0887b08e211ec43b8a1b10e103ee079887b110a200401a887d0f1a21bc43980e301f621e4282811b10ee121c06084ef10e20e14665845d09fe115c52a85e30bca18bc22789b106da0514635839c823721ec4428505022e20042148bbf0196046c0ba881f03de215413cc657054e18d20f7c80101f207bc18c81c51aa905d643d84b109761e344378873037e2f942b38a2906f210ec599411b945e14dc29a8bf518d20204379870102e903ee48b880081e700d41fd80f3141a03ec06c80f301960e643cb8505177e269a079c03501e60c0c41b8a5901f21daa079c0fb01ae0364065864301e620344a78505177e295a079c0fb01e6035c06c8023019609e408d87610f3a1e6208dc0fb01b2190c01a826b02351d86321803501c6124c1ca876116de0c6c4308579177e217a3b0c0e31392276c53484af09ba13c43b083190b062a3c1a48bc68ec3160c2828bbf0ec109e613c8469060622fc41540fb806a03ec1fdc3fb05e203f443146ff80f21bfa07ec0fd060620b207ec0f90f3503ee07e80fb14190f360a28c8681f703f44558819006a23cc18188370c8635bc24983cd063229643da89db05d22a3c0c2804b021e03ec09c87b389e234521e6c303106e1ed41e689db14b10f361ca88c50f66038c03983cd11f209ec5628161038a298463c8567002207646b948ab81fa2064238847b11aa2c044554a77863224566c181ee8237190c07189150c86124c181839516de0c6c6ba88610f12217c5ea834881fb03f446b80fd023600d40718d49073310d424383988c33141453b89b119fa18a4329865507ea18640d7816b0fe236561c287e49b27006c00f845c9a93190c2498395134e33fe4bb879711d61e7462c83fd19f714145df8b1b06320b540f74b1b87ea0da4214850513be26c431486530caa179458d81ae81fb046c32180fd1ade232413cc643132e09ae27780c10cde19ac35f86030b96326c2e1826b06320ba408783031a4d09ae53b812b0a0a26c467e86290ca619540d7815911b604ca0d7c3f506aa0ffc13c826b070a0d5a07ec11b01fa06bc4a7c7ff165220320d7c64309260e5401a80e316de0c6418d82bd035e253a5b7ca771a96141459489b10c52219442d878910be18bc32986550bba17945df8279163705840b9875a81fb046c3218493072a00d407180fd01f2360c18c88c908d21e7453b812b136233f428284290ca619541fa8629177e186413c816102e61d6c2f28d8a8eb7313c3758b8d0dea31a207ec0fd0ecd09e61aa83ff0a7209e459541ab80423522095c303105503f601a811b0c86124c07d80fd01fe04ac0d5461984f62dba095c9d71392190c09582e9151e043c30c85a7174209ec30785dd15051866337866909e21afc3ad83cd00e104ae4eb89c90632160c30c812b0ec323344a989df079a233a095c50502551866171821f026613742788cc482570e4c176812b0b8e157a095c6430cde19a4257812b0d7e288c29a824306da100c30c83b088d30c0c414434996160c7c2828a2f177e14dc63481730de62cba0d5c30312ad046e07e80fb006a11ec1c881ab060a1f6408d8767035700d423d83910ec206ac4758977043a2c6c17641ab8ec2))) (q (q (ReplayFast.packedGroup 6 0x2163b88b05025500d6013803f006a036404280c108ca1d2c2ad8676810b036401380a3007e00d40428ca701f607a418c80d2810b00fc0428677060a03f2042c0d90cba009c051803508ca1d2c5828d8306320232013c085121e0214013880d0a0a00d4064898f0fb205ac49340c9810a009c406894f0a0a200c403803f102200d4071880b12463164214867f0196275c0f580c9100a0e240d5872d0e62040437b815918a503261b98a5d12c1009e04282f10ffe00d401388d6810b02144758aeb010a032401f803501c626d407bcb4501ee0bc442d857910c219fc62c8429175a0e546c340c9810a2bac01a89b5010a2d14042803501b200fc06440fb85e22192064c2f110ca25c45d64085860a00fc01a80e3010a032453187f108a203ec50f839507f90326042803f035203245a341a9807e06a401f845104d605d44eb80f70a0a00d411589c9035a032c5df8c20835b272411589d7184214145268021004a040415e815906320ffc0488355158a26c4314865317dd06a6228826b01c611a42288b011b1505d61818131905e03e607c8a82810b00fc01a80850fe21fb453180fb01fb32a450f40fb886a15640cd844a810b00fc01a808481930c1c57040859a1a009e4eb80d902ea11940f5802700e206140808085026213dc231403f807e21ec06480d785e2218a064c56d060a03f43f7406b85ca20ca01fc035007e01ac43b80d701e203043f0895112f2298c0648879061e207c10e82d505da0c6419e868113be19bc2e5887e81af01ac01f887701ae03ec57541a78a0a116207dc85505f2207c32b856d006a03ec43c850516b221fc2e5893712f1035e035803f10ee035c60388830c960b6c3c6886f10e615b401a80e301f621e42828d3f0f1604b45ac83690bc6130425986c50d9e1cfc38f832500ae05040a2853908ba0e1420940d780d6200401f8877006a35e40d380d705720ba44fb844a834f01ac400803f10ee00d42b680fb10f214140d38a771361069e43788730c6218bc329865508ae0e140e28a9d0ace0adc00a83d91591046e1ec8cac80d701ac08d8aea81f7036407d411b80d600fc01a8b45136a25e207dc4650722118c225844d094e0e94292814d0201032623181b1019101ae01f806b101603ec06088d681f701ac46b803f00d6202c01a898f121d0256041853880d700fc2b6803500d603c404a8a630ada025407d856d012a1e5c182850512ee1dbc10e82d505da0c6419e8681086103ee18183050fb61dbc231821d019313dc176409581820322035c03f006a01ac06c82b9012a298c181830505ce1fac4b1844a812b025407d8990812b0b9c01a89b5128611a2035c06b14c601ac01a8303007e02544bb89c90ada00d43cb80f70a0a364c08d891483370f143f5411b8a0a15b418c833d0c3226c44ef8cfd0c5206ac3298655035e056408040958ada35b44e48915067a11941c180270722319403881ab0202025404383050fd61fcc2e583a312c6090a035c03f0ada046c2b68035132205d403580fb951e045c1838c1d07e226e2035c3070632226c1fc87b10f5e01ac07d41759aba119448a802700d5046e01a89b501930e74234403f807e028c064880102362dd442a411b9002028c08d87e1025f12fc561411b814615b44a880f9103e06fc0ba8a44819303242c280c90ada20244ad80f91309032601f80f1006a038c06488eb194e028c18382f110d61ffc0cd8d4b01a60c6415e81d3034e06b44cb811b155e219a08dc5cb048a04bc33740d395b618c457f40c98ada032418287d90ece03e446440c9807e0324071819b007e03c4051856d006a034c3b880f90255034e2b68915063211943a580f9011b2b6c3188beb056d00fe01f8881011a032c06c88bf10f1023601f808d10aa195c17c8aeb12f22204400856d006a038c08d887914e6197408b878d10de21cc5ac867906d2178c25d84b10d8a1d7c2e08a9c811b00fc2b68915006a0c6404687e1017a12fc3a9843f10f218bc56d408d8f1e15b401a806b1aba21c41cc887880d70cf419d80710356358a01fc06b0a0a10a401f80cb08b100fe0358505086a038c01f808d08021fd2046c50508a210d42b68c59127a0e1467f87d8807f01ac2b6803501a60bc443489150f5a0cf419d8071030a040401f8085011a229c0988c5d021e0b8c47a892d1309066e62c83f50a0a2efc6c9845101ee10a458d831f063a0d241a784bb09622984646875b08762512069c06b18b20e141fa8b290a0a2efc6c9845101ee10a42b6803501c60c0c06988050ff61ffc48a89d713920c640d589b113be18a408085e502b211f429c808306a9034e0718c590a0a2efc6c9830308a203dc2b68393006a2c6c18c831f01a60d3c0cd810102b214e420183af06da258405f80ad056a31a40fd86f103ae1b1a0cdc029179d034e1c28b290ada216467d882280d715b4035879706060bc441580d310c102462808ba680d7036403588eb01220cf415e836103a60e0c2b9409184b206a406c803508ca0e0c18383050fee31943f981e70202066c1818091010e0e9c3ed41e78ada036401a846507220e0c0f341a98ada036401a846507220e0c0f381010336024404381a884b303642b6803504ba09641b0c0351441097601a80d90ada11941c883a90202066c04880870e960c1447583031a6e1f6a12cc3910752) (ReplayFast.packedGroup 6 0x178463881c506de241a1cccd410fdd096e2578a4484471374111419d87320c640da82f105760c14181819d0752096c3ed43a98af20ba4418810f0d4a326c6498d26833b0e641818305063206d40ce87db05e20aec0e1c2d50edd06761cc8319036a0bc415d819d0af21e020cec1b503860bc415d83990632009c1b583a900e615e40ce457796a6291415b84af097618c4527866f05ce28a42d383ed8426176c2cd419d9036275c0ce83ed058e2faa1f6c2e9021e02e452284af0cde34b469383ed0aed0ea617882bb06320c7418f83a90af333041f58a8f05d2043c66243a985e20aec05c882510361b541738213075207142bc43a996a6291415b84af09762c3c318866f18e2169c2cd4399836a070c182830307321f6c68d87dd0fe62c7c16387d8873306d40e183a905e20aec1cc8d1b01721b746a682c710991bd61bb84448dbb291415b84af136619bc27e87268753070c013871b075205c4361c27f06a90ea605c8b81075119d625d84070a750ea605c8b5307ee05c433a84bb075214243614675887e1114317867b0cfa17842ed837715f10e66181839906062c7c2bc881a875331541d44579858e1fea1fdc50918e10a0e5a9891283f3326c33583fb0cd1070e0da802705e20aec18287b706061b720dac1c3183a070c0138993060e23a40b880b901de0c1c44b87af11821bd45a98a1d03f20c7c18e81b50976071433a41b5801e02e44d284450a762dcc1cd807d036a241a0fcc30701722d4c0b880ef11821ebc44b83031a7207e43d680b916a605c44d285790c5e0a0a37ac0b916a605c40778a1d156a0adc25d86310ed62a74018802f149e2cbc3ad46c382e22d5c1aa40cd807a033436140658c660aa415580650d8e1b6401e4283850619ea0e1c1c311960c0c4168bd5004e1f341788863017202a455a89a5145e1114317842b002e2124181882d060a1fbc3d187a1111e22cc01387cd13b601cc0de89190eae2cbc33e8b7b0a1d1b763b887ba8387009c1b5871b060a070c36e87b70fd605c404886f50f5b12ec33a46f58fd6230c06580b902e2294c3f38579156a269429d8537145e1114007862f00fa0e6c27e87970fca241c4e88cf30ced1b760e18303004e0dac38d86dd095e1bd420288288deb12c425d86f50ceb05c45ca80b91186294c3b5856b056e06f4403831f16e61eb464686750c69201e05c82b7037a15ac0b88b951186294c4db87ad0c5e33745b947ad80ca00f436c86350ca61d223b5c63305520aac0328a0b06f21b1c36c86f1007a015c3b0cb7919191bd62578303004e10143dd46dd804e15e40e182f10ec21efc42f817114a6230c05c80a9156a28bc29d800f00fa111406a839b0dea1b7401e4761804e15e43b587bd0ec221123b5c1c30606275c3b5880b105227244a982950096101427884dd178e250c2e382428ed715e418180270ed61d8401387718cba350a3b5c7bb0ec305c452988c3156a26943afc00f0e7f06f45b941c386060c14013836b0e36070c3db87eb0fce1f6c0b88a5300622f5439f475b8cf6165c514473f82e215e40548ab513ca36020e1c71103851c7e32a85010cf90dae1b583671116282c3e141bf87ae06fa388c4af1771070e17880270e2215e43df81c316891c6e00d879911861dd2388c02706061c442bc865d160a1ddc3b981c3956a230c4d281c3036a2dca388c7bb10522ad40e181b5118626942bc8b728def1acc41b46ed920220da359c2d50ed507862518634839f073c0f08210889b172422646818da61bb233fc6bf127d1866425884d108e317441f447d95a22d6c56f402788fa009c56e45798a122b3a141c3550a76093c141456b817e304a27fc0ad17f113e656987f487ef0fe41fb862889ef0d9c2b34493839e1dea23ec02708fa206c41d865d060a1f741788839160a1dea23ec027060620ea226c5c3079510ee27c881e82270b9c08982ec88130f942e94357959a179c1ab876d08121b521b4c30d06d21fd2218c30b1385100641a82f710390ff668d866b0cd2207c5e284dd061e1f821f9c88307830c4c0f5c1eb0fc10ea66388c4f0cf50e9e0568af28227054408943a58cd62f3433484dd0b862f1a1d1c831073b0fac4ae439990621a94335866909ba170c4f0410997c62a5a03bc4bf017a097421f86fb0da210b40b481090a7601dc09041eb83d62baa141c08300ba0fcc388828280d701ac4344369861620cc17b86b286c31014419434986060ae6559881a835b0bc418181ad107109ae26c88e084bb02f4522843f085a279212cc7ff048b2f643fd41eb96b62b420f3c827071106fe1ed856a835f19a42e78c34812b01fc04a41ad97c6206a0d5cbe9007506a618d883882eb1b6401d4027804e22140b5c303060a04ae3fc883705e224044364027858a009a07ec6690b9e171c33584d9079503de66c8458804f0b2401340f3860a1fca069c3031179009e01380c990f60c143f782f110c63634181887a811b136460040858cde2a3c16a84eb146900fe0a28458804f009c01f8d60804f009c01f8d10804f009c01f8cce804f009c5758305006b35ec0794027810a00d4013803f01c603dc06083051b090216013803f010a030433b8305018227b2042c035004e028c01f80e3010a269c0468796810b05d445c865d010a028c071808d885210fc0e28b0117d235dc62f834f0401)) (q (ReplayFast.packedGroup 6 0x18dc36183f70e8a14ac37f865d10e507a62d281b10abd05d60a781e912d20af2084c08f02ea0d240ba830502121f72252c2e513090d26178883882ef10ac25241759a8e0b140bb830506920bc44e0878902e92376417855b12ad18ae214862a91af02fc69a47ab8b0e1eaa083cb0b020d18ae3158d1e80cb0064032425d952609722bbc64b0aed1d76355875c846f07c411b43a5927e0e92464c3e918651eae23d87aa918b0d3457548c18b962db21f3c3e706fd05de18286ff06921974453817702ea1f64582876682eb071427b817482ef0d2418288a706061fec410817584f60d541fb87450a56071463c8a61136e230415b856b015a05dc0a086550ace2d7c1b98174918318c4155814117d205da45cc5b308c122ae10f811286930c6418d88ab069220e2455c8ab11720c6c16287be917322ac18c8303058a22e245fc4e90cdd22e668e87ba915f0a5450248ab860a0c6c37f874511561f7c274831b17721ffa455c30506321bfc18188ab0e8a0c641818bb909d2139426a87db151e3332455c7fb05aa1d9a453c019003a1df413d81fe9137008c06d807090e715dc33e8b7b10e5223605c835101d1222e5bd896705e51b0e0b686c28dff0c1c37f45778ca619542bb48738cf619f42f08b888dff0c143fb82f101a7034c43541778dfe05dc0ea89190e0115de317857690bf034c3fb485d968603b21edc3db10c91bfe00c86fe8de309143ff43e1898e1bc21dcc7450b720ee418382c710a10ee63a283b90d4e1d741dc874510ba0aec35383e090bb1a9c4cd866b0cd22f3426a8d57104f174c2d081128a1f1a9c3ae43e185ea0f8455187e70cd6143c33447e789ca173c33647a38b9e2c823aec6690cd62f342e184d5079516e63538305060628fa287c5c70917135466643b98e8a0ee4287848b060e205c21a8c848a1f0c1c16488508917122c60685b887b704c43f843b987720c1c40b88f7060620d413d87b10e8a10d41a68c7f11520bc415d8a6314c200a41ed850f10a105760ae8bdc8a1f107c4ed43db90ba354a1cec39d0fe50ee63a2852b069a0c1c40b87af112e23043d888f711e209ec2ee885105920bc43ea82bb1322298c3d187e713b601cc2b881d917ae09ec1dc85dd0daa1d7428783db0c1d143e05c85dd145e143c31447e78bba2c0c329865513b61d24039857103b22e7437347a385e20aec54489908ed709d462047618d5619ac33484d513c51d6e0d98a708e8b19c41a6843500091c6e1d187f2816f02dc38d471387d61dda388c30b0fa91bee2d686628de316ec331459b85ee21a22bbcbab149510ee13a8354848b09143ec40d5815203520dac22f0ac900160da800507e5105605c8b53015233e2083c6d515f21d146984005820e001401381b510f621dc3e080b90f1a21bc439841510aa195c1908323037a073415786c70de21b9c0b780ef0ec203a220ac1b5020e001418c81c908750fee3f3880086af173c59d421384a615c2083c005063206d443b810706ae200443f802710f61f0405c878f0f1a21bc4398ab5097e12ec25887e1056e18c431982a71076282c42a87a305ce0ba44eb8213021e0a3c1bc8373178a293c4388a290b1a16542d78b3b0b3610542eb862086af06d4013887b10ee1f041fd83570fc10fee05c835f897e29121abc117004e06d443d88770f8202e43c6886f10e62ad425d84b1056e32fc54e82a90ace2fa448c87a30b5e28a2083c1b510ee009c43d810706ae12fc3f087c101720d7c40083fb0ed50d7e0da8877000a009c3e080b90ed6009c3e0887b18060de418c80b90f1a21bc439857686af12bc30186bf154a19b2083c1b5004e21dc55a87c0800b06d443d8877004e1d6c1ab8005097e1f0405c8b5310fe06cc3c6886f05621c44400810710aa195c17c8b6b0cfa207c4ac852f0b9609040778213001e06f4157835f05c1041e43d84bf0fc206cc3c781c9103e172c234883a800b009c3e0887b017221fc0d9878d10de10fc22280a9056218bc00b867d0a120714400841302ce1f84002885505f2207c4ac85cb0482084c0de82e112321bec0834413888a14ec077807d17360e6c209803d0dbe1d12002c2db002e00121abc357036a1d6c221c1c5100d0fee32e87e6800b19743c6886f022e06f40e4800486df1c4c18b4357836a21ec43b80270f821d6c1ab84bb095e02e45a986030d7e197433685a7176e20041b78855162e2c4c43c887d07f6079441d436f856221ec25f84bb004e1f0405c8b5310de21cc16d81c9062e158c38a84370d9e194c31a435781722d4c3c6886f10e610fc517862f10f219f433d8b0309fa14242f085db10fa0d5c29d816f08860dbc43880eb019627421fec3fd10fd201e3d688008fcf022c4a843fb8f1a21bc32b8b130cfa19ec1fd887d0a5e175c66380ef006621c23d6c2c710751e8e153865d0f1a21bc18b87130ee30de452743fb8cf60fec33e475b836a21dc01387c10eb621ea3b5c9d910a91bd625d86f48eb702e43c6886f156a0adc318863305520aac4d989b1141614242978a5301d200443654433949e10ca234c9db053a24a20dac46914c606d456882f11ab60aea38dc02f01dd11a60ce89a7033a2d14234819d1afd11a60ce8468820f10ac21681068dbb171c10f8240833b06d40ce8303105a0c14178839905750dbe00780b9087e1114317842b0cf6) (ReplayFast.packedGroup 6 0x193c25b8176877301ec529431d8082025a09bc10f026e04cc0258986806b0c1404586370e8a02dc1a68035118a25e412dc99709d20bc443386ab12e900d612d808b0c6e1d1429580b7086a038c01a865d01720c0c1b58b37063a0ee445d87f3106215dc27484011742043c4c583f6880322fc3f943b98d560ee44cd87da87731aac2e582970cda0ee42578ac687ef126c071843506d602e45e48a0b134a2e341bc84cf18f61d3a12dc08b0c6e1d1405b834d04b623144bc84e905e22edc576886684b707c404586370e8a14ac05b843501c600d432e80b906060dac59b8bb704b61aac6a68be91806291415b856506ee293c3a78763099e0eec2e0425b950e19b44c0825a86d310c4200436187d6206a1a4c165063f0c143f5834d060620a46bf8b44863b204c35587fb063e1f620cdc645179505960b286ff02120c741b4830507ee0c0c1b0841d03361f641a487da87ef1aac62243b98fce1b743368a8709150da6355834d06060c145808361033625e43ed85cb0fce19b426a88ab19990d8635587e5063e208a18ec0b706370bc4182830305a71c6c43341658dfe042405b8164844f22f43fb419b8d5626620b2c75d0fa1042604586370ce20d3401387450f91022e0b28109086a19740458671069a0c142c5819b06060d820cdc08b060a1fd40cd883305ca16120cdc16501161d8465788f482eb030c6254109811604220b2c08b11f60da4045c19b02ca05d423c8227058e0c6c1dc865d1a12022c426417583360b4c18d8175081205d43c3831b0cba0594045c9ad05e2022c434431b82ea3512169c67109f605d61638165844e05d40cd885f094a12140b2819b063a038c2c28d0905a613bc2be866f0012167c1f585d285a70b4c2af81b10186312c08942d3879216940894175863a038c1a682d302ea27043bf8303060a22320bac19b10be089c1dc855d02ea149c27c83f70f8d05d618e84f901c60c6418d886902ea0ba227cc3f70336217c11383b909f2143c3bf8813195e1fec18287d9149a2702287c50f0a4e1576178830310d20e7641883050739149e58f831c8a1f2a742d38305126e1fba27cc31d01c60c6418d886905d2053c48a44a58d4a2b92113c22707ef217c29586a7184e0fdc1828c570cd5102642683b98d4a26721d4c8e71089089e338834d12010426047885f0ce20d3446881090009066e2c2819b060a12920cdc31d01c6066c113894f044e066c42f831d075210d41dc86a5058e0e944d643b987720b1c41f884d0ab621d4496879a87730b1c30c43a9844e249c42f42278c92066e293885f063a038c338834d0336089c047800508de13e4293885f0336089c338834d011e0014237830508121f62113c6a708ea023c1dc82271015066e293885f063a038c338834d0752143c0cd846f09f32a7c169839109f1066e1d4885f0d4a346c33586690b860fdc1d288290612066a287c85f0a1e0ea618e85270752217c2bc80e30ce20d34393846f0aba10242ba89428e4f1e5405b827b163a232a2bcc5b910bd149e1d4885f063a16142bc85270d4a19a433585c3060a0f12293c579124e149c49f894112ce03ca293c579124e149c40288a5163e2282293c67112ce250c181884d09de275c418866f0a4e1c9a4b3c967101a24b4407496784f634aa2bac27b16460d5227dc4fb077221121d4c85f063a0c6c43480e30aea0ea4324894f88de0b1c06e8ac10721192604783b9058e21122bac0e30ce20d341d48575011e0ee444e846f0aba1a9420489408aeb038c1d48671069a15e4237855d0d4a10241a783050fb2260451244099a1213bc5de80090cde1024223455d88de157432482d309f215d41c849438d4a03ca2aec6a7044d10262ae84088af319c41a6808f0b7200121d4c31901c6023c1dc83a9113a20fc18285790fc90ea60718671011e0c0c1a685b9000a250c4a783a8928719c41a6808f0b720014182879712861f6c2828d1b1afa1fca4a7c5791092211c496c5051af915e62bc892c9287249c3f74941860a1f92496c4ef05d219bc173814f1a5a0a8c15e49278d4e1204113492387ce113a48bc1d703f92406047800491cf02dc426408b8116002242fc30705e20c1442f886891c31734313488d8ff629343ec471387ce112227cc46f1885123e24e842f08ad0d262c6897a863b16141a4831d0cba0c0c18284f910650d2618e8988837306e4489431f8b962a1a18ec3071a8e0c7c1a6808f0ce2009c18e83050b721fdc0608940863f351c04783b9069a19c401383070b72234a18ec48f011e009a15cc7130f7d06a617b87de803f007c00e8572833b1c1c3b64109816e1d8447a40b7821202dc05c819d060a0d220cec2b90b0902de15c86ff0cba04243388435069a0c6418f831d063606a442b878910b6023c05c819d060a2234295834f06a2032c52985771202219405b890f138102de15c831b063e0d4408480b910b61e2442b8ba3038a02dc5998d808573042418288e1057202e41a442b991c218dc0848745060a1bfc071843506320c7c18e80b906d62cdc4738303069e0d440748a5301960ae4295865d121e245c16a8b9f0aee24045414917904a20bc2bb8900921f079415e49018bba2d64308807d1711239e47081090c86038c5be48e1811e0c141dc84a5894a1fd2439c64305b10fde04783b88693042459b8b810212))))) (q (q (q (q (ReplayFast.packedGroup 6 0xae615c87b684432ba410d82208813022c46a802b0fad0ffe1398ad687af19e4314824d189d0f3641484ef022e05c432e8637104a2084178881d0cde109424d810f127613f429b83ff09a21d443678653131619f21d8c08b10661aa440f42e5890e112a13ac13f1861096e61e844e84070f5c2b1416b8362122c17740cd819a05ac101825b0d2603f212dc02b0d2606bc4d34203869a2bac1a68a631ab603320b5c0cd0b0a0b9440440f38b9e2fca06bc1e515c503364bb802b132226143498303127e20a201ac1cd193d00ae015803502d501b664d866b079a19a2015c0f311d603cc27a802b02e2035c4cb869709d21f9c12d8d130cda169c178835302b2349428a8afd0aa500ae07984f5040626a4178802a80bb147c645402b932e218c015835504de19d405c8a530d8603a442d88570f122b14115803500da326433785a71492159402e800f037a0332101c2f109ea03cc12d899710c6219c05c869512ea03a42578ab5134a2fd43af8a5280db2e542ca85c7111601b2079c4f504ea0cfc17480f304061024591420381e605c429f40f389ea09d419f82e90056080c4bb89c9151e0ec40798ac508120c143f787d91186032c48785fd033d102634b84a487630cfc17486950949080e13a833f09ea0ec4321834d01c634bc10189c90926032c2c7420380560ec413a844101c60d3432184f5040610ec19f89bd105a230c065840884070cfc174814f0405110613a833f1a5e13d42908425067e34bc220866f092213c454783ca8a4308ac2904275935a13d413a81710a4d14fe6c789a909e9149e4d4884880bb2d4c5d286e50dce017436b8b5f142e003c01e45218922239434a84dd0cd20c0c212427597c613d4290802b06aa09d440d4521909a239434a8d0e83530c340d444f5918a0c1c1a68ad1185635120dac22d03691256497807088a30d04173825f0d2110965d089e10b8620c21fbc0e305b10ec642f8435168230ec349866b060a0bc42dc8869076213d44e383b3867e1f721d8c3030d2619a43358c3b09ba08146ab881a87471a544af435192e6158a199c42507950c9e03889bf120509860598cd2842f10845044205867e13ea0b6c2a7107105162cf83ca80fb15c42cc81a480cb21943d389db105d00ae015803506320c0c17888370d6621b2015c02b063214fc03e402b86a202e4015808f08520514130803500fa0c6421a834d01c60d3c18282f114a603a41b58a2f12c200a406584af06da004410b816d132e216c1048867040a1a5c0328862840b2c34336416d88a210d4071816d112a08141c981d304061fc450b85710fca175c1d883b30d221a2c2a18494842f02e40478961002228bc25780e3086a0dac1788303069e10a40a28261006a01f4420881b04122134335869710920196193805904ae1c5c03289730c1d082634a8974840b0af410482d8840727e416c889503c6275c697849307ee1a4434586970a4500ae1a8802b06060bc43cb882b0b062182015c03500fa02e418c8435069a038c2bc834f060a0c0c1788ba501aa294c074836b16a62e5406585270056265c41c88670aba103c4fa82570c1e169c15e82d90406081412085a5140500ae18c852701d2032c06a80e300561f743f987db02da225448a8905151e27242fe87f1040608143488d670666148466685a700e2013c123402b8632149c10b80e3063203a406582e705d2042c015824904a6102410f849318f20e8a249c2e7043e0ba4085816d112a24544828203040a01c4651892887472c843c387fd0b9e01c424988ae80570c645ca80d513ea2bdc01583a28a4f180c34a868d0d1613f428e85ef0a6e27844be43a38746149c483840f0ab9162e32c86348af30c6403e89bd1b21149e61680330a4d01f603e8319069a2b9a2bac40f0a75157630889af0a710c9e1a889f5064e103c4e587210a7616a4587453f8d2613ea293ca7f0a21143e2e48d0489f71a2c33589c7179a19a42ce83ca89f333041e544cf8b46097c2fe4479885610fa220c6951936239434589c715710d2e3fb84e711d1085e28e834a80bb017438486eb0eb21b4436d80ef16a611042888217185a000c01e44418dd61d645a980ef1702144429c8c2d120e0044220862f0bbd0da6607883484ff106c14e88e084c311443ce416d921e0b620a2c149007d035609f8bb080fb11e403e803505ee21b203ec2f709f2133c32184790cba0c6401a834d0f12216c06a886302e212f429d86b109fa052434686910d82175c2f888650c7215c40e98253057a27d4065807d01d9035627c8319120a11e432e814501aa092412b824d061a0da43ef816d1902219a0b6c69f09f61a2c39a804b053a17bc49085cd1a4905162678479063205140a48bbf10c226ec28b869f0d22219c2eb834f1901035623c885b0f1213e418c8035120a133c07189f5064e01cc0b6871d0de613ec433827f01aa2184130850f19061a42287c43509fa151c29f851b177e08dc03880cb0ffe078c15e42618d1a13f428d8bbf00e2032c13040d588a2145c34885d70c22183c03e866101aa03b227dc69f0d1a1a2c28d8c8889f30bdc23c8838899f11e42cd431d851e0c72252c68d091712ac4a344798632100418c82e7061606c44ab44318bae1b220e1c1c30fb5067e364819f128d102640d8d8312ad100616a8a8b0ef50fde2d182a282ef) (ReplayFast.packedGroup 6 0x1447186af000a19444714047866a32c2002c0050f9e1acc6734005800a12bc03188ed116e22443d283db01f6233455a82b1008e1fc426e84f1079616541414047800a12bc03280c307b603ec4668ab501f2111400b81b30cca018c47687a5061e059c32284c3105e103c0b481030242011c02482470dc60a4c12e881082d3001406182fb0d4a219207dc065000a030c1ed869911e603e4257806311da13bc3f88167145603a429b89391146032c27e88d908da118a032c0650cd20f6a061c87d01f62d1a032c00507d205a41e5806510fa2d1c01584d91199019600283e902d20f2c06188ef069a01944788313047a1fc426d88cc80cb00141f481690796129c257806311da22dc07c84dd09b21fc4466830f05f6059c3228ab514a620bc4328a2b01d2103c007806517ea07144f741698b4e00142578169093223c42e38a7b105d05a643e8b470606171c417413185b204a416b40c3800a04c43f8816909de030c4784169919a00ac4584131860a22c207cc0b1017203e207dc02b060a03e646684ef0fe1019603180050cd22f342e38b250796263426c88f302622332002c0fb0fe2030c4788005119a019407c825a826f13e42e3893681f303ec63187f0800b018c47688b900c623b40b488f101f208a413b81bd039a2d4c45b88910f4a00142b184ff17fd001607d87f111e210d4047852b0ce200140d981c9105e071440882931462018c03288ed116e22443d387a50ac219bc2e383cb026e219419982cb0f9d0cce047865716ca2dac157815b160e05bc1dc427780c623b45a9856706ee0e8a114c06311da05a447882b5162905a62d88a6502d103e64798afb10fa0c0c07d87f1105e03e431f4169897a152207dc31311e203ec466830510fa04c457d88f282b71b441998944826302f425f808f00c623b450d88a3145e236445c8b53149622dc44887a502621f3c23d849502b605a413b8c710a62184433d860d049a08a224ac53709fa1ccc4254131817a12fc047843f0c66292c1d38167156a0a0c01a8b4f0bb6329433d40fb80ca0c4c47889d50aca19bc0e48741105d031661e89fc80cb04c405180c5102201943f880f916ea2192032c0c51022019446680a3025d031603280fb0fe20314182849481f7019409880c701f61256165887c874722dc44887a516aa159c514837916650cce01a8b5484ef31c433c83d7149614cc30841f9806a28a20dcc4bf0c9104c603288cd014620bc09881f9062223c434c88f313aa1e9444888b700c623b40dc86b30f9d06e60478b53037209dc19984950bc231c458384bb07451256306860f0a5a0e8e1168a4486672e3c148427780b209da148cc7107ae183a0dcc08f16a6057c2848bb30cea03bc5e8867d1366194c15b8c11037104c6098882e83f307e44174131862204c213bc277160d04c633588f081870bf4098886480cb019443282a701460adc30c82f11a7a21f2032c0c3105e0194061882f060621f4337884b0b4e0afc55e881083f30c0c43e412986520b9a061ca8301f2030c3f88063062623c416a81290b71018e1d1887d00c61ab41ed406380c621940fc82fb0fe107e614881f911e10a4603189d280cb0c4447840638d6201941d1887d0522249441786731022018c45181c514e22334188893f11e10a461d1887d02530ca442540658f4e0e8c43e86b10ce6204403188a315d205f458088cd127e23c40948311105e088410d810f024617ec1e54063874621f424a8129074621f43d386730d621af4031832d092a0a4403285890665019635882db0ce60e8c43e82d714ea0f2c28788f10622019224ac3a310fa1e9c33986b10d7a1254031c7a700c60a940c5842106ca1e7c19482d70b12180235ec3a30d6621f224ac32d09291ac635887f08d670b0442546b1874621f418988f10cd62f3433485c3079612a4352c9fb109519ce339884a8cef13642124131862204c2199cd2f05ce04a412f83328ce70e8c15f887c8cb32ba4110821b0246090a219c08f0865186e350829b0c350e8e295834d011e2d1c18283030fe220bc2e58937119a1d141d1464f8d2a199a326c64f0966198a30dc36515d217d430f86230d1e13f4201861b153614e224cc5a70cc627c4326849911e519463f3866b0cd213546ab43a3874623ca326c6510c96219419788f28c93056c29b4645897e28ea0b2c02b02c9114e2d384528c7f2194178887c81f703e407d4619838a20421edc8f106220c4c17e83da8bbf088409a45b991da21f433785b91146121c43e85df18962ebc4e645df8bbe21f22dcc5a708162aac41785cf0b72177e06086768b730e54681459b95760ff2118c2c91075079e22c8457019e079a117c22f046228922c7c16f006214ec04182008b0b2ad42c1c6610ac90d4624f8634850702e455a81cd037a0d441bb83a7050515e61fe8880894b12ac51b4279811e09e2242c78f060e1ec2237c357103d03de31f80f6888714ac33884f5090a11bc43883fd10f2317443e86030d7a110c2b285a719d619ba1fec4a507f911d6353869309e911be237847509e9150e2f88cf68a7f30bc57543578b8e0d5a08dc11b0acd149e61787e08a4319cc31a43fd87fa2bac5318b5b094a0ff456844f592022212252c4a510fe33943528bc316b6298a252c87f0d4a2b42249c64d0df51246394874288831084312443b8f76)) (q (ReplayFast.packedGroup 6 0x315a013c6ad004d14ae29586ba8aa314ac35f41998a560662292c52b0a49148e295852280631554018454f8a9e00c22a6c5530061152e2a880308a8f153401845458aae00c20c9c1930061065e0cb803082ff05fc0184181830200c20c1c1830061144e289803089af135c01844d589aa00c2269c4d3006106560ca803088d711ac01845418a9600c223bc477006111ce2398030891b1234018453f8a8200c220cc4190061108e21180308a7b1514018441f883e00c220ec41d0061146e29e80308a33146401845178a8e00c228ac51b006113d628a803089d3145c0184417882e00c226fc4df0061139e273803089cb139401844e38d3e00c2270c4e3006106260c48030831b0634018449189d200c2241c6b700611206241803088ff1384018447d8d5600c2221c6970061104635a803088131a8c0184405890200c20c7c18f00610fee353803087f31abc01843f588fe00c21e6c55919c215b2013c6950d56009a140c037073d044e04783f507f215ba084c93719822a42013c1090226022c47e8027060e0c0c1788305184a33a20bac8370cd22f3433585c70501009e08481130116023c0138409060a1fe449f8a268227044c084888107fa05d45318abb0a7d05d608488071101044e32e810911020ff408982f9061e21a43f0859b07f5044e01888850212220427a811309de24fc49b84430b4e32ea089c81f09ea04244408885011e009c018897902260d5c26c866b088605d2089c4f50cde1364089410984ee042444184f5079a13bc26c87e112f20c3c40f81139256044a1e6c1090c8609dc44184050cde33b440f439981aa3372084c109141a0424321890114c625dc181830512f2101426c896302250426181827702120bc414ac8bd10d50426084802b0c860a5446a84ef0606101441b4295920213bc3218303080a00c408489010056190c1e686030cfd042613b808f004e190c3ea87d702120c143db84ef080a19bc67687ba84ef0c1c0aec15d0cba11f20aec65d14c501fe03f870f02ba0a12018c27700620bf4431831307310a1e14a828700e1085e5528216879f0f3c1bd84910821156e0e08a2484ef00c4188882c84d7156c2af8233021616220bcc59f0cd1032613b8136806303244168d91006223a443d85ed195e2e1206ec38d01b9032647480311b2221ec06485f7101d03265db80c9126e1fbc17d8863043e04a442440c984d619ba018c0c90bee203c0bc88cb017200c447485fb0bfb2edc2fc45fb8bee071440745f992fa29122fbc849069a17da0bcc7cd02f20b2c4074179806224c447440319196364443d85f900620a9c42481c5056e02e416087cc8063364443d80310f9a0b0442440319196364443d88e910c625342fc8b85109221ec19480b9011e1e8444785fb03a60af406580e901d600c40fa802f156a0adc527811d0c621c040a081788bf702e42fd81c5011e07ec15b802503fa09b431882a9055600bc54280d5028e19f22fdc1c5017203ac01880e9011e1e844598ab503f60adc08e826d0c6205045b845f99b22203c42485f7857e21ea2f9c1e913f117c619f84848bdb24fc18787ee8bbf257417e85df10cd08b60fe822d03fd0d6e433835b12ba177c47b45eb843a0fac08945df86260c443f983eb10610d6e433887f0b3e177c335895d03620d6c17345df89d613645e04007800e290a2dcc0070cb11646003861a8b13001c2ef4221800e08822c3c0070e450c9e0038326863b001c18e4469800e11a22c0c0071499125600384948aff001c6a7457b800e325a146c007051915b60038ae8851f001c147455f800e28f22adc00713e5022600380888663001c1984345800e0d122acc0070f3d0a2e003828a8a87001c4f34533800e276a196c007065901c6003807086c320e41b087dc8037006c365450f9076049609287dc899f14240a08536897702c46144009800e00220f4c56d03d112de2b684ce800b150c00240d781ae001224cc90f0009073e0e78004892b27ac00244858ada2452233c9e900090f963d5800483a315b40e843db88ce00121dcccc700090e8e4b88004871b0e3400243938be600121c8c5f900090cce2fb800485db17b400242838ab600120f2c1e5000909de2c0800484bb161c00242298ada16420cec57f000905a62b685fc826f15ec00240fb8be2001207cc56d0abd030e2ac800480f715b41c940698ada0e42033c3e507d2111a031c36505260b5a02fc4b708f100960fd807b03f9005e2b280170ac5008e05a8c1280431a8434640078042018c153805f0f0e001c17d876f000e008c3b982bf05821dfc5968776804724fc012802316a1018e003895100420b6c653405f80420bf43d840218f0e01a4033805f1266008c0128007057a0ca44a88021060a1dba010c0c30f62017c0348067000e008c01282bd0652254401087770056254c277866f0b4e22543da808b0c860c64031879b080a05c43c18355045a1592031c0c30f62017c0348067000e008c01282bd0652254401087770056254c277866f127e0c0c4ab8137021e24ec17685470472088a010c023004a22543da8007057a0ca44a8808b0c6e0084013806309060c143b78189133d030e0118025057a0ca432e848480c7001c0b28772800b0f6c00288e3199221f4357866b000a238c664887d09d21fc4187806280cb06742f54063905e) (ReplayFast.packedGroup 6 0x26c4415439b804e0d6e17d83b0820f03c415f87fb10520e6c08388351062009c33b8cb4820f0b241fb80f5106e192c1cd883101e2023c41488210f021fec5f585bb0b5a0c4c17e87db103a29d41ad8425104610c4330838d10561e2c04a8bf1099e041a1c6c46d071910962d685bb0c9603c4047834d10421e042128661099e0b043dd8037144a163c0fe824b15f21b2c535442581e2120c37782c104d228943dd435b87360fdc5f587fb06261f6c1ad842510450d6e07885ad0b7620a441880f5106e192c04788210f020e54330843106b60b043dd858f099e041c2f286b48863120c0c784e10e910d6e325878b0a0a133c2f2835a884b03c4410878105821eec01b8a2503fa074c0eb81d9057a032c50080ed016a029c48c807e87ef0fdc078439b81e20e6c41a85b107ef0afc63a43cf81061afa1e6c64b011e0bf4304439b90520b245f58cc30fb60bec40e8b1505ce13ac26c85a51a4d03d616480f1066a0e6c07a883487371a6427d40f581ea20c45f58cde85930afc07840f581ea20a2151c6a1196503d607880f5106a2a9c1e6876881eb180c36240f18546207c16483f7177631e40e982f1103a264453083cf0f7625dc4eb839b10520d2441b889513f21d5406580d901e203d44158bbf09fa1b2422885a300e2210c693439b926e13bc2d38c9d0c260db41cd8cd510450fde40f883107ee0f3c40f82f1103a10d418283490fb620dc4188ad10eaa009c2128cf70cda17bc02243f795a225dc1d2c02707490f3e1648643054607c41fb42a385462b421a7c1d30ae20792151c77f0f76207c15188230c3220a43b98977022e24dc49f85a7004e20c41a7883711ba17746338563072e18321a7c55302e230b420584fd08621832151c77f0c3220a43b9881f0f0e20d44bb893713ae0d3c41b833f0eaa27e46968d27054615f406f8894869f1e1c41a877f0c3220a43b9881f0f760b244bb893f004e20c43fd8937072a169c1a786c30c8619c42a888dd0bba158c00b83cf0c190d3e2d389d706320d3c6978d2d05ce183c69382a30afa037c24c88950bba20da3c3c307103d1e0e1c385738ade15cc12a81da8eff0b143fd4773932e207a362c69511ca19de33b86688a4b20a41a682c9047a20d425785250fb6137427884911a4e1dcc16087ba8123140432a8091025a07bc26786c48ee70e9c2ca88210f0202e455a8b530dea044a292c829095e02f415f8beb14890e361c683a308be0554292476999ea2072164c833167e0b244c843b1927e1f6a164c65d07621da440f808b0592038c30c8829127e20cc41b89c5187619a426c8d270b86209c5514769967a20ca164c81b10660b243dd442189b2111a1d8c833106a0ec46744061884201823b0c2fd11f5033606682bf1029033644087610fa6022c06688fc876b16341da4763888619aa3b0c2c510291d7e383869e876b010c24683b48ebb0cf4038445b885e116a3acc48311e91d5e23f866e832712042708bfc8303064c0c080708eab0cfc6974751805610d41a4439d85e20e74433474d892219aa3a4c3f5083a15123a2c2fd0fa91d0e38c869e8e830fe4335461d883a187239ec7f3106209ac43345218a420e243c5872d0ca61a8a1adc49313e207bc2d885bb020d0a161ad866e845b1cdc5f541ef845a14da04ac505012a07ba116c0810a6904de2eb813683ff07fc1168284812b141404a4737804e257a03cc0e900f203aa39ac65d05fa0c4c57789ab10d91cce1bb86d0838f071c57a406d804e01b2394c4dd0f651c9e0138550876f163420e83b68e4716fc2d78722817710f4222842b085a02ec21c872383761b42016c27d005a080238ec4fd0806151a38dc18d00e11c5e60582008e1f0a5c504470b88e6151a384c4d50cd51c0614586228307060c0cb80708df71344353874c8aa7110c2a943b5883a0ed2377c18f06c91bae18988d28c0317342e28bc68aaf13a43464041808208420d7c829035e1faa2a9c5530cd50e0620e819d08e60e342ab86010a8a0f8c1c045578906065c0c185568bf70e3464a819d0bf51b9e1bd87290cb111d6554803c87ab171c3d1404989be134c590400b80160f54024407980f21aca0fcc4750cd1044e08981f880ff044c03f415b8226056a372c11316c10f5e08983d68dc7044c59546d582262e2a368c113122515de0898576882b044c20a46cf8226313a365c11312391b1608989a280ef044c03b462b822618aa360c11312e51afe089890a8d7b044c58746bb8226314235bc11312351ad608986ee8d67044c5b846b182262512357c1130e6d133608984cc8d57044c5af42f382260bca1dec11307791a9e08986c48d4b044c36746a382261d2234fc1130e791a5e08986d48cff044c375467382261b9a332c1130dc919660898a288ca3044c36846498226241a322cd3311a1105e20b85448c7f0fe42cd44758d5211d230dc0b7167118663dd802b103d176608987570eaa1cbc2ec87488c030e3423983ac8bf710741fa8513071a030c3b445f789a60f2a2f6c38d1929024e2a580930a8d15b6272856c8b37139433645879926161a089c113092916261fc85588b0f19ac5e6856d89aa0f2a2acc47f0cd5155e0388543072618922aac48d032a1512148c70b0521001e1a6800689130d342c3419f867e067a1dfc01d09110c7632083be80c3018418e455388fe))) (q (q (ReplayFast.packedGroup 6 0x24840784243848603c2028c05101e10d5e2e780f0848309040784247848e03c21a2c5c501e10c9e2e680f085b3172c0784297852e03c214cc29901e10a8e18d82a310fd0ae623b854a82d30de4368414b84ca05a2014c02914a5003e05c814b097a294c007841285470afc426428f891203c2139c31b10fd08fe18088688437086c07841b9847e03c208cc83b058a200204dc42b0a02195431b86790bc22ddc267876916a616940f785370ca21be400a8119013624645cb810482ab194c39c40bb8cd219ac26a8356810b36543f6405986e602ec2b14047801a1f4c16187c1001a1f4c02386930d521f5c027c2f50f81011e3f482f5040a1f5a006c04f0f820afc578804f0f8205543e887b9001a27ec02c87d70d3225ac02385d7184612ac1e5807701e2173c334407784e6310202cc1550fa21ee42ba800d009e02140aa87d10f921ee45f481790f721f0c3ba8b0104561f044fd810316ee1aac16d8b550cba06e4145805900e601dc29987b685171b6401d8d6b0ce506e62848b8f03721d0a006c7bf010a1f240aa87d1076205e45aa804f0f8219743ba82a705f60adc2b587b7015a10e45a4843d06ee0a2c3eb869912d619a42ce804500190a2e21e865701221aba0aac04f02aa2bc43e082178d5a30da042c08501e205543dc804f0f822c9c33486ad15761f42042c04f0f82085c2d3828b0f7e0ca4042428b85f624dc3db421782aa2bc42b24155809e0afc3e0404f85e21efc02787d1195e03c417a8d5f0fad013e17a87d705e21efc34a82f50fae0cfc34585d70d1a00141a683b10c86013c3e2857103a622540aa82d9051e0c9c2c682170366010213fc40101e1083e4af80f082f3083c335820f02f215b2107c44307f21f5c15c87c0841b144c2a5419988fa161a06bc32905ad013e027833f041a1efa027c04f0faa113406b82a30f820c0c07885cb0d1a1a2c27e85d70bde15bc1c287cb0af6147414e83cb033219343db893d0f91083602787d505461f0418180f10b960d1414e8abf033324dc02582470eb61f22027c4d9089a035c1cb85a70b7a03c402787bf06021edc2c88be6809f11341d880d7072a190c67b868d0bae17d42f785710ade074c1c282bd0f96036c44d851d05160f2c20d827f009e08a415f820f041a025c2348198872f158c17e87bf19ee1a342eb84fd0ade0e5c29a84c5062210ea226c0d7089a161c3ea84d9867e0cd45f387be889b1a2c2ab85d7089a1f2a233c709079511361c2856e85470cd41518bcd0796271c57d40d7800a1efc06b87d508ce2f9a06bc395089a0e3c06b87b90cd2169c2e58abd01e1113607d894b089a19a21f0ca3301e10ec631c8ad885ef0ddc53c83e085eb0c0c39087d50572022c32183490ce20d3407883b10f7e0bd43db84ef05ed0ec607887210faa0ae40458643069219c41a687770bd6136417bc66b0cde172c2a842b98c3e03c41d887d505ee0c3415c461f8e220ec656c8349086a0ec43e885dd0ed603c43ab83f50c3e31743e243b187620d2239bc73701e11dfe4ba80f08eaf11fc3ab897f0b4e171c1e587738ac60db4210472186160bdc186843a8d9f0c0c442464f8c26093c306456f8c7215ba0c0c41d03011936275864e8c530d1415e45818bba102c20784070c32160466d86290cf2076431786530d9e15bc351803f182d16062ee840b081e141428486b484d708f4279826b0b4e16e4044434b89ae0d2a06ec46d01b915562c080f08a4310742aa445789aa1394691434b88ae13941a5445797961244666403f8a0e00fa0c0c18100610f5e282878b0c3218a4318862f0a42115a192c69f0e420c9209fc5b30b5218dc2058037074215845128607121209f46168629027e0f5a1acc4b306b219322dbc4c10b6d1da609681ef0ce50a6e14d80f08e3b192c331860d0cf212bc38e40df81be0af23b1c0d50d951c6e07883c50fd51bbe1b983770c551b1615f87dc878b19ac68b83c48d870bec65540ed81720ad466188d4810300cc1cf808101d919de1c2831d08ba10bc06886b08c3f1f2423587ca8c13182429d46198a023122206cd01081a182624e85388b4b12c421e421384ae084a0edc25303b502ee2df85af06e62a4c05d41578bde055c5f6457d82fe1c6a2bacabb01e1140e28180f110ee14943568caf119d14960e48c368a470334427450381e2072466144fb9a1619b224cc6c1149111465a986d0886331c4148852d0c19109625581530a450fde30189590b1a187a1e7c1730ae90ec623e8558873712443b1435b87f219b2152c15f0a05047e24986630b761a7a08ec11f023a03a20abc68b02ae148a0c8c191054a025a078c0f110350b2630783cf0c1903d620e848d006103c6410878101e203d415f82c10ff61eec05c82c906b620d402f83f707160e6c32c85ab1062120c5f5814a8737131c5c8438b8cc22ad405489e486b703c415f87fb153a03c407a84350a4a2752164c0f501e210d429282c10f760afc3fd81c50aca2ad42d386610cda20d2083c54306c903d641480f5020e0b24411883701e20ca440e8cf506b60e6c418435b81e20c64194881d19ea195c0478b0307160fe41ad438b863203c4194881d0cae19ec2ed867d16ca0cc403988210f0226c45b58af916120e2c62642c9906e03c4194881d0cae0a9c18c82c919ea2fac17d82b70fb6028c49f8a5b07f2) (ReplayFast.packedGroup 6 0x5d6647864882e705bc6478a5282d705bc64780ee81db0c0c076412b87d60082084c93f004100e61b98a71148e13fc0de80350d8e1b6401c8173081a1b944e540ed861e08ac010406d82d603b440c8853057e03b403681091032214c16387d7110a00ac46a86cf0e4e05d2036c0ed10320b4442982bf110a0424393806d060a0082036c06d0c0232bc335866908361ca2084c10902561f5a084c0ed0d3618040b5881910a60afc44282f100560c14657886d11aa00842268109031a012c111418f89c20082095c0ed10320b1442940ed81da08140c7812a8327064c01040ed90a622141608853040a008439a88ff01da23543eb827f031f081439a88ff031e008213fc6ed166a21b2076c885086a08ac16087d70dda21b415381c501da0ada10ac0270cd10816429830505f60c3c442886d06521bda0d3c0bd16a5063e0368abb11f104fe0c78020826f13942e640858aaa0082032c5b503820ffc5f88be5176a01940ee4021842a1fcc657808500421fac38487f7027e0cac09b87f8827f021401085890fd504de338838b0f6e00843f5827f13021f6410287f5042a1fcc3f1877903ee069c3f682ad0fca164c5d489ff081604fc0e98383026e1832156c46d0bda0e342538b10834f1de43f182050fea09fc3ec82150fe60e2c3db81f71302023c04a82ad0c5e19542b281a70b6604fc0688c7107ad0ab610a87f304fe1f644c080950a0a0e2c3db80850e121fdc01087eb16aa023c1a687e30ef226c4096831907661f7c3b1847701461ea415643b3811e14140968cbf054e2dac011865112322ed45cb85b3085e1ac21c5c08505821f72195c699078909fe362808484eb120c0c184d8842b08543888274842b09fc3ef8215010909fe17e8275810a1fdc35680210fd619a433585c30f5102163f083030fc20c1c3fb82750656008413f855301090cae3ee87f7092a08144bc827f0be61c9a042c7f300421fac10284950ff215442818c6708d60fd4042430b891e13341e88898855b19bc229844e84ff008438d42758e6e298a0e1c63716c9003e0078159011106a63878a62833f02e454e8661148902de32d87330acd008624a802112f200843f0819f0fee0c0c39b87f3016e1fe41d980210fc20c0c0e1419f80421f8418581a9086a05943fc87dd067e09fa0a3c4830a41008613a87f7062200840f882050fea09d43fb8639051e05640cf87b7028e192c1568183097a003c29b8a2b09e619d463285ab17310ab613a87f7055a1f7c1958710828f008410287f504ea1fdc147819f0f6e02e40ac80e903e20ab43ef87e3028e060c23487dc828f02e402f8639097a003c6378537145619d42ec8146833f0b2c010c7dd0d7609d43fb80210c961f641a687e30ef202e402f819f0fe617741e685ab17260e2c32c419f817208143fa87dd04ea1fdc15687df042a001c0ac80e901961212010c2ad0fbe08543fc87dd025227ec0cf848b004212da156c27505fa1fda13ac275055a0afc09242ad84ea1fcc4c08216842b0ca43ee407d972e2ed415681d7036e10ac2b383d9042a01f41dec5c1077a1d9213ac2050fea09d41fc86990ff21f8c3bc86f903ee1aec3ee427584ea1be636287d884eb1f7413a86bb85821eda13ac1f1130232da0fbc6390bba336c2c0861903b21844029827d03ee16a42d986bb04ea1ac2102c6f90fba0b0c5318693040a25e237cc6430ff2022c37c87e08227023c26781130e3e140430c825703de1b2a089c659149e023c26786a30ed2044c55a89dc8e230c4413f8ad48e1f0c4c1a686030b730b04287422186220a6c17e806b000e061c2dc87bf068a0c9c46d822080d7001403545b9830e16e43df47098cba1dbc3ee831105fa1f7c531832905a91c0638f8501025a1b2a288c3270795051e0a38510814b033c05280e88d371cd447f802700da1a6c3fc457584360902002c0050c86180c2ba83fd01162834301857507fa0014321808b00da190c0458a268df30b0c3ee46b38626214234dc30f041d15fe09e86b282d71cd447f4005800a15d430183fd0df22312002c6f90c0615d41fe869b0e020cfc0028a6f0d1a15fc2aa816a8e03180c2ba83fd1a8a1be62ba860307fa1a6c181820e8ddf1f5401588d282d705ac07c46dd859a1ff22bac2c3069a180c326850f10a20c3c2ba41578792055a326c3130a1d187e15f877c8c030a8c40940ab885a02ac21f45eb86f21bba2f0c669083602322eac5c50cd613542728b6281e3087400440bb817603c207ec0fd01e1140e3ab80f084d709ac078422b8456140a1e2c3c501e10f561ea80f08ba71c0407845cf8c0203c22e6c97f01e1172e38780f08b8f17ac0784109821203c2143c28701e1073e0e780f08b8b345c07845b98b7203c2003c00701e1018e03180f08443088407840f381e603c227cc4f901e1082610480f08b7b34640784591998203c22c3c6dd01e115fe11589908aeb346c078456d84562b422afc57f01e10fae1f580f08aaf2304078453394da03c216ac2d501e1136649280f08957157c07844899a5203c2044c08901e111f654a80f088ef2a3c0784469939203c2226c53301e1012e02580f0847308e4078423b847603c2119c23301e10a7614e80f0846b08d40784289851203c210fc21f01e1106e2e380f0880308ac2ea43b18456174a10ec21d01e10a4e14980f0872f)) (q (ReplayFast.packedGroup 6 0xdb432383fb007619bc2108b3b095e08c43e080b1197e059c15b8a11055216f465681030026048228aca9d03f2034c281c4b113a913be23e84ee882b02e420a8a4489f3175c1ed41f989f20ff42d888830b4e10d40fc44f98f5a2a7440044f5821e171c4a844f180a2091a0a5c06d02961022277c4b71675024e2a5809302fe01c2276c5d700d913ae1a285d289cf0d541f5413587ea14fc31181350c4d13762eb825901f504d611480fa804304d40104133826600820bfc17f004106360c680208923124401044d789ce0082263c4d7004105ee0bd802082fb05f4010404b809600820c5c18b004106160c28020830f061c01044b189de0082026c04d004101460288020894713b4010447d89e20082087c10f0041049e0938020821b0434010410b82160082091c123004111ee338855088eb19c429544638ce21ae2229c6710bfd110e338852880db1a2403644098d1a01b21f5c68b00d90f6e347806c879f145403643a5881201b2199c33300d90e7628f806c86830d040364343868601b219cc33900d90cde19b806c873714740364391872201b2197c32f00d90cd619a806c87031a1403643558bea01b21a9c5ef00d903ee07d806c86931a0c036433f8d0e01b218fc33f00d90c1e350806c86071a5403642f78d3201b217ac69300d90bc634e806c8577364c33b429d899e1da20f3cd9303cd01e659b8078852b007c35a428b8c7a160213dc6370cf109be2b6822284b7131c17b422d859608b212cc6411471095e31c8570841317ec1c0420186ce1b9a0c0c48d0301078621585a48023004423a41b185361cf20d6c64b0cf501d60028d58801701d40054171854635320b2c31f19c5058600289e282af22d406940db82ca0c7a069c31f10ed031659083d50b3503062be8020817f13d4036405d81b614642314057852a008201dc4eb0b990026181830500421554181805d00da022c37f803b0c86015c182802105ea00ac1d2839d069a0bc4277866b0e4e0024281846b07ea218442c8c5d0505017637f8303060a008401d80bf08360d5c1e584dd00ae169c12d830500421bfc181803b05e202fc20d83570796137402b8521087615540b8805d0b4e028c0748a9d0aca002406589c103660a1c41c81df0c52012c0d881b8817f24dc02bc31f005600e40bc403b81c61bfc182802105e20c0c1a6803b0576015c64c80bf00da0d2433580c10e4e114c49b83571a4902fe37f82f1060a008401d830300ae0e6c01c80c1126e16442d380c51a49015e20d8937063e00e40cc84910c3619b4022c44300d900ee18280210606155201cc1ad063e1bfc2f98039060a0084015834d008e0c0c02b80d305e2157c0b084af09e213740f78535074e291420180bf058a082401d827302ae011201dc02b03c2102c13d81fb040200ec36c86d70d8e075433242098ffe16ac5b14161863e0c1401083030be600ac02382f10abe015c1a6820904e607845388161058a09620d5cb53056e159c3b8865882c32d54015827b03f629846468be900760a2c36b86df0d56199435e8b5303aa235a069c6ff060a0084181816105e2034a0abc02708fa055c14e857a82c30c7c01582c5008d015e181831f0056011c182802100ae0bc416280d3838a096202bc161063e0d3418185f3060a008429b84af041209cc61684b100ae00ac02382f109ee1aac36c82c504b209ec0d58a6080730c14010830705e2034c17884fd063e0c14010834d0be606b401c8273004e2fb4346833f19320c0c3bf4039863e00ac0d6804703c20c0c01c41e1858a229a01cc2f1035a0fac18f80390c660acc21f4039863e0bc42f981ad0056011c182802107d60d4c2038531011e0e9c1e7855f09fa15ac01c81e104de0d5418c825704a61a4430785710b4e0ccc1ed8c990cdd0f6e18f85f30eaa13e201cc603063e00ac2f981ad008e13f42838149058a2b1401c880d1382036423d85f107b50786047815b077607821a9c08f079e0c14010855f09fa14ec0b083530c22184c2eb85970b661b242ae86b108562d4c25182b30c69157612a8c79058a27020f0c6b1085607821f5c31f060a00842f9802b008e14bc29683eb0aba0b143ff455d84f62b1418c855c87d70fac19f855d04f60b143b3455f97022a4c42b80a3095e157a2f9c75100d906b618281ad00411766036821b134116ae19f84768b27362401044e389c601b22a9c019003a07f2290c443127d13a6274806c84d70d34325831304d5026e258809a84d709ac01044538902114a27fc5c712b513862658d64827304e4010438189060e02110c4730a2600c20d4c0e30cba08840d444db8042155443444cd86260bf439e44b789ba008208bc1170041123e0cc88a88917136c01040638436060c03144678dde220a130c845108e09843de406b86220c4c17e806b0041114e269844a8573144c15c444d8a261c2a206c165149221c20e5c1cb0e450ffe0e08a7087cb0a7c42343d186ee0de435743cd85f61ffa18dc31b07990d2e6a88882822f045c1a543cd91ee08f4467403990061df430088050072202a1d4c3a910750f16045888087670014300438d843a1d9a1c5c3e5108d0cae18888fa85a31d3401041cf839e00220c4c18900410b1e6028020826f171409b8466855b341c010427f85822142115c21302920b22111caeb0aaa298a102c0c10041) (ReplayFast.packedGroup 6 0xac17f823e860b060c1b242ff874a0cbc2ec818307850ab605d8c0901c30c4c05dc0bb065602ec01583111699026615682d7031e00ac09f83a50902081404c84210a8a04cc1d580e0855b00ac09f818f074a10142a58545079e12ac1f382fe817700ac05d8121969a23ea05dc02b027e22b41d283e28057002401580bb02420c544418199195e0a8a090c34b01760c4444140bb81760c4c090427781661522090c2fd0559011604782b10cbe18d2015c04502422004184802a808b048413b8817008a175213bc12104ee200216ac41b16c50a062cc85e884ef0c34015412182420c14015426386a615f20c6c4eb083d05fe18f82d4824300ac1898883008a048402280bd02f307142fe402b805604d6004880080570024015834b110500ae5fb802a80db05e43ea402b80120d2c441826300561f040f681c50b0a034c0c7827710e215942d382fd144a2154134806d02fe06341f4406d89c6190c20c846b026a066c2a6840305020e14036441989c615142a58423079e106213bc18f09c61d2420e83f502fe06342a38071017e0d5427585d3064e2cea131cc7d10fd00ae13b842b085a09dc0c4844109c600ac13180d28057138c22c848d083a00ac2a2445983320704221ca71115111061a5842d038209dc50c88f6885b09dc00480bb9106011405d442b8696205a1fdc3fb1101107e1f083ca8443176411080708203062404c40e18a96040427480e0880308142408401089107b60f6800907f5106603883418682139a0c0c30708820602200c41706fd0ffe18f847687fb062c0be83e98bb201c2119c10b046502660c78481040a02621f3c18f0832107c5fd43e3865e0f0e2048365079e12aa1a5c491008a19aa078c0f102510d161ab84f08473043c28a8021065a08e41754343865e0faa15cc4d5032a0ae217fc53706c90bd6248866c85df0bdc104407580ea1512176c54d002a188a083c10b027e041a163c07103160d92138c39107d505062518051027101e603c814101d109960c5807084bf0bd433442218686080a104c6690cd62f3420d82c68407042c17441f5814a1b420e5c50d0a162b2c34b85bb0406047a0ddc195090600c20c0c537030101b607d806c833b0ff40dc419b801221e203bc037148d01960328076830303ec18383ea82ef0cd41f5415380960cb41b44145831e11ac09f87130271026604c842080cf11ac0334143806e21745d44117896219ac33782d908f504162ee849481eb113c04cc3e7027101d600a80310c46129c221833e80b301d40cc881711520ffc02c4075833200ac02cc8d3061e063a015c199095e00ac24684730faa237c21489a48057066421a807507860f2454c841d0056005407a805900f602640cc810481eb10d420e819901ea01ec04c81059106119c06d818909c613a401840f58332163440b841d020a220c04cc199086a026407a8850820b070420e82710e2d03d60cc8483027e188c018854305f2054c4fd886a813306642d1835310a2036c44182f9025221aa03ac30f022d01661f18cd6805706643d784af0056234c03a80fb05da036c441811700b222a4104829f11bd01d60cc802b11a6225c3d78015095e01d406d88830906122c454858106e610f4222842b085a072c21c4075833200ac4698015095e138c24588a906e6288c2be88de8057066426f84d3033500560a280150b4e12bc0cc84d301b600ac2418550805700542d384af13e200ac00a84d301b6129c0cc888300ea065407a4075802a169c25789f109a6169c0cc85808057134c00a85a7095e066401589f10b0100ae26980150b4e12bc0cc802b13e2234a015c0150b4e12bc0cc802b00ea27c43ea4075883a131c1e4801507d2169c2578199016601d429880990c4a100414d409993e2066440b87af083a0e540ce85210aca08845f481b702b203bc21f81f5183101d600a85a7095e27c426384a9033201d4132825f05f60bbc4354075802a169c2578199098e02cc20e81830442148200ac19909c6005404c8355020a129c26984c7030215642718105094e131c269807503320d2c29486eb047a2142082c0990c2e185400a841d09c6244204cc4e30a7e051200ac1990aba0fa42af83c915320d142ca80750b22138c2bd857d113e18ec257889d144628bc2d385810aca0ddc00a84e30afa227c2148791110e06ec29584fd08b2026436886cd02ee1bf40a182ff0209157e27183e90abe15ee2ae81990b4e16041f4859d0af60f2a2c8c1990b4e15742c085a7197a0dcc2b281c90af6173a2c0c8a91492234a2bec4e900d901d60cc800511f601d42bdc313098d01d6002819911f60c4403a455f8a7e0f2a2aec59f0ab900ae027802b0aa115761f485f68ab30c343774555949220fa2a8c9f1110514fe253806c8a6f0ce419b80708a63163420e8483129114ae271806c8a530cd4204414587d20512290c9f10a3f28bc46f451d821e27ea220c19d0881146643f81991105004e54680128a2b012c010448b833a1872119c02104660baa131c4810842063c20b874906fd087e10f83c90b7a0b9c0a882628897122c2254425863e0faa210c205031e11221fec5a1048d0fee009826e8463109420441f98cde169c16440138026201a033c06717f504862ac80d280771784335401383f2034c0e283fd0f1a14543618565195e159c49a85a70b66)))) (q (q (q (ReplayFast.packedGroup 6 0x58401c4121824200e2032c137005601940a5818503021f243cc8cd1038a059c08dccbf153a0adc0578c470552046a0c0c14b026e01940c04185807204240c0c02b0072125425f808f01562a4c00f82f719a21d4c5228a1b013206f436386c30e5a0e1c2b785d70685052e03280b700720bdc09b814b0302234412f8357083619ac5e384a7030a10220c0c02b097e07146688a448297125417b8197057e0bdc0c086030a46097c2e2866b02960f520cbc815000a097c20d80930cd6052e253814a830b0cbc46341818766213a032c137030200e4160802b038a0194422418180720b2c160802b1016125425f80bd12aa0d9c5228785087e06f42f5822d0c0104de01c80b7026e234c44b87af069a09fc3ea8161038a300c444817f86f205ee1538a4f06dd058640b814d857e214207dc0fb0536060209bc039016e0bba093c4b7178d043647d800511ed042640582bf108903e63e88075119d038655d88f6816f00e405b8caf06220be4435830f11ee03842a183df021627ea05bc0b701f1037e25f80b30156114205bc03905ee02dc03a80ec816f32bc05b80df0fa103e601c80b7061e0bdc0e480f900c603b207cccaf0c021ee415082f90f7e0386183832f06820d94204814d04c902fe1668522817719a433584b702c102de1878caf00750106160884c807700e41608125007300ec18780b70072010401d81c90176286443f40bb860602ec08480d281770c0c3e081c900c715942d38d70807300ac020803b00c607c405f80390606042205bc0b70175037e1818524816f00ec03181f1016e02fe6578600816f010401580390962081418186670b92170c227837f040a121c225837c808315b401d401182d600442b1403b8012018c111803b16fe083c151403b9ac200ec41d86c302fe0ffc07c403b816e358407182230082034c03184b1007619bc2d3846f0aca158c0d9836d13fa254441d81df03d202fc2568381073a0e6c06f40bf821a049c14381b8817725b403140418056088c03180b710de02e402080a1897e1d4c25d8955156a02a45fa8379037a006a020c1f10f1a21bc05c86f516a6023c0208099010a21541538889093206f431589a50b1618d435e86a30da20b7c383872d014215cc067838680831e34437883b01721bd45a9808f010a2154153888900461b0424c81b3037a05cc438804110f210a451781e70b1614b4283864f05e5010612e81e50772175c1c883330c1e13bc134866b042201041a4889b040d02de03181f102321f0204cc37916b9025e0c2817b00e1018e031813481270d5c16a408d8cd223243354075817205e2031c1ed00c6038c4394063801209bc0318abd0b4e16d45bf866880c7018c137802b038a0194069883b153a169c337808d07fe1b0a032c0bd06bd018e137802b00c61f0417c885510760c7c1748065157612145bf80d904610196032887f16fe03ec212406384de1f0403180d30962081433785a708de27f41b68c9c80c720ec54e85a717d21e340e2808f10de19a43378b7f095e13bc2d48a45074e0ffc21c8855054e18d405b82dd034a075c061405f898a059c29d8493016628b413b825b00be058c371404d909e00144264031818e04e2015c04d006200ac1d2806307d6066433584e50cd216741d84063805600c41d2832f0cd61b0c248404d805600c41d28136806300ac01882bf009a2142030c29304790136018802b057e018407080310056018c04c80630c860b2c18a804c80c70e9411e828d079e018a030c06100560cbc04c40618622024c0158537032e00c419c828d066e0cd419780e1074a012c03080750846098c2a68015072d01d601583a500620ce429b8093032e0a3415185b100ea100c276860c80eb012c2a6809709ae082c12381b90b421742030c28d0596012c0cb86430176108c03080750a9a063c24b40bb80960a3415185b11836198c2578515022a0f241a38396812700ac197809301330c046554093805600c405f8537032e0ce4146832f0622012c049851b09ae025c105819d0795024e252851480c70e94204404d874a018c173403180560e94018804d0a522142026c0930062013417c886a809b00c40158093102e13a446f8abb11ee016442880bf079e07041d2842506820d4c26e8071157a159c5e588a9061e01342d3836d1829024e01583a5013214a401583a501320cd41e784ab060900c61888093017600ac1d2823f006214a401580bb012608fc01883a5066a0f3c2558288806300ac1d2803108120e941e780bf09560d940c1853d109a0d542e984eb064e2c82024c4eb0a2100c6071864300560e9419c85370956065c184884d08460cac17680310a9a03ec00a80490c4e08a423982608657108c05f833f07c213ac5904309824a00aa11fc02b074a16c404c8335047e0c1611e86c308d20c1211fc3a5047d026605d8099012509de26582768133038c556409380560264188802b0126026613f806c8127024c04c87bc82ef0d540bb409980560e9419a809905130c4c11ec13f06c902661d2826909560a6c1e787d119060f6a049c3130125012642683530091024e015819501760e941a6830906ca0b0425582890132143c1e788450b6208f42aa848d01250c26197833515410bfe19983ea855b137c20b423f84d212ac30783cf09f102ee05d82ad11f60c5405d82ad11f6) (ReplayFast.packedGroup 6 0x17942f18073061a21bc0e54049804603b41d983c5016a18dc30080490186079404380e1071e03242eb81ad06320af40a782e91785038623582ad0796134c10640878c0202d407683b300460f1402481e500720a5c01c8bc3062603041c9805d867603ea024c023009e18dc01c82970c9610d4034801f009201740cd800910de21c4189838518e6096412a85d70bc60c2c4f885a70b76188c201839f0066072c15d405d804600e423582ad00ba117c27e851304f60f2c2eb84eb0a360382024c0230c6e01a401c82970c9601245e1810706320cf419d81ad0cfa01c42eb84fd0846021c2e9818d002a12b41718532820f2f0c01c819b001221c41898c7304b203040e985d701f7086c13340498072008c235805d08be13f429e851304f6175c024862281db02d41a682bf0c9902d630081990012146404bc81703320532007c0230076180402b80db0072025c14d80b501da003c3dc40ed8c02025c0d4803a816b008c06d80570076025c05a860100720a6c00780bf804600e417e826b0f7d02d616580978076015c011860101b600e44008959012e003c0274097897a008c325865d0072022405a8871139e13cc1898aeb0366169c2ba8096816b056432180230cba11d425e8023007227c429d85a70806172a01dc6010076234c01c87368077008c06d80b5102e20044c186010d5a00e43dc803b011902d6300802301b602fc50d80ed016a00e40118883009e0b6401380b909f503b650d80b5023102fe01180db0c0225bc05f80ed007602d207cc0390046194c32b8742817f00e44ac86010046220c438804f05b2009c05c803b07ee02fc2fc40ed80721cdc3ea40bf8cda13bc0d985a30481015e01180db07f602fc02b8814817f008c06d80bf07f5039e23e812681cb062c1ae807104360baa070c44707ba2fea06bc38b0ff902ee05d802301162d341fd40bb88220b4202bc0570db900e66578038813f1cb439886a30d2e194c2848b5880c7120c09f818f0e9100ee059895506f200ea02cc2790045013604f80e88077059c25f80b3082500e618783110072002401d804d0a32018c02c88f707f2162407c405980da04fc0f881c90c86066402c84830176234c3a488a905f2156c435826901ae0d9205dc483033201b409f843511120a9c092886b0652041c063813280c7002401c803b009a146403188f700cb12443a04063831207c40cc80590906051c4548b010802234a026c495004618dc5f2800903922a742b3801f0b7e0d9c05d804d0a1e018c07087d100ca03b2031c1c90046159c31b8a9d00c603943ea822f197e2a742df801f039206d40fd8bdb03ae32b2072c1c9042d0136004804d10fd02ee00485b9153a169c004887f042a220a01dc4950c02002401d8199110602de40b80b5857e143a01dc039007618040118009039218dc026850f00c603b403bc2bf102d018e0e484350aca16fc2d7801f06d6018c3ea8065817206aa031c6ad00c6011a026c009110615940138934807700242dc8009023100e6187831100720134011808b058615e201cc023011615e408688f50d5a02ea015c67f0dd1008e0118313004600ec01580b70072019463e8076811f048c1754077804600e405b82fd00ee0afc3784077804602dc0428aa080cb190c071806503e20b5c17e807702fa062c1b1807102ee0ff4433407780ee0cd41b2830705a501de14c829b0442219a032c601060e0bf4032817d031601c41aa8125057e10943ff406585360c1c1b2832f066a20e2015c023016e00e417e88691aca0ff4178802a80af0b0c066403b804602dc01d831300c900ee01183130046015c0e28cdf007501ae03588f480af008c1898023016e015c032c2fd0875015e01180b700720b2c17e86f080570cbc1b282990441008e05b803900ca04dc01186c3065e0da2011c12100ca04dc04780b7007200ac0c087d50296071465f8851066a015c01182b7014602d407d830711ee039403b836d01861ea422740e5838a023c5aa82b70046214465f88970f5e10d40728c61026207ec0fe80e7028604ec5da85670c1618241004143880e06fc29d413b838a2d5465686d1193a182c30441319152225c3d784350276075448c80c3026104ee5aa8225176a159c2d9820106f61c9433282a509420d42072c1c501c903ee428833501f62ea4512824b02de050a07dc851066a0bfc3d480a3086a22a40728c6101f623dc5aa827102762ed42b385b306da08041bd84490e4a11b439588df0712116a09dc8970f5e1b1c48c87030262077433981fb027609a416341318f52225c1368bf10c22183c20185a70dca126c1be8bcb00a20fba072c0cb01ca299a05ac7d5011e214402b8023197e071444b87af086a15942b383d9016a0c1c47b8b55026232b436386d11752289420581d904fa18240af86728263075c2b8860703f5015e1538056816b1f540e28335086a02d4512826906ca05640a140b5838a1f542b2808f0ace0f6465f86430f5e04c40c280b505660dec656872503ae1cec0fd8571034a093c3038280830b0adc07582a9005e32b2098c7d5197e07140f887af019604c401182b7195a039448b4131854e0af443581d10261052e0328137029505be44b87af02de057c33981a10d8d060601c8065026e09fa090c065024204de05b803905ee03f2032c02b026e0194469809d0297)) (q (ReplayFast.packedGroup 6 0xa405a806d0166008c0658b3701522e0452584791172025c15f83cd156a00d4042812907da196204bc0390052025c3fe84d509ca2ad43618293164206cc2c340c98192032e0b08028819312bc04bc7410051020605a806d0166025c0648a150101032604b80b500da02cc0148039019211141b9880511522914361829309aa13940d982bf0b0e2c8204bc029095e03243008199012d032605a806d01662e040648a510c662cdc24c40c980521d0445440b5862602d2020c199008102d605a80c9005200e40e286c305820f94428856507f2169c15c863f043e2c82064c0b5099212e401480bd038a0adc160878505520aac428883d17d2159436881990b52213205ac0290582020e16587fc805300a40418023005a036c08c40838052008c01680db0f1a21bc06980bd06260714538851910e2123441d82b705520aac5f4856512321b4c372873109720a7c43c838701b2319c1d14029804600b406d878d10de034c31b8039009e02cc18985190c060bec42a807f1002021420685650ac607340de8377107611a401481e5013212e421b808305622e0c239863510f2194c0fa40998f1a21bc1d38a2f08f21b4443c859508a60ee2041c023005a036c069886f0f1a013c1898519010a15940e681bd005210342b183770c6e12e421b82b1023a18d406586530da20e8c0678878805300b4069802301b621bc3c6804f062614640428565039a06f42b1840d0bba336c01485eb0c1a183c23989a50106092c43c86b7023902162d985a90d8218cc15482ab134a282c25c81688053008c03f85dd19b6319c04c8383010a222436081bd0ac618342f5836d08062e0c01483ae810b18c415482ab1606094c1df407f97d22a740e28cbf0b6616a43608ab5055212e4368404381aa2f440aa86d0805b00b401c807f008619740428aea8127006400e896480ff0c4c021c02d0012220c23f85190086254433782830b4e018a016c07f032600b2043c32d09b101fe189858904fe00b2034c4110eb100b6016806905fa21a403f8039010901fe1898069807200b403482c310a211fc4278851082201ce5078c3f07a9018e01185dd03e61592016c02d00e60c4c03f80630bbd01fe0168313031e0bf401c80730362021c03f87d10f7e120c194823c80ff063c01c81b1027e010c049885910ce01fc24180a3047a04e40258330812704fc01c818f00860ca423b823d0906229403f80a3028204cc0878bc0810f00b4039834d0c9901ce63e8042805b00b4043858911ee018c01680390b1223dc03986c301170ca42348274810f00b40368043038a00e40398081144a09a403f80a30162063c09f8139016a012c47b8331090608f203fc1c51752007403f82b68103123c452407f838a159c1b38039144a2ea450883750496293c03f402d80da010c0e2803901020fd40168589031e021c43582a7078d00b61ca8043004632fc0e28637069a10d405882fb0b120adc3d78631055215942b385b3195a00b45ed826d0c0e19ec33c81490d95020602181c509ee01b41a6803900e6022c0c7813f0102024c05181390266051405a804b029e22a41988a5f1751024e01c8b37056e05ec153837510b1020609f818f069a1d0445487af0102289401b80a304da09f4077857f01d5022e02181c509ee32fc05882b702c60aa404585891151022e0e28a25140228441ba826d0d6e04f400d405d838a00e405182b70ef60a9c1b040438086017409a407b820a0b2202ec0430072017440b831305fa1ffc01c824480bb0fe423f8c3f012619b2021c02300ba010c033c08b07f5010e02e8067008601ec32180230c06197423185b10c6e0fd4082871c80f7017403383f500720024441847f0cde169c3b9846e80bb00e4166805d00d20c4c04288ac80bb0afc021807b069a0172033c00900cd01a62c488fa80cf01a403d8067110502d623f80f480cf11fc4388023008619bc033887918ba1252043c18f0e82089a040c153027101ee15f80738b122142034c06907f600e418982fd10d20b346b24069808601a43c680491ac101a602182bf00bb1e1424a8049804618dc2d8864b00721774677822b16b1010e02180b51a76010c3fe8601090600e414d80b500860c4c17e8a810479010e30083b30072008c14b80ed078a18dc024848100ba163402183b5076e0e0c1b681cf0ace06cc503821080bb012405a805d061a040202ec0ed0c0206641f9404981da01a40048601016a03b41d98023078a012402e858d07ea107401c829710de21e46b080230c6e192c03d83ad06da159c2b185a70b5a16ec31085d7035a15c433c81a30a161d7c0ed405d801216341fa841d00720a5c189818f05fa215402e831908ee01cc095874a80bb008c31b864b007206b433e85d709fa153c06081e300b901ce1fa8c95075a144c1be404981da0124034c0091075012601180ed07660f1405a80390c020a5c024806900123582034c023009e18dc3258435003e01a45e182db033600244378871062609641ba83850bca178c18589f10b7601cc28581cb0cb20204527842680e70e1431b8a6b063a117421780d1064901a603980230c6e013c034864b007211ac232845f019613f42898a6b025a0c645e18009062601e423b80a302820f2a039c0230c6e007c034864b0a82145c22f8bc3020e0c6419e833b033606b433e80710182) (ReplayFast.packedGroup 6 0x8c31b84bf017a292c267844506da1bd43a98a1b034e243454980ab0f0a31c40ad867b04261ef406b883e805b0274003400d804610d406d801d001a00a608c804e801b00a40078005005a00343ea402d858200a200ec1c509ee154c00e802d13b100a60118603086a00a41d4402d800e003c011809b0cae18dc05682b516aa10e41e88566805300a43fe82cb0f7900a6011800f0c6e001c0e28be90f0a13dc5aa809b004a159c00e83770cae06ac5b486d0804b0aac05682b6803b001c007802309ee026c5aa8005086a036c01c856706ee1d0a007c435000e015c04e800e80330b04023400f804610d406d83fb001e0b0c01c800f004610d406d83fb002a1aa41044015800a2142007c007001e005421a8057016604ba00ac00f01c600e421a8057038a19146b28030801f213c3e98023086a036c16083fa800b003c0028007097a018c2ef400f801e1974011843501b6001c00a801903d621bc02f804e803300543168007097a008c0078a9313e216ec2d6864b156210d406d80250052006400e805500b607f40ff85610e1a07843514029801e001c25e8023152627c42dd85ad0829009605f8006802b008c32e843501b600541e0400f8046192c21a80071562003a00ac3130582001c011864b156210d4009c0db0a1d001e0168013000e055c4684013804600b406d800707f6004c16780070072008c01680db07f6004c0ca8025002a00a447d806b000e009401c8013004600b406d83fb032a005401488fb09c2018a014c3f909220bd411c80f2802b0c4c0038039004600b406d801507f5009600388690ec2008c01680db000e0fec36180648027008c01680db000e0fec01c80130052010420882c30096009425780630a1d009609f8069004a0cb2034c13f00c208f2020c029004600b406d800707f6004c09f8039109e012c194804100c601a43824063956e008a020c023005a036c00383fb0096004c09f8039095e031c0204061846612aa025c00710d20bf401440418266043c27f4029804600b406d800707f6004c03680bb0072001c011802d01b60fec05c852300520714018c9d910d1004e1898023005a036c00383fb00721b0c01484110586214400985c509aa0312014c8fb109e0fe423483290252060c1b28477046a115c1ad401591f60fe42e284570cd5001e014802d000e00e42c9802d000e0054018403585822112018c2fd11a500960258030802b00a4016800700ca034a003c0070046197401680db002a0fca003c029006a062400a8007004600b406d85191106124401c852710aa0a9c0e280230f1a21bc0e189d5176a018c5aa82b7014602b40998103054e0714011865700722fa448c86c704321c0c17081dd064600943284035805200e401a8023002a00b406d8526806b0054011802d01b62b7c00a8023005a036c0038029110612445e94015805204fc011802d01b600e401a865d008200540308075063613340444075804600a409f80390c6e120c26c80870632108c025819114d603fc27e81ba80c300540208007006a01840b8819f0fa101860118029027e18dc01c829b09060d940438319084606b453585d709fa0bb200ac02d0052010400a802301b616e200ac041006a008c003865d005204fc01c8637005a036c11b831b002a0a6c241823d063206b42eb862308460cc42874041806a31f40034035805204fc01c800700c201d402088f7006a0a6c2418153010e071453e8442808301d4030804080eb001c036807907f201d203cc00700da00b4011802901b6225c01040618052001c011802d01b600e40e284f7004201b403c82c100c101e6011802d01b600a400381c509ee00840368b55027e00e401a83f909220d6c16085a70f0a05b45da8c9d0ad60adc1bb80a3015a1b4409c8133093608ec08a8151047900d60118007038a18dc4358657054e2d9c15b4021838a00e45f480b911122cdc0bd4007804600b406d800702ba001c011802d01b6200441d8021058a01b2010c007004600b406d883b007200a444184910a32008401a885508d213d428a875d05d1014601c86c10c6605fc5054035804600b406d8007017200a443785770c6e0a9c5b28b4b0ad6222403c81bd16e618d2010c023005a036c00380b91076146401c80290f1a21bc31b81590182294c124846910aa0a9c5a5856b0d8212640ba4007806a00a409f80390042001c300402180fe008c01a8029027e00e401680db0b6227c425782bf01120bf414c84ab0ffe0cc4085811108ee00840288b6280ff00d4014813f00720a3c3fe40358052008c01680db006a18040cc80b6806b00a401c8035102e0fe40464035857e020c014803900da00d4030c851092204fc428835b04720f5201ac023005218dc01680db007220f401a865716ca21441fc82f500c2169c18c81550cfa01fc2b18379017215944d28b4b0e7e01e203fc029093a118436a4035804600a431b802d01b600e443583f905ea01842d3835708360c5c18c85631a4a1c540aa837709361a92014c02d005200d403f8313038a234c2b283f9126901fe014802d021200d618980b500da02cc01a8ac3006a00a401c84af00fe2a7436185a706b623dc045885080ff02d403680b3006a2e0459b807e806b02d403680b3005200e404080c9006a18040cc8483083a205c2e580150aae113428f40358192))) (q (q (ReplayFast.packedGroup 6 0x19ba000c0070046000c26184b50072169c2d486e50cde1a9435386db095e1bf4370890d0a762fd401e800b00023242009c6b30005003600380230c6e000c0b384b5174a02bc002884d107e130c06e88470a0a0f5c05285390bb61b443028201036e15a2001c0230006019c002800301a6001c01c80230c86045c00481eb0007000c006800f86ce0afc6018802801b20f4001c003002a003400784b105862ee4066400d80061974009834d000a001c01c80230c6e00343cc8019092a07dc4678489095e039c0e28a9d0b1e16542b383d90042007200cc015001a001415f880a801b004c0038023000600e41a684b109120034049849503ee0a140b882a70ace32e415b400d804600e40038003001a18dc258834d092a17742b7801f003214144ef80f708aa00fc10981f88033008c31b80070bba186400f82570ade19bc2d38c6d00a6183c1c38407081e092c04f4015800600e400a800f0962005e42786a900e500560028845002e000c258801500ba31dc64e4017800a21140118637000e000c006834d007200543c2801703862dac03d4017800600e42b281b30ffa0a4c0148838802b140c001400d8cba001c01c803b0c0212c424440038032000c00682c311f50036006800380260d340038039004618dc00187af0036071400b858f002a07dc54e856707b200741dd80218caa14042e087470539007654e8cbf000e00e401180f9099e0ef42f185710f1607640eb82950ca20dd448c4015800e006c00980030046071400b858f0f5e18dc00e8015077619542808619054a04b429a86970eda179c3028564803b0014469800700460f4c29a8c3909fa237c2f688a9006e0dc41d04015800e006c00980030072001401181c5002e163c65f87af0c6e0d3407c84cf003a16541f885650b4e165c33d878b063200544358279064200aa00ec6a3000e008c2c787af000a234c31b84cf053a1ac427e850517e2237c33d85ed049a289445440178006006c00987af003a008c00381c5037e32fc00284d10df61d3c32986f30aca165c13d878b0a1214bc00b8432803b008c00380030072006c25786370e3e127c18c805910d62edc00ac153002a01843c9821d0485006e00180770031000e011864b0026001c31b834d0006071465f82fd0aa600743318493099e163c00d85bb0e021ac45ed824b038d00760e28582802f00040178be08007008c3258013000e18dc00c834d0042007c17e8017099e0afc001850103de1c02001c023000e004c31b801f05fa1ffc325834d002e198c2dd85a7092600e402486010536047c32c86a30e0e1cbc14e85050006006c52780a7056e06cc012400380060dd43c140178046001c31b801f05fa192c25984c10cc2159400b8a65037a01141cc801d04f629ac09685e3064900961c682408043006415f8cce803b001c01180050a0a14bc02686808033006442880230c96004c0038637069a1e1428785b100c60d642db8cdf056a0e640b584308037008c00382fd0c9627c424985bb022500660068850802b05f40c584ab065a01c410d808f0485004e0098019002a0b04009c7bd00360014009884480371ef40418851069a07142b285b10a1d005601c87450875004e2588187040a04e4491820509620b92007c65d000a00e44688165035d003617e803909b500160038435000a003401d802d0072003c21a800d0026001401180db0f1a21bc31b8007007600545f4852710aa195c5b5802100fa0abc363801d00363184339832119e10076011843501b6004c437800f0c6e001c002800d007600e429388550cae1e34010807d17d20abc36386d30a0a1e2c00e829c8043008c21a80db0026358200ac039000a008c21a80db0026220c007800d04e60b643c6886f0c6e001c01d81c517d2009c01281790cda2d2421c84ef012210f42ca80c306ee1b4434f80f900fa1c62009c005001a00e4009889711262a4c25784888027001c21a8005001a00ec01680130046001c21a8005001a00ec06d80150042006200ac023000e10d4002800d0076036c00a80210fa900762f186bc802b0b04009c007086a0014006803b005a008c21a8013001b001c00680b9002a12fc58c895509762ad41bc8bf50e7d0056011800f0c6e001c0068039086a0014071801d002a0dac01880db100202e437a878d0136180c02881730aca103402081bd039a2154021846918e20a4430682c9069e183c2968ca1013100c600a801d0c3e0034011800f0c6e001c21a80db013600c425f816701662c644aa890d1496130c3198379099e0104638867b0d96094c1268251169e183c06f856103490106011800f0c6e001c5b58b650136007421a80db00721afc5a786b0806300c4003800f0046026c00a801d001a18dc002843501b600e405c80510dea05cc2b281b3037a0734020804318e2011c5b282c88087008c0078637000e1bd404d800d02be010a023c01d0ffe0afc00a404186520afc23b82030a3a12ac1a28b628063005400e800500ed00560118603086a0ea441e8785001a001c05c80a1007200740068007001e1ff414980230c6e02e437a80150136001421a80db00a205cc2b281b3005220e432b8b6516d60abc0ad4029868a161c59084b7021e19ac337823902fa039200ec02d00390036011800d086a036c016803100520b0415f87b88063003c006802d000e) (ReplayFast.packedGroup 3 0x1cdc4268b55002a211c238800b162217742b2828b095e18442d989090a6900560118637000e000c36182db038a141404a806f056e18c431989b3025a00fc365400b838a11c40058b108023020c000400b81862e1a000c003000a001c00080d30f321f246688167108a0afc005880a8003190c00180070072008c0008011180e004e39b847b01f9004601c800d800603c4361400b838a046a000c7bd0072004c0018007004602c43c287370002284c42681f70019000601c8003000e1cdc0b380b101de03a417d8785000a1804261800b00020042005c0070006059c01184c3096a102c6168a2b006614242578c71183e)) (q (ReplayFast.packedGroup 2 0xe40118001001a019a001c005108a000c3598001109e008c03380390d52247c00b400180120004437800f001220f4000c0050002001c01a80d2800f190c005800704dd002e00582c10001002e321800b0022220c003c0070072004c01140118626000a005c001000e008c0018039002207143c2831310a2) (ReplayFast.packedGroup 0 0x6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2295883 : (runProg 6 (evenMask 217) (s2295883,get4 s2295883 0) p2295883).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1.H3 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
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
  intro h26 h27 h28 h30 h44 h50 h52 h58 h64 h66 h73 h92 h113 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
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
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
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
  have good : Claims4 f s2295883 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3984,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R (R Z996 u28 28) u52 52) u148 148),(R u101 (R u71 Z2000 71) 101),Z2858⟩,⟨⟨(R u7 Z343 7),Z4076,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1203,Z2261,(R (R Z3236 u64 64) u191 191)⟩,⟨Z594,(R u30 Z1510 30),Z2385,Z3471⟩,⟨Z791,(R (R (R Z1763 u66 66) u97 97) u114 114),Z2680,Z3901⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4003,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1060,Z2056,Z2908⟩,⟨⟨(R Z410 u137 137),Z4107,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1226,(R u37 Z2284 37),Z3299⟩,⟨(R Z674 u142 142),Z1568,Z2427,Z3612⟩,⟨Z811,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u101 Z2736 101),Z3925⟩⟩,⟨⟨⟨Z186,(R Z4039 u27 27),Z186,Z186⟩,(R Z1124 u94 94),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3013 57)⟩,⟨⟨Z479,Z4128,Z479,Z479⟩,(R u92 Z1426 92),Z2343,Z3316⟩,⟨(R u7 Z714 7),Z1594,Z2466,Z3690⟩,⟨(R u50 Z877 50),(R u101 Z1891 101),Z2777,Z3945⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4057,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1172 71),(R Z2218 u105 105),(R u30 Z3178 30)⟩,⟨⟨(R Z545 u73 73),Z4146,(R Z545 u73 73),(R Z545 u73 73)⟩,(R Z1473 u157 157),Z2367,Z3372⟩,⟨Z768,(R u92 Z1650 92),(R u50 Z2560 50),Z3811⟩,⟨Z947,(R u101 Z1934 101),Z2815,Z3965⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z3989,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,(R u92 Z1005 92),Z2026,Z2869⟩,⟨⟨(R u71 Z363 71),Z4082,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1210,Z2265,(R (R Z3258 u123 123) u125 125)⟩,⟨(R Z625 u5 5),(R u30 Z1514 30),Z2392,Z3524⟩,⟨Z797,Z1788,Z2690,Z3907⟩⟩,⟨⟨⟨Z141,Z4008,Z141,Z141⟩,(R Z1075 u69 69),(R u57 Z2067 57),(R u57 Z2919 57)⟩,⟨⟨Z444,Z4112,Z444,Z444⟩,(R u57 (R u26 Z1244 26) 57),(R u101 Z2311 101),Z3303⟩,⟨Z685,Z1580,Z2434,Z3635⟩,⟨(R u65 Z843 65),Z1854,(R u50 Z2754 50),Z3931⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4043 u27 27),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1129,(R Z2165 u105 105),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R (R (R Z491 u66 66) u73 73) u90 90),Z4132,(R (R (R Z491 u66 66) u73 73) u90 90),(R (R (R Z491 u66 66) u73 73) u90 90)⟩,(R u92 Z1430 92),Z2347,Z3321⟩,⟨(R u7 Z725 7),Z1603,Z2474,Z3703⟩,⟨(R u50 (R u26 Z882 26) 50),(R u101 Z1901 101),Z2793,Z3951⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4062,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1182,(R (R Z2222 u105 105) u123 123),(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4151,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2371,Z3385⟩,⟨Z773,(R u37 (R u1 Z1672 1) 37),(R (R (R u50 (R Z2566 u49 49) 50) u58 58) u178 178),Z3820⟩,⟨Z958,(R u101 Z1939 101),Z2830,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3994,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1019,Z2033,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u71 Z368 71),Z4093,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1217,Z2269,(R (R Z3263 u123 123) u125 125)⟩,⟨Z641,(R u30 (R u26 Z1518 26) 30),Z2408,Z3550⟩,⟨Z801,(R Z1814 u97 97),(R Z2697 u114 114),Z3915⟩⟩,⟨⟨⟨Z158,Z4013,Z158,Z158⟩,(R u30 Z1094 30),(R u57 Z2080 57),(R u57 Z2925 57)⟩,⟨⟨(R u26 Z452 26),Z4117,(R u26 Z452 26),(R u26 Z452 26)⟩,(R u30 (R u26 Z1293 26) 30),Z2330,Z3307⟩,⟨(R Z699 u94 94),Z1584,Z2444,Z3651⟩,⟨(R u113 (R u65 Z856 65) 113),Z1867,(R u50 Z2764 50),Z3936⟩⟩,⟨⟨⟨Z293,(R Z4048 u27 27),Z293,Z293⟩,(R u7 Z1143 7),Z2170,(R u57 Z3112 57)⟩,⟨⟨Z500,Z4137,Z500,Z500⟩,(R u92 Z1440 92),Z2354,Z3325⟩,⟨(R u71 Z745 71),(R u30 Z1609 30),Z2484,Z3746⟩,⟨(R (R (R Z914 u66 66) u90 90) u114 114),(R u37 Z1907 37),(R Z2800 u114 114),Z3956⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4067,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1193,Z2253,Z3211⟩,⟨⟨(R u92 Z575 92),Z4160,(R u92 Z575 92),(R u92 Z575 92)⟩,(R u30 (R u26 Z1501 26) 30),Z2375,Z3424⟩,⟨Z777,(R u50 Z1724 50),(R (R (R Z2616 u49 49) u52 52) u179 179),Z3866⟩,⟨Z970,Z1958,Z2837,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3998,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1046 u5 5),Z2052,Z2903⟩,⟨⟨(R u1 Z389 1),Z4101,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1222,Z2275,Z3294⟩,⟨Z653,Z1553,Z2415,Z3604⟩,⟨Z807,Z1825,(R u37 Z2716 37),Z3921⟩⟩,⟨⟨⟨Z162,(R Z4034 u27 27),Z162,Z162⟩,Z1112,Z2126,(R u57 Z3001 57)⟩,⟨⟨(R u26 Z456 26),Z4123,(R u26 Z456 26),(R u26 Z456 26)⟩,(R u92 Z1373 92),Z2336,Z3312⟩,⟨(R Z704 u94 94),Z1589,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3666⟩,⟨(R u26 Z869 26),(R u37 Z1875 37),Z2768,Z3940⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4053,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1163 71),(R (R Z2193 u44 44) u171 171),(R u57 Z3123 57)⟩,⟨⟨Z529,Z4142,Z529,Z529⟩,(R u92 (R Z1446 u90 90) 92),Z2361,Z3352⟩,⟨Z758,(R u92 Z1638 92),(R u121 (R u113 Z2525 113) 121),Z3754⟩,⟨Z924,(R u37 Z1911 37),Z2807,Z3960⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4071,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1199,Z2257,(R (R Z3232 u64 64) u191 191)⟩,⟨⟨(R u92 Z586 92),Z4164,(R u92 Z586 92),(R u92 Z586 92)⟩,(R u30 (R u26 Z1505 26) 30),Z2380,Z3443⟩,⟨Z782,(R u50 Z1732 50),(R u113 Z2633 113),Z3897⟩,⟨Z982,(R u37 (R u7 Z1974 7) 37),Z2850,Z3979⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3985,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u92 Z998 92),Z2011,Z2859⟩,⟨⟨(R u7 Z344 7),Z4077,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1205,Z2262,Z3246⟩,⟨Z599,(R u30 (R u26 Z1511 26) 30),Z2386,Z3500⟩,⟨Z794,Z1765,Z2681,Z3902⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4005,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1064,Z2057,Z2909⟩,⟨⟨Z440,Z4109,Z440,Z440⟩,Z1227,(R u37 Z2290 37),Z3300⟩,⟨Z680,Z1569,Z2430,Z3613⟩,⟨(R u1 Z814 1),Z1846,(R u101 Z2742 101),Z3926⟩⟩,⟨⟨⟨Z187,(R Z4040 u27 27),Z187,Z187⟩,(R Z1126 u94 94),(R (R Z2142 u58 58) u170 170),Z3052⟩,⟨⟨(R (R (R Z487 u66 66) u73 73) u90 90),Z4129,(R (R (R Z487 u66 66) u73 73) u90 90),(R (R (R Z487 u66 66) u73 73) u90 90)⟩,(R u92 Z1427 92),Z2344,Z3317⟩,⟨(R u7 Z716 7),Z1595,Z2469,Z3691⟩,⟨(R u26 Z878 26),(R u101 Z1892 101),Z2781,Z3946⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4058,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1174 71),(R (R Z2219 u105 105) u123 123),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨Z546,Z4148,Z546,Z546⟩,Z1487,Z2368,Z3375⟩,⟨Z769,(R u92 Z1651 92),(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z3813⟩,⟨Z948,(R u101 Z1936 101),Z2817,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3990,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u92 Z1010 92),Z2028,Z2875⟩,⟨⟨(R u71 Z365 71),Z4085,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1212,Z2266,(R (R Z3259 u123 123) u125 125)⟩,⟨Z628,(R u30 Z1515 30),Z2394,Z3545⟩,⟨Z798,Z1791,Z2691,Z3908⟩⟩,⟨⟨⟨Z152,Z4009,Z152,Z152⟩,Z1076,(R u57 Z2070 57),(R u57 Z2921 57)⟩,⟨⟨Z447,Z4113,Z447,Z447⟩,(R u57 (R u26 Z1245 26) 57),(R u101 Z2317 101),Z3304⟩,⟨Z687,Z1581,Z2435,Z3642⟩,⟨(R u113 (R u65 Z847 65) 113),Z1857,Z2755,Z3932⟩⟩,⟨⟨⟨Z287,(R Z4045 u27 27),Z287,Z287⟩,(R u7 Z1135 7),(R (R Z2166 u105 105) u122 122),(R u57 Z3106 57)⟩,⟨⟨Z493,Z4133,Z493,Z493⟩,(R u92 Z1437 92),Z2348,Z3322⟩,⟨(R u71 Z739 71),Z1604,Z2480,Z3706⟩,⟨(R u50 Z883 50),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2794,Z3952⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4063,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1187,Z2250,(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4152,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R (R Z1497 u94 94) u125 125),Z2372,Z3386⟩,⟨Z774,(R u37 (R u1 Z1677 1) 37),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3823⟩,⟨Z961,(R u101 Z1940 101),Z2832,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3995,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1023,Z2034,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u71 Z369 71),Z4095,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1219,Z2270,Z3291⟩,⟨(R (R Z647 u69 69) u73 73),(R u30 (R u26 Z1519 26) 30),Z2409,Z3601⟩,⟨Z802,(R Z1817 u97 97),(R Z2699 u114 114),Z3916⟩⟩,⟨⟨⟨Z159,Z4014,Z159,Z159⟩,Z1105,Z2086,(R u57 Z2928 57)⟩,⟨⟨Z453,Z4118,Z453,Z453⟩,(R u30 (R u26 Z1294 26) 30),Z2332,Z3308⟩,⟨(R Z701 u94 94),Z1585,Z2450,Z3661⟩,⟨Z864,Z1868,(R u50 Z2765 50),Z3937⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z4049 u27 27),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u7 Z1146 7),Z2183,(R u57 Z3116 57)⟩,⟨⟨(R Z514 u27 27),Z4138,(R Z514 u27 27),(R Z514 u27 27)⟩,(R u92 (R Z1441 u90 90) 92),Z2356,Z3327⟩,⟨(R u71 Z746 71),(R u30 Z1620 30),Z2485,Z3749⟩,⟨Z917,(R u37 Z1908 37),(R Z2802 u114 114),Z3957⟩⟩,⟨⟨⟨Z334,Z4068,Z334,Z334⟩,Z1195,Z2254,Z3226⟩,⟨⟨Z576,Z4161,Z576,Z576⟩,(R u30 Z1502 30),Z2376,Z3425⟩,⟨Z778,(R u50 Z1726 50),(R (R (R Z2618 u49 49) u52 52) u179 179),Z3868⟩,⟨Z971,(R u37 (R u7 Z1962 7) 37),Z2839,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4000 u27 27),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1051,Z2053,Z2904⟩,⟨⟨(R u1 Z392 1),Z4104,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1223,Z2276,Z3295⟩,⟨(R u30 Z664 30),Z1557,Z2418,Z3608⟩,⟨Z808,Z1831,(R (R Z2722 u49 49) u181 181),Z3922⟩⟩,⟨⟨⟨Z163,(R Z4035 u27 27),Z163,Z163⟩,Z1118,Z2135,(R u57 Z3002 57)⟩,⟨⟨Z458,Z4124,Z458,Z458⟩,(R u92 Z1375 92),Z2340,Z3313⟩,⟨Z705,Z1590,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3668⟩,⟨(R u50 Z871 50),(R u37 Z1885 37),(R u50 Z2770 50),Z3941⟩⟩,⟨⟨⟨(R u7 Z312 7),Z4054,(R u7 Z312 7),(R u7 Z312 7)⟩,(R u71 Z1167 71),(R (R Z2194 u44 44) u171 171),(R u57 Z3124 57)⟩,⟨⟨Z538,Z4143,Z538,Z538⟩,Z1447,Z2362,Z3353⟩,⟨Z762,(R u92 Z1639 92),(R u121 (R u113 Z2529 113) 121),Z3756⟩,⟨(R Z938 u27 27),(R u37 Z1913 37),Z2808,Z3961⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4072,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1200,Z2258,(R (R Z3233 u64 64) u191 191)⟩,⟨⟨(R u92 Z588 92),Z4165,(R u92 Z588 92),(R u92 Z588 92)⟩,(R u30 (R u26 Z1506 26) 30),Z2381,Z3445⟩,⟨Z785,Z1734,(R Z2645 u123 123),Z3898⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),(R u101 (R u71 Z1988 71) 101),Z2853,Z3980⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3987,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u92 Z1001 92),Z2022,Z2862⟩,⟨⟨(R u71 Z361 71),Z4078,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1206,Z2263,Z3247⟩,⟨(R Z620 u5 5),(R u30 (R u26 Z1512 26) 30),Z2388,Z3501⟩,⟨Z795,Z1773,Z2682,(R Z3905 u27 27)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4006,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1067,Z2059,Z2910⟩,⟨⟨Z441,Z4110,Z441,Z441⟩,Z1228,(R Z2299 u173 173),Z3301⟩,⟨Z682,(R Z1574 u27 27),Z2432,Z3632⟩,⟨(R (R Z833 u49 49) u145 145),Z1848,(R u113 (R u101 Z2745 101) 113),Z3929⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z4041 u27 27),(R Z188 u66 66),(R Z188 u66 66)⟩,(R Z1127 u94 94),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u92 Z3096 92)⟩,⟨⟨(R (R Z489 u73 73) u90 90),Z4130,(R (R Z489 u73 73) u90 90),(R (R Z489 u73 73) u90 90)⟩,(R u92 Z1428 92),Z2345,Z3318⟩,⟨(R u7 Z722 7),Z1597,Z2470,Z3696⟩,⟨(R u50 (R u26 Z879 26) 50),(R u101 Z1895 101),Z2783,Z3948⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4060,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1175 71),(R (R Z2220 u105 105) u123 123),Z3198⟩,⟨⟨Z548,Z4149,Z548,Z548⟩,(R (R Z1494 u89 89) u94 94),Z2369,Z3382⟩,⟨Z770,(R Z1656 u94 94),(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),Z3816⟩,⟨Z952,(R u101 Z1937 101),Z2824,Z3968⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3991,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u92 Z1011 92),Z2029,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u71 Z366 71),Z4087,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1213,Z2267,(R (R Z3260 u123 123) u125 125)⟩,⟨Z629,(R u30 Z1516 30),Z2401,Z3546⟩,⟨Z799,Z1799,Z2692,Z3909⟩⟩,⟨⟨⟨Z153,Z4010,Z153,Z153⟩,(R u30 Z1087 30),(R u57 Z2074 57),(R u57 Z2922 57)⟩,⟨⟨(R u26 Z450 26),Z4115,(R u26 Z450 26),(R u26 Z450 26)⟩,(R u57 Z1253 57),(R (R Z2325 u105 105) u125 125),Z3305⟩,⟨Z693,Z1582,Z2437,Z3644⟩,⟨(R u65 Z849 65),Z1865,(R u50 Z2758 50),Z3934⟩⟩,⟨⟨⟨Z288,(R Z4046 u27 27),Z288,Z288⟩,(R u7 Z1137 7),(R (R Z2167 u105 105) u122 122),(R u57 Z3110 57)⟩,⟨⟨Z494,Z4135,Z494,Z494⟩,(R u92 Z1438 92),Z2351,Z3323⟩,⟨(R u71 Z740 71),Z1606,Z2482,Z3742⟩,⟨(R u50 (R u26 Z884 26) 50),Z1905,Z2795,Z3953⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4064,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1189,Z2251,(R (R Z3208 u94 94) u125 125)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4158,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2373,Z3388⟩,⟨Z775,Z1712,Z2594,Z3825⟩,⟨Z964,(R u101 Z1941 101),Z2833,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3996,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1028,Z2049,Z2886⟩,⟨⟨(R u71 Z370 71),Z4097,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1220,Z2272,Z3292⟩,⟨(R (R Z651 u69 69) u73 73),(R u30 Z1520 30),Z2411,Z3602⟩,⟨Z803,Z1818,Z2700,Z3918⟩⟩,⟨⟨⟨Z160,Z4015,Z160,Z160⟩,Z1106,Z2117,(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u185 185)⟩,⟨⟨(R u26 Z454 26),Z4119,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u30 (R u26 Z1305 26) 30),Z2333,Z3309⟩,⟨(R Z702 u94 94),Z1586,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3663⟩,⟨(R u26 Z866 26),Z1869,(R u50 Z2766 50),Z3938⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4050,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u7 Z1148 7),Z2185,(R u57 Z3117 57)⟩,⟨⟨(R Z519 u27 27),Z4139,(R Z519 u27 27),(R Z519 u27 27)⟩,(R u92 (R Z1442 u90 90) 92),Z2358,Z3328⟩,⟨(R u71 Z749 71),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2486,Z3752⟩,⟨Z918,(R u37 Z1909 37),(R Z2804 u114 114),Z3958⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4069,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1197,Z2255,Z3227⟩,⟨⟨(R u92 Z578 92),Z4162,(R u92 Z578 92),(R u92 Z578 92)⟩,(R u30 Z1503 30),Z2377,Z3427⟩,⟨Z779,(R u50 Z1728 50),(R u113 Z2623 113),Z3895⟩,⟨Z973,(R u37 (R u7 Z1971 7) 37),Z2841,Z3977⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4001,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1054,Z2054,Z2906⟩,⟨⟨(R u1 Z401 1),Z4105,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1224,(R u37 Z2278 37),Z3297⟩,⟨(R u30 Z668 30),Z1562,Z2420,Z3609⟩,⟨Z809,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u101 Z2729 101),Z3923⟩⟩,⟨⟨⟨Z164,(R Z4036 u27 27),Z164,Z164⟩,Z1121,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3010 57)⟩,⟨⟨(R u26 Z459 26),Z4125,(R u26 Z459 26),(R u26 Z459 26)⟩,(R (R Z1393 u89 89) u123 123),Z2341,Z3314⟩,⟨(R u7 Z710 7),Z1591,Z2463,Z3670⟩,⟨(R u50 (R u26 Z873 26) 50),(R u37 (R Z1888 u5 5) 37),(R u50 Z2771 50),(R Z3943 u27 27)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4055,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1169 71),(R (R Z2195 u44 44) u171 171),Z3158⟩,⟨⟨(R Z540 u73 73),Z4144,(R Z540 u73 73),(R Z540 u73 73)⟩,(R u30 Z1456 30),Z2365,Z3355⟩,⟨Z764,Z1642,(R u121 (R u113 Z2532 113) 121),Z3757⟩,⟨(R Z943 u27 27),(R u101 Z1932 101),Z2811,(R Z3963 u27 27)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4074,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1201,Z2259,(R (R Z3234 u64 64) u191 191)⟩,⟨⟨(R u92 Z591 92),Z4166,(R u92 Z591 92),(R u92 Z591 92)⟩,(R u30 (R u26 Z1507 26) 30),Z2382,Z3446⟩,⟨Z787,Z1749,Z2678,Z3899⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),(R u101 (R u71 Z1997 71) 101),Z2855,(R Z3982 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3988,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u92 Z1004 92),Z2025,Z2863⟩,⟨⟨(R u71 Z362 71),Z4079,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1209,Z2264,Z3257⟩,⟨(R Z621 u5 5),(R u30 (R u26 Z1513 26) 30),Z2389,Z3506⟩,⟨Z796,Z1787,Z2683,(R Z3906 u27 27)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4007,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1072 u69 69),Z2061,Z2911⟩,⟨⟨(R u26 Z443 26),Z4111,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u57 (R u26 Z1242 26) 57),(R u101 Z2304 101),Z3302⟩,⟨Z683,(R Z1579 u27 27),Z2433,Z3633⟩,⟨(R u65 Z840 65),Z1851,Z2753,Z3930⟩⟩,⟨⟨⟨Z247,(R Z4042 u27 27),Z247,Z247⟩,(R Z1128 u94 94),(R (R Z2164 u105 105) u122 122),(R u92 Z3097 92)⟩,⟨⟨(R (R (R Z490 u66 66) u73 73) u90 90),Z4131,(R (R (R Z490 u66 66) u73 73) u90 90),(R (R (R Z490 u66 66) u73 73) u90 90)⟩,(R u92 Z1429 92),Z2346,Z3319⟩,⟨(R u7 Z723 7),Z1598,Z2471,Z3701⟩,⟨(R u50 Z880 50),(R u101 Z1896 101),Z2788,Z3950⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4061,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1177,(R Z2221 u123 123),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z557,Z4150,Z557,Z557⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2370,Z3384⟩,⟨Z771,(R u37 (R u1 Z1666 1) 37),(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z3818⟩,⟨Z954,(R u101 Z1938 101),Z2829,Z3969⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3992,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u92 Z1016 92),Z2031,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u71 Z367 71),Z4089,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1215,Z2268,(R Z3262 u123 123)⟩,⟨Z635,(R u30 (R u26 Z1517 26) 30),Z2404,Z3547⟩,⟨Z800,(R Z1813 u97 97),Z2693,Z3910⟩⟩,⟨⟨⟨Z155,Z4012,Z155,Z155⟩,(R u30 Z1091 30),(R u57 Z2076 57),(R u57 Z2924 57)⟩,⟨⟨Z451,Z4116,Z451,Z451⟩,(R u57 Z1254 57),Z2329,Z3306⟩,⟨Z696,Z1583,Z2439,Z3645⟩,⟨(R u113 (R u65 Z853 65) 113),Z1866,(R u50 Z2760 50),Z3935⟩⟩,⟨⟨⟨Z289,(R Z4047 u27 27),Z289,Z289⟩,(R u7 Z1139 7),(R (R Z2168 u105 105) u122 122),(R u57 Z3111 57)⟩,⟨⟨Z497,Z4136,Z497,Z497⟩,(R u92 Z1439 92),Z2353,Z3324⟩,⟨(R u71 Z742 71),(R u30 Z1608 30),Z2483,Z3745⟩,⟨Z891,(R u37 Z1906 37),Z2799,Z3955⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4065,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1191,Z2252,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4159,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R (R Z1499 u89 89) u125 125),Z2374,Z3390⟩,⟨Z776,Z1723,(R (R (R Z2615 u49 49) u52 52) u179 179),Z3854⟩,⟨Z966,Z1957,Z2834,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3997,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1044 u5 5),Z2051,Z2889⟩,⟨⟨Z386,Z4099,Z386,Z386⟩,Z1221,Z2273,Z3293⟩,⟨Z652,(R u30 Z1524 30),Z2414,Z3603⟩,⟨Z804,Z1819,(R u37 Z2703 37),Z3920⟩⟩,⟨⟨⟨Z161,Z4016,Z161,Z161⟩,Z1108,Z2122,(R u57 Z3000 57)⟩,⟨⟨Z455,Z4122,Z455,Z455⟩,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2335,Z3310⟩,⟨(R Z703 u94 94),Z1588,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3665⟩,⟨(R u50 Z868 50),Z1870,Z2767,Z3939⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4051,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u7 Z1149 7),(R (R Z2191 u44 44) u171 171),(R u57 Z3118 57)⟩,⟨⟨Z525,Z4140,Z525,Z525⟩,(R u92 (R Z1444 u90 90) 92),Z2359,Z3351⟩,⟨(R u71 Z751 71),(R u92 Z1637 92),Z2487,Z3753⟩,⟨Z921,(R u37 Z1910 37),Z2806,Z3959⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4070,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1198,Z2256,Z3230⟩,⟨⟨(R u92 Z582 92),Z4163,(R u92 Z582 92),(R u92 Z582 92)⟩,(R u30 Z1504 30),Z2378,Z3430⟩,⟨Z780,(R u50 Z1729 50),(R u113 Z2632 113),Z3896⟩,⟨Z976,(R u37 (R u7 Z1973 7) 37),Z2843,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4002,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1058,Z2055,Z2907⟩,⟨⟨(R u1 Z402 1),Z4106,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1225,(R u37 Z2281 37),Z3298⟩,⟨(R u30 Z671 30),Z1563,Z2424,Z3610⟩,⟨Z810,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u113 (R u101 Z2732 101) 113),Z3924⟩⟩,⟨⟨⟨Z185,(R Z4038 u27 27),Z185,Z185⟩,(R Z1123 u94 94),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3011 57)⟩,⟨⟨(R u26 Z460 26),Z4127,(R u26 Z460 26),(R u26 Z460 26)⟩,(R u92 Z1425 92),Z2342,Z3315⟩,⟨(R u7 Z713 7),Z1592,Z2464,Z3689⟩,⟨(R u26 Z875 26),(R u101 Z1889 101),(R u50 Z2772 50),Z3944⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4056,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1171 71),(R (R Z2217 u105 105) u123 123),(R u30 Z3168 30)⟩,⟨⟨(R Z541 u73 73),Z4145,(R Z541 u73 73),(R Z541 u73 73)⟩,(R u30 Z1457 30),Z2366,Z3359⟩,⟨Z765,(R u92 Z1649 92),(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3810⟩,⟨Z945,(R u101 Z1933 101),Z2813,Z3964⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4075,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1202,Z2260,(R (R Z3235 u64 64) u191 191)⟩,⟨⟨(R u92 Z592 92),Z4167,(R u92 Z592 92),(R u92 Z592 92)⟩,(R u30 Z1509 30),Z2383,Z3469⟩,⟨Z788,(R (R (R Z1761 u66 66) u97 97) u114 114),Z2679,Z3900⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),(R u101 (R u71 Z1999 71) 101),Z2856,Z3983⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2295883 ok2295883)
