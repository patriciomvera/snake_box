import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2327664 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 1105999) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 24741763391493) (lf 125907571875973) (lf 7315742765)) (node (node (lf 1302673) (lf 13087637548) (lf 1302673) (lf 1302673)) (lf 10994736881380318609451) (lf 778319) (lf 1024123)) (node (node (lf 30238247673875) (lf 1884355) (lf 30238247673875) (lf 30238247673875)) (lf 1466419) (lf 104576584825608357357961242) (lf 3490073)) (node (lf 2080595991) (lf 8389091357) (lf 7181475939) (lf 3408225))) (node (node (node (lf 11074084997) (lf 102264782405656) (lf 11074084997) (lf 11074084997)) (lf 99517145063557) (lf 99135754527527676485861384) (lf 1135037413930598572)) (node (node (lf 10805715085) (lf 13893009460) (lf 10805715085) (lf 10805715085)) (lf 130303739125901) (lf 123709085524113) (lf 141304224653533)) (node (node (lf 18143619768329) (lf 1884239) (lf 18143619768329) (lf 18143619768329)) (lf 12550824099) (lf 123709890977949) (lf 3391797)) (node (lf 1318945) (lf 4362592287) (lf 13134550210374361710628) (lf 3441009))) (node (node (node (lf 1368199) (lf 102265050841116) (lf 1368199) (lf 1368199)) (lf 10846892702916925472774) (lf 8560262142083443753096) (lf 1657385143260282928)) (node (node (lf 14161191059) (lf 16644489270) (lf 14161191059) (lf 14161191059)) (lf 11879702695) (lf 14832836757) (lf 141303956119745)) (node (lf 972865490711134344) (lf 1396149973036711958) (lf 6510338139) (lf 3440961)) (node (lf 106113677910173) (lf 860289795624386718) (lf 9076870068535266394310) (lf 3473789))) (node (node (node (lf 110511187435657) (lf 105564391079976) (lf 110511187435657) (lf 110511187435657)) (lf 26940786663433) (lf 7315497029) (lf 2056371)) (node (node (lf 10268876947) (lf 12885549120) (lf 10268876947) (lf 10268876947)) (lf 3288702993) (lf 6510288921) (lf 3547567)) (node (lf 88521223397517) (lf 138001528610971) (lf 12986944728738600517664) (lf 3195211)) (node (lf 1335331) (lf 565315) (lf 128108608430249) (lf 11543085063)))) (node (node (node (node (lf 1597573) (lf 15301927012) (lf 1597573) (lf 1597573)) (lf 55528088969221) (lf 8412634141899923931268) (lf 8389501005)) (node (node (lf 1433735) (lf 123156845821996) (lf 1433735) (lf 1433735)) (lf 129204227498147) (lf 1827023) (lf 1007707)) (node (node (lf 3691192343) (lf 16913031292) (lf 3691192343) (lf 3691192343)) (lf 3557187603) (lf 14967070875) (lf 3359011)) (node (lf 6375858207) (lf 4362444829) (lf 15369789603) (lf 3514795))) (node (node (node (lf 13221601413) (lf 109961363914776) (lf 13221601413) (lf 13221601413)) (lf 125906229502117) (lf 128107132035271) (lf 1957999)) (node (node (lf 11879456905) (lf 16644472884) (lf 11879456905) (lf 11879456905)) (lf 130303739076749) (lf 1728595) (lf 139105000063196)) (node (node (lf 84628054144109948558278664) (lf 16912449615) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 3557072917) (lf 15101305037) (lf 3522869)) (node (lf 53330676293663) (lf 4228309039) (lf 130307766132933) (lf 3539313))) (node (node (node (lf 22541666164741) (lf 109961632350236) (lf 22541666164741) (lf 22541666164741)) (lf 127004935774371) (lf 1794253) (lf 1007699)) (node (node (lf 14161240211) (lf 13087752250) (lf 14161240211) (lf 14161240211)) (lf 12819226795) (lf 120960776290452) (lf 141303889002688)) (node (lf 102814874558611) (lf 105015642841239) (lf 6510338079) (lf 3547567)) (node (lf 88521223381137) (lf 35738356162593) (lf 9076870068535266164902) (lf 3383707))) (node (node (node (lf 7379382255801213173892) (lf 11274936360) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 10920940888539839889416) (lf 15906513101) (lf 1126035161941164210)) (node (node (lf 86321931657349) (lf 15436611648) (lf 86321931657349) (lf 86321931657349)) (lf 4362477585) (lf 16711950553) (lf 3244303)) (node (lf 121506572230797) (lf 1126004372998013082) (lf 141302345490649) (lf 3342667)) (node (lf 11476967587) (lf 1614019) (lf 1049465172316979368) (lf 12214255623)))) (node (node (node (node (lf 1597587) (lf 2031751) (lf 1597587) (lf 1597587)) (lf 99517145063587) (lf 8486430125394151096454) (lf 139104127639781)) (node (node (lf 927837191354318982) (lf 138550008840236) (lf 927837191354318982) (lf 927837191354318982)) (lf 129205167022243) (lf 6510223437) (lf 16980598971)) (node (node (lf 87421443301523) (lf 125357748158536) (lf 87421443301523) (lf 87421443301523)) (lf 3959840803) (lf 53332555816989) (lf 3408169)) (node (lf 12819112095) (lf 8389042221) (lf 8634112179769926238370) (lf 3424613))) (node (node (node (lf 7231862348606289805445) (lf 125354526933016) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8412526040113757855906) (lf 128107668906181) (lf 131407411994799)) (node (node (lf 14027202705) (lf 12214362166) (lf 14027202705) (lf 14027202705)) (lf 1062946280693907596) (lf 1728659) (lf 7449862207)) (node (node (lf 10330573015638421438472) (lf 16644833376) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 12148162708) (lf 123709890863261) (lf 3473719)) (node (lf 53330676293661) (lf 106115691405487) (lf 1062977070778040516) (lf 3252619))) (node (node (node (lf 40133852274697) (lf 125354795368476) (lf 40133852274697) (lf 40133852274697)) (lf 127005875298467) (lf 1794243) (lf 679987)) (node (node (lf 29138736029715) (lf 123157785346106) (lf 29138736029715) (lf 29138736029715)) (lf 16040583343) (lf 6376022087) (lf 3227907)) (node (lf 120409073868947) (lf 1107989974220161190) (lf 123160269275294) (lf 3342663)) (node (lf 123705863938193) (lf 141300197630113) (lf 7047258153) (lf 3506559))) (node (node (node (lf 86321394720901) (lf 15436415016) (lf 86321394720901) (lf 86321394720901)) (lf 128104447402121) (lf 13758931085) (lf 141303956299993)) (node (node (lf 10268876933) (lf 13423370312) (lf 10268876933) (lf 10268876933)) (lf 106114751783081) (lf 16711884953) (lf 3490067)) (node (lf 990879889489084564) (lf 4362559533) (lf 141302345441441) (lf 3424599)) (node (lf 12013854883) (lf 1613893) (lf 15906726115) (lf 12885426183)))) (node (node (node (node (lf 4630683653) (lf 92369177608216) (lf 4630683653) (lf 4630683653)) (lf 125906229436579) (lf 57729259987013) (lf 139104127590573)) (node (node (lf 3288604689) (lf 12080144436) (lf 3288604689) (lf 3288604689)) (lf 1417261) (lf 5436416017) (lf 2072701)) (node (node (lf 819742003801809030) (lf 15033172047) (lf 819742003801809030) (lf 819742003801809030)) (lf 12148170899) (lf 12839366271999406604316) (lf 3522857)) (node (lf 14966579355) (lf 1564735) (lf 55531981545509) (lf 3178861))) (node (node (node (lf 319495) (lf 92369446043676) (lf 319495) (lf 319495)) (lf 8412526040113757855876) (lf 7969930299079227113608) (lf 7449747505)) (node (node (lf 82814444134824463330082835) (lf 13893025846) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7449485359) (lf 14832787653) (lf 210014103650366)) (node (node (lf 720660063086346376) (lf 138553766936676) (lf 720660063086346376) (lf 720660063086346376)) (lf 1499191) (lf 16980353181) (lf 3277119)) (node (lf 53330676293649) (lf 105015911309487) (lf 1062977070777794724) (lf 3375485))) (node (node (node (lf 92918464454789) (lf 94569274638376) (lf 92918464454789) (lf 92918464454789)) (lf 8486322024707295297670) (lf 1679437) (lf 2023635)) (node (node (lf 10182728842672787832836) (lf 138550948364346) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 3288719401) (lf 1540279456575832086) (lf 3350935)) (node (lf 18143888236565) (lf 9076653868811560468630) (lf 53332690051105) (lf 3457353)) (node (lf 123708011454609) (lf 1153027620231053472) (lf 128108608659657) (lf 10469212167))) (node (node (node (lf 918820095555379332) (lf 100067101294636) (lf 918820095555379332) (lf 918820095555379332)) (lf 8560081976655523119240) (lf 8707854109071898083468) (lf 140754200477912)) (node (node (lf 12147990677) (lf 15033983072) (lf 12147990677) (lf 12147990677)) (lf 106114751733905) (lf 1117015867454455960) (lf 3375385)) (node (lf 1302559) (lf 3959857181) (lf 9445746397716005126304) (lf 3178845)) (node (lf 29139809902627) (lf 11953940561512599404548) (lf 16040943787) (lf 1597575))))) (node (node (node (node (node (lf 1106053) (lf 1695879) (lf 1106053) (lf 1106053)) (lf 55528357437477) (lf 15369609413) (lf 8389501029)) (node (node (lf 1433745) (lf 109962706092076) (lf 1433745) (lf 1433745)) (lf 102816082665643) (lf 909391) (lf 8389615723)) (node (node (lf 1677910035) (lf 2031683) (lf 1677910035) (lf 1677910035)) (lf 3691421747) (lf 14832853203) (lf 3522841)) (node (lf 6375596059) (lf 4362510381) (lf 6778806307) (lf 3440993))) (node (node (node (lf 13221568645) (lf 105563317338136) (lf 13221568645) (lf 13221568645)) (lf 125906229469349) (lf 119310502125765) (lf 1067481769849749676)) (node (node (lf 11879456909) (lf 123157382692916) (lf 11879456909) (lf 11879456909)) (lf 97318390243469) (lf 1008921229322191048) (lf 1153060609606910172)) (node (node (lf 18143619751945) (lf 1884367) (lf 18143619751945) (lf 18143619751945)) (lf 12550824083) (lf 16980353243) (lf 3424565)) (node (lf 53328528793629) (lf 4228341815) (lf 13134568224772871192612) (lf 3457393))) (node (node (node (lf 1630343) (lf 105563585773596) (lf 1630343) (lf 1630343)) (lf 10846928735012479320070) (lf 12175328519692063703106) (lf 1657385142991847472)) (node (node (lf 10403111059) (lf 138550679928886) (lf 10403111059) (lf 10403111059)) (lf 12819243183) (lf 14564237461) (lf 141304157634784)) (node (lf 972865490711117960) (lf 1396146124410372118) (lf 6510338139) (lf 3473729)) (node (lf 123705863954589) (lf 1581121) (lf 9076870068535266394278) (lf 3506557))) (node (node (node (lf 110512261177481) (lf 11274838056) (lf 110512261177481) (lf 110512261177481)) (lf 10920688686960707141640) (lf 7315628109) (lf 1859795)) (node (node (lf 99516339626131) (lf 13893107776) (lf 99516339626131) (lf 99516339626131)) (lf 35737416572945) (lf 5973286937) (lf 3383707)) (node (lf 121506840682651) (lf 855786745484361882) (lf 12986944728738600452128) (lf 3244363)) (node (lf 2617548835) (lf 581699) (lf 136904835899593) (lf 11543830572)))) (node (node (node (node (lf 1204359) (lf 1884167) (lf 1204359) (lf 1204359)) (lf 55528894341157) (lf 1630279) (lf 8389500973)) (node (node (lf 1433759) (lf 125355869110316) (lf 1433759) (lf 1433759)) (lf 129205167038635) (lf 1958095) (lf 1007675)) (node (node (lf 3691175955) (lf 13422420040) (lf 3691175955) (lf 3691175955)) (lf 3959873587) (lf 9224371956933029675162) (lf 3211559)) (node (lf 86441664369572614550798358) (lf 8389140525) (lf 15772475619) (lf 3539297))) (node (node (node (lf 11074183301) (lf 10201194520) (lf 11074183301) (lf 11074183301)) (lf 125905692565637) (lf 128107668906183) (lf 909419)) (node (node (lf 14026940553) (lf 138550545711156) (lf 14026940553) (lf 14026940553)) (lf 792728653582860428) (lf 745555) (lf 140754468831452)) (node (node (lf 10330573015638421454868) (lf 16913129596) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 1387137825643986964) (lf 16980386013) (lf 3359031)) (node (lf 35736342732825) (lf 4228309023) (lf 130307766132901) (lf 3359091))) (node (node (node (lf 40133852209157) (lf 10469629980) (lf 40133852209157) (lf 40133852209157)) (lf 100617059377319) (lf 1925325) (lf 1007667)) (node (node (lf 7748434236364146507923) (lf 109963645616186) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040452267) (lf 118761350267028) (lf 3162371)) (node (lf 120407060603027) (lf 105015642742935) (lf 778331) (lf 3178821)) (node (lf 106113677893785) (lf 1441187619047604256) (lf 9076870067985174806694) (lf 3408255))) (node (node (node (lf 7379454313395251101828) (lf 13892911144) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 10920940892388331929608) (lf 14027432077) (lf 16712130791)) (node (node (lf 99516339658901) (lf 16644571200) (lf 99516339658901) (lf 99516339658901)) (lf 91880723694654925561987088) (lf 15101272217) (lf 3260687)) (node (lf 121506840682645) (lf 1126002723126591642) (lf 141302345474265) (lf 3244369)) (node (lf 12013838499) (lf 1630403) (lf 1117020815994978472) (lf 12214919222)))) (node (node (node (node (lf 1597603) (lf 16912449543) (lf 1597603) (lf 1597603)) (lf 125905424130211) (lf 1035941177349128326) (lf 130307900350637)) (node (node (lf 1187857) (lf 100067638165556) (lf 1187857) (lf 1187857)) (lf 1053937981860438178) (lf 5436448785) (lf 16846250171)) (node (node (lf 100615582834835) (lf 15436677192) (lf 100615582834835) (lf 100615582834835)) (lf 12282405043) (lf 68725987057741) (lf 3424553)) (node (lf 14966595743) (lf 8389042205) (lf 1876069) (lf 3457381))) (node (node (node (lf 1105927) (lf 15436283928) (lf 1105927) (lf 1105927)) (lf 8412490009117514285188) (lf 128106595131529) (lf 131407344681134)) (node (node (lf 7674638256168252833928) (lf 13087719478) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1062944631225090188) (lf 14698569875) (lf 210014909087838)) (node (node (lf 88520954929301) (lf 138553498501216) (lf 88520954929301) (lf 88520954929301)) (lf 99517749035156) (lf 139103322218653) (lf 3506487)) (node (lf 35736342700049) (lf 106115691405471) (lf 1062977070778040484) (lf 3449251))) (node (node (node (lf 40134926016521) (lf 15436316700) (lf 40134926016521) (lf 40134926016521)) (lf 127005875364007) (lf 1925315) (lf 1666398938913718322)) (node (node (lf 15944596496389) (lf 125356808634426) (lf 15944596496389) (lf 15944596496389)) (lf 1450033) (lf 5570617367) (lf 3252619)) (node (lf 981871590655615122) (lf 1107989974220161174) (lf 122610177917086) (lf 3375433)) (node (lf 123708011454621) (lf 106115624206496) (lf 57731139051561) (lf 3539327))) (node (node (node (lf 95118293082253) (lf 16644374568) (lf 95118293082253) (lf 95118293082253)) (lf 128104447385737) (lf 15906611405) (lf 141303956185305)) (node (node (lf 12147957909) (lf 1695811) (lf 12147957909) (lf 12147957909)) (lf 106114751766697) (lf 136904298930377) (lf 3178773)) (node (lf 990879889489084556) (lf 4362559517) (lf 9445746397716005191888) (lf 3490135)) (node (lf 8338730055520019054755) (lf 55530505183301) (lf 16846266603) (lf 12886007872)))) (node (node (node (node (lf 4630814725) (lf 94568200896536) (lf 4630814725) (lf 4630814725)) (lf 99517413531813) (lf 40136939708425) (lf 130307497500845)) (node (node (lf 5436088337) (lf 13087703092) (lf 5436088337) (lf 5436088337)) (lf 97318390292621) (lf 6510223377) (lf 8389501021)) (node (node (lf 819742003734659206) (lf 15034081376) (lf 819742003734659206) (lf 819742003734659206)) (lf 12550856883) (lf 12839492372788972978204) (lf 3309867)) (node (lf 12819095703) (lf 4362592315) (lf 59930162274341) (lf 3285391))) (node (node (node (lf 581639) (lf 94568469331996) (lf 581639) (lf 581639)) (lf 1368103) (lf 8560226109437932765320) (lf 7315529777)) (node (node (lf 10134659219) (lf 123157516910646) (lf 10134659219) (lf 10134659219)) (lf 7449468967) (lf 14832787605) (lf 141304224751841)) (node (node (lf 7969714099905612644488) (lf 2031846) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 34638307680295) (lf 139103053652125) (lf 3350935)) (node (lf 87045020344130017658339344) (lf 105015911309471) (lf 128108608643239) (lf 3391869))) (node (node (node (lf 92919001325701) (lf 98967321215016) (lf 92919001325701) (lf 92919001325701)) (lf 1384489) (lf 5436448837) (lf 2023603)) (node (node (lf 10182836931262867980292) (lf 12885450816) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 4362477615) (lf 1540282755513368598) (lf 3449251)) (node (lf 2214830101) (lf 1531963) (lf 53332555735073) (lf 3490121)) (node (lf 7084274890716363292816) (lf 1153027620231053472) (lf 128108608659625) (lf 10470088732))) (node (node (node (lf 918828891648401540) (lf 102266124582956) (lf 918828891648401540) (lf 918828891648401540)) (lf 1044928033423917192) (lf 1695823) (lf 136905708339416)) (node (node (lf 12147925125) (lf 15301640259) (lf 12147925125) (lf 12147925125)) (lf 797232803100295312) (lf 6376104027) (lf 3408153)) (node (lf 2214846487) (lf 8389091381) (lf 9445746397715736690848) (lf 3277149)) (node (lf 55528088969251) (lf 13758963909) (lf 9224444023324234498218) (lf 13422362631))))) (node (node (node (node (node (lf 1204357) (lf 15033171975) (lf 1204357) (lf 1204357)) (lf 29139809902597) (lf 13758931077) (lf 7315693645)) (node (node (lf 1695889) (lf 11543371820) (lf 1695889) (lf 1695889)) (lf 129204361732267) (lf 1712335) (lf 8389615707)) (node (node (lf 30238650343447) (lf 2031811) (lf 30238650343447) (lf 30238650343447)) (lf 3959857203) (lf 16846135515) (lf 3522847)) (node (lf 4228112407) (lf 4362510365) (lf 15504023779) (lf 3473761))) (node (node (node (lf 10000375941) (lf 10201096216) (lf 10000375941) (lf 10000375941)) (lf 125905424130181) (lf 128106595147973) (lf 1135037413930401964)) (node (node (lf 14026940557) (lf 125356405981236) (lf 14026940557) (lf 14026940557)) (lf 130304007577765) (lf 941365585509941392) (lf 140754468946156)) (node (node (lf 48929945329673) (lf 2031695) (lf 48929945329673) (lf 48929945329673)) (lf 6863008549520194945170) (lf 14832853149) (lf 3473717)) (node (lf 35736342749209) (lf 4228341807) (lf 13134568226422339960868) (lf 3482023))) (node (node (node (lf 1122313) (lf 10469531676) (lf 1122313) (lf 1122313)) (lf 96218610196643) (lf 1695949) (lf 1657384043480219696)) (node (node (lf 12013723795) (lf 105565599039546) (lf 12013723795) (lf 12013723795)) (lf 16040468655) (lf 14832672917) (lf 1157563659344150720)) (node (lf 87421711769747) (lf 1396149973036613654) (lf 794719) (lf 3506497)) (node (lf 106113677910169) (lf 4362592305) (lf 8781695141208057757862) (lf 3539325))) (node (node (node (lf 110512261243017) (lf 13087604776) (lf 110512261243017) (lf 110512261243017)) (lf 10920940892388331929636) (lf 14027432133) (lf 1859763)) (node (node (lf 10537312403) (lf 123158187999296) (lf 10537312403) (lf 10537312403)) (lf 4362477609) (lf 53332287234073) (lf 3162383)) (node (lf 86322065875085) (lf 1126004372998078634) (lf 12986944728738332016672) (lf 3260747)) (node (lf 87650737709102135901454371) (lf 680003) (lf 136904835899561) (lf 12080021511)))) (node (node (node (node (lf 1335431) (lf 1884295) (lf 1335431) (lf 1335431)) (lf 55528894275589) (lf 12027628456416746422278) (lf 68726792429613)) (node (node (lf 1695903) (lf 15436447788) (lf 1695903) (lf 1695903)) (lf 102816082649251) (lf 1712209) (lf 16980599019)) (node (node (lf 3691241495) (lf 13893173320) (lf 3691241495) (lf 3691241495)) (lf 3691405347) (lf 1810525) (lf 3227943)) (node (lf 10805829787) (lf 8389140509) (lf 15504007331) (lf 3375461))) (node (node (node (lf 13221666949) (lf 13892780056) (lf 13221666949) (lf 13221666949)) (lf 125906229436549) (lf 119310502125705) (lf 909359)) (node (node (lf 11879587985) (lf 102266795671606) (lf 11879587985) (lf 11879587985)) (lf 1062946280693907620) (lf 679955) (lf 8255299679)) (node (node (lf 10330573011789929414664) (lf 125359358771296) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 99517816152213) (lf 15101304989) (lf 3408183)) (node (lf 53328528777241) (lf 96111964126363120197550110) (lf 128108474179749) (lf 3391859))) (node (node (node (lf 40134925950981) (lf 13892812828) (lf 40134925950981) (lf 40134925950981)) (lf 127005338443943) (lf 1794255) (lf 811091)) (node (node (lf 1220629) (lf 12482895930) (lf 1220629) (lf 1220629)) (lf 12819226791) (lf 120960373522580) (lf 3187075)) (node (lf 120409073885339) (lf 135802505322663) (lf 6376087583) (lf 3227973)) (node (lf 123705863938201) (lf 141300197744817) (lf 1908841) (lf 3441023))) (node (node (node (lf 7379454317793297612932) (lf 123156577386536) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 10920940892388331913224) (lf 14832738501) (lf 16712130743)) (node (node (lf 10537345173) (lf 138551351017536) (lf 10537345173) (lf 10537345173)) (lf 97318524526761) (lf 16711885001) (lf 3326223)) (node (lf 720662262378037388) (lf 9224227823600260169882) (lf 141302345474209) (lf 3359063)) (node (lf 15235063971) (lf 1728707) (lf 1925227) (lf 12482723847)))) (node (node (node (node (lf 873787397950718084) (lf 16912539772) (lf 873787397950718084) (lf 873787397950718084)) (lf 99517413499043) (lf 1646665) (lf 139104127639725)) (node (node (lf 2214731785) (lf 102266661453876) (lf 2214731785) (lf 2214731785)) (lf 1053944579064430763) (lf 6510223433) (lf 16846119099)) (node (node (lf 100615985504407) (lf 16644636744) (lf 100615985504407) (lf 100615985504407)) (lf 12550840499) (lf 53332555702301) (lf 3457321)) (node (lf 10671579287) (lf 8388976669) (lf 59930162520133) (lf 3506533))) (node (node (node (lf 73735) (lf 16644243480) (lf 73735) (lf 73735)) (lf 8412526037914533249156) (lf 128107668971721) (lf 7449976881)) (node (node (lf 1543675923) (lf 109963377180726) (lf 1543675923) (lf 1543675923)) (lf 1062946280693858444) (lf 14832836819) (lf 210014909087806)) (node (node (lf 119307817394327) (lf 15436906596) (lf 119307817394327) (lf 119307817394327)) (lf 99517749035156) (lf 16980353229) (lf 3522871)) (node (lf 53328528744465) (lf 106115691372719) (lf 1044961022799544484) (lf 3187075))) (node (node (node (lf 40134926082057) (lf 16644276252) (lf 40134926082057) (lf 40134926082057)) (lf 6715398561535624495238) (lf 1925339) (lf 2056439)) (node (node (lf 29139004497941) (lf 15436562490) (lf 29139004497941) (lf 29139004497941)) (lf 3288719405) (lf 1540282755513466950) (lf 3285391)) (node (lf 981886983952621714) (lf 1107986125593821334) (lf 1843297) (lf 3408201)) (node (lf 106113677861009) (lf 140750441922736) (lf 7047028777) (lf 10200743943))) (node (node (node (lf 95118293049477) (lf 138549740404776) (lf 95118293049477) (lf 95118293049477)) (lf 792726454291169416) (lf 14832738445) (lf 1153058410315186392)) (node (node (lf 99516339626117) (lf 1695939) (lf 99516339626117) (lf 99516339626117)) (lf 97318390276241) (lf 136904298930329) (lf 3227925)) (node (lf 990878240020267148) (lf 8389140539) (lf 8302034753247350751392) (lf 3539287)) (node (lf 1351717) (lf 55530236715013) (lf 15906726059) (lf 1597447)))) (node (node (node (node (lf 9463472261) (lf 98966247473176) (lf 9463472261) (lf 9463472261)) (lf 95119098552453) (lf 99135754527527676485877828) (lf 139104127393965)) (node (node (lf 82209907429036952849055752) (lf 109963242962996) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 95119232770189) (lf 101553310987325458780586000) (lf 1711436586065690716)) (node (node (lf 1253401) (lf 15301640271) (lf 1253401) (lf 1253401)) (lf 12282388643) (lf 15101305051) (lf 3178801)) (node (lf 14966579351) (lf 4362592311) (lf 13134568226422340206660) (lf 3375473))) (node (node (node (lf 1122439) (lf 98966515908636) (lf 1122439) (lf 1122439)) (lf 30239321546787) (lf 8560262138234951729288) (lf 1657385143260479568)) (node (node (lf 10403094675) (lf 125356540198966) (lf 10403094675) (lf 10403094675)) (lf 7449600047) (lf 14161584277) (lf 141304224751809)) (node (node (lf 972865490711134356) (lf 16913318012) (lf 972865490711134356) (lf 972865490711134356)) (lf 34638307581975) (lf 9298167940976811278492) (lf 3375425)) (node (lf 87046201075363972919820304) (lf 864796144299262110) (lf 135805726957799) (lf 3416479))) (node (node (node (lf 110511187370117) (lf 100066832859176) (lf 110511187370117) (lf 110511187370117)) (lf 26940786663461) (lf 6241787981) (lf 2056419)) (node (node (lf 86321931657363) (lf 13087801408) (lf 86321931657363) (lf 86321931657363)) (lf 3288703017) (lf 1777753) (lf 3482023)) (node (lf 6241361941) (lf 4228341803) (lf 53332287299617) (lf 3539273)) (node (lf 8264866511433774596240) (lf 140750441808032) (lf 136904835915977) (lf 11274616839))) (node (node (node (lf 9961593105864873607174) (lf 105564659515436) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1044931881915957384) (lf 663631) (lf 140754200363224)) (node (node (lf 6641530511650192507012) (lf 15302418532) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 864788446912544912) (lf 6241869907) (lf 3424537)) (node (lf 4228128799) (lf 3959791645) (lf 9445746396616225063072) (lf 3318163)) (node (lf 55528894275619) (lf 15369576645) (lf 1941613) (lf 13422878792))))) (node (node (node (node (node (lf 1335429) (lf 15033491552) (lf 1335429) (lf 1335429)) (lf 55528894308389) (lf 15369543813) (lf 7315693613)) (node (node (lf 1302663) (lf 13892943916) (lf 1302663) (lf 1302663)) (lf 102815948431523) (lf 1695943) (lf 1007723)) (node (node (lf 2080579607) (lf 16912449603) (lf 2080579607) (lf 2080579607)) (lf 3557187619) (lf 14832853147) (lf 3178785)) (node (lf 6375596055) (lf 8389140533) (lf 15772459235) (lf 3490145))) (node (node (node (lf 11074117765) (lf 13087473688) (lf 11074117765) (lf 11074117765)) (lf 99517413499013) (lf 119311039013063) (lf 1135037413527748780)) (node (node (lf 10805715081) (lf 15436513332) (lf 10805715081) (lf 10805715081)) (lf 130304007577741) (lf 1008921229322190992) (lf 140754468946140)) (node (node (lf 10330320810210796666888) (lf 2031823) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1482805) (lf 139103053766813) (lf 3506485)) (node (lf 53328528793625) (lf 4228341791) (lf 130307766132963) (lf 3506545))) (node (node (node (lf 22541129293829) (lf 13087506460) (lf 22541129293829) (lf 22541129293829)) (lf 100616656707747) (lf 1679555) (lf 1007715)) (node (node (lf 14161207443) (lf 12482797626) (lf 14161207443) (lf 14161207443)) (lf 11745452199) (lf 120960776290500) (lf 141304157438144)) (node (lf 102815008792731) (lf 11437260579116744491030) (lf 6510338079) (lf 3522881)) (node (lf 123708011454623) (lf 4362592289) (lf 9076843046387410583718) (lf 3359103))) (node (node (node (lf 6198790635083801870468) (lf 109962437656616) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 89464347790445215167578120) (lf 14832771277) (lf 1728691)) (node (node (lf 12147925139) (lf 125357211287616) (lf 12147925139) (lf 12147925139)) (lf 3288670225) (lf 15101272265) (lf 3211535)) (node (lf 121506572230805) (lf 1126004372998078618) (lf 12986944727638820388896) (lf 3293515)) (node (lf 11208532131) (lf 811075) (lf 136904835670185) (lf 12080701492)))) (node (node (node (node (lf 1335443) (lf 2031623) (lf 1335443) (lf 1335443)) (lf 95119098552483) (lf 927851487757353094) (lf 110016824868412175078228012)) (node (node (lf 1695919) (lf 16644407340) (lf 1695919) (lf 1695919)) (lf 129205167055019) (lf 5436448841) (lf 16980599003)) (node (node (lf 84022336846697872777953286) (lf 123158724870216) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3691405331) (lf 68725987057755) (lf 3375401)) (node (lf 10805829783) (lf 3557138461) (lf 15772442787) (lf 3391845))) (node (node (node (lf 13221798021) (lf 123155503644696) (lf 13221798021) (lf 13221798021)) (lf 6641602578041397330052) (lf 114912455598217) (lf 7449960495)) (node (node (lf 14027071633) (lf 105565330604086) (lf 14027071633) (lf 14027071633)) (lf 8707655931444491223180) (lf 1794259) (lf 8255299647)) (node (node (lf 10330573015638421454856) (lf 15436873824) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 12148162724) (lf 139103322218701) (lf 3424567)) (node (lf 53328528777233) (lf 106115691405495) (lf 130307497435301) (lf 3424627))) (node (node (node (lf 22541666230281) (lf 123155772080156) (lf 22541666230281) (lf 22541666230281)) (lf 127005875314855) (lf 1925327) (lf 811059)) (node (node (lf 15944596496403) (lf 13893058618) (lf 15944596496403) (lf 15944596496403)) (lf 16040452263) (lf 120960776175764) (lf 3195139)) (node (lf 102815008776339) (lf 855784546461073558) (lf 778271) (lf 3227975)) (node (lf 106113677893777) (lf 141300197744801) (lf 7047258185) (lf 3473791))) (node (node (node (lf 15944059559941) (lf 125355600674856) (lf 15944059559941) (lf 15944059559941)) (lf 92919941079177) (lf 15906480325) (lf 16577781943)) (node (node (lf 99516071190661) (lf 13422362691) (lf 99516071190661) (lf 99516071190661)) (lf 106114751783085) (lf 14564270233) (lf 3457297)) (node (lf 8117288054694580748428) (lf 4362559541) (lf 141302345441489) (lf 3408215)) (node (lf 11476983971) (lf 1859779) (lf 16040960235) (lf 12483354682)))) (node (node (node (node (lf 1089541) (lf 85772107743256) (lf 1089541) (lf 1089541)) (lf 125905692565667) (lf 44535120453701) (lf 139104127590605)) (node (node (lf 5435957257) (lf 105565196386356) (lf 5435957257) (lf 5435957257)) (lf 1053944579064422562) (lf 53331750363153) (lf 1135045110511911098)) (node (node (lf 711652314142883974) (lf 138551887888456) (lf 711652314142883974) (lf 711652314142883974)) (lf 12148170915) (lf 68725987057693) (lf 3506473)) (node (lf 12819095707) (lf 11658900732827557789724) (lf 59930162520101) (lf 3539301))) (node (node (node (lf 188423) (lf 138548666662936) (lf 188423) (lf 188423)) (lf 8412526040113556504708) (lf 8560262142083443769540) (lf 7449944113)) (node (node (lf 3422740499) (lf 12214460470) (lf 3422740499) (lf 3422740499)) (lf 4228259887) (lf 14564352197) (lf 210014908956734)) (node (node (lf 119307280507017) (lf 16644866148) (lf 119307280507017) (lf 119307280507017)) (lf 12148048020) (lf 14832738461) (lf 3195197)) (node (lf 53330676293657) (lf 106115691372703) (lf 1062975421309026468) (lf 3219847))) (node (node (node (lf 84122371432581) (lf 138548935098396) (lf 84122371432581) (lf 84122371432581)) (lf 8486285992611741450374) (lf 1053962173398220994) (lf 2023651)) (node (node (lf 29138736029701) (lf 16644522042) (lf 29138736029701) (lf 29138736029701)) (lf 35737416622121) (lf 1540282755513466902) (lf 3326211)) (node (lf 1286173) (lf 1107989974220062870) (lf 53332690051153) (lf 3424585)) (node (lf 123708011454617) (lf 140750441922720) (lf 136904835916005) (lf 10201653272))) (node (node (node (lf 112711552966797) (lf 98967589650476) (lf 112711552966797) (lf 112711552966797)) (lf 1044931881915957412) (lf 15906480269) (lf 140754200477928)) (node (node (lf 10537312389) (lf 15033172035) (lf 10537312389) (lf 10537312389)) (lf 106114751766673) (lf 136903761928345) (lf 3227927)) (node (lf 990879889489035404) (lf 3959857197) (lf 9445746397716005191840) (lf 3440987)) (node (lf 24741763391523) (lf 11953832472922519257092) (lf 16846282987) (lf 1105987)))) (node (node (node (node (lf 10000343173) (lf 100065759117336) (lf 10000343173) (lf 10000343173)) (lf 125905692598437) (lf 99135754527527676485877768) (lf 1135037413930598604)) (node (node (lf 9731940489) (lf 12080242740) (lf 9731940489) (lf 9731940489)) (lf 130303739125925) (lf 123709085556937) (lf 141304224768237)) (node (node (lf 18143619768341) (lf 15302516836) (lf 18143619768341) (lf 18143619768341)) (lf 12282388627) (lf 139103322218715) (lf 3375413)) (node (lf 14966841503) (lf 4362592303) (lf 13134568226422340206628) (lf 3408241))) (node (node (node (lf 1237127) (lf 100066027552796) (lf 1237127) (lf 1237127)) (lf 30239724216359) (lf 8560262142083443769480) (lf 1657385143260479536)) (node (node (lf 12013707411) (lf 15436529718) (lf 12013707411) (lf 12013707411)) (lf 11879702699) (lf 14832836805) (lf 141304224555201)) (node (node (lf 972861642219094152) (lf 16913465468) (lf 972861642219094152) (lf 972861642219094152)) (lf 1396149973036711974) (lf 1826911) (lf 3408193)) (node (lf 88521357631641) (lf 864796144030826654) (lf 127008828350631) (lf 3441021))) (node (node (node (lf 92919001391241) (lf 102265856147496) (lf 92919001391241) (lf 92919001391241)) (lf 22542605918217) (lf 6241755205) (lf 2056403)) (node (node (lf 99516071190675) (lf 109964048269376) (lf 99516071190675) (lf 99516071190675)) (lf 4362477613) (lf 6510288969) (lf 3514795)) (node (lf 88521223397525) (lf 105015911211163) (lf 12986944728738600517712) (lf 3162443)) (node (lf 8265006124671624741008) (lf 1597507) (lf 136904835915945) (lf 11275395112))) (node (node (node (lf 1187975) (lf 11543273516) (lf 1187975) (lf 1187975)) (lf 1044931881915941000) (lf 647239) (lf 2056315)) (node (node (lf 1237015) (lf 1884227) (lf 1237015) (lf 1237015)) (lf 864788446912512144) (lf 6241869851) (lf 3473689)) (node (lf 6375612447) (lf 8389091373) (lf 1859683) (lf 3375457)) (node (lf 29140078370853) (lf 13490495621) (lf 7315742821) (lf 1695751))))))
set_option maxRecDepth 524288 in
private def p2327664 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bae379807c86d31e6c375436386d219841b14b0f8c521722586c20711152c2e282850706cd2c262a288d0960f01cc0b64b05808a04fa581c48b090e1722510c35306a204545104b01876e0ed40484aff841607fc4374afd8082010c2e449eb85f227aa57dc05f01652be624a864495ef16142e04af58fde0242579c20f050e0aaa578c28703e52bbe255854109a92bb634086b695d701cc0e481768d971ed436580008e9b1ec43a64ae9821204b2573c06504f92b96340869c95c716343344771883a13543b687528db71b6c3b847698ed2110a570c31506692b7e363867895bb081c2e8826c95b717f43544ad986060d0a56bc659098d2b5629c84c895a7148c2854ad18a5a139c26749f386aa0d4c16689f284df0d3c1378332959f1a4c11c4acd8cce0cd2565c3331593199c2654ac7804610cc0344ac589ee179c032843c8203041408086d29587081c560c30306552afe12889aa957b091c4d54abb82120d0255cc3d3156f0bdc1778090929f0bac4a7807c940b06b42b34793940a1e4a37ec6fd0f661e0c55ac4e515312ace2748ab18d8219e2543c4e5150d1c0e3d986fc8dc31b8438146e78dce01f2557c0f306612ab607c8330955706640aa46e38dc604244a94aa98bba19d238ac07705651b7636e8714954f0afc14a4aa5849e0d42551c6bd0ced2a8623484670d552a7e05d83308e271ecc3894a9d84520cd254dc0ff0e030e641a946df84761c0413586df0e2d257613683cb12ba1c4a54cc4950acd1d8e3b18442952f06dc54ac2e500aa09b4549c13115231c543d286fe951f16943c78710951b18745414a818d1a197432a85c11502171a545c4f70cf52a26022826c94eb030c53a4a87835a01540984a8589ea19e2541c6bd0d552a06167863294ff176c2d94a7d80ee05da53dc4030b6d0806100826c8ecb1dec36ac4430daa1d9253cc077056929de16381ef052d29d60ca815494e71e243804a71880216d2537c28b0565296e2c285db14b529b62ea8495083d29ae2e685a50416081c44685df10b1298e2918a6294d314ac27484ce8edb1f243b6423986360ebc1b342318462001c11c4a67817a299628381528de71bac3cd873881b3000406c86cb0f6a1bca531c4af099929862c283fd0bb216d252fc225080e16d252ec1150121296e10985b294b317dc3344a5781e2132a3afc3fb098d1b36366875f0885295620985e1081d0b2e2f7863305a20b2c1b24a538c961ada528c8a9040e24da527c2cf058a09f2526c3a30681292e51f80911493051c1dd8366947f0a0c51f4a4787fa16c2522c65d0d51290e0a489ca948316242d947618ec2110a51fc3b906c928f6276867a94770dc446c4a3992660e2c4444a3786260cc251ac28706d527e61d889f89467151435b4a31831a28661b3836b032228623e3c5450dc61f1c35b49d18bce2742517c3fd099d28b633184c894570e0c1b7887a945315142b24a2784fa079c13f4a25875e0d4a511c5e7143928861258090943f0e1c41b4a1d8cda19ea50dc383070e224250cc2c90121282e0218a0a942f16142d84a15842a0cd2509c6190b652846237846d0d45283e127827a941b088c1974a0b8cf628263358412940f19541b34a058f4a1f02501c2f3043609fa500c3fd0b69091610782ed048a09e24ffc43f087a0fec25349fd8d220d9a4fdc1d709ea05024fcc3b3012127c612589f1076a27de32d835693eb0b0c4f9c191012127c61da834e93df0bc4125827c93db1214243843e93d70bc404849e98c8a16944f3c79f0f1f1ef43c749e584220cba4f1c317065d278618b8215065d277e25784c88db71b6c3c149dd8bc2179c49d49db8632037c19849d98d22275e30c86a493ab198435449d3862a0cba4e8c4f70cf9273e27986bb0cf9273633184c6939712c406547918f661e42464c8c90fde00524e4c89711561af445449c78cda19e24e2c66b0bae19d24e1c5e50cf9270635989bf93221dfa4dec319066126ee2a284d693730d0c4dbc9610e1d26d607989b38cb60cc24d8c3a30d6d26be095872b8e561f2437c49ad80fa110c37387b70ec126ae1a883550336045a4d4c65b0665269e33184b70b69269629684c8933f13a44cf49a38d22268629c86a6933f14ac264499d8cd6175c33b499b8e8a1e1e3c48786933319cc2d684ca932f13c433d47bb8f761ef43c0499593221e724c9c31901ce0cc24bac9750f8d1cd6370873493231f243e3498f81f60cda4c6c31306a5262e3488668931315144c3c6e30eda135a4c2c5450ac1260e29c86a893031f34397c7b30e5d25fe189824f06a2171c2e4858b05a218ca4bec4d712f71f344bcc7b30ee125de257866892eb1f2439e47298dc21ca2390c7210f7a1bea4b9c0e1096213223d5c7ab0ca525c607c83348ddb01cc15a46d980fa1b64376496f80e602424b6c5170ac125ae066833092d30ad415881e9052d259e3de87ba92cb13c433c4963896619a24b0c7c90e55257e002800f046525763d987408da7000403e86cf0f6e1b9a368c0010da61b424adc7a50f251d1e370874692b3000422186d10f621d8a4abc52b0d451c8e36d872292ab05341b549538e560d024a8c7bd0e41253e37287b50e3925361af82b0929707440e1809088a7114c00a49498c9e0cfa4a3c10909c213624a2c4d70ca20d024a1c3fd098d250646b8371111d) (ReplayFast.packedGroup 6 0x102c31485c097b3175c46a4bd7873e0e8403e4a9395262b725eac78f0ea92f4e2ee88a697a31c643708bc8979f185c3088b8a979b1a2c1cd8a32971722845c54bcb8406167a5e4c31304da09ac0fa823b06660d5406680ff02592f1e1a8835503362f1605d8116978706dc0d5884e978322e4009800900221e8a5dfc4d7177b1db437c4bbb8f1e167a5dcc1e704ad2ede3c387a6976b038c3c44bb38b0a175c2d94bb186260cba5d7c229065d2eb62e085c717570b3c31949e985ba181c24a89e8975317f45d3c6290c7d2e9631587489747177433d4ba180fa1d3c2064b9f8e121e825cec23b04d12e6e1d18b6e96cb00245b24b998bba170a5afc00916bd2db64938b6c972f249c4478b6d96f22db25cac5430a9226b25c9c04f036a04c25c8c0550baa09b25c7c1310256013c0804b8d809209a25bac00916e92e2e009801100121df25c4c013002200243c44b8786161a2c55d8b858e5e1f3451948078d4e1a3c355861d0c2a238c5bc8013100d2e0e11f862d067e2e064c086b496ff03d407187a496cf233c5bc8b6696fb0c64071833096f712444d64b798d4e1aac346868f0c3a00225bbc66b15512dd600880130eb52dce3458a3296e30b941e54b6f86162aea5b6c6a70d561a34347861d16bd2dae3e3873c96d3004c00887ac96cf1a9c355868d0d1e18745b2c013002223225b1c01300221dca5b0c05509ca29b25adc23f16b52d7e00980110f492d7635e86bb11c92d6e11e810096b304245ac4b5782122d5a5acc12d0df22d5e4b08a4c96ab0b743224b538c8a2d4638987a0969f2d3c41d837110812d3e1b9838910f52d3604082fa9697080c1364b49832a030c08d4b4780e60aaa5a2c65f09912d0e18d8287041e091c0f9865706aa0d4408a83b90122017c17a8274967b0ebc5a083d305de2adc08a8b3c96830bcc1e94b3f880e00bc30f82b4967b0c6c1a783530caa19bc1b2828704ad2cee1438b1d00252c561918b1500212ce61918b0b0a6e0524008869306cd128625080b2966f1a542854b358b0e19a2599c32306421142598c30706121b42597cad308ea0ac4596c47109992b4e239846f09992a5e34a88dd06cd29560a383bb06c528c602c80b294170bbc17b8a08940f196c50349cb8646272a088c323096204440a780ca941327e4048814706c525fe190836a9213197c2654905823604e2480c667099923f641c820710a123e6181834091eb0c0c19f48f186460daa2e2c5c50cae172246ec15108a122ce2a28aec9137199c190888187d21332432c283050e1d5c0484847805201e2413c8e30516002447182870516201e00887888ff319bc4bf47f589ca2a5a3edc08714611f262438a0a802b201c00a47af902a1eba3d6c7d70f591e9640887a48f471fac3d147898fe61e223bec7e70ef91dde40687768ee71f6c3b9476790121d9a3b0c7df0ec11d6e3f1875a8eb31ff43ac47bd8d1e2b4a3dbc48714a9115e40184568e7700cc39d43eb80860faa1efc7f707bd1ece1688b2c8f63121c5044413890e104a207c487081d104624384108eaf200c3ab440d88fe0f8c20644578ff2115a009c01308ad002600484568023004422b401591f200523d7c90900291eb641380148f4b241400a47a3916600523c4c8dd00291df644d80148eef240400a4773908e00523b3c8fd00291d8643280148eb7220400a475991e200523abc8f500291cee3fa801488a3114400a43eb87d600521efc3df00290fb61f68014888f111c00a43e987d200521f7c3ef0029000639d800088871df4221470d8f621c3237bc7b10ded1bd63d886f48e9f1ec43a747498f6e1d82367c7b70d9d1cde3db873683171d240c547198e921c62329c7b30ca51c263d987568daf1ef436b40b98f1202e2382c7890ee51bc63c4875a813b1e9404e46ef8f4a1e8a374c7a50eb107963e481e48ca71ebc32946d78f5a194a280c7770a01110e3b3844283cb1c240f2418b8e0a062a05cc6f101710276377809c80fb1ba403e40018dae0002596c5ef0c652a5e2ea8a96820300dc0804a958baa2a52525c31b14950b2e24582ca946302345184a0b87d6282a569c4af15a529be30a8a6e94ab0fac52a4a3f863628fa50ac317142929361858a4c848700e4121410f806e043a120c03904810fe61f083f887ef0f841fb440d8076103224ec47d09392b1e01e8ac6931b19b44c64a0987d62822035c03d00d5019e01e806680d300f403444a5890a1292253c485094d128e24284a2822f00fc08b411b807e046a08cc03f0231095e020825684ab010412a425980820962204c3e9081118ce24586328b230fbc2c845538912154a2a8c4890aa1104e1f58412881f0fac207441187d61042036c03d00d9299e0b38a6686d30da403e4b2b8d6a18fc16c86b30c7e062417386eb8dd60eb2367c6cf00012ca602c8274964f18f4322862b05ce26b24fac0ad13e92c962c481f29647193c1954b2185ea02423d5c7c90f552c7e1438364963b1a4c1b24289851207ca58dc35f055511d6239847505612a2606683291512050a57ac8cf15e92c66331865f0bf52c5e18d8b158d260a2c1b241f183e219a2589c39306f621023dac54f0a9626b2372c6e500f91c1e31485ca837701f40dd86e58dca1ed43834b11843e16e21e0c08301020f024a9c3990f92254a3cdc489090a15ea379c6cd0e95)) (q (ReplayFast.packedGroup 6 0x1b9c39b83968d5b0b9446888cb092a234c1ce87ed118e2334680862d0c561ab439889610dde1cf432283cb0c0a06a40dc8c1f972a307c4d646ad892a0e743568a329a0b03ac19846ad8c5618b4172839d0fda231c466864b0d5a1a241a080ff1a061e2c3d485650c8a06a40dc86051359340e3a3872919920f2c41081a1036204f442080cd01d62b0c44a4d01873a33fe58486b899eb2d9466384dd19ea19ea67ec58b0cd133ee07884cb19f3008c09f4cf78a46132267ac8d109be2f9a679c3ff14ad2dee24d8b7a99e30424677c4e11576194426b4a8781aa2a1a676c4d70c9228ca4bac975199133ae20584da99433284674c85f1983235465ec66b0bbe19da4cdc99b079532ee24a85d50c8532160db81b1104221042788c849943326c4628b6511a232f465d85fd1982234c6508ce78d1e148c3534cc190f60b942e8820311aa19ac55488cb092a19143d4871919812aa633584ed15512d9e5b3887a99cb167c671c1f5040e33865d88894999306dc1e54cc1994a25944104c9b96ca234435e8cc10b9a33244108cbd197621ec2fe8c9b11a623542ef85dd10be232c16e820319bf1254661c64519861ea264dccbb0b4e326a66eccd710bd33262788cc899b72c242af4cd996ca2c2266bc5df11a9332635e8cc899ab11543114cd3839e0be41ee4cd18d1a1a92660c6bd198133361818ccd025a08ec37d85c712a2161456188d2999f06841eb4ccd86861cac0964ccb89e22082664c679198f19ac46a4cc5821201540964cc191aa19ac33b4b6599821aec274852b0d4e233c32f868f0d1a131c2378b6499871c645c84cc18d76233c35286ab0d1e1a342978b64997f039c07d88c8997313a433c4cb589ca32e264dccbb0b56184465a8c9b0d4d32f665d8b670c2a326a65dc6a50d561a3464d4cb9836e0b9402a84950baa04c437f87030dde1d043c1864307961ac42b24bbd89ae2ef40954cb78b1208645004cb5919e1a3c3468ca114f62d9264dc8cf0a46326a659c1ad02551f1e1cc87c70efd32c611185e50666196c33b4caf8a561aec3534cad8ba60154548c26d152204ba655c22104222322654cbb70c89329e3748784994b0b945c84ca3842e08ac2294ca1919e184430b8b64992f0ccc5658319062e325a64fc5850b8d327633384c8993714d45b24c99899a16bc3544c97880e0fa264ac38706ea2252634c37518d1324e2f3867a980330041b788aa976b2ed443e4c8d858e3232648c20d06552c7e1908b1e991f0c8c0a48366991b07bc1494c8b8436274a644c21b1761321e1898350944b0c6c5124c8581da1322641c4c7099232060168408818b031408d4c7f921211b45a24c7d8092034c0984c7b8c961ad252ecb0106a20d4c1298a5c8a9b12ac256895889b3136426d84ad0da2153263cc31d063e0fa22a6c7630a9a01f263bc10702061b4a63ac30d061e1b3a639c3fd0b6a1da633184ca8d071a7434186850ed131c65d78229066e199418c83170b6e00b44644c6f97aa1082636c6b3132a18f25eccbd911a531ae381878298d30e1c1c5838d112a21ec4208c21044e0854633c8c9184626f25edc76d132213545ed86b284c70c4c097813101fe03341aa8c59047607d41314c658c1a2f2a631c66b0b8e1704630c2cf04a9317e4ca8642938327042af4c5d90762df43ad4c5390a603d46294c5b907e03d43d14c5986260cca60cc47d08fe30645cf841e98af0c6418b87a4970f0e8c5c34bb586262ec4198802b042a2ed25e9cbd31139315625983190cd1314e42980e30eed1bb617b86ec98a3069c09743118622160c36b45998b321eaa627c763189b160c3684c0d8e92309c60689ac989719bc2c682510b853086197833706320c5c6104c4986321eb2623c37506f6225a3b2c1a7020a04ba28cc7650a31311642780e301ea0052621c313146e0cbc116822904321d6c071883a98830c643d14c3f88fa120c31e4c258b06309261ec3a310b930ee0fb86d10403012410041f783ee08f41324c39867e2d6c1a04c378b1216da61ac049041209b20f1c26d03c609aa619c24304d530c64958013001200443d74b698d1e1a34416800916d130be346868f171130b6346868f1715201e403887c9857187430a8b8a98530b74172887c984f0eac1d486e6984b07ec2cf4c2381c6308607a88c8983f1a2435b4b69905a1a343478b68974b19145d2849b0dcd307607180f50f59306e02a8268983311f42418642982f1e1c2b24c1587da0fbc3344c1385b2190c32282bb0b360992372c6190d5105fe0be817f0d6d06f637281bc9823120c24086b2981f0f941f387aa874f1a2c2a483a6974b191431f849117490e9634583a5181b18b435a4a45948a16da0ccc1990aa5301e4358c06981718a42e1470784761c1a604c227066d301e004801300221d82602c68b0f55300e5db8642974713cc5d14c0186260dc41b98bb10662224442b8227042a038c3d74bff8a8a1aca5fec5d515f12fee2b286390d712fe62ff85810b3d2fde07f812a874f0e9c35b4bf58576090a5f9c59f04ca15fc11d85c285ff022c04082fe97e3265431f4bef85a218ca5f6c68d0c221aa25f5c66f12751bce37983f697d30f741eb83b7156d2f9e4658be58bba23525f1c66d0ced2e264718b8897c3172c4914b6380122d8a586c1ff16192f7e01b803502592f760ff8b9097b7) (ReplayFast.packedGroup 6 0x236434080b70d661f443c38cff119612542ea855f0d3631b267fc66d17ca28f2672c62d0c5626b22e4c5c919fe217c2aa866d009a23643f785cd16121a045f288cb081e125446a85d711a6180c63686290b9615fc3328ce506a21e341cc899115d9172633687ef0cf613b42078d030cda013446c835118d223141da88d50b8e1724683c58b0c65340600f802b04f533fe3368cd70cf615546428821016e013446c87ef161233fc3e8878712da210427688cb081e12544ca855f034214346808d038cca171c46a4d0193560d5407280c302e133fe02688d90d0219b45768bff073218a41a888d50cca177c2e14cf581ca03dc464496d835a25b2638c04d11b217f4305860310f631c44694ced8b2e217a671c5df0b91336616883bc872f013446c860b10f617f42ea885f072e2352665c1f5194932166428ca18d82307c4624c8589e219b433d88d1016e013446c88d50bba175c2ef88cb11a612543018c8518d223145848c9b99361eee34e87bb0abd326e2868517108203b40e584cf028605dc011809f00d53216026868111b1317e36d84d4816f02dc60fc04d18d22362601c5550d8d02de4628c030d8202dc4684c0389ba19b45f2867a97b7179c27188ca97b317745d2c66b0cf52d960fa8207112a32fc62c4aef8cda32e2514c31d0cde09441ac49af956e0f524cac4950ac91e9e4d788f88f330e843c147378d72265465d46378e6a1e2a307c7410f061e843e683cb0d7228cc0d481b90c5a18ac34489ad174a2dec231855e8b371ccc39787050f9a33b21d0c7130e0604c4194826c873f308c19842db81e628da087c5cf0b0a234a05bc4df1195013664d88c516ca234467a804d016e0e7c08782db074215240d486010b361592300c77f0f1626443a386b90c6e0f2a087cb6516122d944688491009a33d464d88c50c0202dc650804d0ce6326c4628cc70fde1dfc4b0899109da232c20785cf0baa234c46a885f0b0a043c2e3439f994201343398cf516ca326c4628cc711a2150c2cd8601073e1dfa300c7370ac90e7e25585430d121db44c884d7146603fc1cc839d11aa22b45ed866506a50b6e02686af016e3284026867319ea2d9464d88c5198e234434c84950b9e175446988d510be0b6c343862b073e180443d82df0c821e744c88bfe8c0318641cb439f8bfa18045d9821f10f50b6e46a88d1092a105446388cd0d9a1d243cc8b0911a616143f787ed119a0b6c37381b90aca1dfc4b08991021e103c2e342db91a60e7c31682db0d721f3c37786410bfa183c5d983830446225205bcca1009a19cc67a8b65193623144688cd9016e1cde0db8cca8def0e7c31682db18be1ae205bc0b70b37125435743c98d0e1cda05bc5650efe1e2c3c2896113221d1c38c86ef016e18a446a83c90476043c42f82e504ca0f2c32281f5073a17f44568bb11766225410388d287931fbc2e284ed081d043e11d824f115a0e74529833e816f15943c58747021e1e1437787830e121dfc4c880b70d72190c1ce83a105a60b94456885f0b3601141e486af89da232a1e4c64305ca217c31e87ed118e233421083f108c20f2446985ff135a1ab63448bfe8b3709f42cbc24f11a90f26321863d05be17f4588887a872f087c5d9410f873e0b6c1e5404d998e19ec0268be6816f126c514404d96ca326c4628cc70cf6173467a88d1092a23542eb85df11a6217c1728545009a06e402985650f161e0c3c287190e121bbc13684210b361912026cb6511a2326c4628cf5198e19ec2e688d50bbe217c2a282e5092a01343c0879f0aca157c322850d0bfa1aa432f8c84809b326c46287ed009a23345eb8b6511a233d4663867b0b9a23542eb88d30bbe217c35688ad0a8a0e5c31582e5092a0e7c1d088c70f1e02dc3228605135a043c1e485650efe1e2c3b6871919c61684136841b15dd0f2664d88c5078e0132087c70d0c9a160c2ca85970486099438787170eda1bc43c384210aca011402a81a109ae208407f8140816f326c46287ed009a23345eb870d0dee2d944688cf5198e19ec2e688d50bae234c2ef885f0d5a15141cb862b0d5e0b9424a839f07421e743d487a70eda1c643c385650abe06840db8821016e19342c184d7048603fc1358045028102de3c788ad0fda231c4668ce50c0a26b427e86d709ae02dc087439785ca12541cf83a10fda231c4668cbb079228a43cf878f17fe191c3438689135a18141cb4a2983720ba4601856487931f443e787870dde15941e48642809b331c33d8cdd198e19ec5ec8c9b118a0b945b28cc70cf633d446888d50bba232c24a804d07961d143c38a288e6f1a244d6404d919a326c4628b6511a206a467a8cc70cf61a640268cff0c5a1fb40dc88d50bba232c24a862b05ca173446387370c8a181460f4a898d1228ca39bcc9b118a2d9446881a90fda23340dc8495118e1e7c3d3878f0f0e15142af850d146619fc32386890d5226b42fe839787e61672026c2e50fa61f3c3a387290e321bbc66483cb104206840d481b10372013465d8be6809b17343f688c7119a18b446a807d0dce177439b88cb092a19143038397040e2b74544804d16620caa356cb6519362314663867b0b9a33d446886990fda23341ce88d50bae17742ef88d31196217c24a82e50d5a1f4c3e787470e6a340c37783cb01fe190c32281a9036206e447c862d0c0e))) (q (q (ReplayFast.packedGroup 6 0x1fbc467801b115a1a04179887b0c160be41788091135e0f5c1cc8197177e19f426e810913121a741ca83910a1a210444a8171184208446114989935e006c45687b90f8a258437088f9025a304c44a474f809a236412f885f0d061fbc46782f310f60be4178809103820e544204683803626bc341874f115a04244688989009a23643f688c7119a1a042a28cef07320ea41e981a1025e1be4381876d13221e0c26b8bff0aca12ac3158b7a97b7097c674498984be217c4d784dd18e223445ed898898e313844d74c1384be217c066833706620c646554b0f961e304a60fc0d701a21b3a609c8d104be217c02688d918d223143608cc0977f097c66e4b0f983e23144d784e1003622b4084855505a6013446c8b090d0233bc1cc83d3034204bc37c870313221e0c5ff86390ac92ace319808300d125ae370812e8e9f097c42f89af009a23643a784dd09c6138446588d10bce262405b474f803622b44b58651135e04142a3874f11a1151e0d38547177e04ba3a7c01b115a25ac32889af020a2acc09786f90eda1d3a559c9af0342069446286c107b925ae00d88ad135e25ac55d872f0f9a013446c854f15d92626360867c92d7006c1d588ac8db30424387871712c229cc36c474f8a9e135a36cc12f02fa2aea12fcc1f118a097c46886838d8223543358cb884bf013446c88d504be175c4698603135e177446584e300aa173400d88ad02122acc3f688c7119a125435786d3034e1a0c39887c1068608fc37386810a8a31b434e862b0a1e144c3a44683935e23343f6801b115a2acc12f85cd11aa177446585d711a6013446c86030da6069c084805509c6125435788c70dba1ba44ad86ef084230941f883f518260fcc37386d90d9e12b43a786f90f7204b434180cd01a2143444a890112d51d3e08489888da7042402a84e3092a04bc37c86ff0e0625843778783157618f435889948d5f06d4173812f0c8a1bbc37f425f803622b44d78109156623543358c1f118a013446c87ef04be225433b86c1161223443408c710da60d0c11d86af082a12542ea840f161e31b2357c8d50cd61abc33d46d3803622b44d78c1f118a235433586770d8233bc1d583a911a22c2433d8109009a23643f688c7119a1d3c02a86ae8c6f08fc11e86d284bf26bc60f88c511aa19ac68688d109c2006c45681091566013446c87ed118e23345848cef07520eac12f80d701a218dc3a78343047a1b3c613849b036a1594666cc6b025d1d3e34084e10e661cbc53987050f0e1f3409784d717fe06d4255862b19ca2dec289855e8c6f26bc270801b115a042455987ed118e23340278123184e1b3c0f0823d16ca18dc1a1425f803622b44d78c1f118a23543358d0d19de0eac1d48b0911a213840848ab30fda23346668055009e01f43a7840d09b61dd439487350656097c1a14ccd935e307c46288d50cd6343446884e1003622b40848ccd025a102c37c876d09b5343636084e90ce9342e29689a503a6131c2be80f708ca1022559cc1f118a23543358ab3003622b44d781090606225432883010fda231c46688d109c22c2426b8cef0eea1b844b58049009e31d4613496b92d604b2681c1f50b6933fe18b831911912e8e3358ba299df013446c8681003622b44d7810911a22c2451987d30fa21cd43828cee99db06dc519812f19c31b843e94cdb8d6e26fc2b04cc781f2269265fc109025d2fc65f886b4994309ac4db8344993719145cf8420990b033c3684be781f22b344d24be598ea0d0a5c0c5c70b8208ec3148b8111e92f5607684ce935f26bc4658be5104226bc4658cc7151526be41089af17ce217a20ec59d17aa10725f3c4f117cd317e2f2867a97cf335c663867a9663072c076813c957f196426549af9042235433584f1135e328433c49af91a22354335841504b626bc27888d3092a013446c860312ca137c58486c70d02326a4d7c4f10e3719ac2eb867a8b931a744b3876e873f317c2af401b80362f8c5f3871b00362f8c20a839f0bd226bc2e48895146e172444a83130cda1fbc4c98abf197d0e7e2e4889516620864114887b0b9222541898c85073e2102642c04d072a2362598c5c919c126be336801b12c91c6e00d8cc08c1319b44b245c98036013446c88cf0fde31a45898391118a21ec5f48597839e070458089ae8887179433b43f98b3a0e5e323869c8503174410382648037013446c801b11a21b0405bcc691189006e1cb859710be33fc46585d5190a208402a84950c1223344638cdb08861c6c3b1874d003603342e4823b016e013446c87ed1a0628dc31688950722034406b8b3106520a0436882690e1e1c5c0f286f10b060fe42104cdb8c56340c2cb885e95cb0fc426646098aaa02dc02688d90a2618242488ae50f861e1c66d4ae5809a2b9446c4397872e33b44654d098bba28f2676c8d50a8313b45ec4397809a236428785410d0a172411d8c85104202dc24a855f0efe1e2c3c089910e32259c34e860311a60e5c2cb885f17fe015431a826a8037172400d8cec99eb179c51e4b65809a23642b08995119613b45b245978b2e17225b2c50d0a2e210467a84cf09920ffc25888c8803723344638d030c561d8c3a685c911aa094411d8c85104202dc3f68cff1196015424a85d51a121bfc36e86e904d210845b2801b07f134265c98131034e3392681c545009a) (ReplayFast.packedGroup 6 0x31da3dac4810f692e562408b9493ff27b44ff4b858d162e12365c3e10d9515361f2854c96770c8459d49f39a4627ca112c5db04492af60068abc91370c8c44d46418d2a1902594c2f51651338e3358ce298030dd460047db81021f6a60ec0eb18392dd64438b7496bf249c5af411181c20442216c04308592c263498b0899ff0c5467f484788e2211a3dbc0430f6d1ec602187b08827010c20944118086104232bc6550cae0b2416885fa894301cc2504d6f83de095a6b6c7ab0f1935ae0778221066533ee27880050cda1964078805b19f61fbc08d4d69814e01aa6b3c28b06d5359605580669ac718543524cb3821213846594d6187ea08342d04d5f8e820f2a633c46509492a5e1d8836b03d20a4a320c1510646003c0028455152e319c1b54099813602643204a07869e091c5034d5d863e1e926adc24f0cde354a6acc0f70f49355e1d7831b06a12ca610e8b289aab03dc072877c9aa7176c64f4d47892a139434086031a8d34fe34086030a26143c6728c6c93df0ebc3488d3e84f7022c4f8827b000a045a4d5cd231355103e021840e84f7020c03489ee846f08dc034827a9aa30c6c12583b906a1353e34886a89a9b1e1c4ca4d4b805205da6a4c681092a351e2a287ba9a8b1e1c0d08d438a8a26526a0c535150534fe18d82391a7b091c1a94cb187aa0f5c17880b6938717944e18443044632c432b84c30b692af60078abc9a77125c2b24d39829205d269bc02f120134d636d84da92b30fcc1fa89589a671514519864909a934c61aa819b06a134be34086b29a5b214407a8d0c9a571c143ca4d29863e045a566c4b1159a349e108822107d9346e52f84071a36161c29b85250011349626584c908da1022691c03f00820d52690c3811085347e13b802104f9347610f887c957b0c7455e405985ea016410e827e9a37297c07b8d198cc61332606c4b101761332567c37b06fe21da123c0c31819065618d83af06a60d44125824719ae0bcc17c80911412065456782929a2f06841ee4c49866e0cc41088221189134564e98c689a27213c5be8d13002a279618b89e49a2703d46744d118cd623a2687c3a316e534363b380e310a133be1cc8cda96c71a445b14cdd907e2df466e83170f46316c674c221066d337641f8b7d065e0cc41088c5a941b196c5064cd7816e0f4a660c24f114d32ae4b3869c98e3132426380e707d12d765ae893298cf0b241494c4f875e0f52611cc270dce30862a486b684b3289c12c463b8d02151431d8bff0c7218d43dd463b8f961f444b387870d3a18ec2af4b8582120e8c5c2834786160e8c1a34c13836e2c3a606c195022d10ae2e1842b0b952f6e07684ef099d012e06b804b02612c860358140960704f400f814095fb0c741f542fd800a003c11a423784ee02a413d4137849e177c09b823706a20d3c332803f0b8e33d420742378bbe19ec11b8cbd049e0b4468385c70086103c21684f704f609f417e89aa846f093c2ef8ce30b862bf4207866509ee26aa09bc1370bbe19ec1278b03000a002c007831f06aa0d440cd8bdb19c6170c216858504f609f411b82c316412f6e1278a58953f0e4c1c288ec94b30c7c1a882d106aa031c68383cd94b218ca17ec31d06360f341f58cd9043a020417e42258b0a089410983eb0b8d04de54f824f06260d5401f85df0cf626ac5458137081e283c2e382210422197460a442d885a103a54fc313049e2a7c1aa4b63862a0d9a426c84d16c52efe35586a90ce62a021b6c31b0cd616142eb85c7175a170412886930bde17e43348bb30b620db4064802f07d927de33585df0cf50d3e4fb834e96cb19243594b23924e184430b8b5e961f0154272813096131a4434a8c3094bb0b2416681f2940708644f149af957620ca192c0130649142e25980bd0a152626008800901f90c96008800908ae0c9460a4309840e0c24068832a92d70c0419548d7892a157a466c581189d0d5e17c82f11602024408a8356919714442a1855e918f19bc52e474b898e13241f880cd16461682365c6cb0e960fda3f7c143031e04fa3f6c70d00f91d3e0fe86d08ca3081c2d240b7839e02da12fc01b11ad02de0e08090812f025c04a8564809b192c55d401b84be217c66b804d11b231a44628bdb0d8223446388651003622b405b8045009a236412f885f18d223143a787ed10f6280c44a8303041e07d45ed86c111a231c44d7871f0efe0cac0918b0916c91fb612f885f009a23641ca839110822254108822118cd1d3e02688d904be217c63488c504fe0bcc43d83950722210461088948ca3234402688d90d0226bc00d88ad16120424328468385a609f2087c2cd07a902de02688d9021e02da328c9610eda264426b84db17fe19442058629068608ec2e288d4821f097c42f89af003622b402688d9119e1fbc3f688c7119a1a0c17982f105f221ec048860b02f21a043a786c111a231c45848109021e1e743d4879f0eda2644370896709ae2ffc097869d095618ac0da85131819043e00d88ad135e1fbc12f885f0e9e1b0408488d118e2013446c8683119e1a0417c82f1012205e4179887b0c162c3c3f688c7119a043c3e987cb12ce1a74287851312d606d42ad8ce50c81043e3f7825f10be1b04468804d11b21a045ff88d50c52335c3358cf51196103c24a85c1021e19123a7c74f009a236412f885f0d06)) (q (ReplayFast.packedGroup 6 0xb0c04880a9028501b61688287001a2bcc5a18db080d300340038a3500d22cec58f865d064236944d7828706c6091c32f814702ca287c26e85370d2619fc6da86d90fea0d4c036429d842e186c53d406d998a01b41ce829d118501b65b5806c8feb0c846d289af1b6a01a458f865d0d260a1c1b182470cbe059426e800d000e28d459d8147143e1b6403b82d3165e2bcc15580cd03ea36e46d787f49b730b944364daf85ca36ba36cc40f0fe2239441188e111b6237c44b88ed11d212542a28a29175a22bc2e685d70bbe0c0c47386d910c2180c6a382e70da6069c69f4a1f956e2cbc0af83d28db3103c3f888e51046238446d88df112e218402a88e9092a17542a28a29175a22bc2eb83030212239c3018add1a8e1abc36c8d3e80d30b441438a1f0566079c034800d13ea37040cb82c3141626bc190800f13560efa50fc069001a0b444fa8dc1032e0b0c04882f506c20a1c5058db5135e001c51a8a8f143e1b1c6dc85e90ced36e6190858d04a236a2662c933070e228a50fc00d000e28d454785fd00d20b444fa8dc1032e0b0c04882f5050e282c16983991b6a0c846d28dbf019a331450f8db8998b33144724a1f80da1d0c3778a1f092a370c3224cc5943e137c24a8dc30c8a1ea43a386e11b7a01b44118cc5115d01b603683ca9b8736b42e7886e9b830a1c0068007146a05cc4bf853700252a3e3098a8e9b7f0a1c006806913ea0b440b681971b6136e649988a3070e239250fcdc3122d09161818aba80db06dc50f881c80d30b444d78321050e00340038a3500d2091403682b1055616ac0f381ed0bd236e4009853708de36fc2348083010202cc05b8dc11b51370e44e838711bd37064d783210cbe13341df8bc506a936fe4fc8da906c205cc0c881de9b530b2c6d44db98bde36a620785ca85a30a1c0068007146a0c8403b8073002627e42c7897f0d26065c52583bf14ba0b4415485fa848b0a1c0068007146a0c841078af3168e01dc009858f12fe29746dc4069850e00340038a351b52083c5798b4700ee01a4009824512fe36e60cb80909b5336a46dac00d000e28d434885390d5236ce30e8615002529561438321001a003c52a89ab0772079c5a380909b5326bc33b800700da0a1c00686c7079e27e403980b3056211a425149af8642369414386590caa05941b284e909e219c41cc89a1135d369610a8970951f186c00949af8cd624bc335866d0a8a24f445f88a715da0c0c3e98735135d0596143800d000e28d4190896f1b4a004c59d858f12fe1a4c1cc81970cd219b42a98a8f1b6205946d982b103ea085430a8af302ca0ac42fe8da907e219ac3368db71b6a14b44d280cd02be15dc3608db91b7b216c4308dbb870e21d26dcc93d126a16943cb8729114e0e1c56188ae9b6b36dc15885fd1b6a143426480cd10e224f434089350b4a1e343cb89910e5205a45618a33114505a651988ba82cb05a40b284c89b630b0c6d84db5856217f46da8db790e2174449a4db5927a1a0434e87bf0f22169449a4db3850e0c840068a5d055636c650583be9b53131c0b384ca951f0ff46d8496f850e00340038a3506422a3c6d482170b1229746d884030026184c4bf82b3032e25ba6d8c589042e131c2db85370c26004a6d4ca8f050e00340038a351a4a36a4263853702ce25fc0094da9850e0c840068007081211bc23684710e2a0ac40f689f50586282c0b98361032e19a433683be951f0a1c0068007146a2c7c59d83630d2231fc29b8077028e03b407c84c707e211bc2018715056207d410782d3156e2a3c6d48875106e245c45589391b5a329438889510f1e1d2a6d4cda91b5f0e1c42d4da99b5236b62e885d5122136a66d48dab870e20726d4cda90e2232941c3889c9b531e3c6d383871149369e30185a4951f208c46f88ed11ce21842e98603151e2e423fac875106e1fd448b4da587f614dc2634da387fe03dc2654da189ee103a6cfc6a508e61a9a4eac9d50669307e6c4812d183e1b9a6cec17102ea028403d4d9b87460cfa6ccc315066128d60a68695166628d262dc4ed12852e5617382d9172917e6367870b048517860ab899301f2316c1988315188222b4113802f10f2240429c837f11850bc612485e103e609dc2e182f10bf218ca6cbc3b106c5365617d83d298b70cdc197831718b5364e2a28cda9b23101c4804d8f845225c26c6c29112fd362e10c833498830c5c62042bd8d6e0af43594d89836a013c097428f87620a3c1b2497f8d2625fa6c3c5370a4a2f026c2c2830555360e34a814d06cd2c762fa8b1c9b03073c03881769aff0c5c198429d87160e1c43c8893062a03e44b88215044e1e8c0a48d39053a0d8a6bec39d117d35ee698835103e60b241de4697982a114c228869695df1b0457741f9840a07e43684d7983ce1eba6bbc215044e1eba578c3210b1a083c5784b4b8ba62d2a395c12f0e560d126bacc7f1611302e11d8c0a966f053459b4d738cc616c23b4ca4707fa13bc3b44d7180be04e2357c04f0d5d27a610189e8967f101459f4b43801a2d0a320c00b0c8104de33781368c4f121c24585c48c43188422586268da7174c369460f8a8a183a595cc1116552c9e61f8b268d5f126c35742638cda098a4f4c5d513d12cfe0148b3e92b30f844ac4a598cde2962672c48319c92dee23e8b7a8c6f00e431b4c77806e) (ReplayFast.packedGroup 6 0x248c3358a4f1732177448f8dad121a081c6e7823b047a172c60f857f0df21bec3b6878f09ae2fe42cf8d610b4211842a64c0d9b8a238c66284dd023a15ec1cc825b011e02345f185cd181a0c7418f8117069e08ec12b8a4f0bba247c486820700aa09a438b84e90f0e246c2a28ccf132930362e6825b023a19b426e808f011a11141a98351022e08ec002800f04ae293c2ee891f08122434103805504d21c5c2748c0d0f0e246c286854511ad33164e38cc51a1719ac4914cc58af622e41d1825f060633141cc8dc511c6096c0848923149e2e6448f85cd0bba081c48684e300aa37346e78da11a16001469280cd0e4304b43908ac29b9f0d0c4db82689b9b121c047848b0cca0c846e5c2550b95342e486891f1246113404686690b1a1d5c1b381531a16268c07b891b125613242868d46998b15ec1cc825b090e023c24586630cce196432f89c711720e8c12f89230b960d940f782548af715ec4f6c82d0e67248c33589648af715ec48d88f308f613844f6890d0baa01544918a4f123e331445c83031576042439687310e66254436e8a7315860c2459d87651b12035c31b4cc58af6246c4f6890d1246293c48f866b00aa138408e85451b8a238c66287d30fa21c643c38add132a37261698d169b8f17744914cc591662dcc49589ef04bd27b655489228af73714471844d089e12142448445198a20b46e38dc911722aec084872d0e6625445398dcb121a13cc2bd81a103a6213406a8ac3024e247c02285e313d9372e6e288e3198a20b42718055025e06843cdc4e90f3537266e28aef11c5371e1818aef1171293e2eb8a4e9b8b11342278445070e0dbc1c2892b04be268c4264cc589ea331268ac44d089e11141c68d15109a2df46694dc191c611342278445110e0e0c1c488a11b6a21326dfc69106de233a6dec315011e0234227836506ce0a4c53381e9066936d618a8d049b6308a457045039b62264c4f285029b63264c19b89e504421d5a6d7c21b066d368632a865d090e122c11d8be09b370c2c6cd4d3181f228da669c215044e1d5a662c1d70f3532c634883649733121c047848b0cd61704313858d04a92cee10382689573121c042848509da10dc4f683ff00cd293e243848b0cd62bda318c303073a0cfa05dc35501761d5a281c0fb0ead0bc61788631149e003449188e90d7a140a527c2f11246293a53dc213041e188a52ac6bb0a661a9a527c06913ca22341c188a68c630bc449e450399a627e465842f185e219ac2c682490bbe171c2e186270642003c31886910f9219a46d089ab0596140a513ca3d081d18c6124866b0b1a177c2e3863112fe19ea504cd311aa202424bfc4f3081d18c6178842d8d8e32f2178c66b0bbe19ec2c682490b8e170c3138321001a103c21682f1144e293c0f482f91411140e2c683210cbe1aa4281853b00260a444bf85fb0c620d940a383be830b06140954a35834205da2aec3cb0aba191250fc935040e229a4d7c66f04a20d424b7c66b173111063148bf0884b19b46ab42d18cd60b162e185cb0bba103a0b2c2c50c6501b621285ca80d301a46da893f050e0b444b782b10bfa00340038a350642369403684a102ca11040348a7b073224dc4818925115217441c388eb075e27e44608093039e1a044d7872d0f9623d447c86b7030e287c34e87c50f7e1ca43c88ac30ca2006405a8636943f14340bb80ed021220d24d7c95112ce2b0c34e80cd0a1a05da4b7c321050e01a46d2800d141625bc6da8069127d25be4b788a882cb36d4034893f064201a46d288a9001a0a1c0348165141625ba0b2c069163e00340038a35050e197c1b18b3b165e057c0b2896f870e23aa3fac387115d0b460068007146a01dc1688b3a89430924578444180d221ca21cc2b1055617f40fa859e82cb0a1c1b18147001a2ae2036c93b00d326bc03484ed0cf226bc034800d064236946da828709da059432f83650cc60b444b781e706d6065c22082b1085201b451e83cf082a23a449e838717a510a62ee87b30b8501b603484ed001a001c51a83211b4a36d40b2865f050e0d941b5819705a229ec4d78cf508820ac403684290aa610e42fe8399143e0ebc6d744398a5a15d2214c0ab198901b603484ed02ca0c84143865f06ca0b44036800d06d6065c22082b10bfa25bc0f389af0cc633d40038a3514f636946da843908d2004c2f784290b9633142508db10fea29526d8c3991b5f21c449e892f0d0228cc3e987cb0e52259c34e850d02ee033449a88a7158622fa662c9f9143f2d0c47444298852170c209444189da27d41618091015202c40368439888210e42ee841292df26bc03484ed02ca198c19082870cbe0d94168836b032e00341558a5d13ea024405480b1147a1774209843900db12f425c817680d30a1c190800d00d213a44b786630cbe0d941b582d1032e01b41078af305ea2974048406d801a001c51a8287064201a4274896f0cbe0d941688a7b0cc614b44d78a1f00d929ee10b8a8f0565287e190828706ca0dac0cb800d0aa6287c4fa82c30aea02c40484a1f850e0c8415882ab03ce36a2036c4e9143d01a64d78321050e00340038a3500d203b4278896f0cc6197c1b2836b05a2065c03686d905620aac54781e714f52dae172885a968724f41c388a694f713c46d48a1f8bd219ea3fac609075e1b1a36cc19713ea)))) (q (q (q (ReplayFast.packedGroup 6 0x1b0448d8545048622e4340867b09ba199432e857f19c6092447987ff011e113c3dc87c313221e1c5768bff057a0e641d583a30c56233c31d836511420a4c18182f30f560f4c25581a116f6159231dc085089e322c313cc8d06c9124e0428c69070e0e2c4508c8b110d0216042886a889b19b4363844284870214435824f0bbe189a042c085124d06e62498644835304041a1416b952e0d9a0adc15d02b6158206cc1cb07a502ee3f68242810b096c47988030ffe11ec047808d010a05ac05d88a1089a06a445c81b91236036449586bd11c60efc172839d124619ac5278b99123e173433985dd121a0dbc1c1825f110e1a446e68365191e219408d854509be1224307882d0e2603a45828adc81b302ec450863b1246096c0d48b990bba2434527891f01762284103816b0ce6173445c8303089a1d5c06c8dcf0686011402a872d105a25440e58143019a2b0a06cc1a911721c341d5839904b6248c33580bb11420c0c527891f0d020dec12f8dcd0722221c0dc891b1732177448684950c06081c2e6844d02ae23cc40187ff090e11ec0468085091608ec6d0823d0b960d94647857f10ca167c00b878d0f2e1e543c887ab0e521e1c3df854509be12b456185650d3a34fc0da80d88eaf03fc0848b3110591c360d488b902d6248c12d8b990bba19cc05d88a106061134042870d11f22aec07f882d039604f40a080e900d51c3634081a90372246c491825b173217744868495149e247c30180bb1142081c2e688f30ffe1cb4398872f0f1e259c37787cd1b4e2fe434e864515da117c5ca41b981762284386816a835306e412d81a9121a371c55c41a98eae15140dc882d09c206a405d88a102d623cc3ff847b0baa12543cc892311c6293c35e891f1256081c340850f0a26180c636862d0c561d244f6878b0f521f4c2b2817f164d27b602a84e10ffe11ec370871917220b9c373810718a11e660db82e50baa01543cc89948eaf02ec450875702d506a605d88a102d606a43abc91b0e1b1aec360892b0c770e1c47141a9983e06e4416854509c21c3405d88a10cda122c2e88207035224ac340863b0d3a1eec3e287bf092a248c38c8791121a17745f941a98176228410385d1037220b42a284e10e1a19b40b5848b0d7a238c17281b70ac2248c3c587810e321e3c0d48bf28e1b02ec450844d02d627b448f860312561af44718dbf0a721c320dcc4f103711c362fe86030d5224aa0dcc66d0eae24ac33d81a9817622840b586bd11c60dbc12f86910d76246c4f6891f05ca15142e6833911e61ffc23d89230bba243424a84df0dee299c2b2855f078e06e40d4850d0c1e01f435487130f221c342fe8281184a090a533c16b0d76246c24a80bb11421af4471836f04be1a44172844d0f0a1bbc32285fd13051d5e336844d017622840b5838706f60e44471825f110e1b040e58a25084a246c08989ed123e180c49182510eae03a403a814302ee0174286890d09be3522226c0bb11421114226844f109a299c1c9892a94cf1114226844f109a02ec450816b0d7a0e14471499981e613c44cb8c97133215ee10c822d03b712c41f640bb8176238c0ed88870af60e2c495457b93da05ac35d891b03b6221c05d88e305ca342c12d891f0ba2181c2bd88b9073a248c5cc85dd121a1254322879d0f5226443a38bcd1992097c6e0882c8af7113c2228623011e02341898bb1066200ac11981e903ce0d441de869106d6299c35441db8af6248c0b581db12561aec48d80bb11c6342c12d8487011e122c5cc85dd13c2243412a85cb0cca0cbc1988cd3019a037c65a882c93db293c49141db8176345447140bb93da076c45c8d0b04b60c4c0478bb1146e00ac54a8a4f1406095c05d4a95890e122c11981e703da2f824f6c1db0af622e20edcd0b04b6121c047848b0672248c4f6888703b6199418b8dca93db05ac35e892b089a113c222839506fe21343cdc25f0e670c54556454d81de0cda0edc32f1326334a0b5cd0b0e66238c2a688b9073a0b940b5891b0a8a12244b2882c82d71ccc0b5808d010a2a140ed879a8a9b1ccc4718445089a113c0b5884d0a9a2284304882d035619b433c84dd06262f8c12d808f011a2ec41988a95178a24341aa84858bba2ee20b5c485138e12140b5891b0e66238c172854d114222e42a2839d091220b407589b30cf112160b5891b0e66238c1728485117215141ce84f1105a1226664873d12c21db467844858a9a228424280eb146d12165f18dc702d6246c39988e3105a06dc2a688a10626137454a890c82d71ccc471854d11421214244879b039a20b44f6890d09e619e42b9865b02d60cc24f6c4e313da068454ac32f066207d40668a9493db196c12d8487011e122c3328313062e09545f047338e66342c65c47338e6620b44f688b90a9a228412d808f011a021448d8b8704be274c18a8993155a334c0ee82fb07b927b64f6854d11422f8c226844f088a0474577891b199e21346e381ad0a9a22845f189c715de246c26e85cd0cda243402a857b0a8a221c4ca82dd17a21e2a667c3130cda2df451b8bb101ea1d5c662c1e7135530360758336976f19145db89948af72ec451b80e719a515364f6857b198a30342a684e91235307e4918a4f123d153645c83ab0752153402a84ed1219153645c830309ba096c47987ff090e11ec24581090a8a) (ReplayFast.packedGroup 6 0x2f3444a41bf828e06fa716c31b027e04f471680a70121390e29c8e41968a1aa271fc539168a387212bc31b04ad38f65848a109c77084411080149c7303a406e80149c6f0844110878891030fb44404e3580be072409c4e3389e221526b7c38510a50b1e18d836506a20b1c6b74e3189e224ea717c28b0bf538a61f183e50a8a13520dfc1bf02d9095e71482569c5b0ee41a782c706c92c1e0058149160e0242715c619186d38a61ac81ef06c9389e1c4883c9c4b149c0b8425786b20d9416382569c47089c00a4af1849e19bc1c283831b9620ec18d808f15e2348c042811316521dca710c545049e19bc51986b3073218a41a886650f6d34ee2c288e6835f06bc69d4ba188fe2e82699c9910eda0f8c6994e1f8a4614d425a8cfd0cd2115c004801300220fba70ec6c90d4d386e50d88ab071621da6ddcdbb10b528ae515889506e221da640cc8110b5382616d8e089c3302040c88139004201aa70bc0df01de1e9270ac6910d49384e364808c82cb171c2e2858b02c938262788e089c230dbc00d4e0f828e19bc18d8d2313f202441b0825306a1383606e80e90f5d382645488eb1c12382e1c288549c1322a44758e07870e24fc7018e0586de097a701c6c9134538062578b369bff084411087a49bfb0ccc1108d249bf3149429b8b8a9ba727941988df9065d33f63468cfc993332645f68dd29bbb16346ee4d0b801e342a6f4c0e701f630526a9c5351a0300240098de8817700e405d48e388ae238a57ec24f1a02354c57e83549bf7093c1a74a57880e295a1abc24f06ad37e601587a49bef093c1ab827c9beb0dec12f4df3880e08ac2db4df183aa07140484def80c205026f6c4cb00463492509c21f142537ae30d861316bd37a600887ac9bcf002400880130ecd37962928d5c864b18541924de38bae327a6f0c0e901ba1e9220ec495083937564088355069e375464b4bd58a722f526efc52916bd377612885c69bb72cd46ae4dd980ae050a6ebc0610392050a65dc2e51975340602d824f069e0d5468f8d0113ea04e26eac05b160604fc4fa802b04e910462ef85e70821374e3478d5c9ba303743c447b78b961edc2e14d5981ca35626e6c61516bd311e1938dcd188e0e1c4624dcd9b9a23b26e5cdcb070a0dbc4204dcf8016000c3bb4dcd86de23626e5c8c506f2210a6e3c5270a762d7a0cac1950082355a6e2c6110b6d347e332824f0b8e347c57e44238992108c2664dc18a6a36826dfc293088936f60b88175031e02840ef4afd863e2bf26d9c37910ad36860088009002600526b0c009045d357620384031a9b115c6a4c01100260fa268ec011002600243bb4d1b8b1219a2491c537124534563538d9f0a462d7a685c2511355335e1ff84ce99a7004c3ac4ccf81ee133264bc31d1ab932061b7885e8c631a641c284870c61314601f8041069d30c62cb8ab6983f03345f4c3f117312f860f3825497a3185c5c44bbf8a6a2e225dcc52b10d52e6628684ce96f3138c4894b0d95fe2c3442c4b3d8cc612e42db4b39899e16a43514b158bfa182c68e8bb294130c8c00a4085810a28224f5c08513d52c160428db2951f021454746d9810a1b62034c08500d12c060428cd686af02141ab4989810a2622192c08506490656042819495df021468d4ab9810a2efa2cbc0850b2d02de04280b6918f02144634ab7810a2fa2004c085001100460428010952f02145bc4a95810a2ce2540c0851629299e0428ab6941702145054013810a004a527c0851679292e0428b0093eb02144fa4a21810a288250cc085150127ce04289f29423021450c49f9810a292a4f6c08513f11fe604287f881230214048494b810a252a4f3c93d070e23a23fac7f5118524ae0b681770a0e0552493ca1b11da0e4443e492381ee1014267491f953e215c1c388429237021458580110012115c60a490d8d4e367c3528a550a3e213430a883a91e70de412f48e3810a2c5c58a80091829233e29c8293051620ea45cc3f1099d2286263802d0991221e291853516bd21ae26384c914223202432c42504bd20b605580b104f9200e2ef85d710dd1ffe2ef85dd10cd1eae0d08d4c8eaf1a343478b5e8ea301042e3470d8ba2167a341cb6d0a5e147c5af863b8d1a358a318c36f0706097c447859b8d221b92245c8c30a7220fa243c8550a7224fa22ec56108ba1592222c8570a6e149461842938a72148c29a884c84871b843a3835506a203fc1cc812f07960114341408f86360d52046c387070a0dbc49f88551346097a042c927052624ac042891b0d76023a042c085124602341a3882c811b248c12188b909c2042404643478bbe19ac4cb408d888a238c491824311720e7404284870916338c11d854d011a0d1c467454d8a8a166a227c9e70c791116149892b0d7a023e0428cbd1245023645c8293088a2c244958085011e023447183bf0c622284645844f1b7a1aa2281c6bd0d4912b635d8678889f0c54042844f088a322c19782230c45124e0178408800300043a8447b84421532149c9271246124c47180850916177c33584870b8232f4360891b048622e4340867b149e247c301857f19c608ec47987ff08f61514149869d0a26143c27884ed0a0620b448688a10212173c24a8303068631b4396862b0f1e1b5c3b18d610b3e12b43a74293810a124c47185df091619ac24385c1197a)) (q (ReplayFast.packedGroup 6 0x157400d837310722b543338d04813b2f4c1938c811af60e0c42c406f8bda1e6c042832500de006c04e810b06e620f40798a15066e264c113877282170dcc1b8883a813b006c56a8667095e34141b888771856390a037c55d11261f9444c889f0a8a0e744678e2f107a1cf43a18745036225844c8878714a628cc35c833f06821a1c344862d05ca08f4085810d16f6158c28a8ce50ec61b44037809c919f15743488ad517aa14e46bd86630cce196425786a9179e0b2c2378623114e2c742fa836b032e0efc166873792de36a22aec0f31b310c962f6879b010a0c94708855d070638fc1c2839d0a8a0b94429866b1cea2bc439b84c9114203843b947379cea2bc43488293119e162c67e86150bf60c8c31487730e6e33cc4244e758d22199c25784b11cd2233c14586a90c3a2132734c3651cd20daa71fc383070a20ea2aec691073a2b545ea8539095e0fc435485fd08de35ec1c1855c9af72f5434885390d5211bc56a84af1af6185422b455d8fc221fc4428b7505ca2fb4586888b0ba216943cb87910e8e1e842ae860e864b17b43cd80850649122e2378622864b1fac1938699070621e445f866b070a20fc24580ed15aa390c6bd8b45095e18741924d7b95aa390c0348d7b095e0fb430e8615001138be41e81b116d60f2a578c58d13170c844c545ed95e217b449f88a916e20e3442a4b719b6a31a22f6c8731c5e1e6c71f885506e6097c71f8855036215144078903073a1a445b8873d0e8a25843c38e1d132214344438a3314a6158c2f6868906820cfc086823f16f539ce448837510f52bc6578879b070a38fc42a4e718bae16143358c61175a18445d945b9880216e2737c54d11f139b667283c90d6939ae35c86b70d1233925fdcbfb079539a60cb81529ccf07a43d14e6581de3022731c93d15bf19ac56f4e618d16366c4c086b692c70c8c4b14a8b8bba2a2a6bdc69101ba0c8c0a48c8f06d60a2c1418d7b02da05c403b85270021397e19181491ace004272ecc7b067d0276023809c9cb7366412f4e59858e0cd272bc219045a1dda3cdc4f10f3624c26e0c5231b811e6e278879b11d50aee2a281af13221db44b089451466294c35c88d7021a0cfc15d851507911e6e2788873010a13c4277879b1c66230448a84dd03620e7472ac54513370b944cd89949ca719ac19883370cca198463086730d4d394611380df1c6b08543c44e2f810a23023cdc4f111d613c471786c509e238d449f83750f3538d627888a909e20232717c4f11c5e14e455686611c3938be2788539115238743488e049c4b38745f6865f0d1e38266ae84cc9c0f1a4470e4dd5805210226e8cd9918d110360748dd0800300042064d7b83220efa6b7c14d1c4931862e385c103ce31826b5c22d0029336618a898a99771f4c4594c518c2a00440048758941f0cfc1a0810b0c6d27ce314823b0b8925f61ce839b11590b1e11682190f490726692802f0995021670482c7010a0c4c0ed81c904e1076e032805b007a03cc19982110446076c692427181e604fc1998d6b007e084469383e90995072606f8113027d02161638e09141e02144fb88e8810b38241638a0f13ee24bc4538d6f141e0b1c70481c900ca017c02d866d077a317c4cb80ed13e6349413882730226198c33383ed010a35ea0e4c2c7141e19b40e48cf509be244a0e4ce09058e283c33683bd0c1203b44f987ef028603fc36381c915aa02442548d51003615144be8bcc941f23ac5078b3991522bc61c3893e93e703b409f813d1c6a016c4f9866718f2132a507c8eb16720b1c49d8af111510896127866f0bb608945074b399c120b1c49d866f049e1a640ab8dd5022a121c0768ad51c0628b433387b719b20d4256ac0ed15a91d2e07887a4877b00fc02080870112314404783bc86972d1459c42c7858e1d2c70342c785b60b1c47288a31c0e3824497836f11a20d2c1c2884e858f0b6c70382c70e971b1c30442c7858e225c4308e070cda382433d874b0e36177465d8dcb11be239c29c8bd507e227a443e8e2f1c8532ee336867b0bba1c6c33c834b108632ec3508e2f071e21f2717c61d0c2a2e24716c4af190532ee421869106360e3c354887d0a4614d45c48827162e33f41b583bb096229923a5c8e9058f381c30486c7058e216c3a58c811c12381c1a58bd3870a20e23a5c871058f3824703866d132e1734163874b17a62dac2a284df092a32ec72287d10f9e1e1c37789950c8a06c42fe8e43107932ee336899717a6125426f871b114a1734348834b107a06c44ca87850dde32ec32286290bfa181c43b8d4f0a4614d45c5858b1c5d1d2e7038e111c0e38241638e091c0e1c6c33689970bba1a4418d840f0b9a0e141a588510fb2212c422884911fa1d2c1cc835106a60d9c2dd8113022a25dc0a9474b89be0b942a287370c1e18a438987230f220a0411d85cb0cc6162c149874a869719b418d8d230d22265c2ee871b01da14e45ea8a49099228b46a78e2d095e11bc6d4840906962c7400442c7914e38443368e511ade0c6c691869101da29246eb82c707720242728c66d132e17a47288e109c8703b47214e519ade1a4429c8bd50b521aa2727c66d15bd393618d869100d2348c60a4e079c0e23aa725ccfd09922efe2918bbe9c7f03b471f4e0785b6381c42a8e49870a22a2703ce071151391e31486b89c8b) (ReplayFast.packedGroup 6 0x6cc5b386e69a1b2ec451b8227042a3432071c31501c5373e034817702e201d40a4877c9b8f052429081709b8b002c6e24c5380d2373c6298ae1044e1ddc6e2c1490a4234e40b8807700e6284434a8dbc8a4314842988dbd9cbe1a4c00846df87320f1c1a886df025d28365068c5e9b772bac70781709b5313d438d4d9b8d762a126afc227042a1e9269ec71b127925fe12785df0cda27dc4bf8ce302ca296468f89aa9a0b1df412888a699f737fc4394cf7907208843b94aa58cde2a9262ecc5d04360844110875a98bb216411382150ec1302e4b089911b36302c35a4a4184322902259c1491b7a34e406580770cbe12cc72f4c49937e26525bfcb7f10a930764478c1d10a9038e1c5838d1ba2038c6344c2b92f6294a607c38d102e0e2c6348dd1181e206a60ec06916fd303e0348c1c97f70e641ce839b11762f5600d83130d222d8c5ea836495e314ec5784bd5946e02f43368bb1077a00ac0f48c1481eb1c0c6af40e381c627946458bd5065d038e41c885900d2038c07a876097ab00ac62e4b6798ea30e247dc6a70d222d9a31dcb6d0c76371a2d1c3e707c2168c47d4b118bca18645884bd38d22006a5e8c21104421eb25cccc4913ca307258acb1511d12dee30e8b8896e333945ff4af18c2e1aa2467c5e5119d2b2e34886a6812f025c09746f3997a24f222ec1091cdd0da63a287870e7a264422e83690ac1168632386890b42167c30286f2848b25841224ac58c2a0a2c1564a578d2226ce18d83670cda34f2471c6910f3601a4336831b162e0d9c0a688e2826f04dc429498b83fa31da478c5df049e09da416c5870b651e6e29d87938c3a1aa23bdc69100d21aa430e86151a0205340b98075054223c43d647698d221aa430e86151a0205346b7817500e60a840ef819106c518be37c870313221d043c18bfa86d32a2428d877b0daa1a1c35b86b50a9218bc1b446d988be118c2d246c58cbe1a543498e088af70ff4565857b0995158e2ef858d0ac509e6107824904f110fe18c80df066509662c38dc4810b02140378259068e23a2138c4af19ed096604288ea816318541458a6f055a0bd403c408580de096404280f30ed226cc3638964811b374419b899313ca08843d74085811a01bc1a3825908260214138838d01620d1c27886c710a6259433e80ed0cb233ec2f28d2484e30d1c49e408d84b21b1404688a884b301bc042843f0f2613c41a382590162229c07981db0cb6199c62f86d883b703cc0ed827109620ccc1118dfc8f271e4c21fc06f010a1e6c1a3843e8f930d1c429443f89e20e141c1836f111a006c6bd8852816313c403285e7158a10fc1fd80b08f371a641c2836f090e1e6a253c50d0fe9104636389c284b310443e440b1894e020c0588259105923d62e7859c919f161c30885b28f37381c12f479380de22a43b4c9e51c2e0cdc19883191bfd1cde24184810d71158e12485c68abb1fbc08d813e858b0bb46c2406f80de0b1445180f311ca1574468844506e22222222ca15066e264c71142c580de2394162838712650b1603780850f3623941c1888906de0e144688d7b109d01be3cd844500de2b7c2b141ef8c06174434e87930ca101be222806f0f3607bc162889701e623a4335871b132e177436cc1c9066d0b160f7844500de02143cd82c48bdb0c8c334456380de23a2162cad511d219ac16280e101e21e245788dca858b2184474866b15aa13242658e4b0ed2148c29a88e71712372c2b183230bda1e220f7c66700de07bc557889683df12c432f86590cce198c0378445010a22bc3cd82c507320e8c46286d901e212ec3c488e906ca1aa416581ef0e6d1b6645783a3118a0e64257865f0cce1b6426786a908de2c745c447f58a8a137c46b42c5810a12bc0378545088a218445787f5019a12f446788e715861c7c16288e8919f23a42eb8a170c222f423fac08500de15142228861115e1e6c3b488e7040e233c4628b730f961e3c6e58bd51c8617443fa476991d227142eb8e71081e0ff43b486a1099d233e10388e90ba20b143c686d9099e353c3fac3f10bfa169236cc4b1095e197c33385390a6a210c1c7887d104e39a2162c6590cc625844c888f50d7208ec31482c48bdb0fc4679802f0052237c53789e910f9158e2c7898a888b01bc475410b8a4639a2037c10b00de21d4222838d10711116085806f10ea2dc46dd410b80de17b408584450ac60e3441e860f81e637422b1c8ab10ae0dcc0798d99003511163cd85ed00de042c0428445073a398c1c5856306ea006a2b1c6811b6a21dc45987cb12ce01a43f380ed0ac61324265850d0a6e14946fc869d0d260a2c2fe8e5f07d201d401782b28ac701a407686670cbe12bc258833f07da248c03a800905160dac36c894d055617f40178b990d3911164618b711125042e037810b123d10a636389c4821701bc042810b073a1fd219fc0690cce197c25784b107da0d94491828b0011042e03785ed0f3602140854325920e1a04607410b870e311c50d806901da055c48388131252205404e84c9099614dc292844507e22c241458e5f07d2295c6d18075005e24e448b82ab0566081c26f85d305a617f430787910b49027640a806901da198c33386590cbe12bc25883ed124601d4004828b06ca0dac0cb86d9129a0efc166893d085236a2037c08500de17b43cd809d10b6))) (q (q (ReplayFast.packedGroup 6 0x19ac36f80f917ce14b426781f505ca310451a8a908dbf0e7434087d9108a212c30182e517e23284314862d047637e42e5869d0cc6163428684c91142039c3b942e3862a1ff4441884900d225c45668cc685af0c54556883e811f0dd412f831b0cda01bc1c6811d17a62a1459c8899113e227402a85d309c215140db831b0d021b7c4598cdb19da1f4c3e5869b01fe1d1c38c878f011e0f2c612823b05ae0b8c134820918ed1b7e1cc83c506a603fc36f4bb78ba6180c1728495176d303e2b28ca7083d2ce6336838d167237425e9c38d09d22f4c3f38e1b107a01a429689a50cbe12c41f68a3f01ee252c6e74bd386360e341c58dd11866342c556899301f61dca4d2c52d134a2e6626388a101ca0fa259cc0fb01ce03e45e3877304a2214a566c4b1044e0fb2542c8a31a62213a515c0f9066d27e61ce810919d921ae0848961182a27cc1a247518a3a377a157cc41081211bc157474b81c21d2a318c61d0c2a38b45af409d8c6222a2037c06f013a22a44358751106a0f0c04284eb06de0e0c12f8385111e35ec42a48d981e2335a435c09d00de22a47028751013a01bc45483c3106a0214295869107060e1444789f910a91d46037809d1671179e1c388a88a6300bc1f444ad881e3182216c65f0d261a5415dcd5d098d06c635d852b0bce1d44256409d80de06c4216886b0a620f0c04282bb06de097c4868927013a247a304c6bb0a562b2a298c3c3010a182435d893d06de23644938531123d0276076809d13492746620816e9353033445c486b80de06c41c3842c8ed303c46ec47518cb21954435442d8786021421688ab0d7614ac27acbd30d5628ac353442d871621dc64a838d107a0734076852d1b9d0aee27a8084836301bc15d81b11c4e206215dc1b11032207415d8837085a0dbc410442d89d213b41c28817081e20cc2b1877b0a720f0c3b4838310350aee0d888190d3213a41e1842d106506c640e81b11b5620dc15d8539070a205a15dc36f10420aec1e18383070a206c40b80690ef61da215dc6bb0a560aea1b6c75106d91dee07280f70f5906c60d8881c8c1f101c11741b189d220bc1b788210a8a13b441484dd106619ac1c388370c1e266c1c181a10362206c40b85390ef5183e1cc839d103e0c6c1a9824713f915b66af833485b72c1435442bb8d4e1aac32f8b6908de131a0edc4b3030714dc2928dbc80df0f0c15d806f01e60214275860f127e38bc6cc885506e6097a037c2bb078601bc0c1808509e203cc4cf881510ea2b342b681da83070f0c04280f30d3213c41e182db030621c42b6cc5f044626a216dc2db09e203cc1a3880d159a076e2648b99028615b454289d10cb6076a5ccc06500b6349216dc0f309e221c433582da80df0aec1e1825b0c1e01bc27880f3133e24f43358da905b72e8c4b282db0661267e6cd8659133d183e30782ba85b7199c26484cb1a4a15b4011814285770b6c41a82bb1032389c15d881909ba13a4276882f105215145cc88170362303c4108e2b98922f32607c9d31b32039c5e842bb903e0e7441588250faa303c41b88330cd60b94715867b095a177441788291c5e205c0d883cb0e7a1d143c382ba9c5f03e429c84c90cce0cc2715cc0f106e20cc40f825b073a137427484ed105e103c4148545133606c440b80f90a72394a713c9f710650b6e16d88330626342c1988e2381f6039c3d64dff89d237fa5f5c66d17d511061cc84409c3320441918149191e0dac164828b12960efc0b98dc7033e01dc2858b5e9b77228c35d8dba9bef05243bb4c7b99f60cda60ac961132231ec55d4bd587860e641cd8bd492fb0e641ce897d16c60c5434889d31b320d9401580bd1ccd08fe00480131829060e4ce8da90d8d05ee0bd817f0c960d020c0c99112c218b411f8e5c816326444b081830302294c1a0402594de00940584a138bb6284a15dc4df05752fee1e18bfa8cdf19bc6fb479989ca1e622a3c4e10a8d2bf63378afc9a1719bc6854dfd842e38aa6f0c7371cd933b62708cec8a8f041c2a34b8387522e0a4ecc9d91bf902c622580b09bbb0e8c73048cd87ce23326b8c19b1c312bf62ed8afc86af19bc1ab4d0b863a342a68fc65b1a3d2e8601d8ba094930c6c5244cf389de33ca4d7c31d135d16260ea8d70853b162414e45638cd6158a6e0c52b1b8137563378ddc8a071a442814a278f62289a6e1c4151b85369618b8da4988311c46ea4aeb862631024fcc81100d227e46f08aea9427161450942e983660ba41e54e1798662352708c0750f49270e35d89c2939f1e3c53545918be216422f3c5e7139d383e4fb893c9c1327144384dff8cda12b2515cc2d0c3a28aa6fec6911bfa37fa669c0110012334a628c883160a3142703c9611736006a5a7cb4f1c1238343538e070d493836346868f10993826297861d0d552f0630e8bc097a737f47138dba921b0dbc5e986bb070a0e0c4864e078c2a147c4264dff8d4a1a9c6cf86110a3e21341c48b749b7721dc1ad86911c2a23ec6cf86151b7537f62998aca9b77147c5c54c538e2209a2570c22715c130ce18a885318a622320f1c1e318652f26381871317912d4e5a98adc8a6301a470681cd09ea20546dd81430a4214c43d78b0900ae27e25d4cbb31752170a6e2c31510a2222c0348d2d15c2089c6e287669bf31ee43e289610e8e1c641e58c35034a) (ReplayFast.packedGroup 6 0xf1437a85a710da36e402a810901ea2ab45e145a7836e04242a2854d19e21b6c4ca43c78dea21c41a5892e878b1bd442e88b5069622ea1b6c66d176228dc1de8bc703ce37a21a5c1b71ca90576026806f07320e6c1ce825f02ba0d2c1b6840f0bca22fc2c28a5f09790db608e8a56869701bc026839b04be05741ce839913360f141a5885d116a0db44bf88ba86db01bc026839b04be0d2c1ce815d0d7613a44e288be86970e641ce815d13360f14348811d0cda0c6c3be834b081e0e641b68871078e0e1442443c7925e214c06a8cb486971aec274852b12ae19d430b86110b4e0d2c4bb8988878b224c207836d114d0576348839d073204740ae89b3116905760ae899b0d220e741cc811d11c60f141e38385121a1bd409b85390efa1aa445e88bb092a17f42e78545195215920d8c4e9036104de09b883e91c7224c18d8aa5114d05761ce8399023a0f141e3899b02ba227445a83850efa21220aec11d13f2057448688e3070a25ec4bf883882bb04744fc86911126216c452866d06361df402a85d309c60d9c41e824706b208ec135871714e61e1c098815d153236ea4fcc3830712224c3be883c93372f544be48e38efa22ec4bf885c8efb19b4471877c92f71a4441d884f1cea1aec2748bb88efb0c6c348853913fa1aa41b28247163a32341ac4731862a25c2395c86b12751bce07d80e70f49113603481771b8e3842216c44d00d214dc03b89230859148618984299326374a026c04d0852097c1ba893e816b06840d5885512e214b407c8d5f02ee12c405a444d86362c5c6c18b5e885b1e940728d388853013449f8387071622a418a838d183a0cc2208c5211c3102d662084cc809b02d420886f3016a21d403780b5082224cc026842904be2e1c60088c2885324cc2a2840f122e015427281b7127a19ac2eb85850b8e08ec21488c3073a0424395442992660db41cc899a882302d402684e91a7902d6026806f085a02d463483c308521bd4226838708221c1e3408893073a04242f6c54512f628ca226c3871146088c4e944298786113206dc0fb01ce005205ac42d009a01bc05a8c6901b60f0c2148d7d125e1a042a28a330fa61f4439a870519e222fa06dc3c30852036c2f646f589c6138448745ed871a229c3838852816b10b4026806f016a31a2171c86d036e151471540b5870e103c05a849705c621c224bc66b0bae16142e08c6118c616cc2da89a70642125a294c6950cd10b8e05a85290d0224bc2a28a330fa61f441c5838d0e6a1c141718cf1112621e418a8d8e8a53103c1ce8893062a22fc33585d70b0a17046308bb3134e16d424bc5ef0cd2090e34a8d5c816b0e1c05a40db90e224bc4bf8912816b0c6c336840f09ba17b42eb85851baa170431480b5071a090c0db85290e0e227472a885a816b0c6c26e8681071a090c0db87310e0e1f9444f889d10b601542a28bff0fa61f443708787182604bc2b280cd016a03fc24b8bd70dea036c00b8a430ef91cc618d8529823a14a22f6c5ed114e1c1e18d8aac8bdb0c6c08e838d0a532ce441e442d870e10b225ec66b0ac62eb43d1869309790db62c285d70cda0db2216c4e9009a10b42f28529174a229a294c4e9141912f625885ec895b0b942c285d70cd601542ea84ad194910b62168c68895b09ac0fa823b175110b6274804d0a520e2c1c68707186613a433585d70b0a10b441d84ad17cd10b618a82291b6216d425e84c5085a19a2294c4e9009a0e2c1c68c430fce386c294883d147e14b44a580691aaa373a294c6930d2a10b42948b8a8e0f1c6c45342439146213c5be8bb1140635aa026c9f9009a21d412186f387861b1c379424393f201341218874809b01344fc8939122e01bc3838730934b2e64264473192fe24ca383c4e900de081c40a838510ae286c51a8e050e0e230c1818abb0e621b7465247078a5a2054383806907760ee44d2894b012212c403987af147303dc0bb4a3587320e6c383825e93f30e1c026403b807600d420f497f8a8a1e62383c33f0e0d098607280f70029023e11a802f199d02366bb8890809b023c455804d10ea0234071c9e501c5090e2748e0e809b023c48b806f09c622ac02a824311860e740848261126627e42a6804c84c3245c084839d00aa138c27482e501ea06840d5885701f214b40bb8c41099d03d607a812e8487023c455806f023a19b41898331065e264c07d8d79178d038e4c980fb0f5d023e04788a50486038c634424392221a04037805506ea0e2c1c6825f11163714686892d13f222f2047c06f06ea097c047838d01c6227442d8e1b107a138c1218893073a042413088a30a8a22cc4bdc54d12f633c2130c0690fce13a429689a509620cfc3be80f7043a01d46e7817513ea2c6a121c11d01c62274271885b071a1a04336831b04c22a140db88a7049e177c71082430fa50986071885b12fe229a047c37504be01bc04782608e0f01a44d242d7914231c2130c25b071a1a0420782610fce22744498e1b107a01542e9839d021201a44fc88a7114619ac27489a516d6198c3018bf10e0e3282130c38d0d02047416b82e30dbe151451a84e1116a0e7408489f90a9a12241308344946b15140db84e3176d1b7e18a897101f20f0c51c8069044e076c00a42e3907e2124427805513f10b5e207838d071613a416b810905c601542e984e31866)) (q (ReplayFast.packedGroup 6 0x97c02c804b009a1a641e1816906e6064e42a848701f238920b4c04d00b2012c2958169111e186411486e513aa2914261826282d301c40aec37104bd01c602c804b122a01bc271804d0d320f0c3488071126206dc2a28e1d0a1a221c24385610f161d1c0ae838507960e2445482d3111e08a4562415d87320e744608b170712223a038c04b009a016404e804b009a1a4402c852b0b361aa45918641058e274a02cc04b00e2016445483c31c2501c6025805911523814025804d00b222a4348852b0d521a9c1c1888f0c62185430e856916be1ef40a68e0a80b30164025891500de138c03889310a8a01bc29088c1016b0e7408480af8a9a2aec6158cf080e30134295807104be016402583731282215410d868301f22f9c4b8857118ae352c480407180b2012c18a842880b3012c48a806f09c60164498854500de06dc0258873122a32d43cc8995019a22a43c583370e32332a02cc05904be1a2c1cd804d009614ac49b891510e6174c0378055081e17ac172836f127622a4038837106e60f2c4478855034202d407c817718822402038c73d0e82264438986b513e609aa02cc04d009614ac49b891510e6174c03784e3124a203c481869100b2294435485fd05ca329438787110e261db43c787a10b4a30945fc863f0c8a0fd41f984170c5a126463b84d880b30134348804b0a5624dc48a88730ba601bc02a840f062a1aa416585eb05ca24ec2e2823b04d6016438788c1073a1caa02cc93b10222fac6ea85c11bd2198c19b84cd15a6124a025c1ab015e0574026806f009601c40b4825f00b205a60c985e502d21bd42f2840f034a16145098a5f097a117424441a58dea22fc1c1845d021222240d2821f0b36233c149416982d21bd420788a31126229c0db886b0efe169a0c9c5e5081e356c50e88a703260e0c4464193962212fc2cd407180960aec026404b835602bc0ae804d00de06c4025825f00b30dbc37a889d114606dc72289bf0b4d012e37a840f00b201c4025816985be22d2025c0710ac6177c3358193036e12542a289950c5e1dfc3c587810c021db44c8886b1a661d1c3c786f70e6e05a435c8893117a0ba41e586470c92012c0d941938d22228c1c2884f070614e413088890d521e6c30a8bad1b42198c59b8d6f03261542038c66b0d220c6c12789f7154a387c67187b30d51016602c8071117d0b7e37a889d08ba243a038c6f5125e11744534059926a1a4408e83c3067219b46a8831b077a2af402c836d026e14e43be89a30d520eec33985fd0b2202444d2897709620fb44d580f7124601c40bb84cf001206841f88615111a0b7c1e5873f139e33021b6c385114d0166336811d157a0f0c1de831b1aa21a44453838510a60e0c29c8a49111a353c048879b0c2a164402c8977002239320d8c0af036201321a5c66b0bbe19d2171cd9909821a9a0d5c04d015e01bc171825f03560d2c1b68373170e33721b6c3731a250da619b80fb0eed0d2e2078c890696177c3fc434b86e22232171c25b1916279439989d31326088467b83890eb506ae4e181b0834b06ac06a87a681eb17d41b540af82ba013403781a501ea097c05782e30d7613a470442e390ce138c4368871036e19ac1a540af815e0aec37a846509e90aee274852b195e098e32f868d0d1e0aea057c369015e1bd4207826301f228dc17140af881e37fc1d08e7112261a2c02a885305ca06ac5bc80ae81eb04741e180f510ce138c1b6885b0c1221b40db845d10ba19b41a5c86d0a8a219c2078871132a175c2c285c106961dfa1b6c691081e0c541b68e7110e103d620783c5078e1bd407a889d121e11742a288b50cda0b9466489130e7a175c2c285c10697264472340f5878e1bd41a580f5036e2f0c29c859b09130e0c44440f585ca175402a86f50d22257407a83cb03ea07fc08487410e861c0c38986ef026212b406a88bf0cda0c6c44686190b362cf459a8292878f1aec4ec43c58d2204741e18315195e0f14487854506da0b9424488b4878b32bc207811d07860db4171ce71078d06960ae804d00de069412f82e3078a13d61b7889c878b0b8c0d283c50dea3204232c36f06950f16171852b0d760dbc27a42e385c6219c1b4c2e506d2243c4ba8bcc86d30e841b9884885c70da437a82e306d21bd402a8dad04c603e451b8a2b03ea0b944ae826d036e1c3c45d896116dd098e02a868b17860b941e580f50e7a1d044c887030e26098c084816886d30e840d2836906e620e21d0c4e914aa197c663436989c61a2c02a86bb05ca02bc0d58b4e815f14ac27486bb07961cf43a089910e061adc098853f019a15dc2b98a6908ca02bc25241a5878a182437a8699034a219c44e890b11de1fec488890f1b5a0b941038545036e33241c2895d009e0da20d2c6911b860694437886910c6216c4368545036e125431789950dee012c3bf878b0f021db44c887470f1e28cc35c83cb05d2191c32481b38c6a167c4c584d6834b370c17280550db614e435485fd06960e840d281b3036e24b440288f7040e2b7438787110e2626443c787a10ca22fe431f83f30c5a1ed473543a180aa0b941e583a10e810d2e1a588a28db701541728dc317860f2c4ae87410e8a1c0c3c381310652169e6a188a2878b1a4465783c3023a0c541b683c50b4e219c48782e50a8a12222d3c691195e0f0c08e831506da) (ReplayFast.packedGroup 6 0xbfe48f892701ca085c3c441ed8cba1a343478d5d171214d430b82630b621aac33988ea83bf0b4444b802b046208d417e81e903da07ac25980ed00d21364623868d0d1e2c1429c8b890d5601dc47586bb05620bfc0aa81df02e513664758d110cd225dc25d82db188d12ce44b84b311d512f6327870c896712cc6e58e691a2225da259c8431b961a4454f43a188923352168c1f501e60e8401580e70f12086410a81e703da21f44308c2911ce181c41182d111d51216314896f11d10b462e888e90cd60b44314863f0f521c645c88d0911bd11963e1845f8f0e0b7a1e4c6931cd10e860738e3684af0b7412b42b78d661ae415b83c8824313842a2878b0eea237c20787f5092a265447481a7036a0e8426b848502410e8633587d30f2e1d743f888db0c92193427e86b30c52339422f8463074210842ce805511ce200c57b43a18b9a173c69d85c0824315143c584e111be26540d6884311d219ac0da81a70fea143424a840f0fa61d743f888db01fe042409088af07420e64735846508be161421085cf11cd0e8633583a1145221842ea842107e21334256c0f7091303943c4448591d219ac2a2878b09c226540da81a70fea12543ba87f111b6198c33384a909ae03fc0848121115e1c04232c7d30eba1ae4735862908be17042e68420889b133c26e84ed0a8a265446f41db81ca076a216c04b111e1af443e44298d221a3c0aa441791ce21f41018860882708b410c83ec882305dc0c6815480e301c4476887d06fe23121e5ca61043208b41f543c7875e012c4764187830e23e21e2c20704d90ef624784991bc10ee625b8d728743177c1278aa50cca171a0edc32303b500c603a8031167e0a2c155439d89963794264439b8c2620b21c4c61d1b990e1e6b18d1486e70334572437181a632121b6c4730c490c3629b85251b410836106874e85d325a40398090814305d40508170859b0e5c2cf42bb8d3a191c38642659106187462841df815a077a12cc79b047f115c008823e84af17441018264830b05f40c2421b9bd6223a0dbcc110d0224a20d9c68f002103d634980f483631a4c6b3409d82ea05c403b80731c7901c6739838b147501be034887880db01a43bb404d8016000c3d6404b80e20134460839d00de012c0578930809701c4026804b078601b4454838510aa0e0c44781b31c0901b60b4804b00e2139c717885507120dcc10d888e809b05a4038804b00da0ff4026888f013a18641148259110e2912026c07104ae01c41e1806f023a012c0b4806d03620e2402641b187fa14ac27381b71286133c3338659096212bc59185b700561e940aec1e7178d01b60b4807107860aec42a806d02ba223c364863a82bb01c415d885500da05a41e18e0302b901b603882bb10aa012c273806d11520b3444781b11c090b36038806d04af0e0c454406d809601c40b4825709ce1a6415d848710aa0c4c07c8cc712e21aa45688a2d0cb212c41fd83ff0ada1e9431181e70bde24ec0368c4a85770aec16642e58a1a0b7e2708984859b05a403883c30d920e244478b6d0a6a221c3ab8d62857701c472480710626012c0b4825709ce14ac4088389111e1aa430a861d16be12bc16b893b17d62b8a12bc4e70a56197c3af87568437064c12f41b981ce0b1a0dbc4e70cc6161c3a88942836714b4273881100d235645688b4507fe10441f441b18a5a20442168069077235644a5844c82d301c449f85e700e205a4447893f18d2064e18a89931abe0cba0b4c071071624fa05aca41058e16e43d24071809601c405a866b19e902be08484e1015d02d605a839d02d206cc0378193114d02d605a88be82d3012c0b481b1125d06ce025816909da01c412d89e5132638bc649865b065e31741c48cf6834b123460b419382121384737416982d22d0a057c545015d02d6038804b0cda33d2038c04b09da2f64025806f023a01c40c981b3016a104c0338d7d036d064e336804b1a1206cc02581a50cda01bc038811d0826019c0c98871036f36dc497804b082a01bc1728cc90e7a1cfc3a0876d13221e3c389873709c228cc7148a1f126a1a1c61a85a0832701bc08e83990736097c348831b06ce091c12b4071809613b40d9806f023a01c405a8541032502d6436885d09c2151405a4193809613b40d28e2f00de0474025841300ce13b403881b3034a2f0c0dc81b7117e0b94664892111fe202c0c989348373201447b891917f636e449688bb03260f2a033c4ed0bc6019a0dbc97d034901c63368bb1062628dc50e8bc700e212120d9c1a5009606c6279852b195e197c346868f0357228426383fb1a9906960d281b10786012c0d5893c83630f0c037804b02d20694276838711461384727870680cf0ff421e84370156019c010801f18e506ae3638aa8834b05a40258ba3168505a602583c309da05a456f83c3009613b40b48e4f127a01bc08e868106ea0e2c1c6825f034a0e7408481ab09c217b20d5c6df109d069618a811d078622ec43c883f036e13842a280f90e62369411387a3096614346778a9482d3012c5d181688327174439e87410e8625844c88c1503021c4c3778abb0c5630d41868a53061e1b442a5854f00fa1d8c30281b882d324f41ba838b071a385a038c66d06262f1c04582cd178a263202cc9870efd013634c81928097012c038825f009a0dbc454404d80e2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x178c51e436f8f4e235449d80ef114e0dbc1bc837b06ee23a4429893d111a1af407b80e505fe1dda3f9c6bd01091e9e07788a70f4e22343f9839112791fce49d864b0fdb1a4435e86a68f4f192c3be885305320d6c3d3893d0e9e23ea3d3c0ef0726229a3bec0f701ca01b23afc069101a060c29b85250eee347403a854c8e9b01a40b887411bed091619582450e3d1d1e0c181708e8b0ebc06c448580e601d403b89ed0eee12146474685816e15041418161056103be077864a8bd3197c1b2456b8d0a143c34e44f78c162d520c0c3a903010da634589b082a706b466d40ef927613dc077892f1972196c32a80ef125e0da44468aad0e9a214c1ca893c81df03bc0a983990e8e02bc45f44f786d2223449d86bd127a13dc1b4888d12761af449e83950e66214a27bc37f11a911ee347868d1a390da64c9874513c20da2077c83302a6276c07783cf0ad503be41989db08f624ec0778593136a19e433b84f70bd111ee4f2847b0eed15ae3a3875f01e60cdc1988667062e1ddc0108cf31ae22412077c93513b603ba0a9c56b0e8e20344c9875f10e2054c19b83311cae1d143338317111a14c426582dd0efa244c0d088bf0fe61c5c53987a70fd91fce49a8871169601543f6ce3110651e9e438891300aa137465f477d89da24ea0a9c99302a603ec07c877710a60c5c4f0832f111a07a43be456b82a60f5c2b5831713c20cbc556888d03d2214c3bec36506fa23522b5c993101a1ddc07d83370662395c2988667126a1334265850d0ad624bc49d876b8d7a13c4276893d1066351c489475f932627943bb87518442263a077ce57140603ba0a9c66102a6235419789930e8a22341be8aad10a51d3e35e893a82a7264c34a8661065e0cc401587450eee08440f48363155a054c0458081031a36523a6c6bf0a561a9a1dbc3dd07ae0edc4f5474792760c4c1978331005619b44c980f3198a1dda077c33701de1dda3a2c227042a1dda3a1c93d07220e4c1bd89e7111a214c46a81d30a5a01a43a0877701ca371a3a0c0751471192e02588e88c7f15040b944858d2a1a4c68e422f8d7a08ba226cbed080e298c004430781da05da12bca8f186d080630188f48247155404280018c0e174416e88230fe2236c0008bcb0f1a1e5c3c889910e521c643d0830906ee095c10081230c960c1c18186cf0e16181c2e88bf51655048e30385d100022f2c47587970e32095c11d81ff10460b745c888df0e520ddc46287910f420a64493832b0d22033426c86a7023e18fc51684848003181c2e882dd104607fc14c864f11d6249c000870f0e3e1dfc3c6826d0656169406684d902460fc422640018eda23a42bf86070ba20b7441181ff00021c9436e86ef1722095c46f823b174e25ba000c5830c9a193c41181ff0fe2236c1bb832b118a033406b84d90d221a9c08f84cf09c215141f889e909ae135408180008e7f0c5c10889708e7b14dc1fd8bda8e6f01a42568736881b311c4938069081a1cde034817702e201d40a487888e63161453f472b8a122aaa383c30518091c061ee83d503aa27b2329cb031641140632985008c5f349426580050c5d02760a68175013a01d4599464787fe0fec6a4427784ee2c4c6d9427791560e0441e42598462079c3db42418d6a21f211fc4570026002400883e907da131a0fec659047d05964d086ab0cbe1a3c34684cd15a60024204411f8aaa13b4474866b081e208c3f986730d8e047c4738585175a18441dc8a1719fa101c25f84c318f2226c341411f8aaa13b4207867311be23a43638a190cd6208c09087190e6a1b8439484dd02ca047c2fe86a91c3e13644b5416591d2208c3f888e103ea081c0fe886102ca22bc18180af02120eac1d483430dbe09020b2c66b049e059413b411f91d215142e78495023e31b412c8629118a1714259823b049e306c430411f8b9e192c32386490656167c3c687950eda1e1c26b811f132909662e7849518da18a42e285c10afe19942c5859f0f1a1e544c887870d6e26541cc81ad06ca0d9c4218c8d029a0962135c2e704d51bde38c8b9c83db155436381ec8dbf01440da812e8db7035465946d1863626aa35ac61516f5122624488428d0f0e64057468389662312320cb87118918ee51380668c630cc40ef832e84871a4c12146098e3623a2038c60900e223b2317c0230ab91826079899f0109179e17382d9135901c603889db0bce23141c08843181a089c71a460193322592038c87d0d320e540388db5108517b63358a8a8bcf0c541988e51065d16e63a6876a8b4f1a4c33445a180d2206a2cec54509b5166e2b686a68b2301a403b807300ea27b4440889b0ae3360c540456d8a46354a2b4c9ed163915361458a0b0561150605b82831b2d076e03481db01ee1e2227ac87d18522f72148c29106c9136606a8539108509063f6824089672e1c45742ff8d561a9c3478b04845f1aec04241ed933a23a20efc1df05a2225c01581ed10fa0ddc1c8838f118a210c072878905e223aa0f6c2d1112e00ac1078789017a02fc072891f1b961a441b5829f0d52148c29a882683bf0b4444b802b0fe6077c0f682ff045e14e429185351086372c5c4838f10fa328c05e80bf036108be44b8bed0dca1aa443e822f0c2e0ddc1c781e903d62e24462895510850bfe0ef82d1112e00ac17f41ed83be0b4444b802b03da) (ReplayFast.packedGroup 6 0x232600680030016231c26f8014918f204427488110ebe1b0412cc5bd0cf101b612c806c8bdb17b403647318e6201b21e5c3cb00d90d2e1a5806c892f125c03648bf981601b2435c86b00d9229e5bb806c911b2a9403648719ab601b2431ca1300d9214e478806c84f309e403645638ac601b2112c22500d920ce630806c902b33f4036435786ae01b2406cd0b00d9202668f806c8fff37ec03647fd9baa01b2337c66f00d91fce57e806c8f6f1edc03647eb8ffe01b23f3c9af00d90d1e1a3806c8fc725bc03647df93ee01b2250c4a100d91f5e683806c885710ac036479b94b201b23becab900d91d3e5c0806c8e372eb4036466b942e01b2325caa900d9177e671806c8bbb1c6c03645db98c601b22ecc8c700d9175e5d9806c8b972fcc03645c794b601b22e1ca6100d917064e2806c84a7094c036424d849a01b2124c24900d90946128806c8b1b1634036424f849e01b22dfc5d700d916f6335806c8b77176c036458b8bb201b22c2c5c300d9154e2e3806c88e7170403644698b7a01b221cc5bf00d90f6e2dd806c8617162c036429f8b0a01b2026c99d00d900fe026803e831b115c404404d809a13a4408403f801a000c0058485010e1124026803f08d211cc40886c10aa615ca026c03f08d211bc4088043007a01343fe843b02831774036404d831a0034001800b002a00fc239844b10220e143af81410c3a1af43f688c9061601341ed87de809b1d7c22b880909ca01320a0c00d0006002c00a8495031a0e144088089007e042427284770bfa112c021804108ae202431085cf101a19ac1ed87df00aa050437d86ff0f1e1bbc322863d05a618a42e5857f0872167c14b829f040e274c3f3445780da204402180410cd6378a0c6c7d7001a000c005803f08de11cc40884f1099e2b5c07680f30ee61f9c40884f1031a0e4c40a403f807e1f7c22583db9022022402180410c66338c40642fb8bbe01b201fc00d0006002c01f84848283112c0068003001604bc09681a1035a03343b9845714f901361c2810900aa175412d808900fe1f8c17d820305ba32b413681a10e1e254c1ed403f88962044044800d0c661d3c406866b0bba175c3fe8809007e013432584e315620502325c811101a17743fe85d7101219ac26e8673197205061c2800d101a00fc026864b10220224043807f0fee200401980030016005424a81090a8a2e1c0578af50756140c40a86031a8e1abc69f403f902219ac01e800d000600fc00589fb002a12542a284df09e20034001800b102200fc01e89fb002a05040c681cb102a1dcc34086030a2e1eea3a7c089089618cc02180410b8b1714036464b808601042e685c5101914ee2e68811008601042e9880d101219ac64f44a58a461d3a235c46b0949115e292853708ad025e0da80968a4f035c648447b8c0618f21c2c7eb070a11ec3af853b0fce192c3f58041001a000c01f800b06ee0de43ad877306aa19843be879b0d4e358c29384568efb1af440847778d7a1dae65e806c8ebf0034005800309091d3e29a84568c97205429d864a8e87172c036464b88f60dec3f3453b8fd6000c5758d2288f71fac044808700fe01040068003007e002c57a831b08f60d641d7848580961e2223dc7eb070b19b440840ef817a1caa036c06d127503764d4842080db0374036892f01de1d0c45340dd80da24bc35d852b01b90dbe3c087f4831b1fcc33c408f8f0e1fd2036c18d106603bc453836f13ce24f4036808f0726214c0e5837b11aa0e44446848502da141c0df806902921ddc1c2880d149e299c2398d1d05160aac0108904870b1d7c047436f831a20cc49d808f08f6155407788a70fe61a946cf836f10c623a468e83850a4e214a23dc0ef114e1a4423d88d50a760de4429436f81de229c2aa87f3011e20343528d9f06de196c5f5864b1a3a358c4468377071e2354429870101ea15a40e58b4902ce02a409c464b81de229c406852710a60e3c1bc888d11aa1e9c38089f516150dbe2aa87f312c906361b7864b0e9e023c32580ef114e203449e839306f60e4442988d5111a01a4242887108e614940c18d1d0bea184c5058935055614c449d877d06de023c28680ef114e20343b584cb067e0e641d784e1031921c6047864b01de229c49e837b11aa0e4444683930ebe214a431c0ef114e23a44f383830c2a2232416c3af06360d9224dc49b05ce19123a6cc2718710aee3e187950575117655a8c6b150d0dbe32580ef114e1174429838f06f2223446a893b06de24f4348808f0a06367c30a85231a3911761b7893d0a72023a1b7c08f01de229c406869913ce0e4c1bd839110a6235444687a702c615020c6c45d117d023e047882d127a0dbc07788a7101a279c1c9837b0722214c46a888d090a18fc0bb818d039e299c4f683d4811f20b449e836f01de229c431839306f60e4442988d5011e2232242c069101a1212047c06901de20343a68591079e0f4405b8d3905061ddc155822b043a14c404789010bd1218e601882d9276037435e864a901715143b6899109ae2a6c45941af843a0b120d1c49511961fd42a285150aca06bc0d18ce5056e190a09acdf1026a27c2401c14d1b391fe60af85408f4f0f741eb82f713d9037607788a70d4e2b2c355847b11aa18741bb888c80db03bc453837b07220e4c46a888d10a60374074806c8bc7)) (q (ReplayFast.packedGroup 6 0x21419380151a9e385429a8523177e047c4138609004a2b1415881df004e01e4041808101420c8c1908788814306c447483650792032411a83bf14463492012c8eb002a021470a811f0c12239c6a785230a6a209c5df850d1046210c0d680d5004a028422f872681431a44193832b15820c0445788e906ca0f2451f83bb000a0bb40378235014629ba012c8270d2207d41038a6f10c2028c4238079004a001426586671cd1021e0c28c2080630e8c45f4015802a036a00bc0fb15c1005602588e5014209140d98699064e0e4c1bd884f11a201a41308087002e248c018890d046a00542b887470b7100c631f8741038202dc3428031050624042f484cc802f09140d9837b11a20e4c42780690306005402588e5061a0a2c22380750556008415885f10bde1a4c41688bb0606005c28680a110da021c49682070ba2180c130891911ee20143408b830d3a24c43dc87c50f7e258439487190f2230940d48141121e164441781cb037e24122c8c303040e0c245c886cf05ce1d320d4c5bd0366180c050886d0ba2309448c88f7132e16142e5882f04760b9c0d44087848a24c42df8087061a060c400839a810f091403482610b221b140bb808704561d1a3cdc44705551d1e0e080b7094a36122b8c24500ee15c21d8c7a7038202dc25283b107a915c6122806900ea01cc00a807f0ae11cc64048a2713560bd63cd85de85db0bd4176806e835f087c39840a18142036a059c3af06362232050c0a1109e0e4c0d940a1848a012c47282f302ae028446881af07ba02cc1e941af848a01a405b8541029205840d780148b7305243a340a181b60dec0d94087848a01a448680150292060c050808702e1091612280db9146036c498449d97d6355a1fbc45b07ee16e424e47b385822f82376c1d50bb109be18989f10b12232c0bf826f02711b8e4ee80650cdd11d627885dc84ab050433d424583660e4444440b38366213c03f81cf075e0ecc1d8869900d201cc491824502da2c1c1af894d0a0e00545a384750f66008410e8009016609542f884a30fc61b0a122c9230a1a213c03481b30d0201fc1d788bb0732311471c88a3105e0c0c12286ed0bfa1a7437187b892670a7c3344245860603340fa82449247213c03f807300d2073c13081768c7f111c252829b028e18fa25dc9db01e613c419883370cce0c5c29884ca81b7248c4448933062e12ec06d8c089247248c0d98395155a213a49ac5bd0b1a25dc474493393c2036c1984923862a0c5c25d801b01b606cc1bf8c09111123fe2588413134d12ee18b831900290f2e1e580e70af506ce0d9804b11c906ce49889330d7a06cc222c5bd12c906ce49889330d7a096441781b30976228c49884c109da28dc47f84451b320cdc48788bb10da222400d81f502120b745c889b7149906ce491884f126224cc35e87ed0d4e006c34681b306fa2222497c32f066200ac4af8cc50465248e25d88a3126224cc35e89230d4e198455649238a7224ca47fc4bb11460cc419b83191c7512ee47f8930896b37040d540898cce196425a84bb1246050c02f817f0111248e32c8667119607541da8088924316345f5831d0cd1244e03f8366921b0c8450448ff9266012c5ae804b11ca23fc6e081b311121fb41bb801a83670bfc54b8a830d4e005430e81b291ff1a346b189a111120e3c42748f9805603f247ac3af189e23c61eb82c1031e02b403747018f4e1c040e284a491d3003c14380691cd1188614c862091c715142aa80af02120ea41d584db09ae025c5d084a9082a13e426348dd97d60d622b4c9011b0215a23edc8cb15f601fc5a043b780fe01bc3ed83d28007000c1db4135800604d23fcc0030ff11e9e00187a691ab000c618468580061a12300c0030c0118fe001863e8a9b000c2a644138006104a2b4c0030ad10276001809c8a83000c2a0459180061642323c0030c8d14c600185308e03000c38042e980060ba2467c00313490b5e00182d6867f000c19f457b800615ea440c00311010d5e00183569197000c6f8466f800619ba3f9c0030fe523260018de8918f000c4f5469780061a5a456c0031601226e0018d268b2f000c2cb40b7800602da408c00318f120060018ca28bb3000c2ec47f780062ada3afc00311b914ee0018b32894b000c53344578006226a1f4c00307d10fbe00183ee88a3000c22844538006114a1f6c00307d9111e0018a0a870b000c223418d8006293a0bfc0031495024600189f48113000c51040878006284203fc00313d901be00180908063000c07b8407005e008c3108a670061010e14f85bf0b69010612485c4807f22b4037883e807b15240bf8560806713b4265400d8ce61c6a001c00310220224021804105f616f4005c5df0fae154a001c8c7102201fc021803d001a000c00580330eb213b40a089fe806700340058003118e005404387af092a00fc46487610a760e1440887f7100200cc34085450b7a06344b286030f5a1eec6368109015e143c289862b0c5a1abc1d589ac810f00fc1c2800d0016000c40888c7002a021c02587890b7a25943d680af170e0e6412f8e150fda268c2528a650bea0d8a01fc00d0016000c408803f0f5e1af43af403f9192000c006800b0ec214ec20a8811118e005401f80430082125434085450b7a115c0c684090c061eec2868c6d0c5217143a186731399) (ReplayFast.packedGroup 6 0x1fcc089822488bf14fc246845e83a30744037463f80fe0d9231bc19103b9185e20784728bcf06442f346118746364a300c44908aa187a28dc51b08861de22f4c30313722cea2f3c2c900dd172e3d383d503b201fa2e0c1e90a6116c625783c9128516ae1898beb0cd116466ce8b2d02e915f608f8bed15e200422bcc6151781025604a81bc8aef012c47540db81b616420d1c0db034502ee06d80ba8aeb036c2f342b781b60ada2b9c0db16cd15c606d88cc8adf036c507455581b61baa0ddc0db0375154606d894e8a7b036c4ac453381b634fa297c0db1845146606d86368907036c63b41bd81b606f2240c0db187111fe06d8c2688fb036c4d6447b81b61462221c0db0d9910de06d86d4873f036c3a4426381b61b9a0edc0db16b5072606d876280fb036c03e416981b62e3a080c0db0201048635e84428117022c5a6411f8d1e1a34330865d1aba04842db811f065e2f3a090c68d0d1e357432f8121039214d4266816903b6084e10c80e70709076e08f88a882d3072429a826302d216ac33986aa83931a343478d5d024205a42d586550cc20044009804b0f12047c5c581c90d56221c19884c10cf1072635e875682d31a343478d5d0caa19742d8869f0cee2c8a090c68f0d1a197c01580090a6a133208fc1210d1a1a3c6ae865d064e05a408f85bf0392076c346868f1aba197c14984cd064e05a408f85bf0d2216ac355825f1ab237f41bb842c83b71a343478d5d064e05a40ed811e82d31a343478d5d0cba05a470686170b62076e2df885482d31a343478d5d0cba197c14984cd0caa05a42d885b50c2e1a7c53d84431ab105a6346868f1aba197c14984cd0cba16fc0b481c9964616da0b4c2131ab1048634888f2823f1a3c346865d0b6216d430b86190026358207ec04b10f9036e49285bd086e242c492816901fa24a406d882b039219dc090811f03b621a208fc82b124a03f408f41c981b620ac0b484371216137c49280fd1252120c23f847d0b9a0bec4348055083e16fc384891d0f4211ea06dc169086e242c26f892501b6227c240847f08fa13c407989970c0217340e484a90ee22fa41cf41c981e613c431781c918b110de492825589da06c62de825482d306c407e8925048a05a20d8c0fd125210dc48e8925046a14bc2e6860301fa06c4494452f8cfa249221ec1d7027910de21b89248797162c1e54437846a17021e5c1b307960ff42e1857b087a10dc111822d01e63592296c58b053e291a0b4c16911c103f607e890b090211fc23e8925009616f447086bd0ed619e4551886909ba173411a89651056015460c8dc9181d03f607e89250a5716f40a08aa28307060c15dc2610d4d05f630182ba82f705f40bd451f8892200a183c1cb060d147627286de830706cc0c1450b8a4a380213bc35b04ed13e627788d889e7155436141dd8aaa0772275c5550a7913a62aa84f889cf155436444a38aaa128a25ac5550aa100562ba8014893f15e400a44758aee005222fc5730029111e2be801483b3076400a41c3838600520e3c1c7002910a628f80148793147400a41d783ae00521dfc56f00290eee297801486b3127c00a433f8a5a00520e6c1cd002907460e88014861b14cc00a42bf89d60052130c52b002909163608014846b13a400a41d383a600520f6c6bb002906de35f80148367139c00a41a98c22291a0c1c65f0d1a1a3c25a412389c2048a090c4810906060a06dc1b3105606a4434847f036e048400a80db125207b42e681410b7e242c48e860316c22e7c61f41ed836620ac0db812101b624a400a81a910d216f42408483147a242c0c181db88fe2d820dbc5bd036e19da0dfc4f3002906de0d48869009a247410381b3105616f4240847f0282242c65c80150dea1e645b088e10ea61d743b686e10e32136c5438b910212212c16e88b711aa22120d9c5bd036624a46cd80db12c906ce0d4886908ea247430185d103631204241847d0d0231b20d4c5bd05f606a44948025954619dc35d802483530d1c415876b0d32047e09082fb0b7a120423f8a3d144e1bd408f84db01fe042445b824f06aa19942a9411f92f2047a0c1c753132234ba091c10909b5048649286c101f9047e3e681b681fb012c47040db8d7a0092064c64b081d02b6239871b0bde19aa012c04b00490276034833f119d02163d0863c804b00544758025010a07b44734085804a23b447586c7002a0214411809d0002081c43e891f188e17443018681002a236c3f888e10c96237c2728d47092a0154286850f0a261514090873718da1b8438c81a10c562e4409781070bcd02764758015010a21843ef811f0ed5009634c88eb010a00540128377071e097c4218691134614e44c1811f0c12239c091886105e212b44678a2d099e199c32c84b105961e241ff840f05f611ca012c01511d60214411887d004a14e404e825f015a1a3c25789a1023e233c05e858d0cd20c7425940bd8cda12ca056c08511d621f404e825f0a720054411824113061aac330865f0caa1a34617811f00ee13240ef80e514f21c5415f8a77014202f40b98a75032e02b205ec0150122063c056c35909650286214806f015a05ca04ec5390d32076c6a7809d0d69009643e88eb010a0c9c00a88431b960de434880250d6a148c25788fb023e2284138853b01fa142c05e8367033e1542012c69111d6))) (q (q (ReplayFast.packedGroup 6 0x223c0948313065e28dc55683491076079c1c6838110ca21f2094c88f0cda09cc4488877159e249c1c9825f10760654212885902520a0413e888a85031a043018cab050104a61748045111e09cc43b89270cda22441c9883b159e097c0ca8859084a1f84289869b0252222c586828112a20c02140c23b075e1c44140825305a622b2180c3090ba21e3c1e0870d0b4a3094365864f0a4d0b960fa885284fb34c4094c88f025219b42df829f0bba289c006887108e61ff42f785d70c1e19aa094c1291106192c4474129911e09f4172842d009621f444785d5008a015417484e504e6224443f83b50f161e043c286e10f1e1bbc026888b0c0630941fa8af905a60b6417384831a2e04a2172c42d111e0b94025887d0baa011402a82e909ca09cc448887f019a00641da877f0f161e144b086e10dde0134445860315f20b4c1738a3706620f5443c830107321d942b7442d8baa011402a82e9092a139421087090f060ed6172827311220ba41da850d0a2e20ec07c8b7d155a28ac0f5853112010ed63fa82e885cb21dc025887d05ca0b9c1da83ef808a21dc2ea805504b60ba424a84e504e62244447887f0fc2222c5868acf04be0f0437d87110eaa09a4210823b07ea109443c87650a3203440ed87208783180c2ea89510f1e259c1848c250ca22fe42b5853c876b013444742e5808a175417482731122223c1728af90bfa180c44583b50eba1c645c881f50bad0ed644785d5008a0154174849509ca10841f883798b7e19aa172c0450baa0154174849509ca223c3d487a10e321c241e28b910842222c0fa83f1008509ce07e869904e6223c172827c8693264c07d875a85cb01141748379107606b417288770692222c34c8273023a0ed41f7888309ca03ec51b83371b3221e40fa8109195a0b4c1ea83dd078218da1f7c3b5111e0b9443b869904e613b407d83ff157e19e21dfcb8710f50ed612d82e510ee223c1a4869904e60ba4022811d04b20ed432a8691068221ec5c38878876b1a9c4c984c11afe1d6a1bcc2e510ee03e417288770d3209cc198866113410b96172887906f21a641398045023a268429c865f0d1a1a3c3558b7515a6203407280f707090de641d83b50d220de21dac83b06921a6413982e510f21a946cf86230bea20b41bcc37910f50b96172883b008a1a6413982e90a722e1c47d435795861c9c53986da85cb011417481ad0d3209cc36d870306f21e0c17288fa8693223c34c827300990ba6447823505d10d06189892e85d3223c07e82b5848a096214bc2350cf109f63b5885884eb09143b54225846a19d2107c5bd00bd011640d8045088a223a022c81b04e60894447820f009621f402284bb10ed0116122868109e221642de85dd132e222c2e681410c06220c24a827510f20c0c1c9883b03962cc40a180ff008a09f44b0834107320f4c1698b5284fb1e343dc865117d21a7213ac5bd132e050444184f10bba222c340854509be1eec28684c9099e199c25483f110161e345354273885a2242112c0ed107603cc1c98876841f0d1c44741bf837e229a0a9c2bf087904d6439899313ca33ec3798336826713a426340c786f60f4c1d7825e80c715dc439813300c6223c29080b304be0ddc4544089861617ea031c24f05e602240bf888d192e087413a801d056a02240bf888d192e0bcc127821d04ea007400f8063158e16ec33380c70c020aac2fa8ad30011031e4468c9705e6093c10e8275003e298c1c440898166093c5f58b29192e0d441cc83550102020c03185bb13ba0bcc41a8abd06922f1c0638daf115202241e687b68113097c48a84e30d1619741858297026a0efc04482e90d52151442a850d02a504d6597840916be298c30f406385e62fac127880904fa0d440bf83b500c6103c2a987d70b8904ce43980030aed037e2078742811306dc35183bb0852004202fc6bd0cf1016e2298451070a13ac11f4003849e0d5c001885304ea016c02f806d992e1762001c3570006017c13988090bb1000e1278beb0266020c00180df042208841a440038266020c1128beb026a000c107858d00da18cc2f785f7011219bc17d80b31152097c1dfc37b127d02265f5881501121aa2001c24f026a2fac1aa81130266075404183570dc614c41a4802b004e28c40a180030c66112c25182be800707540a1824f17d61b8c3db83ef09460efc00143ef8cc6119c266434988a60fbc31987b6826b0c7418f866502660754041824f17d61edc09a83490c6604e40158452826b04cc0ea835707a504ce1ab85d902fe199c18f831d0ffe14c41e98133026a132a055c4cf18ce02ac0a146eb89620fb2373c4b107fe0fb236fc691057506ee2af81bb0ac1168641088170b421dea36ac85f0e6620e2366c4ef12851b2607d844c8abf157c2b0415b82b62b02363c23b067a33ac2e246c380ca13bc0a1455f8136157a360c0e701f60e12095c9e10d810256095809502591b064c98773044e263a35fc5e1107d1aee63589948d6b19cc0124205840a035c56045cb848a172a0a7c3231226053c03746859196050a2c2c1630a810be61048b8c84df16fc14f858484d7013c1354119918e0be40a389128197052464780cb0766046206fc0df022609ba33ec2610d45136e287847c89ab135426d84ab020e33921fbc6ef12b616941fb8644808f0b9c023826c844b) (ReplayFast.packedGroup 6 0x3b45a489d1099d071625a8081038a0674329429380962722147c04b112d08fe63a847e836306c444e423187320f520f9c245052d07460e881c384b627940e141d190aa07440f0c77710ad07461bd883c8387264c67b898f0ee505ae3538d63052504fe0e181d0814304f46b4813e8117197c346868f0c8e133203dc0a103e6022c475891500f620d40c185390462047c1fe85c315e22fb40f08b5f1ab212bc0f5892111822e1c12f814d02d508c60228937041620d40c1853906ee097c11886911306112c1fd823f051e0d941b382cb191a0b0412380cd11ba230414a8ac085830fec2678ad30cc61964215429589c21c7c393876d14e61e1c471428f86423564480423f87320ebc05788c08463060c29c87571306188c2fa882d11821a1c1b282910462199c6ac83ff099908c61b282911ab2115a045c1f30142067c193808a82cb13b40d5408b8d7a192c0b280f701ca022c3ac41f3814207cc29c88a9155a28ac62b80f91a6d07ce34c81f31c5e08c44e48655134107ce27681f311bd08c6717805f112d01ee050823101da14e405088eb122a0c1c277873d09f2375c03d423189e22b5432c805f033f095446f40a385f60092050c41505e202840f980a3033e10540768539060e31044808aaf115107ce35e816501f203940458d548147028411f80450146067e08f898315e214e44548b2301f21b242578a6318ae32644b8415589ca20d2051c0a31b8612544548135106a24dc16e820301b3181c66140a38a7222a41e2852081430bc411f8539082a02840b286bd0146260c32f811f168a13346208154814710540b286bd0a721a7c0cf80a317da11346ce81e11aba16a42d784af0a3e052c44081f3060e103c03d8083052a18cc06c825f04620a0611d85c4846323042a28ddc81b3036418e8281069a2c920f9c539082a059435e819f01462fb40f08d5d09d209c20f0c539089a2fb453184cd0afa004c1f6419f8a7211bc23b84cf02ab0c1c27440a3882a05941d086bd0a72188c0cf84cd099e12c42748307039605c40f0807b0102028c04f81550e8a24120f0c1cb02e20e842b4801d14ea04e20cfc41502ca1a7c35e8539188210240bb8175060e00140e080b702aa0a3c2748c9c82cb14e41c6816481430c9c178853901ca067c35e838d0d56268434681e1011714e435e89a10d561a34347801308ee198432e838d0fda1dac11882e1154e022c0f982c101410b861ee83d514ba02da0f0c0e501ee0e14311419f81ca03dc3d2823f008a07841bb819e85ab1a4408f88d2833f14e449b825f023e2bc45f68321002612bc59b8d83033e12d20f3cb87118107860f0837704bd0786105859303c203b40668691130617f424a85cf08e21c7c39387250eda29cc4ad86ef0b461524322863d07e60fd417082d5101e20d427281e688e3082c1958ac10c9e167c3c887a10c8a0b74208c06311810bc611f80450822225c23888eb095a03b424588e70d32000443082f106ee2312245c539071a23ac249860888e3104444b823f0a72122c23884c909ce268424988ea8a93082c2d244e7985e11bc35584e7092719c435a447187e214e420a80450cbe12bc4c184710bfa239c62084df0b9e082c2d281771a8a1e52245c539099a133c32c865f13421ad4475447195e22fb45c444118a7203e420889011559104607c8415091628ac0178411130611bc2d78408882300bc29c865f0d2230bc08f868f0b2211c44af841089172ab407c83191c6e0cda018c68b006108fe11f848b09262682290c0f9099a2404258889b12e1135624c8644891714e408f848b092707b4475448b876a08d4475423f8a7206dc0e9827d0dbe197c346868f0916004c008823f001208d43d2448b8a721aac5508ad308ee127c072872b02e50a4634983210521119e32e830b0d4a367c3114465849a2b9a058c1a7075602c221ec517140910b60db82610d1a1a9a20dc4b1023505a663e8168830706dc0c1418b81e601843424105836616c2058c105016215240c5437395860dcc32843ef8c7a0ae42a843c581f21cfc19b8b7d0a610efe2668ad309260cd21dac2bb0d56197c346848b098d0e3608f86a68693047c499430191e20f520c7c18f00dd0ba62f5861685030c7468d40d98a720c1c07680d90146113403d427d836e0aea139c6030601079e31587b509aa106c241812c82531b9c26741198616169a07ec4c9168a133c25885c106c9011607e82e9025221e4022811910761ccc1df41198232011417481ad04e6224428b846482330ba413988910a2e03f434083810d3a097c301831513a6222c1988219069103f6139889110ee03f408c83931075065614f84730e3620cc2f785d68233065442c8119110604a443c804503ce222c2e782731122180c44782e9092a1a042de82fb144e15140578b8718da0e6412f862908e6171432e86650616189a0f3c88f025221e417480450bca2bbc51380af170e16f414f856308e61c6c1cc825f0eb617dc6474119911e04a443c82e9008a33d4276865b0cb219546d180af170e0e6412f8c8f06ca04643ad828d115906564478045023a096c13e81e70f62019c0ca427d90ee011444782731122096c17487e111162c342e88255110601541f783c105ce1c441e241e7911e178c12d8195825221e41748045111e103c5c385dd092e097a094c2731122)) (q (ReplayFast.packedGroup 6 0x23ac08284f3061e0ec442a430f861e0e4c454430f8452170a0dcc1b9019508665c3825e8373175448a893f023e115414f804b0b9a12bc4438a0107fa1b94266804500f621541c781b88197032c2ea893f122a2c8c29640cb861e175448a852d1bd6011406583911151032e2968deb07fa0a7c2e68a010d32012c4758339043208b416386eb0de6315c2bd84cd15a613bc1b684eb106a17cc5c380cb04bd0c3e2ea8915079614b44548b231bd624fc1c88044816b112405a830f0b69085e10b8044861f08a431243078026002400883ea86030b1c19b40b598aa02d20dcc1b911510be6134826d04760b4c3a18bef07a90b2e12a891681b3080c2e982dd092a0362160cb870035097608f89d6843f087c02241fb80e2208a0ecc25300dd071e4c9848480b714344f081c7048a12ec4c9805b044e08a46bb838508a61d9c22887ad0c061a04275869d1a621ccc6c38e070f71016e4c983371456016a0e3c1fb13c212ec4c981c703a6165c39985e11456006c1138b870f59071e0fd81c707aa264c4f0825d01f61304360805b08a619e40ec865b0bce01e45d7861f056109764c989e1066e0cc4113865b070a11442758296838f264c25d89e1094a071c0e0805b066e0cc4113825d19fd07ee1ee87a707ae129400d8197097607ec12e826b8b7a0a5a12ec99313c2016c19b8331044e1eb45c38aea80b703ec260805a83f703e419b82a302d906c604c88a882b30af42af82628133012c44b8051048a013402888a502b208d404c40b18fee0112028c051103a06c427880b0836316f40288965103901460d884e5092a012c44b88990a8a16f4028889304ba013433b876b114a173442d80550582225434582cb11560b8441e81ad0aca1dfc3c589910dc21c6415e86b7025e31f41cc80ff069e08ec135826903f6120a170c8d500f50b2e16088950096225c0d880511126097402688a51a8e0dfc28b82ca8583012c44b8051112609742de83af144a0c046ab405182122e1c028825e84bb012c4e486810a8a06c420a840f023a125444b880d016219cc17084c3097e03744528c410b9e351c301851718da20f431485c504a602dc0bb40dd896e19cc2de829f080e003423988110bee2cd2058c5dd01b9014602881b1092a139419c841511321f9420780af0a8a1dac1d5885b052a01542ea88a501621be437f87030eda2644374878309ae10844ca864909560fcc0da8b70816306c43b5885b0baa015424a84e511321f9428e812f035a20f44d188ab0a66351a028c1b1009622643f289c90d0201443a9875d0e12264405886e10f0614740578bff0fea0ea4315851309b5014634081b109ca22643f28051015e15142ce83ab04ba1db44bc81b50efe1f343fa8bff0a26143c672405188160b0442d840b036222643f285bd0fbe158c17d80af0a8a0eac17c82e1096e130c25f8051114a0a7c52f824308ae19a2028c49509ca173c6a3842100a214ca170c5bd036202b445285cf05c10be62de840b03620fc420c82e1114a02b614f80ac85e317bc23942e18b7a1a040d884950c06351c636850d0a2e18a441e84731aaa3462160c1b1092a139419c88990fca096c2ea80af0a8a0a541d588a50c06351c3578532852b16f42df819485270eac23f851917c908fe28c8345047e0d0a0d8c89d09da06c2147c1ad199a10f212ecd35132908263018af882b30a3c11a8293115605641308a830c3a30b413e415984c2164c1da4099852a20740d882c110b6015406e89c7114a173c44988990fca180c04c862d0c560564170820915da138c2a7854b05e20ef42108c9b0ea60b9c4b0857304c5082630185cf0fa61f2c3e787350f1e1bbc10085a50c9e2524104848104ba1352170c8a5103a22643f283f307e2180c02a85cf02120b842a7854b0f6a15d424c864519421ea439a823d15760c3c29e42e18d022bb467082e082b3026431688a50c06224c34085cf0096207444c86b105e2056437c86fb0dfe1db43c789670dba309434e81010a1a0c1c1f884c709520be2183c8a5103a1ac4100864d05f3138c26b42f180aa173c10483f51b4e1e5c3ca87190de230d431c84e30841056635888a50c061a0440e8055112605641f882e189c6042409680cd0996133c254850d0b92135a0acc6b111260eac1cc862b0c5a22943018681103a01542e7889711321f942718109025e04b40d082f91936123424c848f088e11fc23e81bd05e2143463a84ab02b2160c2804099914a180c34085cf1126012c40e88990fca0b8438187130e5e1c243c8809885f30b4c1ec4101867a09ac17c81008133173c612805509c60424096812f01322aec5f883450c9e09742cf409989c601542e783a907560bc424c826b05ce026420f8c6d08420cec5c8879d09a21662178c1bd06e201f2170c6810f7e1e843e6869d0c7a1acc286845e85831dac06ec2c1036222941498295103a22643f28d470a1a12542e787df10b6151406e81a7036a14ca06ec05509ca12544ca878b0f061b8438480dd161d0a564528295036219b433c82930582125430186990cf6173420a8c030d02103c26f85450f7631b428685170c5225cc41e81cb01da28b464e81430e86176402b8d048597011446a883c852b096414a82c1848a0a3a14ac1b1114a096414984950c061a6420a8c030d02137c2a287bb0a1a145c41e81cb1662) (ReplayFast.packedGroup 6 0x210442287d903aa0bcc34086030b9e12542a280af081e16f417d8d4718da0eac31485330bbe11cc049824d0cba19941db44ad8bca12b42a5ca270a9316f414f85dd009a003417885d689ab012c42144ad844602642f284ad10ae16f401244ad844602641c8821e83ab0e4404c413189ca1bf4098418d8b3e1c3402bc5cf10cd01462de8679048a28dc02b8050822b063418d86ec80af16f41bd825f0636109451285d904a2045408981d50286063402b84ad072a1dca259c2a5003512b60e585d90152027c3a2892a88a30ce421fc39307222c4c41f8425031a094c46543f9872214045894385870a09ae122826a870b215434c80e101e21dcc06682070fb221142e8860307222c4c48f83210d02095427a88490d2a1a4c0098459070a20fc1818ac317061c7c39287231322256c37787bf17f208242b5839f05ce14ba1c2c3af0fcd0dd6103817d0f0e09543fa884884e7081c1394257842e095a1abc0fb0a3e199424642f98632039c24642df8dd61332168c0d506ad05461218323139605446ed42a586f60dfc113c05b0131085602d87a4838f237c35e89168257180c1fc40bd9202122c266408d956a31ac587405b80b60cf40e380fb044e0cda02dc05b09761af41da833d13260234291853500120fac12c84ed098228dc2de82f90f45023602d83750d7a0ed419e899309762a0c353845711020ef4330865f0cfe0dc434780f9065e05942a284e102560a9462881ad07aa1f1c4ca405b86ea02f40fa8229044e0854168805b0976264c21f808d18ba1d9c228838508a61eb4556884d035a145c16f878702f90b4605e84ad042a089c114804b06ea07ec47682d1061e1e2460184b30a1a145c26484cd108613b46208bb51a721a0a259c64b1a8e237a05ec9d301790b5e0d682df18d632ca05ec37504be278c05e805b065e28ac4c984bb066e04ac33380fb1c4606b416b87af15d6137434585170c2102f64f1804b017a0dd2205c40b0ea629b205ec1fb04be02f418984b2817b07ec12f80bd066603ec0738696895b089c10a86ea887f0c64113832d11010b2627682d70cce197c37588c919ad04a609484c885870b2416182aa85f319dc2e6833d066e0cc46cc81f5044e199418c825f18ba114c3d6875900aa2d5c38782f886eb0dd413543b58d1a13521bac24506ea097c18a83b486eb012c0f6824511da10fc1ba448b89161bac11383328917199c10a833286eb0dd4690443f846a10fc19f80f90916199c25884cf0a620cd221fc33f01f208d426443b5809618c21b3c4ad087d01161b38044816f02dc02241b98372011202dc05b00890a6614c83b487430a641d044678532119a03dc29900f505ae0b580448a8315e4022453d8f260112290c5cb008904ae09580448a3f37cc02245018e02011227cce650089005e00b804489eb24d402244eb91d20112176c2ed0089139e3ed804486830a641a044db8b7201120d7c1af008909e613c80448943128402244d59ac60112268c741008912fe3d3804486db0a641b644b78a9a0112256c29912bd12ae14c84f485b70b6c02242898512011217fc2ff0089105e14c8416870f0e1c02242c5858a01121c4c38900890e6e1cd80448327064c02242af855e0112253cd5f00891296431804489332b14022448f8532249a034c0690089123654e8044891736940224485963e011214ec29d0089120e5d7804488e30a64614445f904e011222bca97008911365408044887b2d04022442b894a01120c6c18d0089107e579804488332c5c0224401942a0112039c07300890a16142804485430a8402242a7854e0112151c2a300890a6e14d804485df0bbc022428b851601121fdc2990c490aa61548044854b0a9402243f38c2a01121f6c61300890f5e14c862280eb01d40224287850e0112179c2f3008908ce14c823285670acc02242b18562011203bc07700890f1630d8044877b187402242ad855a011217bc6190089087610e8044842b08540224227844e0112115c22b00890a3617b8044847f362411f42898b1e0a2212ec25d00890a0e141804483131a44190828d0c7d061e0c4818685570aac022411b9692046c0408912814333e4050409d813a01121d8c2710481027619f809c84af095c0224377862e362a087c377021e0ec21bbc3710a460dda1d8c37106ef0ec4353410f85c20dc41d88d9f0d4a34042f785f1106a017c276837709820cdc207874317c21ecc08743b18d7a20d21bbc9e51326388c5e8833686e30dc40228377102e1a441be882086ef0dc41e1807a86e32da430e868d106a15b454143438f0e129a170c83506860dc4346869116d220841a683c30ada0b8440b837d151a01121b8c835069a0d0c1e182e1102e27bc410836706fa01121b3cd630b350d3635e8342868b181c5aa417f82fe0f521a1c04b104508a61148044845b08b42c58a70867b2784022433b8dca011215cc645057218f205bc0690b0a073c05b85410ff20a0c0a481610f360c762988901099a197c31f4195970e396a065c0cb06720c740ca4225848a08920cac5bd0b9a096c51381951b590c7612a80ca861f012c47340cb8196174449b41b980d235643a085b90f49032e2e6829f0196112422a81b90d32175448a830f05321894523430f853e1734022830f04be0c7411485b50802315c5d7431d86f622a2187c6990096)))) (q (q (q (ReplayFast.packedGroup 6 0x132065c4f913b60cf410a409f813e04e205ac171009902b6230845b0f7501ee698804c80cf019c03d893f015a174449b85c30a5a02d432f85f30196112434a83fb04be08a40c740cb84362d7c569802b0426066a05ac067015a174449b85cd019614b403d893f016a086c2e1829f037219a42588413033506e614f819b045a315a0d4c1eb1ab206e205ac52d0b860a7c1fe893f0892115425783fb016a19a411581b10a7637d203dc0cb00ce02b402585cd0ba224dc1fe829f0b8614b408f81a905ee2c8c443807b095e298c3668669037302fc19688f88197019c5f580cb1181034e28b854509c2042416b80af12da034c06783ab0efe1e2c4b086e1047d02de02681b106f606e405b825e80cf16f405685cd147900ce1fe8067053e170c296821704560f141f686eb07d60c1c62d8033017e14144bb41bb8baa237a056cdad0376096c05641c587da147a0ddc5d5122906e61c9804d06f606e412f419b872206c20c7c37b0361030627780c083170c6c29440f18a4a0132011c0f10ed2050c2ec80231591061e4698b9b117905ee1278beb135505be1a8835304a6063a020c40f0081042e46f818b11d90416176821d055503ee10e82c481f303e402640ed90e6016c076835b0daa03ec02588610d7a041207dc0ed062a264c6cc8733065e03ec3b081e902de21d45658691021505be076835b0daa04fe1ca805a820b0e5443a40ed84be016c076837f10e903b602588610976206402d807b0d7a013405680ed0caa017c14b834109ba13b42a281ad10ba219c6248d0e81db012c43086bd00b601ec026868b0976206415d86a70a8a06b4270850d0b7a336c1a08c3c81830c4c06085d881530ff408282568103012c430406b900e0eec2148c2f04821a92034c18702f6265202cc03d0375007604080a904b60074025813f02de164c0cd88ed00d2071402588ed082a13c403581cb166203b4286814301fe37b4254854509be01643fa41c583360c9c0e2827704bd0716026813f082a13c4054804b003a066c4768069120e204c0b785d3071e07140e68115118507362c98339158603343178d750cce12bc2588e6902360a0c465813c838b137c38f87270e4a26440d1c7870dde068a0cdc5bd045e25920b7c4f102de083c278801d0bba24e20b7c04b0c120c3a09fc01d0096111412a81c6818b2d241b5836303360312063c7f5137e343a054c04b0152007406384f1041d031e1a38874810312ec04c401d89e21a64025801d010201c444b80c7067e073420640c7809601c444b8699123d02a61a38860813b311c04e891e8103007415a4069848a111200ec01d04b101460638391085500760548699180612ec04c801d06720144076843e803b1a6460184bb013200740e583930099007634c8c03068e12ec04c85bd132e173434080810c061a743e086ef0f7e1e4412a81c5054a0e4c1c8825f009a03b4598806b00d2142c29b814309b6007432883f109962424333811a803b219c3b08c070412008400e828b05a60aaa054c69918060d1c040813f058501ae076806b099d0206286829500d6145c026406b81da072c59881430992277c0118659132e10cc03580810152027c20d816f0e8a29d2161c68105861a7209fc3470c16016c04c8393027e0132161c7c30f0e1fd40568255122104fe30585fd01da072c5988143027e14dc29282c300ea00240b684b714e90b0e09f8525058601a426d86eb08a60e743b342c394ea05b4039825500d504fe2688c9d13be2d140b8813f09d629d214ac50d0a2e133c126c0ed009904fe37588ce813b0cfc034809d119e1bac07b807509a2133c09f802f058508f608f833a83a70e0c1c7807b0099070e19f804c81df03bc24f418b85ba182c5fe416b83a60136026885481bb06dc33e40db986e0a1c19082430c7e0a3415640c18106062a050c9670f1e3194306839681270a7c08f8bb1146e16ac0608412809b036c02688510b7a028442b809310720954424829712ca205c02580d910860ed46df81c302d5036e05088570d7a1352050c0a101ba2142056c04d0bba16fc2de8a27015a0a52050c0a10132036c25d881681b7036c12a884881b7036c04988390142026402d82030ba20b745c887130f420e2c10482451085036e2de80931072028404c805b05ba19dc0a0884901b6205c02a8b4b012620e42e880a10132016c16e87130f42082414b40db9c6619e2050c699123e036c22880db0bda1a6406e8851123e036c049883907f2091458983851c660dd42868973099e32745a2811b0141036e049883901ba21442e888fd102e08f441f825501b6212211ec093107203744288b130b7a1a6448f85d111fa1f642128a25047623d41228255109201541e08c5281bb16fc2a5829f0b7e177411e804d0b7a289c056c0dd015908f62de809303c3289c41941db848a06fa0e1c68f15060fcc1de884c81b7024c41c8055060621143ec86810c06070c11a81d10e5a1c445c8826905ce08f40f0850d03b619443cb8729040a036a0edc055108a0fc41fa84cf03b60334271872083c3180c34081ef0d3a0fd43e2872901b507464a8878f12ce0cac3288c1f0d39070e18186811706180c02a849509ca0f046a386fb0f3e143c2898765164d024e26a809304e904de17985208127078409b80930f92205a049c4ad03a2095442488510386) (ReplayFast.packedGroup 6 0x54428681ef00e1054612a8c82825f00142ee412d81e2277a08cc24d0386133a085c4890991041e143822d029a0daa081c0050f121bac0728d24804b001401280718fbe2182012c5bd04b601c401285cd0376174431d88e68143138c574402584b601c401280a111ce16fc14f863b00b611c400088ed0c1607ec46f810b00aa125427287a919361c641f88d031721028602d8471000223b430581fb000a040c46f80550141040e01280011806192a012c05b08e2096c00088ed0c1607ec002802500aa013c02488df0796239c31084170d020dfc1fb88c50f820c5434e83950a1a03e426782c913be132419a864703d203f42208b18804b016c238825b000223b430580050206237c1e588e7082e00941364103858a016c238825b000223b43058005082a0284473840f02d902865a58203004b1c443c780a1072a169428680f91171001600084dd09da13c411a88df104616f40028109115e009443085d500aa040c0d8805b021611c45e487a082070004476837b000208d4002802510c203fc2de88ed118a040c2fe860311ce09bc0f683790f12130c0a8410389e2208c0028109000208d40128861020e23b43f8812f025a0b9c2aa8cbb000223b411a84ed11be13c441180050212009443085d5092a1fc446d8107020604bc09682e7033e18f4314807d03f2015438c8269023208ec3e582150782239a0cfc79d13220462096c4f1104613b446f8001046a009443080550baa125426e8c9b025a2be2097c4f1104613b446f8001046a009443080550baa125426e82d90452326c096c7a907e21c640ee41198aaa22ca002c2350002090400088ed000a06c402d80e7872a00661bf80f91cb5001600284f1104613b446f8055000223b40cf88e70c060b0c2de8235092a137446d87f106f6081c35788c507821bec3888755025a04bc1348421003203440d3823b0a321b44457400589e2208c27688df00aa0004476819f11ce0b0c11a849509ba1fc400284b101ce046426683f1081210844f484590eba1d5402d872904e6225a08cc00111da067c47382c3046a13b428681190362016c08580a10f3d046625884f1104613b446f80550b7a08d424a800111da13741bd828f118a0a54078832302322e22073c00101ce039454f8896833f067c430826f03da0b3c3c441ed880e07b40ef804284df13b420785bf046a13c441187fd115e125c32041ed89e2208c27688df046a0004203804303da08ac44b810b16a209ba167c5bf0b7a13b4207829f08e6154c167800f0962176c18f83cc85db17dc31942c389da08d400081bb0483009443042298452239c2df85bd09da103c14f84730c5208d446f8495000223b415c8643162a0b644304229846a13b446f8495000223b42e78603057107b602d85bd09da103c2df829f11fe0de423984cd0bde0db20eec4f1104613b446f80550baa2b7413688e703ea010a0cfc001046a0096601876a800316f40cf88970002009205dc9910eda04242a284e10176135c3148b6481771db44b081090a8a02bc3638ad8811b0b6c375406b89ca015410385d101aa06b45438a93011a1bec38185150f1e1e0c5fc8b951329000617688e7033e225c17d814110c2237c00e882300d6000412083bd0a4612bc6418493100d01ae1c780d9053208d40f6827e800300040f6806a8003050446f82fb10c2000400e88230672067c44b82ed11ce17340ee8d4f118a103c04380cd0efa3902043c68b060a139402a820706561c7c3938725132229cc37886dd010e0e940968b9316c209a426980bb0b061c1a0eec50d053208a40d6808c800322bc2de82c302820bec43082ed11ce077400088df09be067c44b805505a204245c380d905321c844628d4f019a0ec2000c19f112e13c4249882300020b445c3829911f50bb62de819f112e16fc012419f83f6067c304811f09da08d420785bd0b7e0a7c47f855319b216ac11d88c5170a22ba0cfc19f082a0c340f681fb00e2103c176886102f60c9c457417b8626093c17a817a85db16f40cf82ed11cd0c36186864b11bd0c9e5c388c5062a18c2186c8e70ed621842de82ed83f6016c06c82c2858b0c4c31842c383da0a5a15dc44f0b49077600e882282db0a7c2df85bd0aa611cc2ed82cf0c6617bc520415782ae077203cc15700f101360b6804c82e705cc026417582ea013215ac30d009907060e0804c80e701cc026407580ea01320b3c167009903a6074804c81ef03dc026415f82be01320e7c1cf0099072e0e5804c853314e402640e581ca0132075c0eb009901de03b804c852b14dc026414d829a01320b1c1630099051e0a3804c828b0514026416182c201320a5c14b009905260a4804c83a3081c0e84159807a056204acbdf012902b628980ac81fb327407e427f871a0a6213dc2f309cd00ce2de803282a312c40a8409d891e027213bc32109e90036338800c84df012c255416f97d605ba06dc21701b5095e2df85488413173c104423f8ba20d12117c69512c502263498088845b0c84275419380b6064a114c04b09b1000e001827a838b161c0e2421d80b6129a0c4c083031108562de826e814b029423542138d822b4a0f5c5350a7906a60f5874b0351083e01b803915b21fa20e6c2fb04fd02261458088837300d401c8268831f007449b417789923274245405d8f4a01742ae417182ee)) (q (ReplayFast.packedGroup 6 0x6541bf825f072204fc0d841958096015c0ca81db0096015c0ca816b127e06dc15a81690d4e2b2c3ab835901df11dc077419584aa012c02b824b01f228dc35f824104b600840ca8834849709540d8824983a624fa108c873106a072c108424181da27941204141828202ec38f40e381c63662123c49d1b320944379424196fe26f463d419d87ba0f540e7807e80bf067402f40bd81f20a5420280bc84670cdc10ec993043907b60d381b50ab607b2114c16106c5088607b87a4842b180c2e882070f3a1ea43cf89610e52053c107851304e5053e4b3878f059904e6146842b05de051c0a781f9009903ae41b891700aa139400c81090e41023e179808e804f20d466f89148043072c07583311b320cdc18b82330042009c09c8171009a141c53a405f8382017a0cfc6990429019603289dd09de1b0c3f788c7033d085624386a68423093436141fd94c624040fe84cc83f713a464141f980ea1e920f6c3ef0c89042e1de810a830f07ac3528ce70215037e33180de82cf05345af414386a234a41a740ef856a05c40778172827b0e3c0d841198d4a367c2f783d6822f092437940cb80b6032c41a410b87e6301a083c4e3195902c60258057800a23aa016c0191b5a015a00cc019021624e44528393005a0064452810b072224e2016c04b021624e400c88a5005a0dec469402d8162239c0c3810b0032229401681a103960f3c1e881cf038220c4037828306c605240b1816102be0aac07e84dd09e619cc2768671022e24442a28a25132a050c45e402d8162061c08584f311ce00b409e80f1052a379c349828b105a22f408c8166805b239c19081070d2a1a4c6f38077052a05cc01681ec82cf239c0bf8167027a00b405a8291029a379a0b3c8e702fe03c46f3828b02ce0d8c0f6c147031f10ac1e94167803a059c41840b1831e234c47380b1039620c40c380a703d9063e47381570161050e05d877e8163050c469818f1062239c0c380b103db2e1c45e41678d0e061a0abc1cf038201fc21583d4828712fc473413d82ae046607280f70ecd030e0e182bf049a04640b38143027a02d421780c30e560052016c07f03da0d840164029828e00a20abc0b502e205240ab416783860afc126816683db01cc0168171029a052407b822d0ecd061e49b8187048a0c3a0c3c93703da0c3c469816b016222f400e8235038620c423a853f06d226040c341ed809607b447341f7840a12020f6c16b097d042e187810b0d7a24da0f4c321020d07360a6802d02e601fc0c8c2a106c5042e085876b126d042e0e68191126e042c1d0818f0bfa07a4437864b1b5907a643782dd003222944188aff03d20a64353865f0d1a059411441e980320e3c45241cd832207c449b419182160ed41de8ce71bcd05a615a86aa821733440858de70a6a1aaa085c68f0d4900ae4c982330a6200ac48083308033006449b40cf8e321b840fb8c3b019e05a2081c0f90216070c05e81b3020505fe14a807702e1055e03a8766827f03e46cc40a7816207040e7842b02fd017e0e7806e8033017c49c805b0032017c09f893880bf07b4473805b0d7a07e40fd818f00be0b4c16e83d507ba21bc0c88157014e07344c981e880bf07b447386bd0ed607b4473818f042217f4437883103f21af410a86a704420cc419b865b03ea2a8c02f85cd09da08a666f8910844314340f688e70d7a063c41881fb03f2033426089c705ae22f210ac1ed11ce016c0c78211074220c40fc86610d1a0b541988b871bce22f440686c084231af435286ab0cc2195419884c100bd07ee0fc81ed11ce1af402d81fb0cb619841898319062e2a8c3528d2d0ece17f419b8ce903ea0084013886f05ba084441881cb02722d2402642118b9a337c0a0891083f703e419841f983da239c35e805b03e3098411a827e83db0f0c18741e9844208443b3407985620ab4013807883bf24dc2e7891483bb11cc2f7800c8377007449f40e980ea03a40b8419f88ca232a0cec24b140e35420cbc07300ea01fc24287af06460524489417782921eba0b3c1030231054614c86a6825f093413882da8257198432f83be821703e40e18176820731040b840bf853e16aa00fc3ff001210ec00f8a62813b16340f84091829a08e2047c1cb07b901c612387bd033a12d2000c7ed000100b60398172805305cc14d8362804b16f42df82f106f1001612a88df0052009444b8005000223b404e8a9f188e123c0168909099e132c09682770a1a0a5433386eb1712117c1b58365038a01d40cb88e7020a2184103808f02f900b60008025112e311c54f8029000a00b407b80e5098e1e2414a80f102ce36345c4402d8cbe2a7c623848f04ee03dc375402984aa00a40128897000200b42368b89153e03c2016c029000a01c4016840513be2e22038c12f188210242378071004a225c0028001153e311c2478103050e041c15981df18fd01c60008025112e001464e80bf0f120c846234029825e00a42868070805300a4038c3f100e2112c0128897000a000454f8c47091e09dc145809107fe1bac08540918812320c62080f7005e199c0b882ab01220d92014c8e707e201c418585bd004a225c002800111da12e4334809d188e123c13b8323051614c43c483ff0052237c15585cf05a608243cf878f12ce04aa038c44b000223b40128897000a197c33f812f11ce) (ReplayFast.packedGroup 6 0x5c43d58794811f0084023801d10e613cc047406181e2133202cc059101e00743ea4059804202e402380e3019606c41bd825f00b2137426f80c30042011c0e580b7003a093414a80f1122a2d7c34980ef051613cc09c80c507b204ec030807e81c7230400e881e80b302e40108047019606c400c83030a8a1a042e880590c062e0c24a87bb18da143c289862b073e014c091847d08fe1f4c3e8810d0e6a1c144a240538032174402382e70936014c3d480df8e322b7205bc021003a02da02cc0190ba2008406581b106061a043018b8300b2030e41a82551051016602c801d122901663408021019606c418183c3008e0064277801d016e074428687810f960162027c70b04c6013c17381e2817306ec41b40a58a8a011a02bc5eb05d2103c02b40958d020064301869d0f8a1efc3948791097a0caa014c029085502460b880b500ee01d40a4814d16be03bc3d2408180ee038a023c0470161015e5d58552808f008402382bf03ae037c0e1824d012e030a024c65f095e08b2023c0df010206c40b58021038602540d98415014a0f0c1bd825f012e033407b85a101ca011c1d78419020e07a4048809b0dd60592023c0570032180c2e882070d021a64010810306062b0c0e88b830e3e1c9c39287230e5a1bec38887cb064a256c3df820f17f2369c3868c250d3a193436c847b09fe13ec57683ab020202e43658047009206f409340df814a037c01080e70225025605280950362020406f8021012a044e0c981b0821f016c51b833d0de5037e1c0825e812b039c052837b04be025401083af083205ac0e1805704b62fac0f985eb01be05fc0b380b481bf026c20787fc812b02941bd825f01ce0f0c01080df019a03dc2d080e5012a040e01f87a281bf05ac0e18171016a01cc0a3807f031d025600c80570d020c0c5c186030386081c6d6869915861c7c39387250e4625844c8832514e61b744ad87bf17f2369c612869d07e21b6423d84fb15da1acc1d581010c522b6404a823b09ba2b5c06f84c681cf0e4c052c02101da089c01080ed048a06fc01080ed046a091405288f301ce09ac49f40ef8d2608b2040c02102d6040a02bc05701de0202085c0e10226054a04bcb4503d2025a077c05701de076c43941078cbe1a540d540ef80ae0084077887510e60304122823501320e4c052c1c302d6111c23a80a502e614240cc40ef836e0984673810b0d5503b6077893e812f05c426780b500ea05241f440578096008404b805701da03be0db827d0caa0a5c1308b9681db09d449f40e7836e1b7a071cb09032d036607280f70f5d025e0108057012e030602d8134812f008417981b107260dec0e1816b04be04dc04b809b016a05c40a481f881370394110409783d2107c34a869300ee2d7a03ec0e501ee1e8a015c6030c7a1e7c1948bba804300841c880e7036100860258057004209ac00c807d0ba20b7410180210096015c04d8097003a00ac24a823f0f3a1ea44c88719018220dc46180550cda099c11d8c871aae0e645b9825e8183006403e8495047e1ea438c879d132200840258057003a174416e820301821af420785bd08ce043c02a826704761d0c31481190cfe2ffa015c0210096007404b809b00fa096c06081c7116a09645d88a37101a1304015409780fa008400c81b1003a025c0e980d9106d025e04b81b0813701f4010804b00ae026c0d8801d01c616f4076810f106d03b606c801881c70084025801d013606c40608917038e20a412c8b8704be1a44171409b803201f42e882dd04060084303801d012e337c0e98836812f03040e9891680fb025c073807c812f008403e80ed0096015c13a807d01da0084025805701820064303801d012e173c04d876b05f61af4513817b1185026e0258057012e125400e840f0ed61af4071883704be15143458b8518da08ec31485de812f27944c987510eb101f60cd80210096015c03e8235048a07c4010834b10e901f601080c10096015c03e818310ea230c336800b85f6000e1278a270006002a03ec021003a03040d8809b0032082c30383030306204c4838875122e20dc27282fb0a8a02ec08480af0df21c7c3bf878d012e0ea41d5832b0a4e167c03e80d11899026e00c85cf005a16f405189168043012c02b802106fe097c09581b10136091c460409b8032181c06081df004203bc10182dd101e0dfc12f812b0362012c18a8aaf004e245441a825b0bd62e443878713081e06041ca87a1021221ac08384f70756026c0de412b87220082077c1350336008606089150096015c49f8169004206dc13080ef085a1b7c35386ab04fe0f5c12f86610cbe195409584dd057e084c066883500aa2d64460815d176103be0258057127e008409e80ee8043012c02b82490362006406081df02d2080c30382dd04b6009c07980211b320df412f4169927e04d40c140ef836e05ac0b4819f0dbe1d5c55080ee8307074c0d8413f946626fc3fa412388fe2bb2060c2550181033e10c88c2818304fc1ca804b00ae065406788c1146e030440686f2819f012c02b893f032a060c00c82410ba20b744078903027e1054303824b04be0c5455788350a8a138408481ad015e1abc1d483ab00fa2e8406787750245092e0258057127e060c1258b871069092e19c81950482096c079836709de2abc18b805c848304d40cac13d027f))) (q (q (ReplayFast.packedGroup 6 0xb4c16c803900361a2c182880d010e036406880d7007612a432684cd0e1a0fc4637403b808e00642a382630d9e160c6b68c2480730f1c18d803a801719b467a800a805b143400c8021006a00ac087893f01320164023811d0bfa118c2ff851b0d12150c27e802d10ea00a400d8019040e174402388130672095448b84e500aa1254043854701a2035c01c8b9104d20b6417386350bf20adc18887ca807b0f4c0e081428073006438787170e0e1bc42ca842080530f1c014402d8cda008417982fb049e1cc2015c02d0056011c3408019006a0ce402c83c30042043c0d8820706f6180c2e8817d012a1a740a7878701a2035c3df87110f3e1f2c3c881b91656309431686cf0bf2013c1348125007900b601680470a2600ac01a80590042006408781b1040e00e43e987cb0e521c640dc827280730064301802b004200d408781b1040e00b402380390c562fe469787910aae021201cc0350042043c0d8804706f6097c1d7831b0a26143c3408339078610dc39c80a515da0af41d681790072014201dc3d30073073c0b7402d80ce00ae01a80630056006430180470d021a743e187870f821bbc3df87910e121ee44c8866d00b200841e182550006013401e80390076124424a802d10ce2fe417982e48077011c0108567057219140da855100761fea01cc0470a86012446b8866805b011c02c866d009a006430186810d3a1f0c3c387b9132204741cf80810a8a0562015c019006a018c3018021008e030404c866d0d02016408e82550006013401685810c5600ac636849510ce0dec01c825e8057008402380c100c60064301866d0132155c2ac863d00561ea4152805e805b011c02c803500c619b4026811d010200b2026c4dd09ca0242016c0470a1e144c221871d00c6000c01080c10032180c3368099078601f43e987d10f9e1b8438286ef06f600b40f6825f06520132040c0210fba00e4259407d808e143c28984430e3a072403180030032180c01080c1013201f406880d7041a15c40168d2b0b3d01f602385130a1e10dc39c806304aa008406080990d02029457682bd06f60ce41e1825f075a02cc0d381850d76219a02fc25f0dc201365fb8a24805b018c023800304aa008400c86030cda0f0c152825f0166289443380ff092a00b43cb87910dc21e8428e820905720baa016c0190c06011c0c6864d1375000e12a866d0b9a000c0164029810200dc0b8802901b20a1c1584049808e00842a18a890ac20e640d0843c80730ebc02f843c806b016402380350072230c49f8875058200841798081033a107c06c80490382073c1e7806f050603ec0bb836280930084179841f00920f4c0268dbf076605241af810508a500e601a80391182217400c8603008e1a042de82550fbe0bec45a84dd144e12542e785630a8a01f4636862908e615fc33180b680eb03c45af4039804200d406081b100ea00e41bd801a807301640238021011a06840e081cf085601fc037828306c6057c0b0816302920aac07e84dd09da00e43ee8545015e04241d580ac8073128401c40ad808e0064433802d1a8e12544ca85330f161b8428e408d80b202340568021008e02bc1cc802907a502b62de801900b2011c28684c11a8e02463f5867a811b00643018059008e1a04024850d0d3a1ee46a387eb017501d601080c1036221cc6fa802105e6011c279819c807303ec440403580b200d402388c3170e230c010893f00b6026418180470032097c0408075007206840e081cf006e10ac03f806f0bfa0a0c155836302c603f436984ed122d01d6010805b0132230c08e80470032033401fcac3028203aa01cc0210102011c026814708561a1c1e94035804200d40d880f9046500d601a80c2806f07040e7842b00fe01bc1418229056100d602c804700420dec12f80350fd200fc03e84e10a8a00dc28680490382073c215806f00fe0a0c1b1816102920c741554037803217443018207008e1a0404a81ef0d3a351c06880d7015a1efc3658791184900d602380190c06174410a849b040e1a041818b83011a143c2898075012200dc01a80390bd1024600c8309040a011c0468513060609cc396848102120a4a03ac6810e3e02444b0820e8093008404b80b502e213b40a480751882220402484cc811b00642e88603040e02340a787110371030e023802106f6097c2798157097d024602380190e3e1c944c8895b0a5e2fe41cf408d8d020c0c5c180190ba2081c30180950d3a053c06880d70f7e1cb4388879109020a4c612810080b301645f58091011a0b82048c059012220dc01080cb0362030c1bd85a0818720d412a88290042029c5f580c30382073c1e781d90285030e02384950032180c34080210a8a203426f87bb0a1a05c403a8c4105bd02460108047014e0074279405981220162046c2990042072c126817101d2030c6208a63099a197c04640c3849a0a64277808b025e04a2048c0e3012220d41a6837102a1024614c8021019606c402380190396093400e817101d202440bf825f0eae1aa468785fd07120a8415482a70fa61f2c2578a63055e1ca43c78211011f17441b9405980b2011c00c80b90d02023c41a88190b7a0bec12a86030fbe289c41484dd0ac612542e7854518da18a4239857f0cc602dc07b80e50f5902de00c8603008e1a0424a87bb0a1a13341f88c410402) (ReplayFast.packedGroup 6 0x2043c483000102161a48000810314b4000407d823e000203cc8ff000101de090800080eb16ec0004071853e0002035c5c7000101a62c5800080cb170c0004063945e000202fc5d7000101762df80008087010c000405b8d8a000202cc2430001015e6ed800080a70ee4000405187360002027c9a7000101366ae800080930a74000404796460002022c3ed000100fe2da8000807b16a40004039878a000201ac403000100c62d78000805716b40004029880e0002010c5b30001007e2db80008037088c000401987fa000200bc6330e850056257818a800706c40018835001f03cc00089db0601002e000829f0a3e036c04482430dd611a4334400983ae0afc12681c3016a25cc04b872b01560052001c93f0162000c0d880010012002c0078a030de5003e1ca800106ee0be424687a506ae36441e4821a801700a446040098002002407c800b038605ac05a837f04be0c540a48e5880172304004811d0c160864000800905ba03e41bb8067062a0cd40fa82c7004e12c40a4852d042603d41fd4009800203e41bb82f9091a1e940e28d91017a01d2001c001023a0a7c0d888730b76297c1118c570b860ccc08b82368003008405880011206000c35e800f19ce0ed400980090055000e00089030042016c04c8031120d0006000800b004202c408781b10036011c00c8beb002e007412a80030d7a003c1708ce7076a004c004801119a61cec03540038162000400b800304aa007400c8021021e06c400582070036011c00f88290172180c28b814f06dd007e00c80210002043c0d8800b0036011c1c9881300d6245a00bc0210162000408781b10036005c41a811511e5005e407800117d60064010810f0362002c00d8047072624fc035891509c2151401a801f002e0e2201ac0010042043c0d888f30035007e01080b106360ebc3488d4f083212140f5891a802f0474023801b0042043c0d881ad00e223cc01080b10d1e148c35485fd095e248422a8449008e2fac00c810f0362002c103831b031608e41aa857f0ebe10e41ed870d003e06943ca400b8162018c010810f0362002c01888750d7a003c67383b5180d003e0588021077a3502000c017036202c400d8047003200043f480e31182003c0358393116a14ac461400f918216f400d885d01460e4c4614001802e06c4058801b006200d400780390d7a192c479802101621af4673801d0096006c02386910002140c022850d04ca00ee0d6845c8073007400d8047003220dc06a803e801f005c0d8801b11e600e441a80350032005c0d88031127e1744023880f040e096c00d8545001e245426f803d132200ec0668ac30e4e068c392403d8036011c38f877f02b500ee02384df004200c449f84950a8a1a441c380190ba2203c103899100761fd43c08785007a1e3c37788870d422fe404486290d721ab431e8643075618142ba403d8f021e3c3c58729004200646a785fd071212bc047403b93222584023849500421a440f580190ba2081c00d850d0a2a14446a785fd07e6014c0fe83f10ca20aec3ca8ce50f0e01a2007c691004202c4277803b001e062414383210236232c6f7863e807713bc05880210e96017409482fd0222221c21584988073005c0d880350036011c1688018806b005c0d8801b11e6005c0d88031006a007401d8039106d00ee2de80b100421af434880a3030d00e600d804710ea0bec36d80bb0df100d60588021002e06c4018801b008e21cc49f82f309421a440f58035106a1d2c03284a30072298c1c48b5f051603142c48078807302c40108c41081203ec13d40358042005c0d88031127e1a440f5804710e6006c08e81ad01aa13842a286db02120b5c37c8bbd0a1a02ec25489dd03f500c61c9801a802f008402d88c10196011c018893f170e02bc12f8399002e1a4418a8b63196207ac242875f05162d7a018c0210196016c09a8047003600a640780d2803702c401080190036240c00e8031120e00a43018019003a20941f383e107c6011c001825511de139420e403185321af45418ce705fe115c1da83bd005700441ef40298042016c04c88b10606209402383e707ca0f8c48386810dae1dbc4a3401b8042006c0158031021e018c52880190ba20a645cb880f036200a4182868b00b2011c19c811d006a17f41c4869f095e248404d84c914c60fc4328878d0f2e26443948719074e0e942938309009e1b3c2c18b7317fe13a41ae8629084610c414081e4806b00ac5f58021003600c4031825b05321aa432e865f0d1a1a3c3ab807700ae022c323809b098e11e41288435084e154a018c6bd014d00b63a7803109ca0154205402b80360084015802d0a82230435e8ce6805b016400d802100522e1c023402b808e006c02c802100520a6454181e680530a641e1825f11f61a440008d4f03d20e2404d81cd029a0f3c0c881748037006401080350056043c49f809900b200b40058875040e1744023866d023a095448b80550052337c169803900361a2c00c85d1008e04fc3fa83990f161bdc01e4029808e00ac02c8035127e00840878099005a002c43a805509ca17f4014801b0d16011c24a80190a8a1fd44e0878b0c6a037a014c3c7005210646df402d8032008401a802b021e24fc04c802d001621d410385d10a1a016402388130672047412a891709ca015424a805319be)) (q (ReplayFast.packedGroup 5 0x1c400f88c3122e21d41d1802c803f37d404c401b803600642de805d00e209dc2ed83eb045e0c1a00dc029015a010a00cc05d0156289c057401580ba16f4038805f01220782009c05d00362874513807900f602f2005c4af0dd60124128808d0512004a004c90300122fac19c800b05c210442bb8019012624540d881d30d32029404480ed002a143401d401580fa0a64354400b800624fc1c88009127e000c5f580710016025400a8df4801715dc5f58071011e325c005808d0dd619a41c9809b003e016c6fa401f8a0a0a541bd8b5f0d26097a005cdf500e2007c01a8021011e325c5f5801500162d7a004c9030011006600c808100ca011c2578a6303520212004c00700fa15dc13e8007106a2304004807d004a04d403382dd0056245401881f5004e2e4456d83430e2d00c609a802b122a01542728545170e097c18a8335019a03e405081ad0d7500ae00c808100d202e402386f314c5009600381830013002405280a30102009410e802a804b01c4052808f0102028c004801f004a00ae0d88577106a03b44398915011201542868299035a03540984025814a01f405986a907d21314200400992061a64003400580960012003c0b1127e001c012800307220e4c15f824d0386018c0044025800e13cc001839106f6140412f4007927e000c1c8893f0006001c1c9808d015a1bac04d802b00620092015c08d015a1bac04d803d0f4a02ac0018071006e070c0b584cd016a05c4207802b009900f600c8081004b13340788094800f000c1c98065122a2304001803d000e21cc03380250bfa025425780f1008200fc1f8813280830254078816b039a37d201fc83500aa0c0c2798155092a108464d87530eba0b4c17389610e5208c40fb4025800602dc6fa4007800e01d41798051004900f6032809b007e010404a803d095e0182020c09b000601c4047801f0f4a010401bc4f3006e37d2026c14b028a01cc1518833009a01bc32b83d28083070c0b580b502e2052c0a28073009a10ac0378285055900de01b84be807f01c4028803f009a00a41f480f10296039405a812d09d205aa012c07500822acc13c400380e2000c04c805d0b7a006c50e831300f2289c03d86688037017451380af003602ea001c93f000600940d8407b97d601c42a9847304a60bb2012c313010e0e5403d4001804a000205ec0bf000102ee0b68000817332dc00040338066000205bc0db000102ce17c80008127024c00040af84ae0002054c0a9000102b611580008157087c00040a585ee0002051c4a50001025e12e8000812b086c0004091835e0002047c51f0001023610b800081170de40004089847a) (ReplayFast.packedGroup 4 0x20074001800f0001000e00181b103a6000c03880a5011e00145f58c9700160212002c57700060294040807d0112037428688c1122a0014063825e800b000c04485350a46029403e809700e2023c00080b70f4a0384088844d002210ac03f83cf05160ac4062809e800715dc481893f00060e44000800517d601c400382bf0216075c0118c9700da1e9404180a904a20234144840f002d001e49f80051206000c2798393014d00164818006800302c4002807d001216f402e807100ee000435e8675019220cc2ed8553009e0272002c009002602640008005106e00341c8837b0072011412f8d010d2a006a006c00900260004002883701320e44004805f00ba16f4000807100320782000c5bd00ba01c45f18a270cf602bc239800d00f611542f7800100a600bc4088056800b002400a801f004a004c00280210bfa01742de8225013221d40ff82dd0596175466f402580260752010c5bd00ba01c43b58a2703ba19ea00fc015001216f402e807100be078402f808b005e01742de8013000a089404c80710ed601ac513867b0dd614c4239800d08aa17dc02b83230722033a00ac00900ba16f403880150072011400c8033003e006c02c869500860c1c419401f84be1a2c0098099000a006402e85bd044a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2327664 : (runProg 6 (evenMask 217) (s2327664,get4 s2327664 0) p2327664).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h43 h51 h56 h58 h60 h63 h64 h92 h94 h106 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u107 := (R u43 Z2170 43)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2327664 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3919,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z876,Z1754,(R u56 Z2757 56)⟩,⟨⟨(R u71 Z320 71),Z4004,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1047 u5 5),(R u37 (R u7 Z1973 7) 37),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z496,(R Z4094 u51 51),Z496,Z496⟩,Z1235,Z2299,Z3437⟩,⟨(R u7 Z716 7),(R u30 Z1510 30),(R u57 Z2493 57),Z3759⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3944,(R u65 Z64 65),(R u65 Z64 65)⟩,Z904,Z1844,(R Z2801 u120 120)⟩,⟨⟨(R u71 Z362 71),Z4024,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1112,Z2055,Z3198⟩,⟨⟨Z551,(R Z4122 u51 51),Z551,Z551⟩,(R u121 Z1279 121),Z2359,Z3564⟩,⟨Z758,(R u63 Z1563 63),(R Z2565 u58 58),Z3828⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3964,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z940 u51 51),Z1870,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u65 Z422 65),(R Z4047 u60 60),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u71 Z1161 71),(R u106 Z2156 106),Z3309⟩,⟨(R Z597 u92 92),(R (R Z1364 u28 28) u59 59),(R u43 Z2383 43),Z3616⟩,⟨Z787,(R Z1605 u127 127),Z2641,Z3877⟩⟩,⟨⟨⟨Z185,Z3984,Z185,Z185⟩,Z976,(R u37 Z1911 37),(R u121 Z2941 121)⟩,⟨⟨(R u106 Z470 106),Z4068,(R u106 Z470 106),(R u106 Z470 106)⟩,(R u56 Z1198 56),(R u43 Z2230 43),Z3339⟩,⟨Z680,Z1489,(R Z2458 u64 64),Z3663⟩,⟨Z811,(R u37 (R u1 Z1666 1) 37),Z2683,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3928,(R u65 Z23 65),(R u65 Z23 65)⟩,Z880,Z1761,(R u56 Z2767 56)⟩,⟨⟨(R u71 Z328 71),Z4010,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1056,(R u101 (R u71 Z1999 71) 101),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u43 Z503 43),Z4100,(R u43 Z503 43),(R u43 Z503 43)⟩,(R u57 Z1245 57),(R u101 Z2317 101),Z3477⟩,⟨(R u7 Z725 7),(R u30 Z1514 30),(R u121 Z2523 121),Z3763⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3948,(R u65 Z68 65),(R u65 Z68 65)⟩,Z908,Z1850,Z2806⟩,⟨⟨(R u71 Z366 71),(R Z4031 u60 60),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1121,Z2064,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z568,Z4128,Z568,Z568⟩,(R u30 Z1305 30),(R u106 Z2366 106),Z3570⟩,⟨Z768,(R u63 Z1571 63),Z2579,Z3832⟩⟩,⟨⟨⟨Z155,Z3968,Z155,Z155⟩,Z947,(R u101 Z1891 101),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z431 65),Z4052,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u71 Z1169 71),(R (R u106 Z2166 106) u122 122),(R (R Z3315 u120 120) u127 127)⟩,⟨Z631,Z1379,(R u63 Z2392 63),Z3620⟩,⟨Z795,Z1614,Z2645,Z3881⟩⟩,⟨⟨⟨Z189,Z3988,Z189,Z189⟩,(R Z994 u28 28),(R u101 Z1934 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z477,(R Z4074 u51 51),Z477,Z477⟩,(R u56 Z1202 56),(R u106 Z2261 106),Z3385⟩,⟨Z687,(R Z1497 u94 94),Z2467,Z3670⟩,⟨(R u65 Z843 65),(R u101 (R u65 Z1692 65) 101),(R Z2696 u120 120),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3934 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,Z892,Z1814,Z2784⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4015,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1067,(R u56 Z2025 56),(R u121 Z3138 121)⟩,⟨⟨Z520,Z4108,Z520,Z520⟩,(R u57 Z1253 57),Z2333,Z3509⟩,⟨(R u71 Z739 71),(R u30 Z1518 30),Z2537,Z3778⟩⟩,⟨⟨⟨Z87,Z3954,Z87,Z87⟩,Z912,Z1858,Z2845⟩,⟨⟨(R u71 Z370 71),Z4036,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1126 u94 94),(R u121 (R u106 Z2100 106) 121),(R u63 Z3231 63)⟩,⟨⟨(R Z572 u28 28),(R Z4150 u60 60),(R Z572 u28 28),(R Z572 u28 28)⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2370,Z3577⟩,⟨Z774,Z1581,(R Z2588 u122 122),Z3854⟩⟩,⟨⟨⟨Z159,Z3974,Z159,Z159⟩,Z958,(R u101 Z1898 101),(R u57 Z2928 57)⟩,⟨⟨Z443,Z4058,Z443,Z443⟩,(R u71 Z1175 71),(R u43 Z2181 43),Z3321⟩,⟨Z644,(R Z1389 u92 92),(R (R Z2433 u107 107) u127 127),Z3651⟩,⟨Z799,Z1652,(R u56 Z2660 56),Z3885⟩⟩,⟨⟨⟨Z284,(R Z3994 u51 51),Z284,Z284⟩,Z1006,(R u101 Z1938 101),Z3084⟩,⟨⟨(R u106 Z481 106),Z4080,(R u106 Z481 106),(R u106 Z481 106)⟩,Z1213,(R u106 Z2265 106),Z3408⟩,⟨(R Z701 u94 94),(R u30 Z1502 30),Z2480,Z3719⟩,⟨(R u65 Z851 65),Z1712,(R u101 Z2732 101),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3940,(R u1 Z44 1),(R u1 Z44 1)⟩,Z899,Z1821,Z2797⟩,⟨⟨(R u7 Z342 7),Z4020,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1076,(R u56 Z2030 56),Z3158⟩,⟨⟨(R Z544 u107 107),Z4118,(R Z544 u107 107),(R Z544 u107 107)⟩,(R u121 Z1271 121),(R Z2351 u42 42),Z3515⟩,⟨(R u71 Z746 71),Z1553,Z2551,Z3810⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3960,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z916,Z1866,(R u56 Z2869 56)⟩,⟨⟨Z410,Z4040,Z410,Z410⟩,(R u7 Z1139 7),(R u106 Z2148 106),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R Z593 u92 92),Z4156,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1341,(R u106 Z2374 106),Z3610⟩,⟨Z778,Z1590,(R Z2593 u122 122),Z3873⟩⟩,⟨⟨⟨Z179,Z3980,Z179,Z179⟩,Z969,Z1905,(R u121 Z2937 121)⟩,⟨⟨(R Z462 u42 42),Z4063,(R Z462 u42 42),(R Z462 u42 42)⟩,(R u56 Z1189 56),(R (R u43 Z2194 43) u59 59),Z3328⟩,⟨Z653,Z1393,Z2439,Z3656⟩,⟨Z804,(R Z1656 u94 94),Z2676,Z3897⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4000,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1019,Z1957,(R (R Z3101 u92 92) u122 122)⟩,⟨⟨(R u106 Z485 106),Z4090,(R u106 Z485 106),(R u106 Z485 106)⟩,Z1225,(R Z2274 u107 107),Z3432⟩,⟨Z705,(R u30 Z1506 30),Z2485,Z3742⟩,⟨Z866,(R Z1737 u42 42),(R u101 Z2742 101),Z3914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3920,(R u65 Z19 65),(R u65 Z19 65)⟩,Z877,(R u106 Z1755 106),(R u56 Z2764 56)⟩,⟨⟨(R u71 Z321 71),Z4005,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1051,(R u37 (R u7 Z1974 7) 37),(R u57 Z3110 57)⟩,⟨⟨(R u43 Z497 43),(R Z4097 u60 60),(R u43 Z497 43),(R u43 Z497 43)⟩,(R u57 Z1239 57),(R u101 Z2307 101),Z3439⟩,⟨(R u7 Z720 7),(R u30 Z1511 30),(R u57 Z2497 57),Z3760⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3945,(R u65 Z65 65),(R u65 Z65 65)⟩,Z905,Z1846,(R Z2802 u120 120)⟩,⟨⟨(R u71 Z363 71),Z4027,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1114,(R Z2058 u120 120),(R Z3205 u122 122)⟩,⟨⟨Z557,(R Z4123 u51 51),Z557,Z557⟩,(R u121 Z1280 121),(R u106 Z2361 106),Z3566⟩,⟨Z762,(R u63 Z1566 63),(R Z2566 u58 58),Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3965,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z943 u51 51),(R u37 (R Z1888 u5 5) 37),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R u65 Z424 65),Z4048,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1163 71),(R u106 Z2158 106),(R (R Z3311 u120 120) u127 127)⟩,⟨(R Z598 u92 92),(R (R Z1365 u28 28) u59 59),(R u63 Z2385 63),Z3617⟩,⟨Z788,Z1606,Z2642,Z3878⟩⟩,⟨⟨⟨Z186,Z3985,Z186,Z186⟩,(R Z991 u28 28),(R u37 Z1913 37),(R u121 Z2942 121)⟩,⟨⟨Z472,Z4069,Z472,Z472⟩,Z1199,(R u43 Z2232 43),Z3341⟩,⟨Z682,(R Z1494 u94 94),(R Z2459 u64 64),Z3665⟩,⟨(R u1 Z814 1),(R u37 (R u1 Z1672 1) 37),Z2687,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3929 u51 51),(R u65 Z25 65),(R u65 Z25 65)⟩,Z882,Z1765,(R u56 Z2768 56)⟩,⟨⟨(R u71 Z330 71),Z4011,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1058,(R u101 (R u71 Z2000 71) 101),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u43 Z509 43),Z4103,(R u43 Z509 43),(R u43 Z509 43)⟩,(R u57 Z1248 57),Z2325,Z3500⟩,⟨Z728,(R u30 Z1515 30),(R u121 Z2525 121),Z3764⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3949,(R u65 Z69 65),(R u65 Z69 65)⟩,Z909,Z1852,(R u63 (R u56 Z2808 56) 63)⟩,⟨⟨(R u71 Z367 71),Z4032,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1123 u94 94),(R u57 (R u43 Z2076 43) 57),(R (R Z3210 u94 94) u122 122)⟩,⟨⟨(R Z569 u28 28),Z4129,(R Z569 u28 28),(R Z569 u28 28)⟩,(R (R Z1312 u28 28) u58 58),(R u106 Z2367 106),Z3572⟩,⟨Z770,(R u63 Z1572 63),Z2580,Z3833⟩⟩,⟨⟨⟨Z156,Z3969,Z156,Z156⟩,Z948,(R u101 Z1892 101),(R u57 Z2925 57)⟩,⟨⟨Z436,Z4053,Z436,Z436⟩,(R u71 Z1171 71),(R (R u106 Z2167 106) u122 122),Z3317⟩,⟨Z632,Z1384,(R u63 (R u43 Z2394 43) 63),Z3632⟩,⟨Z796,(R (R Z1631 u28 28) u64 64),Z2646,Z3882⟩⟩,⟨⟨⟨Z190,Z3989,Z190,Z190⟩,(R Z995 u28 28),(R u101 Z1935 101),(R u121 Z3027 121)⟩,⟨⟨Z478,(R Z4076 u60 60),Z478,Z478⟩,Z1203,(R u106 Z2262 106),Z3386⟩,⟨Z691,(R Z1498 u94 94),Z2473,Z3691⟩,⟨(R u65 Z845 65),(R u101 (R u65 Z1698 65) 101),(R Z2699 u120 120),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3935,(R u65 Z33 65),(R u65 Z33 65)⟩,Z894,(R Z1817 u107 107),Z2786⟩,⟨⟨Z334,Z4017,Z334,Z334⟩,(R Z1072 u69 69),(R u56 Z2027 56),(R u121 Z3149 121)⟩,⟨⟨Z522,(R Z4109 u51 51),Z522,Z522⟩,(R u121 Z1265 121),Z2343,Z3510⟩,⟨(R u71 Z740 71),(R u30 Z1519 30),Z2541,Z3780⟩⟩,⟨⟨⟨Z88,(R Z3955 u51 51),Z88,Z88⟩,Z913,Z1860,(R (R Z2856 u120 120) u127 127)⟩,⟨⟨Z386,Z4037,Z386,Z386⟩,(R Z1127 u94 94),(R u121 Z2109 121),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z573,Z4151,Z573,Z573⟩,(R (R Z1338 u92 92) u122 122),Z2371,Z3578⟩,⟨Z775,Z1582,(R Z2589 u122 122),Z3861⟩⟩,⟨⟨⟨Z160,(R Z3975 u51 51),Z160,Z160⟩,Z961,(R u101 Z1899 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z451,Z4059,Z451,Z451⟩,Z1182,(R u43 Z2185 43),Z3322⟩,⟨(R Z647 u69 69),(R Z1390 u92 92),(R (R Z2434 u107 107) u127 127),Z3652⟩,⟨Z800,(R (R Z1653 u92 92) u94 94),Z2663,Z3886⟩⟩,⟨⟨⟨Z287,(R Z3996 u60 60),Z287,Z287⟩,Z1012,(R u101 Z1939 101),Z3095⟩,⟨⟨(R u106 Z482 106),Z4082,(R u106 Z482 106),(R u106 Z482 106)⟩,Z1219,Z2266,Z3412⟩,⟨(R Z702 u94 94),(R u30 Z1503 30),Z2482,Z3722⟩,⟨Z859,Z1724,(R u101 Z2734 101),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3941,(R u1 Z45 1),(R u1 Z45 1)⟩,Z901,Z1822,Z2798⟩,⟨⟨(R u7 Z343 7),Z4021,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1105,(R u56 Z2031 56),(R u30 Z3178 30)⟩,⟨⟨(R Z545 u107 107),Z4119,(R Z545 u107 107),(R Z545 u107 107)⟩,(R u121 Z1274 121),(R Z2354 u42 42),Z3524⟩,⟨(R u71 Z748 71),(R u63 Z1557 63),Z2560,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3961,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z917,Z1867,(R u56 Z2875 56)⟩,⟨⟨(R u65 Z415 65),Z4043,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1148 7),(R u106 Z2150 106),Z3302⟩,⟨⟨Z594,(R (R Z4159 u51 51) u60 60),Z594,Z594⟩,Z1352,Z2375,Z3613⟩,⟨Z779,Z1591,Z2624,Z3874⟩⟩,⟨⟨⟨Z181,Z3981,Z181,Z181⟩,Z970,(R u37 Z1906 37),(R u121 Z2938 121)⟩,⟨⟨(R Z465 u42 42),Z4065,(R Z465 u42 42),(R Z465 u42 42)⟩,(R u56 Z1191 56),(R (R u43 Z2195 43) u59 59),Z3333⟩,⟨(R u30 Z664 30),Z1447,Z2450,Z3658⟩,⟨Z805,(R Z1657 u92 92),Z2677,Z3898⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4001,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1020 u92 92),Z1958,(R (R Z3102 u92 92) u122 122)⟩,⟨⟨(R u106 Z486 106),Z4091,(R u106 Z486 106),(R u106 Z486 106)⟩,(R Z1231 u120 120),(R u37 Z2278 37),Z3433⟩,⟨(R u7 Z710 7),(R u30 Z1507 30),Z2486,Z3746⟩,⟨Z868,(R u106 Z1749 106),Z2748,Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3925,(R u65 Z21 65),(R u65 Z21 65)⟩,Z878,(R u106 Z1756 106),(R u56 Z2765 56)⟩,⟨⟨(R u71 Z322 71),Z4006,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1053,(R u101 (R u71 Z1988 71) 101),(R u57 Z3111 57)⟩,⟨⟨Z499,(R Z4098 u60 60),Z499,Z499⟩,(R u57 Z1242 57),(R u101 Z2310 101),Z3467⟩,⟨(R u7 Z722 7),(R u30 Z1512 30),(R u121 Z2516 121),Z3761⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3946,(R u65 Z66 65),(R u65 Z66 65)⟩,Z906,Z1847,(R Z2803 u120 120)⟩,⟨⟨(R u71 Z364 71),Z4028,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1115,(R Z2060 u120 120),(R (R Z3206 u94 94) u122 122)⟩,⟨⟨Z561,(R Z4126 u60 60),Z561,Z561⟩,Z1282,(R u106 Z2362 106),Z3568⟩,⟨Z764,(R u63 Z1568 63),(R Z2567 u58 58),Z3830⟩⟩,⟨⟨⟨Z141,Z3966,Z141,Z141⟩,Z944,(R u101 Z1889 101),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R u65 Z427 65),Z4050,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u71 Z1165 71),(R u106 Z2161 106),(R Z3313 u127 127)⟩,⟨Z626,(R (R Z1366 u28 28) u59 59),(R u63 (R u43 Z2388 43) 63),Z3618⟩,⟨Z790,(R u30 Z1608 30),Z2643,Z3879⟩⟩,⟨⟨⟨Z187,Z3986,Z187,Z187⟩,(R Z992 u28 28),(R u101 Z1932 101),(R u121 Z2943 121)⟩,⟨⟨(R u106 Z473 106),Z4072,(R u106 Z473 106),(R u106 Z473 106)⟩,(R u56 Z1200 56),Z2241,Z3382⟩,⟨Z683,(R Z1495 u94 94),(R Z2460 u64 64),Z3666⟩,⟨Z833,(R u37 (R u1 Z1677 1) 37),Z2688,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3930 u51 51),(R u65 Z26 65),(R u65 Z26 65)⟩,Z884,(R Z1788 u51 51),Z2771⟩,⟨⟨(R u71 Z331 71),(R Z4012 u51 51),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1060,Z2011,(R u121 Z3136 121)⟩,⟨⟨(R u43 Z512 43),Z4104,(R u43 Z512 43),(R u43 Z512 43)⟩,(R u57 Z1250 57),Z2329,Z3501⟩,⟨(R u71 Z733 71),(R u30 Z1516 30),(R u121 Z2529 121),Z3775⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3950,(R u65 Z70 65),(R u65 Z70 65)⟩,Z910,Z1853,(R u63 (R u56 Z2815 56) 63)⟩,⟨⟨(R u71 Z368 71),Z4034,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1124 u94 94),(R u57 (R u43 Z2080 43) 57),(R u63 Z3225 63)⟩,⟨⟨(R Z570 u28 28),Z4147,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1322,(R u106 Z2368 106),Z3574⟩,⟨Z771,Z1574,Z2583,Z3835⟩⟩,⟨⟨⟨Z157,Z3970,Z157,Z157⟩,Z950,(R u101 Z1895 101),(R u57 Z2926 57)⟩,⟨⟨Z440,Z4054,Z440,Z440⟩,(R u71 Z1172 71),(R (R u106 Z2168 106) u122 122),Z3318⟩,⟨Z635,Z1385,(R u43 Z2395 43),Z3635⟩,⟨Z797,Z1641,Z2647,Z3883⟩⟩,⟨⟨⟨Z191,Z3992,Z191,Z191⟩,(R Z996 u28 28),(R u101 Z1936 101),(R u121 Z3029 121)⟩,⟨⟨(R u106 Z479 106),Z4077,(R u106 Z479 106),(R u106 Z479 106)⟩,Z1209,(R u106 Z2263 106),Z3390⟩,⟨(R Z699 u94 94),Z1499,Z2477,Z3716⟩,⟨(R u65 Z847 65),(R u101 (R u65 Z1703 65) 101),Z2700,Z3907⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3936,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z895,Z1818,Z2788⟩,⟨⟨(R u7 Z339 7),Z4018,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1073 u69 69),(R u56 Z2028 56),(R u121 Z3150 121)⟩,⟨⟨Z525,(R Z4111 u60 60),Z525,Z525⟩,(R u121 Z1268 121),Z2344,Z3512⟩,⟨(R u71 Z742 71),(R u30 Z1520 30),Z2547,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3957 u60 60),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z914,Z1861,(R u56 Z2863 56)⟩,⟨⟨(R u1 Z389 1),Z4038,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1128 u94 94),(R u106 Z2144 106),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨Z579,(R Z4153 u51 51),Z579,Z579⟩,(R (R Z1339 u94 94) u122 122),(R u106 Z2372 106),Z3579⟩,⟨Z776,Z1584,(R Z2591 u122 122),Z3866⟩⟩,⟨⟨⟨Z161,(R Z3977 u60 60),Z161,Z161⟩,Z964,(R u101 Z1901 101),(R u121 Z2935 121)⟩,⟨⟨Z452,(R Z4060 u51 51),Z452,Z452⟩,(R u56 Z1186 56),(R (R u43 Z2191 43) u59 59),Z3324⟩,⟨(R Z651 u69 69),(R Z1391 u92 92),Z2435,Z3653⟩,⟨Z801,(R (R Z1654 u92 92) u94 94),(R u56 Z2666 56),Z3895⟩⟩,⟨⟨⟨Z290,Z3997,Z290,Z290⟩,(R Z1017 u92 92),(R u101 Z1940 101),(R Z3099 u122 122)⟩,⟨⟨Z483,Z4084,Z483,Z483⟩,Z1220,Z2268,Z3415⟩,⟨(R Z703 u94 94),(R u30 Z1504 30),Z2483,Z3724⟩,⟨Z864,Z1728,(R u101 Z2736 101),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3942,(R u65 Z62 65),(R u65 Z62 65)⟩,Z902,Z1839,Z2799⟩,⟨⟨Z360,Z4022,Z360,Z360⟩,Z1108,Z2033,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z546,Z4120,Z546,Z546⟩,(R u121 Z1276 121),(R u106 Z2356 106),Z3545⟩,⟨(R u71 Z749 71),(R u63 Z1560 63),(R Z2562 u58 58),Z3826⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3962,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z919,Z1868,(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R u65 Z418 65),Z4044,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1149 7),(R u106 Z2152 106),Z3303⟩,⟨⟨(R Z595 u92 92),(R Z4160 u51 51),(R Z595 u92 92),(R Z595 u92 92)⟩,Z1358,Z2379,Z3614⟩,⟨Z782,(R Z1603 u127 127),Z2625,Z3875⟩⟩,⟨⟨⟨Z182,Z3982,Z182,Z182⟩,Z971,(R u37 Z1907 37),(R u121 Z2939 121)⟩,⟨⟨Z467,Z4066,Z467,Z467⟩,(R u56 Z1195 56),Z2223,Z3335⟩,⟨(R u30 Z671 30),(R u30 Z1449 30),Z2453,Z3660⟩,⟨Z806,(R (R Z1658 u92 92) u94 94),Z2681,Z3899⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4002,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1021 u92 92),(R u37 (R u7 Z1962 7) 37),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z487,Z4092,Z487,Z487⟩,(R Z1232 u120 120),(R u37 Z2281 37),Z3434⟩,⟨(R u7 Z713 7),(R u30 Z1508 30),Z2487,Z3756⟩,⟨Z873,(R u106 Z1752 106),Z2753,Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3926,(R u65 Z22 65),(R u65 Z22 65)⟩,Z879,(R u106 Z1758 106),(R u56 Z2766 56)⟩,⟨⟨(R u71 Z327 71),Z4007,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1054,(R u101 (R u71 Z1997 71) 101),(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨(R u43 Z500 43),Z4099,(R u43 Z500 43),(R u43 Z500 43)⟩,(R u57 Z1244 57),(R u101 Z2311 101),Z3469⟩,⟨(R u7 Z723 7),(R u30 Z1513 30),(R u121 Z2519 121),Z3762⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3947,(R u65 Z67 65),(R u65 Z67 65)⟩,Z907,Z1849,(R Z2805 u120 120)⟩,⟨⟨(R u71 Z365 71),(R Z4029 u51 51),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1118,(R Z2061 u120 120),(R (R Z3207 u94 94) u122 122)⟩,⟨⟨(R Z567 u28 28),(R Z4127 u60 60),(R Z567 u28 28),(R Z567 u28 28)⟩,Z1288,Z2365,Z3569⟩,⟨Z765,(R u63 Z1569 63),Z2568,Z3831⟩⟩,⟨⟨⟨Z153,Z3967,Z153,Z153⟩,Z945,(R u101 Z1890 101),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z428 65),Z4051,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u71 Z1167 71),(R (R u106 Z2164 106) u122 122),(R (R Z3314 u120 120) u127 127)⟩,⟨Z628,(R Z1367 u59 59),(R u43 Z2389 43),Z3619⟩,⟨Z794,(R u30 Z1609 30),Z2644,Z3880⟩⟩,⟨⟨⟨Z188,Z3987,Z188,Z188⟩,Z993,(R u101 Z1933 101),(R u121 Z2944 121)⟩,⟨⟨(R u106 Z476 106),Z4073,(R u106 Z476 106),(R u106 Z476 106)⟩,(R u56 Z1201 56),(R u106 Z2260 106),Z3384⟩,⟨Z685,(R Z1496 u94 94),(R Z2461 u64 64),Z3668⟩,⟨(R u65 Z840 65),(R u37 (R u1 Z1678 1) 37),Z2693,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3933 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,Z891,(R Z1813 u107 107),Z2778⟩,⟨⟨(R u71 Z332 71),(R Z4014 u60 60),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1064,(R u56 Z2023 56),(R u121 Z3137 121)⟩,⟨⟨Z514,Z4107,Z514,Z514⟩,(R u57 Z1251 57),Z2332,Z3508⟩,⟨(R u71 Z736 71),(R u30 Z1517 30),(R u121 Z2532 121),Z3776⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3953,(R u65 Z71 65),(R u65 Z71 65)⟩,Z911,Z1857,(R u63 Z2821 63)⟩,⟨⟨(R u71 Z369 71),Z4035,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1125,(R u121 (R u106 Z2096 106) 121),(R u63 Z3226 63)⟩,⟨⟨(R Z571 u28 28),(R Z4148 u51 51),(R Z571 u28 28),(R Z571 u28 28)⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2369,Z3575⟩,⟨Z773,Z1580,Z2586,Z3837⟩⟩,⟨⟨⟨Z158,Z3973,Z158,Z158⟩,Z952,(R u101 Z1896 101),(R u57 Z2927 57)⟩,⟨⟨Z441,Z4055,Z441,Z441⟩,(R u71 Z1174 71),(R (R u106 Z2169 106) u122 122),Z3319⟩,⟨Z637,(R Z1388 u92 92),(R u63 (R u43 Z2401 43) 63),Z3645⟩,⟨Z798,Z1642,(R u56 Z2659 56),Z3884⟩⟩,⟨⟨⟨Z258,Z3993,Z258,Z258⟩,Z999,(R u101 Z1937 101),(R u121 Z3040 121)⟩,⟨⟨Z480,Z4079,Z480,Z480⟩,Z1210,(R u106 Z2264 106),Z3395⟩,⟨Z700,(R u30 Z1501 30),Z2478,Z3718⟩,⟨(R u65 Z849 65),(R u101 (R u65 Z1704 65) 101),(R u101 Z2729 101),Z3908⟩⟩⟩,⟨⟨⟨⟨Z35,Z3939,Z35,Z35⟩,Z897,Z1819,Z2796⟩,⟨⟨(R u7 Z341 7),Z4019,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1075 u69 69),Z2029,(R Z3155 u127 127)⟩,⟨⟨(R Z541 u107 107),Z4112,(R Z541 u107 107),(R Z541 u107 107)⟩,(R u121 Z1270 121),Z2345,Z3514⟩,⟨(R u71 Z745 71),(R u30 Z1525 30),Z2548,Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3958,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z915,Z1865,(R u56 Z2866 56)⟩,⟨⟨(R u1 Z401 1),Z4039,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u7 Z1137 7),(R u106 Z2145 106),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨Z581,(R Z4155 u60 60),Z581,Z581⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),(R u106 Z2373 106),Z3599⟩,⟨Z777,Z1585,(R Z2592 u122 122),Z3868⟩⟩,⟨⟨⟨Z178,Z3978,Z178,Z178⟩,Z966,(R u101 (R Z1904 u69 69) 101),(R u121 Z2936 121)⟩,⟨⟨Z454,(R Z4062 u60 60),Z454,Z454⟩,Z1187,(R (R u43 Z2193 43) u59 59),Z3327⟩,⟨Z652,(R Z1392 u92 92),Z2437,Z3654⟩,⟨Z803,(R (R Z1655 u92 92) u94 94),Z2675,Z3896⟩⟩,⟨⟨⟨Z293,Z3999,Z293,Z293⟩,(R Z1018 u92 92),(R u101 Z1941 101),(R (R Z3100 u92 92) u122 122)⟩,⟨⟨(R u106 Z484 106),Z4089,(R u106 Z484 106),(R u106 Z484 106)⟩,Z1222,Z2269,Z3425⟩,⟨(R Z704 u94 94),(R u30 Z1505 30),Z2484,Z3737⟩,⟨Z865,(R Z1734 u42 42),(R u101 Z2740 101),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3943,(R u65 Z63 65),(R u65 Z63 65)⟩,Z903,Z1843,(R Z2800 u120 120)⟩,⟨⟨(R u71 Z361 71),Z4023,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1109,Z2048,Z3186⟩,⟨⟨Z547,Z4121,Z547,Z547⟩,(R u121 Z1277 121),Z2358,Z3563⟩,⟨(R u71 Z751 71),(R u63 Z1562 63),(R Z2563 u58 58),Z3827⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3963,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z922,Z1869,(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R u65 Z421 65),(R Z4045 u51 51),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u71 Z1158 71),(R u106 Z2154 106),Z3306⟩,⟨⟨(R Z596 u92 92),(R Z4165 u60 60),(R Z596 u92 92),(R Z596 u92 92)⟩,(R (R Z1363 u28 28) u59 59),Z2382,Z3615⟩,⟨Z785,(R Z1604 u127 127),Z2636,Z3876⟩⟩,⟨⟨⟨Z184,Z3983,Z184,Z184⟩,Z973,(R u37 Z1910 37),(R u121 Z2940 121)⟩,⟨⟨Z469,Z4067,Z469,Z469⟩,(R u56 Z1197 56),(R u43 Z2228 43),Z3337⟩,⟨Z679,Z1487,(R Z2456 u64 64),Z3661⟩,⟨Z809,Z1659,Z2682,Z3900⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4003,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1022 u92 92),(R u37 (R u7 Z1971 7) 37),Z3105⟩,⟨⟨Z493,(R Z4093 u51 51),Z493,Z493⟩,(R Z1233 u120 120),(R u37 Z2285 37),Z3436⟩,⟨(R u7 Z714 7),(R u30 Z1509 30),Z2488,Z3758⟩,⟨Z875,(R u106 Z1753 106),(R u56 Z2754 56),Z3918⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2327664 ok2327664)
