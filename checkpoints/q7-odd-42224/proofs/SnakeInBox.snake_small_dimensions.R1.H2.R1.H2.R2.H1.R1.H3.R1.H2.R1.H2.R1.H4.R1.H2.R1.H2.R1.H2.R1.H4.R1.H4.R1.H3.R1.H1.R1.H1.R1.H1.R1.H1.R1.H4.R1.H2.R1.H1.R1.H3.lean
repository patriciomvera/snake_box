import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 125905692598437) (lf 15906611405) (lf 3424567)) (node (lf 1187975) (lf 130304007577741) (lf 6241820749) (lf 3539301)) (node (lf 117108525670533) (lf 170428463505430) (lf 128108474212521) (lf 94568200896536)) (node (lf 4228112407) (lf 581699) (lf 3350935) (lf 102266795671606))) (node (node (lf 10000343173) (lf 3154452519) (lf 5704933395) (lf 3375425)) (node (lf 5436219409) (lf 12819226795) (lf 193520221224992) (lf 3506545)) (node (lf 100615985504407) (lf 35738222026797) (lf 130307900350637) (lf 98966515908636)) (node (lf 35736342732817) (lf 125908377215173) (lf 3260687) (lf 13893058618))) (node (node (lf 1368199) (lf 10920940892388331913224) (lf 120960574849172) (lf 3244363)) (node (lf 10403094675) (lf 3288670225) (lf 13134568226422340206660) (lf 3506559)) (node (lf 972865490711117960) (lf 4362592303) (lf 811091) (lf 11274838056)) (node (lf 864779649745617040) (lf 99135754527527676485877828) (lf 3326235) (lf 1695811))) (node (node (lf 110512261243017) (lf 10994520702001000833058) (lf 48933972287513) (lf 3391835)) (node (lf 46731190509573) (lf 1532087) (lf 1612345847780524070) (lf 1105987)) (node (lf 51129237069845) (lf 35738356260913) (lf 3129466) (lf 116559775957036)) (node (lf 55528357437477) (lf 1794243) (lf 3260715) (lf 14228774996)))) (node (node (node (lf 1204359) (lf 99517413499013) (lf 647239) (lf 3359035)) (node (lf 1302663) (lf 8707655931444491223180) (lf 139103053766869) (lf 3457383)) (node (lf 7822230218758660702340) (lf 12819292311) (lf 1925227) (lf 105563317338136)) (node (lf 14966595743) (lf 1630403) (lf 3514795) (lf 109963377180726))) (node (node (lf 11074117765) (lf 100616656707747) (lf 51132995624981) (lf 3506497)) (node (lf 10805715081) (lf 3288719405) (lf 827491) (lf 3424627)) (node (lf 13745439023113) (lf 33539064438813) (lf 130307497500845) (lf 13087506460)) (node (lf 4362346521) (lf 8412670172896167502018) (lf 3490067) (lf 16912957498))) (node (node (lf 22541666230281) (lf 792726454291169416) (lf 188022394601494) (lf 3391829)) (node (lf 1220629) (lf 106114751783085) (lf 13134568226422339960868) (lf 10470088732)) (node (lf 50031738724379) (lf 4228341791) (lf 17181909208) (lf 13892911144)) (node (lf 2886000675) (lf 8560262142083443769540) (lf 3522847) (lf 15302418532))) (node (node (lf 24740957921293) (lf 129205167038635) (lf 136903762026649) (lf 3375457)) (node (lf 99516071190675) (lf 1532051) (lf 860261) (lf 1695751)) (node (lf 85837127663781805736280084) (lf 1441187619047702576) (lf 141304224751809) (lf 100067638165556)) (node (lf 29140078338053) (lf 5436448837) (lf 3457325) (lf 2031823)))) (node (node (node (lf 1597603) (lf 8412490009117514285188) (lf 1712209) (lf 3522875)) (node (lf 1695919) (lf 3288719403) (lf 121510330736797) (lf 3457387)) (node (lf 1677910035) (lf 67624059232299) (lf 1941613) (lf 10201194520)) (node (lf 18144022470681) (lf 55531042054213) (lf 3211529) (lf 125356540198966))) (node (node (lf 13221798021) (lf 819750800901554310) (lf 12544200349672429731908) (lf 3227973)) (node (lf 14027071633) (lf 35737416605737) (lf 811043) (lf 3187075)) (node (lf 10330573015638421438472) (lf 11658630518499585654812) (lf 7047094321) (lf 125354795368476)) (node (lf 106113677910173) (lf 8412670172895966150788) (lf 3408153) (lf 12885549120))) (node (node (lf 79791760605864921497911300) (lf 1044931881915957384) (lf 729173) (lf 3539285)) (node (lf 46732801122323) (lf 106114751766673) (lf 129757943210148) (lf 12080021511)) (node (lf 10404369013426501156891) (lf 106115691405495) (lf 1007707) (lf 16912810024)) (node (lf 11476983971) (lf 8560262142083443769480) (lf 3227943) (lf 2064579))) (node (node (lf 95118293082253) (lf 33538393350181) (lf 1794139) (lf 3490145)) (node (lf 117110136283283) (lf 169328817643556) (lf 860201) (lf 15301640199)) (node (lf 990879889489084564) (lf 1441187618913386528) (lf 3162371) (lf 13087703092)) (node (lf 95119098552483) (lf 5167947789) (lf 3375413) (lf 16644735060)))) (node (node (node (lf 2483101701) (lf 25841275035683) (lf 663569) (lf 3326269)) (node (lf 2214731785) (lf 4228243499) (lf 14966964382) (lf 3408241)) (node (lf 3691175955) (lf 11585104751532957843482) (lf 7315693613) (lf 16644243480)) (node (lf 4362346527) (lf 97926681079912863791333380) (lf 3326221) (lf 12482797626))) (node (node (lf 319495) (lf 26940786663433) (lf 121510599237781) (lf 3457353)) (node (lf 1543675923) (lf 4362477613) (lf 55531981545509) (lf 3383707)) (node (lf 7969714099905612644488) (lf 35738356244527) (lf 202317119488048) (lf 98967321215016)) (node (lf 106113677893777) (lf 113263053914246) (lf 3522841) (lf 16644571200))) (node (node (lf 110512261111941) (lf 32438747504683) (lf 729113) (lf 3473751)) (node (lf 29138736029701) (lf 1499317) (lf 7047241799) (lf 12482723847)) (node (lf 120409073885339) (lf 106115691372703) (lf 17181941996) (lf 105564659515436)) (node (lf 29140078338083) (lf 1794253) (lf 3457321) (lf 125357748158536))) (node (node (lf 918828891648401540) (lf 130303739125925) (lf 122060556427418) (lf 3391845)) (node (lf 99516071190661) (lf 1387141674136010772) (lf 57731139051561) (lf 2064391)) (node (lf 1302559) (lf 140750441922720) (lf 3252619) (lf 116560312827956)) (node (lf 125905692565667) (lf 15906513101) (lf 3506485) (lf 2064632))))) (node (node (node (node (lf 1106053) (lf 99517145063557) (lf 14832738445) (lf 3473719)) (node (lf 1302673) (lf 130303739076749) (lf 6241820701) (lf 3359079)) (node (lf 117110136348821) (lf 170427993604118) (lf 136904835670185) (lf 98966247473176)) (node (lf 10551816850933027127318) (lf 680003) (lf 3416479) (lf 105565330604086))) (node (node (lf 11074084997) (lf 3691323431) (lf 745555) (lf 3408193)) (node (lf 9731940489) (lf 12819226791) (lf 193520221159456) (lf 3539313)) (node (lf 711652314142883974) (lf 35738222026781) (lf 139104127639725) (lf 100066027552796)) (node (lf 2214830097) (lf 117111478853765) (lf 3293455) (lf 116560715481146))) (node (node (lf 1630343) (lf 92919941079177) (lf 990910679573102740) (lf 3260747)) (node (lf 1220755) (lf 4362477585) (lf 13134568226422340206628) (lf 3539327)) (node (lf 1269787) (lf 4362592287) (lf 203417839222866) (lf 13087604776)) (node (lf 1335331) (lf 99135754527527676485877768) (lf 3375389) (lf 14227767363))) (node (node (lf 6198790635083801870468) (lf 10994736874783114616866) (lf 5973286937) (lf 3490139)) (node (lf 46732801187861) (lf 1499299) (lf 196819561267238) (lf 1597575)) (node (lf 33537319477269) (lf 35738356260897) (lf 25636585534) (lf 125355869110316)) (node (lf 29139809902597) (lf 1925315) (lf 3309867) (lf 15301640271)))) (node (node (node (lf 1335431) (lf 125905692565637) (lf 1712335) (lf 3391803)) (node (lf 1433735) (lf 1062946280693907596) (lf 121510733455517) (lf 3506535)) (node (lf 1237015) (lf 104465886920854) (lf 7315742763) (lf 10201096216)) (node (lf 10671579287) (lf 1613893) (lf 3547567) (lf 12214460470))) (node (node (lf 13221601413) (lf 100617059377319) (lf 46734814781461) (lf 3522881)) (node (lf 11879456905) (lf 35737416622121) (lf 7181475939) (lf 3473779)) (node (lf 10330573015638421454868) (lf 35738221977645) (lf 139104127393965) (lf 109961632350236)) (node (lf 4362346513) (lf 7822338331541218279556) (lf 3211543) (lf 12885450816))) (node (node (lf 40134926082057) (lf 1044931881915957412) (lf 1540279456575832086) (lf 3424597)) (node (lf 29138736029715) (lf 106114751783081) (lf 130307766132901) (lf 11274616839)) (node (lf 50031738740763) (lf 4228309039) (lf 16712007896) (lf 116559507521576)) (node (lf 6644097059) (lf 7969930299079227113608) (lf 3178785) (lf 2031683))) (node (node (lf 24740957888517) (lf 1053937981860438178) (lf 136903761928345) (lf 3408225)) (node (lf 117108257235091) (lf 1482805) (lf 7047258185) (lf 1695879)) (node (lf 88521223348365) (lf 1441187619047702560) (lf 17249042680) (lf 102266661453876)) (node (lf 55528894341157) (lf 6241787981) (lf 3522861) (lf 2064463)))) (node (node (node (lf 873787397950718084) (lf 8412526037914533249156) (lf 663629) (lf 3195197)) (node (lf 927837191354318982) (lf 3288719399) (lf 139103053717661) (lf 3178861)) (node (lf 30238650343447) (lf 11585104751533025091626) (lf 7315742821) (lf 13892780056)) (node (lf 35736342749213) (lf 55531042086981) (lf 3227913) (lf 16644489270))) (node (node (lf 7231862348606289805445) (lf 1384489) (lf 12544200349672429731860) (lf 3342661)) (node (lf 14027202705) (lf 26941055115281) (lf 1876069) (lf 3219847)) (node (lf 88520954929289) (lf 11658617006051033448476) (lf 202317388120144) (lf 16644276252)) (node (lf 106113677910169) (lf 1630279) (lf 3424537) (lf 13893107776))) (node (node (lf 92918464454789) (lf 1044931881915941000) (lf 5973385289) (lf 3359063)) (node (lf 15944596496389) (lf 106114751733905) (lf 127558718357668) (lf 12080701492)) (node (lf 10404369013426501148690) (lf 106115691405487) (lf 1007675) (lf 98967589650476)) (node (lf 1368227) (lf 876635) (lf 3375401) (lf 13422420040))) (node (node (lf 95118293049477) (lf 90673421238059478307651620) (lf 6241869907) (lf 3514795)) (node (lf 86321931657349) (lf 169328817643540) (lf 7047028777) (lf 15301927012)) (node (lf 990879889489084556) (lf 141300197744801) (lf 3187075) (lf 109963242962996)) (node (lf 99517145063587) (lf 7315628109) (lf 3391797) (lf 16913170516)))) (node (node (node (lf 4630618117) (lf 30239321546787) (lf 114912791199888) (lf 3277119)) (node (lf 3288473609) (lf 4228243495) (lf 6241853521) (lf 3441009)) (node (lf 3691241495) (lf 105015911211163) (lf 7315497005) (lf 16912678936)) (node (lf 18143888220177) (lf 117111747322053) (lf 3162383) (lf 13087752250))) (node (node (lf 581639) (lf 57727112224777) (lf 120960776315076) (lf 3490121)) (node (lf 1812127763) (lf 3288702993) (lf 59930430971973) (lf 3408255)) (node (lf 972865490711134356) (lf 4362592315) (lf 1657384043480219696) (lf 100066832859176)) (node (lf 106113677861009) (lf 1646665) (lf 3195163) (lf 16913006656))) (node (node (lf 92919001391241) (lf 32438613270563) (lf 5973286937) (lf 3490135)) (node (lf 46730922074117) (lf 1532085) (lf 6644359207) (lf 12483354682)) (node (lf 120409073901723) (lf 864796144299262110) (lf 17181941980) (lf 13087637548)) (node (lf 55528894275619) (lf 1925325) (lf 3522857) (lf 16644636744))) (node (node (lf 385031) (lf 130303739125901) (lf 1810525) (lf 3424613)) (node (lf 117108257235077) (lf 12148048020) (lf 7047028777) (lf 2064519)) (node (lf 2214846487) (lf 140750441808032) (lf 3285391) (lf 125356405981236)) (node (lf 125906229436579) (lf 14832738501) (lf 3522869) (lf 125906229436579))))) (node (node (node (node (lf 1335429) (lf 125906229469349) (lf 1695823) (lf 3506487)) (node (lf 1433745) (lf 792728653582860428) (lf 6241755165) (lf 3408231)) (node (lf 117110136283269) (lf 1396149973036613654) (lf 136355080077512) (lf 100065759117336)) (node (lf 10805829783) (lf 811075) (lf 3449251) (lf 12214362166))) (node (node (lf 13221568645) (lf 3691372583) (lf 679955) (lf 3440961)) (node (lf 10805715085) (lf 1450033) (lf 193519952724000) (lf 3359091)) (node (lf 819742003734659206) (lf 33539064504365) (lf 139104127590605) (lf 102265050841116)) (node (lf 4362346525) (lf 125907571875973) (lf 3326223) (lf 125356808634426))) (node (node (lf 1122313) (lf 128104984289447) (lf 5973368903) (lf 3342667)) (node (lf 10403111059) (lf 91880723694654925561987088) (lf 13134550210374361710628) (lf 10200743943)) (node (lf 32437673631771) (lf 4228341815) (lf 141303956185305) (lf 109962437656616)) (node (lf 2617548835) (lf 99135754527527676485861384) (lf 3440925) (lf 14228676692))) (node (node (lf 7379382255801213173892) (lf 102816082665643) (lf 136903762026697) (lf 3178845)) (node (lf 46732801122309) (lf 1499283) (lf 196819158614054) (lf 13422362631)) (node (lf 51131384569877) (lf 35738356162593) (lf 25636585534) (lf 16644407340)) (node (lf 55528894308389) (lf 1925339) (lf 3391789) (lf 15302516836)))) (node (node (node (lf 1335443) (lf 125906229436549) (lf 1695943) (lf 3440955)) (node (lf 1433759) (lf 1062944631225090188) (lf 139103053766813) (lf 3539303)) (node (lf 17044108140563) (lf 1531963) (lf 13355992207901063921706) (lf 13087473688)) (node (lf 12819095703) (lf 46734412161093) (lf 3383707) (lf 13893025846))) (node (node (lf 11074183301) (lf 100617059360931) (lf 48933972254741) (lf 3547567)) (node (lf 14026940553) (lf 3288719401) (lf 6778806307) (lf 3252619)) (node (lf 10330573011789929414664) (lf 35738221977629) (lf 1067481769849749676) (lf 13892812828)) (node (lf 87045020344130017658339344) (lf 8412634141899923931268) (lf 3277079) (lf 13087801408))) (node (node (lf 79790579942186610048679940) (lf 8560081976655523119240) (lf 188022394503190) (lf 3473749)) (node (lf 46730922074131) (lf 106114751766697) (lf 130307497435301) (lf 11275395112)) (node (lf 10404224882845128286226) (lf 4228309023) (lf 140754200363224) (lf 125355600674856)) (node (lf 11208532131) (lf 8560226109437932765320) (lf 3309861) (lf 2031811))) (node (node (lf 42334217805837) (lf 1053944579064422562) (lf 136354006204616) (lf 3440993)) (node (lf 99516339626131) (lf 33538661720085) (lf 7047258153) (lf 14227767303)) (node (lf 121506840682637) (lf 11806208975238779502624) (lf 17249042624) (lf 105565196386356)) (node (lf 55528894275589) (lf 6241755205) (lf 3178801) (lf 2064591)))) (node (node (node (lf 1089541) (lf 8412526040113556504708) (lf 663625) (lf 3244349)) (node (lf 1187857) (lf 4228259887) (lf 139103053652125) (lf 3285391)) (node (lf 2080579607) (lf 11585104751533025091610) (lf 7315742765) (lf 116558433779736)) (node (lf 2214846493) (lf 55531042021381) (lf 3326217) (lf 16912924726))) (node (node (lf 73735) (lf 26940786663461) (lf 12544182333624451366932) (lf 3375433)) (node (lf 7674638256168252833928) (lf 3288703017) (lf 57731139264549) (lf 3416479)) (node (lf 119307280507017) (lf 1564735) (lf 202317388120112) (lf 16912711708)) (node (lf 88521223381137) (lf 598087) (lf 3473689) (lf 116561118134336))) (node (node (lf 92919001325701) (lf 1400875) (lf 5973385241) (lf 3408215)) (node (lf 29139004497941) (lf 797232803100295312) (lf 129757741613220) (lf 12214255623)) (node (lf 120407194837147) (lf 106115691405471) (lf 8255266875) (lf 100067101294636)) (node (lf 1351717) (lf 12175328519692063703106) (lf 3408169) (lf 13893173320))) (node (node (lf 112711552966797) (lf 90673421184014633310388236) (lf 12765696388745191374874) (lf 3539297)) (node (lf 99516339658901) (lf 169328347742228) (lf 7047258185) (lf 2031623)) (node (lf 990878240020267148) (lf 106115624206496) (lf 3195139) (lf 12080242740)) (node (lf 125905424130211) (lf 6241755149) (lf 3424565) (lf 16644866148)))) (node (node (node (lf 2483200005) (lf 2751782947) (lf 696403) (lf 3326271)) (node (lf 5435957257) (lf 12819243183) (lf 5973352481) (lf 3457393)) (node (lf 84022336846697872777953286) (lf 104466155389082) (lf 13429720636300764741676) (lf 92369446043676)) (node (lf 35736342732825) (lf 125907840344261) (lf 3211535) (lf 109963645616186))) (node (node (lf 1122439) (lf 10920940892388331929636) (lf 120960776315028) (lf 3162443)) (node (lf 10109185061857406386195) (lf 35737416572945) (lf 57731139018789) (lf 3441023)) (node (lf 972861642219094152) (lf 35738356211743) (lf 1007715) (lf 102265856147496)) (node (lf 725166411895472272) (lf 44535120453701) (lf 3244315) (lf 13422362691))) (node (node (lf 110511187435657) (lf 58827831877675) (lf 5973385289) (lf 3539287)) (node (lf 46732801155093) (lf 1482915) (lf 196819561496646) (lf 12885426183)) (node (lf 981886983952621714) (lf 860289795624386718) (lf 16980476124) (lf 109962706092076)) (node (lf 29140078370853) (lf 1794255) (lf 3195179) (lf 16913072200))) (node (node (lf 385055) (lf 97318390243469) (lf 6241869909) (lf 3457381)) (node (lf 117110136316053) (lf 1499191) (lf 136904835899593) (lf 85772107743256)) (node (lf 4228128799) (lf 1597507) (lf 3293443) (lf 16644472884)) (node (lf 99517413531813) (lf 15906480325) (lf 3359031) (lf 99517413531813))))) (node (node (node (node (lf 1597573) (lf 125905424130181) (lf 663631) (lf 3522871)) (node (lf 1695889) (lf 1062946280693907620) (lf 12839352759550854397980) (lf 3424615)) (node (lf 6641530511650192507012) (lf 12819292327) (lf 128108407095464) (lf 102264782405656)) (node (lf 12819112095) (lf 1614019) (lf 3482023) (lf 13087719478))) (node (node (lf 10000375941) (lf 88858040197222780681601030) (lf 1744981) (lf 3473729)) (node (lf 11879456909) (lf 35737416622125) (lf 1585317652275527712) (lf 3391859)) (node (lf 1253401) (lf 33539064504349) (lf 139104127590573) (lf 105563585773596)) (node (lf 2214797329) (lf 125908377182341) (lf 3391763) (lf 16644522042))) (node (node (lf 22541666164741) (lf 128104447385737) (lf 188022394601542) (lf 3375445)) (node (lf 1237139) (lf 97318524526761) (lf 13134568224772871192612) (lf 10201653272)) (node (lf 32437539397651) (lf 4228341807) (lf 17181909224) (lf 11274936360)) (node (lf 2885984291) (lf 128107668971721) (lf 3490077) (lf 15301640259))) (node (node (lf 1155085) (lf 102815948431523) (lf 119311307448473) (lf 3318163)) (node (lf 86321931657363) (lf 1532067) (lf 1908841) (lf 13422878792)) (node (lf 85837127537679366701088780) (lf 35738221944865) (lf 3129406) (lf 16912842796)) (node (lf 55528088969221) (lf 1053962173398220994) (lf 3440941) (lf 2031695)))) (node (node (node (lf 1597587) (lf 6641602578041397330052) (lf 1827023) (lf 3473723)) (node (lf 1695903) (lf 1062946280693858444) (lf 139103053717709) (lf 3391851)) (node (lf 30238247673875) (lf 34638710399019) (lf 15906726059) (lf 109961363914776)) (node (lf 1318945) (lf 55530505183301) (lf 3178761) (lf 116560447045686))) (node (node (lf 13221666949) (lf 783718705347707014) (lf 51132995510293) (lf 3178821)) (node (lf 11879587985) (lf 4362477615) (lf 876643) (lf 3449251)) (node (lf 10330573015638421454856) (lf 33538661785629) (lf 7315529777) (lf 116558702215196)) (node (lf 88521357631641) (lf 8412670170696942895236) (lf 3375385) (lf 109964048269376))) (node (node (lf 79791760533807327459983364) (lf 1044928033423917192) (lf 1777753) (lf 3490133)) (node (lf 29139004465171) (lf 97318390276241) (lf 129757943210180) (lf 11543830572)) (node (lf 10404368998033204142098) (lf 96111964126363120197550110) (lf 1007723) (lf 16644374568)) (node (lf 1351843) (lf 8560262138234951729288) (lf 3211559) (lf 2064451))) (node (node (lf 9887797112474236461060) (lf 1417261) (lf 119311240331416) (lf 3473761)) (node (lf 117108525670547) (lf 1387141674136010772) (lf 860233) (lf 14228185172)) (node (lf 720662262378037388) (lf 1441187619047604256) (lf 17249009856) (lf 12080144436)) (node (lf 88253503491431971867082756) (lf 7315497029) (lf 3211569) (lf 125358553464916)))) (node (node (node (lf 1409359877) (lf 1368103) (lf 5436416017) (lf 3277117)) (node (lf 5435957261) (lf 3154468903) (lf 995415378645057692) (lf 3375473)) (node (lf 3691192343) (lf 11585104750433446215706) (lf 7315693645) (lf 125354526933016)) (node (lf 2214846489) (lf 97926090784102505085681668) (lf 3178765) (lf 105565599039546))) (node (node (lf 188423) (lf 22542605918217) (lf 12544200349672429617172) (lf 3424585)) (node (lf 1204243) (lf 35737416605713) (lf 59930162520101) (lf 3359103)) (node (lf 720660063086346376) (lf 35738356244535) (lf 202317387923504) (lf 94569274638376)) (node (lf 106113677893785) (lf 927851487757353094) (lf 3490073) (lf 125357211287616))) (node (node (lf 110511187370117) (lf 25841543503907) (lf 729161) (lf 3424599)) (node (lf 46731190542357) (lf 864788446912544912) (lf 1062977070777794724) (lf 12214919222)) (node (lf 102814874558611) (lf 106115691372719) (lf 8255135803) (lf 102266124582956)) (node (lf 29139809902627) (lf 1695949) (lf 3424553) (lf 116561655005256))) (node (node (lf 918820095555379332) (lf 90673421238059478307602444) (lf 14832853147) (lf 3375461)) (node (lf 117108525703317) (lf 1387141674136010772) (lf 7047258153) (lf 2031751)) (node (lf 990879889489035404) (lf 140750441922736) (lf 3227907) (lf 13893009460)) (node (lf 99517413499043) (lf 14027432133) (lf 3473717) (lf 16913301604)))) (node (node (node (lf 4630814725) (lf 30239724216359) (lf 6107603027) (lf 3350935)) (node (lf 5436088337) (lf 11745452199) (lf 193520221225040) (lf 3482023)) (node (lf 100615582834835) (lf 35738222026805) (lf 139104127639781) (lf 94568469331996)) (node (lf 2214830105) (lf 112713432342661) (lf 3244303) (lf 12482895930))) (node (node (lf 1237127) (lf 10920940888539839889416) (lf 118761551593620) (lf 3195211)) (node (lf 10134659219) (lf 4362477609) (lf 59930162274341) (lf 3473791)) (node (lf 972865490711134344) (lf 4362592311) (lf 1007699) (lf 105564391079976)) (node (lf 864779649745649808) (lf 48933166948361) (lf 3277083) (lf 13423370312))) (node (node (lf 110512261177481) (lf 58827831861283) (lf 5973385241) (lf 3359067)) (node (lf 29139004465157) (lf 1482899) (lf 196819561496614) (lf 12886007872)) (node (lf 1286173) (lf 1581121) (lf 140754468831452) (lf 13892943916)) (node (lf 24741763391493) (lf 1925327) (lf 3244331) (lf 14227767375))) (node (node (lf 9961593105864873607174) (lf 130304007577765) (lf 6241869853) (lf 3506533)) (node (lf 99516339626117) (lf 170428463505446) (lf 136904835899561) (lf 92369177608216)) (node (lf 2080595991) (lf 565315) (lf 3326211) (lf 16912908340)) (node (lf 95119098552453) (lf 13758931085) (lf 3408183) (lf 95119098552453))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x143223ac65f08e9169e33184748b47198423a41838b92060a05ec5a90179167e2d380bc80ff168c03f459b8b3601fa2bec59f00fd00062be80008aff15fc00043bd88ae0ef2480c037120118f6203863c804b001c01248eb870a241243ec45d11d521be43e886e903b13b440e45a5806a169245ac45512510ee61c483b8912f148c45a48258162225a113c039044d047601b811c87330dfc1cc439786fe0e5a028c03500a1013e01a804e809b00d402643ab870e0eaa031c03d00c5019601e80648837102c20d4123807e048a092c03f0249126614f8824845f01041174231808208c21d4c38707510eb61c383ac875f0e1c1d7440f881e12621dbc389076d24a620e8117089116862d0807e9153000445485aa8c37186c1a745758aea0002029c0530491249e06481708c2318b430846098d721822352c6b90d49100e2008403051524663d089188b971bfc0f28716877b127c1de8446835b01fc0d6859b0d62172a34ac20109ad186e30d807e8b431a542d0492583ca1d8a1d8c3870761176617a85d90479248e03981ff051910ae2a0842b098924861ac83570125247e0f581dd0e9924761698870816b016c05a491b883a112a45bc059116d246636d80928caf081c268463583e2099c14245718d6215c400046318d5a18c22c9c6ad0b250f0627783b50782111c32986348b0b12842c28656922f0b341bb464585e620a421943d58c8a0f5248ac1e509ee0902489c1310be60bca488c5110ab9243e18f82f2921b124c21e490b8cda129a484c419013614ea483c46b0a0601841e74905895e12c44054817902e23f2481c53f08652406089810f0af123fe0f282f4918b0e444624875809610541e245d990ea176247ec117060123ee16882c9012517b616285ed00fd234e23188e68b73118c46945b38d5e16ca2c5c58b0b7116762ce807e91f30794177c2ef0be604c247bc3b511eb12a426e481390260bda479c6250c02200a478c46b0a91161e2c385d880eb14ac03a48ef8ad2151a476c33506f1175e35785d691d7035c46948e99096129a473c415094d235619188d48c8319041ea48d5833a0daa423c84711a9239609885d90d3e16d2471c46b0a9523861c884f50991237e22f81a90255232e06288ca91bb120c46a48db8952146426148d9898a150421a48d588ba235246bc3910be923561c8843691a7067c025813091a315a42af48cf81ba10d2099c1330491077e0ef82408c870c841b4457b87aa15ec321407580ea0a3a466c29f03a209b2465c18b02b916de33985b691930e9426948c7864a209a45ac2690519009645a8207049e134426983fd004a0eaa462c4a90981230e01b8039060523062768223047922fe11184f3047d18f6209841907aa01bc31e86b10b2d22f624484409177037417c48b98a72111c34b86538d72194a30dc5a10d2a186a45bc207049d22d610383a709a522ce0c7836a91630cfc1b448af81f610fa2b9c5730c7a0f52456c31f05e122ae25484c291531acc2ba48a78586106429d48a5867e200a451c41d0891228606e82f2913f12a426f489d8aa60c4a44dc81305e122663be81e50fe9192e357864a912f06140df488d859a223244ac3450601224e165837511230a8c128463f8742133a2e3c63f07a916262c485c6911f11942a5488d83e2092243cc35310f1222e31086b78aa616362c686b70ac92146195831f0ead073612881cd04a51a0e42886829113140c2a54887905210d21dcc0430771221629384d091070dc443482f891030e84269487f8452092243ec38707120f3a43dc813098921e61aa80928cfb19f434f864c90ef08ac1ab830a90eb161c2fb4873881610341e8486188d621822f4c69f0bd121c616580928cf31ad433c486f87a20f3c1fb83b08b0b161433645f5883a10d22ddc6b30b75179635a85e48bcf17d435785e6908f129c324c8470c9121b616681fd049121ae293855890d3201c311486788ce03ac09e45dd8d661772432c5270ab9160e33c85830d3214ea431c46b0a991f163e2801290c315a42a6485f8dde1f84049485d88d6119c3f8467b8d5e19ea3cdc79b0db6004a2f0c6950bc1216e07e8467027921663b6877f0ad21df242bc62b06d121562b08853907619a2428c6b90d2d17f62fe86b90b5d213e03f83d50b3a1acc31f484d8926156a425c6290ce319cc338484988d2152a423c6b50cd5211629a8561106b20ec34b482b90561ada315c62b106a1592421c83709bd1a1e35786868c0f162c303484189060694250483f834a0db241ec67710771ae435b4839820a0bea41bc6870d5e1af241ac58b0d8520ce249855c8c031abc30048318d7a20be3578656905b14442ac482b8d7218822fdc58b0bf517ce2f986b50b6120a632785f88d4b1a942a145a580fe01442cd86b10b1d160603f85810b49209e0ee82f0904b0744118482383ca0bc2327c5890c9d208620e8432903f11a42a4481d8952078411184c309be206e33b88198d721a0a40bc621102b1ae42fe4579800201fc2ba86b30b3915de00085790aed204e2fb88118d3e19f2407c58b0c55203635a8648901700041ea85770d5a1902404c5850be9201e35a85f28bdb166c35885ec900b1e743d287a3072210c21f1c3e30025200e11182fe9003089426f433d82360cf418047ff8826121425347fd88fe12823fdc2b906d1) (ReplayFast.packedGroup 6 0x5cc060c26d018200140844155850223ec0bb817301820554003810892ff17c441d83f18aa6158212dc1e504b5006e15983f10f4e25fc00d49818cc617da455c5130956130a2cbc41f08fa10ca139c5130a69006e3f887190efa03742ae851100361fd444c825b89ee22ac17a40678692159200dc5110fe21c6422f85530efa03743f487e70dea1f2c39485270a4a1d943d681dd064a0ad446384710be217e42fb80690c1216dc32785e90e66251c13b827300ce096c12c817702e6050c060831502120d2400a859b0afa165c2bb84210035255618f82bf12aa243a4bfc2d90f252116278884492fb20d429a47298a3e15721f8c2b307e21e8c38a878f05b21de4394855a915717dc40888aa92630cec32146ad800e1ab2394c5690f6a0c7c15f872887e30acc1f88930817b1314340806b8bf60bd2034c1dd117617dc2f485f900d209dc139806d00d602f212ec27704e601bc12e85730b2d25ee1bd8379129f0d6447d43f187e2253a46dc75511b61e422afc5f70cc6157a4b9c3350dc1157e2af810d8a2214d205ec0dd04b6096412e864107aa15dc2c08421028e043405e493f8f6624fa4b8c90f100e188c19d836a924b10744ad47c5800e1f12472c1dd124900d601b803502590fc6472855a8037233c00d83f100dd23962b488e50f2e154c22f85690f621eac36e80dd12e21edc0f284f705ea17c42fc85f7107616dc3278811128e23641c9841d0dc21a942198347069212ac23e884e92e3154c2b488650eb2231c2f8896b90761582472c0dd057e25ac36c87990f3e06a422f897112c2044447288650f4923960d482bf03ca13dc4728047009225cc4b6897986de25de31089759076159a4b9c577043a17624b8c8510eae25be0ee888292db0d041a1857c91cb239448a496b921e0c7c4aa472983521ca24b4c4a909da130a498c9310ab525063bb8940925b24b43aa49678f1a0044003800f0d3924c6159893112cb1e044b1c2d90ed5258620e845f11be11244afc6530b5d24c62b482b312621e0c16c88589297252c29c495d8ce21a824adc45f01ae120c21949319262253a4a9c1a906dd24c615f81a90aa60cec498494f8e0e253c4a9855a92b31584418844691db154c29c8697107623b42b1495788fa12041ea4955900e188c19d836892a715a43848951863e215e2a9833b057e215a4a7c70505b21c0a4a6c6790d3214d24a5c6a10ce2129a4a4c2d90e090ace159871b127a1ea249cc5f10ca622d23dfc60710050ace3df82b30f2e249c3d34817800e205a159c2b3068a24e23d6c0070f5924e649c8718928f01240d38130928b012c27d8240926704c4095804912010ace3df893d126501a6159806904ed24a600389289287108421949418022003c003868e927f004400780070d2124f61a289389277154c49549398aa624ac47e4937843e24ac17f49338e12249e2b4855a8d6f1adc2f847d181fe03b434f47bf8f7e1f4449b48b18c46209e40388268fa31f4419b831f0e2a22c437e80e305e6201c31188e1857e0da2458c337063e154c15f88b10c42188c3048807062a0bcc0a189268f93146447047bf8f921efc49989378e0e1f360d4833f0f9924ce4998703126e01cc07f8176926f0b7449ac2df0d4d24ce19b88fd0c021af419b86e0925f104c42747c9925e1d5c383833f056206a43e449318c560dba497c7d10e020cdc496c88b0c8524ae30086bd0ac924a600780110c59242e0d4887d857e0dba321c2b10c851d6e0cf848308be1d6c43e47bf8f7e242c38386fd066e0c8c2a982bf0c5622c2485c7d10e4a067422f8483067e241615f836f103b18a433884a0902f0044007879a8fa30cdc0d487cd857e1f2640b836e8f8b004400786888f7f1e8c38a86cf0e5d1ab600886ac8f5b0044007869e8f0f09642bc47718a3220723adc4150b66242a3a1c53b0bae1a6a394c3710e1b1884377c83b0dc70cec370c5530ac91b3e19b881711a91b2608b812a8d73096c44e46b58316031409246b3859a0dd2358c30105e6201c2ff44038d62100c14583ff08811ac620083fd08811abe17382e907c11ab600786a88d5700ac03b42678f6609a400387b304ce09a40078690877310341dc40138df6004a353c6c70d4d1a7e37b869e8d3b1b5c34e46918dbe1a42347c6d30d1d1aa637787c48d131b2434446738de619ca333c6cd0ccd18b6367862c8c3f1b9c30f43e78dd60f9a1c4c04307110df6370837c8933010424c43b7881a0eda1f3c6e307cd004600883e6800f001c1f3400f801e0f9a009c7d100251a9e38680128d3f1f34009469d8f0e004a348c7ad00251a3e3b880128d131ca400946738f92004a333c743002518b63ad80128c3f1efc00943e187c2004a1c4c38900250df61be8012870f0e1c009457f8c3e15fa30ec61f0c39186630f86188b83187c2e045998c3e16622cac61f0b2901fe333807e8003199c00045d18d5a17422e3c6b30b8d15d635985748c271acc309459b8d62166a0c1c62d0305176e31685da8bd718b42f5465f8d5e197a31bc6af0c6d172635a85c88b531ad42d445a38d6a168a2cfc6b50b3d182e35a860a8b4f19cc2d340bd8ce602f232dc6730cb518ee339863a8a1b1a7c28646638d3e1a72330c69f0d1118e634f863888eb1ae423a45438d56150a32fc6a90a85172635385428a1b1a4428645a98d1e)) (q (ReplayFast.packedGroup 6 0x25760d280e306e221a643482f2917310544fc45c191721e042e087a313fa15644ae89e90f49205e244855a8b8301ac3cb88b90f02156440b8725034a170429387a5095227622e0c5c10f3a281c3d289ed89fa151a40bc55913da1e944ff8a210f431e842ad852b102d28863d28a07917225743c049ff91721e04291895d8ee21d5a2e0c5590a2201ac3cb82bf082a13ec4ae845d0a761c9434c89ed101a19e43d28a1d0b8127e622e84a6917322e4273854693eb203421948b9905a151c0358797057e22e43838549103e11ac3d1879d12ba1054392853b0ab61a644f6847b140d22e60358797057e22e43ce84fd0f4a12a429a86990cf2258e26181e512c522e60d482bf082a118c025853b0d46203c2c585db06e204c44fa82d905da1daa341c7a3083a22e2035c56911de01ac4ff86830a0e27ce2328a188d0715a42ac851111de139c27f85030f4a1e742548415076a14cc229c68309b901ae229870708b223bc3d1841d00d61cf427f85030f4a27cc3ce406b88a623bc03584fd08de2862035c7a308a61c1c2b487a513f21dac0f280dd00d6286e50e89ba80d7114c38380dd00d619424fcc7a511de114c254870709ce0b643c08223022e27e24f8c6070605114e50c846b0f3a23bc22987a5082a0ed450d873d08d21e8c20e844f09ce287c29389f0943f15a42ac4453943211ac3ce844f0ad21054229864b0cda156c23d849e88a7286423487a308d612cc2b48453143b11ec2ad4a1b943211a43d1841d08d61e74477844f09fe1e944f9c39113e528662b48548942f137434586870cb61af42238a158a7e1582509c3e50a59284626089b98cf61a6c299484788c6105406b819f0906211a438ca0f137224840d8887106ed283e0dc82d306f5283606e896293db156c24689ed0ab117f618185fd0259282e3d18a0988d21c1a502c4831409281e4068452940b107421984471407203432a4a0181ba24e447f4817891a205a358c0dd0d6119f6260867d0861275e06e89d6900b1a942f84453883a109c3ce845310092576241841508ba06944ae49ff8ab227a628f89e90ab527f62ac855b0a4627a24afc44912be04aa4fdc4f1044627e618180d309bd27a63d0848913d127de0cf812a8b1b163433447bf876a1efa4ecc4f1057e276245cc3b511712576253895d0a7527d615f894493e710541e049f18eae0ad445c49ef83f2082c1f149ed8f42147c292881693d70ed419f87be93d3123c40b49e788ce10fa4f2c19906d50a7e41482f283a30a7c0e849e383da0bd24f0c8fd1387270c45a41d183a209aa4efc33f060127161c884a9076a17d44e2864693bb201c45049db87160f2a4ecc223067e0dbc26f86610c4d275e0f289d70a82221c17a49d783ca02f24eac483033e117c250848301ae2752364c48301ae1b244dd49d58cd6274e40689ba8d93117c328858b033e1b22069c6610c05031e0638124808f011c069813093a3108c212880a939f0b8c1728386939b045408885788f7f13cc3df85411006270c22347bf844613843df868c9397105442a49c9906a14ca4e3c5b30cd9271640c84dc8b830e4427c84c10a8210c2285c31501760c4c18a850b029e17041ea49c38cb6181242ac855093d270616f862c937f1c8c07f869c8beb11542fa49bd85be0b7434f49bb88aa20824dcc92106f124ee1a2893b100526de2108434936b05ec25049b381fe03b435449b1895a17224d7c4210b9126b632084ad0aed0aae155834106d1266e17d82df05ba266a4d5c17f062926a616f869c934f101c2994035806a261442741df808e077a0f3c04703ce09024d2c5170a2612fc1ea857f0842033421a49a38fda0044003800f002526860d4836a8d5b1f84356419b8092066c098499f856a0afc3ac499d869a0d2c2ce499b81fe1e6a4ccc1a3094d265e1918995834a0daa4c9c0ed01fe1a9a4c8c47d0941263e33884a4931b101c252498b8826120424f43ed88660fb421a498587060dfc21a46cf85560ce41b44475883e11f423a459b8b3616743178575084210cc21a83ed0731019e2a980668abf154c1a385628183006c3a880c10e9d0cde3a4855e81831cf4060873b0e96156c37f85690e7e06a447687390d9e0cda4b8c8950bfa237a4b0c6e312ab197c35e43378e3a0cdc190873705ba0b7c33380ff129f082417d494b822e258219bc33712a923b606e831f12e1030639e80c105b21ce2060c74b01821bfa2afc0070022003c33340c18182157c39f46ef8aa61a922afc0dd121e0ace37785f0818315a44a585690a8e0304366874912f61cdc1598745082a139c47642b389ce15a406e84fd123e0bdc4a5855e81831d24366832506f20dec4a7873680370acc00d80c10ff12556371882b06d503063ca82d90181252e152837a8a43067c24184151295055619a856281831c6c3f9877f01ba1ea406089550f7503063d4877f0e361fcc06e87950df61fb40aa82a5056a1d9c4c287f712fe228417a832703aa0dd439a8357124201c4147828502ee05cc29080c082ab1ea42a9877f0e361fcc06e8155130a1fdc4bf82f503aa13c42b086bf0cc614e420a87dd131313f42684987883a17224c2c0dd03ca260e4bf82f482ab1fcc38d87950f521dfc06e86fb0fda144412d87f712fe228446382f5064e1d9c0ea87350a5214840aa837506ae2484038828502ee) (q (ReplayFast.packedGroup 6 0x94a521c05f04a50d960d583650626071c14885788317062c0914a4181ee119c2214a3f88a21d2a51ec24b0156093a51dc0e301aa1c5251cc32d0f751f1606a82f28e5b1cb43e24a17876a115c50b853d0a82256251bc7e90a3e14943d64a3586520c5211bc2370605032e0f280cb05e928ce25f89a5083e10d24d6c415093d219e25589ac8c5f0b4c1658921012615c6090830a82cb047c433416382c6059425343978ae218bc1cb4a318282061409e487b887a10ec064838b10f60be2517c29309bd28b60ed81ed0aea28ae06782f2945307942644a278372289a3d3c04d0f4d289e0d88092813b027404c84a493e3092424c828488b706a41b8444b843e086c2bc4237846e04b2069c4f3022e116c1da89f10896150418180d309c127c64f8865c9407280c4dd4a218aca214c250497d92fa158a508c4ff0a95138e33084e285df03540ce82ee941b13fc2a34a0b89ee079411e4a09871611024ffc503111d27e60d484a093eb1054277853284db07fc039828f050a143c13649db89d2130a4b2c9f50cd523d605c811c878713bc1da83c2877b19c41de8430908f13a447a484389d2227a0aac15506ed013602687a887570eac29283fb0ab91e6620a84a48db321a44d046938ace20d427d4683925e153c2b1451d905e0e3a1e0c49312210e3e35e8566829b1814300865b0d7a1a0a035c649094101360358797108e0e3c02683c10a3a05341a181990c6e129429889db0c420dba31bc9750cd11476209838f108e01ac3cb851d131612943d181a914111476026838f0a3a1e8c23284ef0f391476335880d0cd2194c1c78847083a0e341f6879d08d61c1c45a80dd12c90f061c7884700d61e5c1e086370a3a19a231dc38b099d18de252849f035211f4505451d8aa225aa1e0c41513b61e74334846b08ca1c1c3d181a913210536026838f108e01ac3cb814d0f3a11ac23287070f46107427483c10a9e12bc4b443c183521b643cc879f0ae6171c34983c1116a1e0431b84a50cea19bc4078663076e167416c82c30ed614dc1b8832b0a3918de36c87990f3e276c4978621076d0f0632e8653101e19a41db892f09490536277804d87820e3c2a2884700d61e5c36c87990f3e18dc0cc81a9034a06ac383846b08d21e743d18415083a0e341e2857d0b3a164c2dd804d029a171a1e2c341055e27fa1c6c481071a262c3248430829b154423e849f0cd2194c23a88a301760532026c41d082a153c2b086bb0d821afc406863b0cc614e442182bf078a10d400b804c8c6f18dc20a841908261e7423584650e0e1e8c4ed86210cd20edc250847d083a1b643cc879f13f21b0435e865b11460454427854f095e197a4fcc5670ac20d0c2a7884e93b710543ce84650f4611ac383841308321b643cc879f0ca620ec45181150ace15841a089638a9e276a34ac41d088d18de2528675101e0edc33786630cda18dc2c58669107620644fc85670a720cfc1a182a5057e0ae43c0873d0eae258c02286950f3a11ac23287070f46283409846958a720afc39e85330db21e643cf83c507160fbc34a87a50a26213c4fec5510ac1258e1288253042e080444f87a4908714e415f873d07160e443d286958a7214cc15c85110d2a1d5a1dbc341055e0dba1c7c06b0f2e152c1c7879d0a061cf415f84fd0f4a12a41db83410686210c3c084e7108e1b643cc879f12c627f4497854f0a2621124fec5510ac21aec21185c892c701ac3cb89f9057e0d041a186d90f321e7c29c89fd0d32158433c854f0aa228844b149f9883227e2229c10b027d0e3e0358797076e152c423841506820d0c27386d90f321e7c4fe85610a9e15444fc853d109e0e3c3d284ff0e7a0afc1da845293f306ac16189f893fb1b0435f86710cc612941b28538876f152c2738847076e1cf428189fc871f10542548517071e28421dbc54b09ce211c1db87a509fa27f21dbc06b0f2e210c3c0854b076e159a4c7c36f131e18a24edc551109d0ede15f84e70d861aec35f85db0cf21984331853909f610443ce82d909521dac1db81e5122a131402289da944b167430983329443145c427484380d61e5c19f854b09ce2884512850310861cf2512c06b0f2e0cfc2a584e7108e27f64fe879c94470114152824894430cfc29e84a90ac61e9436184ff0c0e229439e49fd8ace0ed436086bf0cb61984223854109b9211e0358797089e211c2a549e9891210f236dc6bd0ac10ede27386db07660edc26e84fd09521e92423c4e7089e114422c84570f461c1c3ce84fd0a061e9439e84a9108e1e0417282e30f36266e1d188ae925f1064497496992aa1582423c33f1087088c4218566898f150426345b981aa16e23d0c1e512d11a0e22485c18a7e15921e0c5c10e7a27a43ce84150a8e152427f844f0f4a1a0c383881f0f460e4420e83c08d07170439e854709fe1e944f4879d00d61e5c34182b90eae1e843b581fd133627f439288470f451e8603587970d060ae43ab87a113fa1e8a3d0c06b0f2e1e840d48549089e27a43ce841513ba19ac50e84a6940f24e445049ff8a7220d42b3468393d21e74277841500d61e5c2a4844f0d061c1c0d489f98a72263c35046838a92113c4f4879d09de105440f86828f4301ac3cb832d10a21c942ac85230f41114e22985389097212c1b749e98b821cf44ecc5030a8d13ee20a84fb0a71) (ReplayFast.packedGroup 6 0x88c421408f836e0dd2043c091010e1e343f6856915ba1eca043c613025211ec1eb8233010e102c1e08a170faa023c1ee8ab50886040403143dd8dd60e8c4e743c18c26024411985450782023e309812908f60244119808f010e1fb42b481c105c203021e0cacf15c504a63098233081a021c205812907ba1f92094c7ed107a1ddc09480910ad22af43d941298c261c4c1eb809110e61f943f685690f66116415f81a9094219a433a866b0ca6176c4068129078121ce3098233081a021c20583dd95c2285c1ee88730fa92b8622786130e2620f43bb8091142e1f5423287e1083a18f4325866d09421fb40d485690f65184e3098ae095d702744274ae1907a1ddc04887ed0ad2152c3d983dd0fca2bac5738ae095d702442b487b3107a1ddc1efc31f15c90f061e087e087bb13f457143d78fda02442b487b307ae0f741ef872d107a1ddc19681a5057e0dc431386630c4220ec3e086e909e214e42b3856106820d0c2a78551125d20f616c883d0f192b4e07c82fa8bfb24f43af40918bfa1e340488777107b24ec3afc2db0f4d184e2358ae28bfb024416c877681232bac41e875f0a9202443c683450dd210142fe8049009626743ea861308ca1f8406e86c91272281c17a81dd066117f63c68117089e2b4c11187e101ba17f2048c127107a0cd41198091011e0b8c1728123045e0c2a439c3c910e60e94031483d907a2bae38988f115c520f641e8ae3942e1f5241ec4590c021e3441e86c30d7617ec40686790fda1d7c3d987c10dd21014477854909fa11943f287e111b61e8241ec6e115c9180630088fc8ebf0afc57587ed15da1d7c41e8ae295db0cac458c8b106d12bae56e8ae98f1a2b9e19d8ae585c21e9a571c5590a22149c3d087e495c30afc1b48623100e208a56fc51707a92b7619f8adb90061806300838e95b3077417c4995865a265256bc0990332164e02785930af92b560d5858095a711a4232871301a61f52568c1e5047d2b3e2068087081611941e488730746018a566c06110e52b2e19f82fe9407037450188b48b0713d420a858295932a64564894d158d2b2615c8ac7942e1d7244dca7d03d6226a4a6c51914fa13a44a64a0f941e21e41654ac5882a14ca561c18102552b064a689da957f1fbc06e87168be717cc0954abd857e2aee27b894d0f412ae606e87189153039406888a911e92ade14582850a2207542614ab587720f2a559c2bf0e711d0e4a284150e852ac615f8978955f285c3d74aad8a56148c0084aab942e1f72554ca170e892a9e27884e90e992a96264883d907a159a551c3a3020210fa0cec0d5033a220a550c5590802156a519c34505fd26fe244848f12cd236e06e89e314660bd231ec0dd0865155606689428a871ca42ae852512cd0c460af83110f1e0b7c08189a9097600c422084930f290d4e1a9831c86231e4c18885690f290c460af82df135212ec104875504061cec15a820d0f2213dc28c801505b61e040ea87850622236c25486810cf6204420e85eb0d36150c13b853b0aaa155c31e431182be0b7c4d484bb04061cec104820d002a0b6c3c081d50f2a15642ad84010a5a14243aa82b50f2213dc28c878511b612a4340867b102217ac34d841d0a76150c2ab83110c7a09d24d4c2fb05ba26fa25fc15902e512ee16e89a8848309941424129883a26ec4518431025212fc25d8240953f0cfc3c849d183c6075c2bb49cd867e1e524e2c2df05ba298c009498583ee0824009495d8906038c20e84510c8911e60ac84788d07101c341459b930a166a034c32f00d11486196895c875f118429043ab87560eba497c407125d112e01c844a871b11741c64397806e2732136c37f072d0016002826c85df0cb417748f78706274245bc4ef1389009645b8024918b13a447b4053859e014a275c4eb118929c62808a7094d3140453444758aa211d24d9c1031365264e07a899292531d7c49447ad8fd21eb2355c3ff0d550ce61b48371067206ac2be40bf817e04fa54ec10b008a032409e482580c205041e8882502792a6e291855893ef045c22c89f681a7088c06940838106016c092813e9533285c3b94a97942e1f6254ac2e50d3d2a4e50b87da94870b4c5214a918a4e0a3a547c1010d3d2a3606e839108692a2e27a8415147927264e4856680a707fc02948b78a0222da544c3a1099f14042674a878a3e1562542c6870d7a1b82519c1db14652a0e2fd8674947b14644dc8a7c80cb28f4032824e950319c43cc4a7f891e234253ec1eb0a32276a438c56910e10b2e1bb83790596289a50bc4ef142d237606b88dc882f105c2524a7b8062110253cc56514ef14fc2234a7590361372530c73101fe2982409c51903d6204c4ed4a7385ca048a1fdc43f087a0fec1d64a7180b20e941e6418b80e205ca062c0c5031529be35d856094db07241134a6b886203941cc45378a2214da534c059040e094a533c3f90835299620e8965834a120c4b2493585f607cc101893494c703fc52e4a618ce603b43984a5f85be0b7434e89bf14bb080c17d49618aa6258252dc7b705721d8a52cc3350acd295e3488a558ad2004a529c7b514a315a43f94a4f868a1b824edc4a913b525964b284a0949b09440e6c1cd046125564aa8562949725ac3234a4990861a2c343865b0d7a285650a8448860b0d141824a4788b2114438a4a4580c2)))) (q (q (ReplayFast.packedGroup 6 0x1ed420b83b507be1c9a16bc46908d6113c16b841781e6039c42840bb823a11ac05d8aae85af06bc16b40bb81760474234846b164a042c2278b328177047423580bb155d0f7e0718a0481770b9405d42d78ee61de42c28720835f2bec59240bb87be04741718469089e06bc16b805501750b5e34786a915de1a2205dc1af07be04741718469089e0bf409b82e1009a0cec556830b045622bc0268553031e11a4235844f024e1e6c16b841709521b8c35d86c10b92196c338841d163a26343bc87d701761cba16bca0d09fe094c057856d110a0b5a556c187155a0d6a4dcc323063e1c82457c68f0d5222bc344479b88d211ac227820703fe2b2420bc77b16021fba0d7c11d07be0b8402682e308d211ac22781af00aa1aa430f86e3076a1b0432d8694835f0f7c08e82e305c2105c0268b3508d6113c09b818f035e26e41ad8307053a09243cd8851942e187a3cdc33b0aa600a43718a210d8611ec3088315028605d220bc79b10a2000c02a8417058e07fc115824885272cd41494a7983e6080c34845ad83e6080c354411d85b20472272c83b0ca629e43ee411d823a1ee220bc05501e62cd409b8293835e024a08ecaf1165902ee19681a5076a154c19d86e30d861b0435f880f0c22196c338866106da0c542268447082e051405d8541023a16b42d0829309c929e61da8a78966b016c0da813695e3113c578810b1667228c41786bd0dc62b92598c6bb165f12a42e44af187be109c227877d0fce1bd420e8af10e660b9417182e1123a1e9c00a80f30aa60cec18f86e310622cbc36186bb090211f430885c9062a02ec47549b991f626e418548af89060694510853f115d2cbe34f87a700aa154c19d8137031e28822c2c3b5034a120c2c2869487bf0b641ef87b915fb11ac55743df87be1df42358a9887bf0f7c57e4b2d90ba2a4a57ec7f9150311ac55543df87be1d3c2358aa887bf0f7c57e885d16062a042348b2495030cb40d2885d089e2a043ed4b038e6611a43974afd889e2c0c57e844f0e66069424180e316572c9c594c66b09412c9e40382f29607113c196873315fb11ac57dca1716050f7e1ef885d164e2bb423643df87be2bf423587e70f961bd417087a70aa60cec57d4afd884e11b4458c2e115f90ac615888b0964f11a442e8b25942e1f5a591c09f03592c861b184a0963f0e041c18446963b00dc01d844c9637149c26a4b19891a05c258bc32b05620da258ac48301c6208220bc1a3082d2c4e15e896c8343064c0d0857c9623274417849e586862792587c52b0ab92c3601b803b12352ba62b7855a8f531b8c3d441e3915a243c1b481e315d12146428876b06421d4a585c36506d11e6e3cd868e961315bc2ac4b078332128239ec73d0e712c1607480f90d3d20c6370883111452c0e577872a96032bbc3984aff8e962bbc38e43bd883a1aec360880d0cb60ef257ec95100992bee37186c3101e17ec30883c106d2243c45680d101ca0d9257cc0e701e6004a57bc33b15eb1c344cb4a8195e62a043144af3857e0dc2578c77d0fe22bbe20e88ae95db15bc426496f856225ba574c0d106c92b3e0bb8033092a0ea24d5c1f304061a7a285c9ab0a1522be07189648a37001c0088ace874f0e9c457406d8a3601b413b4ae3841613523d6c1bb0366024a1cfc39f0f592b8610381f50d3d22161008884959f003c3534acd800e003c0088672866f1c7419b8736957b03cc55ac0e70d3d2ab604281be952b114422b87d680bb017454a436583320d9254ac1b5028113ee15f84fa951f03bc5474a8d8a461eb251cca8d0f751c9651c832d063e1c92546c31f0f511e6e18f879a94db123424a896694731e5c1938726944f123424a87ac941f147c26a4319863209541424405884e101425749b98456024a4d1c3e7001e00441c3448b891612443d649998ab62a8424487ac92f721943ac43a38746110a490c0110c3d24761718a948e7b0c7c39e48fb807e010418548e58ab6148c24686ac866f1234291833690f30ae422d446188c22a32439c48f127d21c648f88e50e6d20f623d84a2810f021c507481b810e24723fdc087155918be043862e8597021c16547ed810e21c23f4c087144d1f96043897a800f021c003400f810e003a3f0c08711f5004604380108fab021c49047c1810e21e2049c087012505760b7817708ee05723d9ca390e691e3606e88de8e5b10ec017843c8e27122424787ac8dd7144c42746e9805e00ac0ba4251815a02cc12845d18f2a1e3c24987228a1b1fc439984930ff10fae25083eb094912be3f987350922122c4d1440589261224247872c87830cec18f836a810f1fa41e08a170faa140c043888f0fc1021e37587b3142e1f543c687130352021c3e086e9080a107422887e50ff6159c3f686c30d821afc288880f0cb619c4330836f076e112425284a1014214c408a847d0afa24bc2e8854f095e143453684de8ff71bac3d98a170faa1e3438987e515d11fb637587b3142e1f543c6871308a206a43f685670d8219c4250847b0ab91f9619f89e08f1b0f04281846b15991dde4dc84ea8e9319e453e46eb8fda15a41e085470a062b8a358c32b0ff5184e0d582c306e1173620c8998881b1864198440b803216921eec20315a50f5e462881b09d507be08b86b0800300042e681ee87831d24043c0870fd104a603981748123) (ReplayFast.packedGroup 6 0x1d540268637057a11ec2ae852b0a46259c0ac81290d5d0af617382bd05d21a7215ec0f3094226b40c7878900ae05020e1c0530b7a070c3ca420d884219120e1c1c9066a049c1068769038611ec2a188650e52056418e82e708f209ac046840e838710740e482e9068612cc3c587850daa0af433486750cd6194c40688a30866034407288f50b5615d40e181d70d3a190c3aa835b10c90af620e83410686262c25089ad03560d8c15e89630c6629bc4068a6b164d16f63ca820d0b7a1da2106c0f505f60b7c10645bd85621d54293855d08f6107415f85670d261aec3c4880d09fa18ec21841e38aa615940f186c286b729b41058073112d059e1ad87b8812f120c071882b086616f42be84210346054c253809702cd227e111889e87bf079447f80d101ca10bc43384c486b71d3c1ef8825067e0d6c3f8484b8ce20a5a424c7f10efa20fe19680e310d20daa1efc7330e9e0f7c412883f0d86181c452483f8dc61d7a279c86f00620f3a216c5530f4d0f7e3a78825067e13ca0dfc42d098904a6079812881c3038423487b901c211a43a7805301c211a423381bf084e2c0c3c987db089e069419f82bf10961e62070c1bf089e014c07087830f6a1c9c3dc846b0f5e0f7c3b6883f09060ef42b3483f868a0b6c3cb43df8f5e1ed41da83de9057038c17a843308422742070c1bf089e014c070873b0e961c7419f8483034a1d3c57f87390f7f28842a9833d85b60132070c1bf00a60cf4070435b834a0d6c14b433d88d6113c19e87bf067e15b23dfc82b107e1efa420c1a510f920fe41f86290ce22102423c0e305e520fe0d2899706de0dac026832d05b62aca415c1a50f1e120c482435b8cea203c43e433d88d6113c39189eb0e550af60cc8ad481c306fc2278825067e1f9c3e587f10e66069420e82970cd219d440a880f12ca0cf41b780e1057a0d6a412c0530f2506fe0df8825105508360fd820c905711a43fc4825837e11a4576448580560eb20dfc1bf08d62aa40df846b00a620943c187af0f6a113c242482595ba16123dfc7bf0fad1e6e01b814d11851e0616d87688c870cac2fd82f08b0b11ac2b6ca170f1106fe3a781bf0f710fee2508b23093d06fe02981bf0ada03d417d82db137a1e9c10486e307f61d922b6c7b909e71df415887f90eca2ba451385231611138e0ac8b188997132c2ac448584460ed4279869509c61962226c523001e001c30f42b186560ac21fdc82b0c850d6e17f83010232112a12fc073159d0836106869c83930cfc19d8780837f0cfc3c941af841a07ec34f411d87f600c421f405385b2014a05dc4510fe1028640c883b09be14f42b04053839202ec0508053015f2224557405380a6072405080bb11122a62029c1c9082e097c0e480a106b602ec508811d035e21244ff84e7152e121408f812108ae2b24029856d0c3d014e25480fb03fe05040df80af014a014c01982170716210c34286790982144414741af94220ee42268a94823b097c0e480a106b602ec50881af13fe2a5c242810b023e04842c28a1714922b2430f82170239161650889ff152e1214090810b01f605040df8a491592085c029456d84520472242c13d05c603ac07d8850835f097c0e480a1017628441dc81af089b140c4838825005e21ba0d7c1af04bf072412f841780aa018417182e510a1097e05d81c90142097c20b88891529097e05d80a104be105e40f82910ad9097e05d81c90142222405d81c901420d6c20b810b05c2013437186c10cb6228c12f44178b0a0ee409e82e301e60e1c483841681431fe405087b8888b01841d08501079d0a4607b890c84bf11341da87d681431df43cd883f0e6612a405082e10f4e154c37186bb0d7e17243308445108d05863b285590a462662050c32d034a12a437a87cb0fce0b843d3855306761b8c51086c30d761b04242847f101e17ec30885c90ce20db418a889d084a12940a281610522028442782f70b3a097c0f68574916303ec34f483f8f362bb43f884a9083a0b844b087a68f3707241ad80bb15260ee43fa80610a020f3c1d289ce86b7022404588fb05c20d6a2c2c11f01ce04f20e4c2d903910a5e2288840839316140e482970b9f15b440f41c9839202ec2c282970a96139c3b6873f155e13f43db81e509520b843cb85530ac21b0c35d85fb0cf2276c2628511071610fc41980c90e4a0bda14bc58503921ed417087970aa602ec2a58aaf09fa1edc113c4a9083a25a20e4c5850f36207c2b685850f3620fc39c86cb0e82212427382fd155213f43a684a905c2013439e855306761b8436186bb0d7e184433c85c90cc20c4c53e842510860a5c0e482270b9e17742ba826303da22aa41ec5110a5e20f42ae483f8b0a1e6c4588ab305c201341b8855306761b0c422880f0a2220cc39089b9107d22be50b872a90e7193c360479b8b0a02ec3cd874b0a962aa420e84fd0e9a12a4170896100991e6e2c280bb0a960b84026855312a21de41b88a99083a1aec27e8b2f0ef51dae24488728cbf060422441a1901e17ec0d043718dc61daa0f1c33b03c5068619681a1055728ac58841a1855606841b58b1306e116163dc82e10e9e0b642c2460d8e4a0bca2c2c7a712a21df20f1c31f101e17ec30881e306d50b5e32f860c823b07c412482c7059e024a05dc2d9023a11a4235844f01760b8c16b876d0f5e)) (q (ReplayFast.packedGroup 6 0x46c03a8afa82370cfc19186210d6101d619f814d0236042c158841d0f3611ac56382e705d20c8c334813900ea0df430f8673082a0e3411a879908fa06ac1b1413989fe149c10082790756135a03ac0f300e900ce3f880330f7104a628f84d0806702e4153877d02ce0cfc12f80b90fce1f2c37a82b70e66114420e814d0232046c08581d90eca0a4c3fa839505ae17c431086470cd204e423d848108fa00cc09487a6827310cc21884a101920e440c787db00c204e216bc32302cd076637a87cb0fce0cfc0ec41298aa6219c16b858280670a4c09482e705d21a7c02a81ff01e601cc0198b0f07510e560728395110e14f22c1c553063e0f0458588ac8a8703941ca853d105210da106c0d1041914f607289e288db0b7416f86a90b5a2b4a12fc25f073f02e41b6c2a70ef90d962a98a20854f0b7458282fb05be26aa12fc2a70fe101d60ff805500e600cc001807504bd0a9e15387b8867303444db42a7854e059c175844f01720cfc236879b0fce1f2c15b841d029a046408d873305261fd409487a70aa60c7c4b086e3056612b436181ed0aee203c308833906ca0f02094c06105ce0ba434f81ff00e6225c513812902b203cc1cf803285670acc45642b7834a2122149c56f10d501d614983a9058e01d2153c7f102ce1d943dc844f067e1e6c3f387cb029a046c08c81d986460cac2f8862105e60bc41b480e503b20adc153857886470cfc4ba41678172014c3c1882502ce1da416d8a5f009a072419182b90eaa07f456984ba86470c8c2a981a50c560db229bc1b500ba039c04144f98a320ae42c187c882cf014c3c7878302ce1c8c257c45115dd059e02980b9104a161450887910f1e1e0c0b382410d3a0b9c02681c9051b154c2b2841d1661090602a80f3024b28c4092813c838707fc0f8869c82cf014c05c878305d2039c02681c90aa6159422888310d82042c338813d027601840c787990f11038616382408173059c05c873f01c2070c146876c823b047417d428d80a61e0c16d8797068a03f421f828d0f6e159c155c8370121070e05c80530f06059c0e183450f2e0aac07580fb07bf0b9c34843d391fe0e9e10d85f0855702e439f80530f0603840b3843f07160aac3db81e509da12a426282bd843619da155c43f051b0e84557423588ae26b210dc4ed1032227a05cc2ab0ea202e415583df00a61e5419f877f05b6088c15e804c81730aac0298795067e014c15580b90f2a23cc4ca873481730aac02989cd02ce0aac1ef80e100a61e54479815f162e1be43f5828d009a28e43d48553057a1b3c1e0836913ca1b0c10d8235035617ec303861105f2168403f89df06260c5405c85bf0bc6053c1e98262851b14dc17380f702be109c37d843d087e12bc1c5826905d20e1c1d38aa300e600c43fb87dd051a079427c8511154914de58b87668557014c155873b067e059c1ef80e10a6e1ce416d804d15ea0a4438e45378e760cfc148871d07f725dc4ca42ab87be059c070805305560fec02681c9052214dc57a872101fa0b7417d82df04121a2229bc6e315ea1b0c38f880f12610fee16d8add0ed10aae56e816701c2014c1fd82910e4606941968af30c46189c31486630ce20afc403832d034a1e2c3c286d5055625b420c84a30a4311ec29b855c87f72ac40d282910e450f7e3fc874f104a059c5768733034a1bd43e5833f10fa188431488150ce22ba441d847b0e26159425185090aa20c0417f811b043e24ba112caed0e65059e0b387bb02ce1ed411280530f060d143cb82db0eda1cfc1a5834d024e114436e87ab0f62088c27880a10be219a433b869707f6262c23d847d07be1edc2ae88650a22267c29a451d874a135a1fdc6690c8e17c424f83fb083220ac2be422580a6059c0e1c73f15b61e0a0a6c14d0601059e0b3805303861cec3a5833f044a069441f87390e960cfc51f83c5890606943df4225838608943a8432192c6158a112c16703861c74029873b067e0384112873901ea0b6c17d82df009a0b742a986670aca082401186c30e6e050440783210572063c1b642258386089438e436389ea0f1437589c8844b070c3a580530e760cfc36587410e8e159c36186bb0d82203c30386790cb619c4565822506c606640d5841d08a21a544c584db12c6172224ec0d112850d8e358873705d60dac1b7873d107a0b9c174866701e609e4039874d154e12a427589db09821d140ea838b00ae00ca0e1c1c306c60cfc479884086c7070c029878f00a60d8c3b4840f08eb0b6c0e4440f8ace212c3604363857e14821adc0f9129d0af62a9892b1465070e56e81c28563102428e869484f32194246849500e6082c44b80068387059c029878f0e4611440e141e389ee0afc40781e306de12741e241bf8cf2201c2b2853d037e0bd20f1c2bf101e176c1b78ad71229070e070805303861e440f1879503921e0427b82bf06820d0c3c587850daa079413c847b090211f42ae85110a6a1a8c34c86a10bb619e4338891511562baa13cc1e5039213dc15f833505d20d041a187850daa0ac433486750cd619bc2fd85db0c86203433c866305ea24543aa88ab019210ac02282e708621a741c58073006609e418e814308ea24bc29c427984d209e4536855c85630af40e441e38f2a078c3b480f505f60b6c25d804d041224b20f1c6d70f161e1436a82b103c6) (q (ReplayFast.packedGroup 6 0xe5a0dfc4810826129a072c32b01ca1cdc0d4845f01ba02e408681d50ace1b0c35f880f0b1619841b78131046a0a94022821704a6210c27f8a5a821b037415340e58352117c06e82bf12a6188c3128627100e20342d9866302620bd411d845f104211ec086855c8057097c01980e50055046e50b870e81cb0cfc382833b056d00ae019802b0e0e039435b890e81cb1b14385871101ca03440e686c30dc1013e24a848d0a3500ae027803300561bf451d8869132900ae019802b04be09bc027816703321c5c0f181d90aba0c8c08d85110a4603240c7816b0a360dac3118807037e0be20f1c6ff0b96078c470402b80661c04015870711161ac2015c033009e097c01584af0df900ae38086b10c46201c179870101920ac40ea81dd03d61bfc38b84ff05ce00ac24a848d0252146a015c55d0e52149428d815905d205d4353802b09a50ac635881e38c46201c178404f84be00cc18f804d009e0cfc1708704809f097c019832d0dfa0cac380831f009a06640b38717009e0bb42e581d90aba0c8c08d85110a4605ac28d81bf948e11c40c781ed03b6075438086c50e161c440df848103c60a9416182af050a09542b386bb0d8219c410c817903821e64054870f0a06094a10cc963109e12ac2d441e3831e0dbc31086230c4e20ec40686630b8210d425e8534837f06fc1db836f0586078c35d86c1101a19c424e8b070af1078e23885c10866192c33682b0837f1884311883b101a06ae2e0843283331254587404f809e0d8a08dc2e70aba14ac291851b02b205cc039811a81731aec2b3404f80660cb437e832b0e02097c18f804d02ce1c5c36287110192039419181d90dfe013c05c845d03c61b0c2b3404f80660cb437e832b0e020c7c02681670e2e032419181d90dfe13dc15f804f06de1884311883b037d059e173827902370ba435340b986ce06ac0cc818f065a1bf4195870105ce032407280d10646138c23d849503b2146c17486ff0a121a9c13c80730e2e05bc0a1863709ee1b1438587110172059c2a8811b083e169c3604167909e0f542b3857f0d8608642ed8a0a817302e420985170a76059c34d404f80660c7c02682d70e0a013c1b1c2f512ea17c2027c32b0e020cb437e870b0e220324191847b03b2013c37f43238aba14ac291851b01670564271817500e209ec0e081870639013e06880e5057e013c05984190cea129a16bc31f056f0b8402642b1960e1a0c25342a7900e0bd2027c2bf06de188431186250c5220ec40685d70ce2046c25388e70826158c29f854f0862171c32085910c62013c48a839884bf097c3fc41d7803203740f280490096075c2cd425f84be0a4623d8ae884bf00cc38c87f108be06a4035825181ba26ea11ac13114460dba0e2c1c5120107661738495091a0ba428d86a70a4609a4491419387060dfc3e188cf0e1504fe22f89f8827b00dc376878d0d89046e2a88b210ac902e61c983e90e2a06a425340b3901e181c1b782ff033206ac22540558326046a029c51f0cad00ce02a80330172014c09e83b901662aba09ec0550f7104762918269112e0a1c167807680ab00cc05c811d00aa173c1534055806602e4029813f077201540598a9880ab00cc09f80b9023a014c0ec8055077211a4059833f0fba115c09e814d09ca1cd4085862101ee22cc09d4055867e0ee423487b314720154085814d08ae02cc3ee41d9823a076209fc7f9023b00cc05c8053027e08d423483b901662a6407e8a11023908d61cf813f806602e4029813f077202cc2b6833f044a0fec457422588d20a42059c46900c2140c48383d1073602ca09fc033104a0cfc1fd8224827b0cfc1fd411b8b3a28b4178407588f608d2019c07500661fca03ac0330f76114401980b9027e00cc0ec833f00ea069441f4075806601d405c8a8103b20cfc39a811b009a0534085805585ce2be409e805504830ba400941d980a61e520b3c67b0c96131c218413f8efe0b741ee813985be004a03ac7f9006702e403a846d00ea059c3da833f0ef20fec05c8033027e01d402981390e5d04fe0b380750f6a0cfc05c846d0ef20fec03a80b90066059c0ec87b5067e1cbc1dc814d142e042c3eb80610a06241c09f83d083b311ac59241cd901e17ec3088582836b192c336823480eb06d403a80b90066014c1dc8aaf00c2140c48383d107ee02ce20d80850166073412841b580ea2bf4019413f87ee106c0da813e82370cfc3cd811a80eb114403a4139889e2a541dc824080eb059c19f8033017201d416e82df07ba04e41e2868882730b7c16e83dd071203d409c82fb08d60184281820510dd04e616f82dd01ea298c17d861f03aa07f4102862d09f219ca03ac167067e103c0b3833f017200cc03a81390e420ee454c856700c2140c48386c107a2196c1fb841b114606d42294139817200cc0b3833f0f36097c0ec813884bf0ee419f814d15f6042c0308503120e04fc1e880b107ee106a0ecc0b900660ee40b3805303b209060308503120e0f441fb853708350766508833f04be17fc302880d0ce2053408582e705d20764120425f94220cfc4ef810b05ce0ba412f82418482187a12fc9750c8e19a40ecc1d9019203cc46b867283b304ec0c7879880eb11ac54c833f0f3601d409cc04d023710740a686e30562258408c86c3070a203c2fd8611121e03942c1407588d6) (ReplayFast.packedGroup 6 0x54409f8721052e19a4335883b101a17044ad413f8c6e00ac0a88193027e11f4240847b02be06a422f87750ede1b4416b877b061e01341b886c3101e0dbc41884a5022a14c414f430f88be1dd43b7830d12ee06a44d0836f0ace0ae435d83330cf2185c2bd84a50a6222aa16bc1a910ca1d4c15bc2b912f10a7e1b783b70ace0b0c42786bb0cf222aa09fc637027d0a660d489a106de0edc15c8a24851f188441d837084e7035c53242698476097e0d48ab084770cfc19d82b70ed1071627b81d6832700ac3be4151806600ac38181c50326120c37e81c102a21bfa0e0c1c11269075e28c8ac082a300cc01581510e05071619f8948832700cc523819283830b744c941938326032420e838f0c9610ca0c9c02b00661c0c0a889350dfd062657a86fc82a30b6409ecadd0e09014e0198718805700ac02987ba825324e417a40e58536137a029c273038a00cc01587b50e12117c06e823b00a603943938725033e120c59540e58f2e0d1c1a480e50e7e154c38487b508be1b743d587b102521edc09e847b090211f42ae851114de201c0a8830f114105460f681db0aa6203416b857710ce064a09ec1eb03da076c1a483470aa6117c06e86dd0f561ec44dd86470c9a20343318b29034e16742f6857508421a9425a84b70a6904a609488a10be220ec14f40e58f6a1c2422f80dd0dba1ec407287270e4a18340cf89130bf2193c0eb40e583ca1edc0ea81dd0eb2149c27887090f6a117c06e828f08f609a4507838b09a210dc27e864d0f5e18e443a40538e121ed422f86dd0f561ec418680530e4e067c24180e5027a1edc0ed81ed03d62ca4403845f01ba20342cb8433086e155446d853f0a820e4c2bb85df0c8216a414c8260827b1cfc241819f08be03745948b2709fe0cbc442875881cb1c9c0ea87b503ca07743ad87b70eb21ebc293898880a70c3438487b508be037436e87ab0f62057c174813d0e7e014c17387b704be1a440ed81ed03d615743ac85230a560b84039893f0f0611c4072834d0696063c23c8189038202542ce89010b7615d409581510842167c2d8413d8dbe07940ee828f0f6e1d6413482e702790bb6295893e853f0fc43cb427380561ed4019870901ba09cc4c1879684e700cc38480dd05c20bd449c87828253014c3cb83250eb20804432812904d1014e27f82e905ce1a44029820704d209cc2ae42518a4a15720e2c0330056071438487b504760944176847b051e0a7c3cb83238d6e228214fc73f05da120c393847b03aa0374173855d0a2209cc3db81eb0eb20664291893f06820a7c19143418aca0ce615886c2864707ac3ac81ed03b6120c393845f01ba1b743d587b10a7e153c17988cf08c2255c2fb84bd0b2a15fc33180b70d2201cc072818f1226242402842ed81ba26ec32882b18bf62282128c23b005600cc0e287b50e12094423d828f0e7e0ac43cb8553064a1d6443287b70aca1aec406855303da159435d847d0902117c36e87ab0f620b5c433898685af26bc25c833885630944241872708fa120423d81d50dba1eac3d8830d0aba0b9c13987b703b607b40f583310c2a185c2bb857b0842153c2558954851f07940ee897b0f6d094601982510e1109e62b180510a9e15cc2c7427389fe147c292893f02b20ba434886e909a5097e0ea826902521edc0f58759112e0ba40398690825313fc094425184be0942134c495091a24fa12fc9750c8d08ee01587b8838b00ac01987090f6a03741b1412f813a04ba015c1c500561fca0e2c02b04be00cc11d804d14720cec0e2871a847708ec19f802b05c21e52129c0a10ba508ee019802b0e360b8411ac9e10f290736170878e805700ac12f81cd005600cc38a81a904be08d4026888b078108d601580330e2a0b843c78219948e053608b814c83c70564271817500e207020e6c33f06760adc3c741c38a4609a4143413d84f20f8a072c48d097d00ae072833f04be00ac0d488ed009a04f42578234832716a4320413d827a03941a08343067e097c01581a911da013422f80dd05d2064c31185b10cd61a6422d861310f204c44c682a5057e073417382e10d3a1cec00a827900e6070c2d28a9f051e105427a85110a65064e09e89dd005504f6072836106560cb419f825f005606a4476804d08be037401981930caa16c43358699027a04c410c81e3046b0b84391421987021a520f1c2e908be06a410c898d13220d041a1833f039a0b9c170869d002a09e40f18a9e8433106429084a683c716040ec853504e62b7a0ecc4f509ee16920c9c0e506560cb419f825f0056064c0ec87228327039419f825f005606a4476804d03260b8436a419384be00ac0d488ed009a0394174803308be20340c9833f01ba078c04a81cd05ce0664170869d00e60a9c0ea889714da259c0ac81730382062423c41e3835223b402682e908be03744068597067e078c17382a705c21a7400a8279153e076c3c5880d06820d0c22f896d0b3a17744d282610aee0864240855483c706a4476804d039b0b843aa40e5805603940e2c0dd0db104361618419131d039612f802b0352039422f80dd0066078c2b386c30d761b04407858b0c0e203433883b706de237c0988193131a026c0868019039a071417f41cd8352117c06e81310032263446f825108f621940e6879083c7097c01581d9835223b415b41cd83b6))))) (q (q (q (ReplayFast.packedGroup 6 0xe6c4d140ad829e1dfc3a88053024e009416b80ad0fee079415987a705c205420cec45905de06740d082390d1a137a056c46509fa0ee4031c3a1079e0f240568063004622020a8c7510f9a1e520a7c2d9029d00960128a92829b0cfc0a64025804a0bfc02981cb0f4e054418f82be82a311643b981a902a20dc20e5c2e10c0215b2012c32d06020bfc029812703960094102821705b60c3c3d382d90ada28cc40a862111aa22ba0e5c2ff00a60b6c3d381cb05b224f43c441cb8aa6072c54b4301942e0c02196c2ff00a6097c55443218a3e1ab2187c42703810c0600087d685ff0cec19f87a705c215b215cc2b903d6067216bc00106be00ac3bc42c3820a03c434f42bf8e1a268215bc4ef09e21d12157c0010e9508b6116843c85230b7c4c2876685130414009422d88761cb4077838683830bec16e89b281d7075c1d683fd0511033e07588b080a7033c02941a5845a0c2a0b3c0fb074500c60188386827b00043f840cf86be00cc0e080cf0dfe0a44444811a819f1c0c38d813d019e069418f832b065a1c1c38081670df9069642b82e10e0d033e38b82330b96000438a87110e161b1425484ed055e124c37e81a10d021a3435187a1098a0fbc19681a5057e210c44184fb043a033c06f826c855f1c5c11985cb053f0afc4888260852300041488714838307041af803283830b6409e86ff03820b6c37e8af70e0d0a66081890c852f285c38b84fd0e1d0a46232811a807700ec01c84e083fb1df43a781fd0ec90a3e03782fa82f705ec180421f902a087c17f417f902a05fc180411d912e009c08e42798e9e0db438c4055865a0152059c2b5016509d62288b1484e307e458d426988ae0ef2130c4e91581095e277877684a30d2c49b423b88d6222208ec3db023908d61c2886683fb0cac4b7419d865a06720f1c4e914790786200833683b3119c4cd41d787fe1212032c2d90975009627f8205004a019202ac80f0bf60da41b582c3055e01520e5c563106e23120e4c525125106fe0078007124106ae3ae87fb0899064e2958966831310742048958821f1cd4076810e82d70dfc1c284c0829f1d4456e879481b7016c0a040cd956a1cca060c20903ee1a7a059c4ed016502e61c0838509b902ce0f081d680df26ac3a7400186be109c01580c10efa0d7c019842700560304381806f047600044bb816a800303041af8427005600cc3bf8703029e01bc11d845f0eea1d4c00080b3009a154c05c847b08fa1204432877b051e154c0d487750ede1b441b783b70586158c36186bf0b16198c09581310032045442785a503b2144c56240b988be06a412b818881670004060835f084e00ac3a9806f00661c0c3bf823b029e06fc22f81a90eea1dbc368830d016611ec23e84810aba2194288877b0172188431186250c4e20ec40685b30cc61704098843500320e4425e88a704f102e60d489a1076e0ccc0c986170ac617842bd86bb095616a40e382608167117c0d4825703560b5c14c400181820d7c213802b0ea601bc01987030efe08ec0a7876f0da2032406680db016601342a9827508f610a4432877b000226c405c40b381820d7c213802b00de00cc381877f0476053c0df87210332072423d855d0a4602cc4a041c986be109c01580c10efe01bc01987030476053c0df87210332117c0d481d505ae207418687210e0606a43ba86d10efe0d7c1b78299054a05e40e18941091a078a0dfc45f03521dd406b8483052e095c33581bf0311053e060835f084e00ac01982690e05030603781d505f6053c060873305ba1f420b5c1a9134209c41b7414f8392117c0d4814f0192120c12b806f0182072c3f3816b0311072e037814f018207241af81d50ff20bec06482910356242a0e4c0c100a505ae481864902d506262c6816b8352117c16b81ab076e22e42b386c30b16102c098415190a61e62060c2db02a20b6402680c100de075417d82df0192252c4d4410f821e1cd20a8c2db009a053c03781d506be00cc17d82dd132606220a7c33b0ebd04fe3e8873280a70d7c029406f86be109c03780330e3600ac3bf82db05b2072411a410f81fe004a086c49504a1030624180d7067606ac46a406f80de054409f80c1021a06a415b40c180de04fc060810d86760cf2060c151018206a422f810c818300cc0a8813f00de0a7c23e848308f6072c19e8553061e18ac2a981a908be0dbc1db82a5057e0b6406082dd14be158c361858b0c0e04c45198045042e092401681fc8183154c18680c10d961cec38e87370e8e05ac4b88113021e03b407f85630b42199c36185bf03ee18440a78318861f154c16c82730c5606a41b782bf127a1cea0e5c151027e01bc14f81a912f2032413982d90852036c19e8553055e0afc3a3873b0e82158c36186bb0c0e172444a82ff0396240216bc2c3083223a41b7429f85b6013413ac1a908be0d92139c2dd05f6080c0fec1fd1381095e5838a210cd606fe406890283571884311883b101a117c0d5406f80de0cec3af813e80df054422f806f04e61cca037c1510ade1f9c3e586f5053e1d9415c815f03520dbc50e845f035218a433881bf1322188c40685e50c4220ec15c8b07094e106419085630a7e153c2aa855908660f5428880db0b3215fc037825704e90a7e2ad8a9b144d064e2a9854f0aa20ccc30c83d4827f064c015823b0056) (ReplayFast.packedGroup 6 0x29c17a829f0bf1029e0ea81e5112e1cfc05386ab023a10fa151c2a304610b1e16782c7007904ce180822b026621da18fc5011191036e0dd80da81fb0ee418f403185be03f423482fb05ba00c421f43438a0623ba1a0c51f1511002e35c800a867f0c9c17842b3856a0aca19dc6ef0cee29f2181c32705ed07be1a281ee841f083c0e742958e921a1204dc2230606200c0c088c115a20a5404d859285a3000c17f81b3012502d616980b48007000c16842ef80060bba018c00300610bfe00182fe845b000c116430180061eb2043c003010d0b2e001881a84d3000c317425f80060b2a127c0030fd9066600187e8828f000c4e740d380061f92049c0030fc1022e00183868113000c1f0408180060f8a021c0030d5d010600187d4807f000c3e0403d8006024a005c329028d00261978ad88007002c0018009007e1bdc01e850310a100f60058003001200fc19f8041007a1bdc12782690102106c0218a170c3e0f441e684650762133450f8012807f002c004800300021a4437b8a550006002c00486670332088c04486f7142e187c021803d007e034c347885b0115034e001800b0012199c0cc822301121bdc50b861f08ca034c18084e709fa19cc04881e504bd034e0cc800300160024333822301121bdc50b861f0086022e3538063022e1164524867281130224005800300121bdc0008a568113002c001800901121a9c42886f704d2000c2358863067613f41d840898016000c00480d30c3e1bdc4f6800b00060024040808b0112217c33386730332045c22f833c867709a40408043007a106c1e540d38016002400180d30ccd09a613483f907fa1bdc0cc8043007a0cec50b86e707960f34227850309fa1b343798117067b088c524433b8d8e0d0413483f907fa1bdc021803d08d60f2a134c00b00060024134833681a7034c0cc42698dee287c37d412f834e04ba06cc0d913c5066619d833f067a1b4c37d800b000600241348325064e18b434483430332156c54d848d07cd0d0e2b486f684d31bdc37d8269067e15a42a484650683285c37342698dae0cfc19d800b0012000c35485530df60d0436386f7007e010418583350ad2152423586e70aca287413443418dae00fc020833d0da60cec005800900061aa4185833506450cfe005800900060cda19ec00300c90cee36b808b011202041708918866f0004348433390c200ca196c1f510fd0c7e2338444861f086429a42d186f60de416887c0846f08dc2ad430188d215320efc2b503bd087e1a5821e8323044c0c8812a8537080c41c42058c96081211bc569006504b607b8176813312441cd8a4080ab140428e4019822e03743238651102a194c2fd858b11fa0c0c48d82f5025a04ac02a829b046e006404c83b50b4909de0ee82b505ee179c13b42ff86f60ddc0dd87c0828f154c18a889d028a051c3c342ef82b205d403986ae85db0ad42ec42d785261d6215fc6531076285215cc1070055003600684fd155d003655783a10c7e220428f800d0ed6110a159c1dd04790abe06a89f684bf097c34642938a460bb212fc5fb0c0e176c17a8303153a08fa10ac4a909da29d43d042058cda05420fbc93d0f05073e0f5832505e103c617382e902021a42061c4fd11c500b606b89f6801b03c43b681d5039e07dc00682010f722abc3db80c908ca0be42fd84a909d221ec10287ba801b073c016800d03ea030a083c465155d00363ac825f01e200b410a800d020d097e0fb81cf01e21db401680c903aa03bc34881f50f6e084e17b820f8bee204453e41f7839e03c43b6802d03ee1d64192832f0f2e1c9c07783de83ef00b40f880c381861a420e7c0f10eda00b436f81f70f76083c0e784930912123c393893f065e1d6406189ee841f1eec0fb81d5019203c43b6802d05f217ec10281cf90ca073c10742058926081439341fb822e097a0fbc0f1005a073c10941078066041a0e2c3d9142503c60ea8293005a03c434881fb03ee1d6439f899f038a1eda14fc67102a10a4e0788a7884bf205411cc223060508662b08567052a258a102c0330e12067c33a819c830b00043b285690eb1048e0c2812283fb0664472855883d314ac54641cb8be60bca0d5c0c91411014e240847d085e014a0d4c175014a05c20d0c47b0c8905863ae852b0355053620f8432815b120c0b4405582fa2b0a029c235098900960f482f88003000401280550f2500960a6800106be058401282930ec900960008053004a053405681610352109c13782d90efa0684244850d146e035454481fc834300041af8ae90299058600081610e660534056835f15d9058600087f505b21df40a680ad0002014c1af856f057205820cec47b02a31164250414d80021fe209ec3a10a0222040fa8a8f088102b6000813c80ab0cfc300805280030094000846511120152000c0ad0002014c093878f067e0862056c02500aa27fc16c82d680ab0094056815100a6049c0d08055029a109c1dc806303960cfc54f87690f161b543c281e509da12a40ce85d1053d015601280ad02a2014c0d08465024e0ee40318ae703961d1c36587410d9a1ce43a685670d86203c02a89a10e3a1cf424982e70459072e12f80528343014c16c81a1029b1cec22c814c8343014c16c81a908ea2ac2031c46509fa018a0a8c053055e0b5c16c80010f9a1e3a0a7c72d0876)) (q (ReplayFast.packedGroup 6 0x25411580af03321ccc06a818f002a025410b874f028e051438c87cb142e11643ed8a690fea13a442180a10d0e16bc33486bd02621ff41f58561013a01442a78364800b2b943be871901ba08a411582170dea154c22f8a170fb6001434f80b7083a158436186bb0bf620342e482f50b2e0fb42fa801f803e0bca002c30d01ba29a43fa83a310861d9434680050bf61ccc19388a0812b1d3c0a380af028a0b6404a87f10efa0b3c05180410e321fe419a83510f4e0a343fa814302461d920a1c201070a2a42091c77d064a0c8a051c7190616042c22a841d06ea063c4af409585b21d3c0578147028a1c6401282e50616048c1ba40258efa0d443d3855300820cd43fc842712e61b0c35d85fb0c2219e4012876501460c9c399850d037201c40bb8095151e050c0f8831881470c540a180950f8a1cca04ac4930372062a012c3510f4e154c0208095066a109c37a87cb064a29f418a87f502860094399850d037205cc0d480a3065a2a3a012c32501aa00940054147815e1d3c50b87db059a1d9415282d90efa25343fa831f123900be0178140828b1d3c02d80ae826b05240a2836682670d642b8405b942e04cc0b2805b028e1f5c40f80fb8ad21f7202dc0fb048e016c09a854a828f04cc0b28a17028e1f6413387dc828f04cc0b28a17083a0b643b980fb095206cc0a3861f03e20b843ae833b0f39051e254841d0266059450b82d90ee6047c17081470f3a039c377872b0c8e09d20d9c13302ca285c16c877301f607fc3ae8a7d036619fc127864f04ea1caa0d9c1331556059607d80610a0627fc061846b077213ca099c13302ca0b8c55e41658266285c3ed8061028e04841658309011d04ce11980fb026601bc3be8ae10fea12a40ea873305c21e9c0b287f1083a038c18186ef0be1059650b87db01f604cc57087f5046601bc3be81d90d3e07c41078764828f21dc18081368267285c3ed806101f6075416c8165023e1df43f88877060204dc06480e70e6609d432885fb06062b9202dc0fb0486016c020830a81f7105c07d824902660c1c1ba40fb859606cc20b8121026e09a4122814701f600bc269839e87470c94409439f85b209a4122839f0efe23bc3be439f84d2091410b82cd073e1fd447787f6873f0b8442184a90d0a19e453e87570ec2154c4c3414784d2091410b82cd05c60b9416c81470d1e18b42698673052b0a5442141538b76054a1cdc40d06c1056e0ad831c8233109408c84488733027c0d684a0863f081c18f409f813e12821cbc06108ce050204fc09f093d0c46188872286cb0d942c740a58a8a029a001c003059a0b8448b803f014a02a44f8438f8a0222020fec3d107ee0f3a0fdc23d03f6174a0c4c7f103fa06242a341fd85b61e8c3f7838f0e9613dc0fe8761056a14642a982d90f1e0d144be438f871e0b6c3d1438f80021ed43f887ef09d207f43b08519071e0a941bb8335072210541cac5470a061f5a1c8c533106a1b821c7c55303fa1d844b584e90a321a5c29a42a1830e0a820fec7f3071e1c540fe872f033e1fc42ad847b05b61e8c16c878f0a92113c2a9834514410e3e16e835b05be1aa21c6c0010f690e2624383650cc908be18582e3045d0a86150803c870f017c1264385814609220c9c52303250cce2bb8332870700cc38440af80021ee2005c0af0015026e057809a803302bc00c4219815e0862029c0af00a50e06057880a86ff02bc4b14235815e08d21b8c0af0c3506b605781ac812f02bc04b436f815e236a1b6c0af0a150dae05788f686d302bc4ce4069815e01a21b3c0af109d0976057825c806b02bc01a4365815e15ca1b1c0af0b8d0d8605783d480ff02bc03f4333815e15f2187c0af12650bce05788ea85df02bc48042cf95721fc215cc5f90c9e09d2149c32712b900ae2b4802a84cf15a450641f78be220ec527418989fa2c9208ec0ed01fe000416e869081e300043ac40af8fd604743ba80af05b603c2057c18903ee1f8c25480af0d0e1b6a0fbc1f70fce13f414941f783120ae4388845903ee19a43f3840700021ec4133849e85731f9c0008a170f6221843e9418985721f7c228811d0eea0b6c3cf855303110ae63f384ef09e21f4c4ff874683ef10240fb4215934e0c3a005c329001505ee0be817a827b119409e412d836e04b205ac1bb0169059e2338166814f23bc05341c3874e208a08ec11d0fa6115c0e1411d8fce1fac20482b9053e1d1c08e833309fa1f8c416821485731c4422c81c2853f140c1994293942e1f4a133c47b124d08b62b488f083ef194c40c84470a8202ba0e1c7e70fd6070c0fb86690ca611ec204840714ee21520fbc407093e11ec3f387eb0387249c053411d8ad2029a078c5530f3d02be20484dc814f00043dd80f10f7200cc01580a70f4e047424982b9015e032421e411d8e4e1c2406a80af92fe0bca053c7b900560ba41738691020e02bc39687590ed6148c05340af8f7200ac00687b7016602bc39f40a7805620cc05340f18f7200ac0788325065e1e9c393849305720b9c11640f18f7200ac01987090eb2047424980f10f4e0ae411682e303ed03c624980f10aba0bbc149411d8eb200ac3dc8725014e0a4c24482b90e5a010a053c02b0aba123c244876b04ce029c0e1828b00520ba41ef40a78f7200ac01982b9001a1edc2ae876b08f61c24393819f01aa) (q (ReplayFast.packedGroup 6 0x67c0a889c713ed09c616e82df05120bea137c71b13aa043a0a3c2df0d21012e0a3804a838b09bc0e2405d84de0172135ca910095064e0c9804a8007000c025426985a2012a133c35b00950996163804a84c72a6c02540e181c2012a0f4c1e9009503ae075804a81830304025425f84e2012a127c8850095091e55b804a848b245c02541d184de0742121c6b30095024e049804a847f100c02542398c6a012a114c88d00950896436804a80e301c4025421b84f6012a10ac2810095084613e804a841f0b24025420b8506012a104c27f00950806291804a83ff09bc296407380e6012a0fec2cd009507e6137821083e309bc16a41d984de09aa0e7c28b00950736294804a839314ac02541c7850e012a0e0c527009506ee0ff804a8367082402541af8416012a0d5c86b009506a65428842834f0994025419d8492092c030850481370a140254017844602440f2868d0bf6181c2ed88ff002e026a0ccc5110a4e14d415a804a8317062c38782db0331062e2a384fd03161c5a0ccc11b0e0a1c1c1a2854709ce156428884150721062e08d87050ab214440cc86ff05b61c1c1a2818a8333046c38285590a2206640ea82bd13b5066638a841d1432113c08d8705143a0bec06484330436191a0cbc55b1542125a0c5c54709d20e4428184150e1d06161558a4e83071984048411b8e32046c0b3c56902cd046e38c8547052e1c642a48547023612cc28384650e2a1074170870702ff154c096411b8e32000438485690a8e140c08d416980820dda0b3c0010e11056e432804a80ff0c9c03f83670bc611fc0a4855702d2170c2e2860910120c5c17c81c704c5051e2808201148904be27884190826194c41d80a10ace1584110853f0cbe0dfa088c35502b502fe00087b6809f013c37e407583f2012a017c2dd05be2c140d782fa803f0ee400f87950f9e1be450b87dd005e01d438d808313fe1fca041c60106960d3408b8451116a0afc41785af0cd21af44c5812f06fe158203ac50308d6241c030839d07a2106c0dd8083017e036a017c7dd0a061fdc0a387f300ea11ac030802f07a207f420d4075803e1e5438d8075027901ae241806b04e9007e02d871b0df20b8402684590aa6285c2b087dd0d861aec3608503111e17ec32d86710fe6228c4c5841d0222007c16c80b0803f203406e88cf0b920bd42cb801e82cb2a2c3ee40758f9e1be417087950d92053c03a89c50e69053e06e841d08be180408b88b5003224e41a6895f0cb220bc17a843507da0dbc0d386630d7a12f410a414793fe1f720a2c2010095050e16f8336827b24f402640e5907620642548567057e15844fe80e50302154c1b0861d069d04c6058877c82470d1444e405189620142069cae3009502de069804a816302dc0584075816200043b688b50efe194c493866900e902c63b980b10ef613f400088590a8d02c609885530f4e02c41708768816300043bf813110b202c43b984650ef228742a78551083a048c381844f0ede1b4408b88b50cba1954329858b101a19a4218839306c618040978368826302c43b98465044e1de2096c4a912d1048e3b9846b016102de1dd8a98816302dc000876c805f0f4443783cf016200ba086c1170471040e29a8563054a0cd41bb40b794321dfa057c7330e6a02bc1dd88ae815f15a44ec872a810f10c4210841f070101e616f808080df07d41c7405d810e285c0258079016e017438c87db00de1e9c192855311361fd41d080af0192158449e86c30f2617ec56c800480df1f6c037874f056a25343fa83a1015e0b9c547406f8fb61bd43e5849305c21e4c03787f5074204f421d40b7810e285c02580b70f5e119400687b701e302cc444873e813311940a7406f929a29f40f182bb0cee1a04209883b00de086203cc087142e01e404384930efa07044de810314f501e603c8465016e1eba03cc29914321db202ec087044a021c07b8493142e1ee43ed812d10ba02640b3805d00f1021e025810d01e21fbc0c4877914fa1a042fd81cf0f46021c3a58771039904363da85690fe1021e3f887b514a6062404387790f460c9444d87ef01e3156c0868559091a0c8205bc569109902be2498440814724f43c9409d800a1e4a037c197069a01ba023c047061d01be089817f0305007647f81ab1451005e00b801d047d012e025876680a3087426f404b81e201bc3b2809d00961d8c0288753015e1c7c051873705ba09cc05b876102460d0c3ae412391ba1934408882d09d502de16f81050c5902be0288753015e028c39b40af85ba298c4e040a3813a028c3aa811708b2012c19e87628147014416c875280a3012c3b1806f0eca027405187550a9201444388a170eba1194170876109521d5c06e841d0aa6201417a405180a21d92051c0a30e3e02bc037825f066a180404e40af81461c7c04e804b0ec601bc39b8a01109a1d82051c09d033e01bc15785b30cda06742ad404b8eca099c03780af0e3e027402587550ab6156405184890d921d82025c7370eca01bc057871f013a151c2a484fd089e1d7420a804b05b21d4c2dc85b50c720f0a057c5590ab61234051c51f0391027603787650e0215242358ac6812b122421d406f830a1d9a028c8ef0a062b1a012c2df05ba01bc16182fa800b0b643a78145028e02bc04a80050fe21c640128375123a1df40a287190e9e) (ReplayFast.packedGroup 6 0x1e9c1928130811b0f9404681d9022102f65008792814b054c1bd400d924e003202fc07102d9011600687ba80570f3c1e4805f08350036015838d020e02f43b680a700560e3400680bd0eda1edc02280a50e7d02f6015838d017a041c00640bd942e1ebc015838d08ca1edc0788064814b140c557404583ca02940228807003e1c2406a82f4814b02f43d086810bf600ac1c6813503ca1574059855b05ae02944f480c905e902f6015838d026a2442022c6990baa1a140f284a909d200ac1c684dd0766007c38480d502e614e448a8945082201143d7846507960e2c05e4173803e1c240b985110cd614bc2ae847b033e128a0b9c01f0e12035412d4171857e16ba015caaf0f7600ac3db84fd02e2029c3b64143835e050a015c17302ea1cfc0b8876d03ca03743dd842700560bd42fc864f01ba286a0bac17302ea1edc0bb87af02e21db406e88b682ef140c0b8876d014e1eea0bac7bb02e2047c3b64173803e1c220b8c2d907061eac36e80830f05057e0af81bc82df057c24b407782be01da057c16f015d05b60b980ae82d705d40574159836202ba038c071015d055e0b680ae80e701cc05740f381e602ba080c101015d03fe07f80ae82ab06e40574153836e02ba09ac493015d039e07380ae81df03bc05740ed81da02ba07ac0f5015d049624880ae82331254057410382b202ba074c157015d00ce1948032806f00dc454406b88a201aa00cc455003101b6197806c818301940604055840e0152072c2a30491038600f87f48013035400440578d3e015c09240d382ee02ba04dc26705be0b740744069856a0c9432288c700d209dc1fa85f70bd20972047c171015d01f60a9836880f7122c0574027891a02ba010c1b304e60084013822503fa233404d4039874a034a019c313146a096409a403184ca06ec04d401583760382005c74f00620b743a88569001600542658546802b1d4400581d50ad20b6c3d38553006605543a6400b8ea20b6417d82df0e7623bc333801501fe02bc16d87a700ca139c1a285690aa600cc36587410072002c307860b0cc61aec081403989ce019415d897c806714443a885590ad200c6000873e803f00cc27484a9003e00c42138001044e153c2a985510f4e0b6c058802b105a00e411b847b011e0794072868510321a1c33c86970d7a05ac26085330a6a0e4c20c83630bde0b1403d807d0431039601980010062109c00f82270aa61e9c16d80b10a9e1544015882d046e11ec29f84e9017212a401d808f03b607b4228867d07260e0424e86470ca60464072408f89d212a44ed82610cee19fc33d8819107619c434d803b017228bc299892f0ace05f422884a0807313a453e8295129a078c33b80390552194c40c883b017224bc2b3818108a2228a00fc08f0002007c3dd408f811e238c555408f8066023c058818b0f4e1d4437c84b3024e141c17083bb002e1e520c5c031006605762a98226811f0194555823b01661d42019c08f08d62aac047846b152e023c0198569006211ac2278a0d0ab60adc2ac8aa908f6066434b86a10ca619c458f8b0d018704bc24f408f8066023c0618a190fed04ee228827500d6068c323864b032a20ec33685610ace262c1a5837e811f2aac50c813a806308240188a17041211a4047815d03161f7406187f6831b088c02e82b3104e17520aec0010f76003405f40c78d6a0c740c680c6811f0004093815d04de08b401984b302ba08cc55381e50412062c3e7879501660b843d3808f0aa602bc2b0812d0d861aec35f8423084a17ec33c866106061e84455805101be145c1c0422d8df21b7411686e484df12a44fd8037002d08260008a5311e22c920aec15d0fe61d2c14f8b24836b07f41bd415d800205743dd873f053e2aba0aec15d031711a450c415d803e1d42018c031016104ee0008aae81ef03dc057405d86560172090c84d015d0176197805d015d047e27f80a6811f06dc07b84690276047c090809302ba023c038804080db0ad40ee806c82ff1e9c0f2833e815f02bc399404b83fa012a082c0b706020d5c1078376815f02bc38e818b036a1cbc2a382090e62141c47886fd083a041439182e102fe0132104c18b0a8e13f445741b580021c9c39a89f3115d062e39a8569031502be057818b80021c9a08ec263137d04164e1810c802f13b400b40f9940e1c5a074c69f00cb019410482dd023a03e4074810511e2187a082c1050412062403280c9023a03a416e826f132603e4344848308a210740da8432823b047413781050412062c38d426f84de154c3af426f820a08240c4812705ba0194064826f0ac2274c35d415593b6098433b82a510760552137c47b0ab609ba102c46f0a9104760828209031200041c18065023a1c9c0cf848301920812104c20904e20b6413e4205840a26ea138c56904e109f6000878284e3082416c8794841317f4104800107050826104856902730b7409c42098bfa019407c819782ce1c6a0a3ca51071903ee07d87ae80cb0b7c17d81b305ba051c35385fd00c9051e0a382dd05f606cc16f8089020a004c2b481970ab206dc104837a828f000416e82fb0366051a043c8ab09922364262851700a612b4043414389fa2322082c27105ba050c08281b305f509c6138856904c60b7416f827d0912123c003854904ff1194428427d924e09c6148827084f7)))) (q (q (ReplayFast.packedGroup 6 0x1a7a035c35106e6006a02ec8d1102e064a01dc2e701a6110c047807301d2022a012c0ef0202004a010c0ef0219002e011854f0aa60e6a001c0250002011401180030e9e002c3a8874b0dfe04c42b4805d018d000e0108025000600ec3f9405d833e01aa01dc71b00761e54572805b82ba006201dc02300ca04c43e786f90075000e0008045004615a40da818f00061c542ad847b00b6234c3378663105a27d202dc569072900fe08c80f48007000402280230ad209140da8187066a01940988019007e28ec0af805b000620b41eb405b82620b843d383270dc22c9c35d4003804615a40da80a9010a09140c381fd149a0d742818a1f0006058201fc0230ad206d41228335003213a425481fd026e05543d382a10dc21aec33c824702ae156a01dc14f003100863fc8023000201140128719013a1fc43e58019007e00ec098802107b60f94100816f0ab900ee24180d7033e117c094854303b600ea01fc719013a1bd43e5801902da053c098403b924a13a425486470ca2192c40c858b0cda200407f4025942e009400f874e804b00943f887f3053e1f5a012c0230002011400c803b004a089c134842c80770004022805b004607f404d81310032018401d846b0f961bd404e841d027604b40a9855306ea1e9c072803f078e01c201dc001008a016c011809b026200ec02e829f0df21f3c09d879480bb000401d8023013604c43e586f50276027201dc04500b6008c0fe8153014a090c01280610282039428180cd03a608a2012c0fb0fb5008e059802300ba002c0128a1705ba0b7c14d861e804b01740058025000201140118079016a03ec01d878900b6081205ac4150032146412b403b80ba008c3eb803b0ebd017601181310032059405a84270262017409c40b5826202e405a40238166008c0128465021e22240054079828e0622011c0250046000402280b90262007c0d187f313aa1c6a01dc34500f10096059803b004a043e098802301730cbc09c403b80461fc401d82eb13aa09e203cc28d003100ee3f88023003204c40f5832f01c6084a011c001008a006401d82d90622008c03c875f030a002a011c001008a00ec16c831102da08cc01185fd0e3100ee0008045021e007c098801903c612a4274894d14fa106420982a50cee194c40c883b007602e42b38561043214fc2a9865f0f4e11640cb8136821f04c408784270ff20174098813991360062073c74f0e32054c073410f82ee04e403c800b016702cc00c407985ba043c00080450ad201e209cc01902ee02cc0b6410f821e297409c416d85ba05b20bbc019016602d2053c0a70ea102d605a8019026207ac00080450a32078c25489db129a10642098677054a194c40c883b007602e42b38561043214fc2a9834d0cbe1e9c04e8451028e04da0b6c13f05be0a3a09bc37b06ee055401f4133843a09b2095c21702650436080869e816b13a400c407180e202d2010c06500160b6c01089bc81ff04ac1778419094903e608681830c0502960fe80a481eb009c356402984c61564550855b004e05a40c9851b14021ab2011c15301ea0b6c17d82dd03f2008c014813701a602bc23b88ca81db05640be4079954215640ff82dd01da297403c40ed81da03fc04040f382620b3c17a40e781ee0e5a072c8911499033607980cc81c326d445140c78ab207842ad40bf94e60c2a055c01909522a9c261406980ca026c38c405f8002011602287b880331fdc05f80190ad21fd2021c10300be05b401f802d84360c7200cc7f500321fbc0638548803300b4070871700321fd42ac851101ca1dec2a385030fb222844c089f4805b1fd401680e10e2e0d7c072877b0192017400682e108f6280c3c8402d8032156410081c9159a205c0bb87ef01ce000e00181bb008500663a680e50ef6038438b80ab123e00642ac85110fea00b43c8854900d21fbc063c465152d01a62a384e70a92113c072877b0f8e1bc406e88bb0bf217dc2db864f0b0e251c2cb81df05c21e9420e8068805b02ac0708019154e1d3438b80c70fde0484072877b001217dc2c3802c81cf06043d240c781ca03e43bd40ab803203943bd85590402072456688170fde25740bb402d84460aca00cc7f50ab20d7c072877b005a032402e81c5065e0034213847b02322b3428782e1018e1e440558717157e00644dd40ab82a60bfc1bc829d03e202ac09b80f301ce0b9c040402d8ab203943bd826303922b3440b81770fde038c19382750f4e194417085fb0b161e4417a802d04d2172a0c0c0e505261dea072c0e50fe905a605b815902aa024c0b4417d82aa00f2072c7f703021edc0328569031603840ca82a5056a0ddc1bd874d030e057c16e80a901ca0b7c0be40e585b203920cac19505ba06c416f817d107219ca0d8c1810f6e062c0d1c56900ca156c2ac8aa1038a05ba0cac18b03021edc2b48065143e07140ca81810f6e038450f85110e9a1c5c2b4855b03460bec0ea88ef1432139c23287430fb1068e0c087b70ad210e42a441958ab62a840b7418b83021edc03282d905be0b74477879114c219cc17d8a5d03aa008c014874d056a062c38b8153026e1ad4057418b89ce088c0fd418186be02fa0bec20303e619ca0bbc5590ab62a841008027159905d60e781c7005201da0b9c01f0ff1044603980f301a5041e03982e7048103c607480128193) (ReplayFast.packedGroup 6 0x202bc06f00010156135800080a72a1c000404f81fa0002024c05500010116031800080872624000403f84be000201ec24f000100ee2678000806b28dc000403194e20002016ca0d000100962698000804707d4000401d840e000200cc3a50001005e0e68000802b1344000401189aa0002007c4d7000100361ce800080170e8400040078a020002001c4fd0003008c000805f00061f0c3e5800b0ad200ec40b82630022001c006400b8f9e000e02f800b0002008c00c8015001e1fc4001806501621fcc0a381050ab602dc38a847b031e0b840a88a8302fd003e00b800f009e005437c801c802f005437a8019002e13b416c813103ca002c17087a70aa60c9c2b0812d0d861aec35f85fb0cf2198417b87a11156014406f851706d5007622c82e1002a005c00c84f700460b64098800b01aa067c0f2817f0f4e17c42fc85f7064e23e441d8671102201242af80670ffe22ac03f4017800a005c007c05f004615a401d8a19102e098c0088007001e09fa00bc0250ea1005600080150f1e007400b8714803b00043f8800b0046019405880030032051c02f82690039005e00080150016008c3f8806501621e3c3f981470ab611ec06a827a802b00543ca879300be008c2b4811d0059005600a8131002e017c00f8023006a15a440b8263007600c428d403b80be008c0e48a7e806b00c40274017803212a400a813100161bd401a81e509da0f4c04880d50d1a1a1434581c3002e176c33c8671082a22fc26283bf02c500d654980350e32017c0118001002a04c43a781fd0032002c42e806100761e9c1938345149e06a436186bb042e184433c819d0452048c0ea80cf04aa276c06d823f0a2205d201dc00110ba0b9c06782e900ad00d600a81310063002c014c459055e045c0b8401d82fe07dc3d34015804601943c985fd00d1002e02f800100161f0c3e587cf026a249a006c00f06f9002e01180190016005400e8029026a0b64006813100621bd400284f7113224444ed8abb0cee1a0415682c1103220ec2fd805100ce03640658332806315a40b4402d8f2615a402e401d802a00a4011801d005a064c3c98569102d00b600580150052008c49e800c803b005400580230052003409a88d10145003609a835f0f4e156c006855d05ce07a4010804302060dcc016816a802b002c00c80150df21fe416c80b100621d4427b81e5003a02ac33b867b0d3614cc22c812e803b005416c87f90162002c00e80310ea21be401a82e1009a154c22c80190a2e12a40f284f700022154097852f0ba617c433b823d03ce032c09984c4806b002c00a87f9003a118c170804d0aa6272a00ec019002a0b643fc80b10df20074018875109ee079405586770cf61a6c299849b025d00c600087f3004b27fc555401d803200041f9851307121544239812c802b002c02280350f2a1fe43a8813d004607f408381370472009400e815902aa0dcc01e81a7002a03c418e401d804607f411c801d06ea02bc202835501d20c6c0188080806b002c00c80f90f290076011803b01a6119401a400b801600fc00e811a807f1c6c01f800b8016013a022c0010fe5007600e8028807f008c0b4801f0ad5007609a815301ee034c00e803583ae110200ec0f7026a119c21e400b801600a400e871902ce048200ec029026a008c03481310032054c07b801f01a6044403987a70aba293c28881e90436082c10a86c30d7622f407585fb0cf2039c27b801c8053000401187f1028e156c131803e80171e4c00f87048003109c005802300ca02c400080e30032014c0014001884e000c00c84f70046002c03280b103ca0004022802902d215a437c87cf006a117c06e89d70726021417a85f10bf217dc41d85b70c9e204402d408595ca00a2027c1730e3500a62138003001600d40938029009d016e2af8067128e165c45583668053000402285690046019405880290031013e00c84270006008c0058065016228043ca403580460004022800b006a016c2b482630f4e156c134804e806b002c00f871a8017002c4ea808505b204c42138003003213dc042800b08be049c0f282cf13ae0a9c1c985b10d76251c17087a700ce157c17a85f90bee193c4088597115600d2042c023010a04c416e813f05f60b7c0604085884e000c00c80bd0017008c0348131084e000c005801901c6014e15c88fe80171c642138001008a054c001802300d2226409886f50032002c3c984f7010a021c40386790a7a0bd40688052810f175435d808714b20dd2043c02300320a94049812b1415021621380030032002c3c984f7004601a409882e10f4e154c44c8085100e19e417a842b165d021621380bb00020b843d386bb00ce157c33586f50731002e011806902621c642138001008a054c00188990dea006427b800b08f602143d38087100e19e447f80d10a7a014a043c6bb149d021617380cd00e5002e21380bb004601a409884270006226437a800100160bc42f885f9102a087c33884a102f60e62005c02300d204c400c8543084e000c27b88990dea1f2c0008085101a19e4153849d010e10ac1c9808b0aa2002a045c0010032008c12885c9095a08d42bb86150b460cc4527814b0d8219c41cc4085884e000c37a87cb000217fc33586bb13fa262c250809f001605ec12881ac80e7034c047807301d20b9c34f407185d2)) (q (ReplayFast.packedGroup 5 0x292c31e4015800a13c4098806905c21a8c06482b0801f04bc15a8538801b008437a87cb0e3204c43c987f1059e117c00a8483001e00343a7893b002e16bc2e185f10c8e19a40c8814d1206094404b401789e2067c40c812f043e014425389c7008d003e241819f08be0cbc0438b27041a19140e585f90cd61aec29f841f022616242e68a4f0032158a006c0070002019c00681fd00e6003c00b8054802b04c43c982cf002a1d3c278893b04461e9c01181dd05d9008e000806705ce00e4038401580021fc43c981310e32008c00a8035003a03240f787a6802b001c09882cf0fe2157423d803b002a0e2c0ea8437105203ca011c007007a0002010c00106be008417e86f50f961c64098800508b2008c0cf80d5004a0544252847b025e016c2f88008804b13c422c86690cea20ec05082bf0b16159c2b08221022a066c2a98370804700140428081056a144442282e108590086010842700021c6409887930e9e088c278818d014202142d782ae8043000403782330e3204c404e80290041005e0e3801700ed006e06789e680031fe400f80010e36006c4ea87f280371fe41dc89ff0089006603e80ac80031fe400f8000802726d401b40018ff200041dc801905b20c4437c87cf0e36020c03c40018ff202c400086f90f9e1c6c1dc80190fe6037404187950046004c0ac80ed017e085c115875103ba0ad427885d880271fe4000871b01620ee400c87f30f9e1be404187950046107406e845900261d4417080b10192068400d40138ff21f3c38d86f9077200643f980830f2a0b8c0098374804702c419a83510ace032419c401385a60b94009804914ce00c200cc00300161194022802b07b20f6c092809880031fe40588003004a1be43e7871b0fe6117c06e8001031e05540768083083a1e544af8041021606941728019002500063fc80250fe61c6c22f80b10006010c2a38023014e000419a806b083a159c23d88730c79010e3fc871b004a1fcc3e786f901061e52000c37505ca010c02b80af0002042202bc375041e031411740438422085402140258006002c23283b9008a00340154023800e07f4039824b148608ac02080ed04850076174802500460074044402582060ba41f2800705ce023404482cb00b2093411881d106a5005e24c8386801b01cc00380170019008602b802100f6002c2204019803201d4012400f803201d40074087865e211a006c00d001d021609a805a810304d42ae40018286000201cc039000101fe08f800080eb06bc0004073828a0002037c3410001012e025800080d30664000406783820002031c1ab000100be017800080bb01d4000405b82b6) (q (ReplayFast.packedGroup 4 0x15a4031400580521c3a001ca930003001400188ef00010016006802f000e0034000800b0fe2004405d841d000a0ad409881dd05fa1f2c09382e10f4e03242a98561108a1b0c35d86c10a2217ec2e4865b0ce2157417b84b1114611ec009401180161fc400382fd02621f2c00681270002016c170847b0f4e154c05d841d0ac21aec360880d0b92196c33884330962228c07080368017001c00284f102621f2c37a800d0002002c233801705c21e9c2a985610d861b0435f86110bd6198c00882b500da14d429c8515083200cc1a4834706ce11fc0a484230b4d0046005803f0035001e3c981310032001c3a784f10446094c1594007803204c43c980110fe21f2c37a800d024e0d7c00380610176107409d81531126293415282cb02f2007406487a7149e154c1a286c30d761b0435f89590b92181c30886710cc6136426d83050246262c29a825906da11f41cc401d80020074174803505ce012434f40198f260034025874f1276008c3d34011801a0004213800b009e119c3a7809509e200d4008818d00ba006a007c663001d005e07b813508850036006871905b217f43c940158bf60022006c0210002003437a87cb0e3204c400287f101760b3c20e8017002a07742ae847b0c7a0a9c323866b0185005e000841d05c2016c3d3847b0aa6) (ReplayFast.packedGroup 3 0x5f000a0b6400180050002001c3c983110f121c143ca80650ad213bc016855b00a61cec4df82b5075e01e2003ca17000a00042fe870e800b0014001c01f0005001650b8005000602c4000835f0e1e1ef437287d708be001c3ee80fb00fe0adc3a2800b001217c400785f68017000400540078006000400387dc8017156c0298aa1004e06fa002ca1700160004001800501621c3c555807f05c22aa402682b50aa621142b085110d860054040400b800600040038aaa800b000c05880010ada001450b800100060d7c55580fb0241001650b8004800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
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
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h43 h48 h51 h56 h58 h60 h62 h63 h64 h89 h92 h94 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u47 := (R u63 (R u48 (R u43 Z2388 43) 48) 63)
  have u112 := (R u48 Z2435 48)
  have u115 := (R u51 Z2594 51)
  have u55 := (R u63 (R u56 (R u51 Z2811 51) 56) 63)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u59 := (R u63 (R u57 (R u51 Z3010 51) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z903,(R u101 Z1939 101),Z3575⟩,⟨(R u71 Z319 71),Z1118,(R u48 Z2340 48),Z3783⟩,⟨Z484,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2689,Z3941⟩,⟨(R u7 Z722 7),(R u37 (R u1 Z1672 1) 37),Z3328,Z4034⟩⟩,⟨⟨(R u65 Z63 65),(R u51 Z924 51),(R u57 Z2074 57),Z3614⟩,⟨(R u7 Z344 7),(R u71 Z1169 71),(R (R u48 (R Z2458 u47 47) 48) u64 64),Z3831⟩,⟨Z525,Z1502,Z2786,Z3962⟩,⟨Z772,Z1752,Z3386,Z4055⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z996 u28 28),(R (R Z2168 u105 105) u122 122),Z3665⟩,⟨(R u65 Z418 65),(R u56 Z1201 56),(R Z2562 u58 58),Z3885⟩,⟨(R Z598 u92 92),(R u63 Z1562 63),(R u57 Z2926 57),Z3985⟩,⟨(R Z809 u112 112),Z1839,Z3449,Z4082⟩⟩,⟨⟨Z187,(R Z1044 u5 5),Z2238,Z3735⟩,⟨Z458,(R u121 (R u89 Z1274 89) 121),(R (R u51 Z2618 51) u59 59),Z3913⟩,⟨Z659,Z1608,(R (R u63 (R (R (R Z3232 u47 47) u55 55) u59 59) 63) u64 64),Z4008⟩,⟨Z877,(R u101 Z1898 101),Z3522,Z4115⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z907,(R u37 (R u7 Z1971 7) 37),Z3589⟩,⟨(R u71 Z327 71),Z1125,Z2361,Z3789⟩,⟨Z490,(R u89 Z1379 89),Z2700,Z3945⟩,⟨(R u71 Z740 71),(R u101 (R u65 Z1698 65) 101),Z3337,Z4038⟩⟩,⟨⟨(R u65 Z67 65),Z945,Z2124,Z3618⟩,⟨(R u71 Z365 71),(R u56 Z1186 56),(R u57 (R u51 Z2490 51) 57),Z3837⟩,⟨Z548,Z1508,Z2798,Z3967⟩,⟨(R u48 Z777 48),Z1759,Z3408,(R Z4063 u62 62)⟩⟩,⟨⟨Z158,(R Z1017 u92 92),(R (R (R u43 Z2193 43) u47 47) u59 59),Z3708⟩,⟨Z440,Z1210,(R Z2567 u58 58),Z3898⟩,⟨Z609,(R u63 Z1569 63),(R (R (R Z3101 u92 92) u122 122) u123 123),Z3989⟩,⟨(R u1 Z823 1),Z1865,Z3467,Z4092⟩⟩,⟨⟨Z261,Z1058,Z2265,Z3758⟩,⟨Z469,(R u121 (R u89 Z1280 89) 121),(R u56 (R u51 Z2648 51) 56),Z3918⟩,⟨Z675,(R (R Z1628 u28 28) u64 64),Z3303,Z4017⟩,⟨Z881,(R u37 Z1906 37),Z3531,(R Z4127 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z913,Z2011,Z3596⟩,⟨(R u71 Z332 71),(R u7 Z1132 7),Z2373,Z3806⟩,⟨(R u43 Z497 43),Z1456,Z2753,Z3949⟩,⟨Z759,Z1726,Z3352,Z4044⟩⟩,⟨⟨(R u65 Z71 65),(R Z969 u115 115),(R Z2138 u58 58),Z3635⟩,⟨(R u71 Z369 71),Z1193,(R u57 (R u51 Z2503 51) 57),Z3866⟩,⟨(R Z572 u28 28),(R Z1524 u62 62),(R u56 Z2878 56),Z3974⟩,⟨Z787,Z1763,Z3433,Z4068⟩⟩,⟨⟨Z164,(R Z1021 u92 92),(R u48 (R u43 Z2224 43) 48),Z3715⟩,⟨Z450,Z1222,(R (R Z2589 u113 113) u122 122),Z3903⟩,⟨(R Z623 u5 5),Z1580,(R u63 (R u57 Z3117 57) 63),(R Z3997 u62 62)⟩,⟨(R u65 Z849 65),Z1869,Z3501,(R Z4100 u62 62)⟩⟩,⟨⟨Z287,Z1087,Z2276,Z3762⟩,⟨Z476,(R (R (R Z1310 u25 25) u28 28) u58 58),(R u56 (R u51 Z2654 51) 56),Z3927⟩,⟨(R Z701 u94 94),(R (R Z1632 u28 28) u64 64),Z3317,Z4021⟩,⟨Z891,(R u37 Z1912 37),Z3563,(R Z4137 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z918,(R u56 (R u48 Z2031 48) 56),Z3604⟩,⟨(R u7 Z339 7),(R u7 Z1143 7),(R (R (R Z2433 u107 107) u112 112) u127 127),Z3827⟩,⟨(R u43 Z509 43),(R Z1473 u25 25),(R u56 Z2766 56),(R Z3957 u60 60)⟩,⟨(R u48 Z768 48),Z1735,Z3380,Z4051⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z976,Z2156,Z3656⟩,⟨(R u1 Z389 1),(R u56 Z1197 56),Z2551,Z3881⟩,⟨Z594,Z1555,(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3981⟩,⟨Z798,(R (R Z1817 u107 107) u115 115),Z3439,(R Z4076 u60 60)⟩⟩,⟨⟨Z183,Z1025,(R u48 (R u43 Z2230 43) 48),Z3721⟩,⟨Z454,(R u121 (R u89 Z1265 89) 121),(R u51 Z2597 51),Z3907⟩,⟨Z635,Z1585,(R (R (R Z3206 u94 94) u122 122) u125 125),Z4002⟩,⟨Z869,(R u101 Z1891 101),Z3512,Z4108⟩⟩,⟨⟨(R Z296 u69 69),Z1109,(R (R Z2325 u105 105) u125 125),Z3776⟩,⟨Z480,(R (R Z1314 u28 28) u58 58),Z2663,(R Z3935 u62 62)⟩,⟨Z705,(R (R Z1655 u92 92) u94 94),Z3322,Z4025⟩,⟨Z897,(R u101 Z1934 101),Z3569,(R (R Z4165 u60 60) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z904,(R u101 Z1940 101),Z3577⟩,⟨(R u71 Z320 71),Z1121,(R u48 Z2342 48),Z3784⟩,⟨Z485,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2693,Z3942⟩,⟨(R Z728 u47 47),(R u37 (R u1 Z1677 1) 37),Z3331,Z4035⟩⟩,⟨⟨(R u65 Z64 65),(R u51 Z926 51),(R u57 (R u43 Z2076 43) 57),Z3615⟩,⟨(R u71 Z361 71),(R u71 Z1172 71),(R (R u48 (R Z2459 u47 47) 48) u64 64),Z3832⟩,⟨(R Z541 u107 107),Z1503,Z2788,Z3963⟩,⟨(R u48 Z773 48),Z1753,Z3388,Z4056⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z999,(R Z2169 u122 122),Z3666⟩,⟨(R u89 (R u65 Z421 65) 89),(R u56 Z1202 56),(R Z2563 u58 58),Z3886⟩,⟨Z599,(R u63 Z1563 63),(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59),Z3986⟩,⟨Z811,Z1843,Z3451,Z4085⟩⟩,⟨⟨Z188,(R Z1046 u5 5),(R u48 Z2241 48),Z3739⟩,⟨Z459,(R u121 (R u89 Z1276 89) 121),(R (R (R u51 Z2619 51) u55 55) u59 59),Z3914⟩,⟨Z664,Z1609,(R (R u63 (R (R Z3233 u55 55) u59 59) 63) u64 64),Z4011⟩,⟨Z878,(R u101 Z1899 101),Z3524,Z4120⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z909,(R u101 (R u71 Z1988 71) 101),Z3591⟩,⟨(R u71 Z328 71),(R Z1126 u94 94),Z2362,Z3791⟩,⟨Z493,(R (R Z1392 u92 92) u123 123),(R u37 Z2710 37),Z3946⟩,⟨(R u71 Z742 71),Z1712,Z3339,Z4039⟩⟩,⟨⟨(R u65 Z68 65),Z948,Z2126,Z3619⟩,⟨(R u71 Z366 71),Z1187,(R u57 Z2493 57),Z3839⟩,⟨(R Z569 u28 28),Z1511,Z2799,Z3968⟩,⟨(R u48 Z778 48),Z1760,Z3424,Z4065⟩⟩,⟨⟨Z161,(R Z1018 u92 92),(R (R u43 Z2194 43) u59 59),Z3710⟩,⟨Z443,Z1213,Z2580,Z3899⟩,⟨Z615,(R u63 Z1571 63),(R (R (R Z3102 u92 92) u122 122) u123 123),Z3990⟩,⟨(R u1 Z827 1),Z1866,Z3469,(R Z4097 u60 60)⟩⟩,⟨⟨Z264,(R Z1072 u69 69),Z2269,Z3759⟩,⟨Z470,Z1288,(R u51 Z2650 51),Z3920⟩,⟨Z689,(R (R Z1629 u28 28) u64 64),(R (R (R Z3311 u112 112) u120 120) u127 127),Z4018⟩,⟨Z882,(R u37 Z1907 37),Z3534,(R Z4128 u62 62)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z914,(R u56 (R u48 Z2025 48) 56),Z3599⟩,⟨(R u71 (R Z333 u69 69) 71),(R u7 Z1135 7),Z2374,Z3810⟩,⟨Z499,(R Z1469 u25 25),(R u56 Z2754 56),Z3950⟩,⟨Z761,Z1729,Z3353,(R Z4047 u60 60)⟩⟩,⟨⟨Z87,Z970,(R Z2140 u58 58),Z3641⟩,⟨(R u71 Z370 71),Z1194,Z2541,Z3868⟩,⟨Z577,(R Z1525 u62 62),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R Z3977 u60 60)⟩,⟨Z790,Z1765,Z3434,Z4069⟩⟩,⟨⟨Z179,(R Z1022 u92 92),(R u43 Z2225 43),Z3716⟩,⟨Z451,Z1225,(R (R Z2591 u113 113) u122 122),Z3904⟩,⟨(R Z625 u5 5),Z1581,(R u63 (R u57 Z3118 57) 63),Z3999⟩,⟨(R u89 (R u65 Z851 65) 89),(R u37 Z1885 37),Z3508,Z4103⟩⟩,⟨⟨Z290,Z1098,(R u37 Z2281 37),Z3763⟩,⟨Z477,(R (R (R Z1311 u25 25) u28 28) u58 58),(R u51 Z2657 51),Z3928⟩,⟨(R Z702 u94 94),Z1642,Z3318,Z4022⟩,⟨Z892,(R u37 Z1913 37),Z3564,(R Z4138 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z919,(R (R Z2061 u112 112) u120 120),Z3610⟩,⟨(R u7 Z340 7),(R u7 Z1146 7),(R u48 Z2446 48),Z3828⟩,⟨(R u43 Z512 43),Z1487,(R u56 Z2769 56),(R Z3958 u62 62)⟩,⟨Z769,Z1749,Z3382,Z4052⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z986,(R (R Z2164 u105 105) u122 122),Z3658⟩,⟨(R u1 Z398 1),(R u56 Z1198 56),Z2553,Z3882⟩,⟨(R Z595 u92 92),(R u63 Z1557 63),(R (R u56 Z2885 56) u64 64),Z3982⟩,⟨Z801,Z1818,Z3443,(R Z4077 u62 62)⟩⟩,⟨⟨Z184,Z1028,(R u43 Z2232 43),Z3722⟩,⟨Z455,(R u121 (R u89 Z1268 89) 121),(R u51 Z2610 51),Z3908⟩,⟨Z641,(R Z1603 u127 127),(R (R (R Z3207 u94 94) u122 122) u125 125),Z4004⟩,⟨Z873,(R u101 Z1892 101),Z3515,(R Z4111 u60 60)⟩⟩,⟨⟨(R u7 Z312 7),Z1112,Z2329,Z3778⟩,⟨Z481,(R (R (R Z1340 u92 92) u94 94) u122 122),(R u56 Z2666 56),(R Z3936 u62 62)⟩,⟨(R u7 Z710 7),(R (R Z1658 u92 92) u94 94),Z3324,Z4028⟩,⟨Z899,(R u101 Z1936 101),Z3570,Z899⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z905,Z1958,Z3578⟩,⟨(R u71 Z321 71),(R Z1123 u94 94),(R u48 Z2344 48),Z3786⟩,⟨Z486,(R (R Z1367 u25 25) u59 59),(R (R Z2694 u115 115) u120 120),Z3943⟩,⟨(R u71 Z736 71),(R u37 (R u1 Z1678 1) 37),Z3333,Z4036⟩⟩,⟨⟨(R u65 Z65 65),(R u51 Z935 51),(R u57 (R u43 Z2080 43) 57),Z3616⟩,⟨(R u71 Z362 71),Z1182,(R (R u48 (R Z2460 u47 47) 48) u64 64),Z3833⟩,⟨(R Z545 u107 107),Z1505,Z2796,Z3964⟩,⟨(R u48 Z774 48),Z1754,Z3390,Z4059⟩⟩,⟨⟨Z141,Z1003,(R u43 Z2172 43),Z3670⟩,⟨(R u65 Z424 65),Z1203,(R Z2565 u58 58),Z3895⟩,⟨Z602,(R u63 Z1566 63),Z3095,Z3987⟩,⟨(R u1 Z814 1),Z1844,Z3454,Z4086⟩⟩,⟨⟨Z189,Z1051,Z2263,Z3742⟩,⟨Z460,(R u121 (R u89 Z1277 89) 121),(R (R (R u51 Z2620 51) u55 55) u59 59),Z3915⟩,⟨Z671,Z1614,(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64),(R Z4014 u60 60)⟩,⟨Z879,(R u101 Z1901 101),Z3528,Z4121⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z910,(R u101 (R u71 Z1997 71) 101),Z3593⟩,⟨(R u71 Z330 71),(R Z1127 u94 94),Z2365,Z3792⟩,⟨Z494,Z1447,(R Z2722 u55 55),Z3947⟩,⟨(R u71 Z748 71),Z1723,Z3341,Z4040⟩⟩,⟨⟨(R u65 Z69 65),Z954,Z2132,Z3620⟩,⟨(R u71 Z367 71),(R u56 Z1189 56),(R u57 Z2497 57),Z3854⟩,⟨(R Z570 u28 28),Z1512,(R Z2802 u120 120),Z3970⟩,⟨Z779,Z1761,Z3427,Z4066⟩⟩,⟨⟨Z162,Z1019,(R (R (R u43 Z2195 43) u47 47) u59 59),Z3712⟩,⟨Z444,Z1219,Z2586,Z3900⟩,⟨(R Z620 u5 5),(R u63 Z1572 63),(R (R Z3104 u92 92) u122 122),Z3993⟩,⟨(R u65 Z840 65),Z1867,Z3495,(R Z4098 u60 60)⟩⟩,⟨⟨Z267,(R Z1075 u69 69),(R (R Z2270 u107 107) u112 112),Z3760⟩,⟨Z472,Z1305,(R u51 Z2651 51),Z3921⟩,⟨Z693,(R Z1630 u64 64),(R (R (R Z3314 u112 112) u120 120) u127 127),Z4019⟩,⟨Z884,(R u37 Z1910 37),Z3545,(R Z4129 u62 62)⟩⟩⟩,⟨⟨⟨Z35,Z915,(R u56 (R u48 Z2028 48) 56),Z3601⟩,⟨Z334,(R u7 Z1137 7),Z2375,Z3823⟩,⟨(R u43 Z500 43),(R Z1470 u25 25),(R u56 Z2757 56),Z3951⟩,⟨(R u48 Z762 48),Z1732,Z3359,(R Z4048 u62 62)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z971,(R Z2141 u58 58),Z3652⟩,⟨Z386,(R u56 Z1195 56),Z2545,Z3875⟩,⟨Z581,Z1553,(R (R u56 (R Z2881 u55 55) 56) u64 64),(R Z3978 u62 62)⟩,⟨Z795,(R u51 (R u43 Z1773 43) 51),Z3436,Z4070⟩⟩,⟨⟨Z181,Z1023,(R u43 Z2227 43),Z3718⟩,⟨Z452,(R Z1231 u120 120),(R (R Z2592 u113 113) u122 122),Z3905⟩,⟨Z629,Z1582,(R u57 Z3123 57),Z4000⟩,⟨Z864,(R u37 (R Z1888 u5 5) 37),Z3509,Z4104⟩⟩,⟨⟨Z293,Z1099,(R Z2299 u47 47),Z3764⟩,⟨Z478,(R (R (R Z1312 u25 25) u28 28) u58 58),(R u56 Z2659 56),(R Z3933 u60 60)⟩,⟨(R Z703 u94 94),(R (R Z1653 u92 92) u94 94),Z3319,Z4023⟩,⟨Z894,(R u37 Z1914 37),Z3566,(R Z4155 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u51 Z921 51),(R u57 (R u43 Z2067 43) 57),Z3612⟩,⟨(R u7 Z341 7),(R u71 Z1163 71),(R u48 Z2453 48),Z3829⟩,⟨Z514,(R (R Z1497 u94 94) u125 125),(R Z2778 u62 62),Z3960⟩,⟨Z770,Z1750,Z3384,Z4053⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z992 u28 28),(R (R Z2166 u105 105) u122 122),Z3661⟩,⟨(R Z410 u25 25),Z1199,Z2557,Z3883⟩,⟨(R Z596 u92 92),Z1559,(R u57 Z2923 57),Z3983⟩,⟨(R Z806 u112 112),Z1819,Z3445,Z4079⟩⟩,⟨⟨Z185,Z1032,(R u48 Z2234 48),Z3724⟩,⟨Z456,(R u121 (R u89 Z1270 89) 121),(R (R (R u51 Z2615 51) u55 55) u59 59),Z3909⟩,⟨(R Z651 u69 69),(R Z1605 u127 127),(R (R (R Z3209 u94 94) u122 122) u125 125),Z4005⟩,⟨Z875,(R u101 Z1895 101),Z3519,(R Z4112 u62 62)⟩⟩,⟨⟨(R u7 Z314 7),Z1114,(R u48 Z2330 48),Z3780⟩,⟨Z482,Z1341,Z2687,Z3939⟩,⟨(R u7 Z713 7),Z1659,Z3325,(R Z4031 u60 60)⟩,⟨Z901,(R u101 Z1937 101),Z3572,Z901⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z906,(R u37 (R u7 Z1962 7) 37),Z3579⟩,⟨(R u71 Z322 71),(R Z1124 u94 94),(R Z2354 u62 62),Z3787⟩,⟨Z487,(R u89 Z1378 89),(R (R Z2696 u115 115) u120 120),Z3944⟩,⟨(R u71 Z739 71),(R u101 (R u65 Z1692 65) 101),Z3335,Z4037⟩⟩,⟨⟨(R u65 Z66 65),Z938,Z2117,Z3617⟩,⟨(R u71 Z363 71),Z1184,(R (R u48 Z2461 48) u64 64),Z3835⟩,⟨Z546,Z1506,Z2797,Z3965⟩,⟨(R u48 Z776 48),Z1758,Z3403,(R Z4062 u60 60)⟩⟩,⟨⟨Z155,Z1012,(R (R (R u43 Z2191 43) u47 47) u59 59),Z3707⟩,⟨(R u89 (R u65 Z427 65) 89),Z1209,(R Z2566 u58 58),Z3896⟩,⟨Z605,(R u63 Z1568 63),(R (R (R Z3100 u92 92) u122 122) u123 123),Z3988⟩,⟨(R u1 Z817 1),Z1861,Z3456,Z4091⟩⟩,⟨⟨Z247,Z1054,Z2264,Z3756⟩,⟨Z467,(R u121 (R u89 Z1279 89) 121),Z2647,Z3916⟩,⟨Z674,Z1620,(R (R u63 (R (R (R Z3236 u47 47) u55 55) u59 59) 63) u64 64),(R Z4015 u62 62)⟩,⟨Z880,(R u101 (R Z1904 u69 69) 101),Z3530,(R Z4126 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z911,(R u101 (R u71 Z1999 71) 101),Z3594⟩,⟨(R u71 Z331 71),(R Z1128 u94 94),Z2372,Z3803⟩,⟨Z496,Z1449,(R u101 Z2736 101),Z3948⟩,⟨Z758,Z1724,Z3351,Z4041⟩⟩,⟨⟨(R u65 Z70 65),(R Z966 u115 115),Z2135,Z3632⟩,⟨(R u71 Z368 71),(R u56 Z1191 56),(R u57 (R u51 Z2499 51) 57),Z3861⟩,⟨(R Z571 u28 28),Z1517,(R u56 Z2875 56),Z3971⟩,⟨Z785,Z1762,Z3432,Z4067⟩⟩,⟨⟨Z163,(R Z1020 u92 92),Z2223,Z3713⟩,⟨Z446,Z1220,(R (R Z2588 u113 113) u122 122),Z3902⟩,⟨(R Z621 u5 5),Z1574,(R u63 (R u57 Z3116 57) 63),(R Z3996 u60 60)⟩,⟨(R u89 (R u65 Z845 65) 89),Z1868,Z3500,(R Z4099 u62 62)⟩⟩,⟨⟨(R Z269 u5 5),Z1076,(R (R Z2271 u107 107) u112 112),Z3761⟩,⟨Z473,(R (R Z1309 u25 25) u28 28),(R u56 (R u51 Z2653 51) 56),Z3922⟩,⟨(R Z699 u94 94),(R (R Z1631 u28 28) u64 64),(R (R (R Z3315 u112 112) u120 120) u127 127),Z4020⟩,⟨Z885,(R u37 Z1911 37),Z3546,Z4134⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z917,(R u48 Z2029 48),Z3602⟩,⟨(R u7 Z338 7),(R u7 Z1141 7),(R Z2377 u112 112),Z3826⟩,⟨(R u43 Z503 43),(R Z1472 u25 25),(R u56 Z2765 56),Z3954⟩,⟨(R u48 Z765 48),Z1734,Z3372,Z4050⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z973,(R Z2143 u58 58),Z3654⟩,⟨Z387,Z1196,Z2548,Z3880⟩,⟨(R Z593 u92 92),Z1554,(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3980⟩,⟨Z796,(R Z1814 u115 115),Z3437,Z4073⟩⟩,⟨⟨Z182,Z1024,(R u48 (R u43 Z2228 43) 48),Z3719⟩,⟨Z453,(R Z1232 u120 120),(R Z2593 u122 122),Z3906⟩,⟨Z631,Z1584,(R u57 Z3124 57),Z4001⟩,⟨Z866,(R u101 Z1889 101),Z3510,Z4105⟩⟩,⟨⟨(R Z295 u69 69),Z1102,(R u101 Z2311 101),Z3775⟩,⟨Z479,(R (R Z1313 u25 25) u58 58),(R u56 Z2660 56),(R Z3934 u60 60)⟩,⟨(R Z704 u94 94),(R (R Z1654 u92 92) u94 94),Z3321,Z4024⟩,⟨Z895,(R u101 Z1932 101),Z3568,(R Z4156 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z922,(R u57 Z2070 57),Z3613⟩,⟨(R u7 Z343 7),(R u71 Z1167 71),(R (R u48 (R Z2456 u47 47) 48) u64 64),Z3830⟩,⟨Z522,Z1501,Z2784,Z3961⟩,⟨(R u48 Z771 48),Z1751,Z3385,Z4054⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z994 u28 28),(R (R Z2167 u105 105) u122 122),Z3663⟩,⟨(R u65 Z415 65),(R u56 Z1200 56),Z2560,Z3884⟩,⟨(R Z597 u92 92),(R u63 Z1560 63),(R u57 Z2924 57),Z3984⟩,⟨(R Z808 u112 112),Z1833,Z3446,Z4080⟩⟩,⟨⟨Z186,Z1041,(R u48 Z2236 48),Z3733⟩,⟨Z457,(R u121 (R u89 Z1271 89) 121),(R (R (R u51 Z2616 51) u55 55) u59 59),Z3910⟩,⟨Z652,Z1606,(R (R Z3210 u94 94) u122 122),Z4007⟩,⟨Z876,(R u101 Z1896 101),Z3521,Z4114⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1115,(R u48 Z2333 48),Z3782⟩,⟨Z483,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2688,Z3940⟩,⟨(R u7 Z716 7),(R u37 (R u1 Z1666 1) 37),Z3327,(R Z4032 u62 62)⟩,⟨Z902,(R u101 Z1938 101),Z3574,Z902⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
