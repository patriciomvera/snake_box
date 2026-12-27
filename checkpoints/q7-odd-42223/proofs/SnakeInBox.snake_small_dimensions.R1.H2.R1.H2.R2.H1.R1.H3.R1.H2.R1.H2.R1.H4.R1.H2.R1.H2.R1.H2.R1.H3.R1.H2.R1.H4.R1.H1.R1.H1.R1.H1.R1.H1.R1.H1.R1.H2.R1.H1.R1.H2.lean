import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2478301 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 13422362691) (lf 286725) (lf 286725)) (lf 132503030833297) (lf 136903761928345) (lf 8389615675)) (node (lf 1269909) (lf 106115691405487) (lf 1843297) (lf 3227913)) (node (lf 2080595991) (lf 128106595147973) (lf 1071983720075411622) (lf 3293515)) (node (lf 10847144907794660253702) (lf 101553310987325458780586000) (lf 9298240007368016167116) (lf 1278031))) (node (node (node (lf 40133852274697) (lf 126457259802696) (lf 40133852274697) (lf 40133852274697)) (lf 104465954029718) (lf 16846119067) (lf 68726792364093)) (node (lf 14295474325) (lf 141300197744801) (lf 141302345441441) (lf 3227927)) (node (lf 53330676293663) (lf 876611) (lf 7449976939) (lf 3309933)) (node (lf 10994736874783114616866) (lf 14698586323) (lf 1080995317913600174) (lf 1695784))) (node (node (node (lf 112161729937549) (lf 16643981391) (lf 112161729937549) (lf 112161729937549)) (lf 34638710399003) (lf 123709890977949) (lf 7449862207)) (node (lf 13745371906056) (lf 46734143692805) (lf 15772475619) (lf 3326245)) (node (lf 123708011454617) (lf 7315497029) (lf 62129722712109) (lf 13422362631)) (node (lf 97318390292645) (lf 990910679573217476) (lf 9445818463007429755056) (lf 117659287601196))) (node (node (node (lf 113261375897744) (lf 138552827412566) (lf 113261375897744) (lf 113261375897744)) (lf 68723839311931) (lf 9298167940976811344028) (lf 1157563659344281824)) (node (lf 12550660251) (lf 56630687899719) (lf 1062977070777794724) (lf 3309885)) (node (lf 24741763391523) (lf 778319) (lf 110016824881924623630434348) (lf 10201194520)) (node (lf 7449468967) (lf 123709622509781) (lf 991351) (lf 126456320278586)))) (node (node (node (node (lf 4630585349) (lf 15033172035) (lf 4630585349) (lf 4630585349)) (lf 1080969475564880016) (lf 9150593986187843141784) (lf 8255266875)) (node (lf 115459056910484) (lf 12819325103) (lf 53332555735073) (lf 3326221)) (node (lf 3468267126628559306774) (lf 128107668906181) (lf 136905372803303) (lf 3244369)) (node (lf 22542538801160) (lf 132505178579145) (lf 7584211051) (lf 15033663584))) (node (node (node (lf 79791760605864921497911300) (lf 14227767375) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12752044182) (lf 68725987057755) (lf 68726725247036)) (node (lf 1252047977422446598) (lf 869299194036617376) (lf 9445746397716005191840) (lf 3195163)) (node (lf 53330676293649) (lf 1794253) (lf 7449960491) (lf 3285391)) (node (lf 129205167038635) (lf 1794259) (lf 62129789829200) (lf 15301640232))) (node (node (node (lf 647185) (lf 117661971955796) (lf 647185) (lf 647185)) (lf 4501284810151336230938) (lf 123709890928845) (lf 67077592039486)) (node (lf 7969822190145161576596) (lf 55531042021381) (lf 59380406698052) (lf 3309863)) (node (lf 8265006124671624741008) (lf 14832771277) (lf 68727060930661) (lf 15033171975)) (node (lf 130303739125901) (lf 990910679573102740) (lf 974899) (lf 131952938975276))) (node (node (node (lf 2214731785) (lf 136354475212896) (lf 2214731785) (lf 2214731785)) (lf 1423205656064114732) (lf 53332690034775) (lf 1157561459784024256)) (node (lf 121506840682651) (lf 127008023060679) (lf 531485236082262086) (lf 3178821)) (node (lf 55528357437477) (lf 1827023) (lf 132507057873069) (lf 123155503644696)) (node (lf 16040468655) (lf 123709622509769) (lf 974935) (lf 12885450816)))) (node (node (node (node (lf 4630814725) (lf 16643981379) (lf 4630814725) (lf 4630814725)) (lf 12349374612) (lf 6241869907) (lf 16980598971)) (node (lf 151738241949700) (lf 35738356260897) (lf 53332488618016) (lf 3260687)) (node (lf 12819095707) (lf 8560226109437932765320) (lf 132506789388489) (lf 3342685)) (node (lf 2751774728) (lf 123709085524113) (lf 7584210991) (lf 16644276344))) (node (node (node (lf 1155085) (lf 15033172047) (lf 1155085) (lf 1155085)) (lf 12953526425) (lf 68725987057741) (lf 141304224653533)) (node (lf 1302679) (lf 1153027619828400288) (lf 6913040483) (lf 3178785)) (node (lf 106113677910173) (lf 1925339) (lf 16846266603) (lf 3187075)) (node (lf 128655344124075) (lf 46734814781461) (lf 141303419363565) (lf 16912449576))) (node (node (node (lf 647215) (lf 131955623329876) (lf 647215) (lf 647215)) (lf 105015911211163) (lf 123709890863261) (lf 141304224751809)) (node (lf 50031738740763) (lf 125907840344261) (lf 59380406452260) (lf 3195187)) (node (lf 3422855203) (lf 13758931085) (lf 68727060930605) (lf 16912449543)) (node (lf 792728653582860428) (lf 531472590289027094) (lf 811091) (lf 12482797626))) (node (node (node (lf 10805715085) (lf 136354743648356) (lf 10805715085) (lf 10805715085)) (lf 35738356244511) (lf 6510338079) (lf 3227907)) (node (lf 990879889489084564) (lf 1646665) (lf 128108608643271) (lf 3211591)) (node (lf 10773348923200854310916) (lf 62127843418185) (lf 132507057823949) (lf 136349643374616)) (node (lf 12819226791) (lf 123709622493385) (lf 140754200363224) (lf 116561118134336)))) (node (node (node (node (lf 581639) (lf 116561655005256) (lf 581639) (lf 581639)) (lf 1343636) (lf 16846135515) (lf 2072701)) (node (lf 14295474325) (lf 4362567712) (lf 141302345474265) (lf 3227925)) (node (lf 8191210140627843104918) (lf 745549) (lf 1080992019110461640) (lf 3318163)) (node (lf 32438613270563) (lf 5839167571) (lf 110620845065368920025317422) (lf 12885426216))) (node (node (node (lf 112710479126669) (lf 15435874383) (lf 112710479126669) (lf 112710479126669)) (lf 16711622809) (lf 12839492372788973043788) (lf 139105000063196)) (node (lf 18143619768341) (lf 811075) (lf 6913024035) (lf 3178789)) (node (lf 123705863938201) (lf 6241787981) (lf 9224444023324234498218) (lf 327687)) (node (lf 486421748125089828) (lf 46734747664404) (lf 9445818464107210014896) (lf 109962706092076))) (node (node (node (lf 1695889) (lf 125358687682646) (lf 1695889) (lf 1695889)) (lf 137451705688234) (lf 139103053717661) (lf 141303956250849)) (node (lf 102815008792731) (lf 125358017413317) (lf 1062977070778040516) (lf 3178813)) (node (lf 6644097059) (lf 8707854109071898083468) (lf 59930162339885) (lf 102264782405656)) (node (lf 1062946280693858444) (lf 999917878962176150) (lf 2056419) (lf 116560715481146))) (node (node (node (lf 11879456905) (lf 136355548954736) (lf 11879456905) (lf 11879456905)) (lf 4228341807) (lf 105784551419033653416149022) (lf 3293443)) (node (lf 2214846491) (lf 40136872591368) (lf 1071984270166999238) (lf 3162443)) (node (lf 25841275035683) (lf 62128917192777) (lf 132507057627309) (lf 12483526714)) (node (lf 132503030849709) (lf 119311307448473) (lf 2056315) (lf 126456722931776))))) (node (node (node (node (node (lf 1161964990027055108) (lf 1695811) (lf 1161964990027055108) (lf 1161964990027055108)) (lf 132504104607889) (lf 8265118743802991411352) (lf 1007723)) (node (lf 1728661) (lf 106115691405471) (lf 53332690051153) (lf 3178765)) (node (lf 4228112411) (lf 128107668906183) (lf 132506789404901) (lf 3342667)) (node (lf 10847144907794593103878) (lf 101553901283135817486237712) (lf 8855504637150434525356) (lf 1695900))) (node (node (node (lf 40134926016521) (lf 131954818023496) (lf 40134926016521) (lf 40134926016521)) (lf 12752191654) (lf 9224371956933029675162) (lf 68727664902236)) (node (lf 1237015) (lf 141300197695665) (lf 141302345375905) (lf 3277079)) (node (lf 35736342700049) (lf 876635) (lf 7315742819) (lf 3342701)) (node (lf 10994736881380318601250) (lf 1745107) (lf 1076488969238724782) (lf 14227767336))) (node (node (node (lf 139271) (lf 16644694136) (lf 139271) (lf 139271)) (lf 67624193466427) (lf 139103053766869) (lf 67078129041502)) (node (lf 17593863946248) (lf 55530236715013) (lf 1876069) (lf 3211559)) (node (lf 123708011454609) (lf 5167947789) (lf 68726792478821) (lf 1695751)) (node (lf 97318390292621) (lf 990910679573217428) (lf 1007735) (lf 123156845821996))) (node (node (node (lf 1187857) (lf 125359358771296) (lf 1187857) (lf 1187857)) (lf 68723570860077) (lf 9298154428528259072156) (lf 1157563659344281792)) (node (lf 14698373275) (lf 98530627489893313900199942) (lf 1892455) (lf 3326269)) (node (lf 55528088969251) (lf 909391) (lf 110016824868412175078228012) (lf 13892780056)) (node (lf 7449600047) (lf 119311441764553) (lf 8121147495) (lf 131953878499386)))) (node (node (node (node (lf 4630618117) (lf 15301640259) (lf 4630618117) (lf 4630618117)) (lf 3959840803) (lf 9150593986187708924056) (lf 8255135803)) (node (lf 1220629) (lf 12819325087) (lf 53332622934096) (lf 3162383)) (node (lf 10805829783) (lf 128107668971721) (lf 132506789404873) (lf 3342673)) (node (lf 2751774756) (lf 132506252353741) (lf 62129856929839) (lf 15302099044))) (node (node (node (lf 110511187435657) (lf 14228774996) (lf 110511187435657) (lf 110511187435657)) (lf 1581241) (lf 68725718605909) (lf 141304224768237)) (node (lf 1253527) (lf 1153027620231119024) (lf 9445746397716005126304) (lf 3244315)) (node (lf 10625612834976808763408) (lf 1925325) (lf 4501501009324950700074) (lf 3309935)) (node (lf 129205167055019) (lf 1744981) (lf 7584202860) (lf 15435874344))) (node (node (node (lf 253959) (lf 123159530176596) (lf 253959) (lf 253959)) (lf 4501284810151336165402) (lf 139103322218709) (lf 64878568783934)) (node (lf 7969822186296669536392) (lf 97926090784102505085681668) (lf 59380406698020) (lf 3326247)) (node (lf 8265006124671490523280) (lf 15906513101) (lf 62129722662989) (lf 15301640199)) (node (lf 97318390243469) (lf 1761367) (lf 1007715) (lf 136350985551916))) (node (node (node (lf 5435957257) (lf 138553498501216) (lf 5435957257) (lf 5435957257)) (lf 1423205656265465900) (lf 6510338139) (lf 3162371)) (node (lf 121506572230797) (lf 117661570236615) (lf 531485236082262054) (lf 3195205)) (node (lf 55528088969221) (lf 1958095) (lf 139104127639781) (lf 125354526933016)) (node (lf 11745452199) (lf 136904298930391) (lf 7986798679) (lf 109964048269376)))) (node (node (node (node (lf 73735) (lf 16912449603) (lf 73735) (lf 73735)) (lf 1507492) (lf 4501428942933745877018) (lf 16846250171)) (node (lf 1253525) (lf 4362584124) (lf 141302345490653) (lf 3293455)) (node (lf 14966579355) (lf 8560262142083443769480) (lf 136904835899593) (lf 3211615)) (node (lf 2751758344) (lf 132505178546321) (lf 7449960551) (lf 16912711804))) (node (node (node (lf 1207006482650996740) (lf 15034081376) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 16711688377) (lf 68725718556749) (lf 1153060609606910172)) (node (lf 1761431) (lf 565315) (lf 7181475939) (lf 3211553)) (node (lf 123705863954589) (lf 128657491869900) (lf 15906726059) (lf 3219847)) (node (lf 1417261) (lf 51132995510293) (lf 141303419347177) (lf 102266124582956))) (node (node (node (lf 9961593105864873607174) (lf 136353669906516) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 138001528610971) (lf 139103322218653) (lf 141304224686305)) (node (lf 155035032076315) (lf 125908377215173) (lf 130307766132901) (lf 3227955)) (node (lf 6644080675) (lf 15906611405) (lf 62129722466349) (lf 10470227992)) (node (lf 1062946280693907620) (lf 531476438915268630) (lf 811059) (lf 109963645616186))) (node (node (node (lf 11879456909) (lf 138553766936676) (lf 11879456909) (lf 11879456909)) (lf 4362592315) (lf 6376087639) (lf 3252619)) (node (lf 990879889489084556) (lf 44535120453641) (lf 128108608643239) (lf 3227975)) (node (lf 15369347237) (lf 62128917192781) (lf 132507057823917) (lf 138548666662936)) (node (lf 16040452263) (lf 136904298930389) (lf 140754200363192) (lf 117660629778496)))) (node (node (node (node (lf 1122313) (lf 117661166649416) (lf 1122313) (lf 1122313)) (lf 12819308711) (lf 14832853147) (lf 68727732019293)) (node (lf 1745045) (lf 106115691389105) (lf 123709890961569) (lf 3277077)) (node (lf 1318945) (lf 876621) (lf 1117020816129425608) (lf 3342687)) (node (lf 58826892337187) (lf 6107603027) (lf 132507192090855) (lf 548904))) (node (node (node (lf 112711552868493) (lf 15436734566) (lf 112711552868493) (lf 112711552868493)) (lf 1531963) (lf 12839492374438441812044) (lf 140754468831452)) (node (lf 18143619768329) (lf 1613893) (lf 7181459491) (lf 3195173)) (node (lf 106113677893777) (lf 7315529805) (lf 1941613) (lf 11543085063)) (node (lf 486413501586505740) (lf 50583239688212) (lf 8892402629997261095088) (lf 11543371820))) (node (node (node (lf 1433759) (lf 126458199326806) (lf 1433759) (lf 1433759)) (lf 137451705688218) (lf 139103053652125) (lf 141303956250817)) (node (lf 12550643867) (lf 125358554284229) (lf 1062977070778040484) (lf 3195197)) (node (lf 6644129827) (lf 1695823) (lf 68726792233005) (lf 105563317338136)) (node (lf 1433647) (lf 972895731106496662) (lf 2056403) (lf 117660227125306))) (node (node (node (lf 11879587985) (lf 138554572243056) (lf 11879587985) (lf 11879587985)) (lf 4228341791) (lf 123710025195735) (lf 3326211)) (node (lf 2214846487) (lf 43985364631560) (lf 1071984270166999206) (lf 3195211)) (node (lf 56627600613411) (lf 53331750363153) (lf 139104127590605) (lf 12886179904)) (node (lf 132504104607919) (lf 136904298930377) (lf 1024123) (lf 131954281152576))))) (node (node (node (node (node (lf 872488965) (lf 14227767363) (lf 872488965) (lf 872488965)) (lf 864788446912544912) (lf 9150593986187843240088) (lf 1007707)) (node (lf 1269911) (lf 12953575599) (lf 53332690051105) (lf 3195149)) (node (lf 4228112407) (lf 128106595147913) (lf 136904835916005) (lf 3178833)) (node (lf 15503581351) (lf 101553901350691461298487312) (lf 9298240007368015970476) (lf 14228357204))) (node (node (node (lf 40134926082057) (lf 136352864600136) (lf 40134926082057) (lf 40134926082057)) (lf 12752191638) (lf 1810525) (lf 68727664902204)) (node (lf 47830836387863) (lf 141300197695649) (lf 9445746397716005191888) (lf 3326231)) (node (lf 53328528744465) (lf 12175328519692063703106) (lf 7315742763) (lf 3211631)) (node (lf 102816082665643) (lf 14698602707) (lf 1974385) (lf 14362001448))) (node (node (node (lf 253969) (lf 16912449615) (lf 253969) (lf 253969)) (lf 33539064487979) (lf 121510733455517) (lf 67078129041470)) (node (lf 17593863929864) (lf 55531042086981) (lf 59930162520133) (lf 3227943)) (node (lf 8264866511433774596240) (lf 7315628109) (lf 59930565189677) (lf 14227767303)) (node (lf 95119232770189) (lf 972894631594852500) (lf 974947) (lf 125355869110316))) (node (node (node (lf 1140957193) (lf 126458870415456) (lf 1140957193) (lf 1140957193)) (lf 68723839311917) (lf 9298167940976408625308) (lf 1157563659344150720)) (node (lf 981886983952629915) (lf 98531217785703672605851654) (lf 61029808365639) (lf 3277119)) (node (lf 55528357404707) (lf 1712335) (lf 132507057873125) (lf 116558433779736)) (node (lf 495430047025676326) (lf 136903762043093) (lf 8121147479) (lf 136351925076026)))) (node (node (node (node (lf 2483200005) (lf 15435874371) (lf 2483200005) (lf 2483200005)) (lf 168229171781666) (lf 1794139) (lf 16980599019)) (node (lf 46730922074117) (lf 864796144299262110) (lf 53332622934048) (lf 3211535)) (node (lf 12819112095) (lf 8560262142083443769540) (lf 136904835915977) (lf 3178845)) (node (lf 22542538801160) (lf 132505178579089) (lf 7584211047) (lf 15436316774))) (node (node (node (lf 10201727113) (lf 14362001487) (lf 10201727113) (lf 10201727113)) (lf 1515673) (lf 53332555767885) (lf 141304224768221)) (node (lf 10671562903) (lf 1153027620231119008) (lf 9445746396616225063072) (lf 3277083)) (node (lf 10625756950164884619280) (lf 1794255) (lf 16040960235) (lf 3342703)) (node (lf 128654538801323) (lf 51132995625029) (lf 7584202832) (lf 16107044904))) (node (node (node (lf 385055) (lf 125358553464916) (lf 385055) (lf 385055)) (lf 4501275802401721630746) (lf 123709890928797) (lf 141304224751857)) (node (lf 7969822190145161576584) (lf 97926681079912863791333380) (lf 55531914428452) (lf 3195179)) (node (lf 2617548835) (lf 14832738501) (lf 62129722662957) (lf 16107044871)) (node (lf 130304007577765) (lf 531476438915366982) (lf 1007699) (lf 138550008840236))) (node (node (node (lf 5436088337) (lf 126459138850916) (lf 5436088337) (lf 5436088337)) (lf 1564735) (lf 6510338135) (lf 3187075)) (node (lf 88521223348365) (lf 126457663258823) (lf 531481387455791142) (lf 3227973)) (node (lf 55528357404677) (lf 1712209) (lf 139104127639725) (lf 126454038577176)) (node (lf 12819226795) (lf 136903762043081) (lf 2039929) (lf 12885549120)))) (node (node (node (node (lf 188423) (lf 13422420040) (lf 188423) (lf 188423)) (lf 1507476) (lf 14967087323) (lf 16846119099)) (node (lf 14295441557) (lf 35738289143840) (lf 141302345490649) (lf 3326223)) (node (lf 14966579351) (lf 8560262142083443753096) (lf 136905372803273) (lf 3244383)) (node (lf 1400875) (lf 132506252353681) (lf 7449960495) (lf 11543085096))) (node (node (node (lf 1207006484530044932) (lf 15301640271) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 12953526425) (lf 12839366271999406669900) (lf 140754468946156)) (node (lf 14429708439) (lf 581699) (lf 6778806307) (lf 3293473)) (node (lf 123708011454623) (lf 1679437) (lf 16846282987) (lf 10200743943)) (node (lf 59927477723173) (lf 50583239802948) (lf 141303419347121) (lf 105564659515436))) (node (node (node (lf 1302673) (lf 138552693194836) (lf 1302673) (lf 1302673)) (lf 138001260044443) (lf 139103053717709) (lf 141304224686273)) (node (lf 155037179559963) (lf 125908377247941) (lf 128108474179749) (lf 3277107)) (node (lf 2886000675) (lf 14832738445) (lf 68726792429645) (lf 10200875032)) (node (lf 1062946280693907596) (lf 119311441748167) (lf 679987) (lf 12482895930))) (node (node (node (lf 14026940557) (lf 136354877866086) (lf 14026940557) (lf 14026940557)) (lf 4362592303) (lf 6376087583) (lf 3260675)) (node (lf 990878240020267148) (lf 44535120437257) (lf 128108608413863) (lf 3260743)) (node (lf 15302230181) (lf 53331750395921) (lf 139104396091597) (lf 1277992)) (node (lf 16040583343) (lf 123709622493337) (lf 140754200232120) (lf 123158187999296)))) (node (node (node (node (lf 22541666164741) (lf 123158724870216) (lf 22541666164741) (lf 22541666164741)) (lf 12819308695) (lf 14967070875) (lf 68727732019261)) (node (lf 10537345173) (lf 106115691389089) (lf 141302345474257) (lf 3326229)) (node (lf 35736342749209) (lf 745551) (lf 1117024664621449416) (lf 3178861)) (node (lf 32438747488291) (lf 6107619411) (lf 132507192090799) (lf 13422362664))) (node (node (node (lf 112711552966797) (lf 16107044943) (lf 112711552966797) (lf 112711552966797)) (lf 34638710399027) (lf 123709890978005) (lf 8255299679)) (node (lf 18143619751945) (lf 55530505183301) (lf 15504023779) (lf 3227941)) (node (lf 123705863938193) (lf 5436448781) (lf 62129722712165) (lf 12482723847)) (node (lf 486421748125089804) (lf 119311307530437) (lf 9445818464107209818288) (lf 13892943916))) (node (node (node (lf 1695903) (lf 131955757547606) (lf 1695903) (lf 1695903)) (lf 137451504222362) (lf 9298167940976811344076) (lf 141303956119745)) (node (lf 14698127515) (lf 125358554316997) (lf 1044961022799544484) (lf 3244349)) (node (lf 3615787041520735256611) (lf 663631) (lf 110016824881924623630630988) (lf 10201096216)) (node (lf 7449468971) (lf 999917878962077846) (lf 1859795) (lf 123157785346106))) (node (node (node (lf 7674638256168252833928) (lf 138555109113976) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11732417495893935505438) (lf 1008928926708908190) (lf 3350935)) (node (lf 4228128799) (lf 43985364615176) (lf 1044962122311188646) (lf 3244363)) (node (lf 56628003282983) (lf 62127843385361) (lf 139104127590573) (lf 1278019)) (node (lf 106114751766673) (lf 123709622395033) (lf 8389615723) (lf 136352327729216))))) (node (node (node (node (node (lf 1409359877) (lf 14362001475) (lf 1409359877) (lf 1409359877)) (lf 1080961229026328720) (lf 9150562459341049888920) (lf 1007675)) (node (lf 1728667) (lf 12953575583) (lf 53332689952801) (lf 3260685)) (node (lf 6375596055) (lf 119311039013061) (lf 128108608659657) (lf 3211601)) (node (lf 15436464295) (lf 123709085556937) (lf 1957999) (lf 14362574934))) (node (node (node (lf 79791760533807327459983364) (lf 138551887888456) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12349390998) (lf 53332555817045) (lf 68727664771132)) (node (lf 1252017190694215686) (lf 141300197630113) (lf 8302034753247350751392) (lf 3162395)) (node (lf 53330676293657) (lf 1695949) (lf 7449960547) (lf 3244399)) (node (lf 129204361732267) (lf 1761491) (lf 62129856946257) (lf 15033172008))) (node (node (node (lf 385041) (lf 16913129596) (lf 385041) (lf 385041)) (lf 4501284810151336230954) (lf 139103053766813) (lf 67078128910398)) (node (lf 6789122479188201341064) (lf 46734412128261) (lf 59930162274341) (lf 3260711)) (node (lf 8265006124671624773784) (lf 7315496973) (lf 68726792478765) (lf 14362001415)) (node (lf 130303739125925) (lf 990909030104334484) (lf 974931) (lf 126455380754476))) (node (node (node (lf 5435957261) (lf 131956428636256) (lf 5435957261) (lf 5435957261)) (lf 1423172670715281452) (lf 1826911) (lf 1157563658807279808)) (node (lf 88521223397517) (lf 98531217821735768159698950) (lf 61029808136231) (lf 3350935)) (node (lf 24741763391493) (lf 1695943) (lf 139104396091627) (lf 117657945423896)) (node (lf 11879702695) (lf 119311441764505) (lf 974951) (lf 138550948364346)))) (node (node (node (node (lf 4630683653) (lf 16107044931) (lf 4630683653) (lf 4630683653)) (lf 12416491669) (lf 6376104027) (lf 16980599003)) (node (lf 151734215417860) (lf 1581121) (lf 53332622835744) (lf 3244303)) (node (lf 14966595743) (lf 7969930299079227113608) (lf 136905372803301) (lf 3277149)) (node (lf 22542538801160) (lf 132506252353737) (lf 62129856897071) (lf 16107405424))) (node (node (node (lf 13422952585) (lf 14362992726) (lf 13422952585) (lf 13422952585)) (lf 2039993) (lf 68725987057749) (lf 139105067180253)) (node (lf 14429659287) (lf 1153027620231053472) (lf 1859683) (lf 3326235)) (node (lf 10625756967207516225552) (lf 1925327) (lf 15906726115) (lf 3252619)) (node (lf 128655344107691) (lf 51132995624981) (lf 7584186448) (lf 16643981352))) (node (node (node (lf 647199) (lf 126458065109076) (lf 647199) (lf 647199)) (lf 4501284809600976371738) (lf 139103322218701) (lf 141304224751841)) (node (lf 1269787) (lf 117111747322053) (lf 486444291670442020) (lf 3309867)) (node (lf 2885984291) (lf 15906480325) (lf 68727060930637) (lf 16643981319)) (node (lf 130303739076749) (lf 531476438915366934) (lf 1007667) (lf 105565599039546))) (node (node (node (lf 360305563516633096) (lf 131956697071716) (lf 360305563516633096) (lf 360305563516633096)) (lf 35738356244527) (lf 53332690001951) (lf 3195139)) (node (lf 720662262378037388) (lf 126458200178887) (lf 531485236082032678) (lf 3293509)) (node (lf 10773096719422698307588) (lf 53331750395977) (lf 139104396091621) (lf 131951596797976)) (node (lf 16040452267) (lf 119311441666201) (lf 141303956185305) (lf 13893107776)))) (node (node (node (node (lf 319495) (lf 13893173320) (lf 319495) (lf 319495)) (lf 12349374612) (lf 14832853203) (lf 1135045110511911098)) (node (lf 1286293) (lf 4362584096) (lf 141302345490593) (lf 3178773)) (node (lf 14966841503) (lf 647245) (lf 1117024664621465828) (lf 3277151)) (node (lf 32438747504683) (lf 1728595) (lf 7449927727) (lf 12482723880))) (node (node (node (lf 95118293082253) (lf 15302516836) (lf 95118293082253) (lf 95118293082253)) (lf 16711688377) (lf 12839492374438441861196) (lf 140754468946140)) (node (lf 1253401) (lf 680003) (lf 7181492323) (lf 3326241)) (node (lf 88521223381137) (lf 5436448837) (lf 16040943787) (lf 1277959)) (node (lf 270240719472721932) (lf 50583239802900) (lf 9445818464107210014928) (lf 11543273516))) (node (node (node (lf 1433745) (lf 123159664394326) (lf 1433745) (lf 1433745)) (lf 104466155389082) (lf 121510330736797) (lf 141304224555201)) (node (lf 10671595675) (lf 116561924391109) (lf 130307497435301) (lf 3309875)) (node (lf 3422871587) (lf 15906480269) (lf 68726792429613) (lf 94568200896536)) (node (lf 1062944631225090188) (lf 999917878962176198) (lf 549504032302579762) (lf 13893058618))) (node (node (node (lf 10805715081) (lf 138553901154406) (lf 10805715081) (lf 10805715081)) (lf 4362592287) (lf 6376054815) (lf 3285391)) (node (lf 990879889489035404) (lf 43985364631620) (lf 131407143526567) (lf 3342663)) (node (lf 1368103) (lf 62127843418129) (lf 139104396091565) (lf 11544002604)) (node (lf 106114751783085) (lf 136903762026697) (lf 136904768684216) (lf 125357211287616)))) (node (node (node (node (lf 22541666230281) (lf 125357748158536) (lf 22541666230281) (lf 22541666230281)) (lf 12819161239) (lf 14698569883) (lf 68727731888189)) (node (lf 14295441557) (lf 141300197744825) (lf 141302345474209) (lf 3211543)) (node (lf 53328528793625) (lf 876623) (lf 1925227) (lf 3195245)) (node (lf 58827831861283) (lf 14430150867) (lf 132507192058031) (lf 647208))) (node (node (node (lf 112160656195725) (lf 16107823216) (lf 112160656195725) (lf 112160656195725)) (lf 34638710399019) (lf 139103322218715) (lf 8255299647)) (node (lf 17593863946260) (lf 55531042054213) (lf 15772459235) (lf 3309861)) (node (lf 123708011454621) (lf 6241755205) (lf 68727060930667) (lf 12885426183)) (node (lf 486421748125040652) (lf 119311307415701) (lf 9445818464106941382832) (lf 116559775957036))) (node (node (node (lf 1695919) (lf 136353804124246) (lf 1695919) (lf 1695919)) (lf 35738222026797) (lf 8265136760400524181660) (lf 141303419248833)) (node (lf 120409073885339) (lf 1630279) (lf 1062975421309026468) (lf 3277117)) (node (lf 1351717) (lf 647239) (lf 110016382146554406048989228) (lf 109961363914776)) (node (lf 4228243495) (lf 999917328870719638) (lf 16779067602) (lf 125356808634426))) (node (node (lf 1237141) (lf 12953575611) (lf 1008928926440472734) (lf 3178761)) (node (lf 6375612447) (lf 119310502125765) (lf 1071984270166769830) (lf 3260747)) (node (lf 10846892702916925472774) (lf 62128917192721) (lf 139104127393965) (lf 13423050824)) (node (lf 132504104607917) (lf 136904298930329) (lf 8389615707) (lf 138551351017536))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xed243fc2d30781 0x1f4c3ef87d9057e 0x4f409980609103 0x221612881d49107) (w 0x1892443c1730a35 0x1cbc37e48898c02 0x222e00183250ce2 0x22c10c488d858a)) (q (w 0x10fc2278332911f 0x224e11785f29123 0x19c600186730ce1 0x14c33787330d19) (w 0x1fc11346738006 0x89a44bc187112b 0xe5425548998156 0x227609382949137))) (q (q (w 0x85244fc1b103a9 0x5cc26d48a18116 0xdc03e48a38ae6 0x14c33e8694914b) (w 0x86234ac6f70cfb 0x1cc433f48a78142 0xa602980290d16 0x25433fc3a30785)) (q (w 0x22a61cf83d6812b 0x22ae22884410665 0x17da456c57b0665 0x116431c48af845e) (w 0x22ce04d82189163 0x123245ac3a30bbd 0x16342d548b788da 0x22ee30885de9173)))) (q (q (q (w 0x89245ec0850449 0x20412d48bf8156 0x230e0b982129183 0xf6a462c09b0429) (w 0x14142f948c7873e 0x232e28785f29193 0x17c2466c4590c6d 0x11341e148cf8a1e)) (q (w 0xe7c15d83c491a3 0x235639986fa91a7 0x235e02983250d1a 0x85246cc3e50be9) (w 0x20c2ef48db845e 0x237e049821691bb 0x89c11281f1030d 0x238e11785f491c3))) (q (q (w 0x1b1a456c56b1159 0x8d43cc46c78e52 0x239e1d1808891cb 0x18d2366c7330d99) (w 0x24c10a48e98afa 0x23b604d88e691d7 0x1702354c7330d51 0x15cc0ff838f0cbe)) (q (w 0x23c61cc83b891df 0x18d2200c4010bed 0xd9c18948f38aee 0xa1411048f586ca) (w 0x23de08680608443 0x1332141c28300c1 0x180431348f98962 0x23f61d183c491f7))))) (q (q (q (q (w 0x17ec47fc5570c49 0xf6e17483da9203 0x136237ac7290de9 0x7b40304903897a) (w 0x241e13f8224920b 0x1834484c60f0665 0x6fc29281a29217 0x434482490d836e)) (q (w 0x191a482c25b04ba 0xa04141490f88da 0x11641cf83c28507 0x21ac13287c29223) (w 0x245612f87e69227 0xc9248bc28904b1 0x36c47349198df6 0x24762ec86389237))) (q (q (w 0x245a48fc2d309b1 0xa2c12d4917834a 0x245c030892181b2 0x249632988f29247) (w 0x212a493c22d0429 0x191a494c8510ca6 0x1922495c5c90b9e 0xbda324c64b0b86)) (q (w 0xf3a325c2f900d6 0x107423e492d8732 0x149c264492f8226 0x1a414b49318a42) (w 0x51c02a814a9267 0x159c2ba8908828f 0x9620a5c63b0c6e 0x14b42d081f503de)))) (q (q (q (w 0x24d62fd862483eb 0x19ba49bc37f0b5d 0x12c426549398e66 0x19b437c83249277) (w 0x24f62ba83328cdb 0x7ec030493f8ace 0xb3c1e041fb8406 0x250e30683329283)) (q (w 0x25162b284bf09b1 0xa524a3c3a10781 0x2b403049498236 0x166c26084f8815b) (w 0xb4c28384dc9297 0x26c1e3494d897a 0x254616a83c0929f 0x1b924a9c5490c49))) (q (q (w 0x1a0a372c6910e52 0xc9401986f90e62 0x17ca37cc37306fe 0x242a4aac50f0cb6) (w 0x255e0a58635069a 0x256626585cb0c49 0x12f4174850709f9 0x2576057822692b7)) (q (w 0x132a4afc26d0451 0x224431949618b96 0x302448c5d9097e 0x7ac0d84963804a) (w 0xc9433b86fe92cb 0xa4a37fc70f0cef 0x59c0c9496784be 0x25ae01e80f692d3)))))) (q (q (q (q (q (w 0x18ea4b6c1f30b41 0x94062496f8ca2 0x25ce136822292e3 0xeea4bac0af0449) (w 0xafc4784977857e 0x13342e883b892f3 0x12c42a684ca92f7 0x25fe09380be92fb)) (q (w 0x13424c0c1770315 0x19344b64983857e 0x17642f984f909fa 0x14ec268496d8c1a) (w 0x261e25884c8930b 0xed24c4c15f0425 0x940c9498b8732 0x1bf637e8324931b))) (q (q (w 0x25ea4c7c0b3044d 0x8bc1094991857e 0x265604588da9327 0x862063c0ab018d) (w 0x8d4475499782e6 0x266e03f82149333 0xeda4cec22b044e 0xd2431d499f8732)) (q (w 0x8dc2f9434b8696 0x84a4d1c6511343 0x7c411249a58456 0x225e03f8897044e) (w 0x26a62f989a78a1a 0x14c38287310d15 0x9b40bb82229357 0x8e447549ad8316)))) (q (q (q (w 0x8544d385f6935f 0x8524d8c3ed134f 0x260411449b3812e 0x3da4dbc26d136b) (w 0x8524dcc0f30102 0x12c427449bb8142 0x8924dfc2e1137b 0x1a3402949c1845e)) (q (w 0x270e04d83c28d1b 0x27160fe81f700c1 0x13b24e3c2e109d9 0xde417e49c982f6) (w 0xafc4c349cb804a 0x27362e683b6930f 0x222a4e7c42f076d 0x22224e8c4b70972))) (q (q (w 0x1dc01649d384c2 0x8940f888f693ab 0xf8c48848f7844e 0x276629d863893af) (w 0x1a02381c7030649 0x141c27c46818e5e 0x1bb639786ec93b7 0x19ae398866b0005)) (q (w 0x4de01b813701ed 0xf324eec5fb0c8d 0x3c2234c39d08d2 0x14dc0d649df81b6) (w 0x12f425f85a293c3 0x278e2fd86268b47 0x1186232832908c1 0x63a232c51109b1))))) (q (q (q (q (w 0xde42d749e58036 0x27a6198845c93cf 0xed24f5c39907a1 0x27be31389ed8b9a) (w 0x27c6143828500c1 0x105620b841507ad 0x27ce2e883b10999 0x1de2189c01b0625)) (q (w 0xdc07748ab9156 0xe4e1c988a493eb 0x22963ee846d0fb5 0x27de193832d08b9) (w 0x27e620c841b04b5 0xe4e0ff813b0725 0x1a424fdc53b0c45 0x1b9402946918e52))) (q (q (w 0x27f633686e88dcb 0x1b0c35dc7330d75 0x1a2c39886b093ff 0x27cc1da46b180a6) (w 0x11dc23988d69403 0x13862b984e09407 0xd261a483530b79 0x962502c5fb0c45)) (q (w 0x14e2503c6130352 0x16ea504c5dd0bb6 0x322505c5b9093a 0x1f5c0304a0d810a) (w 0xd4c1aa81d4941f 0x284e05a82249423 0x28561fe838f094d 0x166437d87330e49)))) (q (q (q (w 0xaec1da46fb864a 0x28663098258942f 0x18250dc0d50499 0x89250ec20103f2) (w 0x10bc3114a1f8166 0x288e15f82f89443 0xa512c08b01e1 0x2354389466f8cde)) (q (w 0x9f246ac479064a 0x24e434f427d8dca 0x1a4402946e58006 0x190a49cc6a30d23) (w 0xba427c4a278a42 0x28ae4e686269453 0x13aa516c3df105d 0x28c62c68a2f8962))) (q (q (w 0x2782497c369125d 0xda423f49e183de 0x16861b585a088ff 0x168a23ec36908f9) (w 0x5405445a386d6 0xe161ae83848153 0xb8a1c0c35d0701 0x6417242e38032)) (q (w 0xb9e00c82e685cb 0xb2a013c013004d 0xd8423c42cb8566 0x16661b1859888f3) (w 0xe0a166c2b30599 0x5c0c0438386ba 0x29e00a80a68303 0x60a0bfc01702fd))))))) (q (q (q (q (q (q (w 0x14444774183802e 0x22ae3eb88aa91df 0x7d2014c0130051 0xae44e841f586d6) (w 0x1bee1b186fa93a3 0xa37cc35d0df1 0x19d4001467b8cf6 0xe33c80028ceb)) (q (w 0x14a33cc68f00a5 0x1a4c029468b8d16 0x1a3e368820c80a7 0x832349c6d50419) (w 0x1b5c10646d18da6 0xc963808324841b 0x1a2a353c7310d4d 0x1ccc342468b8e62))) (q (q (w 0x1b4e39986da8d0b 0x1c7a36ac7330dd5 0x1ccc33746d78e66 0x1b6e39989188cdf) (w 0x1bca347c7330d1d 0x1cbc34c46eb8e5e 0x1a8639786a08d33 0x1b1235ec72f0d79)) (q (w 0x1cbc36846c58e5e 0x1a1e39486868da3 0x1ad233ac7290ce9 0x1c6437746b58e32) (w 0xe38c80028ddf 0xc92029c71900a5 0x1b9c34443258e32 0x1a76373869c8d13)))) (q (q (q (w 0x1aba352c6e70d49 0x1b9c35b46af8dce 0x1b0637386c08d6f 0x1b8a365c6e70d95) (w 0x1b9c33d46e38dce 0xb8e15a82e28cf7 0xb9a172c2b505c9 0xd7c17142e7856a)) (q (w 0xb961af82e485c7 0xbb2173c35f05cd 0xd9c17542ed86ce 0xbbe1b382ee85d7) (w 0x1b9e41581a90665 0x1bce30a80e304b9 0x1c063d485490f59 0x96a38cc4b50bad))) (q (q (w 0xf1a38fc61501c6 0xf1a394c353069e 0x28440ea872f86a2 0xe3c33147318e52) (w 0x177a399c4a9094e 0x18542114919897e 0xccc309825a8847 0x27e64fc845701b6)) (q (w 0x19ca519ca070665 0x28d640488310e92 0x19ca51bc5db0785 0x85251cc79f0f36) (w 0x134c0ba4a3b846e 0x28fe0b48192947b 0x17c2520c055040d 0x1de2521c64d0a12))))) (q (q (q (q (w 0x291e3bb8a4584be 0xb9a4bec16912f9 0x24ea524c35f0d2a 0x193c3fa4a4b82d2) (w 0x15fc1994a4d8ca2 0x18dc31d860d0c1e 0x29460af888e949f 0x1242529c53b0b5d)) (q (w 0xde44b882fd0766 0x14242f94a55804a 0x29661b988d694af 0x166252dc0dd0665) (w 0x77429480530e56 0x29763038645049e 0x260a52fc3ed0be1 0x33c5124a618a9a))) (q (q (w 0x298e3eb8a4e944b 0x15b4532c7ef0665 0x183c31d8a678afe 0x7341094a698c6e) (w 0x18ec53482370562 0x1ef449e87c894d7 0x29be4158a4e94db 0x29c60cc84b902b9)) (q (w 0x15b44218a5b01e1 0x4940624a738afe 0x11c446b4a75803e 0x210c5274a7788d6) (w 0x29ee2bb863a94f3 0xb9253ec177031d 0x1d4a53fc6790dd6 0x16343224a81812e)))) (q (q (q (w 0x14342fb4a838bce 0x243a543c3ed150b 0xb7c17b490f8bd2 0x161c26c84f90576) (w 0x12f42d785ad0a76 0xaec31584d89513 0xb7c1ea82f70bbe 0x2a2e1d385de87ab)) (q (w 0x141425e822f12da 0xde42828a8892db 0x1934543875f0ede 0x2a263278769045e) (w 0x1daa546c5890db5 0x2a1c3af8a891322 0x8bc450822f0eda 0x2a3e44b82149513))) (q (q (w 0x2a22548c22f09c6 0x2a261178a911312 0x1d9a548c4e3030d 0x181c1398a89121e) (w 0x1944327875b0ed2 0x14ec31d4a898eb2 0x1da41bc85af1527 0x17d41f6875f07d6)) (q (w 0xdbc53b4a95845e 0x26242664a9786f6 0x1db43b582bf0962 0x2a663b785090a1e) (w 0x17d41f6875f152a 0x132a54ac22f0be6 0x1dac2588a931312 0x100c28685130eda)))))) (q (q (q (q (q (w 0x2a6e2f985f50902 0x2a4c4c4c9891305 0x2a761b684aa9527 0x2a7e30382731505) (w 0x2a4c3b588c90eda 0x2a6c3b483fb0ebe 0x1d7c54c822f0bea 0x17d454d876907f6)) (q (w 0x84a549c22f0be6 0x2a4c535863b147a 0x8bc54485f3152a 0x9cc1494a898eb2) (w 0x2a5621687029527 0x15344f34a99884e 0x2a8615d84cc9537 0x13f40f9c1f30b41))) (q (q (w 0x25c3bf45a189f2 0x2a961d383da9547 0x26ca553c15f1325 0x2aae3c48aa9845e) (w 0x2ab63278297024e 0x2ab2557c6071505 0x243a4d6c22f135a 0x2a9c4d64aad8c0e)) (q (w 0xf542fb49ad9512 0x1fbc25e850512da 0x8bc54387eb06f2 0xbf21eaca4d0ca2) (w 0xde41ea87f7057e 0x19441178a870fd6 0x943f543d5949a 0x8bc3288a8707aa)))) (q (q (q (w 0x25b64cd89c087ab 0xf543f9890f04da 0xf561178a4d0ca2 0x266e11780b311c1) (w 0x1fcc553c46d0c85 0x1fe42f3858d1336 0x26b4526860707aa 0xa5a1eac6511512)) (q (w 0x25fc051822504da 0x49c11782150116 0xf543e787dd1337 0xf5632786511512) (w 0x25c24d6c9b30f1d 0x49c11782150116 0x8bc4d64a4d90ce 0xf5632683d5135b))) (q (q (w 0x1e22558c127052d 0x2ace14b81271366 0x2a8a55ac1270f11 0x9cc55983fb131a) (w 0x264c2fa815f042a 0x5a42654aa3845e 0x181c139890e956f 0x2a265518a889573)) (q (w 0x28f631d8a3d1325 0x2a2411785f314c6 0x2a8e04280f29513 0x28f61178a3d0be5) (w 0xf561ea8a8914d6 0x15fc535c83f0665 0x2aee5368a898aee 0x1c1255ec67b0e15))))) (q (q (q (q (w 0x19e255fc3830cda 0xf32560c27504ee 0xf44dc4ac385ca 0x183c562c3331373) (w 0x161c27c4ac78c1a 0x4c0604ac985be 0x20fc4844acb802a 0x15dc2b6857f0c6e)) (q (w 0x2b3605182289213 0x14ec45c4acf82ee 0xa1c4e24ad18c76 0x8cc569c2b1055a) (w 0x2b5613982968467 0x1fc44258ad7824e 0x28f256cc6510c9e 0x1f643b28ad914de))) (q (q (w 0x9cc4b343d587aa 0x18342b58638947b 0x2b6651e87ca94df 0x2b1c31c809714e5) (w 0x5dc27d4a739086 0x2b1e265818b095e 0x82256dc5e910bd 0x57c0e981d700e6)) (q (w 0x5dc0c2818b0362 0x29ce53987908413 0x2b760c1866f0d85 0x29ce3f28a7315b1) (w 0x227a56cc1750431 0x26cc3c84adf8076 0x141c26c4ae18456 0x2b843fe4ae385a2)))) (q (q (q (w 0x84a539ca7315cb 0x52a573c22b02ea 0xb44232414b9086 0x2ba613d864688cb) (w 0x2bae2c4853d0b55 0x2bb62d684870c91 0x2bbe113829f0451 0x2bc61cd8427076d)) (q (w 0x2bce29e84b30995 0x2bd62c685e70c85 0x60a1eac3d514e5 0x2aa43c94a738d8a) (w 0x2be604b879295ef 0xa62542c3fb1509 0x9b43224afb824e 0x2bfe14381fa95fb))) (q (q (w 0x25c2580c2bf11f1 0xb8417c4b03824e 0xf5457b887c960b 0x2c1e4d9877487ab) (w 0x2c1a584c0970ee9 0x183431c4b0b845e 0x37410c8333039e 0x1e8407880f7007a)) (q (w 0x2c3e3d08332961b 0xf54588cb0b0f5d 0x247648e84de87ab 0x1b6a589c42d0599) (w 0x2bcc2688b15858a 0x58c0b5866e962f 0x2bcc58a897a9633 0x16443224b159632)))))))) (q (q (q (q (q (q (q (w 0x2a3258dc60704f2 0x2a362d785ab06e6 0x2a342a085530db5 0x12d44f985d6963b) (w 0x11c45744b1f82c6 0x1a8c0544b218c0e 0x2fc53a8b238d22 0x2c9e1058b1e964b)) (q (w 0x2ca615b82b90bad 0x2cae1b183610c85 0x191a596c6b1025d 0xb32597c0fd01fe) (w 0x41c5744b31867e 0x1b940544ae98c0e 0x932599c3990dcb 0x82c0b0814f04d6))) (q (q (w 0x109c2358412966b 0x2bc458a4b378736 0x234593866e9673 0x103c1db4b3b9672) (w 0xcfc4784b3d8736 0x1b6c38b8479133e 0x47408380be967f 0x2d0e09182969683)) (q (w 0x181c5978ae9017d 0x2d1e06a8a5c968b 0x2ca65948acb0ce5 0xa4a5a4c57d0c71) (w 0x2a40604b4b84de 0x1ba435182cd003a 0x2d36565868b0d22 0x2d3e41886531079)))) (q (q (q (w 0x2d4608e82710529 0x9345a9c1550315 0x289c36d4b5581aa 0x122424282b30b5e) (w 0x2cac1db83b9085a 0x2cd45aa4a2795e2 0x2a4060801d0ce6 0x3541cc86910d46)) (q (w 0x2c7413585d50d52 0x2bc43468a27056e 0x2cac58d868b0db2 0x17845658b450c0e) (w 0x267c58988f0944f 0x1ba43468b39164a 0x744b88acb0d16 0xacc1dc4b13818a))) (q (q (w 0x289c5894b1d856e 0x2d143038b2b164b 0x2ce62f08b1b163a 0x2c5425a839b0bad) (w 0x2cf423c4b15963a 0x2b2c58d8b2c96ab 0x17845a286071656 0x23c458a8b3096af)) (q (w 0x2c74054866f133e 0x1a8c34586e90d1a 0x82c3374b158d22 0x31400e8b151663) (w 0x2ce45ab80bf12e2 0x181c5958b1b0d1a 0x178458e8b451596 0x1b6c2938642962b))))) (q (q (q (q (w 0xedc2eb842d090a 0x2ce65788b1d1656 0x1e3c5abc22b1365 0x1b6a5adc65516b3) (w 0x25ec16284cb0a8a 0x5ec3fc895b0fee 0x9340ae826b02ee 0x1fcc59a8b1d16a6)) (q (w 0x743378b5b0fd6 0x35405489630182 0x2c7459c85d10732 0x1aa434586d915e2) (w 0x2b2c34886a30d1a 0x17845a286071656 0x190c2c98ac2966b 0xb0416486db169a))) (q (q (w 0xee4337842d090a 0x2cd42ea820b076e 0x2cac34686790dd6 0x2c745a28acb0c0e) (w 0x6ea561c5e115e2 0xd04135867102c2 0x19dc36c82c70686 0x35435586ad0d4e)) (q (w 0xedc2ea8a5d048e 0x165c0ee85950776 0x9e43238645090a 0x2b2c3038b2b1586) (w 0x17845788b1d168a 0xb1e25986da84d7 0x175c32184e505c9 0x2a41cc846d079a)))) (q (q (q (w 0x19e437586910d46 0x1a3459883439656 0x1a9e58e86071656 0x2a434f86a901a9) (w 0x19ec54a46ab95e2 0x93c2ea820b076e 0x2ab40ee85950d56 0x7435382790c8a)) (q (w 0x9ac4b880bf018a 0x2b2c3038b2b15e2 0x7762f08b1d168a 0x9ae32b865510cd) (w 0x1a9e3fa86530ff5 0x2c540ee86ab84d6 0x1b66361818283bb 0x59c1dd83450ac5))) (q (q (w 0x1b5c58c866f0022 0x16340a68b1d0db2 0x6442d681930a42 0x1b40238acb0b5e) (w 0x1aac54ac01f018a 0x2cfa0eec1dd14ea 0x19a434686910902 0x17b42d28b1b0b12)) (q (w 0x1aae2f086071656 0x23c41db833f086d 0x1c3438b84790732 0x1c3659e868b0d22) (w 0x10de33b870f086d 0xe6447883b7067e 0xcfc1dc4ac3963a 0x17545a34b15876e)))))) (q (q (q (q (q (w 0x1c4c35486db162a 0x165c2ca8ac308f2 0x2cf43558ad70e1a 0x9cc32386451686) (w 0x2d1458e81dd051e 0x17843038b2b1596 0xdcc216848a83bb 0x4400e81928d57)) (q (w 0x2cd658a86da9663 0x16aa0a9c1530315 0x7842d64b3993b2 0x941bc8191167f) (w 0x6740bc815c968f 0x16bc1a083ba82f3 0x19c25adc373085a 0xb3425985d70416))) (q (q (w 0x2c741dc8b150db6 0xe640544b5d95e2 0x2d7430486da96bf 0x1ba43518b5f162a) (w 0x1a2c34686910cf2 0x123a5aecaf1163a 0xa5a5b0c35d06c2 0x1c641664b6384de)) (q (w 0x19ec3748b658416 0x19ba5b3c7030cda 0x49c5b04b6982c6 0x2db62be886e96d7) (w 0x16ba5b7c01d0189 0x24e45af4b718702 0x2b2c05f829704de 0xce419b83ba9273)))) (q (q (q (w 0xa5a5b9c5af16bf 0x16b25bac271023a 0x3125bbc35d06c6 0x7741ea4b798246) (w 0x2dee0af821883bb 0x2dfe00f8b7d8326 0x2df25c0c22b0429 0x73c07b4b83817a)) (q (w 0x2e163bd82190f6a 0xacc19088f90b31 0x1a34029866f0e56 0x5400980c2970f) (w 0x2e1e5938b869713 0x12325c5c0a90185 0x2e043344b8d884e 0x2e3e24085ed0b4a))) (q (q (w 0x91411f893b14b9 0x15bc0dd81bf0fee 0x181c595853b170a 0xc410c815f0bc2) (w 0x1dec07880cf01ee 0xccc23287f6847f 0xa3432281db170e 0x214114826d0222)) (q (w 0x18e42ec860d0c1e 0x940bb87eb047e 0x3c40af81930316 0x1dec3f786690432) (w 0x2cac046808b0bda 0x63a11fc5e10c0e 0x1cfc11f428d804a 0x242a11fc08b1702))))) (q (q (q (q (w 0x2e1e31c8a5d807a 0x1fbc5c287b501ee 0x2dfc11f4b858ef6 0x17845908ad7171e) (w 0x64a11fc08b0902 0x86414b815f017a 0x22c5c8c273171f 0x12f457183329727)) (q (w 0x1fe406e8a6f0a76 0x6640bd81750376 0x2e560af81b30fde 0x1a340c1827b1505) (w 0x1fac5ca866f0d86 0x57c018898d0316 0x86439f80f701e2 0x181c3bd87e9170a))) (q (q (w 0x2cac0458b931702 0x2dfc2f08b1b0c0e 0x2f414b4b7f8116 0x5cc4314b858326) (w 0x15dc5c34b938f86 0x219c3c487c301ee 0x3744a14b879066 0x3c401e81cf0c72)) (q (w 0x1e3c41f87c901ee 0x1a9a4a1cb870ca6 0x9ac10c8943147a 0x22c046823f16fe) (w 0x6fa0eec3d503ba 0xc40e7875704be 0x86407b853b02be 0x10da11fc75b0c72)))) (q (q (q (w 0x2cf41db826b962a 0x1a9e0a68182886f 0x250e0c981910d8a 0x1c3423c89330e2a) (w 0x2cbc3238b3d1586 0x9cc2f08607052e 0x8fc52e80f6970f 0x1d5c3a98b870116)) (q (w 0x191458d8a3d0b12 0x16943348481153e 0x1d8c3b087350bda 0x9cc14786070bc2) (w 0x183c3b18ac4847f 0x1d4c2bb86390c1a 0x8fc3b78a3d0eae 0x2a341bf868c847f))) (q (q (w 0x2d5c3a94a5d8b5e 0x57c0c54a8d8eb6 0x88c1098177158b 0x242a5c3c26d0456) (w 0x8fc546490b8ec6 0x6420eec3d503ba 0xe04012898d0d4e 0x2b0433e86c50e16)) (q (w 0x7c5bc423f84ee 0x2d7c2c6823e8d4f 0x2a3613a85af0b56 0x82401e8aa30451) (w 0x2a8e0af898c8413 0x15343ef82cd123a 0xaec59882090f66 0x1f8436d839b0772))))))) (q (q (q (q (q (q (w 0x1c34321858d0b12 0x16942f087d10ef2 0x17e439e87d50d1a 0x183c3068333066a) (w 0x2a343eb853b0c72 0x9d413b8ac10dda 0xa3c3ea873d04da 0x181432342098d4e)) (q (w 0x1644346870d0db6 0x16bc2d58b5f0b12 0x16443864a8d8bc2 0x18e42fc86470c8a) (w 0xa5c08e8a8d0a76 0x169433484810412 0x1f543e8873d0bda 0x82635385e1051e))) (q (q (w 0x25ec16282c70995 0x15bc3d987df02d2 0x1f543e8853b0aee 0x1b440a8818a858f) (w 0x17e4114834302ee 0x2b0434682c70c72 0xa5c136827504ee 0x28c57887d50e7a)) (q (w 0x25c44bf87e30d4e 0x1f8c32987dd024e 0x2b02104c5e10412 0x26dc5c242c78ce2) (w 0x8640af8759010a 0x22c3bc80f10116 0x2fa104c7590412 0x26de08f8343820a)))) (q (q (q (w 0x2a363ea873d04f9 0x62c5cac15f1349 0x1f3c54681df172f 0x2e6611582a8951b) (w 0x1f7453a89b71519 0x29da4dbc7cf0cae 0x191c1998589066a 0x17e4306860f0c8a)) (q (w 0x1f5c52e853b0c72 0x2a363ea87d10e7a 0x19142d585f913b1 0x2e760b184ca9737) (w 0xee433d86ed059a 0x169c38186fd003a 0x295406285cb0b9a 0x47c323848f0d56))) (q (q (w 0x16242c88a8d08e2 0x1f543e8873d1736 0x26dc2f08af114ea 0x195c3ee86550fc6) (w 0x1aae3ac82090f9e 0x1aac4dbc08b1701 0xf540ee82090f9e 0x82653487b483bb)) (q (w 0x2c745898127144d 0x2d143038b2b152a 0x25c2355c5e11636 0x16bc5af8381165a) (w 0x289e565867d0e16 0x11e42c483991669 0x2cac3238645167a 0x14ec5134a55963a))))) (q (q (q (q (w 0x1aac52a82730c76 0x2a5433e871b0d1a 0x2cac5a28acb1636 0x64a355c5e10c0e) (w 0x2345bf471b803e 0xfa43f946ab8d56 0x1f242b787c494d3 0x2c4e1c784aa951b)) (q (w 0x2db259ac5e51259 0xcc0dd4b6d8aee 0x1c0c3468689032e 0x2b2c2138a750db6) (w 0x1b140c1818a96ff 0x191c13c85990e4e 0xedc5bf84370c86 0xb242e884b50966))) (q (q (w 0x25ec49d84cb058a 0x2d143038b2b02d2 0x24f2393c5e1163a 0x29aa49ec86f106e) (w 0x29b25bfc56f0af6 0x24f429d89090e4e 0x18dc306860f16fe 0x7840c547278c76)) (q (w 0x2e7e13c86451737 0x15d43fd4ba18c0e 0x28f45c08ba394ca 0x2424306860f14da) (w 0x1c9c31d808b0c6e 0x24265bf893c8e4f 0x24f6306860f14c9 0x18ca355c6ab0e4d)))) (q (q (q (w 0x22941e647278ade 0xba418187db095a 0x1744563850105be 0x1f842c387d302ee) (w 0x16ac4c6818b0996 0x1f8c3ef816915a2 0x14ec2ba857b0f66 0x178431d8a630696)) (q (w 0x1764306860f0666 0xf5435587d70c6e 0x12ac3b4430383ba 0x1ac323846714ee) (w 0x16bc0c98b870696 0x1cd43ae85a50b06 0x18ec29d86070ec2 0x293c5d086370c1a))) (q (q (w 0x1dac0b48aeb0ec6 0xcd42ba857b0ede 0x1d5c51e875b1216 0x17843b18637149e) (w 0x77418187590c76 0x58c33841dd87aa 0x1aae33c816b0607 0x263426883370701)) (q (w 0x47434587050d56 0xa5c5a185af0902 0x17b414782730cd2 0xcca355c5e11636) (w 0x103452e48a59056 0x195c4258b21114a 0x214458d86ab0fe2 0x1d142bb857f0ada)))))) (q (q (q (q (q (w 0x178429d8829100a 0x29b637686788d57 0x2cc41b9837f0596 0x214459085af131a) (w 0x134432b86551096 0x28f40b487f11742 0x20a43a286ab0f7e 0x2972355c53b0bc2)) (q (w 0x212c58d8ad19642 0x103451e87f10cae 0x15ec3df8851114a 0x2134537857d0ade) (w 0x20143a2853b0d56 0x2292355c5e11052 0x25ca4dcc7851372 0x7c53b86470456))) (q (q (w 0x2bac0c5819302ee 0x181c41488050e8a 0x9b45cc49739636 0x17845ca8972970f) (w 0x183430789b892e7 0x272c40c49b98c72 0x213a5d2c2bb05a2 0x19e4283867102f6)) (q (w 0x263400e801f1032 0x13640af818b0326 0x2c6c5908ba5123a 0x195c4258973109a) (w 0x26e43df8a3d0fe2 0x20a440287450fb2 0x229419a85d90bc2 0x26e631c860d0c1e)))) (q (q (q (w 0x24a432a8ad70fe1 0x1f6435589b910a2 0x26e651e87be8d57 0x29b256bc82b149e) (w 0x7400f82cb04f6 0x64c4c684d10c8e 0x212c25584671636 0x15ec426816912e6)) (q (w 0x1efc45283350696 0x18dc527860d0c1e 0x14ec414882b0e8a 0x1fc430385e10c76) (w 0x18da4b9c76515ae 0x159c4528a4f8c1e 0x18ec4b988510aea 0x7743ec87650d56))) (q (q (w 0x25c10c41dd87aa 0x25ce42383328d57 0x16ac58b81e10d19 0x1a341c08b3e94db) (w 0x29b42a586db0e0e 0x26340c58193003e 0x26ae4d5838094db 0x2b5e2d585af03c2)) (q (w 0x198a59fc15f0d55 0xf542f685a5051e 0x14f44454ba583ba 0x2af41c04ba78a96) (w 0x2eae0b986aa9753 0x16bc33983771115 0x2c6c0b58163174e 0x2bac5368aeb0bc2))))) (q (q (q (q (w 0x29b64db8b4486ef 0x2bcc58b854b0db5 0x2345938670975b 0x175c1058182975f) (w 0x1314364858d0316 0xee40298643098e 0x181c54a870d144e 0x26dc1cd85e11636)) (q (w 0x17b4330848106ee 0x169442288130ea2 0x178453643778ffe 0x1f9c3ff837714db) (w 0x2e1c151821286ef 0x1a44346871714aa 0x181c58d8a950902 0x5cc44786610bc2))) (q (q (w 0x17b4536837710e6 0x16943f388450ea2 0x178c27443778ffe 0x2ece05e84909763) (w 0x1dcc42a8ba506ed 0x2dca1bbc3d503ba 0x2b3c0c84b738aa6 0x2e0e0458b82974b)) (q (w 0xb143468b3b15ad 0x78400f85c50b96 0x62c0c984cb09a2 0x15340b485ab131a) (w 0x2cc44b882cc9677 0x1c0c1cd83b9165a 0x19f451386e90a82 0x2c6c54a84810d16)))) (q (q (q (w 0x17b45b986610bc2 0x204c4228b3b0b4a 0x29b43ff89b70ea2 0xddc3e68a3d0ffe) (w 0x7743b988550fce 0xf41ac437787aa 0x9bc00e8b5c944f 0x25fc14b8971018a)) (q (w 0x2e1a137ca75024e 0x14843e6864503fe 0x1c0c25984cb0a8a 0x2114409897b058a) (w 0x19f43468b190c0e 0x29b642288130ea2 0x9e432281e1172d 0x9bc3ff860714da))) (q (q (w 0x1d445788a750bc2 0x1c4a536c87b108a 0x2b0c0c584791632 0x2cf438681e10b2a) (w 0x181c13986470c8a 0x197c3ff86a70bc2 0x204c3a88a6d10d6 0x8a2536c87b108a)) (q (w 0x2cee0bb8ac3810a 0x1c0a5aec1830321 0x1334304860b058a 0x19c425a8163164e) (w 0x2d8a304c67d0cf2 0x2b14108460b824e 0x9e4322822b03c2 0x182430587ff0c0e))))))))) (q (q (q (q (q (q (q (q (w 0x22c42288130ea2 0x257c5a14b63811a 0x257c57787fe92bf 0x64406181770146) (w 0x17845b1801f024a 0x7840c8495f8ee6 0xa5c3228609017a 0x178430382731686)) (q (w 0x257c435865f0ffe 0x204c3a88a6d011a 0x257e43d8773108a 0x1ffc536caf91701) (w 0x21143a885e104de 0x1e4c5d587cc84df 0x21ac32f87ff147a 0x9be43d877304de))) (q (q (w 0xa640b9825f0f99 0x2bbe3b981270432 0x22c5778b810ffd 0x197c5c887fe95df) (w 0x9bc0458aef10d6 0x21ec3b9895f10e6 0x257e386864684df 0x9ba577c5e11689)) (q (w 0x2c825b1c77316ea 0x1ffc32f886b0bc2 0xddc43d826f16c6 0xf540ee88550fce) (w 0x64c0a6819084df 0x21825b1c67106ef 0x2ca25b9c5871452 0x742eb87030976)))) (q (q (q (w 0x24e411e867d0486 0x182c5788297018a 0x2dd45ad812715f6 0x5ac0c942438d4e) (w 0x90c4af4939803a 0x17843038b1b04e6 0x211440987510d4e 0x1dcc3f3887b16ea)) (q (w 0x2f412f82988487 0x57c0b981930f9a 0x257e04587730432 0x2c6c1398b430c11) (w 0x2344af88730bc2 0x211440987510486 0x1dcc3f3887b16ea 0x6dc1a380328487))) (q (q (w 0xd1e0b081990372 0x1a8c4bf8ab90151 0x191c35386910e1a 0x209a4afc60704e6) (w 0x21ac01284ab071e 0x257c0f0860b0322 0x9cc323864508ce 0x21143a885e10c0e)) (q (w 0x9bc12187730fce 0x90e1ea81dd10aa 0x90a305c2e309d9 0x7743b987e716ea) (w 0x257e5d280c28487 0x2df2594c1230cf1 0x2e3c3b94b5b804a 0x1f9c12182730116))))) (q (q (q (q (w 0x8ac156424383ba 0x2a544098b24971f 0x2c962f08b1b108a 0x29545c7c26d171d) (w 0x1a3430387ff164a 0x2c6c54a86910e2e 0x295642287510bc2 0x5c254ac22b0421)) (q (w 0x26dc3ff4b258d72 0xfa44134a5594aa 0x11dc01284a910c2 0x191c43580c308ce) (w 0x9ec5748b21165e 0x21ec2f0860714aa 0x25a252ac77310aa 0x2bfc1564969803a))) (q (q (w 0x226a57fc22b0562 0x9b44f8864708ce 0x1ffc4238afe9137 0x7743f3824314aa) (w 0x2c320eec26f07aa 0x2a2121c795012e 0x24cc5bc426f91e2 0x19a432384810e1a)) (q (w 0x181c58d827315de 0x1ce43cf85ed0bc2 0x28e2499c28f0f5a 0x6dc09181970332) (w 0x57c12f8b750532 0x3dc10c87950062 0x22c0468775161a 0x1d543d887391266)))) (q (q (q (w 0x1e645ab87749267 0x90a499c9331473 0x9cc14a877504be 0x194c3cc87a7024e) (w 0x1d543d889330caa 0x259c3ca42438f46 0x183c58782730afe 0x24ce31d86370c1a)) (q (w 0x12ac3d3846b15a1 0xd2c5c7864708ce 0x1834307853b161e 0x1ce43cf86370c76) (w 0x178458d86070f36 0x90c3d889330f32 0x159c3078b0e8697 0x1eb431d86370aea))) (q (q (w 0x90e12187b10696 0x1e5a1a5c3a50bbd 0x90e1ea81dd0486 0x20d4405874b11ad) (w 0x1cec3db88d687ab 0x2c7446b49338f76 0x1af40b84a559596 0x64c00b814d0cf2)) (q (w 0x295404680bd0322 0x153c29f842b16ee 0x2d2c31286270aa2 0x254c5ba82990246) (w 0x1efa568c2610c02 0x18942a88b0d9756 0x18044a9884d0f0a 0x136a5bacad104c2)))))) (q (q (q (q (q (w 0x16ba5bcc4bd0a0e 0x7400f8b919752 0x1b6a5cbc971018a 0x4bc59686b30b16) (w 0x2ed604b877a974b 0x17142e882c916cd 0x132c579898309a2 0x10cc5da821902be)) (q (w 0x1fdc2a486230856 0x1cfc3f487ed0c02 0xe0400e8abc8b8b 0x2e9407d89630182) (w 0x2ede2d785ab00da 0x1ed43bd8bab0b89 0x12d45ce45c584c6 0x2e2458e8b96973b))) (q (q (w 0x12cc4454b97973a 0xecc26482b91773 0x2e745c48b97011a 0xd741b185a8972f) (w 0x10ac2198b971777 0x18042a48623085e 0x2ef64d585ae972f 0x25c40628aef003e)) (q (w 0x26dc2f08b1b1712 0x1804311842f0866 0xb325dfcb97106a 0x25c406283bb003a) (w 0x19b437489b71783 0xeda5e1c80b106a 0x2f1e1cd8bc5936e 0x153c29f86211786)))) (q (q (q (w 0x2eda5dfcb97177e 0x2f0e5ce8acb163a 0x10ac2198bbb136e 0x18042a48623085e) (w 0x2f2e03685ae9793 0x2c6c5978bcd965a 0x1804311842f0bc2 0xb325e7c74b106a)) (q (w 0x26dc1dd4bd19662 0x4941ea8b4717a2 0x20d433686e9023e 0x16340c14bd39016) (w 0x6440c985ad029a 0x2cbc596801f00da 0x1b2c5e985e11636 0x1d2c40588350e06))) (q (q (w 0x153c29f8621178e 0x18045df8bc9179e 0x25c45c48b90829b 0x2efe062801f003a) (w 0x2ef40828101049d 0x12ec0cf852b0b16 0x25c45c48bbf0416 0x67e062801f017e)) (q (w 0x67c36d870716e1 0x67e062801f12e2 0x162e2d7898d0701 0x2c7457889fd1781) (w 0xadc15983b493fb 0x1ae40b8898c977b 0x1ba45e846b98cd6 0x2d1e46b866d168e))))) (q (q (q (q (w 0x2efe1ae83610915 0x2b2c1dd8af1168d 0x1dda5a3cbbf177a 0x2e041098173012e) (w 0x3e41274bc78456 0x14a41058bc981fa 0x2b2c2d58bb7174a 0x2cc435c4ba59776)) (q (w 0x1ae600f837717a2 0x2ede219854f0c45 0x98c2e28bc70299 0x27f408f8b46829b) (w 0xaa22e2cbbf14ea 0x8ac4fec2110396 0x2c745db819e968f 0x1804311842b1776))) (q (q (w 0x2d1e1368b46833f 0x2e745dccbb90991 0x2f3e3f4873f0fee 0x1b42d6858d0db1) (w 0x7c06283770322 0x178458d8aef07aa 0x1b6658e88350db6 0x1ed45e9cbab0ef5)) (q (w 0x2f5e04b878897ab 0x2a408281010491 0xb341dc88f10baa 0x1c0c33686a50dd2) (w 0x2f52080c01d163a 0x1b6636c8bd5978e 0x33c1058b470491 0x1c0c07b80f10cf6)))) (q (q (q (w 0x1e2c405874b0f8a 0x2345ea87f7106a 0x14fc21586d90116 0x254c31286270aa2) (w 0x5363008bb7029a 0x186436cc4810cc1 0x19ca5a3c5a50bda 0x1d14062801d003e)) (q (w 0x2bbc5e68829100a 0x178458d88290e8a 0x1bfe37f8434979b 0x8ac1548a131389) (w 0x2f32509c82b04da 0x2d1e2a48b47173a 0xbe25e6c5890c89 0x2f1c4264bd5804a))) (q (q (w 0x98c3f88b4717b3 0x8ac4f889fc968f 0x1e1404589fd806e 0x22c07b882b0f7e) (w 0x1fc41318785168e 0x15442a48bd8968f 0x1fc45a386010c4a 0x5361218b75029a)) (q (w 0x1f225a3cbd70431 0x48c14c4bdb9756 0x1d2440488d697bb 0x2f861308a9297bf) (w 0x2c662598b190995 0x7458c82cd04dd 0x2fc06286d50d42 0x2cb4346867912e2))))))) (q (q (q (q (q (q (w 0x9e42ca86449633 0x2bbc2f08b1917c7 0x1b0c2c981829633 0x175c122866f0a56) (w 0x12cc49c84c9075a 0x7c59f8192848b 0x1cfc3f487ed1632 0x265c5e74b3f8ef6)) (q (w 0x1fb4045808d0766 0xe645b388f0979f 0x314323801d08f2 0x2954097827912e2) (w 0x1c0c35b8aef0bc2 0x19c2389c6db0e26 0x2cc41374be59272 0x64c5f2826f82e2))) (q (q (w 0x1c4c00f80c106ee 0x1c0c37e86a50d82 0x1b065e78aef167e 0x188c217842b0866) (w 0x1cfc3f487ed0c02 0xed259fc2630f6a 0x12043324bcf8736 0xdda5f4c5ed17cf)) (q (w 0x1c0c389867b003e 0xedc1dd839b0592 0x1fac534873297d7 0x104c15f846708e6) (w 0x33c381839b076a 0x23459380f10cf6 0x1fd42f08beb0116 0x1fdc2a1855517d2)))) (q (q (q (w 0x1dec59f86211756 0x17b430c82630f6a 0x1cfc3f487ed0c02 0x29a65d587f68e67) (w 0x2cfe2a385430f6a 0x157c5f4c1670cf5 0x7c1bb819317ca 0x1c8437e87030e26)) (q (w 0x40c06a4beb864a 0x175c0ad824d048e 0x2341d7867b0416 0x2cfc38186af17d6) (w 0xd14215877b0bc2 0x1ccc3128627085e 0x2f843f687e90e7e 0x2f1c431415b8c02))) (q (q (w 0xddc0c882450e67 0x178458c8be3003e 0x2b2c190831f051e 0x2fb65e3886e967f) (w 0x7c1bb8191048a 0x197c2f08b1917c6 0xc7c1478acb167e 0x27f407b4b3f8642)) (q (w 0x20cc3c487c313fb 0x1e3c4fe87c897df 0x2fce32f8bf1907e 0x2cfc5f7c08b17de) (w 0xddc5f28732967f 0x20c437e8713003e 0x2fd658e8acb051e 0x7c1bb8be517d9))))) (q (q (q (q (w 0x197c41e86fd0e26 0xa3c5658b1d17ea 0x2e745c9821897eb 0x20c440486fd0ce2) (w 0x2345f98bf78e92 0x10cc59f8bf50116 0x188c131842f0856 0x258a59fc6010c4a)) (q (w 0x19e45a686a10152 0x29d42e38b2117c6 0x2b2c1db83bb133e 0x21ba5a6c31b063e) (w 0x2e625f9c7c9132e 0x2f1c3e24b9983fe 0x9b45cccb9917f3 0x2fee5f985e10c8a))) (q (q (w 0x2d345f6865f17ad 0x14842a18bfb0116 0x2cfc31082630c02 0x9e40ce824e969b) (w 0x2c8433d88d701aa 0x1abc390855f0592 0x2efc53a8703064a 0x171c1cd834117ea)) (q (w 0x2b2c1db83bb0baa 0x22c5f840d5977a 0x2cdc12089dc833b 0x642120c60108d6) (w 0x2fc600986af802e 0x9045fec7030cf6 0x18042aa85e1164e 0x1c825ffc621177a)))) (q (q (q (w 0x64a600c55f064a 0x2e6414f821102be 0x300419d8491017a 0x2ffc5f985e10482) (w 0x2340458bbd177e 0x98c3108b4d01aa 0x1cca5ffc601167e 0x2ffc5f747338cbe)) (q (w 0x98c3108b4d01aa 0x2fb206acb3f0c02 0x1cce2a385430e66 0x1c0c33d85e1164d) (w 0x1d34407883d169b 0x20c44048b4c97db 0x2d365f6865f0e92 0xd8c32f88091801))) (q (q (w 0x2345a68bfb17e6 0x9325a6cbf50116 0x19ec067820b0332 0x2fac045808d01e2) (w 0x20f43c78bed8e06 0x2fbe147874d101e 0x20c44048bed0f11 0x2d345f7865f0e92)) (q (w 0xd142158733051e 0x2cfc06a8627085e 0x1e1206ac60102b6 0x21340adc1730d56) (w 0x18942a385430f7e 0x1cce3f882610c02 0x103c2f0827313b9 0x19f41a287330e06)))))) (q (q (q (q (q (w 0x2d445ee86250c4e 0x18043f882611696 0x1cce41488050e8a 0x2f645ce89390cdd) (w 0x20143a28a750d1a 0x17845f18b211052 0x2d3604589fc967f 0x1e143df882b167e)) (q (w 0x2fb64f882a8967f 0x9440c83930456 0x191c24280c50036 0x1d1453a867d04f2) (w 0x7fc59088291056 0x2cfc3818393969a 0x10c421487bf0f0a 0x1804312862304c6))) (q (q (w 0x2144414882b100a 0x284c4244b3f8bc2 0x284e321864508da 0x764115803717d9) (w 0x20ac0f0818b02be 0x29dc2aa8bd897db 0x20a4402874517da 0x7fc29087850a76)) (q (w 0x29d25ecc8510f7e 0x2e1c3238bd9169a 0x1efc3c281ff1426 0x2144415860104c6) (w 0x148450987be969b 0xe4a509c6010a8e 0x59c33843939056 0x2e1e5d0816102cf)))) (q (q (q (w 0x29d40c9800d0121 0x1efc5c3867d003e 0x1c0c37e869d0726 0xd1421487851426) (w 0x2c8459f8b4d0c4e 0x1ccc32f884b0bc2 0x1d14402882910a2 0x90c300814d01aa)) (q (w 0x5365f0875a81ab 0x27f21c9cbc70ed5 0x1d4c3ab8763012e 0x60c0c6469d84c6) (w 0xb240b5897a8e67 0x15242a883929427 0x10bc3b4865f0ede 0x180434e86250c4e))) (q (q (w 0x90c06a8765029a 0xee407d8b3281ab 0x2e4415f896312e2 0xe4e5ce89390d4e) (w 0xecc33d89310e05 0x16ac49c8b9d0726 0x1a765d587de8727 0x3dc078803d14b5)) (q (w 0x147c52dc7d7012e 0x1cf4509888b0f66 0x2cfe5ce87d50fa2 0x2cfc04683b31771) (w 0x1f543e8873d173a 0x2cfe311842b0866 0x3c4464b4d8eb2 0x17f42ff84c9076e))))) (q (q (q (q (w 0x172c2e6861f170f 0x2eac3ef8b9d169a 0x1cf413287790f66 0x1f643e787d50fa2) (w 0x90c49a80d50486 0x1ecc5d58778969b 0xa5a5c8c7cf04ca 0x295408e80bf020a)) (q (w 0x35c01b8a0f03b6 0xe6c04b80f701e2 0x1ecc3ea86a7076e 0x2f662f085d69743) (w 0x8341cd83b5098a 0x1cf433d80030e06 0x62a5f6c7d50fa2 0x178458f8bef82ae))) (q (q (w 0x2343ef8bed02c6 0x150c2aa8ba10fb2 0x18843bc8b910fbe 0x1f6412182650c3a) (w 0x2d3406a87cf0eb2 0x2fb613a8292963f 0x235c08e82770529 0x10ac5fdcbed17eb)) (q (w 0x2f743ea87d10e7a 0x150c2aa89e317ff 0x2eac2a387b29807 0x1f641a2877917fe) (w 0x1f7c4f187cf0eb2 0x1f641218b1f1806 0x2d3406a87cf0eb2 0x1b7c5758676963f)))) (q (q (q (w 0x7c2c54b4d84ce 0x2c5c0c987070b17 0x10ac2198b4d02d2 0xa3c3ea87d1085e) (w 0x172c2e68b86962f 0x1cf45ce8b170c46 0x84a58bc7d50fa2 0x2b161158183158a)) (q (w 0x2b140b0858b06ed 0x1c0c36d86cb0e0e 0x16ac2c4858d0b22 0x10bc2158433178e) (w 0x2c5c3ef87d50fa2 0x188c2e68bc48b17 0x28122c5c58b158b 0x197c3ee8b17885e))) (q (q (w 0x1f8c2c58934969b 0x5cc4d2458b969a 0x2e1e3ef87b3169b 0x2cda5e2c5490aa2) (w 0x1b7c33b8af1144a 0x1f543e8877904ce 0x18742ab85430aaa 0xe0c5d983ba944b)) (q (w 0x1b6c3768707059a 0x2f42464bb38dfa 0x7c5d98af108d6 0x6d40c9801d004a) (w 0x1f543e88b870a8e 0x5cc4474b878c42 0xd043d983bb1767 0x28943ef8b870ab6)))))))) (q (q (q (q (q (q (q (w 0x2f143f1865f0fba 0x28962c5828f0c42 0x278a2c5cbc50b15 0x197c3ee8b87885e) (w 0x2c7c512858b0fc6 0x3543ac87d90486 0x1cfc36087b481ab 0x10ac21987ed0fd2)) (q (w 0x188c1308263085e 0x162e12186010c4a 0x1ed42a48bd30fed 0x286a360cad10aa2) (w 0x2dec2664a1b8baa 0x1cdc3be88d6944b 0x1bf425a867095a3 0x2dee3108a92963f))) (q (q (w 0x2faa534c54314d1 0x29a460086fd175e 0x1cfc3bd87b50bc2 0x18045bd87ed0fd2) (w 0x10ac217858b0d82 0x2052534c2430866 0x136c15d851105ee 0x2cec0c54b7b89be)) (q (w 0x25c078821902be 0x2cee5c18a550f02 0x12bc25e8bb11071 0x2dea41cc36306be) (w 0x2cea5bdc35f06ba 0x2d444b3829904da 0x40259dcbdd1696 0x40606280bf12e2)))) (q (q (q (w 0x40404683470ce1 0x1adc34486fd025e 0x66433d46898e06 0x3e4060824b003a) (w 0x1c0c08080fb01fa 0x93408182468497 0x234338820b0332 0x64a081c6fd0496)) (q (w 0x7c0ccc37717d2 0x1cfc38181030d12 0x151c59d87ed0fd2 0x10ac2198a690aae) (w 0x162c3008621085e 0x5e433842478486 0x284c2ea85d1098e 0x92e5de83b70776))) (q (q (w 0x82c0b184b502f1 0x2ef4125808d0ce2 0x5dc1368ac282f3 0x12d45a9815d049e) (w 0x19c4067820b02c6 0x24e4577808b01e2 0x1fb437e873f11ae 0x131c0c9424b977a)) (q (w 0x2d8a126c01f0776 0x92c00f824d011a 0x1fb45de86fd02f2 0x11ac3fa424b8e7e) (w 0x33c20984671626 0xafc04587eb01e2 0x92c1cd83b5076e 0x2eac3fb85430aaa))))) (q (q (q (q (w 0x98c3fd877b0f6a 0x1b04123862704c2 0x90c30080d50b16 0x2f0c1d984c8848f) (w 0x10ac2178b970966 0x2eec30086230866 0x67c5e58ba48497 0x10cc215842f051e)) (q (w 0x104e19086010c46 0x19bc10584bb17b1 0x27f22c5c3210d1a 0x1e2a35bcbc7106e) (w 0x2fe435b86c1978e 0x29a63358b248d6f 0x1ada592c3770326 0x92c2098b3b8116))) (q (q (w 0x18043128263051e 0x3ec4b18b708497 0x2f2c3598707025e 0x10bc58e819f0db6) (w 0x180431184330856 0x57c54a419f9776 0x27f43be441389a2 0x2cea4fec8030f6e)) (q (w 0x67c04583b30826 0x1894131828f0496 0x6420cfc6010c46 0x2c645f1801f048a) (w 0xc7c1478b9d0bc2 0x25c2122cacb0642 0x2c62125c96301f6 0x2b2c190831f051e)))) (q (q (q (w 0xee437782cc952b 0x1bbe0b88b330d7e 0xb8c0c1859309d1 0x2a435186f50d8e) (w 0x2cc41dc88f10ba2 0x29a2377c3210dde 0xc8437782fd1662 0x1bbe0c8819306ee)) (q (w 0x304062806d0bc2 0x2a540238045003e 0x1322122cacb048a 0x23bc3a04a958966) (w 0x1d2439d874b05f2 0x1ada58cc0190026 0x91404583b3152a 0xa3c5958712848b))) (q (q (w 0x1ade2f08b1d1596 0x284c35b80491115 0x1c4e58e8acb173a 0x1afc1bb826f0325) (w 0x1b6c19280c10d3e 0x1adc0248045003e 0x2052137cb1d0e26 0x1eec41a82f711de)) (q (w 0x54a35bc35d06be 0x19c410585d702b2 0x2fcc58c86b70dfa 0x2fdc4fe84130bc2) (w 0x22c04683b3075e 0x10cc0cf824504de 0x188c131842f0856 0xb320a9c6010c4a)))))) (q (q (q (q (q (w 0x1acc374812f0496 0x2c7436d866d0202 0x67e5e3883482b3 0x7409780fb0181) (w 0x1b6c359810102b2 0x3e41244159963a 0xee409785d501fa 0x1b6c08081590d66)) (q (w 0x2cc41dc40f9963a 0x64c0d081711436 0x11c022801f06ee 0x3e436786bf0d5a) (w 0x10ac0cf83250cee 0xa3c3008621085e 0x153c2a885490a7e 0x40d04101963a))) (q (q (w 0x1341258bc9059a 0x1b3c3748bc1025e 0x1b6c192866d0d66 0x5cc26f40018776) (w 0x1363dd88351072 0x19b400086e90d71 0x17541cd82bb009a 0x4042e283b70776)) (q (w 0xa3c3008acb163a 0x15442a4853f0a76 0x152459d40018a9e 0x2faa000c0010aa2) (w 0x40658e8acb051e 0x5661ad8aff1079 0x1804217842b0202 0x4060a985550a86)))) (q (q (q (w 0x1bf40bc8aef14a9 0xe6c1268b1d1596 0xedc2e38b2b076e 0x15542a186010202) (w 0x4bc5c4410182a6 0x19c4021804b8096 0x1bf435985e1164e 0x27f4046828f0db6)) (q (w 0x10bc21581590116 0x155c2aa85430c02 0x28d45898740825f 0x11d45cd871b0c12) (w 0x8f432289dd08ce 0x131426382bf0bae 0x2ff41cd8241076a 0x1784593862713fa))) (q (q (w 0x2342aa8543033a 0x54c2ab808b025e 0x178459581010c02 0x1aa450d41018c02) (w 0x4be5f1858b0d1a 0x740628be31659 0x4be565828f025e 0x304062806d0ddd)) (q (w 0x14940978047003e 0x2bbc58e8acb1802 0x11e2f08b2b0bc2 0x7c1bb81670325) (w 0x2c7456586fd01f2 0x10cc023854702b2 0x1804310842f0856 0x11e0808153051e))))) (q (q (q (q (w 0x14841158afd0559 0xd040268c0101f3 0x98c2e3839b0576 0x11c31383b70776) (w 0x54c29d8601163a 0x1adc41840478202 0x2fcc4fe80f91802 0x40c344404d8bc2)) (q (w 0x12e36d86b30096 0x12c021801f16c5 0x200c57f40438dfa 0x80c020404b901e) (w 0x14441c784650b82 0x20c417b80f7102a 0x20f43c088351072 0x12c021835d06be))) (q (q (w 0xecc02681b30a8e 0x1884217842b0866 0x22c29d828f0c02 0x1d0c57f4043811a) (w 0xcec24880bd164a 0x22c5f98bbd011a 0x12c1208c008097 0x2ef4313826301f2)) (q (w 0x226c431404b8c02 0x2fcc5e38b99106e 0x180431382630096 0x5cc5bd404b8116) (w 0x12c3dd88351072 0x189c1318bf30bc2 0x404023808b0086 0x91c0a9853b0002)))) (q (q (q (w 0x6121860101aa 0x2f94021c20b0e31 0x150c46b84110bc2 0x19e41a288050c02) (w 0x10d2023c7451052 0x2d2c348870f15f6 0x1d144148bdd16a2 0x1c841a2855f0646)) (q (w 0x20a45ee8b4b00a6 0x12e3f88b510e8a 0x12c4b483470cdd 0x189c3468805008e) (w 0x1a2c34186010c4a 0x1d144148bdd1696 0x2dd43f8826116a2 0x11e00082430fe2))) (q (q (w 0x1efc025c22b15a5 0x18043128263009b 0x2f2c06240f99056 0x15440264101803e) (w 0x2bfa026c0f91056 0x11c02688511056 0x606a82430002 0x98c023c04b0ead)) (q (w 0x1544023404d8ec6 0x11e3b186010c4a 0x1340238aff0edd 0x354000814d0ec6) (w 0x2e443ef40018486 0x2ecc3ef40478a92 0x163411f83930d4e 0x119c2f0864704ea))))))) (q (q (q (q (w 0x10bc21587dd0956 0x3541218bb70c46 0x16ac3ea87d10e7a 0x1f643e785af06da) (w 0x19ea026c0010eb2 0x265c38187df173a 0xed4045808d066e 0x187c2fe85ff076e)) (q (w 0x11c2d7804d0b9a 0x1f643ea87d10e7a 0x1f3c13287b30eb2 0x16f2023c0010486) (w 0x35c5078a1d0b3a 0x3dc078803714b6 0x1f7c2a18ba10116 0xdb419d853b1722))) (q (q (w 0x49c21784910c46 0x1ecc3bc87590fae 0x1f7a026c7cf04ca 0x1de43d98bab167e) (w 0x412187590fb2 0xe3c4f9888081f3 0x16740e985bd02be 0x35c5078a1d034e)) (q (w 0x3dc078803714b6 0x14ec3108ba10116 0x1f7c07c85430aaa 0x35402687dd1756) (w 0x1de43ac87d90fae 0x90c3e782650f66 0x11e00080470fc6 0x265c3ef8b9d1119)))) (q (q (w 0xedc1da808b011a 0x187c2fe85ff0c3a 0x9943d980470b9a 0x1f4439e82430f9e) (w 0x43ac87d90faa 0x13601b80f6808f 0x2772025c7d70095 0x12ac23385e1171e)) (w 0x16bc217836d0fba 0x7cc5510c46 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,544757697216916351233210933289),(1,1823994135250518020),(19,9740205143287027277828),(20,193140408490553001469529890820),(33,4501537034272000925731),(35,4462655057415326745462084234354729),(37,9445602262733565460538),(38,8117346603139205333137),(41,14942214005766452543494),(74,120960776315033),(83,152834129723415),(84,152837887868951),(86,927837191018832016),(99,828750302635262088),(106,636367678935021510657431248937),(124,2854794865966208510640390357791926544377528365),(128,4169450571959780933649),(155,8117346601489669456017),(163,1008911880453062808),(165,9445872512800632045688),(173,125908309876820),(191,1324083581899038754),(192,1324114368627277863),(193,1324114368627269666),(204,15089733914611582828550),(238,66498742336049359281422377),(249,131957436268711),(250,1126031864278917307),(253,1085480772847411358),(260,9445872497404179644460),(262,222105241542690),(272,869295894897672342),(281,9445854475309156769952),(289,8117522257818525302908),(293,328785314866995220),(309,20605184107796781495969785073182982164),(318,193137991266184144307630505990),(321,927847638929727632),(326,328785315336847385),(355,193138595802903439317183545348),(357,11953868503918762827780),(358,11953940561512800755716),(369,179226167279687),(370,179227241021511),(371,179227241136199),(373,14362935495),(374,15436677319),(375,15436792007),(385,119989614136314952796913668),(393,8560262142083443769353),(402,14942340130748496445506),(417,283744370790965268),(420,9445818464106203160752),(421,137454121869527),(443,2751750152),(448,12396644407632368042000),(449,12396716465226405969936),(450,12396716473473078755344),(490,564532698138107373520033136656),(493,8523368657784919367830),(512,1121523864054464665),(522,995415928669397190),(529,8191345281055680061594),(539,2515281263158860568163896319819796),(560,1135030266232471708),(562,8892393618949312979145),(564,531478088451285062),(572,12913153249393756520478),(574,123160269373598),(575,123160269340830),(624,8892375604548789969060),(716,13503521126143666995246),(720,8855491125252242292934),(721,131407009308846),(773,98531808194118316653608998),(804,7382745150),(805,40136872591377),(821,1751936541212590084),(822,14352044320389790793794),(823,1769950939722072068),(824,1787965338231554052),(825,193138595101796557928003584004),(826,1805979736741036036),(827,14794766178158820032578),(828,14610172612439680614406),(829,1842008533760000004),(830,15089787958356128956422),(831,120960776315028),(832,3252489),(834,3219725),(835,3285261),(837,14351918195407746891782),(838,14462598659850004201478),(839,216057927589922),(840,14794640053176776130566),(841,219906218287138),(842,12064521930267762491398),(844,3252501),(846,837764648983625786),(848,3252503),(850,3350807),(851,292756517445337105),(852,3219739),(853,1343645),(855,2751528967),(856,10662569380665836568582),(858,3318049),(861,3219749),(862,3252517),(864,106113341882412),(866,3252519),(867,3285287),(869,3350823),(870,3219755),(872,218256950845474),(873,3219773),(874,3219781),(875,3219821),(876,1157563659344281697),(877,14499618272979467206722),(881,3350845),(882,25994340245071138465562628),(883,65894279507321682803384404),(885,3252551),(886,3252549),(889,14698373290),(890,3285319),(892,279806488991789448601098362884),(893,277332120402588647808542720046),(894,14610298737421724516418),(895,262472305979671137239970709570),(896,1080989263283986472),(897,15053020595190753755202),(902,20604981281222446606158029046830727174),(909,22542404493329),(911,14698397883),(915,9445872513900143747292),(916,1067470223769706644),(919,8117526774615312072845),(920,64383048450324653810204820),(921,88859811084654406353043464),(1087,8449599696438547857609),(1089,1013423177534283933),(1090,71333670855769177309012108),(1091,9150634525730375311525),(1092,68726724984891),(1093,262470492037476332791580901380),(1095,1343509),(1096,77380587570812985590685902),(1097,17181909224),(1098,12349390997),(1099,15436546197),(1100,12349391001),(1102,436884902144081945),(1103,71335257271255916770336908),(1104,1507349),(1105,1085495068914892973),(1106,1053962173800874068),(1107,14295531677),(1108,999917878962200774),(1109,1053966022695403578),(1110,1139541013222342862),(1111,16712007896),(1112,1139548160517644445),(1113,1745060),(1114,16779067605),(1115,53332488675360),(1116,7584186471),(1117,139103389237435),(1118,12752191643),(1119,12752191641),(1120,137451705688213),(1121,15369437357),(1122,1745080),(1123,972895731307823254),(1124,1153058409308528824),(1125,1153058409979617464),(1126,1153060609606721693),(1127,1153058409979617496),(1128,8302007727800892760212),(1129,972895731307413573),(1130,2150173131189928875084353894891550),(1131,2150158270771006118235229424582662),(1132,1153058408234655928),(1133,2039956),(1134,16779067541),(1135,12349374617),(1136,15436546198),(1137,17181909208),(1138,101715093749800),(1139,117108324352148),(1140,1153060609606852781),(1141,1507481),(1142,14295449750),(1144,47834460618772),(1145,1153060609606951085),(1146,1044953874698936456),(1147,927842689113833616),(1148,56631627382820),(1149,68725651243067),(1150,118761551593620),(1151,563017030409093165),(1152,68726255222829),(1153,1062977070912282820),(1154,9224299881193157116048),(1155,106115422945430),(1156,9335119983066211024996),(1157,1139548708125474840),(1158,737830399441410366152093483020),(1159,67076719566910),(1160,9335025397028340605076),(1161,9298167914030587977789),(1162,9297996750854388424749),(1163,137451504263341),(1164,137454725931218),(1165,959369535504433300),(1166,9335115476717939490980),(1167,8707908163813708046537),(1168,137451504132253),(1169,9224299881193962446992),(1170,1139548160853287085),(1171,1253524),(1172,9482765981148183789652),(1173,6308741171),(1174,531476438915391510),(1175,15034212507),(1176,61030076817476),(1177,425883413369146834369548369936),(1178,8389492796),(1179,62129655521297),(1180,55528088870917),(1181,59380540940324),(1182,1139548708125802560),(1183,1139543212782469326),(1184,8117540287063797637321),(1185,1787985130246447112),(1186,1085496718383685828),(1187,990912329042010308),(1188,88515048620092),(1189,1085496718383702214),(1190,1040457422299799716),(1191,120960574963908),(1192,8449599696438547857613),(1193,563017031214735420),(1194,1121528813735911608),(1195,9445872508952005689541),(1196,563009333827698724),(1197,1040457422434017446),(1198,118209849376921),(1199,855706471336452104),(1200,67627213692964),(1201,328785314464317460),(1202,128655344099495),(1203,35738289135661),(1204,24741763293189),(1205,8117490725474308169876),(1206,16711663800),(1207,1139547610761887937),(1208,328785314934104084),(1209,1135035763589218428),(1210,118210252177561),(1211,454914145604149268),(1212,454911396825079828),(1213,454910296172298260),(1214,508963389520060457),(1215,436884899660742676),(1216,11207516196),(1217,486444290798067748),(1218,130298906443812),(1219,486445391383535689),(1220,828721711842762825),(1221,50583374045252),(1222,40134926172185),(1223,14429913254),(1224,454910296507842580),(1225,2039972),(1226,2039829),(1227,15369347220),(1228,1581209),(1229,136895707750425),(1230,1581222),(1231,50583374045204),(1232,140754200363201),(1233,139104932921537),(1234,1581220),(1235,136903694819512),(1236,1153058407294894229),(1237,1947311891813782304172406491709446),(1238,16712073328),(1239,2039961),(1240,136903627710648),(1241,1507485),(1242,104463671304228),(1243,1581077),(1244,954857684640211003),(1245,14295695517),(1246,531485236082286662),(1247,4353927053986092474441),(1248,16711663766),(1249,120960776315090),(1250,927847637990088862),(1251,4353895526038982172710),(1252,4353895526037841059875),(1253,4169401049958951755801),(1254,67626139820052),(1255,563003285440184340),(1256,31133492715770148257054724),(1257,68726725025851),(1258,10805772425),(1259,9335020892328396300436),(1260,139104999932013),(1261,8781690636508918784198),(1262,68727396352062),(1263,990894733097410708),(1264,16040427691),(1265,8389361724),(1266,75319298277412),(1267,62129655521353),(1268,9298217482222181187788),(1269,531472590490353686),(1270,67626139820100),(1271,563000536661000252),(1272,113262651236496),(1273,454910297178931221),(1274,6383294111765882896529),(1275,1135030266232471759),(1276,8154420260562701607069),(1277,130300517498972),(1279,2416933),(1280,3726656680788855390229),(1281,2150170652891555898194181360844806),(1282,8389492828),(1283,129205368479917),(1284,1071986469458567338),(1285,72846562344937564032180400),(1286,7969822190145295818900),(1287,837765198806908986),(1288,995408229403304106),(1289,454910294360227845),(1290,72846082666534654119772313),(1291,108308070047826),(1292,129205368479914),(1294,1085480771773636766),(1295,14429962424),(1296,563017030879158357),(1297,454910296508121096),(1298,81370639253572),(1299,71334740861516989100040349),(1300,8781695141208057897161),(1301,563000536660934676),(1302,8191300238461530980438),(1303,531485236082286630),(1304,531486885349728294),(1305,8043708269823541076141),(1307,1130524467246309524),(1308,524328),(1309,16711688340),(1310,4362559533),(1311,55528357437448),(1312,1080961229026328735),(1313,1139547611097522392),(1314,837755296960454701),(1315,837764099160416317),(1316,30830781559934586322026502),(1317,486445391383207977),(1318,616566683377942042966927679513),(1319,140754468700379),(1320,303125),(1321,15905726544),(1322,17614096571487847502423012084151386128),(1323,1153058409979633848),(1324,153825244086824920865670534109678828388358),(1326,2292179709580896290950500717936646),(1327,1153058409375523017),(1328,4169419070954866581540),(1329,9445872497403777884218),(1330,1053962173263904832),(1331,9335119974268373672000),(1332,30225580658762185879633924),(1333,1080992568060772464),(1334,16913014908),(1335,139103993372892),(1336,31132016796082121906356259),(1337,1787985130246430754),(1338,436871705521192977),(1339,2150175607069564678944539306754054),(1340,9445872512799222374520),(1341,1153060609002799277),(1342,91811972677640),(1343,252563344724350988826827685894),(1344,10201767960),(1345,67077793439806),(1346,1121523315909402808),(1347,1121523315238314168),(1348,9335119983066211524720),(1349,16779067607),(1350,9335119948974236925996),(1351,1884344),(1352,11678310503),(1353,4362567739),(1354,59380809375812),(1355,2150175607069675368420030451924998),(1356,123314344747336099095494722),(1357,508962289740226605),(1358,9445746397716004733009),(1359,62129319714875),(1360,108308674134052),(1361,90714608574489),(1362,1040450275608436886),(1363,549504033108009047),(1364,2039965),(1365,16711942240),(1366,53332152926267),(1367,62129319690299),(1368,53330676531225),(1369,1008907475963330585),(1370,1008892082800304153),(1371,486444291670253609),(1372,53332152950843),(1373,9335119983066211024940),(1374,1517749360589324292),(1375,2271892346101135253292025345753104),(1376,14610172622887255670790),(1377,12752044187),(1378,869263454807752789),(1379,71939646596711531455782948),(1380,1044962122310475847),(1381,1677885447),(1382,12752044055),(1383,12751003671),(1384,386269332112023689264839770128),(1385,9445660813377750278304),(1386,4362559520),(1387,18777536178407195485676938898650038278),(1388,15302230164),(1389,136353804124279),(1390,30830043577577799233355780),(1391,584378428267149782079415623825),(1392,16644579448),(1393,8707903660214080610505),(1394,16643981376),(1395,15302402220),(1396,64875145715735),(1397,7584178277),(1398,508967237542461473),(1400,53332421550100),(1401,62129588445220),(1402,67077793439838),(1403,16913473660),(1404,16912654460),(1405,53330676514841),(1407,1153054009584001184),(1408,463926292661215268),(1409,3578997148809330630676),(1410,463918595274473480),(1411,1507368),(1412,1220648),(1413,2039848),(1414,1031440873437167660),(1415,128657491853352),(1416,983080),(1418,46734747738132),(1419,68726725288021),(1421,64878769823791),(1422,5704802324),(1423,2150185511799247512471834858668036),(1424,64877696081951),(1425,25994783020972103023329286),(1427,302093036623936559932040830997),(1428,980472087565787576298069237766),(1429,8188248143),(1430,237708063957665923211175526406),(1431,67078128410655),(1434,544987237797502998),(1435,549492486960750618),(1436,1139548159443083374),(1438,52232909922324),(1440,427877700808679444),(1441,35738288857105),(1442,531457193703317524),(1443,15033729120),(1444,1139548160047939757),(1445,35738154917935),(1446,15369511085),(1447,1157564199972110415),(1448,292766965087592473),(1449,23642251755555),(1450,105784551419031454325391380),(1451,1581213),(1452,16107708528),(1453,81368759738393),(1454,10847144907794727321608),(1455,46734680629268),(1456,6510207008),(1458,53836208575439373411277148594419032068),(1459,11145265872909527110849665386693454354492709453828),(1460,118780688316700323622207492),(1461,53331616079897),(1462,1139541009463378020),(1463,184665178586120197),(1465,623991906020782993120131145814),(1467,925775),(1468,1062976521022021796),(1470,9932447752),(1471,9335119983066950090864),(1472,1581204),(1474,2398355975301543174165),(1475,68725986992188),(1476,2147688455),(1477,10256777032144664076296),(1478,436900847009046560),(1481,1008897032951955500),(1482,1581093),(1485,61026049794084),(1486,59380406231075),(1487,4501537011179907784740),(1489,76473302901278406085574720),(1491,2292182186669900681325678885388292),(1492,1947311891209171793384306454347780),(1493,15369347229),(1494,973055026759360682935169073188),(1497,15369347093),(1498,12886122560),(1499,563017031214604365),(1500,17946626689319117031976529001592176644),(1501,7584186447),(1502,6174711875),(1503,6510313551),(1507,15369510956),(1510,549504033309417534),(1511,50583642480708),(1512,97926681079912863791128601),(1514,328801260268757017),(1515,15033606240),(1517,1080989815187308588),(1518,35738154639377),(1519,4543522223523843111589386278649872),(1520,8389140539),(1523,1157563659343888481),(1526,4362567727),(1527,28040298266659),(1528,335879),(1530,144294678971646624732517042862399854608390),(1533,17614096554156082120668584332379684870),(1536,2271899778577775274351287710793772)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478301,get4 s2478301 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478301 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f8a081c4b3156d 0x1ecc07c812f95fe 0x17ec3ec87d70096 0x406a8243008e) (w 0x3e62a1869c808f 0x3e40a6cbdd17f5 0x1f3c3ea87d10e7a 0x1de4219842b0c4a)) (q (w 0x1f643ac80470c4e 0x19ea07cc0010486 0x235c0ef818b02c2 0xa4c4b48703023a) (w 0x3e43d985470532 0x2f743ea87d10e7a 0x10cc21586250f9e 0x90c3ac80470c4e))) (q (q (w 0x90c2fd80010fb2 0x1ecc2a8812e81f3 0x3e43eb89350096 0x406a8243008e) (w 0x11e25e88a28003 0x2f7a025c0970f19 0x10bc31340d59062 0x4be1d485de81f3)) (q (w 0x12a20a9c2610c49 0x12320acc4ab0616 0x11b44e783cf0172 0x59e21783990bd2) (w 0x2a920bcc5491441 0x26cc3bb419d8166 0x189a0d0c173033f 0x17441da423f8856)))) (q (q (q (w 0x91615f82418992 0x2ada123c17309c1 0x7fc158424d8aae 0xf34564864284df) (w 0x17a4553430b8bd2 0xe4e4d98778868f 0x188c2fe85ff0e05 0x149604f82188827)) (q (w 0x40a2c5c0a50ce5 0x61405641038a8a 0x8c44f88223044a 0x16761c78314815b) (w 0x13a40be869505c5 0x1bac37e45c589d6 0x96a339c2e30c13 0x7ac0d6468981b6))) (q (q (w 0x1a7637882e28d2b 0xf12356c1210529 0xd3416c46b387f2 0x193c31b46b78786) (w 0x176426c46b98896 0x1afe2b7863512ae 0x177a377c64d1125 0xfec2f84713873e)) (q (w 0x1c661f985f48be3 0x19343a0c50f1125 0x105e20b85de8f77 0x1c66117864f0e31) (w 0x1eca41cc60d0c69 0x15342d5488194c6 0x226e17084e8911b 0x132a477c51514bd))))) (q (q (q (q (w 0x273e29d895782be 0x190a4fec37f14b1 0x110c1e14a1b8c0a 0x296626085de946b) (w 0x235a52dc09d0429 0xe641e64a5f8c0a 0x297e3018a5e94c7 0x2a9634586830065)) (q (w 0x1922553c2d709b1 0xe4a564c22304da 0xde42474393845e 0x2bf64e282aa95df) (w 0x2c4e31b85b30c71 0x190a58cc2650525 0x2e542654b258bf6 0x17c628a85f09663))) (q (q (w 0x1002599c5cb0c45 0x109431344018472 0x2cfe05988c69677 0x26fe2f4858d137d) (w 0x2d8e2f3858d1379 0xf325b8c6a1014d 0xde42454b75872e 0x2e0e2a4893496f7)) (q (w 0x235a598c4b11661 0x17da5c7c5910b12 0x26433f4b9187ee 0x14fc2fe8624972f) (w 0x2e8615d83c69733 0x2e9613a827711ad 0x2bf25d7cb330991 0x2bf609d813113e2)))) (q (q (q (w 0x27025d8c10b0449 0x26c5c04bc180fe 0x2f1611788c49787 0x2286450842f12ed) (w 0xa625e4c2bf05ed 0x14142fb4bcb8252 0x9b408d82a897a7 0xd1421486fc97b3)) (q (w 0x189a5efc6270c4a 0x235a5f1c4290bfe 0x2343374be58856 0x2fae2a485aa97d3) (w 0x222a5f9c08b0189 0x12325fbc54302c6 0xe8c4684bf9885e 0x2ff62128ba097f7))) (q (q (w 0x2ffe2fe85470c49 0x2601c3e50bed 0x123a602c3fd07e2 0x16ba603c06b00d2) (w 0x4c40304c0980d6 0x256e4ad87da9817 0x30362cd84c109f5 0x303e2cd84c11451)) (q (w 0x18e2605c13b1815 0x11a608c45b0aea 0x140c48140478a06 0x305636286789827) (w 0x305e33586e90595 0x132a58fc4b3163d 0x17442644c198ba6 0x150c3124c1b8772)))))) (q (q (q (q (q (w 0x18544b94c1d8bfa 0x210c49f4c1f8c22 0x22b642188ac927f 0x11b427485cb0c85) (w 0xcca610c2e10bd2 0x13d417647838f06 0xd9c16e830c89eb 0x2812611c32706ca)) (q (w 0x152449d4c258a92 0x30a613f82aa984f 0x28ba615c1ed0359 0x2b22517c58d0bd2) (w 0x11b4517858d02ee 0xb761a782dc945f 0x2402564c5bb0622 0x184412d4c2d84ca))) (q (q (w 0x30c604b878a985f 0x30ce04582bb11e1 0x9d461ac5970c89 0x16345f54c378bce) (w 0x30ee2a889349873 0xf1a61ec07f0449 0x85a61fc3a300fe 0xf12620c08b02be)) (q (w 0x17341e646b78d6e 0x222a621c46d121e 0xbf2622c2bd0586 0x30745ef4c4786f6) (w 0x271e25889c697bf 0x1242624c0db01e9 0xf7a625c37b0252 0x18ea626c3a70166)))) (q (q (q (w 0x14b45534c4f88b6 0x12f427c85a10656 0x31462b58634954f 0x19ce236846b0ce5) (w 0x972629c27f0445 0xcc438f8c2b9856 0x6b412e4c5581c6 0xe7c42f4c578502)) (q (w 0x15b431a4c5990a6 0x31760d4825c98b7 0x752479c64d11e5 0x33c075824f032a) (w 0x1f961c987e498bf 0xcca60fc613183d 0x1f5c1994c619086 0x31963de833298c7))) (q (q (w 0x2a32633c65514f5 0x15ac5bf4a8d96da 0x2a262b68a8896db 0x303a5bfc56f1825) (w 0x645244c0f8a16 0x11962b884649493 0x2cda571c4bd15c5 0x19642f84b378c0a)) (q (w 0x304e30a8c548be3 0x8fa538c20b14e1 0x1e04568423f8bfe 0x305e1598c1695a3) (w 0x29da339c3610ce5 0xd845014a7786c2 0x162e00a858a9407 0x2e3a4fec35d13f9))))) (q (q (q (q (w 0x17a46214b8f86c6 0x2a5e1b08a969887 0x10da622c2b31889 0xd84386443786c2) (w 0x2b5e5bb8ad68e1b 0x13fa5b3c2b316cd 0x19ca27fc36706d6 0x2c7421b4673856a)) (q (w 0x2b5e00b8ad6886f 0x108a62ac5dd09b1 0x166c29c4c6981be 0x25ca635c1a90ad2) (w 0x4b2636c5790ad2 0x15944b9412d8d62 0x9406146b18ae2 0x155421488d698df))) (q (q (w 0x17ec60e89350c4e 0x1554218862898e3 0x31d605083c698e7 0x286263bc3a31385) (w 0x37c12d4a198a66 0x75263dc61518f3 0x7c0614c7d834e 0x190a640c12518ff)) (q (w 0x18ea641c64703c6 0x10bc1dd4c858ace 0x322615f8c1a990f 0x13a2645c0a91901) (w 0x1be40dd4c8d8ce6 0x323e14082568df3 0x122a648c2a50001 0x181423586430b4e)))) (q (q (q (w 0x32560468a129927 0x1024f4c32b13d1 0x325e07880f500e2 0x326631a83530c6d) (w 0x9d464dc58b017d 0x15242684c9d8522 0x32862fd890e993f 0x21f2651c6111199)) (q (w 0x329643888790a92 0x7460ea89cf03a1 0x273e00482f5182d 0x327a576caed052d) (w 0xa5a60bc16b0592 0x15e40ea4ca78236 0xfac1754ca9943a 0x2e441754cab87f6))) (q (q (w 0x114c31b4b919806 0x114c2554c038c9e 0x1e0a656c657027e 0xcb41978327114e) (w 0x32c6510882b195f 0x2302659c0db01e5 0x176410982190436 0xdac1b384ff09f2)) (q (w 0x1d8c3538c9a9183 0xfa408d8139105e 0xecc4198159094a 0x188c658816b084a) (w 0x30dc49d84c9173a 0x146c65787831056 0xcbc1b28369064e 0x138c401835b065a))))))) (q (q (q (q (q (q (w 0x1e842fd88370962 0x146e11b821282b3 0x326e41985fb1961 0x10943c1813f0955) (w 0xd941b483270c46 0x32d62fd832d065e 0x2a3a65bcb030ec5 0x2f144154a8f845e)) (q (w 0xb447a4cb9930e 0x20aa47ac05907ee 0x20cc47a8cbb9442 0x205c28a84010be2) (w 0x100629d85fb1972 0x1964419809b1975 0x17c61178893042a 0x17c2449c65b1341))) (q (q (w 0x17ec200883b0a12 0x20fc1968a8918da 0x5d44c944018a76 0x24d2200c4010986) (w 0x23d63f785f184ca 0x1ac428787bd1126 0x100441b89090ae6 0x14ec41f832d065e)) (q (w 0xc9c5ab87828803 0x32ca287c32d065e 0x143c47a48938082 0x15cc5b687bd108e) (w 0x143e29d883f065a 0x24ec41d898109fd 0x20dc29d87bd02d2 0x132425784f891eb)))) (q (q (q (w 0x20ac5648817057e 0x62c00d815f114e 0xd9c1b2836b0322 0x16d427f8177106e) (w 0x143c19783270f06 0x14ec41f832d0f42 0x73446045b59076 0xdac41d85b50b7e)) (q (w 0xc9c1308c6306ca 0x17ec3f78625065e 0x143c47a8a8918da 0x14ec41f832d0f42) (w 0x304353858a839b 0xff4417801b0ec6 0x205c61183e90622 0x20cc41589870766))) (q (q (w 0x5ac15d8cb1114e 0x24ec61b84c902be 0x2e7431181cd0962 0xd9419385fb0f06) (w 0x200c1b3835b065e 0x31b43f788370a76 0x1e8428788f51512 0x20da00dc83f065a)) (q (w 0x132a0e6cb951276 0x20ec5ca84f9095e 0x143c41b801b039a 0x6e29d836706d6) (w 0x188c25984291889 0x2e545ce84cb09a2 0x205c3a1835b1066 0x73628585fb196a))))) (q (q (q (q (w 0x211c0e68b311075 0x6c2d987a10a76 0x14020e6c837107e 0x143e55b84af1302) (w 0x16d60b4836706d6 0x20ea460ccad0f05 0x73455d8a4b0b6a 0x1e8429d832d065e)) (q (w 0x143c41d41cd906e 0x14ec1b3836b1276 0xe8c1e3450f906e 0x20ac21280a10b6b) (w 0xaec4c186230f06 0x132c26888170b96 0xc9c49d883b0a16 0x2ee247ac32d065e))) (q (q (w 0x20ac15f84330856 0x205c2fd8623195e 0x200c3a1835b0a16 0x20ea4c3c8f502be) (w 0x58c0b5898702b2 0x2a2463688f502be 0x6c2d9853b065a 0x7343f78837107e)) (q (w 0x143a0acc4010f42 0x20dc0ac87bd02d2 0x32d464d41598f42 0x1ef442385f10fde) (w 0x5642b98b6d09a6 0xcb429d801b0b66 0x2f64246401b907e 0x64a0acc46d121e)))) (q (q (q (w 0x144440b8025172a 0x1ef465a8557106e 0x20ba0e6c65f03fe 0x23044234401989a) (w 0xcbc1b48327039a 0x16f44cc8763065a 0xd9400d836b0cbe 0xda462641cd907e)) (q (w 0x2845c0450f86ce 0x109432a863a8b67 0x59c4db8847133e 0xc9c3c185b31056) (w 0x20fc00d832d065e 0x734419850f105e 0x1e843f789990ec6 0x4a40908c70839b))) (q (q (w 0x1d0c1ad829917da 0xbdc013450f9006 0xb9c0b584c70322 0x2e6c0f086eb0d02) (w 0x150c53b86fd186e 0x12142438a050aaa 0x2774487864508d6 0x1d0c1ad8291024e)) (q (w 0x9e2fd85e11006 0x95a2d9c22d14b5 0x2fe2340c1c101b6 0x20ac2aa854314ee) (w 0x9d434088a71962 0x1d0c013829704da 0x30b43de85fb1006 0xc9c1308c630f06)))))) (q (q (q (q (q (w 0x29d2013c32f065a 0x1a042d98763111e 0x9c094829704da 0x143c1308c630f06) (w 0xc9c61687bd0f42 0x32da013c32d065e 0x1e0c10c808b013a 0x221c196832f064e)) (q (w 0x140c3d08205102e 0x16401388370a22 0x16f4421828f00be 0x20fc1b2836b0cca) (w 0x73430c828f0036 0xc2416c40278902 0x13561e383c309aa 0x249a287c5e50801))) (q (q (w 0x57c4534681813e 0x205c44d883a910f 0x150c41b85110a06 0x1352460c5230a42) (w 0xc9c05088a70746 0xcbc193878309ab 0x17ec3138425065a 0xd9c1b4840091eb)) (q (w 0x285401780c6930f 0x1d8c09c809d045a 0xda44c388c1029a 0x200c3a1835b00b2) (w 0x17ec3138425068a 0x10ac3c1883f1066 0x189431388f51056 0x17ec196832f064e)))) (q (q (q (w 0x127c07a402f8bc2 0x7040e285bd01de 0x6c41f836506d6 0x230610e8088829b) (w 0x53412e82570bb6 0x1a220a6c9b301b6 0x86247ac0db1182 0x318c3c18097029a)) (q (w 0xbc13282610f7a 0x734196832f064e 0x9e42180271066 0xd9c1b483e11151) (w 0x261e0d68258805f 0x1e0c4d0c5b30ec5 0x17c1978986936f 0x28562d98782930f))) (q (q (w 0xcbc1938127136d 0x27c22f49b7865a 0xc9c116821514b6 0x11b42004ac9865a) (w 0x18e421289b7091a 0x6c1b383690c22 0x2ae420049b79066 0xd9c1b489b70fae)) (q (w 0x9c0e688471066 0x2cc62298782936f 0x9cc14b811b0956 0xcbc1b28369064e) (w 0x184431a4bb9865a 0xc9c5dc8c6317b3 0x20fc329832d065e 0x9c42389b70036))))) (q (q (q (q (w 0xc9c50a4027839a 0x18e20e6c32d065e 0x16dc32986111592 0x6c41f836506d6) (w 0x17c02c8204936f 0x2ee604082189593 0x96412d8ac90382 0x1d8c093829704da)) (q (w 0x20cc3f78611136e 0x16ec2db86550ca6 0x6c41f836506d6 0x2ac44d041c1804e) (w 0x7043eb82730f06 0x1fbc196832f064e 0x16dc32a86531066 0x6c41f836506d6))) (q (q (w 0x24c49341c1804e 0x109408d84a69343 0xd941b489e30532 0x70e0e18258936f) (w 0xaec15f8247106d 0x13fc41d82e105f2 0x91e012819102ee 0x200c3a186750d25)) (q (w 0x1a4a564c17b0d27 0x175c564818b02c6 0x70a349c9390962 0x13e410d8cb30bb2) (w 0x1264349883b09fe 0x2eac41b8c230942 0xdac1cc8247102e 0x17843d085fb06ce)))) (q (q (q (w 0xc9c1308c630f06 0x197c3f7832f065a 0x2fa434641c38756 0xda40e18400848f) (w 0x1e0c4d985bb06ce 0xd9400d883f0b6e 0xc9c196832f06d6 0x32bc050814c8387)) (q (w 0x318c3c181c31056 0xcb4197832704c2 0x1d8c0e088471086 0x16dc32f87ef1342) (w 0x20fc1b2836b004e 0xb842cc414d8036 0x20bc40b8643079a 0xfc41918411081e))) (q (q (w 0x12044158435005e 0x150c5d58836805f 0x1cb4017842b0db6 0x1e0c33e868d0e22) (w 0x24d45ee8345165e 0x26dc4f1829917da 0xcb41978327029a 0x1d8c401874306b6)) (q (w 0x1fbc42185e11342 0x211c2db85fb0cbe 0xd941b580270382 0xba0a6c01b107e) (w 0x19f421587110e5a 0x2ffc13a855b11ae 0x48c08e8b19126a 0x9944db89e30532)))))))) (q (q (q (q (q (q (q (w 0x1fbc2fd814d0f7a 0x1d0c1ad865f0bc2 0x9c2db88431006 0xdac1b2801b107e) (w 0x26843b181c1108e 0x1641478204805f 0x224c000414d80be 0x1e843c188c513ee)) (q (w 0x5343f782a70546 0xcb402c832f064e 0x5340ff8664829b 0x16dc2dd8843005e) (w 0xd9400d883f004e 0x6e4d081c106d6 0x854013c0970f05 0xbe196832f064e))) (q (q (w 0x9320a6c2e10799 0x8bc00d41c18962 0x46c121401b805e 0xcbc5548782805f) (w 0x1e0a0e1c327065a 0x816193832d065e 0x862151cb9d0305 0x18d44c38081038e)) (q (w 0x184412d82590c22 0xc9c334827318c6 0xa3c2d2832d065e 0x20cc3b18ab104da) (w 0xc9c50a81c30036 0x2632153c32d065e 0x1d8c0ee8323910e 0x129c60288170b66)))) (q (q (q (w 0xa5c08d878308a6 0xcbc1b28369064e 0xa9c0e18843065a 0x2fa43864435908e) (w 0x16442c5868d125a 0x1d0c1ad85ab173a 0x211c15384811006 0x210c00d8c950bc2)) (q (w 0x47430889d90386 0xa5c3c184530246 0xcbc21a81cd0ec6 0x211c1538327065a) (w 0x20ec25e89da89ff 0x18e429d85ab0b1a 0xeac20384ff106e 0x129c1b5861106ce))) (q (q (w 0xcb4197878308a6 0xa5c08d82a7064e 0x70c4238435039a 0xf2c1b483650036) (w 0x164460a818286d7 0x6441bb84ff8b1a 0x205c29d80250b56 0x1d0c1ad83f10c72)) (q (w 0xd6c27f46938036 0x235227fc01b0e86 0x192430186050676 0x13fc32285ab0b5a) (w 0x205c012819106ee 0x20ac1b5882f07d2 0x1e0c22984a70d26 0xa5c08d811d0246))))) (q (q (q (q (w 0x18442f081cd0ec6 0xd941b48327086a 0x200c1ad832d065e 0x12040e188430036) (w 0x8920e6c847054e 0x9b4042836b845a 0x318c308825b0ec6 0xcb4193826d04e6)) (q (w 0x7246594435865e 0x17c1978639035a 0x1e0c08d84530c22 0x184412c82a70532) (w 0xc9c136827318c6 0x22ca0e4c32f065a 0x112c31c81ad038e 0x184412c805f065e))) (q (q (w 0x22c3538c9c89ff 0x20dc10c8c95173a 0x18e45a4853b038e 0x184412c880306b6) (w 0xc9c1398c6304da 0xc9c598832f065a 0xda4200832d065e 0x10d427f882b06ce)) (q (w 0xcb4193827318c6 0x6b4153826d065e 0x318c30882590392 0xc9c0e6826d04e6) (w 0x211c196805f065e 0x96c0408b808393 0x6ea0e6c27f0c22 0x2d5c3f742a78a76)))) (q (q (q (w 0xcbc19387830392 0x315c12d41c9865a 0x81606d82048803 0x1ef221ac5510c49) (w 0x254c2a888371756 0x13fe00d81c9126a 0x75c45380e70001 0x19d434d80908d27)) (q (w 0x200c3a1800f0766 0x2cbc13d81088ceb 0x1bf433c840f15d2 0x2c6c401874306b6) (w 0x1354188469b8036 0xb0c64a88171056 0x19d4080869b0ce2 0x2bcc64f82bb067e))) (q (q (w 0x188c212869302be 0x20dc2c08549173a 0x13fc13187bd132e 0xd9c1b283270bc2) (w 0x18642d288030e86 0x210c00d8763019e 0x7243eb86010386 0x164016808101ca)) (q (w 0x17c02e832d0362 0x1ef202ec32f040a 0xdaa072c263132e 0x1fbc130829304da) (w 0x1740e480851332 0x17406d8c6280bb 0x1e0c197832d064e 0x176197832d064e)))))) (q (q (q (q (q (w 0x4061b383690a1d 0x722102c1df0315 0x9c4cb4311926a 0x15242a888370f7a) (w 0xcb419783270622 0x9a188c1c90036 0x9e196832f064e 0xf1c0af82bb09a1)) (q (w 0x175a1b2c3a3114e 0x12cc13083ad041a 0x4fc37e87ef152a 0x305c41980030ce2) (w 0x20ac217842b0866 0x265c41b8b9d06ca 0x9c3c18c9701e2 0xc9c212861f0c42))) (q (q (w 0x1d0c1ad832d065e 0x6c080805d1006 0xc440e481c31086 0x104c16284c88007) (w 0x305c311867b0b96 0x1d0c1ad8549173a 0x9e00d81c91006 0x95c077829d0fdd)) (q (w 0x1ef40d6804104ca 0x3944cb8c63042a 0x17c02c832f064e 0x16602e81c9065a) (w 0x20ac2e58957114d 0x20dc2a480270c46 0xc440e4801b00b2 0xcbc19387830006)))) (q (q (q (w 0x267c516401b865a 0x1fc04d80831056 0xda4001801b0116 0x1bda001c7a106ce) (w 0x24014401b8cf6 0x16632785f4804f 0x23d202ec6510c69 0x11543c1405f874e)) (q (w 0x25ca072c4590886 0x21543c98457088a 0x123419c848e8203 0x1e4422c887c8387) (w 0xe9463441c990a6 0x18343078c60841b 0xa941508224853b 0x13043098c6a8623))) (q (q (w 0x3940d48776864f 0x24bc1ec432d88b2 0xd6e0018882865f 0xa0a030c00300c1) (w 0xc49142838006 0xd9e001890486cb 0x7ea1b4c0031121 0xc47b41fb8006)) (q (w 0xeb60018a1c86d7 0x2712209c00313e1 0xc51944d58006 0x143e00189f889ff) (w 0x2b4a199c0030665 0xc57f45818006 0x2b600180ac8c3f 0x8ca33ac0030d7d))))) (q (q (q (q (w 0xc60542338006 0x1a6e0018afc8d27 0x2292001c0031951 0x1afe31b856d088e) (w 0x1bde42584530f09 0x2e8a388c2ed07ad 0x31823a1c7fb0ace 0xb54199476388ca)) (q (w 0x1e861c1848a85ab 0x5223dec4470c6d 0x3c407a810b00e2 0x1f5e2bd83328217) (w 0x4061d580e50201 0xcca3f7c33f05ed 0x1154199480381be 0xf0c17f83c6902f))) (q (q (w 0x179c2f4885a85ff 0x20be48c82d49057 0xcca419c5c301f1 0x17a442b48378ada) (w 0x20fe2f4885c9077 0xbf2421c57f1215 0x109450b484786da 0x2176212848c90af)) (q (w 0x2221f7c3ef0339 0x1424377488381b6 0x1bbe2f487868a13 0x2122448c5e91035) (w 0x28448848938bd2 0x23de3068a5891ab 0xe9c059832f0111 0x2244978c4c865f)))) (q (q (q (w 0x8a2482c3a70166 0x3ba488c1850512 0xe84634492381b6 0x94c0c28222925f) (w 0x94e06c836500c2 0x190a1b2c505154d 0x12324c3cc830df6 0x28044bb49b78242)) (q (w 0x15dc33449c5857e 0xa5a4edc6370c72 0xcdc30449f19582 0x122c301860505ca) (w 0x11b44878c431316 0xad462188068c13 0x27e61af8a7e93ef 0x1ab250ac46d14c5))) (q (q (w 0x11b459a46ad84ee 0x7ae0f58186942f 0x3c250ec22904b2 0x1a845604a2d888e) (w 0x2cd424680a70252 0x29e5df827708da 0x27d606d89f500c1 0x28ce00a801907a5)) (q (w 0x4b252cc2e10efd 0x15bc3344a7f80d2 0xf32553c6390c6e 0xad415b880708da) (w 0x2b4e60381929593 0x277457ec2910919 0x9640f5822295ff 0x2e1c2178afe9663))))))) (q (q (q (q (q (q (w 0x159c223833295ff 0x301605588e09747 0x18f42754c0b845a 0x164c53b4c158b96) (w 0x5fa60bc645186e 0x2bfa611c66f0d86 0x307c1b34aff88da 0x2e362358b8c9887)) (q (w 0x18e2622c0e50f09 0xdaa62bc459146e 0x1de06580c900ee 0x138c60240c9815e) (w 0xb4c47e40cb845a 0xf3e08283ce91fb 0x1ada602c1a11325 0x172c57a4c6b8746))) (q (q (w 0xc141764c9b89d6 0x32a60d28186993b 0x222441c3a71105 0x32b606d86890bb6) (w 0x32be4e28485052d 0x1b6a658c2c90999 0x181430486f1085a 0x243c1af82e50c06)) (q (w 0x18261e589f7142a 0x1bf40068699011d 0x23e2698634801b 0x28b2269c06d0259) (w 0xd1426849f781be 0x32ce162898b145b 0x2a6424583370769 0x32d6094867d14be)))) (q (q (q (w 0x32de2fd8bb7171d 0xf1a00dc01b05c9 0x176c3078cb985aa 0x3c265dcaa714de) (w 0x48465a4cbd81b2 0x17343018597052e 0x2a9265ac6470c92 0x5ac6584cbf80ca)) (q (w 0x180c31e8c8c9963 0x323609482968c7b 0xafc162863d182e 0x133231ec4b111f2) (w 0x33061d98c17963e 0x330e06d8c5d0665 0x17d2662c5671149 0x18145c74cc78472))) (q (q (w 0x326a664c6490c8e 0x172c2664c9b8b1a 0x1f3413087b29997 0x1cb41ba867c999b) (w 0x1cb64fe85990df6 0x1172667c8f90ff1 0x3c401e81c50de6 0x159c1994cd181de)) (q (w 0x335651b89da99a7 0x335e1b183610c91 0x2e1a4dbc471136d 0xe8451a4cd984ca) (w 0x334e2ba8cd2946b 0x184c65c4cdb8cd2 0x191a65cc5db0c2a 0x2bf6302846b15fa))))) (q (q (q (q (w 0x191a19fc33f1459 0x10da516c60508d6 0x1a2266ec5cd0c06 0x15fc31c4cdf8c22) (w 0x18d2671c45b19c3 0x193460886371746 0x184467188029747 0x339e2388b8e99cb)) (q (w 0x33a621683730921 0x2a2675c2c50775 0xb32676c2b5142a 0x2a423688f10386) (w 0x35621580d499df 0x191a678c3450a42 0x18da673c64519ce 0x111c5324cf38c22))) (q (q (w 0x15ec31c4cf588b6 0x77e0ef84ea99ef 0x1e8267cc54f171d 0x1e8633e8a770e16) (w 0x7842c48afd13f9 0x62c57682930b5e 0x154c3ab4cfb936e 0x2bb46498173171e)) (q (w 0x1d743aa8cfb0432 0x33f664689b70e6a 0x33242358b8f15d9 0x1dac4f983b5058a) (w 0x1cd43ae808b19fa 0x1d52576cc8d136e 0x1734673834119f6 0x2bb457883b70776)))) (q (q (q (w 0x2bb639a875d191a 0x326420d8a190665 0x106e61786350c6e 0x9b413987590c22) (w 0x17e46468ce69993 0x109421684270c6e 0x1d743348cc915da 0x16944d087690e6a)) (q (w 0x1bcc1994aed91b6 0x18d464c81c70ada 0x26845404cc98c22 0x25b2576caed19cf) (w 0x33ee136896d845e 0x1bf267ec0230325 0x11b4496834116e2 0x1d9c0dd851f076a))) (q (q (w 0xc40ca8333072e 0x97460888f500be 0x36c3088c1301de 0x1d6410a811b15fa) (w 0x28f414b82930ea6 0x1d8410c81730eae 0x1d6202fc9b70eba 0x1d5c5538a3d0c22)) (q (w 0x86402f8173084a 0x32d202fc9a10ed2 0xba4482463d8c7a 0x1db43048767125b) (w 0x191a304c75f0c7a 0xafc65784cd0b96 0x1d8402f876b0c12 0x26843b487350eba)))))) (q (q (q (q (q (w 0x29c197876680bf 0x1dc43b487350816 0x18440598a1c8c13 0x18240538767125a) (w 0x9b413987590e6a 0x200a053c7710ed2 0x18e43a985670aea 0x184461780a7084a)) (q (w 0x17c13682730eb2 0x17e4d08aed0ede 0x17a053c5210df5 0x15d431d405f99ce) (w 0x19345d1890b08b6 0x2bb43b7805f0ea6 0x18b40ee405f9342 0x836223820c8c13))) (q (q (w 0x1ee440d80470e21 0x228c632462d8816 0x183c316851108ca 0x2a9c53785d90bb6) (w 0x9a437187028c5b 0x18f630386030c0a 0x2e2a37dc4471985 0x276c3db47118d42)) (q (w 0x206e30c85f90c7a 0xa62496cab100bd 0x2bb634886df04d2 0x2d8413a827704e6) (w 0x1b4c34f4b71824e 0x30c14c80a904d2 0x9dc1398b7100d6 0x49c246846d0922)))) (q (q (q (w 0x49c5c4892d0c32 0x305c3e24b7180be 0x1f4460b4b8b8f6e 0x2e2c4ed86110fbe) (w 0x2e8e23680a89717 0x220631b86111101 0x2a6450a859305c9 0x190c0618ced0152)) (q (w 0x120e241806b06f6 0x11b4010862d1715 0x120c247806f08ce 0x268404683b3006a) (w 0x220433484271712 0x10945b0842d1036 0x1b7435086eb0dc6 0x186413486df0d0e))) (q (q (w 0x3145d18c06806b 0x1b743508035017e 0x2d84576829904d2 0x9dc13a8b8916e2) (w 0x17c093892d04e6 0x6040ae40358c32 0xbcc1da84e90baa 0x15041c1802505ea)) (q (w 0xcc0cd84bb0376 0x962037cbbd14ee 0x2d4c0dd42f38c22 0xdbc19e833b0052) (w 0x1b14320849100de 0x1a2c341867d0e16 0x25fc5f4808d0186 0x11b456086a10152))))) (q (q (q (q (w 0x9d43468bbd091a 0xa60938b6104ee 0x5740c984e90301 0x151416683b50baa) (w 0x66c25d82e30376 0x1b6c5f486c70dea 0x2a434f86a30daa 0x19c06280c3011a)) (q (w 0xa4625837500d6 0x1234248846d0c82 0x9dc5de8b61171a 0xa60938b8904ea) (w 0x24b2033c6890f21 0xa601a805f0052 0x96431c8195054d 0x2fbc3cb406f8c22))) (q (q (w 0x297c5f484bb0bae 0xcc03787d10e06 0x9cc136808d075e 0x1a0c346867d084a) (w 0x60613b82750d16 0x33ba002c0051549 0x40c4b8819b803a 0x1bc3cb80bf018a)) (q (w 0x6040628a55000a 0x9b456086ed0d42 0x109413a827704e6 0x49c5b08427085a) (w 0x30c34a8acc8303 0x96431c80651432 0xa9e0d9861100de 0x49c153871b0f2d)))) (q (q (q (w 0x10940c0827304da 0x49c5c480350052 0x236a014c92d00be 0x9cc1c98c2f0102) (w 0xa6014892d04da 0x1bea01acc130665 0x1e2430889db19c6 0x2e6c05e870c8303)) (q (w 0x48c08e82a78326 0x18643228647052e 0x181c3d3805f0e92 0xa43e181810fba) (w 0x1f0c0c087dd04e6 0x9ac4e641818052 0x18140c980bd04d7 0xdd632385cd0c06))) (q (q (w 0x1912241c1930f4d 0x120c05e8cdd054e 0xa5c091811d06ea 0x202441886190f4e) (w 0x337c3ee44838e92 0x1e242418a3d04da 0x17e014805f0302 0x17a0c0c45b19ed)) (q (w 0x227a014c0291556 0xd541a481ef83de 0x2e6c3d043559422 0x265c3b589c50aaa) (w 0x26dc67c8521012e 0x1d5c57e8645191a 0x2e1c510875304ca 0x1dcc3aa85fb085e))))))))) (q (q (q (q (q (q (q (q (w 0x2ac43b0875d0e6a 0x1e82241c9a10052 0x27142a1819300d6 0x25c4cb876b0a92) (w 0x1d4c3ab84910676 0x2e1c51082650522 0x1dcc3aa85fb085e 0x9dc3b0875d0e6a)) (q (w 0x2b3c0c444bb84ea 0x1a440c4c01f1902 0xa6413682690dbe 0x9d413b8273108a) (w 0x27f2316c1271712 0x31bc1c146838a7e 0x19f4350870b0152 0x1a1e13a82771582))) (q (q (w 0x124419d86830312 0x2cac0b38bbd171a 0x9d413b826d1442 0x59e21785fb024e) (w 0x188a341c42f1849 0x150c311469f8aaa 0x2e3434f88d70d8f 0x18b237dc42f0bf6)) (q (w 0x59e0938b8902ce 0x150c03587110df9 0x2e3424886fb0aaa 0x2c244cb87a915fe) (w 0x1e7c2fd842f1442 0x59c3d887950f36 0x49c5c4827504ee 0x150400f88d682cf)))) (q (q (q (w 0x2e3452e8ce90326 0x6ec0ca82588c5b 0xcd419d833d183e 0x1244246846d0d0e) (w 0x32b2343c12704da 0x66c06246fb8166 0x49c37d808b12fe 0x123c23688610206)) (q (w 0x1a1c2168a990706 0x19f437686a10e16 0x9d413b826d1582 0x1f9c4228813024e) (w 0x18b44c6818904e6 0x9b440988450f26 0x49c5c4827504ee 0x33643d8418999b2))) (q (q (w 0x120c25d81670312 0x1dca0b3c9a10052 0x2cc1ec418999b2 0x2aa43a9419b874e) (w 0x12ee4d987528907 0x168a316c08d16dd 0x228c2dd81d3034a 0x59a2d1c1730ae6)) (q (w 0x2c8a0b3c28f0756 0x25c3c84687802a 0x155400683ba8df7 0x265c3b584c70a86) (w 0x28143a98afd012e 0x1d840c4875713c6 0x18640b389a10eba 0x2cac343400d885e))))) (q (q (q (q (w 0x17ec57f8a7512fe 0x864045827704ea 0x1c4658482188313 0x340b3815f0312) (w 0x360068127052e 0x1dcc0c4cbb9185d 0x9a240dc15f1342 0x1b4c14c8cef02d2)) (q (w 0x2b0434686ed0d42 0x9cc4b8897f14ea 0x49c316827704ea 0x57c422888f0d43) (w 0x1a82440c1271712 0x622350c12716c2 0x9b440d888102be 0x1ec240dc167001a))) (q (q (w 0x9b40af881b0312 0x1a820c4c167001a 0x1d6439e8797111e 0x57c4d082730312) (w 0x862006c00d02ce 0x26840b3815f1502 0x2b02006c00d1562 0x175c00f81570da2)) (q (w 0xed4262818b0326 0x9cc3a48831140a 0x1da443189f30bf6 0x341d5802910d6) (w 0x33020b3c28f1342 0x20c40b384330856 0x218c64a88090e92 0xeac014886b0ed2)))) (q (q (q (w 0x59e14789a1001a 0x189c3438291017d 0x150c2654189933e 0x62421588d70966) (w 0x59c353897b058a 0x20243a4883110c6 0x1da42fd827704ea 0x341d5802910d6)) (q (w 0x3520b3c28f1342 0x278c5ee8bff0866 0x9dc13a89130f86 0x2f5c4cb40d590d6) (w 0x26843b4816701aa 0x3414783ab0052 0x3560af8b468053 0x330a014c00d0052))) (q (q (w 0x22401e85db0752 0x42e06d810b1892 0x33420b3c00d1555 0x186410c80db194e) (w 0x33c4312418997ae 0x278c5a88bed17ba 0x19140c487dd04c2 0xa41d585fb0f12)) (q (w 0x6264d0800d0ed2 0x17e43580d500bd 0x59c1d587c30312 0x17a06ac28f001a) (w 0xeac0b380d51632 0xa6014828f001a 0x1e9a02fc1230d19 0x852014c00d0052)))))) (q (q (q (q (q (w 0x13a206ac8bb0106 0x30ea0b3c2b50572 0x5a40dc418984ca 0x140416f83d08d43) (w 0x4dc12980f08da3 0x318449f8838826f 0x52e0a5844f087e 0x2c605880d70111)) (q (w 0x3014129cc3111b5 0x220644b88da9037 0x236a0e0c1c110dd 0x184c19949138096) (w 0x1104228892d9986 0xd9c30a892c92ff 0x3c44edc03d006e 0x27f606d897f1892))) (q (q (w 0x944d5404b8096 0x64c0be89ab803e 0x25c4fe4a118316 0x307c63c897294eb) (w 0x2b360128190954b 0x8bc55488eb0ea5 0x2bb65758ba4959f 0x2bf606d897f01e1)) (q (w 0x4c05e8b5f1355 0x2c8e4d9877e95ff 0x264c542815f131a 0x2b3c0148b47845e) (w 0xae42644b53951e 0x30c44fe4b5f8566 0x2c2a4fec78b0f8a 0xddc5ae4b5396a6)))) (q (q (q (w 0x2ca608e8b2896bb 0x95c3098ca90d29 0x270404282231662 0x12c3e349c1845e) (w 0xf4496404b8f1a 0x2dbe4bf8b619892 0x2dc63c38bab0f81 0x5460a88157031d)) (q (w 0x2f745f6868d0d1e 0x1e545848b6e831f 0x114c679468f8eea 0x2e2e21f878296df) (w 0x18d431b8c990ad6 0x2fbe2b68b8a9747 0x18ec603c44f1215 0xcca608c577124a))) (q (q (w 0x18dc64c8567087e 0x2af260bc6110c6a 0x15fc31d4abd896a 0x183c3c14c25889e) (w 0x2fbc31a4c3b8c1a 0x291c6128c3b0c6e 0x354279889497df 0x20dc3dc4c4b842a)) (q (w 0x31be3078332906f 0x220611785091101 0x2e8e3088b6f1745 0x30941b482d709bd) (w 0xe4a16bc57d02e6 0xda63278ba31526 0x18ec307857b18c9 0x97c2298c0314de))))) (q (q (q (q (w 0xb5c5d18393148e 0xeac1b482d78c9e 0xe4e229802e86d3 0x2f6202fc11d00bd) (w 0x16cc3c74c038aee 0x23ac25d4c798ede 0x23ae5f5876a8977 0x23ac5f5c22d0975)) (q (w 0xee2475cc790b1a 0xc3415d88f91882 0xe644df882707fa 0x2182186cb6305be) (w 0x5dc1b6830d12ba 0x16341168a310b5a 0x23ac439887b0ee6 0x138c5a985170052))) (q (q (w 0x10ac09183d4861b 0x14fc2a7827504ee 0x189414989e30532 0x1f7a28bc5fb1706) (w 0x98461c854f93fa 0x145e01481890a2e 0x30742aa842b17e9 0x17ec31289e317ba)) (q (w 0x1a7e219869e91d7 0x9844aeca750fc5 0x1f243c78c3711d6 0x20f4407886f0382) (w 0x17ec28b87ad0e9a 0x103c1da41c18052 0x28442638ba70736 0xcec5418af504ee)))) (q (q (q (w 0x145c302888a8a2f 0x16b42d5817b0676 0x163464a8a3115d6 0x204c422887310f6) (w 0xa424087b10ea2 0x1d4a0e0c30d0382 0x12ec11687571756 0x70463c830d8312)) (q (w 0x8b452d87928977 0x12ee25d85178ee6 0x23ae3e586fb132d 0x27f65ee8be513c5) (w 0x27f4148862d14d1 0x26ac508853f06ee 0x59c5db85ad0b56 0x2cac541827504ee))) (q (q (w 0xa42408bf10312 0x14fe2c685fb0986 0x1e54388c1730e21 0x300229fc53f0312) (w 0xd142158ba51632 0x17ec3128bdd13c6 0x9844ae87c893fb 0x9cc3f1495d84ca)) (q (w 0x1f243228a3194ea 0x18944fe85470a42 0x20f4407878f12ba 0xa42fd853f0e9a) (w 0x91c386453f8986 0x2fcc10c424797ba 0xddc0af82470522 0x30dc13b89ab1422))))))) (q (q (q (q (q (q (w 0x16b419d8a8315ea 0x2842123c58d0b56 0xa5c2b18277036a 0x5f402f871d0532) (w 0x181427586db0cda 0xcec12385cb0c06 0x21ec2c685ad0b56 0x1ec43a88813108a)) (q (w 0x70426184bb0a7e 0x4da0e0c0290902 0x1f1411687df013a 0x46c436876b0f16) (w 0xa642a4842504e6 0x17ec31289e30526 0x1ac57641378312 0x1b2c0c181910026))) (q (q (w 0x2e742d7842b0e06 0x9d42a48a0516be 0x14fe11688be8977 0x1b2e3b5856384da) (w 0x1b2c25dcaeb0975 0x16bc2128a9c8d97 0x15242a7471d940a 0xa5c233811b0e3a)) (q (w 0x198c01486cb0c8e 0x6245958b53051e 0x4dc13085fb176e 0x99447541378382) (w 0x22fe0098a7e8d97 0x4da4fec04b0fc1 0x16cc3ba4137861a 0x312209bc1370eaa)))) (q (q (q (w 0x12ec2a7430d807a 0x17ec5db818904e6 0x2f417d8bd08977 0x2cf43768a49076a) (w 0xf545948a030736 0x18842d3874b1016 0x1644233871d0a92 0x46c08e81230b12)) (q (w 0xa5c32286470526 0x17ec5db8b2b0052 0x198c0148b2b0976 0x12ee2fd8b53051e) (w 0x24ca2a7cbab0f95 0x2f742158a551766 0x2edc0c489e31732 0x202e13b82750bf6))) (q (q (w 0x2ef41da839b196d 0x16b4376862117a2 0x944d589f10b5e 0x24ce2fd8bb7003e) (w 0xddc0b889ff0305 0x18b449981910326 0x9dc40582911712 0x202e0c484c304ea)) (q (w 0x24ce05e837717d1 0x47402f8cb7167a 0x2ef45f885910246 0x46c233871d0c42) (w 0xa5c32286470526 0x120425d8b2b1016 0x2d4c14786630052 0x12ee09b85fb0382))))) (q (q (q (q (w 0x1dd41368c7b0d1d 0x1b6c02f82968e3b 0x1c7432285890b22 0x2814130842b0f2e) (w 0xa43d4870112a6 0x6243cf879b0e72 0x1e5438885fb176e 0x4de09b84bb0312)) (q (w 0x1f8c2a38a750f91 0x20f43a68273174a 0x29c32244bb901e 0x24d4219842b0976) (w 0x25745ee89e317da 0x4dc4078c790f1e 0x29e0e080290bf6 0x16bc26483370c79))) (q (q (w 0x18f209bc5cb156e 0x4de09b854b0a9a 0x64225dc0a70a2d 0x2e742d7818315fe) (w 0x2a94228896a8a2f 0x1c063c98a0715f2 0x2dca28bc54d0a2d 0x27e42d6850713d6)) (q (w 0x9457f80bb104e 0x145c43984bd16ba 0x46c36287010f9a 0x12045ee82991582) (w 0x21dc42287510052 0x1f9c13b827504da 0xa8c0c5451784e6 0x9a4151c1690a9a)))) (q (q (q (w 0x1b4c56086c504e6 0xa444af801f0d1a 0x1c7613b827504da 0xcdc514898b10c1) (w 0x16ac4d585870672 0x209c42287510b5e 0x307c344480b804a 0x1e4c405853b15c6)) (q (w 0x1c7443984bd0a0e 0xa444af8025104e 0x9d413b87e70a2e 0xa4240826d04e6) (w 0x145e43b88450ea2 0xa9c02f816317d1 0x191432385910e1a 0xa4c0148481026e))) (q (q (w 0xa9e14b8123023a 0x16bc38681b506e9 0x1c765ae8aff017a 0x864323808b0e19) (w 0x1f3413481730c0e 0x2ca436986c50e3a 0xa4c014848100be 0x21cc14b8123023a)) (q (w 0x204c4228517054e 0x64a405c7b10ea2 0x337431e80bd036a 0x19142d686490676) (w 0xa5c40585910b56 0x21ec25d85170526 0x29c3d88813108a 0x29e01484810382)))))) (q (q (q (q (q (w 0x1c320e0c5cd04d5 0x9ae32286470b22 0x70630186050381 0x295225dccbd13e9) (w 0x9aa28bcb41167a 0x1dc2405c6471682 0x2d4030495d9342 0x16b419d838092d7)) (q (w 0x64439c49f18b56 0x2b5a4fac013002e 0x62c0c98a6100d6 0xcd42bd876b02d2) (w 0x16bc67283330eae 0x31ec31c853b1432 0x12043a9875508a6 0xa8a035c61104b6))) (q (q (w 0x1b1436f826912fa 0x9d41398ac10d22 0x14fc03542a384ee 0x29c014826d04ee) (w 0x1d642d9877880d7 0x18e2035c27300d6 0x124c0cd49ff88a6 0xd2c1994a698932)) (q (w 0x1d9c0c08a6f097a 0x3ec09b8b350ed6 0x134c3b68b2f01fe 0x16ac2d7858d0b22) (w 0x1cd430c86390a76 0xa5c3a987610eba 0x1d4c3aa84530526 0x2d4c01484810ee2)))) (q (q (q (w 0xd4416c40fb8c22 0xd2e2b786b0826f 0x172358c57718d9 0x17ac4e3405d8c22) (w 0x27e600c89f8938f 0x305250ac5e91429 0x194c0a54a7f8b86 0x2a7615c8b1e8297)) (q (w 0x326a002c0650009 0x194c60840658bce 0x2ade3298c16954b 0x18f2269c35d09a5) (w 0x4c4d5463d8bf6 0x1cb61b1872c9357 0x1b420e0c5fb0381 0x2efc3d046d18bca))) (q (q (w 0x9ae2f0826a8f43 0x1233ac6550ce9 0xd744d540058026 0x28461ae8a109357) (w 0x1694053806b01f5 0x2b5e653824281f7 0x3ec3a984530c32 0x169403580a70756)) (q (w 0x22b2035c9a10052 0x256c3e940fb9826 0x1624adc7e10fbe 0x120c3b8405987d6) (w 0x268403585e10907 0x29c2f3891280d7 0x26cc3774aed8b4a 0x9b450f4b1f845e))))) (q (q (q (q (w 0x8bc2d280a7163e 0x2ac45a38788966b 0x26cc0358aed166a 0x2bb61178b07045e) (w 0x1bec441c0b31105 0x2cd63c88adb160f 0x2bb42d280a70bc2 0x2d1e1308292967b)) (q (w 0x2cf45b9cbe10fc9 0x29c2f08aed10fa 0x2ac44324aed8b4a 0x20ac598805904da) (w 0x2ac440e4b318c22 0x2a1c4b6826d131a 0x57c5988b1f00b2 0x2d4a4b6c22f0426))) (q (q (w 0x9cc5594a87963e 0x2d4c2f3896d0fca 0x2a1c02c85ed00d6 0x30ba4b6c22f15da) (w 0x184412c81eb1586 0x1a9a0f5c26d15da 0x284452f815f111e 0x16ac2d682470676)) (q (w 0x2bb430c858d02ce 0x9d413b80290902 0x1cf43f0806b16ee 0x2ee20b3c27303d6) (w 0x8a40bb818b02be 0x9b45768c2f010a 0x223e1f4819c83d7 0x2ca2033c61100cd)))) (q (q (q (w 0x257e4af8b5d0d8a 0x283c151818512b5 0x46c09e81330532 0x298c3bc845303ba) (w 0x1a2c38289f10c82 0x257c012801f13f2 0x138c0f5873d0faa 0x9dc13a827302ce)) (q (w 0x186405b83ab04da 0xa4240806b15da 0x1f2c37d804c82cf 0x114c59c404d8f22) (w 0x21d42c680290f22 0x7ae576861112da 0x836456847b0419 0x21d40f58a9f0fc9))) (q (q (w 0x19c57641eb92da 0x23dc2c142a392da 0x3dc0788039010e 0x184431c85a5012e) (w 0x25c4fb40398366 0x18e40268039115a 0x1843c8845306b6 0xa4151828b0512)) (q (w 0x2bb430881eb12da 0x7ae0b4898c8073 0x20940f5820d10e1 0xd6c31c804d111e) (w 0xa24030879108a6 0x772026c0670516 0xa8e229820d994e 0x186405b83ab0f22)))))))) (q (q (q (q (q (q (q (w 0xe4014806b15da 0x263201cc96d02ce 0x1c7223dc97114a2 0x20344fe8b290d8a) (w 0x14ec2d5858d0b22 0x186411d86110c72 0x474014848115da 0x27d466b82970246)) (q (w 0xeac0ee806b0526 0x46c5768619016e 0x2b4238ec06b052e 0x181453f833b02fa) (w 0x147c2d585ad0c92 0x1e343c1858d048e 0x114c227843f177a 0x2bb430c871d084a))) (q (q (w 0x48c08e80290902 0x1ac4fa8cd7052e 0x29bc5a481ac848f 0x1b4238ec78b0c22) (w 0x2e429b82150436 0x10fc4cf87830116 0xa2438e8425089e 0x22ec0438c2f04ba)) (q (w 0xa9c1cc878b097a 0xa430c877d0f0e 0x1ac4fa8cd7052e 0x18440b38039048e) (w 0x2bfc4a1408795da 0x16bc2d585911652 0x21a05cc06b023a 0x14ec576861113fe)))) (q (q (q (w 0x27d412384e30172 0x12040b3829719ae 0x2ecc3c540878052 0x1e1c52382a7133e) (w 0x42128453177a 0x186405b83ab010e 0xa5c08d802915da 0x27d40b3829319ae)) (q (w 0x18e2043c06b0072 0x2bb4308863514d2 0x91c27180b90a76 0x59c14b8cd713ea) (w 0x21e04380290902 0x181c3c58bb304d5 0x2ef43bc8a47054e 0x21c000842508a6))) (q (q (w 0x48c66b829313ea 0xe414b811b023a 0xeac014848102ce 0x1ac5768619016e) (w 0x9cc03387e48073 0x17844b68aed04da 0x184402640678072 0x17844b68790809b)) (q (w 0xeac02682a30072 0x1ac5768619016e 0x17842f3887515b6 0x136033896d0072) (w 0x21e3c880971209 0x19c0268ab110d1 0x1ac4b680390bc2 0xe43d78b0b0073))))) (q (q (q (q (w 0x32240918026809b 0x9e05f80c11836 0x46c0378cbf0185 0x23410c80f702be) (w 0x1ea405180270116 0xcd40c083570452 0x28640d98b0f0d2a 0x31ec31c868f0a76)) (q (w 0x1e7c39c877508a6 0x9dc13a861104b2 0x1ac014803904da 0x9e576804d0bc2) (w 0x2bb430c81c11015 0x2d0c66b80290902 0x277a033c06b0bc2 0x22c14b806f8236))) (q (q (w 0x1e6c3ba845300ce 0x2bb401480390e72 0x9e02685e1004e 0x1e5c229827315ad) (w 0x186405b83ab0eea 0x1ac014803915da 0x9e013804d0bc2 0x257201cc5550991)) (q (w 0x5c2764067959e 0x280c3c340198032 0x265c3ab406b8efa 0x111449640b984ca) (w 0x42e085816788ae 0x86e5038c7b0665 0xf02123c659119d 0x18445a4426b85aa)))) (q (q (q (w 0xa9e30886388547 0xd5e4498027107d 0x23fa347caa90f09 0x2d4c34746d184ca) (w 0x171c4ca83b88e3b 0x94c1178b23057e 0x289a38ec71d0d1e 0xf32405c38b0af2)) (q (w 0x26ea41fc40f073a 0x5c4e3488f845e 0x22b60508bfa9127 0xdec2348ba5121d) (w 0x30842c9848f06de 0x49c2f485fb05c2 0x15244f3437b88da 0x1c765e2871c8bd3))) (q (q (w 0x1d021bdc89306f5 0xd944e046598cb2 0x206a3a0ccab0cb2 0x91c4d6822f0312) (w 0x91e13684c30e82 0x1efa3a0c0271359 0xa4c11782651186 0x2dcc12386590e82)) (q (w 0x8bc60242478e3a 0x2aac44e82650cb3 0x91c38e806719f6 0x1c7630a82d4848f) (w 0x91a3a0c6150bbd 0x15c426c4247978a 0x91e1238af69037 0xc32449c18f0bad)))))) (q (q (q (q (q (w 0x31ec63088cf88a2 0xa241ad8afc91ff 0x1a2c3828384920b 0x1e4437d8afc870b) (w 0xf1a4a1c7cb0236 0xaf417c495b826e 0x1bec50388fe92bf 0x99447fc7cb0f22)) (q (w 0x2656136829912db 0x21c44ca8c2d1285 0x241637d8904932b 0xa543e5896d0f22) (w 0x21f44ca8b191286 0x30b447f4943848e 0x26b65838790932b 0x31824e0c0991891))) (q (q (w 0xa524f3ca0718f6 0x15542a186db00be 0x8fc2fd8625186e 0x984139829493e3) (w 0x46c42384a693eb 0x278c233842513ea 0x2dc56d840713ba 0xafc1d5802504e6)) (q (w 0x91c412887d04c2 0x98414a440780ce 0x16544af8676908f 0x1c5c375869105ce) (w 0x277432284790e2a 0x22c1dc44798bf6 0x278c067842501e2 0x11e42e485c70492)))) (q (q (q (w 0x211c08d811d0246 0x8fc4f884070796 0x1d3c40882bf0f22 0x98424085fb1082) (w 0x21f40338825004a 0x250c3f2827310e2 0xe8c4ad4249848e 0x1e4422680a101ee)) (q (w 0xf844e143b98236 0x214c1dc8294880f 0x9cc43e82610492 0x1ebc12389430fca) (w 0xf44e04249848e 0x11fc634447988ae 0x318414583a1088a 0x21e4193847913ce))) (q (q (w 0x17a443a879110a6 0x217c56d837b0052 0x1f2c41288411022 0x92443485fb0da2) (w 0x91c033887d10e2 0x1f921bdc247135a 0x49c43e837b13ea 0x91c033824910d2)) (q (w 0xdee23c89e68493 0x3c4309845118c1 0x46c04b80db0d12 0x25b43c88c7b0532) (w 0x11e6123887d04da 0x21d413280470f95 0x21a400685e71066 0x214c013887908f2))))) (q (q (q (q (w 0x11e6123824910fa 0x30fc344861305a9 0x2842cacc7b195a 0x26c4cb45c7889a) (w 0x17a630989188b93 0x92413685c70f21 0x2bec43445c7848e 0x17243e585c704ca)) (q (w 0x924123806710fa 0x151c381447988f2 0x87448d45c78ab6 0x91c58c887c8da3) (w 0x11e4123824911d6 0x1c5651e87e488f3 0x1e44124854f08f2 0xd1437f4247848e))) (q (q (w 0x92649a89e317fe 0x100a23cc4290b8d 0x312c66488af0c9e 0x236c03f88e102ea) (w 0x2f1405b822f1326 0x11b40938aee908f 0x1e8c37b820c915f 0x186405b835716a6)) (q (w 0x8364408481108e 0x22061ab8b5310a1 0x22464488b531031 0x2d4c42488af1095) (w 0x212a1abc3571102 0x20ac5a988491572 0x212a415c3571486 0x20aa41dc83b16a6)))) (q (q (q (w 0x2dc448820d0806 0xa5a415c719041b 0x834440c88f156a 0x19c42387e51056) (w 0x2292106ccfb048e 0x326431a843f0ad6 0x193c35c83690c6e 0xda45e2835686d3)) (q (w 0x2f1444843698f76 0x2a4a1b4c61106d2 0x224216bc71905ae 0x1eec16b888106ae) (w 0x1834307826a85af 0xb5c3f2426b8bb6 0x91c033820d06d2 0x9c411420d99f6))) (q (q (w 0x8bc02c42d79032 0xd5e106824700b3 0x29340138ab11095 0x26c35b42d785ae) (w 0xb5c1b4c3e5073e 0x19c1068cfb06ae 0x179c284882086af 0x244a327c81916a6)) (q (w 0x1ade5a985e70a12 0x1834452845b0f09 0x29ec47986b98832 0x1adc4268a3f0f7e) (w 0x19c32780250c9a 0x2362327c357048e 0x1934106864f045e 0x1eaa1abc24706ae))))))) (q (q (q (w 0x2d4c3d685e70a12 0xda43d14509804e 0xd5c123820d0a12 0x16467d82d686af) (w 0x1eec0338247041a 0xbb202cc357048e 0xf941178b3f17a6 0x8341ab805905af)) (q (w 0x142416b87a280b3 0x8341ab824700b2 0x836299825c80b3 0xa416bc14b10f1) (w 0x1641238853004e 0xf1c39482d886af 0x13e404d85dd06d3 0x21e428e89bf10ea))) (w 0x217c0a5863903ea 0x112c438882505d6 0x184402c8adb06ae 0x1f5848e)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66498742336049359281397801),(1,8892253976570780434572),(2,2878034374361151021065),(6,1008871194227286081),(12,64878099054599),(13,30830265051111517839212548),(19,7583998017),(20,123153221853249),(23,8117522257817988202529),(26,128656552190124),(28,563005485335814212),(33,4501537034272000925731),(35,132506655170733),(37,1035951621903532076),(38,65978281664577),(41,14942214005766452543494),(44,136902620414017),(46,1139547610761666747),(47,118477608307068424572575750),(48,11678236816),(50,62129319952422),(51,983064),(53,529885488832245355570192842758),(55,990894732896010273),(59,972878684850667668),(67,1117015867320221816),(71,9445872513899606876325),(74,120960776315033),(83,1135039055412240449),(84,152837887868951),(86,127006546272400),(88,115459392512148),(92,69216611649737396645765144),(99,828750302635262088),(100,972895729361297556),(101,1253479),(106,139103389049016),(114,139103926198485),(124,563017030140862524),(125,76473708743164873556721784),(128,128657693253756),(129,58830650449961),(133,554661519984136834711439999124),(150,237708063293524588112805756934),(151,16779067611),(155,125357748953229),(163,1008911880453062808),(165,1139547061341659256),(166,4353895523839958990921),(168,28040298258440),(169,563017030878896187),(172,58337459990925593931382871),(173,125908309876820),(179,995412628188012701),(188,4612235519711112863829),(191,1324083581899038754),(192,1139548160047816861),(193,1324114368627269666),(196,68727060570157),(199,12961291464097503139772280117443756038),(204,15089733914611582828550),(205,14899937495),(206,127008090284233),(207,12349440044),(208,125906430763052),(224,4538331434431256477716),(225,53332622811168),(228,1117014211945234516),(230,16980123835),(232,6494033130149181694050),(238,66498742336049359281422377),(239,4353927053985890951215),(245,454903697559068697),(247,591806674035683027318484590732),(249,131957436268711),(250,68917073716747316226883649),(253,132504104607902),(258,34637770727460),(260,9445872497404179644460),(262,1126030214742630554),(269,918838790138994845),(272,869295894897672342),(281,1153058406757933216),(287,68725584339004),(288,486444291267928132),(289,8117522257818525302908),(290,486444291267928137),(291,138551887855681),(292,309514027361808098346775576621),(293,328785314866995220),(294,563005485335552041),(297,16711975012),(309,9335183030712350212309),(311,9445818439364708245664),(318,193137991266184144307630505990),(321,106115691405456),(326,328785315336847385),(334,1139548711078690936),(337,1139536614571597997),(339,139104060407995),(355,193138595802903439317183545348),(357,11953868503918762827780),(358,11953940561512800755716),(362,1053968221517553861),(363,1139547060267057264),(366,130307430449349),(369,179226167279687),(370,179227241021511),(371,179227241136199),(373,14362935495),(374,15436677319),(375,15436792007),(377,139100973129898),(383,8117526774615044055188),(385,119989614136314952796913668),(389,70126220951291138249777234),(390,8117490733171761979540),(392,141300197499030),(393,8560262142083443769353),(401,959353037191979033),(402,14942340130748496445506),(403,1085496718316232877),(406,9335047913925221113900),(407,123159799586964),(409,15705260236),(415,55531578957860),(417,283744370790965268),(419,67077592064087),(420,9445818464106203160752),(421,1085497817693896828),(426,5192893616969020610720845159334061),(427,954873080219353153),(429,123706736386205),(434,75264487748623468942917830),(435,1126002721985609872),(436,71637267518373420261245076),(437,101165875511440),(442,1382806831538728024125086144831037423671844889),(443,2751750152),(445,74961259984869154249482360),(448,12396644407632368042000),(449,12396716465226405969936),(450,2271867584580155762065474714730502),(457,626465669778012985095439220769),(470,132503030833310),(476,74961813544831647956795425),(487,4353854987594686259231),(490,564532698138107373520033136656),(493,8523368657784919367830),(503,127008023060633),(512,9224425985283003351194),(515,1013430876867567826),(521,12953575568),(522,995415928669397190),(523,137454121885915),(525,1153060609606533307),(529,8191345281055680061594),(538,563017031214399533),(539,37480611550194927575646228),(560,1135030266232471708),(562,1085493419445952713),(564,531478088451285062),(572,1010196855010560369844457848877),(573,40134926139417),(574,123160269373598),(575,123160269340830),(577,10201530392),(605,66497819944809625638117524),(617,29017208250474767954673670),(618,106114751766686),(624,8892375604548789969060),(634,128106528039079),(639,981896881705017517),(647,995412628389453981),(651,17614197983535865760860709009420877840),(653,16711688356),(658,14295531673),(671,1556633),(679,1117018612206338092),(689,1253439),(704,1153027619828375712),(709,1764762774112797123438590556241924),(714,69219120699701139239837844),(716,13503521126143666995246),(718,72846340934460285912645768),(720,8855491125252242292934),(721,72846340952470285435928749),(729,1286297),(730,120960574849172),(738,160631556160955848766570368327061680029702),(739,123315045777652445849600045),(740,15369674925),(756,129207985914043),(760,68726725025837),(772,5213205741666275139436277922758697),(773,98531808194118316653608998),(783,140753663172768),(790,382828510462550021),(798,4538250364689356136492),(804,7382745150),(805,40136872591377),(812,16711983148),(821,1751936541212590084),(822,14352044320389790793794),(823,1769950939722072068),(824,1787965338231554052),(825,3911146645022183063623),(826,1139543212447015105),(827,14794766178158820032578),(828,14610172612439680614406),(829,1842008533760000004),(830,15089787958356128956422),(831,120960776315028),(832,1745049),(833,563012082607071317),(834,3219725),(835,3173191286739758669840),(836,137451705688221),(837,14351918195407746891782),(838,14462598659850004201478),(839,16711843924),(840,14794640053176776130566),(841,106114550341789),(842,128654404575399),(844,3252501),(845,9445602261634053841053),(846,215510050996295),(847,563017030409297997),(848,3984951616471996645417),(850,3350807),(851,292756517445337105),(852,3219739),(853,1343645),(854,53330676514847),(855,2751528967),(856,1085497816955330684),(857,7859258841836089974932),(858,3318049),(860,1139548709266817108),(861,3219749),(862,3252517),(863,5192923331761314468430139832377428),(864,106113341882412),(866,3252519),(867,563017030812082268),(869,9150616453602135777341),(870,3219755),(872,7859173265745850376340),(873,3219773),(874,3219781),(875,3219821),(876,1157563659344281697),(877,14499618272979467206722),(881,3350845),(882,25994340245071138465562628),(883,65894279507321682803384404),(885,3252551),(886,3252549),(887,14362574967),(889,14698373290),(890,3285319),(891,1139532215987470420),(892,153825576576382887408247563797626697842692),(893,16644219000),(894,14610298737421724516418),(895,262472305979671137239970709570),(896,76170628526341552453451900),(897,15053020595190753755202),(902,2515256504055474295104290190131206),(904,15369347112),(905,137454121836757),(906,102262634979373),(909,22542404493329),(910,9261319493223376789691),(911,14698397883),(915,9445872513900143747292),(916,1067470223769706644),(918,18445188629502782599727253331441336326),(919,8117526774615312072845),(920,64383048450324653810204820),(921,88859811084654406353043464),(928,124259512500411),(929,9335119974268373172288),(945,614091105900288072827924979832),(961,128657491853468),(976,152464114619146117260595541753880369037318),(990,1153060609606770845),(1003,1139541013557977306),(1010,12483231802),(1015,418878750978547782),(1025,1053954475541373083),(1029,72846082657519208192385181),(1035,1139539363418030293),(1037,8892375604550803497156),(1047,9224403481030506987717),(1049,563015380873420860),(1051,76473302829213116002795564),(1052,140754468831467),(1053,9187487472685859733569),(1055,531475889428029510),(1057,9335183035107242082328),(1067,121509256011858),(1070,121502545199136),(1087,8449599696438547857609),(1089,118210050629780),(1090,71333670855769177309012108),(1091,14295474213),(1092,68726724984891),(1093,262470492037476332791580901380),(1094,62129789771821),(1097,11145265862019162060222019948144548113515840339974),(1098,12349390997),(1099,15436546197),(1100,12349391001),(1101,4353927053985891147849),(1102,436884902144081945),(1103,71335257271255916770336908),(1104,6788964824610383765577),(1105,1085495068914892973),(1106,1053962173800874068),(1107,14295531677),(1108,999917878962200774),(1109,1053966022695403578),(1110,123709555384477),(1112,1139548160517644445),(1113,1745060),(1114,16779067605),(1115,53332488675360),(1116,7584186471),(1117,139103389237435),(1118,12752191643),(1119,29017097570010325697363977),(1120,945860937524658324),(1121,15369437357),(1122,1745080),(1123,972895731307823254),(1124,1153058409308528824),(1125,1153058409979617464),(1126,1153060609606721693),(1127,8301958173908857495700),(1128,8302007727800892760212),(1129,972895731307413573),(1130,1139529467410686109),(1131,2150158270771006118235229424582662),(1132,1153058408234655928),(1133,2039956),(1134,16779067541),(1135,12349374617),(1137,17181909208),(1138,101715093749800),(1139,117108324352148),(1140,1153060609606852781),(1142,14295449750),(1143,1153058409979502793),(1144,47834460618772),(1146,9224317895593277235348),(1147,139103993389266),(1148,56631627382820),(1149,68725651243067),(1150,1031443076219478164),(1151,9150598474942250942508),(1152,68726255222829),(1153,1062977070912282820),(1154,74961702711230522906091640),(1155,106115422945430),(1156,9335119983066211024996),(1157,1139548708125474840),(1158,737830399441410366152093483020),(1159,67076719566910),(1160,127006143799446),(1162,9297996750854388424749),(1163,137451504263341),(1164,137454725931218),(1166,9335115476717939490980),(1167,8707908163813708046537),(1168,137451504132253),(1169,842261101785809036),(1170,1139548160853287085),(1171,1253524),(1172,9482765981148183789652),(1173,6308741171),(1174,981896881503576221),(1175,8191345281055881388189),(1176,61030076817476),(1177,973046562987130590398676901894),(1178,8389492796),(1179,62129655521297),(1180,55528088870917),(1181,59380540940324),(1182,1139548708125802560),(1183,9335169526511678734456),(1184,8117540287063797637321),(1186,1085496718383685828),(1187,990912329042010308),(1188,88515048620092),(1189,1085496718383702214),(1190,1040457422299799716),(1191,120960574963908),(1192,8449599696438547857613),(1193,563017031214735420),(1194,1121528813735911608),(1195,90716957876322),(1196,563009333827698724),(1197,68916889244808477934780557),(1198,16643981336),(1200,67627213692964),(1201,328785314464317460),(1202,128655344099495),(1203,35738289135661),(1204,24741763293189),(1205,118209178165392),(1207,1139547610761887937),(1208,328785314934104084),(1209,1135035763589218428),(1210,118210252177561),(1211,454914145604149268),(1212,454911396825079828),(1213,454910296172298260),(1214,508963389520060457),(1215,1013431424744005789),(1216,11207516196),(1217,486444290798067748),(1218,130298906443812),(1219,2474746159348609259838529245642818),(1220,828721711842762825),(1221,50583374045252),(1222,40134926172185),(1223,14429913254),(1224,454910296507842580),(1225,2039972),(1226,614086268573506929108521361473),(1227,15369347220),(1228,1581209),(1229,136895707750425),(1230,1581222),(1231,50583374045204),(1232,153),(1233,139104932921537),(1234,1581220),(1235,136903694819512),(1236,1153058407294894229),(1237,237708971094752496350132379657),(1239,2039961),(1240,136903627710648),(1241,1507485),(1242,104463671304228),(1243,53332488495135),(1244,954857684640211003),(1245,14295695517),(1246,531485236082286662),(1247,508963389520404553),(1249,120960776315090),(1250,454914145604149284),(1251,463926292795432998),(1252,4353895526037841059875),(1253,4169401049958951755801),(1254,67626139820052),(1255,25390430926758660729282566),(1256,31133492715770148257054724),(1257,68726725025851),(1258,10805772425),(1259,9335020892328396300436),(1260,139104999932013),(1261,6899861494824130789517),(1262,68727396352062),(1263,990894733097410708),(1264,16040427691),(1265,8389361724),(1266,75319298277412),(1268,1135036313747824852),(1269,531472590490353686),(1270,67626139820100),(1271,563000536661000252),(1273,454910297178931221),(1276,3763460089245669244944),(1277,130300517498972),(1278,1035951616198918188),(1280,3726656680788855390229),(1281,262472003526792244405626601478),(1282,8389492828),(1283,129205368479917),(1284,1071986469458567338),(1285,72846562344937564032180400),(1286,7969822190145295818900),(1287,837765198806908986),(1289,454910294360227845),(1290,53332153114694),(1291,544988887064944662),(1292,130307900031163),(1293,64878568783963),(1294,1126026363432034454),(1295,14429962424),(1296,563017030879158357),(1297,454910296508121096),(1298,81370639253572),(1300,8781695141208057897161),(1301,563000536660934676),(1302,64877696344126),(1303,6788910782514635481175),(1304,72543850990919974495199295),(1305,64877494984711),(1306,1139531116745236628),(1307,1130524467246309524),(1308,524328),(1309,16711688340),(1310,4362559533),(1311,55528357437448),(1312,1080961229026328735),(1314,837755296960454701),(1315,837764099160416317),(1316,3763523139640452431888),(1317,486445391383207977),(1319,140754468700379),(1321,15905726544),(1322,17614096571487847502423012084151386128),(1323,1153058409979633848),(1324,900805694293991495),(1325,12349317273),(1326,2292179709580896290950500717936646),(1327,304556826521888394964130463750),(1328,4169419070954866581540),(1329,531476438915391558),(1330,1053962173263904832),(1331,9335119974268373672000),(1333,1080992568060772464),(1334,16913014908),(1335,139103993372892),(1336,3800295016303744548899),(1337,1787985130246430754),(1338,123707608899741),(1339,262472608284849956899566780422),(1340,9445872512799222374520),(1341,1153060609002799277),(1342,91811972677640),(1343,67626878099494),(1344,10201767960),(1345,67077793439806),(1346,1121523315909402808),(1348,1139541012483776624),(1349,16779067607),(1350,1139541005369638956),(1351,2040038),(1352,11678310503),(1353,4362567739),(1354,59380809375812),(1355,262472608284872478747336753158),(1356,123314344747336099095494722),(1357,508962289740226605),(1358,30529029805962833669701636),(1359,62129319714875),(1360,108308674134052),(1361,90714608574489),(1362,9335137992513898610712),(1363,76473782579680766779424960),(1364,2039965),(1365,16711942240),(1366,53332152926267),(1367,62129319690299),(1368,53330676531225),(1371,139104395993275),(1372,53332152950843),(1373,9335119983066211024940),(1374,12433560423672857018372),(1375,2271892346101135253292025345753104),(1376,14610172622887255670790),(1378,869263454807752789),(1379,71939646596711531455782948),(1380,117655663812675),(1381,1677885447),(1382,40134926188569),(1384,47152018080079915230937104),(1385,436900843653201937),(1386,4362559520),(1387,66498742336044959355379774),(1388,15302230164),(1389,136353804124279),(1390,30830043577577799233355780),(1391,584378428267149782079415623825),(1392,16644579448),(1393,1062976521022054601),(1394,16643981376),(1395,15302402220),(1396,64875145715735),(1397,7584178277),(1400,53332421550100),(1401,62129588445220),(1402,67077793439838),(1404,16912654460),(1405,53330676514841),(1406,8301877101418111017108),(1408,463926292661215268),(1409,3578997148809330630676),(1410,463918595274473480),(1412,1220648),(1414,1031440873437167660),(1415,128657491853352),(1416,983080),(1417,1139548160853352668),(1418,46734747738132),(1419,68726725288021),(1420,68723839320109),(1421,64878769823791),(1422,5704802324),(1424,64877696081951),(1426,68727396483166),(1427,302093036623936559932040830997),(1428,119686534126683053747281926),(1429,8188248143),(1430,237708063957665923211175526406),(1431,67078128410655),(1433,68726725304412),(1434,136351992184951),(1435,53332421550106),(1436,1139548159443083374),(1437,121504424476732),(1440,427877700808679444),(1441,35738288857105),(1442,531457193703317524),(1443,68723839320123),(1444,1139548160047939757),(1445,35738154917935),(1446,15369511085),(1447,1157564199972110415),(1448,292766965087592473),(1450,105784551419031454325391380),(1451,1581213),(1452,16107708528),(1453,81368759738393),(1454,1324114368627286024),(1455,7248584771),(1456,8117549279966917795988),(1457,62129320009798),(1458,53836208575439373411277148594419032068),(1459,1360506088001651258648640794274103314287214596),(1460,118780688316700323622207492),(1461,53331616079897),(1462,1139541013222342768),(1463,1153060607928787101),(1464,125908443381804),(1466,950324398870159430),(1467,925775),(1468,1062976521022021796),(1469,508960090515800137),(1470,9932447752),(1471,1139543212379906244),(1472,1581204),(1473,68727060865084),(1474,2398355975301543174165),(1475,68725986992188),(1476,2147688455),(1477,9335106467319728668828),(1478,53332421550112),(1479,279807999890746491212096733190),(1480,1121523864859893944),(1481,1008897032951955500),(1482,1581093),(1483,120960776315037),(1484,68727060914236),(1485,61026049794084),(1486,59380406231075),(1487,4501537011179907784740),(1488,990909030103941189),(1489,1153060608197533883),(1490,2150158270771006118245676999639046),(1492,1947311891209171793384306454347780),(1493,15369347229),(1494,973055026759360682935169073188),(1495,563009333827960900),(1496,104465953988767),(1498,12886122560),(1499,563017031214604365),(1501,7584186447),(1502,6174711875),(1503,6510313551),(1504,16711663765),(1505,1745089),(1506,2040021),(1507,15369510956),(1508,454910296977907782),(1509,53330676514833),(1510,549504033309417534),(1511,50583642480708),(1513,1121523316177961144),(1514,328801260268757017),(1515,15033606240),(1516,140754468831419),(1517,1080989815187308588),(1518,35738154639377),(1519,980486294547344605760859947068),(1520,8389140539),(1521,68725987041340),(1523,1157563659343888481),(1524,118780098020886115820675078),(1525,1253400),(1526,4362567727),(1527,77380587521249745423573053),(1528,335879),(1531,170159296240658023963203384199825284186116),(1532,563003286044188704),(1534,959382179283705925),(1535,68726657876013),(1536,2271899778577775274351287710793772),(1537,1153060609002528941),(1539,9335183028513393541144),(1540,62129654865929),(1541,1884313),(1542,1085496718383702182),(1543,1085496718316462281),(1545,14698373292),(1548,59380406312996),(1549,486444290798026772),(1550,68726658211900),(1551,138002401026172),(1553,19948973304261590514712580),(1554,1153060607928934573),(1555,563012082741321764),(1556,1153027620029792432),(1557,9224425984183491723418),(1558,68726255263789),(1559,139100973129882),(1560,15302041700),(1561,108311895269461),(1562,549504032637960239),(1563,67077122039855),(1565,139105066909852),(1566,12752191637),(1567,120960574849175),(1568,12348334101),(1569,7527113843724837322876),(1570,1139539363417522260),(1571,436889300592893960),(1572,990894732896010380),(1574,14899929286),(1575,1153060608667132061),(1576,1153060609606901989),(1577,106115422945446),(1578,1062977070777917636),(1579,9335115469570643828884),(1580,1117008714118381652),(1581,1153060609606901933),(1582,1126029112009662618),(1583,39216708723984610932953954258514305074),(1584,1117021365079736440),(1585,1053962173263855674),(1586,1053962173263740972),(1587,1139543211641413805),(1588,8191345281055680061597),(1589,1026939476592099476),(1591,139105067155660),(1592,20771236197693223442921521586681020422),(1593,563005485268705340),(1594,990909030104334493),(1595,14765719765),(1597,120409275457693),(1598,8707921645472109142156),(1599,184665178586136593),(1600,436871705521209361),(1601,67078128910383),(1602,1153060609002922204),(1603,563003285440069652),(1605,84023923518899137250795537),(1607,869297544165146778),(1608,5213124025835954586834443059535913),(1609,4353940568083241074779),(1610,454910294360268805),(1611,8117486221324723634324),(1612,140754468946125),(1614,128108541304969),(1615,563012082606833700),(1616,68725987008574),(1617,1153060607123480733),(1618,9298276037813899034733),(1619,10805059646),(1624,454917444138770437),(1625,454911396825112612),(1627,2535581008456349590017015153819654),(1628,9261296970277437530260),(1629,626472621728836239143869087892),(1634,76473450488741795987030100),(1635,140754200232089),(1637,67626743660580),(1638,9297996777242667491372),(1639,8486367020564750008356),(1641,139104396091610),(1642,5132063715691321604581300913938580),(1645,77682819079764236257935552),(1648,1139548159443837101),(1649,1139548158436941981),(1653,454914145604182036),(1657,140754468700347),(1658,9335106465118758871104),(1662,40134926172177)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478301 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b6c1ab83b9052d 0x7d43f2827300b2 0xee614583ac83eb 0x7243e580a119a9) (w 0x18641478a3f0f22 0x20943d7802510e2 0x91c56d83570756 0x1640fa80b70812)) (q (w 0x3ec31c41f580ce 0x134429844b0546 0x18440fa814b10f2 0x2a9a07dc059048e) (w 0x21a4093846d10ba 0x91c147861101f6 0x7d402c806710be 0xefc13540fb8e2a))) (q (q (w 0x5cc5a48219123a 0x112c07d87cb0afa 0x52c43c804d10a6 0x13612381f500b2) (w 0x1e440e480a11975 0x134434800d10a6 0x2b6c1238619051e 0x101a006c1f500b2)) (q (w 0x9c4298c590896 0xf2c02c814b10f2 0xcba026c247001a 0x21a409389710116) (w 0x19c05b840b0f5e 0x164026800d104a 0x1e440508b7c801b 0x209403387af004a)))) (q (q (q (w 0x1332006c00d00b2 0x1634446404d8606 0x22540f88bc080b3 0x3ee44a8187045e) (w 0x61e11788db150a 0x320f8c5dd1385 0xb3c1994187830e 0x20ea123c3c103eb)) (q (w 0x61e03381871336 0x340c3822f1361 0xfdc11789a6830f 0x1f920c3c00d030e) (w 0x61c1368273132a 0x1f2c48288fe84d7 0x307438142a38f22 0x19f4313842b0866))) (q (q (w 0x20445ee8bed16a2 0x19c2fd88410e9e 0xa8c3f28261030e 0x21f413581871632) (w 0xb8c4e4426b830e 0x214c13588708547 0x61c59a426b830e 0x1f941308832859f)) (q (w 0x9ac4348029059e 0x9ae0c3885310fa 0x1a242ec86130ec5 0x9cc3f2879118f6) (w 0x9c43c800d04da 0x25c4ef42cf830e 0x153c1678b1885c7 0x9ac42981870f22))))) (q (q (q (q (w 0x21f2135c18710fa 0x1e42167c187185a 0x9ac00683f1115a 0x26c47e4303830e) (w 0x1f941bd8790865f 0x1f2c135826d04e6 0x19c44e8187059e 0xd5e0c3830310d2)) (q (w 0xdec46286fb0da1 0xd5c13087e50f22 0x61c43e82cf0f96 0xb3e0c3887104d6) (w 0x2841d1850f078d 0x9b413987e50f22 0x3416782d3030e 0xc0c434889d04d6))) (q (q (w 0x61c43e86cb00ce 0x26c1e2426b859e 0x21d41748086859f 0x52c01484050bce) (w 0x9ac0068067016e 0x61c429802710f2 0x2b6c0ce887480cf 0x9c16b40878bce)) (q (w 0x52e0c3826b10a6 0x340a580870051 0x19e033818710a6 0x112c2ed89410539) (w 0x7c445a408787e2 0x19c04383f10896 0x21e006818704d6 0x52e24781c30705)))) (q (q (q (w 0x28d463483e308fd 0xa9c334893f0742 0x2843088ca31242 0x217c1f188d4853b) (w 0xa3c14e87e51572 0x19c1d581c9001a 0x21c434826b0c32 0x1d92006c1870f22)) (q (w 0x24043b940678a7e 0xf404b8c48810f 0x7263ab87530436 0x9cc3ac826d010e) (w 0x21c13281c8810f 0x9cc13687590ee6 0x2fac3b540878ac6 0xa43b24087810e))) (q (q (w 0x72600685e11342 0x994228821b0ead 0x1dcc21289e30ea6 0x21c13682730eb2) (w 0x1dba043c5630392 0x9cc0e48759156e 0x14fc013808704d7 0x19e136806704da)) (q (w 0x21e04b88cf0435 0x221214ec7530eae 0xdc21280ef13f6 0xeb41ad80610976) (w 0x25c14e82890516 0x72414982650eae 0x342f080a700ce 0xa763a987730bf6)))))) (q (q (q (q (q (w 0x19c14e8b470eb1 0x1d5a033cbeb0ee6 0x2adc5528759147a 0x19c0e480270ede) (w 0x159c5c540679342 0xa7631a8c990c6e 0x132216bc42b179d 0x172c52f82c50ab2)) (q (w 0x19c4d087648607 0x1d7439a819880cf 0x278c45f842b0b8e 0x7242408299126a) (w 0x9dc3b987610eba 0x21c3ab875504ea 0x72413682730eb2 0x9aa043c2930ea6))) (q (q (w 0x21e1498087004e 0x2e63b98a810171 0x194c31d8c070c69 0x1dbc04380b90ade) (w 0x21e01380670392 0x114c5f740b99342 0x15bc3298ba30c76 0x7266158c7a8333)) (q (w 0xa9c5b6826b81be 0x2f6a1abc61114ea 0x29bc1ab87e304be 0x664013878f08a6) (w 0x66600685e10052 0x21dc5a08c370e19 0x9cc30382610c8e 0x178456580290902)))) (q (q (q (w 0x25c3bc4357801a 0x86404586a706ae 0x664053804702e6 0x24521abc00d0bc2) (w 0xd5c1bdcccd04ca 0xb0417c43578332 0xddc35d84e702e2 0x17c322898d0322)) (q (w 0x944b88c370522 0x1e4c3c0877f0bf6 0x11c02584c31756 0x6cc0148199014e) (w 0xd5c4cb808b1596 0x2872025c00d0bc2 0x23c45b8896b0772 0x8040fc82bb0bb2))) (q (q (w 0x14442d184e109b6 0x265c045804b071e 0x6cc2b9804702e6 0x17840cc80a70052) (w 0x1dda025c357001a 0x2a8c0b8c04b0d56 0xb06148847a8403 0x319406f86150391)) (q (w 0x1ee20e4c5710aca 0x102100c04b0402 0x3c4077845100e6 0x16ec06d82970236) (w 0x5c42c381a1041e 0x17ec3bb83570c8a 0xa41c7804b0f9a 0x66405382010a22))))) (q (q (q (q (w 0x3192020c00d0bc2 0x1a242ec861308ca 0xd5c020826d18f6 0x29c100804b0eee) (w 0x72400685e10332 0x17840cc80a70eee 0x1060258357001a 0x5c62ec8465183d)) (q (w 0xd6c2dd807301dd 0x24840f689e100c2 0x2be406d868904ba 0x5c4288838f0f26) (w 0xd2c2b2826a80e7 0x1ce3c9817100e6 0x191432381e10e19 0x48c10c808b0382))) (q (q (w 0x64414b815f023a 0x209c01282c1131a 0x2114409875100e6 0xd5c025804104ca) (w 0x66405380290902 0x1e52020c00d0bc2 0x1043d8871104ca 0x267c5aa40418332)) (q (w 0x1a4428b87170866 0xa424086a71682 0x342f085fb1656 0x277461b85930097) (w 0x342f085fb0c8a 0x5c63298a7a80e7 0x24c454e804d0df9 0x71410c404d85ae)))) (q (q (q (w 0x162c3108b9c8333 0x310a0d0cb1d133e 0x3d4078803d006e 0x276c57e41c981b6) (w 0x178401480971892 0xa44bf80db001a 0x3172100c00d0bc2 0x2e14025426b8c26)) (q (w 0x150c263804b9736 0x13421184250c46 0x277432284670752 0x1e0c30a825b04da) (w 0x1a7c39b877d0f02 0x1043c58c950bf6 0xb06135800d0bc2 0x8520ccc19904ad))) (q (q (w 0x71412e85db1182 0x1a1a0ccc1990432 0x9d414880bf0342 0x6863538c9504ee) (w 0xeb4250828b0231 0x142c2dd859d0b6e 0x1343c682bf0efe 0x191403984670b0e)) (q (w 0x22c03f81a113ba 0xd4401d802d0332 0xe2c64a85fb0d3e 0xb0400685e10052) (w 0x1043c5877d0e6e 0x1322026c0b70f02 0xb5c54e84cd17ee 0x2b040ab867080e7))))))) (q (q (q (q (q (q (w 0x62c1d8801f0bae 0x325403981a10326 0x342f085fb0d3e 0x277402586448233) (w 0x12e26384c50232 0xd6421286230a86 0xe2c02680730576 0x1df43c080290582)) (q (w 0x32542fd869f0e6e 0x342f080410f16 0x1ac1f484a6809b 0x1e344ee8c3708ce) (w 0x1c428f832704da 0x1e0c23184ff00c6 0x1cdc00685e1007e 0xfe1c787930bf6))) (q (q (w 0x74c0af82891369 0xfc01d8061034a 0x32741ee403b875a 0x127c24c850b00fa) (w 0x2e6c1a485bb00d6 0x277432284670b0e 0x188c2a184c50232 0x1e0c0318359084a)) (q (w 0x57c0d281a900c2 0xe3c01d81d903aa 0xeb415d82bf0efe 0x21407080e300e6) (w 0xa41d58c95009a 0x1cdc3be8781014e 0x17ec020878b0d3e 0x342f082010f26)))) (q (q (q (w 0x108a01dc2010eea 0x9b44ee84670752 0x281421285e104b6 0x1e0c30a800d0a76) (w 0x1e0c07185690af2 0x1e4c01d85690af2 0x342f080a70402 0x25c0208ad88077)) (q (w 0x184c106403f8076 0x175c1cd88d6809b 0x12d45ce81570ab2 0x9dc13a8303058e) (w 0x7c0c58103192a 0x342f081690326 0x19145cd870c80d7 0xa5c0e0811d06ea))) (q (q (w 0x64c00f806b170a 0x1784014848102d2 0x9943bb406b801a 0xee01d803f0f26) (w 0x29d43e4806b0f59 0x2d3c437880f0e9a 0x12040138b6f0ca6 0x10400685e10052)) (q (w 0xa7201fc03b0c32 0x184401f878f0ca6 0x178401480270076 0x66c177403b801a) (w 0x16f42858499061e 0x191423385871416 0xb4262811913ba 0x73c01b81cb0c46))))) (q (q (q (q (w 0x2dc00080ef084a 0xe3c15d837b0756 0x325403982bf0fa6 0x1f4439e869f0f2e) (w 0x1043ef85fb1656 0x178401480a704c2 0xb1a016c15f001a 0x4640c984b5003e)) (q (w 0x178464a85fb1656 0xb408d8297001a 0x1cf43cb821902be 0x25c02087df0fa2) (w 0x1ca016c03b04c2 0x22ac311851f0096 0x1cf45958029084a 0x32542fd869f0fa2))) (q (q (w 0xec13080410fbe 0x318a01fc00d0bc2 0x7642b4857901ba 0x4cc0738a0f03f2) (w 0x2dc01f8001027a 0xdec05380290756 0x1e5c016800d0bc2 0x1f6a01fc03b04c2)) (q (w 0x1264501830507ba 0x119c5cd806300fa 0x19145078a0b0b7a 0x4640d3853713ba) (w 0x147c2b484c503aa 0x109445580eb0c46 0xdec1d580b70002 0xafc3e9838f005a)))) (q (q (q (w 0x1cf434f8c9500e6 0x1f7c2fd8b2b0fa2 0x29c130803b0082 0x12e00685e10052) (w 0x202c631856918f9 0x12c07480e706b6 0x35c1d680730576 0xfc0af808501ba)) (q (w 0x2cac1bd80a70052 0x17ec34f87d10e7a 0x1f7c3cb8c95005a 0x178401d82610082) (w 0xafc5b3402d801a 0xe64659898b08e6 0x282404480b310c2 0x73c0e283330a3e))) (q (q (w 0x3bc212844108a2 0x21142f083ab0486 0x57c3f386070ea2 0x2dc57c8219194e) (w 0x19142c3837b0052 0x1f9c30382730c8e 0x21cc3d88c950076 0x342f08041005a)) (q (w 0x5dc05e8190807f 0x4442ea8229086e 0x6541d6824f052e 0x25cc0eb81d90a3e) (w 0x114407586b1010a 0x29c01484810882 0x1784139864706f6 0x33c01d87e70c0e)))))) (q (q (q (q (q (w 0x3401687b1007e 0x12c65380008097 0x341d580b70f62 0xec01687e704e6) (w 0xb1439185608097 0x306428f84cd0cf6 0x317c19985d30416 0x1ae06e81b308a2)) (q (w 0x174c1c58aa106b1 0x6540d3824f12e6 0x4073835b03aa 0x1ac41d68c9500d6) (w 0x57c06e80d70f62 0x181c01f80cf0096 0x1d4443987e704e6 0x29c1bd802d1026))) (q (q (w 0xa401383ab016e 0xec020800d0bc2 0xfe2298170805b 0x9c01f8a31052d) (w 0xeac05b82430236 0xb422986190076 0xfe00685e10052 0x15d455d825f18c5)) (q (w 0x18dc31d8c850c1e 0x1f22020c4530ca6 0x1043f1825f007e 0x1784014803b005a) (w 0x31ba016c027001a 0x194c5f7403f8c1a 0x1e3c3bc82610f26 0xa4013803b005a)))) (q (q (q (w 0x318a016c00d0bc2 0x2494612860d0c1e 0x1e3a01dc7e30ca6 0xa4013892514ea) (w 0x106308800d0bc2 0x96448481950d41 0x9b429d8a1918f6 0x1e3c2298293054e)) (q (w 0x2adc30887c90f5a 0x178401480270082 0x2492020c02d001a 0x114c227878f1876) (w 0x9cc14a811b0486 0xee30c80b70076 0x1de4229802f0531 0xe4c3bb402f8c32))) (q (q (w 0xbc1398a3d052a 0x10401d80b70c32 0x178401480270756 0xa62017c02d001a) (w 0x2a74449403b805a 0x10613b800d0bc2 0x1f32025ca9d0999 0x2ec0c7406b8e02)) (q (w 0x24166407d84ee 0x1bb403e89630182 0x1f613a8acb1652 0x1e5458489970f51) (w 0xe6447885d700fa 0x148438b864316aa 0x29543488c1d0a46 0x9d413b84811596))))) (q (q (q (q (w 0x10ac49a85fb17ba 0x1ac01689e30866 0x8ec136803b0236 0x342f08029005e) (w 0x19c40a885d680fb 0x1042af83210a46 0x2c3a020c00d0bc2 0x31ec50380f7007a)) (q (w 0x10205dc7750f2a 0x9d4594805f0dae 0x2f41d780bb0d5e 0x9c03e808b011a) (w 0x10ac21289350bf6 0x1ac01689e30866 0x8ec136803b0236 0x342f08029005e))) (q (q (w 0x46c03585fb1656 0x342f080290076 0x68a020c26d005e 0x6fc0de81610a52) (w 0x62c0aa890c80d7 0x14842ae8169036e 0x23c4343406b80d6 0xcc002800b0182)) (q (w 0xa8c337400b80d6 0xe64343896912c6 0xc6c58a85990ba2 0x70438686430016) (w 0x1b3436b86850bc2 0x1bac49980530e56 0x204c3d88b2900be 0xa424080270ea2)))) (q (q (q (w 0x342f0802f005a 0x48c13a82770476 0x1ba005c0410076 0x10cc5688a550116) (w 0x278c5ff84250856 0x9d413b802d0016 0x2e020803b0246 0xce59585fb1089)) (q (w 0x342f0802f0016 0x1e5a005c02d0526 0x2dc01d811b0002 0xb44f184250756) (w 0x2c13987e7001a 0x2e0168293005e 0x235a016c0250efd 0x298a017c8070e8e))) (q (q (w 0x20b4017403b8bca 0x10607e8342805f 0x1ae3c9845110d5 0x1be0b0817b14e1) (w 0xeda03ec1690315 0x2cec00040bb8736 0x33e4a48000817b 0x3762b885110b6d)) (q (w 0x572074c3090b81 0x4464e884eb0a52 0x2db4484856710dd 0x4760cb81e48233) (w 0x20da0a8c42d19d5 0x1f220aac7b90afe 0x55e5448abb0ace 0x57607a807101e1)))))))) (q (q (q (q (q (q (q (w 0x10b421383b30095 0x5c6130877882c3 0x63e44f803700c1 0x206a0cbc3390dfd) (w 0x2c3d1419985aa 0x6de2a4884c8343 0x6f667186bf0c69 0x72e15a82b707a1)) (q (w 0x1fda0e7c22b0445 0x98c3e741d3999e 0x75e1bd87ff0f6a 0x21dc3e38b190ff1) (w 0x6c602b81b083b3 0x1fdc3da81690f31 0x8062ab895883cb 0x2fc06180070121))) (q (q (w 0x83604c810a800f 0x6bc0d681ed04b5 0x1d6a0d6c5d9097e 0x8bc07d41af9342) (w 0x93e22c863a81f7 0xa7634981a5191d 0x1d9207ec0fd117d 0x121414c4087810e)) (q (w 0x17840c48bff130e 0x10a421885fb001a 0x15d42b380348547 0xb0630985de806b) (w 0x1c22163c0970f09 0x17f436342d78dda 0xbe6309871c85df 0x2642181caa90ef5)))) (q (q (q (w 0x58664a89c502c2 0x13ba167c3e3059d 0x1ed2182c58f02fa 0x23e43e3430994ce) (w 0xc0c3fe431b8f8a 0xd0e59984ca8643 0x13420e9c88703a5 0x155c1a4c34317fa)) (q (w 0xd460d987f703ca 0x1fac4d083230eb5 0x247c28887fa8647 0x12fc502853b0aa2) (w 0x109422b844514ca 0x2843ff82d3078e 0x2841d1832306a2 0xc1c07443238ffe))) (q (q (w 0x16e2074c3c3078e 0x1e82183c50b0b36 0x243c45b8279024a 0x74c15d82cf0fe6) (w 0x115c2228a65060e 0x1fa417880e9084a 0x178459080a10e7e 0x26343f540e98ff6)) (q (w 0x1fec1d680e903a7 0x14ec2a485430aaa 0x1fdc05886650692 0x1f3c0af81730c02) (w 0x1ed410683a30432 0x2844d0875b0646 0x3a63ff84810bda 0xb3e34f82bf00e5))))) (q (q (q (q (w 0x1e8453b811f17f1 0x814322411f885e 0x131c38d811f1736 0xbbc2a482cf00e6) (w 0x2eac3fb8c950d3e 0x17842fd89a10eb6 0x10bc39f87ed0fd2 0x47e3ff80e90fe2)) (q (w 0x2632102c08d12f5 0x1d6c5c381b5836a 0x47c3da80e90fe2 0xb32183c5b30ffe) (w 0x27bc3748a2b001e 0x10bc30e85ff0cda 0x31542ec88f4859b 0x1fcc4c582bb09b2))) (q (q (w 0x75c4d980971106 0x1fac28882cd01f2 0x156c3fb87fb060e 0x1ed42ab85470aa2) (w 0x1fb43f4853b023e 0x1ffc07487f1085e 0x3a458b87f081f3 0xf32074c0f90ffe)) (q (w 0x5a44ac401b8036 0x11e431240f98aae 0x12240cb411f8c4e 0x189431485af0bfe) (w 0x1db20cbc5511732 0x2b543f042cd9816 0x86465d81750216 0x26843b6812708b2)))) (q (q (q (w 0x1784014884f0136 0x1fe42408a8f10ea 0x994151410b8f1a 0x83442d87c7116e) (w 0x49c240880d1106 0x1f8405087f90eda 0x42c43b8be10f1a 0x178401489a1109e)) (q (w 0x1fe454788750902 0xa8e468878c8217 0xc1e31d84a101ed 0x21dc6168be113f9) (w 0xb6409b834f060e 0xfc43c6844d078e 0x21b4005884f0546 0xe8c04d810b10ca))) (q (q (w 0x1fe4166800b109e 0xfc45ad88208547 0x42c432844b0786 0x213c04d87ab0746) (w 0x42e3fc82cd0016 0x278c21285950f19 0x1f1c0ec826504da 0x26c5f087e1132e)) (q (w 0x21dc3fc800b109e 0x42e16682a30216 0x258a063c093018d 0x8ac44b41d98146) (w 0x2e02085c10b1702 0x186430442a3987a 0x2040268400859b 0xfb42fa4081842a)))))) (q (q (q (q (q (w 0xc8e4d580c4860f 0x123424784290e59 0x10d21a7c6410b12 0x5a41a1435184c6) (w 0x15442d743578aae 0x17fc214862286b7 0xdee0cb829886eb 0xe2e19480df192d)) (q (w 0xa740d280e703a9 0x59c07843938d26 0x184432886368753 0xab40fe8282875f) (w 0x2e3c2d542b18562 0xee621788fa876f 0xd421dfc06905f5 0x2c05c43518c02))) (q (q (w 0xf0623389dc8173 0x12421e8c5490b51 0x1b7c1334125824a 0xf9621580ba87bb) (w 0x42a1f6c8c90215 0x138c17644018a06 0x101625e810a85db 0x42a203c4c10215)) (q (w 0x13dc085440989e6 0x108e278810a8817 0x42a21ac4f90215 0x13ec085446389fa) (w 0x11ee280810a88f3 0x42a23fc50b0215 0x143408544898a0e 0x12d6282810a893f)))) (q (q (q (w 0x42a25dc4e30a31 0xba408544bd8b3e 0x6160c2810a85d3 0x42a1edc3db0215) (w 0x138c44b44c1929a 0x1386563810a89b7 0x42a277cb790215 0x67408544f195c6)) (q (w 0x2b6056810a833b 0x42a185c30b0215 0x2dfc08544f397a6 0x13e6606810a89ef) (w 0x42a27dcc0f0215 0x168408544fd9206 0x140e514810a8a03 0x42a023c0470215))) (q (q (w 0xfbc0854327864e 0x141647b810a87df 0x42a283c9110215 0x252c085436586ca) (w 0xc6e271831a8a13 0x42a07dc4e301f5 0x1784006410b94ae 0x142e1f183d689c7)) (q (w 0x143632d85ef0a01 0x143e2388b2f0919 0x214200ac0150dc9 0x26c39441b7836e) (w 0x146611b89b28a2f 0x148e168851309b1 0x91a294c28304b5 0xf8c1ed424781ca))))) (q (q (q (q (w 0x22c41c58cda8a67 0x1e2405084591946 0x212c51e87dd0c22 0x17b443585e10052) (w 0x322014c1b3051e 0x26843b440c987ce 0x177a2a3c84b0016 0x11643c4454f880a)) (q (w 0x183c0fa455d90d6 0x133425785050bbe 0x15741e382bb11f2 0x8640af8b930746) (w 0x21ac2a380290136 0xa45ad881c8053 0x26c4d087690f4e 0x26843b4800b1096))) (q (q (w 0x151e11a8c908053 0x1e240148b570fe9 0x157620086748053 0x21a22afc9a502ea) (w 0x146a28cc0290a32 0x14643c4456382ea 0x1fd4014800c8a33 0x2c1bd40298a32)) (q (w 0x161c23d437b84ca 0x14665eb8b8088f7 0xcdc16582d70701 0x15961428a9085af) (w 0x278c3ee84250b29 0x218c050826d147a 0x1e9c07c87891632 0x212c01487c304ca)))) (q (q (q (w 0x1da428c87f50016 0x83610685719342 0x5760ae836701e1 0xa742bc85691005) (w 0xea21c9c5710726 0x1bc430543a981b6 0x8ac3fa457382f6 0x15c401e89228afb)) (q (w 0xdc141821a8b1f 0x37c22e421b8ae2 0x163c10d80ef01ee 0xa430c839317ae) (w 0x15c43fa81ff0f12 0xa14143818e8437 0x281429d822b0552 0x1864000842513d2))) (q (q (w 0x1fd40ff87890f4e 0x2c014821b0ae2 0x88a0c7c84b0ed2 0x7462b881d112ca) (w 0x744076c0ed1701 0x8ac3c48693050a 0x15c40d98bc710c6 0x69c07681d483a3)) (q (w 0x218c25881d10ad2 0x15c40d981ff178e 0x1fd43c4818f0d26 0x212c3b4800b0436) (w 0x69e555886881db 0x2c10d40ed81da 0xb3a0e8c84b0ed2 0x8f4322421b8c5a))))))) (q (q (q (q (q (q (w 0xbbc26285990bae 0xecc1d889e3140a 0x2c9c5f480730e4a 0xa1e2f086010d3e) (w 0x28c0c2822b0441 0x11c4314221817e 0x76c3168221050e 0x1d240c7811b0d26)) (q (w 0xa43d388311012 0x2c3fa87890b4a 0x3b42b8884b0ed2 0x26840d381d10fba) (w 0x1fd45a6857081db 0x212c0768867004e 0x8ac34d8000831f 0x218c2a48a05084a))) (q (q (w 0x21a43308789031e 0x8ec3d385711556 0x9c3fa80290c32 0x2dc42580ed10ce) (w 0x8d452d8788831f 0x9c3fa818f0ed2 0x63e07688671096 0x1a4c26a82810555)) (q (w 0x1fd43c482b10262 0x63c3ee8571004e 0x219c30c85ed0cc2 0x63e014884b01da) (w 0x219c42580270af9 0x3b60d3818f01da 0x26843c4820d0fb9 0xa407687f517c2)))) (q (q (q (w 0x255c10c40298a32 0x14b427e40ed895e 0x13a20c7c4350a02 0x17440d3c35f06c6) (w 0x9417d41d1879a 0x8861af835d041b 0xa061af835d1791 0x1974143c00d0fd9)) (q (w 0x10bc24542cf9082 0xd841ae83ff0052 0xa42178bbe85f7 0xe4e2f682cf859e) (w 0x118a1fdc3fb0051 0x183c12343ff85d2 0x20a2123c5db0c1a 0x17e4321445d8172))) (q (q (w 0xa2280c36106c6 0x195c01443f187e2 0x4fe09f80288a33 0xa21f9c3f30051) (w 0x197401443eb87d6 0x15f632980288ae3 0xa2225c44b0051 0x126401443f587ea)) (q (w 0x163e32f80288933 0xa224ac4950051 0x4f4014445388a6 0x4e609c8028827b) (w 0xa2226c44d0051 0x113c0144387870e 0x11462288028889f 0xa2224c4490051))))) (q (q (q (q (w 0x125c01444938926 0xe3e1c78028892f 0xa21c8c3910051 0xe5401444a38946) (w 0x127624e8028872b 0xa21fec3fd0051 0x128401443e987d2 0xf861f080288943)) (q (w 0xa20a0c1410051 0x10f4014449b8936 0x10fe21f8028887b 0xa2220c4410051) (w 0x4cc0144135826a 0x50e0a180288267 0xa2256c4ad0051 0x12a401444a5894a))) (q (q (w 0x12ae25580288953 0x1182014c4a70051 0x120423e44618902 0x51e240814688fb) (w 0x100a253c4810cd1 0x120422f44038902 0x526240814888bf 0x199a0a2c4810289)) (q (w 0x112c37b44818902 0x29e27180a68b2b 0x91a2cdc445125d 0xe2406e424787e2) (w 0x4360868bb081bb 0x5321c4c26515f5 0xca40cc459d8bd6 0x167e00b8c228333)))) (q (q (q (w 0x16fa1c5c4450715 0x168603081fb097a 0x2eec29d85010c71 0x168e2f08655107a) (w 0x168c2d4c425177d 0x112c31b45a38a32 0x159c5dd883c8b6f 0x168c30686350a76)) (q (w 0x170621f83328b7f 0x14022e3c6371932 0x16fc2e385d38bc2 0x16a431b45bf8b46) (w 0x168e2d185bf0ba6 0x168c420849f1345 0x1d82143c2870b47 0x16a61fc83f116d6))) (q (q (w 0xea04ac44b0129 0xba01dc36106be 0x2c01d876107de 0xc5c028804f0092) (w 0x1fb4143831f063a 0x26c414402f8b46 0x7d2143c02f0077 0x28d41d183c50a0a)) (q (w 0x1fb401788290b52 0x1172017c2870b46 0x1004284828785aa 0x2ddc41e445d89ee) (w 0x210222ec45d0b47 0x26c59583650bc2 0xbc2ae86071702 0x157406a87d48abb)))))) (q (q (q (q (q (w 0x8343b0455d880a 0xd742ae85a9846a 0xbc40a879f06be 0xfb222ec45d0fda) (w 0x1784595455d8ca2 0x1f54303855d1082 0x141206ac40501aa 0x20f427b8287074e)) (q (w 0xf5422e82eb16ee 0x14418b831d009e 0xa1e017831f0092 0xa1c3f685a901a9) (w 0xf5440a835f06ba 0x14418b831d009e 0x1e7c017831f0092 0x354307812e81ab))) (q (q (w 0x13c02483d5080a 0xc7c18e831700a2 0x10945df857c8093 0x1f5429d82a70c6a) (w 0x2cac2e586070996 0x20f40af85e10a02 0xaaa027c04916ee 0x50c0fd80518826)) (q (w 0x168a06ac61f026a 0x1fb432882370216 0x13e0278841001a 0xd7417b82bf0075) (w 0x124017881506be 0x1d82017c04f0432 0x74201dc7ed0016 0xbc2f5836106be)))) (q (q (q (w 0x69c0174049905a 0x20a2027c5cb0b86 0x232c46c88350502 0x12432688ef102a) (w 0x1262d18841045e 0xbc2f1804f1655 0x113c31d402f8092 0x13e22785c08093)) (q (w 0xf420d3c2e90a15 0x247a0e8c36306ba 0xcba140c489080a 0x74441e428787e2) (w 0x74641a802f108a 0xce2f0802f0065 0x10f44e143179082 0xc7e0b484e0863b))) (q (q (w 0x2102197c49f0bed 0x331a019c033178a 0x2114110876105f6 0x8860198829005e) (w 0x20a411b82390075 0x74201dc5f30066 0xe4c01d85150a26 0xcc414802f108a)) (q (w 0xec11088148077 0x21142f682cf0f3e 0xc5c0198829005e 0xce2f08642805f) (w 0xee3ab800b0f69 0x74620f84210bbd 0xc3a110c69b0b01 0x83c26d42398722))))) (q (q (q (q (w 0x18343eb42cf9702 0x11544a742fb8c1e 0x183416a803f062f 0x21a16ac60f0bb6) (w 0x1fca1aec00b045a 0xd7e045835d11e2 0xd7c40c89710ec9 0x51c24b84a107b2)) (q (w 0x18ec2a382cd0236 0x84c04586110bb6 0xb5404b809300fe 0x137c1a682d10576) (w 0x51e2ec803f0af6 0xb360a382d50f45 0x51c16a835d0f31 0x90a0a3c213059a))) (q (q (w 0x51c11a82cd854a 0x184430c82130c76 0x15ec26f834d05aa 0xfe10c803f0bb2) (w 0x1ff202dc05b1481 0xfc00689a51326 0x51e0bb81ce807f 0xa941508c3d0429)) (q (w 0x26641a6863b0486 0x176430c84d90666 0xb54307860d0c22 0xb3c200421385f6) (w 0x266455187648543 0xa9601f82d50f46 0xb4611584db1701 0xb5415288190912)))) (q (q (q (w 0x260411342a58426 0xd361158b8100fe 0x154c2a08a771355 0x16ac2d6817d003e) (w 0x16340c5819317e2 0xfc0af834c86bb 0x1e741678488869b 0xb3e109803f069a)) (q (w 0x2e0403f8a7d044d 0x1dc4012834d8456 0xfc0af87af1332 0x57c1a6435f859e) (w 0xa8401f434d807e 0xd864cc876e8543 0x280a1b1c1430825 0xe4658e8399162a))) (q (q (w 0xf7c1c889990ecd 0x1914323858908ce 0x2e04045826d043e 0x2c6c4ce84f5187a) (w 0x9401182a106c2 0x8ac5c0834d0026 0xbc410985f90bb6 0xa94167835f0bc2)) (q (w 0x1d64012834c8027 0xb3c30880131332 0x8e28c80488027 0x26cc22d82cd189d) (w 0x4c58789990eea 0x183c30686110c32 0x2852009c2fb05aa 0xbc33c404985c2))))))))) (q (q (q (q (q (q (q (q (w 0x87e01786fc8427 0x14a150c02f0d15 0xbc3464053805e 0xb360178690854b) (w 0x1c0a167c02f0cf9 0xbc36d434d805e 0xd86017867686bf 0xc921c9c02f0cd9)) (q (w 0xbc52a4325805e 0xf560178bac87a3 0x30021ecc02f0dfd 0xbc46b441f805e) (w 0x11760178ac088b7 0x297224fc02f1659 0xbc2e244db805e 0x13d6017858a89c3))) (q (q (w 0x2f7a280c02f1531 0xbc638450b805e 0x4b6017812c8a27 0x2a7213ec02f04f9) (w 0xbc52f4515805e 0x1601780048a83 0x18f22a3c02f0d0d 0xbc0e04553805e)) (q (w 0x17e017805e8383 0x12a2aec02f1749 0xbc1c2404b805e 0x9260178248870b) (w 0x1ca2c5c02f1115 0xbc0884073805e 0x58601781608223 0x3f22d1c02f157d)))) (q (q (q (w 0xbc0cb40fd805e 0x47e017811e832f 0x86a1bdc02f06f5 0x26e43ec402f805e) (w 0x5cc16a86110172 0x9ec1ae421b807e 0x11943fd8a8315ea 0x1fa4065875b03a6)) (q (w 0x17e42ec81730f6a 0x183c199803f02be 0x4c30887cf0c1a 0x4c10d87990436) (w 0x1fac551803e86bb 0x1834307833309e2 0xd743cc81af05f6 0x148a009c21b0026))) (q (q (w 0xccc00982fb0bb2 0xaa20d7c60f0c1a 0x11f408b805b021e 0x266403f840307be) (w 0x17d417683330046 0x28ec11b83ed12aa 0x183c30685db0ca2 0x5cc00982fb05aa)) (q (w 0x61c181803f035e 0x127a009c0130bda 0x19c4109402380d2 0x1efc13289e2807f) (w 0x114a034c425125a 0x9b403488551562 0x1d9445286130d12 0x43e2a88a0480d3))))) (q (q (q (q (w 0x1d442a85bd10a2 0xa7c14d80ef0c6a 0x1a43f886930506 0x265c3df8215084a) (w 0x14dc34481ed009a 0x184c04b80db04ba 0x12026c5b3114a 0x64c0df85af067a)) (q (w 0x97c5a5829304e2 0x9940cb8298800b 0x1d60f8871280d3 0x45e16586ed043d) (w 0x3d20c3c39f034d 0x177a07acc970e5e 0x10f443f4197895e 0xfa40ce41a78742))) (q (q (w 0x50c09a85a0835f 0x107423e41bf8b1e 0xac209897483db 0x2bc1188141019a) (w 0x2be25e85ba8057 0x9dc5e582cf023d 0x3362fd829304ea 0xa9c609804d08bd)) (q (w 0x47e21f88a4809b 0x7c622884411259 0x57630a80df02b9 0x31ec04b830d1149) (w 0x1e1463d88a508a2 0x1fc413987d904da 0x9c62ca86368437 0xa6e1a28521083d)))) (q (q (q (w 0x25c14fc15d16c1 0xfec1f582ea85ab 0x2a444c7840285f7 0xa1420988e30286) (w 0x220c424430d846e 0x604452433d916e 0x159c08f435d94de 0x24a431a86371932)) (q (w 0x46c171411f90a2 0xd721efc4250532 0x7c033435d8c22 0x320c0c98277059a) (w 0x1d1442681690c8e 0xb2c4c242cd89c6 0x263422e86ed054e 0x10ec569864712d2))) (q (q (w 0x19c16681690e1e 0x28f43ec835d109a 0x215421284e30e8a 0x103c3028319081a) (w 0xd762ba8cc4859b 0x1821a1c5490685 0x1e121f5c1350286 0x138c4ee441d85aa)) (q (w 0x25c212833c883f 0x86c3c2812705aa 0x281c147817300ce 0x7c410c8ab104da) (w 0x19c3c282d5012e 0x6f43c2415b82b6 0x43426a41bd8c1e 0x9fc11582b10556)))))) (q (q (q (q (q (w 0x10520adc15b0fe2 0x8ac11041f185d2 0x54e0a987f08437 0x8860ad89d30fb1) (w 0x1fc4158c21b0f09 0x65c26542218442 0x15b40de88a4867b 0x6f611088550afe)) (q (w 0x88631a86b90c75 0x7bc0ea41bd837a 0xa1456f841283df 0x54a142c32b0556) (w 0x56c3ec86010436 0x54e3c281bd10aa 0x20dec9b30f09 0xa6408d87850b66))) (q (q (w 0x9843008627084a 0x1a3c42987a30fb2 0x13d42a3415b82b6 0x10560b984ee8437) (w 0x1fc221dc2eb0869 0x21520adc2b102b6 0x54c29d815b0442 0x160c198845e82a7)) (q (w 0x8860a98ae682b7 0x15343d181690009 0x54c3df82210fe2 0xb5a002c851109a) (w 0x16bc604800905ea 0x15340b4819309a2 0xedc166848c8563 0xdcc32082770f0a)))) (q (q (q (w 0x30b45588937024e 0x16bc2d580670562 0x1d1440287f10f46 0x21340a987bf0a9a) (w 0x79c11142cd90a2 0x30a4156807b040e 0x54c166827f0456 0x2f62002c0050fb2)) (q (w 0x54c42a86110102 0x5b416184cc8103 0x79e131888882db 0x81e21f844f1149) (w 0x18344528c4f0f09 0x1442a835d0c6a 0x18dc2238784800b 0x2154002860f0447))) (q (q (w 0x1e8c13280f8800b 0x1fc400281530f7e 0x1e12002c84d0442 0xb0e3f8822196ae) (w 0x14ec2b785f110a9 0x1fc400281530f7e 0x189c1ef8784859b 0x54c3df82650bf6)) (q (w 0xb345ec88550fe2 0x1f640a989b8859b 0x104a166c7f1059a 0x88416642f5872a) (w 0x30a408681fa8443 0x1fc2086c22b0c3e 0xe2416141fb9332 0x6243df42c38eca))))) (q (q (q (q (w 0x7ec110885102a6 0x7ee0a987bf0586 0x2154161c01318a1 0x22920fdc00503f6) (w 0x4c31b8c99082e 0x7ee0fd8005080a 0x15445ab85f10fe1 0x21440fd8855059b)) (q (w 0x1e140a987bf0442 0xcc621f863683f7 0x9c21aec0130c6d 0x4f403042718026) (w 0x214416687be872b 0x7ec3c2827110aa 0x7ee0a980050442 0x88442885511172))) (q (q (w 0x7ea138c1530f7e 0x9b41108851155e 0x20613880810fb2 0xab403d805b0289) (w 0x81c0a980810556 0x15ac45287bd0442 0x4c31b8c990c6a 0x1413888551332)) (q (w 0x88c452407b8456 0x4c64c86350ad6 0x8b43b2837b10aa 0x214400287bf100a) (w 0x8840a9807b0fe2 0x152c26d407b837a 0x206238846b14ee 0x54e1328b0d0f09)))) (q (q (q (w 0x9ba0dec44b0c65 0x152460d41fb8b1e 0x88600f8190840f 0x162a111c22b0545) (w 0x172c2648cb1058a 0x9be1778b9d0c46 0x302085c65b0215 0x2011c0bf0046)) (q (w 0x2e43c240c18476 0x33f43ba42718ef6 0x9c613888b302be 0x18e2151c06d0915) (w 0x13941a342cd8ade 0x11b42e883cd0b96 0xede2368ad286f7 0x1e82151c2a30919))) (q (q (w 0x281415185490aaa 0x26ec3d143df85de 0x1bac10f44178eea 0x1dea272c52705ca) (w 0x2643a940e981d2 0xb7c5ba82fe8133 0x175c1bd84e489df 0x180c1af437b8c7e)) (q (w 0xdec17283470de2 0x2561fa809486f7 0x12b61f8838f0959 0x19a272c167053d) (w 0x13c600583ab0026 0x1da02ac05506d5 0x14e203bc0ab045a 0xf84463436b880e))))))) (q (q (q (q (q (q (w 0xe64236830a8a47 0x14de4d087568a4f 0x56a29cc443128d 0x56e1d7805d06a6) (w 0x23e009808f1349 0x104a1a9c237033d 0xd4c01d454780c6 0x159e5e287ca86a7)) (q (w 0x2dc2b383530f7d 0x11f21a9c7cb0a6e 0xfdc1974537822a 0x113465087cc87ef) (w 0x332c487456788b2 0x22740e185528aeb 0x8ac3da8127121e 0xfe423687570aa7))) (q (q (w 0x1edc2b38b9707e2 0x11f422645839376 0xf6c4548b97022a 0x1f041f1839f05d2) (w 0x456050838b0b06 0x159c3e088d30635 0x168615d88f88b07 0x23f43e285830792)) (q (w 0x45608a80a102be 0x1d5c3e0846d0aa5 0x4541f883f907c6 0x31aa08ac9bb0f6e) (w 0x20ba2a9c1150142 0xe2c1d183c505f2 0x18217cc5530142 0x21409e85538a0e)))) (q (q (q (w 0x23e407a80f701b2 0xf1c15d81370aea 0x1f143e0815f0ace 0x159e08a80a10746) (w 0x165c22d8a970249 0x19142a1850f08d6 0x11643e685fb13ba 0xaec15e83c7084a)) (q (w 0x1edc39d88f91276 0xb02092c3530bc2 0x36c07a42c1880e 0x4941608c6508ae) (w 0xe7c1f383e10eae 0xe2c0af87c50ace 0xbe408a87b90142 0x115c2f48c64822b))) (q (q (w 0x4541d180db01ea 0x22a207ac0a10716 0x111417483db0a6e 0xea08ac3e30786) (w 0x23f40ba403b9342 0x8b404f83f9042e 0x1ed45f087b2824b 0x2bec1f842178f9a)) (q (w 0xbe64f184250cfe 0xf9e22683f10cfd 0xf1447e82bb0635 0x2841cf83e3022a) (w 0x164c1db855c822b 0x319406e81748637 0xd3c39687c90a3e 0x70c24784290636))))) (q (q (q (q (w 0xd1c23688b70b0e 0xf9c5f381150f82 0x9d413b82f90522 0x17ec10b80f50716) (w 0x1cec05088a702be 0x4943ab85ed0f6e 0xd4c3e6803b0f7e 0x3763bb87950f6a)) (q (w 0x9d461b8a7f0c91 0x129207ac59702fa 0x112c1f8857d071e 0x1dda08ac46708da) (w 0x22cc3df4217914e 0x286463242f98076 0x32641368443148e 0x2ac431b88cd0c6a))) (q (q (w 0xd4c2f68afb094e 0x31da18dc5a50f6a 0x1eca1a7c44b07e2 0x2ac418d82730c22) (w 0x4c0ba431b8f6a 0x55c458877686a7 0x110c166817482af 0xc6c3e4835302ae)) (q (w 0x37417c8757069e 0x37601d87bf024a 0x1a043ab8aa3042d 0x1ee401d87bf0f2a) (w 0x7840bf403b81ba 0x10ea06ec4e909da 0x4961f883e10a3a 0x18c2398477196d)))) (q (q (q (w 0x9b420986470c8a 0x4c2a741578bf6 0xec115819e842f 0x174401c80728077) (w 0x17f42ff821e8073 0x842738a48833f 0x24c454b82fd05ee 0x15541a6402183c2)) (q (w 0x7b217bc2ef0c46 0x146431d41138226 0x91c009895a83db 0x2c03342f98bb6) (w 0xd4e04f83c88637 0xb2c00780090189 0x69e1f881a68597 0xede1cf83e10785))) (q (q (w 0x1464225860d0c6d 0x8615d80208793 0x16ba1f3c4a101ed 0x4c3ef43f986fa) (w 0x7d41e3443b8c22 0x11162ed860d0c1e 0x77a1cac1330729 0xe6c2c541df83c6)) (q (w 0x109c1da41e3876a 0x13a40f0859e88af 0xa92252c5e305c2 0x286a090c1210252) (w 0x164c27544e788d6 0x151449d816502fe 0x6410986c508b6 0x1d9a0bfc4b10bc6)))))) (q (q (q (q (q (w 0x116a275c76507c2 0x16741e9839d014a 0x41c2ce439d85c2 0x1b2415b81cb00a6) (w 0x78400c80dd094a 0x5a417085e309d2 0x192c4e384b102ca 0x5b425884cd05c2)) (q (w 0x10c33840dd8962 0x59638d85a2820f 0x5b6217837504dd 0x72e1518c830f41) (w 0xea0a7c14f02dd 0xe41da416f83fe 0x14520f0c2bf192a 0x10140c7408d811a))) (q (q (w 0x10d429a8918831f 0xef42f784050a1a 0xade2c0803a84df 0x12e40bd86f50c15) (w 0x2a605480150d46 0xbdc2358c8307bd 0xa921dec5e1085e 0x191a1e9cc830546)) (q (w 0xdd21efc5e108ee 0xf321bac4291926 0x19242e785cd06f6 0xdee236834709ce) (w 0xf3a1dfc06d077d 0x15442d543cf88de 0x25cc2298782886b 0x11bc227806a88df)))) (q (q (q (w 0x238c24d823280d7 0x8dc462446f8ae2 0x26cc230846e88ef 0x23a2237c23708ee) (w 0x2c42444778026 0x228c01d449b8ece 0x12e6005876a894b 0x318220ac4150075)) (q (w 0x1aa286c43f089e 0x7fc157406b8882 0x29dc33983048a6b 0x11b423884e1096e) (w 0x16341bc837f06e6 0xd7c1e7869c860b 0x1734301854109d2 0x1924321817d0b96))) (q (q (w 0xdcc273830500ca 0x1962c6837906fe 0x18e2182c5e31379 0x11643a943738896) (w 0xb3425344b7810e 0xa3c25b801306ba 0x14e225bc00d0bda 0x15b419984c90576)) (q (w 0x112c1b98ce10a76 0x150620783d889d3 0x1d4a2b3ca7b0075 0x191a2bac0870b36) (w 0xdc41be8a030aba 0x12542ba437189c6 0xdf416c853886fb 0xdf604384c305e2))))) (q (q (q (q (w 0x1d7c1f8819709d1 0xccc1d085b706fa 0xdcc2b6844b19c2 0x28d20cbc0870076) (w 0x112c67083330132 0xdf604383730ada 0x13ac3af83710b5d 0x19142c4837d07e2)) (q (w 0x1d6430382731636 0x15b4199840d032e 0x1d741b98ce10a76 0x21c22583ab0e6a) (w 0x1d520cbc03b09c6 0x65c04383ab0562 0x33cc51e8758832f 0x15f40de85770076))) (q (q (w 0x21c22581970ede 0x6f62be8726832f 0x21a1b8c4051169 0x22e42a7437d86e6) (w 0x15ac2bd83330742 0x6f43b7837d0a76 0x21c22581970ed6 0xf41f38c56832f)) (q (w 0x1d4c225863b0142 0xdf60cb80871216 0x9cc1be89670075 0x145c0cb86110eb2) (w 0x21c0cb85db1216 0xdf61f8887e832f 0x1d7c17e82bb18e9 0x17ec313842506fa)))) (q (q (q (w 0x1d4c04389010ed6 0x1cd407e827709a6 0x2c641328bed0532 0x21c1d181970ee6) (w 0x1d6404c829e81fb 0x10943a9829304e6 0xec2fd80870c4e 0xdf60cb877301fa)) (q (w 0x2643a9844d053d 0x1dcc04382610eb2 0xdf407e803b032e 0x15742908b2481fb) (w 0xa4c14c8129090a 0x189c49a843109c6 0x3f439a875d17c6 0x13943a941298bf6))) (q (q (w 0x98401d87590132 0x4a6043812904ca 0x21c3a984590391 0x26c09487730076) (w 0x6c40a44197810e 0xf405880f70006 0x18e42ed860d1216 0x210c31b40038aee)) (q (w 0x28400184a7049e 0xec0cb875308b2 0x342f68087051e 0xe094877301fa) (w 0xe2c4588cd3094d 0x1d4c3088ca30142 0xc0d9825f0eb2 0x21c00685ed051e)))))))) (q (q (q (q (q (q (q (w 0xe094877301fa 0x6cc09480350ee5 0x17b414780fd094e 0x22c43a94035801a) (w 0x4a43b98611010e 0xd465187528163 0x4a43b980870162 0x13fc0728ce0806b)) (q (w 0x96412d81a901c6 0xec09487730c22 0xea2058c087006a 0xa5408d87530132) (w 0xd401d80b104da 0x3f201ac003010e 0x2660948773096e 0xe7c4eb895b01ed))) (q (q (w 0x2ab414a87670236 0x2643a984590142 0xc01a875904e6 0x21c07e81290ee6) (w 0xb144f6869e8007 0x21e0b9803a806b 0x2661c7847f037d 0x2c61ae82c3009d)) (q (w 0x39628c80fd0eb5 0x4d40a184d500a1 0x269411581750b02 0x39407e875b0162) (w 0xc0e6875a8163 0xc5e1875a81cb 0x4a62a685ae81fb 0x15dc142890b0c69)))) (q (q (q (w 0x8ac086855f03fe 0xc3ad865505a2 0x1fc2098224821b 0x2c6c590845b00c6) (w 0x8ac0458af102a2 0x1cd43ae87591702 0x1dac57980030eb6 0x4343b785e10162)) (q (w 0x39607280fd0eca 0x89411385650a9d 0x2e04115807f0106 0xc3ad80e50026) (w 0x396001875b172a 0x120a07ec0030eb5 0x5dc23d410d81ca 0x7fc1aa8c66826b))) (q (q (w 0x117a0a1c57f0caa 0xebc2bf81c70de6 0x17628d815b00ba 0x116a0a4c2cf0e15) (w 0x2f8c3138bcb068a 0x14ec2d541518c4a 0x5ce52c878682b7 0x8d40cbc1fb0075)) (q (w 0x163449441b18282 0x72620e803a837f 0x41a0fdc6031799 0xa8c13e8213001e) (w 0x28b42878af108ae 0x18142f086430b22 0x9e013839b08d6 0x3c3388b6501a5))))) (q (q (q (q (w 0xa8c10986d50d52 0xf4c578845716f6 0x190c2c88b370a1e 0x11ac30283190bc2) (w 0x69401d400f8736 0x41e23b803a81a7 0x2c0d2cb590ff5 0x5f40ef811c83ff)) (q (w 0x7fc428411d9736 0x89e0c283ea83ff 0x21444cc80b90ff5 0xea0ffc1ff0ede) (w 0x2804643424f932e 0x3104643427d885e 0x7f401d428584fa 0xa562bb803a83fb))) (q (q (w 0xea14fc5790075 0x221401d42cf8ad2 0xd162bf803a8633 0xea01ec03d0075) (w 0x227c01d41d583aa 0x5d60d9817486ab 0xea0e3c1c70075 0x6cc2c2437d8ada)) (q (w 0x6a60d4803a8717 0xea0fbc1f70075 0x71401d41f983f2 0xde01b803a838b) (w 0xea1d4c9170075 0xeb401d43af940e 0xf9e398803a875b 0xea20eca790075)))) (q (q (q (w 0x1b9c01d443189aa 0x11de461803a88bf 0x1a52119c2330075 0x6cc609447b8366) (w 0x9ae135803a8907 0xea24ac5c90075 0x6cc0f2416782ce 0x75e0d981d683cb)) (q (w 0xea25bc1b3192d 0x6cc0d6429d853a 0x11e023803a835b 0xea193c3270075) (w 0x6cc2b144d398b6 0x16e0d9805a89ab 0xea271cc030075 0x7bc01d44e596c2))) (q (q (w 0x13ae670803a83df 0xea026c1b30099 0x2eac01d41b385aa 0x11be237803a85ab) (w 0xea27fc5350075 0x50c01d44e989d2 0x50e1d581fe8077 0x1dea28dc17511bd)) (q (w 0x17b4006452184c2 0x14d45da82148a6b 0x57427245398ae2 0xc2e239830a82bb) (w 0x2252272c22f0a71 0x139411980fb044e 0xdf463740fb845e 0x89e4b78637068a)))))) (q (q (q (q (q (w 0x852269c60d09a5 0xc0a07dc22f01f6 0x1fda07dc0fb0a6a 0xdf462242158972) (w 0x81616482048973 0x288210ac2151099 0x30c42a4842f139a 0xc4412144e58116)) (q (w 0x11dc272807f120e 0x11bc4d788db01f6 0x19445e2865b03fe 0x341818bc50d1e) (w 0x1d4a121c22f0bda 0x1ec00588db0126 0x236c04b8bc50486 0x11be08687728623))) (q (q (w 0xaaa188c3110605 0x187c085816f061a 0xc3611b89a88217 0x2be2129c65904a5) (w 0x236c212842f044e 0x2f14121831100f6 0x236c045897701f6 0x94c5e2824300f6)) (q (w 0xc4411b810a88ef 0x42e05b8bc50486 0x1ec46d868315f1 0x208c1218253178a) (w 0x11de07d84770216 0x263c31784090bbd 0x51402b807106aa 0x134c2fa84030862)))) (q (q (q (w 0x26cc02e80b7044e 0x236c04180fb178a 0x8dc2f984770976 0x130c08582430622) (w 0x8dc03f805504a6 0xc44119831111b6 0xc3446d40558486 0x2a04121831100aa)) (q (w 0x15646d809311b6 0xc6202bc2bf00e5 0xebc07580d9075a 0x2c40c405d84d6) (w 0x2c42a40718ebe 0x5ec01f407f8ee6 0x142c639819e8107 0x3ae26a80548127))) (q (q (w 0x3ee29a89550605 0x3ec29a80eb0605 0x99414c40eb845e 0x7840b1816481f7) (w 0x57c459410b885e 0x59613f84fe828b 0x183430788170acd 0x1dea0cfc2950c6a)) (q (w 0xec199422799ea 0x18343078567044e 0x41c0cf800509e2 0xe0a002c2950c6a) (w 0x49c38d8491131a 0x8ec459826702be 0x148201dc753084a 0x231401d87790456))))) (q (q (q (q (w 0xe4c2a486e30e0a 0xbbc313862305ee 0x112421283350efa 0x188a01dc32b0202) (w 0x11ac24641078aae 0x1e44074819f824e 0x231401d822b00aa 0x112408380b708aa)) (q (w 0xee212832b0202 0x152083c26f031d 0xfea0c7c77503d6 0xfdc197878502da) (w 0x1df439b818f0efe 0x3ac3c78551045e 0x1d4a0b6c77500aa 0x309c0b6818f9342))) (q (q (w 0x1e3c02a877502d2 0x154445c416d81d6 0x3ac3c7805503d7 0x8de006877a8467) (w 0xfec1f982fb06c9 0x2e44083424381d6 0xfb427984b501d6 0x41c5108784820f)) (q (w 0x154430c84810bf6 0x90c075878f00aa 0x8cc11784f307da 0x8da083c16d0f16) (w 0x41c3c985ed0ca2 0x3426a877a82db 0x15411783ed0bda 0x23c3bd423382da)))) (q (q (q (w 0xfec04784ba846f 0x5b407585f30bea 0x17b4006877b0466 0x23e11781070f26) (w 0x17cc2f6800d046d 0x41c3c9816d045e 0xc1c5178786820f 0x17cc083878b0976)) (q (w 0x8bc0b68233011e 0x16b2047c0eb0f1e 0x1962f1858d00ca 0x4442b083250e41) (w 0xe6c4bd834114e2 0x2e74105817b02c6 0x12c46588043164e 0x41e0ba89a481d7))) (q (q (w 0x1b8c1a64111800a 0x32c3a9416d84ce 0x82e168877b0016 0x63a063c22d018d) (w 0x104c0a3422f8016 0xa940a3c0630316 0x109c01342338e6e 0x9c1ea8232804f)) (q (w 0x2c6c3be8737172a 0x23c3c885e11642 0x4c46e8b80804f 0x9c3c58233880a) (w 0x1e0a013c7750416 0xd741618c99087e 0x26443bf42378026 0x82c5c0808b035e))))))) (q (q (q (w 0x146411b878b172a 0x8bc3bd8779004e 0x284c21b801a835f 0x1cdc5c0808b12f2) (w 0x2bcc1cc820b0efa 0x6bc3c383990086 0x8dc3c58775172a 0x178430c80270a32)) (q (w 0x1dec303808f0f22 0x442013c779045e 0x1e3c32a820b0466 0x9e117877b004e) (w 0x1dea088c3ab0635 0x9e0138111039a 0x8cc088c22f0ef5 0x1d4a013c20b004e))) (q (w 0xafc0f08285046a 0x1e4c217877d0e6e 0xfbc3c341af804e 0x82c217823502b2) (w 0x9c3c985fb02de 0x2b3 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66498742336049359281397801),(1,10201079832),(2,1153060609002520620),(3,1243039678790311958),(5,5704785945),(6,983105),(7,299615645240548871298628468742),(9,16980599013),(10,3173137236947160457220),(12,64878099054599),(13,19608181976366106143532830172054077444),(16,2196774504209650351869765158489110870420037638),(17,237703832053142423362898919430),(19,16979820629),(20,8191345279406278180960),(21,7969961824276282810464),(22,900805690132733961),(23,20771662138200536320749228160259923974),(25,67078330368094),(26,563005484933226573),(27,86321394720812),(28,2535551290037130582417103078342660),(29,547233880227900259348739596313),(30,112710479093804),(31,19948973277235043740205060),(32,34636696854548),(33,4501537034272000925731),(35,132506519912492),(36,463924093772275785),(37,30528697701513611872092164),(38,5132034006641240828010314894835757),(39,139103926198368),(40,1153027619828400272),(41,1823983139865886726),(42,2039852),(43,2535551290036872350518069281472516),(44,62129320009773),(45,131953274904621),(46,72846488553451619701989420),(47,14462540113055049785350),(48,11678236816),(50,36574175471427283256156166),(51,125358553178136),(52,4612194971369198854189),(53,1053963819376672864),(55,463903200232415267),(56,954873082366459969),(57,2535551290036872328000071144620036),(58,1126020867618955477),(59,14496768148),(61,17181605972),(62,55528357437478),(63,1135023664531472449),(64,2292174759029923300022255895052294),(65,2089251611165467458102012474867716),(67,15369281580),(70,250093812170479058620862603270),(71,2039964),(73,14610384311863233495100),(74,139102516355168),(76,8892235973166782791776),(83,138554571923521),(84,2393579374873551648483663711232004),(86,106113140916326),(87,72846488539933673256247398),(88,139098422247448),(92,14227775553),(93,50583642480660),(94,4300331398031409449139686190055465),(96,66498742218951368842371113),(99,10738671752),(100,968391030222299284),(101,1253479),(102,37782510828580774923837446),(103,4462655055600683461754910040096809),(105,102816082649132),(106,1153054008711512160),(110,36573806527533112722227245),(114,139098422452248),(116,9298023770805032714281),(117,1382812279712340875494679378108629907793010694),(118,124804502749285),(122,56629211291689),(124,563005482785415209),(125,68723839180832),(126,12886147096),(128,128657693253756),(129,58830650449961),(131,15302402093),(133,93546336482716088802537416959027238891901022202175494),(134,16979787800),(135,68727060791341),(136,12886179925),(137,14966546529),(138,9335137985918707425367),(139,262470492258837264976979705860),(140,1139541012483276900),(142,292184982727032398244072464420),(143,9335178517759625265236),(144,14462684238689358585862),(146,5030631864863970247971744441483360),(148,62129185620013),(150,29015916919841163460083718),(151,16779067611),(153,88521357631584),(154,1017922374886801447),(155,125357748953229),(156,88521223381088),(158,88521223315552),(159,106113677893728),(160,106113677860960),(161,16107044949),(162,1744933),(163,106105623838737),(164,1517738365204692998),(165,101553901355202207348424720),(166,4353895523839958990921),(167,10773096721072167100420),(168,20771662150583563232802964611514220550),(169,8449563617605091598397),(170,9335119974268909715500),(171,3914977984383065210599980480872454),(172,596747854579134785730313363500),(173,15905726574),(174,990894732896010284),(176,250093207523047748132936032262),(178,9445818439364909465644),(179,995412628187881516),(182,262470491963644319402769727532),(183,132504104607788),(184,837755300987019325),(185,963880281889890375),(186,15302172717),(188,4612235519711112863829),(191,164713781448926169256052777867039681527824),(192,1139548160047816861),(193,1324114368627269666),(194,11745419366),(195,999917329072070758),(196,68727060570157),(199,1277976),(203,8892199939421894344748),(204,72846414752968926645887181),(205,14899937495),(206,118761685852262),(207,436899747497254937),(208,116552594948121),(210,16107044928),(211,1031444725486919776),(212,129205167022124),(214,1031449120714473517),(215,58336426635473749442895913),(216,1085473623336812588),(217,120958829699116),(218,4021719004379605180441),(219,8855464092652247294036),(222,9335178533710396620896),(223,77682818917565372318875732),(224,553995536429498388),(225,53332622811168),(226,94019318292524),(227,130303604858924),(228,990908478804099116),(229,1360506088998896811184023597832434936143134726),(231,12953567398),(232,15168397467),(233,7379562355799399628825),(234,1062946280492335148),(235,1135012671696379949),(236,680083678659026964),(238,66498742336049359281422377),(239,531481387455733807),(240,2535551292152824576236997109293062),(241,2150163224646783453100124716187652),(242,1026926272452075557),(243,68726724976685),(245,68727060881453),(246,1139540462862344288),(247,72242025639121463295442988),(248,8154447287659701805158),(249,131957436268711),(250,1053962173867958469),(251,106114751782956),(252,132503030849580),(253,64878770217022),(254,106114751537196),(255,16107864176),(256,563005482785415204),(258,454910294024724485),(259,4612194980716322783252),(260,9445872497404179644460),(261,10469826645),(262,360328107062009881),(265,1783450743219552262),(266,1026937276159164516),(267,139103590563942),(269,163421989087109483268703125508),(271,1783483732595408962),(272,22542538711057),(273,1581246),(275,1139539363417817152),(281,139103590424678),(284,65289410742128094764662880),(287,68725584339004),(288,486444291267928132),(290,486444291267928137),(291,1139548708729856096),(292,37782474043189464324866093),(293,328785314866995220),(294,563005485335552041),(295,15369142316),(309,129205166882860),(312,105563585847313),(318,4612140935321771081764),(320,1062975420436652134),(321,106115691405456),(323,125908377215072),(326,328785315336847385),(330,139104396091436),(333,277332120513260106701752254508),(334,7121285474103428595756),(335,132507057627180),(336,1751925545827958790),(337,53332622934033),(338,1765436344710070278),(339,139104060407995),(344,4169419077002918731817),(347,1153027619828269100),(352,129206710657126),(353,140754468823269),(355,14228299860),(357,97926090784102505085403161),(358,1139548160853319900),(359,132507057872940),(362,15369216044),(363,29017319088586640263872516),(366,130307430449349),(369,120958829723805),(370,179227241021511),(371,179227241136199),(372,118210990497894),(373,14362935495),(374,13423403111),(375,68726658211932),(377,139100973129898),(378,1085482422114967648),(379,123315045836205289259089986),(380,76473819347059323438211168),(383,8117526774615044055188),(386,544996034964398150),(388,9335119974268372779052),(389,70126036015465044590125138),(393,8560262142083443769353),(395,1139527817807634628),(397,125358553342017),(398,986407079945846880),(399,71939646042765478754361385),(400,12885884992),(401,1947311891208212450101384301453332),(402,1824016129241743426),(403,1085496715362746412),(406,9335047913925221113900),(408,1153060609606770784),(409,15705260236),(414,1126015362812125220),(415,55531578957860),(417,563012082607030308),(418,139104127393836),(419,67077592064087),(420,64383048193591433140936740),(421,1085497817693896828),(422,1837526928123854914),(423,139102516748384),(424,68727060521005),(425,990910679573102745),(427,563005484932898857),(429,68727060693037),(431,1769972933713297474),(432,1806001730732261442),(433,106115691192416),(435,1126002721985609872),(436,71637267518373420261245076),(437,9224444023324234039398),(440,137454323146854),(441,1139548160517644384),(442,563014832191447131),(443,2751750152),(445,292187098494961835212957876290),(446,139104127639596),(448,12396644407632368042000),(449,12396716465226405969936),(450,277327586008310771481005129734),(451,114912724066400),(452,563003284097703961),(453,9298240007368015970349),(455,132505178546272),(456,262472003526832765805411827718),(457,1751958535203815490),(458,95668317429856),(462,1315888263552598450917190089326914755518136326),(468,137451504263212),(470,132503030710316),(471,129205368479788),(475,990910129816895584),(476,563003285440004155),(478,555361594477159295346708331527294335303686),(479,40136872304657),(480,122603936071742),(484,1139539912636768352),(487,4353868498393568370719),(488,2150158272886626212480041504374800),(489,970581867391104883953271816198),(490,118781131196211020866011172),(492,32040076413534074370097218),(493,7969961829224621981798),(494,1801475039414403116),(495,549505680831660063),(496,119311441764448),(498,68725584338964),(499,64383048450324653608697900),(500,119311441666144),(501,106114550341728),(504,119311307448416),(505,136903762026592),(506,119311307055200),(508,62129655324689),(510,119310501748832),(511,8560307181928007909478),(512,132506789388390),(514,15369789542),(515,15772442726),(517,131406874599526),(521,12953575568),(522,1062975419630534700),(523,12348719144),(525,1153060609606533307),(526,9445872512799221940268),(527,68725785501758),(529,128108339978342),(536,106114751643692),(538,68727060938797),(541,139105066057786),(542,121510733455456),(543,139103053766752),(544,121510732996704),(546,9335183025764078002324),(548,121510330736736),(549,139103053717600),(550,121510330343520),(551,139103053652064),(552,121509793472608),(553,139103053258848),(555,436899197338927172),(557,262470491963644309505084358662),(558,1783461190794608646),(559,65894279507321682668453932),(560,1135028616360591457),(561,1044959371652808806),(562,1085493419445952713),(564,531478088451285062),(567,10201563160),(572,1071984269830963302),(573,128654337433645),(574,122610177523809),(575,132506789159014),(577,14698373165),(580,128108474212454),(585,141302211256416),(586,15369674796),(587,141302210764896),(588,141302077005920),(589,963886878691082305),(590,141302076940384),(591,29016581061176261829853190),(592,141301808111712),(593,141301271240800),(594,1085495068914892844),(595,1157561459783762017),(596,9445732885817342558304),(597,9445732885816805687392),(598,77380144776888824685133920),(603,8117486213078185050157),(604,9335119975915224465452),(606,132507191599206),(608,1031441426146426982),(617,140754468823084),(621,279807093454699247668006469638),(624,19608344257929180757610945773991755782),(625,1153060609002528812),(627,64878568808539),(628,626473225712081095517446864940),(629,1139548159443836972),(631,544758000001949215288034312279),(634,215421515808933400127878594564),(635,1139543212245418086),(636,1085496718383169638),(637,1085496717242605670),(638,1062977070777794662),(640,15053020599040051159106),(641,8781695138458540515430),(642,139103993217126),(643,102816082477158),(644,1085496718383431782),(646,9335169522662313492576),(647,549504032235552799),(649,2535551293663280815922691604348934),(650,3726688208735562678276),(651,130306423800013),(652,141304224292960),(653,125356674850861),(656,864776898751209531),(657,968391031161798752),(658,14295531673),(659,70126036015465044992778325),(660,1126006022265323664),(665,7933059333877948137574),(667,122610177466465),(671,1556633),(672,32040076422542922892279874),(675,12953575441),(679,137454323122278),(681,842260001804386406),(686,262470491963644319952659415046),(697,970580657911887446313049333795),(702,141304224686176),(709,32039854976030798694629380),(711,141303418986592),(714,139103052759124),(716,13503521126143666995246),(720,108308808376356),(721,277330608654923735874344075280),(730,120960574849172),(731,1153060609606721632),(783,140753663172768),(790,382828510462550021),(804,7382745150),(821,1751936541212590084),(823,1769950939722072068),(824,1787965338231554052),(825,3911146645022183063623),(829,1842008533760000004),(831,120960776315028),(832,1745049),(844,3252501),(847,563017030409297997),(850,3350807),(851,292756517445337105),(853,1343645),(854,53330676514847),(857,7859258841836089974932),(858,3318049),(862,3252517),(864,106113341882412),(873,3219773),(874,3219781),(876,1157563659344281697),(881,3350845),(885,3252551),(887,14362574967),(892,153825576576382887408247563797626697842692),(893,16644219000),(909,22542404493329),(911,14698397883),(916,1067470223769706644),(921,88859811084654406353043464),(928,124259512500411),(929,9335119974268373172288),(961,128657491853468),(976,152464114619146117260595541753880369037318),(1015,418878750978547782),(1052,140754468831467),(1055,531475889428029510),(1067,121509256011858),(1094,62129789771821),(1100,12349391001),(1101,4353927053985891147849),(1102,436884902144081945),(1104,6788964824610383765577),(1113,1745060),(1114,16779067605),(1115,53332488675360),(1116,7584186471),(1117,139103389237435),(1118,12752191643),(1122,1745080),(1135,12349374617),(1138,101715093749800),(1139,117108324352148),(1142,14295449750),(1148,56631627382820),(1155,106115422945430),(1159,67076719566910),(1171,1253524),(1172,9482765981148183789652),(1173,6308741171),(1176,61030076817476),(1178,8389492796),(1179,62129655521297),(1180,55528088870917),(1181,59380540940324),(1182,1139548708125802560),(1186,1085496718383685828),(1192,8449599696438547857613),(1193,563017031214735420),(1196,563009333827698724),(1198,16643981336),(1200,67627213692964),(1201,328785314464317460),(1204,24741763293189),(1208,328785314934104084),(1211,454914145604149268),(1213,454910296172298260),(1214,508963389520060457),(1216,11207516196),(1217,486444290798067748),(1220,828721711842762825),(1221,50583374045252),(1222,40134926172185),(1228,1581209),(1231,50583374045204),(1232,153),(1241,1507485),(1243,53332488495135),(1247,508963389520404553),(1249,120960776315090),(1253,4169401049958951755801),(1255,25390430926758660729282566),(1258,10805772425),(1260,139104999932013),(1265,8389361724),(1266,75319298277412),(1269,531472590490353686),(1273,454910297178931221),(1276,3763460089245669244944),(1281,262472003526792244405626601478),(1282,8389492828),(1286,7969822190145295818900),(1291,544988887064944662),(1295,14429962424),(1296,563017030879158357),(1297,454910296508121096),(1298,81370639253572),(1305,64877494984711),(1307,1130524467246309524),(1308,524328),(1310,4362559533),(1314,837755296960454701),(1316,3763523139640452431888),(1317,486445391383207977),(1319,140754468700379),(1321,15905726544),(1324,900805694293991495),(1328,4169419070954866581540),(1330,1053962173263904832),(1333,1080992568060772464),(1334,16913014908),(1335,139103993372892),(1337,1787985130246430754),(1339,262472608284849956899566780422),(1343,67626878099494),(1349,16779067607),(1350,1139541005369638956),(1353,4362567739),(1354,59380809375812),(1357,508962289740226605),(1359,62129319714875),(1361,90714608574489),(1364,2039965),(1368,53330676531225),(1372,53332152950843),(1374,12433560423672857018372),(1378,869263454807752789),(1380,117655663812675),(1381,1677885447),(1382,40134926188569),(1387,66498742336044959355379774),(1390,30830043577577799233355780),(1392,16644579448),(1394,16643981376),(1396,64875145715735),(1397,7584178277),(1401,62129588445220),(1402,67077793439838),(1408,463926292661215268),(1409,3578997148809330630676),(1410,463918595274473480),(1415,128657491853352),(1416,983080),(1417,1139548160853352668),(1421,64878769823791),(1424,64877696081951),(1427,302093036623936559932040830997),(1431,67078128410655),(1436,1139548159443083374),(1441,35738288857105),(1442,531457193703317524),(1453,81368759738393),(1454,1324114368627286024),(1455,7248584771),(1457,62129320009798),(1460,118780688316700323622207492),(1472,1581204),(1473,68727060865084),(1476,2147688455),(1478,53332421550112),(1485,61026049794084),(1486,59380406231075),(1487,4501537011179907784740),(1488,990909030103941189),(1492,1947311891209171793384306454347780),(1495,563009333827960900),(1498,12886122560),(1499,563017031214604365),(1502,6174711875),(1505,1745089),(1507,15369510956),(1509,53330676514833),(1514,328801260268757017),(1516,140754468831419),(1518,35738154639377),(1520,8389140539),(1523,1157563659343888481),(1524,118780098020886115820675078),(1526,4362567727),(1528,335879),(1535,68726657876013),(1540,62129654865929),(1550,68726658211900),(1551,138002401026172),(1558,68726255263789),(1559,139100973129882),(1560,15302041700),(1561,108311895269461),(1562,549504032637960239),(1563,67077122039855),(1567,120960574849175),(1570,1139539363417522260),(1571,436889300592893960),(1574,14899929286),(1577,106115422945446),(1595,14765719765),(1599,184665178586136593),(1600,436871705521209361),(1601,67078128910383),(1605,84023923518899137250795537),(1610,454910294360268805),(1615,563012082606833700),(1618,9298276037813899034733),(1627,2535581008456349590017015153819654),(1628,9261296970277437530260),(1641,139104396091610),(1657,140754468700347)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478301 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19ec2488b8d0215 0x1d4c0008c950236 0xeac230877d0e6e 0xbbc0478791006a) (w 0x5640138793085e 0xef437182670476 0x17ec2f089e30a1e 0xa3c3c7877d0e6e)) (q (w 0x1dfc0138793085e 0x23c3c88111035e 0x9c3c9842f06ae 0x161c17a85bc8217) (w 0x6be2c7861e82b3 0x1d4c3bf85fb005d 0x6bc08d81410132 0x82c3be87370216))) (q (q (w 0x4443c780270f26 0x14ec2c785b8805f 0x80c13181e70772 0x161c13f84130ef2) (w 0x9b42fd85e10c8a 0x23c3c880270f26 0x88c10580470802 0x1e3c088802f0f16)) (q (w 0x57c64f402f8eea 0x26604583b30422 0x169405389990ef5 0x42e3a98027005e) (w 0x1dec2a8842f1589 0x1e4c017810b0016 0x8ac3bd4111804e 0x1c120e6c10b0016)))) (q (q (q (w 0x2b341c085890726 0x5dc1ad85ab0442 0x2edc2158c530eea 0x15443be85fb140a) (w 0x2c3bd81cd0222 0xbc1a887790216 0x1b02085c0270f26 0x18040858a210a92)) (q (w 0x4460138793005e 0xd820e6c10b178d 0x10ac36f81e795d6 0x15245c1862304ce) (w 0x8ec36085fb176e 0x29c3bd87930efa 0x42c013802f0b4a 0x29c0e6877a8407))) (q (q (w 0x736013802f0b4a 0x2d1408d83230b5d 0x2edc1d587530002 0x1dd408885e11636) (w 0x26421282030ef2 0x17ec2a486230456 0x29c3bd81cd0f16 0xbc04787910b4a)) (q (w 0x1e1a111c0270f26 0x7f401582a902ae 0x88c0a080ad07fa 0x152411589890efe) (w 0x1de408881cd0f16 0x29c2f0877b0406 0x82c3be87370216 0x23c3c8802f0b4a))))) (q (q (q (q (w 0x14ca013c0270f26 0x23143c2402b873e 0x91c1b9402f804e 0x1e140c38787121e) (w 0x17843238467004e 0x832053c08f0f22 0x204501812d1492 0x169c053877f04e2)) (q (w 0x181c3228647165e 0x1e4c3be87370bc2 0xa5c3bc8a930a42 0x14ec3bd808f0f22) (w 0x2c6a040c53d0a96 0x23c3c8810b8bc2 0xfc401641118ef2 0x1654364802916ba))) (q (q (w 0x119c2438053025a 0x17843038647165e 0x2042d7836d00da 0x9cc14b811b0222) (w 0x1e4401387850e6e 0x2a4c2908793011e 0x1e12014c7790ef6 0x1e2a016c027092a)) (q (w 0x1d4a014c02d0052 0x1cdc090805f012a 0x30ba016c0270f0a 0xb414b826d01c6) (w 0xdf43c185ab0b22 0x184415384eb0a76 0x129c5ec402d8f26 0xb42ca8c4506fa)))) (q (q (q (w 0x9c3c982690da6 0xa411d877b011e 0xcfc4e7402d8f1e 0x16bc5ce8c9f0686) (w 0x71c153405f8a92 0xa4c13682f3065a 0x26c10c8793005a 0x1e143c780290ef6)) (q (w 0x17c3c54029804e 0x57c0c98029049e 0x1e1439b809b0432 0xa63ba878f004e) (w 0xb6013877d00d1 0x9c3c2837102e9 0x1e4c308809b0432 0xa451e8779005a))) (q (q (w 0x9c3c2877b0f1e 0x1de45228a928053 0x8b40938752805b 0xa640dc853b06e6) (w 0xb430880270f0a 0x11ec277850880bf 0x45445b8229084a 0x44c0c38787010a)) (q (w 0x26343bf847f069e 0x26c148822d0ea6 0x1e442f080270f0a 0x1dd40168c2f011e) (w 0x49c1a7877e80d3 0x1b60138785131a 0xa5c036853f0ea5 0xbcc0ca805f00d2)))))) (q (q (q (q (q (w 0x1dd4016821902be 0xb601387850136 0xa5c036822d0ea5 0x8640af802d04da) (w 0x1dd401387850136 0xa1c100878a805b 0x57c4c681270efe 0x3ec11682190ea6)) (q (w 0x1dd4016879304ca 0x1dec04d8029005e 0x190a016c0270f0a 0x14c207872b0b32) (w 0x2fb44f182770aba 0x25642aa85fb0bc2 0x30745ee821902be 0x1e442d2877d0e6e))) (q (q (w 0x14e023878b011e 0x118c3c1803b05fd 0x96c2ec85f90c2a 0x1dfc114847f010a) (w 0x57c0c5898d02ee 0x5c410c83a3064e 0x26c116875300a6 0x1e2c3c980270f0a)) (q (w 0x1dec017826d008e 0x1e0a029c029005a 0x23b412880e307ce 0xe8c145821d075a) (w 0x16ea02fc0270f0a 0x1dfc2ef847f0816 0xf9c146838d04aa 0x141c1d6817700c2)))) (q (q (q (w 0x57c04280e10452 0x1e141d187290432 0x150c22d4069804e 0x19141a484731736) (w 0x1e1c37783df083e 0x239c12d80b30bf2 0x1df439b833500d2 0x1e445a180470f16)) (q (w 0x8640af83a3011e 0x1e0a034c0270f0a 0xc9c02f80690e3e 0x1d4c01387850136) (w 0x2f843bc405f845a 0xbc3bd805300be 0x1dd43c9802d0052 0xc9c08082a680a7))) (q (q (w 0x16d202fc2950c32 0x57c080828d0042 0x8b410c85050ea6 0x1e2c04d877d0e6e) (w 0x191c3228619008e 0x1e1c1cf85e11642 0x181c053877f1572 0xa543bd877904e6)) (q (w 0x15f40478791005e 0x9c3c2805f000a 0x1dd40148053005a 0x2f6425c8cf28043) (w 0x26c1db4029804e 0x1e3c2c68b38805b 0x9c0098595037a 0x5343bf402f8042))))) (q (q (q (q (w 0x9c3c28787050e 0xb404787910bc6 0x924212840f0822 0x1e14010877d13c6) (w 0xbc3c98265004e 0xce43f7402d8ef6 0x102017c83f07b2 0x19ac10986970122)) (q (w 0x1c6c55889690ce2 0x5f40bd80cb0ea6 0x1df439b815f0316 0x1dd4010802d004e) (w 0x1e1404d82190ef6 0x1e12016c24f004e 0xb4020c0270136 0x107c207829a805b))) (q (q (w 0x14e49a85fb0c8a 0x2d8c1f083f102e5 0x8425884a709d2 0x1e14047802d0f16) (w 0xa4308878f004e 0x1e2c0a2893a8053 0x9c3c28021005a 0x77c082815080bf)) (q (w 0x1cdc093889d000e 0x9c01084b10bc6 0x17c30d80930d32 0x1dec0478791183a) (w 0x1df44f1802d0f16 0x9c2928784800f 0xe8c5d088f880d3 0x1d4c04f806902be)))) (q (q (q (w 0x844f18425000e 0x9c3c2802d0f16 0x9c3408784800f 0x1a40cf875280d3) (w 0xa92036c77b0852 0x18841af871b136e 0x17ec61b85430aaa 0x8640af87751276)) (q (w 0x1e2c3be87370082 0x1dec0038021005a 0x29da003c18f00da 0x123438d851f01ea) (w 0xaec1e384250202 0x57c49d88f90682 0x1df439b87750432 0x1e14010802d0f16))) (q (q (w 0x249c3a98127004e 0x1e141d1877b000e 0x9c3c2809b004e 0x15f454f878e800f) (w 0x84153863b0ef2 0x1c01385950ef6 0xa454f877880db 0x8403682950f1e)) (q (w 0xe8c3c240298ef6 0x1484549406d804e 0x2063bd80290f26 0x280c3c383e10335) (w 0x1cdc5a1864708ce 0x150c00385e30efa 0xb43c5805f0aaa 0x1d4c01085fb186e))))))) (q (q (q (q (q (q (w 0x1e443bd80290f26 0x9c3c28069011e 0x1e0c01d89c28127 0x1e1418e80270f0a) (w 0x9c41c2403b804e 0x1e1c3bf8a59041a 0xebc01d83e107e2 0x1de4049826d04ee)) (q (w 0x30dc3ba806d0102 0x155403487530bf6 0x8439b805f0a92 0x9c3c2802d0f16) (w 0x1dec0148793000e 0x14ec52587748053 0x84522803b854e 0x30b43c980070b2a))) (q (q (w 0x9c016878b0052 0x17e3bd82990ef6 0x1c2ca803b0041 0x1e4c1398779004e) (w 0xb43c58029185a 0xf84254403b8ef6 0x192444d84670f0e 0x1dfc01d84b10bc6)) (q (w 0x9c2ca8785095a 0x8402c878f0afa 0x23c3c88c2d0f26 0x1dec016878b0052) (w 0x1a6003805f0236 0x48c15e820d02fd 0x1d4c06e82e108e6 0xf841fa836d0f0e)))) (q (q (q (w 0x119c07f84a90956 0x1e14256877f0efa 0x1e3c2be80270b2a 0x1e44616879300b2) (w 0xb43c58029011e 0x1c02f811b0ef6 0x17e01080690b2e 0x17c32385f90b6d)) (q (w 0xec2f180270f0a 0x8402c878f0afa 0x1e446168793000e 0xb43c58029011e) (w 0xe8c35940078ef6 0x2e02010c2d3013e 0xe02003c0070082 0x102013c18d1812))) (q (q (w 0xa61158b811366 0x12016caa9000d 0x4fc003400589c6 0xed40b580388077) (w 0x263201cc42f04fa 0x2840034041828a 0xbe170802e80b3 0x1a02fc44d000d)) (q (w 0xc2431a40698272 0x824227843f127a 0x206115879880db 0x332047c6ab000d) (w 0x1ce43cd808104ca 0x71414182568103 0x24e14e80ef006e 0x2c3d1816702b9))))) (q (q (q (q (w 0x1c06d80930f32 0x2272040c081041e 0x2e043cc827304c2 0x20610780810f2e) (w 0x1e6400588b30f45 0x1ec43aa80810456 0x24e07487988103 0x126c3f940958ffa)) (q (w 0x1c603887ea8143 0x132a053c1a10f31 0x2792065c4b30a8a 0xc6c42640cd82ee) (w 0x20e2070c7f701bb 0x9e422d40e38afa 0x3fe229800681df 0x38c027857d0c75))) (q (q (w 0x15f419840e399a6 0x1ffa071c0e30c1e 0x114c226807f80fe 0x41622489508203) (w 0x1a088c0e3104d 0x2ae43ef406b80d6 0x3841998455054e 0x44e1478cd301c6)) (q (w 0x38408983a30a09 0x5d410c4113851e 0x26c31c8a8d0243 0x21bc089860f0886) (w 0x182070c28f01c2 0x1a057c3ad015e 0xd2c43d4113888e 0x8d428d41198232)))) (q (q (q (w 0x8ac2c780d48247 0x4b60a4838281ab 0x10d207bc0f7000d 0x156c31141398b12) (w 0x109c007413f8866 0x30c1b68312801f 0xf6c23380a3091e 0xe7c23f818705d2)) (q (w 0x1774082414187c6 0x14444a283330332 0x4160d383f105a6 0x1104228805d0665) (w 0x1760ff80070366 0x14ec31184250391 0x38c42a85fb00ba 0x130c029405d83fe))) (q (q (w 0x9cc2f0880500ce 0x189c30c86630b4a 0x1ec3ec860704c2 0x1e8a029c5ed051e) (w 0x109402980b7019e 0x9cc30382610c4e 0x2ac449440538fb2 0x1f6442a827300f6)) (q (w 0x129c0808ad6819f 0x1ec00380cf0b4a 0x1f6413985ed051e 0x268400140cf816e) (w 0x33e006823b019e 0x1c16a81810099 0x215430880e30ade 0x12da026c0cf0fb2)))))) (q (q (q (q (q (w 0x60404b80db08a6 0x129c003861105aa 0x342f6828f009a 0x215406787d900f6) (w 0x4061d28740809b 0x51619b833b09a1 0x26340c9801f0259 0x2c0c353812c8293)) (q (w 0x5240af82190116 0x16c4525831e825b 0xa9c589853b052a 0x1ec3088491084a) (w 0x12bc0e8845e8293 0xcec0a284c902d2 0x5240968335066e 0x9d413b8c2f04b2))) (q (q (w 0x129c55885a504da 0x18443a2828f024e 0x17b40268067109a 0x1f6442a807b001a) (w 0x25c0034149819e 0x5140af808e812f 0x13320a6c54b0b5e 0x7c16b8381157a)) (q (w 0x23c0af898d0326 0x53449c88050e8a 0x19c3088149023e 0x33c3ec804d109a) (w 0x6a41b5406790aa 0x161c0df8639009e 0x19c2d785ad0a76 0x1ec0a4811f0562)))) (q (q (q (w 0x1f64308804d109a 0x1363d18855019e 0x14a033c4850a81 0x198c2d28be700ba) (w 0x186400685ed00f6 0x1f62029c28f009a 0x28f408d800705c6 0x189c21280530532)) (q (w 0x17602681530bf6 0x13402e8c2d1099 0xcac0cc404d80a6 0x17628c8a4e80a7) (w 0x23e30385e1173d 0x7fa067c395000d 0xfd41a9411f81c6 0x53602687f08293))) (q (q (w 0x13205cc0b90099 0x130c08c41518636 0x17621f805c8233 0x115a0a9c5fb0c89) (w 0xacc08b41578736 0xd62198034822f 0x1382092c3f30249 0x2b2c01140198032)) (q (w 0x5765de81e28047 0xf4a00dca330035 0x181418541678a1e 0x5ce519839c82e3) (w 0x1a06dc0db000d 0x35c00340e781ce 0x36606c800681af 0x1a06fc0df000d))))) (q (q (q (q (w 0x274003403d807a 0x5d622c8006813b 0x1a09dc13b000d 0x4c40034037806e) (w 0x5fe22080068263 0x1a0c0c451000d 0x4cc003413d827a 0x3c607880068267)) (q (w 0x9aa003c0f3000d 0x4f405740f381b6 0x7a40f740af8266 0xf4030818508f2) (w 0x24f43068133027a 0xa9c31c80010bb2 0x2dc01687fd01fe 0x2e7453987088267))) (q (q (w 0x1c6c0a283811736 0x4a4446807d0a9a 0x1b203ec11f0266 0x4a449e8639093a) (w 0x6a099c36d070e 0x1fcc025815d081e 0x25ec1eb8b2713e6 0xf41ac82bb0602)) (q (w 0x24f424b84a1066a 0x1f3c00085db0bf2 0x1b407f82a70c72 0x325405b87e90e7e) (w 0x1fac099807d15e6 0xb43fe814d023e 0x2c6c00784da8097 0x1f62f08b210a9a)))) (q (q (q (w 0x161c27380ef0c89 0x11fc29387f30a06 0x5843f5807d0ff6 0x1c6c3f4873f1642) (w 0xb43fe85e10196 0x2e740a28ba8816f 0x32542a68a610252 0x1452077c1690e36)) (q (w 0x155c50280350856 0x1fec07187ff049a 0x1fa439f8c9501de 0x1fec07187fe8267) (w 0xac29b8186828b 0x2c50287fe8057 0x38c3d8418781fa 0x21cc1228854831b))) (q (q (w 0x2c026418f904e 0x1ffa0cac003009b 0x10f407180b901aa 0x66629d8425140a) (w 0x67e29d84251409 0x3543ff805f02a1 0x16940cc819f0232 0x36c078411981c6)) (q (w 0x67e09b80f68333 0x5420d0c68102a1 0x1ec40d087730082 0x1c14320814a834f) (w 0x342f082a10032 0x2a20a5c27704ea 0x12c40a58c811272 0x1d442f0887b0282)))))))) (q (q (q (q (q (q (q (w 0x49c00688271026 0x6720a5c86104ee 0x21841f1814b00ca 0x3441388130ea2) (w 0x27e4234855c8297 0x1784032837f15d6 0x4b413b8275001a 0x52c236848f0386)) (q (w 0x49c558827504ee 0x19fa0a5c8130ea2 0xfc40cec05900be 0x209c3d8814b0353) (w 0x57c2d0414b8ee6 0x6ce04d8219078a 0x69c439814b02a1 0x5420a5c1510d02))) (q (q (w 0x38442c41a7869e 0x10ec20d87de81c3 0xa5c253826d04e6 0x342f6828f0b4a) (w 0x5440a080e08373 0x38609381b910de 0x70c55882770259 0x1d2c0a88115091e)) (q (w 0x3d409381b910de 0x68400181a701c2 0x5d463b40e18f52 0x544070885907c6) (w 0x18e414a84a681c3 0xf8c1cf81b2822b 0x124438d8382825b 0xa9c36a84250e0e)))) (q (q (q (w 0x23e429d83410596 0x26c10c815f1276 0x2b243d287db00ca 0x49c5c483ab0bc2) (w 0x5440968003001a 0x4b607081a105e2 0xf8c03a81f10055 0xccc20388b480eb)) (q (w 0xcf20a0c4550886 0xa5466981690742 0x18dc31c84a70a76 0x4b403a87a50282) (w 0x3840a885ed051e 0x45431b412d801a 0x9cc44e817504be 0x5442f6828f025a))) (q (q (w 0x4560d08003001a 0x183c19981f5062d 0x54408a85db0c1a 0x4b604d8444822b) (w 0xaec1b084b3099d 0x8641e3870f02be 0x10341d080590872 0x18e4253853b19a6)) (q (w 0x70c212812d0c6e 0xf2c23688b71592 0x17b41478127022a 0xc0a883ab0bc2) (w 0x340a580e10342 0x30ba070c14b034e 0x26343cb411581b6 0xc0af81150fa6))))) (q (q (q (q (w 0x54402c89270432 0x3840a5827304da 0x18341be8372822b 0x249c5588002825b) (w 0x18e2001c15100b2 0x128407b414186d2 0x18ec51b82f90343 0xda20d3c17506e6)) (q (w 0x4dc0d041b38bb6 0x16dc1d183c70786 0x1640ba81a70366 0x38408a81510006) (w 0x36c29440038296 0x143c0e540e1806e 0x27402c8214822b 0x52e34080dc826f))) (q (q (w 0x6741f8898d103d 0x8640af876b0f52 0x52c06e828f026e 0x117434c80908343) (w 0x28c00e801f017e 0x1f7c06d88e70326 0x1d2c14b829904c2 0x68409387a90756)) (q (w 0x1dac09b821902be 0x374001828f0296 0xab40fb83ea803b 0x10c402840918556) (w 0x14615b81310276 0x30c400e8b810fed 0x8c59780be803b 0x16d41f8819e8047)))) (q (q (q (w 0x2fe02c819d00be 0x17ec214846b0229 0x1632a800481bb 0x24615b83630121) (w 0x4c6297852d0a05 0xb142ff860102d9 0x4de5d7862305de 0x63c28f854b02b9)) (q (w 0x1d441d5842500d6 0x4ee413801d057e 0x162a0a5c1370c51 0x2e7401a8c9515e6) (w 0x52e2a4814b0856 0x482058c0b10ee5 0x11e2090c14d00b2 0xdf4587416d88fe))) (q (q (w 0x64e340814c831f 0x67e04e88e50421 0x1524103808d0991 0x1461188050811b) (w 0x17c26882bb0291 0x4da0a4c55702d2 0x15244a98001084a 0x69e01d82ae8343)) (q (w 0x57c06380cd1131 0x2312063c8df045a 0x44c18440cd8102 0x63a089c6370c6a) (w 0xb14120418f868a 0x6e611389d88367 0xe20cfc28f033d 0x15640d941bd857e)))))) (q (q (q (q (q (w 0x5ec53f41b3885a 0x18142d1858b0916 0x11b42cb8018837f 0x6fc28781150f42) (w 0x3408383208033 0x48c4d080fc837f 0x47401f41c388de 0x6201fc06f1642)) (q (w 0xfc3e782a7084a 0x81458087990e36 0x24ec29d85590a8a 0x6fc2f0801d0962) (w 0x660f2873f0fd2 0x176420381b90995 0x181c05b403f895e 0x89c31c40b7803a))) (q (q (w 0x184408084fb0e86 0x2945cd845a8203 0x1fcc50b817106f6 0x1f3c45d83970202) (w 0x1fac23f803f016e 0x6cc0b0871b0196 0x178400e80190f32 0x70c0f2873f0fd2)) (q (w 0x48400187ff037e 0x30b404a40198052 0x186400e81bf0bda 0x3f200cc0290032) (w 0x2960a6803f8d02 0x1fea04dc09b0281 0x640ff80031786 0x32e616801c816f)))) (q (q (q (w 0x6405b8101834a 0xc06a81448033 0x176c28b40b78032 0x17431b8a6b0c76) (w 0x21ec22583c90a32 0xc0a280b703fe 0x27403b40b78032 0x53203bc01907fa)) (q (w 0x1dc3f589830292 0x3f406581e50f32 0x7405b85570032 0x29a03bc01901aa) (w 0x7400c800b0266 0xd2203bc0770756 0x16410c815f0746 0x2dc2ab811d829a))) (q (q (w 0x6406a8077003a 0x1bc45f4824a8033 0x2da03bc2e71492 0xffa00cc0190202) (w 0x2de281813103e6 0x17441e683cf13f1 0x68c37c4101926e 0x4a416486cf0b22)) (q (w 0x40c26883250b56 0x3c0d9807d173a 0x740b481bf0a9a 0x404265407d8032) (w 0x25840198591121e 0x5a42f0854d08da 0x740df801912fa 0x4062c8888c8067))))) (q (q (q (q (w 0x48608380030f31 0x534015860f00e9 0x1cfc3f587f300fa 0x25f400187ff0fd2) (w 0x484019801d0032 0x5c077402b820e 0xac40c58b5f002f 0x4840b489a10162)) (q (w 0x6400e854d0056 0x64080801c8057 0x260c0af819e8067 0x29844c680a480eb) (w 0x7400c812102d2 0x1e62015c1070056 0x6203ec02b0196 0x1ea052c02b03d6))) (q (q (w 0x18642f68a210db2 0x48c03e40cb8bf6 0x191c031839081df 0x406136828303f6) (w 0x8e2083c22b00f9 0x614154806100f2 0x314c13f8907016a 0xec3ce83e905d2)) (q (w 0x17ec4a982630f2e 0x10ac04682bb014a 0x41c39c8a050866 0x1f407787a30eaa) (w 0x15340df802b0196 0x18600c85a5003a 0x27ac03180a30aa5 0x1bc438382e50702)))) (q (q (q (w 0x16c2d78aeb06be 0x1843d281010552 0x29401983b3020e 0x10cc131808d0f2e) (w 0x28144a9803b0856 0x1e6c39c87a30eaa 0x178400e854d0196 0x17ec00c81bf0b4a)) (q (w 0x2f0c077807d0056 0x2343aa405b80fa 0xafc03a842b0866 0x8ac20b40618e72) (w 0x1f402d8a0500c2 0xac00c801d0a9a 0x10ac06d87d880b7 0x6ec0d186cf064a))) (q (q (w 0x1a407880f70062 0x3e41318425013a 0xcfc0818b9d16be 0x16c019835702d2) (w 0x15340df802b0196 0xc600c85a5003a 0x1b0c3838183004d 0x25f43b2842b07aa)) (q (w 0x5a419f8b9d16be 0x16c019835b06ae 0x15340df802b0196 0xc400c85a5003a) (w 0xac400b818a804f 0x153402d8b5f02d2 0x9a00bc01d0032 0xc400b87651306))))))) (q (q (q (q (q (q (w 0x6fc2d2854d0196 0x16c0b4802b0032 0x1b0c3994017803a 0xdd408b835f0012) (w 0x2e745af897d1536 0xcfc64f81030a9a 0xcc015835702d2 0x178400e805b0032)) (q (w 0xac400b83ab037e 0x6402d80170756 0x143cc4009803a 0x1eb40a880090f62) (w 0x660a88798802f 0x5dc22d8547039d 0x19cc18284ed0b2e 0x155406e811508e2))) (q (q (w 0x742588a210a86 0x1e6c21785fb0bc2 0x9b41e040278e72 0x1e941748a1f189a) (w 0x150c2aa811508da 0x22843ce80271442 0x1e6c39c89a10102 0x178400e842f0032)) (q (w 0x5c2fd86191622 0x9e0c687ac8033 0x141c144808504ad 0x307c070402b81a6) (w 0x3600683208063 0x31da019c1111045 0x2f0c00187ff0896 0x4940f9846280b7)))) (q (q (q (w 0x1861f883e105d6 0x1842ec85dd0135 0x1fcc3f5851d137e 0x4b402d83e107e2) (w 0x169400e85ed0012 0xc3ff844b028a 0x36c1b3405b9786 0xcac30b85de80c3)) (q (w 0xb6401584af0652 0xaec06788f9099a 0x8642da80bf02be 0x186400480590746) (w 0xfc402d801d00be 0xae5e1800d033a 0xf942c5835f0ae5 0x63c0f6405b933e))) (q (q (w 0x134c027406380ba 0x1a606a87ac809f 0x209c02e815503d9 0x17428c804e80bb) (w 0x3fc031404f904e 0x53a02ec0090f62 0x2a542c4852b0022 0x1af41b084b315e6)) (q (w 0x2d7c00486dd0dbe 0x151c1124011803a 0x8c2d580a3196e 0xac0a88acb168a) (w 0x2c6c2a48b5f0bf6 0x2643aa801d0bc2 0x10cc00882670456 0x242a48a050856))))) (q (q (q (q (w 0x1742fd801d12a6 0x2832008c02b02a2 0x26243ce80f107fa 0x109400888e5013a) (w 0xec0158151140a 0x1a402e801d0a92 0x17606781988023 0xac0a880110f31)) (q (w 0x17840e080228023 0xc601e80308047 0x13c09d8b2712ed 0x4464a85e10012) (w 0x181c07f8425003a 0xf44263871a809f 0x2c6c5a283bb0176 0x18e00e854b0bc2))) (q (q (w 0x21842398af50035 0x5742c5819b0762 0x17842a58063164e 0x181c3a8801d192a) (w 0x2ba4068810880c7 0xa9413d8b2f08ea 0x19ec1628221069a 0x2e741208add0cde)) (q (w 0x13c17880631172 0x2c6c04884930932 0x1f9c28f822b0c0e 0x109407f806b0ea2) (w 0x242f0802b03ba 0x440588c950076 0x364003404f803a 0x8ac15480310862)))) (q (q (q (w 0xec13f83af00d6 0x13c07f8812800f 0xac004800703ba 0x31a003c03b0022) (w 0x14640284031846a 0x1c01d8030809f 0x6bc43d40078022 0xac08f80070076)) (q (w 0x79c00e4007800e 0x2b2018c00907ba 0x14604e80f7006e 0x109445c803b0012) (w 0x740038549140a 0x109421580310182 0x15244a98a0516be 0x1a7c01d802b02a2))) (q (q (w 0x1c2fd801d0022 0x9b40ac815280c7 0x4640b7858f034e 0x1784015800103fe) (w 0x1c008803b0012 0x65c0ff400780c6 0x18c0038069846a 0x1e004802b0076)) (q (w 0xec004858f02c9 0x18c01581ff00d7 0x23e40254007800e 0xbc404b821902be) (w 0xf41ac82bb05b6 0x3fc2f08639127a 0x44015815101fa 0xf6004801d000e)))))) (q (q (q (q (q (w 0x288c06184f500ed 0x4ba025c02507f2 0x1fac18783150846 0xb745ce88b90096) (w 0xf429d83090c56 0x46c25084a313aa 0x42c07f81dd00da 0x1fa400481450ffe)) (q (w 0x4407e8c950e7e 0xac0a887cf003a 0x7c10d403d800e 0xecc5a28023018a) (w 0x4dc08d842b011a 0x42c2a481a102c6 0x3254004814b12a6 0x1cfc01e80350c0e))) (q (q (w 0x4407e85e10f9e 0x54400387e9003a 0x11fc05740238056 0x5ec0c5404b871e) (w 0x84c0548c7e80c7 0x8f4495847508e6 0x19c411f839b0bae 0x1cc26380630b16)) (q (w 0x14ec2a1804b0962 0x7fc3e786070012 0x1fac06781db0046 0xf401a811b00ae) (w 0x1cfc07e85e1192a 0x54400e80110fd2 0x5b2025c0070056 0x84a036c185097a)))) (q (q (q (w 0x19c45a280c5003e 0x1b425884c90766 0x12c5028b9d01da 0x33c0ed80570fd6) (w 0x2ed401a8c950236 0x17843e787e90e7e 0xf400e801101fa 0xac0a8802303fe)) (q (w 0x260427c404b800e 0x1c6c109405788fe 0x175c11e892b08ea 0x18c4f9858b0ce2) (w 0x131c047805700b6 0xccc03987eb098a 0x188c17789e303c2 0x4212818102fe))) (q (q (w 0xd401181ff0096 0x1fa43e78607007a 0x178464a81510e7e 0x3f400e80110056) (w 0x25c02e4011800e 0x1ffc07f86110752 0x44003802b02a2 0x10ac01840238012)) (q (w 0x17ec4a98549140a 0x95a018c01d006a 0x34c0ea80e70512 0x8c01881ff03f2) (w 0x5443f480110476 0x24067802b000e 0x37c30a8366806b 0xd414f82cf0666))))) (q (q (q (q (w 0xc40ff8009027a 0x1fa4008823b0046 0x1e015800702a2 0xcca011c0970331) (w 0x8c0c0817f01e6 0x1e00380110012 0x460b584c700e5 0x1e8c003c9a1000d)) (q (w 0x3fc00040318056 0x6da01ac14d0076 0x109403d8a050b1e 0xec01a88550002) (w 0xc40158007029a 0x146407f8cf28063 0x10941638198806b 0x215403581b7140a))) (q (q (w 0x53401d8031006a 0x13a018c02b000e 0xac003814d0012 0x109402840358062) (w 0x1a40db8a051172 0x2401a88550362 0xac003814d0076 0x143420e40078062)) (q (w 0x15443e851909a6 0xac0a883210012 0x104c45e4031800e 0x1bec07b80f1006e) (w 0x24212803b0456 0x1c01581510642 0x3546528622806b 0x186401581510642)))) (q (q (q (w 0xc401a80070bf6 0x4aa003c00900aa 0x1ad42358b8d0546 0x54436f86e106c2) (w 0xae003842f0756 0x1c00e81790031 0x1e8200cc5fb0756 0x24133808f028e)) (q (w 0xac31383ab02a2 0x6f401c84c70a1e 0x5e450285550a86 0x645de87350bf6) (w 0x1c217801d0bc2 0x1b8c04782668057 0x45438d82f714ee 0x240de801101ba))) (q (q (w 0x189c0bc83ab02a2 0x28142aa85430bf6 0x10bc00e85e1177a 0xac5f88019000e) (w 0x2544d08ae10032 0x18641d58151000e 0x2b92008c00900aa 0x2402a83ab02a2)) (q (w 0xae5b483d48033 0x444d080e50ee5 0x7c5ae40318032 0xac00fc6c3054a) (w 0x3c64a8b1b1642 0x74003803100ca 0x44a007c0190bc2 0x129c00787cf0c22))))))))) (q (q (q (q (q (q (q (w 0xa43f4873f0ffe 0x441d581510012 0x6400385a50bda 0x3e1d581511472) (w 0x3c00480050285 0xae0088a6c800b 0xaa01ac5930a01 0x3cc1134005800a)) (q (w 0x94623402b854e 0x320c00d84f5057e 0xe642368a170086 0xac3e78607192a) (w 0x5c01885e1003a 0x7fc14a87e9000e 0x443ff8019001e 0x141d581510012))) (q (q (w 0x183c06b847c8037 0x2cc1d38089189a 0x13ec11380970c72 0x3c0ff829505d2) (w 0x2400887ff000e 0x544002801b0fe6 0x24c432240378756 0xdbc3758279043e)) (q (w 0x311c17e82e71492 0xafc01281571446 0x181c00d80370fd6 0xc401587cf1642) (w 0x1ffc0ff82950fd2 0x5c00281510012 0x1c1d58011001e 0x6e00c85e1003a)))) (q (q (q (w 0x11b41a3803502cd 0x3ac64a866f0cf6 0x1f3c303873f0036 0x7fc14a80310056) (w 0x3c00b80090ffe 0x178400e80070022 0x54400287e90032 0x9e461a40358756)) (q (w 0xd400a8c81054a 0x2c8400d80eb0cde 0x325401587cf0c0e 0x7400380170062) (w 0xa5439f87e90bc2 0x7fc00881510ffe 0x641d5800f000a 0x1a9464540058012))) (q (q (w 0x143c17782f708b6 0x1c2fd86230aaa 0x1ffa007c01d0bc2 0xa40c940118006) (w 0x24c0034017800a 0x33400340198052 0x5c0148005029a 0x2f2c3568512802f)) (q (w 0x1c0938b8917da 0x9d4558401b803a 0x22dc246846b001e 0x49c5c4801b0c42) (w 0x53400b803f000e 0x640148011000a 0x74002811c801f 0x3e00780290022))))) (q (q (q (q (w 0x1e6407e815f03a5 0x1644d08219088a 0x82425382950c72 0x3c30c81750006) (w 0x53400380090bda 0x2892001c0050052 0x74002814d00b2 0x3400182b90566)) (q (w 0x1624a80038052 0x1fea003c38901d1 0xa004c7cf06a2 0xb4c001400f8042) (w 0x5e25280028023 0xa00cc4bf0005 0x1364001401b89be 0x8626b8002803b))) (q (q (w 0xa015c57b0005 0x137400140318a22 0xde2328002806b 0xa01cca6f0005) (w 0x93c001403b89ee 0x10e0d68002807b 0xa025ccb90005 0x1304001404f8802)) (q (w 0x156244800280a3 0xa023c0470005 0x1014001405789fa 0x1764a2800280b7) (w 0xa031c4150005 0x4c0014065859a 0x1a616180028027 0xa035c2810005)))) (q (q (q (w 0x21c0014073842e 0x1de119800280eb 0xa03cc1050005 0x153c001405380a6) (w 0x108405588ec8007 0x106461f88ec80f7 0xe8c199800303a2 0x13c029801100ba)) (q (w 0x1c066401180b6 0xcca003c00d01fa 0x75c2848249081a 0x17c1db804b05d6) (w 0x14c02383ab00b2 0xe8c001804f00b6 0x460238011000e 0x1ec17585090665))) (q (q (w 0x27c007822d0192 0x14c1d180110006 0xe2a007c05b009e 0xe8c00185170a62) (w 0x46035805100ea 0x245f081890fc5 0x17c02588b48013 0x1c004805b00b2)) (q (w 0x26340800f000a 0xc60f8a3d0fcd 0x13c02380530746 0x104413400f80b6) (w 0x443d8803f00a3 0x2f0c00487ff001e 0x20045ea879a8013 0x3e15982b50352)))))) (q (q (q (q (q (w 0x272c15d8a530035 0xe8c001401186f2 0x26004801b8026 0x145e18007001d) (w 0x1e00488130eba 0xacc15a8bd51001 0x1a0400d80068013 0xe40158332800f)) (q (w 0x2da007c0130c72 0x89a00dc05b00aa 0x6c031402b80d2 0xaec00e401b808e) (w 0xe61d28072803b 0x262a01fc0b90f31 0x8c2128119003a 0xb04199401d8fe6))) (q (q (w 0x8c24183a70302 0x11e027805b003a 0x11c212810f03fd 0x11e00380b90046) (w 0x18a029c0970079 0x1d52031c53b0aa2 0x65404a4069814e 0x2035c0070052)) (q (w 0x1fc4f18425008e 0x75a000c007029a 0x1b40678001008e 0x1fc0a6805b002e) (w 0x1540148007007e 0xd461980a08003 0x16c03a801b007a 0x5e02a8007029a)))) (q (q (q (w 0x1c1400f80450701 0x4e42c8839306be 0x10ac00b835b0b56 0x7fc5db8063030e) (w 0x1cfc3f482f10002 0x3f401f85fb032a 0x1c014814d00fe 0xaec55180348003)) (q (w 0x5dc23182df17aa 0x5e02d804f159a 0x4e41bb842b0b15 0x2edc029810f12d2) (w 0x1c4012801703fe 0x17ec035803f0002 0x1fc07e87e90e7e 0x1c0ca8029029a))) (q (q (w 0x215c03240019342 0x18da00bc0130076 0x3a00dc0130056 0x7e009805b025e) (w 0x18c41da82bb00ad 0x13400d801f084a 0x4c0018397021a 0x403b814d00aa)) (q (w 0x4200fc9a1000e 0x1c0ff805b1546 0x64417581348023 0x3c31c803902b6) (w 0x5c0ff801101fe 0x4340348071004a 0xc1cb805b1342 0x1c03b814d0026))))) (q (q (q (q (w 0x2572000c001003e 0x214c01487fd0016 0x60168001000e 0x2a2a001c5d9006d) (w 0x1642da40078026 0x28140da89e28017 0x4604581d8801f 0x8a004c0090eb9)) (q (w 0x441db401780be 0x24c00640118a46 0x8e014801f8c32 0x3f401183890009) (w 0x5d403240238052 0x8c3ff802b8026 0x1c6c041402d8052 0x25a40af82770316))) (q (q (w 0x16410c80f51562 0x3f43a888130f62 0xac01ac0290002 0x8e002802d0046) (w 0x1fcc58282bb0015 0x1400784250022 0x1ffc3f58799004a 0x8c03c82ed01c6)) (q (w 0x2e014800101fa 0x12c00b813d00c1 0xbc3d2400f80b2 0x46000879b0f3a) (w 0x19c3e981730fb5 0x3ec0048bdd147a 0x1641db800f0022 0x30dc02f83ab0bce)))) (q (q (q (w 0x156c5ff89e30bf6 0x407e8265126a 0x1e400280098052 0x9a002c00b0046) (w 0x1e400280330082 0xa42d280fd0046 0x140ca801e800b 0x89c032400b8052)) (q (w 0x282007c0290026 0x17415d898b000e 0xa400c814d0062 0x460248000800f) (w 0x1c40088a8b0141 0x19400c8425000e 0x2c03f8013001e 0xa40028195029a))) (q (q (w 0xc021825c800f 0x2a2c00e4003806e 0x184c12e81ab019e 0x36c0018a650032) (w 0xe01480310906 0x2ffc2c5811b0c59 0x75c03780bd047e 0x4fc07180030f9e)) (q (w 0x1c0a280530bf6 0x1a439f80fd0b4a 0x6543f4814d001a 0xe0148001000a) (w 0x3f40018b5b00e1 0x2e014800500d2 0x25a41df82e10029 0x25c41258963093e))))))) (q (q (q (w 0x5f40bd800b0116 0x14c0018071159a 0x1a439f80fd000e 0x400281950fd2) (w 0x7ac00040038052 0xe8c01083c6800b 0x1640ba82190c72 0x3fc59c40078026)) (q (w 0x1ffc009801b094e 0x17b43fd858d000a 0x60008029001a 0xa6409381a90011) (w 0x134003887b04ca 0x3f400180530002 0x6a402840098052 0x2400280350f62))) (q (w 0x14c000804d000e 0x2684014800301fa 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h24 h28 h44 h52 h58 h63 h64 h73 h84 h90 h91 h94 h122 h123 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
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
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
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
  have good : Claims4 f s2478301 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4079,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1224,Z2269,(R u57 Z3112 57)⟩,⟨(R u73 (R u65 Z418 65) 73),Z1581,Z2435,Z3353⟩,⟨(R u7 Z716 7),Z1847,(R Z2646 u123 123),Z3668⟩,⟨(R Z942 u27 27),Z2033,Z2800,(R Z3969 u14 14)⟩⟩,⟨⟨⟨Z159,Z4109,Z159,Z159⟩,(R u91 (R Z1388 u89 89) 91),(R u101 Z2322 101),Z3178⟩,⟨(R u90 Z485 90),Z1642,Z2480,Z3425⟩,⟨Z768,(R u37 Z1883 37),(R u37 Z2703 37),Z3816⟩,⟨(R Z1046 u5 5),(R u121 Z2096 121),(R Z2856 u127 127),(R Z3989 u84 84)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4126,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1450,Z2359,(R u63 Z3231 63)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1727,(R u121 Z2525 121),Z3496⟩,⟨Z803,(R u37 Z1911 37),Z2757,Z3915⟩,⟨Z1103,(R Z2164 u122 122),Z2911,Z4009⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4145,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1504,Z2378,(R Z3311 u127 127)⟩,⟨(R u73 Z637 73),Z1773,(R Z2593 u122 122),Z3603⟩,⟨Z865,(R u37 (R u7 Z1973 7) 37),Z2777,Z3949⟩,⟨(R u7 Z1148 7),Z2250,(R u63 (R u57 Z3000 57) 63),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4089,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1233 u84 84),Z2274,(R u57 Z3123 57)⟩,⟨(R (R u73 Z436 73) u89 89),(R u91 Z1590 91),Z2450,Z3380⟩,⟨(R Z728 u143 143),Z1858,Z2678,Z3691⟩,⟨(R (R (R Z991 u24 24) u28 28) u148 148),Z2049,(R u63 Z2808 63),(R Z3973 u14 14)⟩⟩,⟨⟨⟨Z164,Z4114,Z164,Z164⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2332,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R (R Z519 u9 9) u27 27),(R Z1653 u94 94),Z2484,Z3443⟩,⟨Z778,(R u101 Z1891 101),(R u37 Z2716 37),Z3823⟩,⟨Z1058,(R u121 (R u73 Z2109 73) 121),(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z3993 u84 84)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4132,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1470 u157 157),Z2366,(R (R (R u63 Z3235 63) u64 64) u191 191)⟩,⟨Z595,Z1732,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3505⟩,⟨Z809,(R u101 Z1933 101),Z2764,Z3925⟩,⟨Z1112,(R Z2169 u122 122),(R u57 Z2922 57),Z4013⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4150,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1525 u14 14) u26 26),Z2383,(R Z3315 u127 127)⟩,⟨Z682,Z1799,(R (R Z2615 u52 52) u179 179),Z3632⟩,⟨Z877,(R u101 (R u71 Z1999 71) 101),Z2783,Z3953⟩,⟨(R u71 Z1165 71),Z2254,(R u63 (R u57 Z3011 57) 63),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4097,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R u90 (R Z1335 u89 89) 90) u94 94),(R u37 Z2281 37),(R u121 Z3138 121)⟩,⟨(R (R (R Z465 u9 9) u14 14) u26 26),Z1609,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3386⟩,⟨(R u71 Z745 71),Z1867,Z2685,Z3749⟩,⟨(R (R (R (R Z995 u24 24) u28 28) u52 52) u148 148),Z2055,(R u63 Z2815 63),(R Z3977 u14 14)⟩⟩,⟨⟨⟨Z247,Z4118,Z247,Z247⟩,(R u91 Z1426 91),Z2343,Z3198⟩,⟨(R u91 (R u73 Z531 73) 91),(R Z1658 u94 94),(R u57 Z2490 57),Z3469⟩,⟨Z787,(R u101 Z1901 101),(R u101 Z2734 101),Z3866⟩,⟨(R (R Z1075 u69 69) u81 81),Z2126,Z2887,(R Z3997 u84 84)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4136,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1487,Z2370,Z3303⟩,⟨Z615,Z1750,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3555⟩,⟨(R u1 Z819 1),(R u101 Z1938 101),Z2768,Z3935⟩,⟨(R Z1123 u94 94),(R (R Z2194 u44 44) u171 171),(R u57 Z2926 57),Z4051⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4155,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1556,(R u63 Z2392 63),Z3321⟩,⟨(R Z701 u94 94),Z1818,Z2623,Z3644⟩,⟨(R Z889 u26 26),Z2023,Z2791,Z3957⟩,⟨(R u71 Z1172 71),Z2260,(R (R Z3099 u122 122) u123 123),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4105,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R u101 Z2310 101),Z3158⟩,⟨(R u73 Z473 73),(R (R (R (R Z1632 u24 24) u28 28) u64 64) u160 160),Z2473,Z3415⟩,⟨Z754,(R u37 Z1875 37),(R Z2696 u84 84),Z3756⟩,⟨Z1028,(R u57 Z2067 57),Z2829,(R Z3984 u84 84)⟩⟩,⟨⟨⟨Z288,Z4122,Z288,Z288⟩,(R u90 Z1436 90),(R Z2354 u14 14),(R (R Z3209 u94 94) u122 122)⟩,⟨Z547,(R u37 (R u1 Z1678 1) 37),(R u57 Z2503 57),Z3488⟩,⟨Z797,(R u37 Z1907 37),Z2748,(R Z3899 u84 84)⟩,⟨(R (R Z1098 u24 24) u150 150),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2907,Z4005⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4141,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z1495 u89 89) u94 94),Z2374,Z3307⟩,⟨Z628,(R (R Z1761 u66 66) u97 97),(R Z2588 u122 122),Z3598⟩,⟨(R u1 Z827 1),Z1957,Z2772,Z3944⟩,⟨(R Z1128 u94 94),(R Z2219 u123 123),(R u121 Z2939 121),Z4056⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4162,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u63 Z1568 63),Z2404,Z3325⟩,⟨(R u7 Z707 7),(R (R (R Z1842 u44 44) u52 52) u164 164),(R Z2641 u123 123),Z3661⟩,⟨Z918,Z2028,Z2795,(R Z3964 u14 14)⟩,⟨Z1212,Z2264,Z3105,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),Z4082,(R (R (R u1 Z18 1) u5 5) u9 9),(R (R (R u1 Z18 1) u5 5) u9 9)⟩,Z1228,Z2271,(R u63 (R u57 Z3116 57) 63)⟩,⟨(R u73 (R u65 Z422 65) 73),Z1582,Z2437,Z3372⟩,⟨(R u7 Z719 7),Z1852,Z2674,Z3670⟩,⟨(R Z943 u27 27),Z2034,Z2802,(R Z3970 u14 14)⟩⟩,⟨⟨⟨Z160,Z4110,Z160,Z160⟩,(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2325,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z493,Z1650,Z2481,Z3427⟩,⟨Z775,(R u37 Z1885 37),(R u37 Z2706 37),Z3817⟩,⟨(R Z1049 u5 5),(R u121 (R u73 Z2100 73) 121),(R Z2858 u127 127),(R Z3990 u84 84)⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4127,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1451,Z2361,(R (R (R u63 Z3232 63) u64 64) u191 191)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1728,Z2541,Z3500⟩,⟨Z804,(R u37 Z1912 37),Z2758,Z3918⟩,⟨Z1105,(R Z2166 u122 122),(R u57 Z2919 57),Z4010⟩⟩,⟨⟨⟨Z334,Z4147,Z334,Z334⟩,Z1509,Z2380,(R Z3312 u127 127)⟩,⟨(R u73 Z644 73),Z1787,Z2594,Z3604⟩,⟨Z868,(R u37 (R u7 Z1974 7) 37),Z2778,Z3950⟩,⟨(R u7 Z1149 7),Z2251,(R u57 Z3001 57),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4091,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u57 Z1253 57),Z2275,(R u57 Z3124 57)⟩,⟨Z440,(R u91 Z1591 91),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3382⟩,⟨(R u71 Z736 71),Z1861,Z2679,Z3696⟩,⟨(R (R (R (R Z992 u24 24) u28 28) u52 52) u148 148),Z2051,Z2810,(R Z3974 u14 14)⟩⟩,⟨⟨⟨Z185,Z4115,Z185,Z185⟩,(R u91 (R u90 Z1421 90) 91),Z2335,Z3186⟩,⟨(R u91 (R u73 Z522 73) 91),(R Z1654 u94 94),Z2485,Z3445⟩,⟨(R Z779 u14 14),(R u101 Z1892 101),(R Z2722 u181 181),Z3824⟩,⟨Z1064,Z2117,(R (R (R (R Z2881 u24 24) u52 52) u64 64) u184 184),(R Z3994 u84 84)⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4133,(R u7 Z311 7),(R u7 Z311 7)⟩,(R Z1471 u157 157),Z2367,(R (R (R u63 Z3236 63) u64 64) u191 191)⟩,⟨Z596,Z1734,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3506⟩,⟨Z810,(R u101 Z1934 101),Z2765,Z3927⟩,⟨Z1114,Z2170,(R u57 Z2923 57),Z4014⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4151,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1526 u14 14) u26 26),(R u63 Z2385 63),Z3317⟩,⟨Z687,(R (R Z1813 u67 67) u97 97),(R (R Z2616 u52 52) u179 179),Z3633⟩,⟨Z880,(R u101 (R u71 Z2000 71) 101),Z2784,Z3954⟩,⟨(R u71 Z1167 71),Z2255,(R u57 Z3013 57),Z4067⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4099,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R Z2299 u173 173),(R u121 Z3149 121)⟩,⟨(R u90 (R u73 Z469 73) 90),(R (R (R (R Z1628 u24 24) u28 28) u64 64) u160 160),Z2464,Z3388⟩,⟨(R u71 Z746 71),Z1869,Z2687,Z3752⟩,⟨(R (R (R (R Z996 u24 24) u28 28) u52 52) u148 148),Z2056,(R u63 Z2817 63),(R Z3978 u14 14)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z4119,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R u91 Z1427 91),Z2346,(R Z3205 u122 122)⟩,⟨(R u91 (R u73 Z535 73) 91),(R u37 (R u1 Z1666 1) 37),(R u57 Z2493 57),Z3470⟩,⟨Z788,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 Z2736 101),Z3868⟩,⟨Z1076,Z2135,Z2896,Z4001⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4137,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1489,Z2371,Z3304⟩,⟨(R (R (R Z620 u5 5) u9 9) u14 14),Z1752,Z2580,Z3557⟩,⟨(R u1 Z821 1),(R u101 Z1939 101),Z2769,(R Z3939 u14 14)⟩,⟨(R Z1124 u94 94),(R (R Z2195 u44 44) u171 171),(R u57 Z2927 57),Z4053⟩⟩,⟨⟨⟨(R u71 Z363 71),Z4156,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u63 Z1557 63),(R u63 Z2394 63),Z3322⟩,⟨(R Z702 u94 94),Z1825,Z2624,Z3645⟩,⟨(R u90 Z908 90),Z2025,Z2792,Z3958⟩,⟨(R u71 Z1174 71),Z2261,(R (R Z3100 u122 122) u123 123),Z4071⟩⟩⟩,⟨⟨⟨⟨Z141,Z4106,Z141,Z141⟩,(R u91 Z1372 91),(R u101 Z2311 101),Z3166⟩,⟨(R u90 (R u73 Z476 73) 90),Z1637,Z2474,Z3417⟩,⟨Z758,(R u37 Z1876 37),(R Z2697 u84 84),Z3757⟩,⟨Z1030,(R u57 Z2070 57),Z2833,(R Z3985 u84 84)⟩⟩,⟨⟨⟨Z289,Z4123,Z289,Z289⟩,Z1447,(R Z2355 u14 14),(R (R Z3210 u94 94) u122 122)⟩,⟨Z551,Z1712,(R u57 Z2506 57),Z3489⟩,⟨Z798,(R u37 Z1908 37),Z2753,Z3901⟩,⟨(R (R Z1099 u24 24) u150 150),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2908,Z4006⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4142,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1496 u89 89) u94 94),Z2375,Z3308⟩,⟨(R u73 Z631 73),(R (R Z1762 u66 66) u97 97),(R Z2589 u122 122),Z3599⟩,⟨(R u1 Z830 1),Z1958,Z2773,Z3945⟩,⟨Z1129,(R Z2220 u123 123),(R u121 Z2940 121),Z4057⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4163,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u63 Z1569 63),Z2409,Z3327⟩,⟨(R u7 Z710 7),(R (R (R Z1843 u44 44) u52 52) u164 164),(R Z2642 u123 123),Z3663⟩,⟨Z921,Z2029,Z2796,(R Z3965 u14 14)⟩,⟨Z1217,Z2266,(R u63 (R u57 Z3106 57) 63),Z4075⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z4085,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1229 u84 84),Z2272,(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u73 (R u65 Z424 65) 73),(R u91 Z1584 91),Z2439,Z3373⟩,⟨(R u7 Z722 7),Z1854,Z2675,Z3689⟩,⟨(R u91 Z961 91),Z2035,Z2803,(R Z3971 u14 14)⟩⟩,⟨⟨⟨Z161,Z4111,Z161,Z161⟩,(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2329,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z500,Z1651,Z2482,Z3430⟩,⟨Z776,(R u37 (R Z1888 u5 5) 37),(R u37 Z2710 37),Z3820⟩,⟨Z1051,(R u121 Z2102 121),Z2859,(R Z3991 u84 84)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4128,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1452,Z2362,(R (R (R u63 Z3233 63) u64 64) u191 191)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1729,Z2547,Z3501⟩,⟨Z806,(R u37 Z1913 37),Z2760,Z3921⟩,⟨Z1108,(R Z2167 u122 122),(R u57 Z2920 57),Z4011⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4148,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1515,Z2381,(R Z3313 u127 127)⟩,⟨(R Z649 u69 69),Z1788,Z2606,Z3610⟩,⟨Z871,(R u101 (R u71 Z1988 71) 101),Z2780,Z3951⟩,⟨(R (R Z1151 u24 24) u151 151),Z2252,(R u57 Z3002 57),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4093,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R (R Z1256 u9 9) u26 26) u27 27),Z2276,(R u121 Z3136 121)⟩,⟨Z455,(R Z1603 u127 127),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3384⟩,⟨(R u71 Z739 71),Z1865,Z2681,Z3742⟩,⟨(R (R (R Z993 u24 24) u52 52) u148 148),Z2053,(R u63 Z2811 63),(R Z3975 u14 14)⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u84 84),Z4116,(R (R (R Z188 u66 66) u67 67) u84 84),(R (R (R Z188 u66 66) u67 67) u84 84)⟩,(R u91 (R u90 Z1423 90) 91),Z2340,Z3187⟩,⟨(R u91 Z525 91),(R Z1655 u94 94),Z2487,Z3446⟩,⟨(R Z780 u14 14),(R u101 Z1895 101),(R u101 Z2729 101),Z3825⟩,⟨(R (R Z1072 u69 69) u81 81),Z2122,(R (R (R (R Z2884 u24 24) u52 52) u64 64) u184 184),(R Z3995 u84 84)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4134,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1472 u157 157),Z2368,Z3301⟩,⟨Z597,Z1735,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3519⟩,⟨(R u1 Z814 1),(R u101 Z1936 101),Z2766,Z3931⟩,⟨Z1115,(R (R Z2191 u44 44) u171 171),(R u57 Z2924 57),Z4015⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4153,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1553,(R u63 Z2388 63),Z3318⟩,⟨Z689,(R (R Z1814 u67 67) u97 97),(R (R Z2618 u52 52) u179 179),Z3635⟩,⟨Z883,Z2011,Z2788,Z3955⟩,⟨(R u71 Z1169 71),Z2257,Z3052,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4103,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R u101 Z2304 101),(R u121 Z3150 121)⟩,⟨(R u73 Z470 73),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2467,Z3390⟩,⟨(R u71 Z749 71),Z1870,Z2690,Z3753⟩,⟨Z1023,Z2057,(R u63 Z2821 63),(R Z3980 u84 84)⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u14 14),Z4120,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u90 Z1432 90),(R Z2351 u14 14),(R (R Z3206 u94 94) u122 122)⟩,⟨(R u91 Z538 91),(R u37 (R u1 Z1672 1) 37),(R u57 Z2497 57),Z3473⟩,⟨Z794,Z1905,(R u101 Z2740 101),Z3895⟩,⟨Z1094,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2900,Z4002⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4138,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1493,Z2372,Z3305⟩,⟨(R (R (R Z621 u5 5) u9 9) u14 14),Z1755,Z2583,Z3559⟩,⟨(R u1 Z823 1),(R u101 Z1940 101),Z2770,(R Z3940 u84 84)⟩,⟨(R Z1126 u94 94),Z2198,(R u57 Z2928 57),Z4054⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4159,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u63 Z1562 63),(R u63 Z2398 63),Z3323⟩,⟨(R Z703 u94 94),Z1831,Z2630,Z3647⟩,⟨(R (R (R Z913 u66 66) u81 81) u84 84),Z2026,Z2793,(R (R Z3960 u14 14) u84 84)⟩,⟨(R u71 Z1175 71),Z2262,(R (R Z3101 u122 122) u123 123),Z4072⟩⟩⟩,⟨⟨⟨⟨Z155,Z4107,Z155,Z155⟩,(R u91 Z1373 91),(R u101 Z2317 101),Z3167⟩,⟨(R u90 Z478 90),Z1638,Z2475,Z3420⟩,⟨Z764,(R u37 Z1879 37),(R Z2699 u84 84),Z3810⟩,⟨Z1034,(R u57 Z2076 57),Z2836,(R Z3987 u84 84)⟩⟩,⟨⟨⟨Z293,Z4124,Z293,Z293⟩,Z1448,Z2356,(R u63 Z3225 63)⟩,⟨Z557,Z1724,(R u121 Z2516 121),Z3491⟩,⟨Z799,(R u37 Z1909 37),Z2754,Z3907⟩,⟨(R (R Z1100 u24 24) u150 150),Z2145,Z2909,Z4007⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4143,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z1498 u89 89) u94 94),Z2376,Z3309⟩,⟨(R u73 Z632 73),(R (R Z1763 u66 66) u97 97),(R Z2591 u122 122),Z3601⟩,⟨(R Z833 u145 145),(R u37 (R u7 Z1962 7) 37),Z2774,Z3946⟩,⟨(R u7 Z1145 7),(R Z2221 u123 123),(R u121 Z2942 121),Z4058⟩⟩,⟨⟨⟨Z386,Z4165,Z386,Z386⟩,(R Z1574 u27 27),(R Z2432 u127 127),Z3328⟩,⟨(R u7 Z713 7),(R (R (R Z1844 u44 44) u52 52) u164 164),(R Z2644 u123 123),Z3665⟩,⟨Z924,Z2030,Z2797,(R Z3966 u14 14)⟩,⟨Z1222,Z2267,(R u57 Z3110 57),Z4076⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z4087,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1231 u84 84),Z2273,(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u73 (R u65 Z431 65) 73),(R u91 Z1585 91),Z2444,Z3376⟩,⟨(R u7 Z723 7),Z1855,Z2676,Z3690⟩,⟨(R (R (R Z966 u67 67) u81 81) u84 84),Z2048,Z2806,(R Z3972 u14 14)⟩⟩,⟨⟨⟨Z163,Z4112,Z163,Z163⟩,(R (R u91 (R Z1391 u89 89) 91) u123 123),Z2330,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R (R Z514 u9 9) u27 27),Z1652,Z2483,Z3441⟩,⟨Z777,(R u101 Z1889 101),(R u37 Z2712 37),Z3821⟩,⟨Z1053,(R u121 (R u73 Z2106 73) 121),Z2862,(R Z3992 u84 84)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4129,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1469 u157 157),Z2365,(R (R (R u63 Z3234 63) u64 64) u191 191)⟩,⟨Z593,Z1730,Z2560,Z3503⟩,⟨Z807,(R u37 Z1915 37),Z2762,Z3923⟩,⟨Z1109,(R Z2168 u122 122),(R u57 Z2921 57),Z4012⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4149,(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R Z1521 u14 14) u26 26),Z2382,(R Z3314 u127 127)⟩,⟨Z680,Z1791,Z2613,Z3613⟩,⟨Z876,(R u101 (R u71 Z1997 71) 101),Z2781,Z3952⟩,⟨(R u71 Z1161 71),Z2253,(R u63 (R u57 Z3010 57) 63),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4095,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u90 Z1328 90),(R u37 Z2278 37),(R u121 Z3137 121)⟩,⟨(R (R (R Z461 u9 9) u14 14) u26 26),Z1606,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3385⟩,⟨(R u71 Z740 71),Z1866,Z2684,Z3746⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),Z2054,Z2813,(R Z3976 u14 14)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u84 84),Z4117,(R (R (R Z190 u66 66) u67 67) u84 84),(R (R (R Z190 u66 66) u67 67) u84 84)⟩,(R u91 (R u90 Z1424 90) 91),Z2341,Z3192⟩,⟨(R u91 Z529 91),(R Z1656 u94 94),Z2488,Z3449⟩,⟨(R Z782 u14 14),(R u101 Z1896 101),(R u101 Z2732 101),Z3854⟩,⟨(R (R Z1074 u69 69) u81 81),Z2124,(R (R (R (R Z2885 u24 24) u52 52) u64 64) u184 184),(R Z3996 u84 84)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4135,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1473 u157 157),Z2369,Z3302⟩,⟨Z599,Z1749,(R (R Z2566 u58 58) u178 178),Z3524⟩,⟨(R u1 Z817 1),(R u101 Z1937 101),Z2767,Z3933⟩,⟨Z1121,(R (R Z2193 u44 44) u171 171),(R u57 Z2925 57),Z4050⟩⟩,⟨⟨⟨(R (R Z360 u24 24) u136 136),Z4154,(R (R Z360 u24 24) u136 136),(R (R Z360 u24 24) u136 136)⟩,Z1555,Z2389,Z3319⟩,⟨(R Z699 u94 94),(R (R Z1817 u67 67) u97 97),(R (R Z2619 u52 52) u179 179),Z3639⟩,⟨(R Z885 u26 26),Z2022,Z2790,Z3956⟩,⟨(R u71 Z1171 71),Z2258,Z3095,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4104,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R u90 (R Z1338 u89 89) 90) u122 122),(R u101 Z2307 101),(R Z3155 u127 127)⟩,⟨(R u90 (R u73 Z472 73) 90),(R (R (R (R Z1631 u24 24) u28 28) u64 64) u160 160),Z2471,Z3412⟩,⟨(R u71 Z751 71),(R u37 Z1873 37),(R Z2695 u84 84),Z3754⟩,⟨Z1025,Z2064,(R u63 Z2824 63),(R Z3983 u84 84)⟩⟩,⟨⟨⟨Z287,Z4121,Z287,Z287⟩,(R u90 Z1433 90),(R Z2353 u14 14),(R (R Z3207 u94 94) u122 122)⟩,⟨Z546,(R u37 (R u1 Z1677 1) 37),(R u57 Z2499 57),Z3475⟩,⟨Z795,(R u37 Z1906 37),(R u101 Z2742 101),(R Z3897 u14 14)⟩,⟨(R (R Z1097 u24 24) u150 150),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2906,Z4003⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4140,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z1494 u89 89) u94 94),Z2373,Z3306⟩,⟨(R u73 Z626 73),(R (R Z1760 u66 66) u97 97),Z2586,Z3560⟩,⟨(R u1 Z825 1),(R u101 Z1941 101),Z2771,Z3941⟩,⟨(R Z1127 u94 94),(R Z2217 u123 123),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4055⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4160,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u63 Z1563 63),(R u63 Z2401 63),Z3324⟩,⟨(R Z704 u94 94),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2633,Z3651⟩,⟨Z917,Z2027,Z2794,(R Z3961 u14 14)⟩,⟨Z1210,Z2263,(R (R Z3102 u122 122) u123 123),Z4073⟩⟩⟩,⟨⟨⟨⟨Z158,Z4108,Z158,Z158⟩,(R u91 Z1384 91),(R u101 Z2320 101),Z3168⟩,⟨(R u90 Z482 90),Z1639,Z2477,Z3424⟩,⟨Z765,(R u37 Z1880 37),Z2700,Z3811⟩,⟨Z1041,(R u121 Z2093 121),Z2839,(R Z3988 u84 84)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4125,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1449,Z2358,(R u63 Z3226 63)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1726,(R u121 Z2519 121),Z3495⟩,⟨Z800,(R u37 Z1910 37),Z2755,Z3909⟩,⟨(R (R Z1102 u24 24) u150 150),Z2158,Z2910,Z4008⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4144,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1502,Z2377,Z3310⟩,⟨Z635,Z1765,(R Z2592 u122 122),Z3602⟩,⟨Z864,(R u37 (R u7 Z1971 7) 37),Z2776,Z3948⟩,⟨(R u7 Z1146 7),(R Z2222 u123 123),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),Z4059⟩⟩,⟨⟨(R u73 (R u65 Z415 65) 73),(R u91 Z1580 91),(R Z2433 u127 127),Z3351⟩,⟨(R u7 Z714 7),Z1846,(R Z2645 u123 123),Z3666⟩,⟨(R Z938 u27 27),Z2031,Z2799,(R Z3968 u14 14)⟩,⟨Z1223,Z2268,(R u57 Z3111 57),Z4077⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
