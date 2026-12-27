import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 13892780056) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288719403) (lf 990910679573102740) (lf 8389615723)) (node (node (lf 7674638256168252833928) (lf 123157516910646) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1396146124410372118) (lf 139103053766869) (lf 3457297)) (node (node (lf 1279039888104259596) (lf 136353669906516) (lf 1279039888104259596) (lf 1279039888104259596)) (lf 140200551866527) (lf 66528037642343) (lf 3473729)) (node (lf 99517145063587) (lf 876635) (lf 9298226494919463764140) (lf 3408249))) (node (node (node (lf 581639) (lf 11274936360) (lf 581639) (lf 581639)) (lf 62126769446959) (lf 14564368537) (lf 16980476092)) (node (node (lf 46730922074117) (lf 131953878499386) (lf 46730922074117) (lf 46730922074117)) (lf 16711606441) (lf 15101321375) (lf 3277083)) (node (node (lf 12819095707) (lf 138553901154406) (lf 12819095707) (lf 12819095707)) (lf 12953559201) (lf 136904835915945) (lf 3539273)) (node (lf 88859811084653856798556166) (lf 14027432133) (lf 132507192058031) (lf 3383707))) (node (node (node (lf 900812294115631238) (lf 11543371820) (lf 900812294115631238) (lf 900812294115631238)) (lf 132503030833321) (lf 136903761928345) (lf 17114579134)) (node (node (lf 10671562903) (lf 13422362691) (lf 10671562903) (lf 10671562903)) (lf 1531963) (lf 123709890896033) (lf 3326247)) (node (lf 6509830161) (lf 125358554316997) (lf 7449960491) (lf 3244383)) (node (lf 10920940892388331929608) (lf 1958095) (lf 132507192107185) (lf 12483354682))) (node (node (node (lf 1187857) (lf 13893009460) (lf 1187857) (lf 1187857)) (lf 3959840803) (lf 6510321755) (lf 3482023)) (node (node (lf 14563877013) (lf 14227767375) (lf 14563877013) (lf 14563877013)) (lf 139100906021037) (lf 15638241477) (lf 3473717)) (node (lf 2886000675) (lf 119310502125765) (lf 139104396091627) (lf 3195245)) (node (lf 1053937981860438178) (lf 132505178546321) (lf 1666398940255895602) (lf 16107044871)))) (node (node (node (node (lf 2483101701) (lf 126454038577176) (lf 2483101701) (lf 2483101701)) (lf 12819243183) (lf 990910679573102740) (lf 8523833435)) (node (node (lf 1812127763) (lf 136351656640566) (lf 1812127763) (lf 1812127763)) (lf 1396180759362191382) (lf 139103053717709) (lf 3162391)) (node (node (lf 1302559) (lf 126458870415456) (lf 1302559) (lf 1302559)) (lf 9371810785588751483038) (lf 66527500754985) (lf 3178821)) (node (lf 99517413531813) (lf 1925339) (lf 69826572574823) (lf 3506553))) (node (node (node (lf 1630343) (lf 15302197288) (lf 1630343) (lf 1630343)) (lf 35737416605713) (lf 16711885001) (lf 139104060407996)) (node (node (lf 5704687637) (lf 12885450816) (lf 5704687637) (lf 5704687637)) (lf 16711688373) (lf 9371954918371161129118) (lf 3440925)) (node (node (lf 14966841503) (lf 139654083887216) (lf 14966841503) (lf 14966841503)) (lf 581699) (lf 136904835899593) (lf 3260747)) (node (lf 6715398561535624495238) (lf 15906480325) (lf 8855513644349823500462) (lf 3539327))) (node (node (node (lf 5167751181) (lf 15302230060) (lf 5167751181) (lf 5167751181)) (lf 132504104607913) (lf 6241869907) (lf 3195139)) (node (node (lf 1253401) (lf 15435874371) (lf 1253401) (lf 1253401)) (lf 11585104749883086422042) (lf 1013431976714764448) (lf 3457321)) (node (lf 53330676293657) (lf 15503794375) (lf 15906726059) (lf 3375457)) (node (lf 8560081976655523119240) (lf 53331750395921) (lf 1085498367919587536) (lf 13422362631))) (node (node (node (lf 5435957257) (lf 126455917625396) (lf 5435957257) (lf 5435957257)) (lf 169328347856932) (lf 53332555767885) (lf 3178761)) (node (node (lf 3959676955) (lf 1867983) (lf 3959676955) (lf 3959676955)) (lf 139100905971885) (lf 1892455) (lf 3408183)) (node (lf 11476983971) (lf 128107132035271) (lf 139104396091621) (lf 3285391)) (node (lf 59926672416811) (lf 6107603027) (lf 8523800679) (lf 16912449543)))) (node (node (node (node (lf 4630618117) (lf 139648178307096) (lf 4630618117) (lf 4630618117)) (lf 12819226791) (lf 122060287819926) (lf 2072701)) (node (node (lf 29138736029715) (lf 12482797626) (lf 29138736029715) (lf 29138736029715)) (lf 12953510069) (lf 1826911) (lf 3293463)) (node (node (lf 2080595991) (lf 139653010145376) (lf 2080595991) (lf 2080595991)) (lf 21475368992) (lf 62129453998121) (lf 3211591)) (node (lf 1368103) (lf 6241787981) (lf 61030076833839) (lf 3375485))) (node (node (node (lf 22541666230281) (lf 138549740404776) (lf 22541666230281) (lf 22541666230281)) (lf 62125695639569) (lf 136904298930389) (lf 1720444884832141422)) (node (node (lf 14228324501) (lf 116561118134336) (lf 14228324501) (lf 14228324501)) (lf 12953395353) (lf 12986944728738600452128) (lf 3522847)) (node (lf 6509830175) (lf 46734143692805) (lf 132506789159081) (lf 3211601)) (node (lf 26940786663433) (lf 15906480269) (lf 62129856946225) (lf 11275395112))) (node (node (node (lf 385041) (lf 138550008840236) (lf 385041) (lf 385041)) (lf 8855301943827363070096) (lf 8255135771) (lf 3285391)) (node (node (lf 10330320810210796666888) (lf 13422420040) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 855787295844155546) (lf 1892581) (lf 3309867)) (node (lf 123705863905425) (lf 57729259986953) (lf 68727060930667) (lf 3514795)) (node (lf 58827831877675) (lf 62128917192721) (lf 1085498367650955440) (lf 14227767303))) (node (node (node (lf 82209907429036952849055752) (lf 139650057355316) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 169328347742228) (lf 6510321741) (lf 3244301)) (node (node (lf 12483543195) (lf 16643981391) (lf 12483543195) (lf 12483543195)) (lf 106115691405471) (lf 13208400242012188368934) (lf 3522871)) (node (lf 29139809902627) (lf 119311039013061) (lf 139104396091565) (lf 3457393)) (node (lf 11068532859376786292772) (lf 51132995510293) (lf 206716307161192) (lf 94568200896536)))) (node (node (node (node (lf 1105927) (lf 102265856147496) (lf 1105927) (lf 1105927)) (lf 26941189365801) (lf 14899789974) (lf 1711436586065690716)) (node (node (lf 1677893637) (lf 116560715481146) (lf 1677893637) (lf 1677893637)) (lf 12953510057) (lf 12913288357382577569822) (lf 3473689)) (node (node (lf 10805829783) (lf 16913301628) (lf 10805829783) (lf 10805829783)) (lf 12953575613) (lf 136905372803303) (lf 3408201)) (node (lf 56628540153895) (lf 7315497029) (lf 110621361574202983892762670) (lf 3473789))) (node (node (node (lf 110511187435657) (lf 102266124582956) (lf 110511187435657) (lf 110511187435657)) (lf 106114751783085) (lf 136903762026649) (lf 14093884496544902529118)) (node (node (lf 30238247673875) (lf 131954281152576) (lf 30238247673875) (lf 30238247673875)) (lf 864791196094234776) (lf 1585320401323032608) (lf 3178789)) (node (lf 2214797329) (lf 125908377215173) (lf 9150666052578913616040) (lf 3490133)) (node (lf 57727112224777) (lf 909391) (lf 13577312605488242360368) (lf 12080701492))) (node (node (node (lf 1433745) (lf 105565196386356) (lf 1433745) (lf 1433745)) (lf 3557187603) (lf 122060556427418) (lf 3350935)) (node (node (lf 1261025489527668744) (lf 126457259802696) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 106115557187757) (lf 1892515) (lf 3309873)) (node (lf 1008911880453030032) (lf 12101532526851584983048) (lf 68726792233005) (lf 3424615)) (node (lf 102816082665643) (lf 123709085556881) (lf 974899) (lf 1867783))) (node (node (node (lf 14026940553) (lf 109963377180726) (lf 14026940553) (lf 14026940553)) (lf 103366241058964) (lf 8389369941) (lf 3244303)) (node (node (lf 6241394715) (lf 123159530176596) (lf 6241394715) (lf 6241394715)) (lf 140200686117023) (lf 15638257863) (lf 3350935)) (node (lf 29139809902597) (lf 8560226109437932765320) (lf 130307497500845) (lf 3359091)) (node (lf 8707709976289488486564) (lf 12544200348022960848916) (lf 25233924200) (lf 105563317338136))))) (node (node (node (node (node (lf 1335431) (lf 116558433779736) (lf 1335431) (lf 1335431)) (lf 3288719399) (lf 120960776315028) (lf 8389615707)) (node (node (lf 1543675923) (lf 15302311990) (lf 1543675923) (lf 1543675923)) (lf 1396180759362289702) (lf 123709890928845) (lf 3490065)) (node (node (lf 10478164982626674442252) (lf 138552693194836) (lf 10478164982626674442252) (lf 10478164982626674442252)) (lf 140200551833775) (lf 62129454243913) (lf 3506497)) (node (lf 125905424130211) (lf 12175328519692063703106) (lf 1957999) (lf 3424633))) (node (node (node (lf 1122439) (lf 13892911144) (lf 1122439) (lf 1122439)) (lf 35737416605737) (lf 15101272265) (lf 16980345020)) (node (node (lf 46732801155093) (lf 136351925076026) (lf 46732801155093) (lf 46732801155093)) (lf 16711606425) (lf 140202833862815) (lf 3326235)) (node (node (lf 14966579355) (lf 139653412798566) (lf 14966579355) (lf 14966579355)) (lf 12953460897) (lf 136905372803301) (lf 3162443)) (node (lf 88859811120685952352403462) (lf 14832771277) (lf 140203907735727) (lf 3408255))) (node (node (node (lf 1155085) (lf 13892943916) (lf 1155085) (lf 1155085)) (lf 106114751766673) (lf 9150593986187708924056) (lf 140203706269886)) (node (node (lf 12282175639) (lf 14227767363) (lf 12282175639) (lf 12282175639)) (lf 1414162721943142426) (lf 123709622460577) (lf 3375401)) (node (lf 6510092321) (lf 1630279) (lf 13355992209000642732074) (lf 3277151)) (node (lf 10920940892388331913224) (lf 1712209) (lf 132507192074449) (lf 12885426183))) (node (node (node (lf 1140957193) (lf 116560312827956) (lf 1140957193) (lf 1140957193)) (lf 3959840787) (lf 68725718605909) (lf 3514795)) (node (node (lf 10805780617) (lf 14228774996) (lf 10805780617) (lf 10805780617)) (lf 106115557138605) (lf 15906676933) (lf 3506485)) (node (lf 10699336765825203077155) (lf 128106595147973) (lf 132507057873069) (lf 3309933)) (node (lf 1053944579064422562) (lf 132506252353681) (lf 8523817079) (lf 16107233392)))) (node (node (node (node (lf 4630585349) (lf 131951596797976) (lf 4630585349) (lf 4630585349)) (lf 16040468655) (lf 14967054535) (lf 8523833403)) (node (node (lf 82814444134824463330082835) (lf 138550679928886) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12819292327) (lf 1008927827197329612) (lf 3211543)) (node (node (lf 2214846491) (lf 131956428636256) (lf 2214846491) (lf 2214846491)) (lf 1581121) (lf 57731273269289) (lf 3195205)) (node (lf 125906229469349) (lf 128657491869900) (lf 62129856897071) (lf 3539321))) (node (node (node (lf 1122313) (lf 126455112319016) (lf 1122313) (lf 1122313)) (lf 62126769446957) (lf 14564270233) (lf 2089087)) (node (node (lf 46732801122309) (lf 109964048269376) (lf 46732801122309) (lf 46732801122309)) (lf 12148088985) (lf 1843297) (lf 3490077)) (node (node (lf 1318945) (lf 138555109113976) (lf 1318945) (lf 1318945)) (lf 680003) (lf 136904835899561) (lf 3293515)) (node (lf 1384489) (lf 13758931085) (lf 9372022478413690945710) (lf 10200743943))) (node (node (node (lf 9887797121270329483268) (lf 126455380754476) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 132503030800529) (lf 6241869851) (lf 3227907)) (node (node (lf 18143619768341) (lf 16107044931) (lf 18143619768341) (lf 18143619768341)) (lf 105016045559963) (lf 1013431976714698912) (lf 3506473)) (node (lf 53330676293649) (lf 1035941177416278150) (lf 1958123) (lf 3408225)) (node (lf 1400875) (lf 62128917192777) (lf 1085498367919587504) (lf 13422878792))) (node (node (node (lf 3288604689) (lf 131953475846196) (lf 3288604689) (lf 3288604689)) (lf 169328347856916) (lf 68725987057749) (lf 3326217)) (node (node (lf 3959644179) (lf 15435874383) (lf 3959644179) (lf 3959644179)) (lf 864795044787683500) (lf 61029942616103) (lf 3424567)) (node (lf 1400995) (lf 114912455614601) (lf 132507057823949) (lf 3309935)) (node (lf 59926403964965) (lf 5704933395) (lf 8523800631) (lf 16912539772)))) (node (node (node (node (lf 2483200005) (lf 94569274638376) (lf 2483200005) (lf 2483200005)) (lf 16040583343) (lf 14899937430) (lf 1711436586065690716)) (node (node (lf 46730922074131) (lf 109963645616186) (lf 46730922074131) (lf 46730922074131)) (lf 12282405033) (lf 69825498701915) (lf 3375385)) (node (node (lf 6375596059) (lf 15436906598) (lf 6375596059) (lf 6375596059)) (lf 175926222913568) (lf 66527500509225) (lf 3227975)) (node (lf 30239321546787) (lf 7315529805) (lf 69826438324271) (lf 3391869))) (node (node (node (lf 40133852274697) (lf 139649252048936) (lf 40133852274697) (lf 40133852274697)) (lf 62126769446929) (lf 123709622493337) (lf 1720444884832141406)) (node (node (lf 14228553877) (lf 123158187999296) (lf 14228553877) (lf 14228553877)) (lf 16711688361) (lf 1585320401457348640) (lf 3359011)) (node (lf 35736342749209) (lf 11953832472922519257092) (lf 136904835670185) (lf 3375445)) (node (lf 57727649128487) (lf 663631) (lf 62129856913457) (lf 11543085063))) (node (node (node (lf 9961593105864873607174) (lf 139649520484396) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3691421747) (lf 14967087323) (lf 3293443)) (node (node (lf 1261025489527685140) (lf 116561655005256) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 103366643761306) (lf 1925349) (lf 3391789)) (node (lf 123708011454617) (lf 57729796874309) (lf 68726792478765) (lf 3539297)) (node (lf 58827831894059) (lf 101553901283135817486237712) (lf 1085497268139327664) (lf 14228185172))) (node (node (node (lf 14026940557) (lf 102266795671606) (lf 14026940557) (lf 14026940557)) (lf 12685058213) (lf 8389402717) (lf 3326221)) (node (node (lf 14631026843) (lf 16644694136) (lf 14631026843) (lf 14631026843)) (lf 140200686117051) (lf 13208400238713586106406) (lf 3359035)) (node (lf 29140078338083) (lf 128107668971721) (lf 132507057627309) (lf 3482023)) (node (lf 11068532859376786243596) (lf 1531274456545771588) (lf 206716307161192) (lf 98966247473176)))) (node (node (node (node (lf 73735) (lf 105564391079976) (lf 73735) (lf 73735)) (lf 35737416622125) (lf 15101272277) (lf 208915598770268)) (node (node (lf 3556974613) (lf 123157785346106) (lf 3556974613) (lf 3556974613)) (lf 12953510041) (lf 15101321435) (lf 3490073)) (node (node (lf 12819112095) (lf 17047519358) (lf 12819112095) (lf 12819112095)) (lf 12953575601) (lf 132506789404873) (lf 3424585)) (node (lf 56628540137507) (lf 5167947789) (lf 140203907735787) (lf 3506557))) (node (node (node (lf 110512261177481) (lf 105564659515436) (lf 110512261177481) (lf 110512261177481)) (lf 132503030849709) (lf 136904298930377) (lf 140203773386943)) (node (node (lf 30238650343447) (lf 136352327729216) (lf 30238650343447) (lf 30238650343447)) (lf 1116998272919437480) (lf 123710025212121) (lf 3211559)) (node (lf 4362346521) (lf 125908377247941) (lf 1925227) (lf 3539285)) (node (lf 57727649128457) (lf 1712335) (lf 13577312604388730732592) (lf 12214255623))) (node (node (node (lf 1302663) (lf 12080144436) (lf 1302663) (lf 1302663)) (lf 3959873587) (lf 1810525) (lf 3416479)) (node (node (lf 88520954929301) (lf 131954818023496) (lf 88520954929301) (lf 88520954929301)) (lf 139101174472891) (lf 1925283) (lf 3375413)) (node (lf 1335331) (lf 12101532530700077023240) (lf 13429734148749316948012) (lf 3457383)) (node (lf 102815948431523) (lf 132505178579089) (lf 1007699) (lf 1867911))) (node (node (node (lf 11879587985) (lf 12214460470) (lf 11879587985) (lf 11879587985)) (lf 1499191) (lf 8389369933) (lf 3260687)) (node (node (lf 6241345557) (lf 15302557780) (lf 6241345557) (lf 6241345557)) (lf 105015911309471) (lf 131407277777095) (lf 3375425)) (node (lf 29140078338053) (lf 8560262138234951729288) (lf 139104127393965) (lf 3391859)) (node (lf 8707655931444491223180) (lf 1531274456545656852) (lf 16712016089) (lf 10201096216))))) (node (node (node (node (node (lf 1327238) (lf 123155503644696) (lf 1327238) (lf 1327238)) (lf 7449485359) (lf 118761551593620) (lf 8389615675)) (node (node (lf 3422724115) (lf 126456051843126) (lf 3422724115) (lf 3422724115)) (lf 1396180759362289686) (lf 139103322218709) (lf 3358995)) (node (node (lf 1279072873855795220) (lf 139652204838996) (lf 1279072873855795220) (lf 1279072873855795220)) (lf 140200551833759) (lf 62129454243881) (lf 3522881)) (node (lf 99517413499043) (lf 1794253) (lf 62129856929895) (lf 3449251))) (node (node (node (lf 1237127) (lf 116559507521576) (lf 1237127) (lf 1237127)) (lf 26941055115281) (lf 16711950553) (lf 139104060407996)) (node (node (lf 3556941829) (lf 138550948364346) (lf 3556941829) (lf 3556941829)) (lf 12953493673) (lf 17114587355) (lf 3375389)) (node (node (lf 12819095703) (lf 136355548954736) (lf 12819095703) (lf 12819095703)) (lf 869299194305052832) (lf 132506789388489) (lf 3195211)) (node (lf 127005875314855) (lf 15906513101) (lf 140203773485287) (lf 3441023))) (node (node (node (lf 3020038157) (lf 116559775957036) (lf 3020038157) (lf 3020038157)) (lf 132504104607917) (lf 1794139) (lf 3162371)) (node (node (lf 12282224791) (lf 15033172035) (lf 12282224791) (lf 12282224791)) (lf 1414197357163462698) (lf 1013431976714764496) (lf 3408169)) (node (lf 35736342700049) (lf 12027628456416746422278) (lf 16040960235) (lf 3318163)) (node (lf 11879653543) (lf 53331750395977) (lf 132507057856721) (lf 12886007872))) (node (node (node (lf 3288473613) (lf 123157382692916) (lf 3288473613) (lf 3288473613)) (lf 1482805) (lf 6241869909) (lf 3522821)) (node (node (lf 7969714099905612644488) (lf 15033172047) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 139101174472885) (lf 130307766132933) (lf 3522869)) (node (lf 11208532131) (lf 110514274869385) (lf 139104127639781) (lf 3211631)) (node (lf 1417261) (lf 8265082710607389065360) (lf 8121147495) (lf 16643981319)))) (node (node (node (node (lf 1409392645) (lf 136349643374616) (lf 1409392645) (lf 1409392645)) (lf 11745452199) (lf 14564253847) (lf 8255266875)) (node (node (lf 1220629) (lf 139650191573046) (lf 1220629) (lf 1220629)) (lf 12819292311) (lf 1135030266232520908) (lf 3227927)) (node (node (lf 2214846487) (lf 136354475212896) (lf 2214846487) (lf 2214846487)) (lf 175926222913568) (lf 66528037642313) (lf 3227973)) (node (lf 125906229502117) (lf 1679437) (lf 69826572574767) (lf 3187075))) (node (node (node (lf 22541666164741) (lf 131952670539816) (lf 22541666164741) (lf 22541666164741)) (lf 35737416572945) (lf 16711884953) (lf 69827243663455)) (node (node (lf 117110136316053) (lf 12885549120) (lf 117110136316053) (lf 117110136316053)) (lf 16711590057) (lf 53332690051153) (lf 3522845)) (node (node (lf 2214846489) (lf 139654620758136) (lf 2214846489) (lf 2214846489)) (lf 1613893) (lf 136905372803273) (lf 3342667)) (node (lf 26940786663461) (lf 15906611405) (lf 1974385) (lf 10201653272))) (node (node (node (lf 13691617421) (lf 131952938975276) (lf 13691617421) (lf 13691617421)) (lf 132504104607889) (lf 6376087579) (lf 3252619)) (node (node (lf 13745439023113) (lf 16643981379) (lf 13745439023113) (lf 13745439023113)) (lf 104466222637226) (lf 1013431976446263456) (lf 3522857)) (node (lf 123705863954585) (lf 1646665) (lf 1925291) (lf 3440993)) (node (lf 32438747504683) (lf 53331750363153) (lf 8892402629997261095088) (lf 1105999))) (node (node (node (lf 5436088337) (lf 136351522422836) (lf 5436088337) (lf 5436088337)) (lf 1387137825643986964) (lf 6510321749) (lf 3178765)) (node (node (lf 6107389979) (lf 16107044943) (lf 6107389979) (lf 6107389979)) (lf 106115691405495) (lf 65427854647335) (lf 3473719)) (node (lf 1351717) (lf 128107668906183) (lf 132507057823917) (lf 3342703)) (node (lf 59926672416805) (lf 1744981) (lf 7986798647) (lf 17046757502)))) (node (node (node (node (lf 4630814725) (lf 98967321215016) (lf 4630814725) (lf 4630814725)) (lf 8781505959783715651750) (lf 14497136790) (lf 208915598884972)) (node (node (lf 3556941843) (lf 12482895930) (lf 3556941843) (lf 3556941843)) (lf 12282405017) (lf 69825498701855) (lf 3408153)) (node (node (lf 6375596055) (lf 16107995248) (lf 6375596055) (lf 6375596055)) (lf 175926222913568) (lf 132506789404901) (lf 3342663)) (node (lf 30239724216359) (lf 5436448781) (lf 69826438291503) (lf 3416479))) (node (node (node (lf 40134926082057) (lf 98967589650476) (lf 40134926082057) (lf 40134926082057)) (lf 91882494582086001678942224) (lf 136903762026697) (lf 1720444884832075870)) (node (node (lf 1237015) (lf 15302393920) (lf 1237015) (lf 1237015)) (lf 16711688345) (lf 12986944728738600452128) (lf 3391779)) (node (lf 53328528793625) (lf 117111747322053) (lf 8855486620552901755048) (lf 3391829)) (node (lf 26940786647049) (lf 647239) (lf 62129722695729) (lf 11543830572))) (node (node (node (lf 1187975) (lf 100067638165556) (lf 1187975) (lf 1187975)) (lf 3959857203) (lf 14832853147) (lf 3318163)) (node (node (lf 1261021641035644936) (lf 123158724870216) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 104466155389082) (lf 1876131) (lf 3457325)) (node (lf 123708011454609) (lf 44535120437257) (lf 68727060930637) (lf 3359079)) (node (lf 10994520702001000833058) (lf 132505178579145) (lf 1007735) (lf 15033171975))) (node (node (node (lf 10805715081) (lf 105565330604086) (lf 10805715081) (lf 10805715081)) (lf 12685058197) (lf 68725718556749) (lf 3162383)) (node (node (lf 2214813717) (lf 16912449615) (lf 2214813717) (lf 2214813717)) (lf 140200686117047) (lf 108203214782563847118569510) (lf 3391803)) (node (lf 29140078370853) (lf 8560262142083443769540) (lf 139104127590605) (lf 3506545)) (node (lf 130303739125925) (lf 1531274456545771540) (lf 25233924214) (lf 100065759117336)))) (node (node (node (node (lf 188423) (lf 11274838056) (lf 188423) (lf 188423)) (lf 35737416622121) (lf 14564368585) (lf 139104127525053)) (node (node (lf 5704458261) (lf 15302344762) (lf 5704458261) (lf 5704458261)) (lf 16711688375) (lf 140202833862875) (lf 3522841)) (node (node (lf 14966595743) (lf 131956831289446) (lf 14966595743) (lf 14966595743)) (lf 12953575585) (lf 132506789404841) (lf 3457353)) (node (lf 56628540203047) (lf 7315628109) (lf 132507192090799) (lf 3539325))) (node (node (node (lf 110512261243017) (lf 11543273516) (lf 110512261243017) (lf 110512261243017)) (lf 132503030849705) (lf 123709622395033) (lf 17114710238)) (node (node (lf 10256524826167014998022) (lf 138551351017536) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1116998272919339160) (lf 123710025212065) (lf 3227943)) (node (lf 6509830169) (lf 116561924391109) (lf 7449976939) (lf 3162463)) (node (lf 10920940892388331929636) (lf 1695943) (lf 132507192107241) (lf 12214919222))) (node (node (node (lf 1433735) (lf 109963242962996) (lf 1433735) (lf 1433735)) (lf 3691405347) (lf 53332555817045) (lf 3449251)) (node (node (lf 10268893333) (lf 136352864600136) (lf 10268893333) (lf 10268893333)) (lf 103916399665325) (lf 128658297356450) (lf 3391797)) (node (lf 2617548835) (lf 12101532530700077006856) (lf 13429788191944845393964) (lf 3359083)) (node (lf 129205167038635) (lf 132506252353737) (lf 1007667) (lf 15435874311))) (node (node (node (lf 14027071633) (lf 13893025846) (lf 14027071633) (lf 14027071633)) (lf 30239992635415) (lf 123709890978005) (lf 3293455)) (node (node (lf 6241345549) (lf 126458065109076) (lf 6241345549) (lf 6241345549)) (lf 140200551866551) (lf 1071984270166769830) (lf 3408193)) (node (lf 10773096719422698307588) (lf 8560262142083443769480) (lf 9298240007368016167116) (lf 3252619)) (node (lf 8707709976289488437388) (lf 121510599237829) (lf 16712007896) (lf 109961363914776))))) (node (node (node (node (node (lf 872488965) (lf 15302066200) (lf 872488965) (lf 872488965)) (lf 7449468967) (lf 120960574849172) (lf 8523833451)) (node (node (lf 5570207763) (lf 131953610063926) (lf 5570207763) (lf 5570207763)) (lf 11437512780695877238806) (lf 139103322218701) (lf 3490067)) (node (node (lf 1279072873855746060) (lf 15302656096) (lf 1279072873855746060) (lf 1279072873855746060)) (lf 7084410014100092207262) (lf 66527500755017) (lf 3547567)) (node (lf 125906229436579) (lf 1925325) (lf 69826572574827) (lf 3473785))) (node (node (node (lf 1368199) (lf 123156577386536) (lf 1368199) (lf 1368199)) (lf 62125695672361) (lf 15101272217) (lf 139104060407996)) (node (node (lf 5704425477) (lf 139650460008506) (lf 5704425477) (lf 5704425477)) (lf 12953493657) (lf 17114587295) (lf 3391773)) (node (node (lf 14966579351) (lf 138554572243056) (lf 14966579351) (lf 14966579351)) (lf 565315) (lf 132506789388457) (lf 3244363)) (node (lf 100617059360931) (lf 14832738501) (lf 140203773452463) (lf 3473791))) (node (node (node (lf 3020005381) (lf 123156845821996) (lf 3020005381) (lf 3020005381)) (lf 132503030833297) (lf 6376104027) (lf 3187075)) (node (node (lf 819742003801809030) (lf 1867843) (lf 819742003801809030) (lf 819742003801809030)) (lf 1414197357163462682) (lf 8302034753247350751392) (lf 3424553)) (node (lf 53328528744465) (lf 12027736546106338197510) (lf 1941739) (lf 3342687)) (node (lf 11879653541) (lf 62128917192781) (lf 132507057660081) (lf 1105987))) (node (node (node (lf 3288473609) (lf 15302295604) (lf 3288473609) (lf 3288473609)) (lf 1387137825643986964) (lf 8389369947) (lf 3547567)) (node (node (lf 1269787) (lf 1867855) (lf 1269787) (lf 1269787)) (lf 139101174472877) (lf 1062977070777794724) (lf 3359031)) (node (lf 1351843) (lf 119311039013063) (lf 139104127639725) (lf 3260783)) (node (lf 26941055131661) (lf 8855378520966094717072) (lf 8121147447) (lf 16644104312)))) (node (node (node (node (lf 2483134469) (lf 138548666662936) (lf 2483134469) (lf 2483134469)) (lf 16040452267) (lf 14899937478) (lf 8255135803)) (node (node (lf 1677893651) (lf 105565599039546) (lf 1677893651) (lf 1677893651)) (lf 104465886920854) (lf 1135028616763703500) (lf 3277079)) (node (node (lf 6375612447) (lf 138553498501216) (lf 6375612447) (lf 6375612447)) (lf 21475369008) (lf 66528037642281) (lf 3342661)) (node (lf 1026919682631049378) (lf 5436448837) (lf 69826438324327) (lf 3219847))) (node (node (node (lf 40133852209157) (lf 136350717116456) (lf 40133852209157) (lf 40133852209157)) (lf 62126769446953) (lf 123709622493385) (lf 14093884496544902529118)) (node (node (lf 12080840853) (lf 13893107776) (lf 12080840853) (lf 12080840853)) (lf 16711590041) (lf 1585320401457348688) (lf 3440927)) (node (node (lf 4362346527) (lf 139654889193596) (lf 4362346527) (lf 4362346527)) (lf 46734412161093) (lf 136905372803241) (lf 3178833)) (node (lf 22542605918217) (lf 14832738445) (lf 62129856946281) (lf 11274616839))) (node (node (node (lf 253969) (lf 136350985551916) (lf 253969) (lf 253969)) (lf 8855301943827497320616) (lf 6107586587) (lf 3260675)) (node (node (lf 18143619768329) (lf 16912449603) (lf 18143619768329) (lf 18143619768329)) (lf 104466222637210) (lf 1013430876934635680) (lf 3195179)) (node (lf 123708011454623) (lf 44535120453641) (lf 1941613) (lf 3490145)) (node (lf 32438613270563) (lf 62127843385361) (lf 1085498367919390896) (lf 1695879))) (node (node (node (lf 5436219409) (lf 138550545711156) (lf 5436219409) (lf 5436219409)) (lf 1387137825643986964) (lf 68725987057741) (lf 3195149)) (node (node (lf 10404369013426501148690) (lf 16107823216) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106115691405487) (lf 13208400242012188368966) (lf 3506487)) (node (lf 24741763391523) (lf 128106595147913) (lf 139104396091597) (lf 3408241)) (node (lf 59926672416781) (lf 51132995624981) (lf 2039929) (lf 92369177608216)))) (node (node (node (node (lf 78582687194285503361908741) (lf 100066832859176) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1450033) (lf 122060287819926) (lf 208915598884956)) (node (node (lf 46732801122323) (lf 13893058618) (lf 46732801122323) (lf 46732801122323)) (lf 16711606453) (lf 12913153249393756454942) (lf 3424537)) (node (node (lf 10551960966121102983190) (lf 16644866168) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 175926222913568) (lf 136904835916005) (lf 3375433)) (node (lf 56628003282983) (lf 6241755205) (lf 110620845065368920025317422) (lf 3441021))) (node (node (node (lf 79791760605864921497911300) (lf 100067101294636) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 91882494649641645491191824) (lf 119311307448473) (lf 1720444884563640414)) (node (node (lf 17044108140563) (lf 126456722931776) (lf 17044108140563) (lf 17044108140563)) (lf 16711491737) (lf 1585320401457250336) (lf 3424547)) (node (lf 53330676293663) (lf 125907840344261) (lf 9150634525732254580904) (lf 3424597)) (node (lf 57727649128485) (lf 778319) (lf 13577312605488510992432) (lf 12080021511))) (node (node (node (lf 1302673) (lf 102266661453876) (lf 1302673) (lf 1302673)) (lf 3557187619) (lf 14967070875) (lf 3326211)) (node (node (lf 1261025489527685128) (lf 15302459464) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 106115557187765) (lf 1925351) (lf 3178801)) (node (lf 1008911880453079192) (lf 57729796874249) (lf 68727060930605) (lf 3408231)) (node (lf 10994736874783114616866) (lf 132506252353741) (lf 974931) (lf 15033491552))) (node (node (node (lf 11879456905) (lf 12214362166) (lf 11879456905) (lf 11879456905)) (lf 12148056213) (lf 6241820749) (lf 3211535)) (node (node (lf 2214813709) (lf 16913129596) (lf 2214813709) (lf 2214813709)) (lf 140200686117039) (lf 13208400242012120989734) (lf 3522875)) (node (lf 24741763391493) (lf 7969930299079227113608) (lf 139104127590573) (lf 3539313)) (node (lf 6936768500368374268044) (lf 1531270608053633044) (lf 206716307161192) (lf 102264782405656)))) (node (node (node (node (lf 319495) (lf 109962437656616) (lf 319495) (lf 319495)) (lf 62125695688745) (lf 16711885013) (lf 16980476124)) (node (node (lf 29138736029701) (lf 126456320278586) (lf 29138736029701) (lf 29138736029701)) (lf 12282306713) (lf 17114603743) (lf 3244315)) (node (node (lf 10671579287) (lf 136354877866086) (lf 10671579287) (lf 10671579287)) (lf 12953559217) (lf 136904835915977) (lf 3490121)) (node (lf 88858040197222780681601030) (lf 7315496973) (lf 140203907735783) (lf 3359103))) (node (node (node (lf 756688309946753158) (lf 109962706092076) (lf 756688309946753158) (lf 756688309946753158)) (lf 132504104607919) (lf 136904298930329) (lf 17114710206)) (node (node (lf 10256632915856606773254) (lf 139650862661696) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1116998272785121432) (lf 123709890961617) (lf 3309863)) (node (lf 4362346513) (lf 125358017413317) (lf 7315742763) (lf 3211615)) (node (lf 10920940888539839889416) (lf 1827023) (lf 132507192107217) (lf 12482723847))) (node (node (node (lf 927837191354318982) (lf 12080242740) (lf 927837191354318982) (lf 927837191354318982)) (lf 3691405331) (lf 68725987057755) (lf 3457285)) (node (node (lf 10805780629) (lf 138551887888456) (lf 10805780629) (lf 10805780629)) (lf 139100906021045) (lf 15906709733) (lf 3424565)) (node (lf 2885984291) (lf 114912455614661) (lf 132507057873125) (lf 3506539)) (node (lf 129205167022243) (lf 123709085524113) (lf 679987) (lf 15436144742))) (node (node (node (lf 14027202705) (lf 116560447045686) (lf 14027202705) (lf 14027202705)) (lf 65424633159703) (lf 139103322218715) (lf 3326223)) (node (node (lf 6241394709) (lf 131955623329876) (lf 6241394709) (lf 6241394709)) (lf 140200551866543) (lf 1908841) (lf 3440961)) (node (lf 10773132750418740527108) (lf 8560262142083443753096) (lf 8855504637150434525356) (lf 3375481)) (node (lf 1433647) (lf 120960776315076) (lf 8523849851) (lf 10201194520))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a5a333c6670d392c9e1158a308cef19dc0294b25936e036258cc22316312c8e56a85f696431bfc3758ade963f147c2fe4a5794ae1b22330c6610d912c764c585f6946328c42fc46c78f0a1b1a58dc18d04f12c665188aa0962f02745834b1593b612e2589c25b03322b7c4f881c09623070c4bac31512ea1b1a587c3cb09711c9e3938382961b04ec18849b5936a1cd2585c0c308292c260a480d2960f04f45804b05865a0fea581c5290bf92c0601a80d895ff17944914afd81460fda57dc5e50a0e17da4b4c9690be92be64b485f88e5305dc0e14651870619443944af7816a295257ac19109e52bce0ca828295df00d42fc8aef01a92bc62fc80d315df1e24576c7510d352bae0698ae9861a2b9e4ba869695cb10b44fa4ae384aa26a2570c51107960d6a56fc5ed03320a0a56ec5e70bed2b6e00e801f050d27de2ee85d913ed2b660cc850b037d2b5e0a489df0c292b564a3826888131214218840895a7028c1384ad188aa03ca567c9490c292b3619d83fe9597178c2fa4ac98936103a563c49d0c792b1609583108f3f1e7c3d086da958708f402f4ac189b2001255fc2f514b92af62cf863c9577093411f805e95730bdc31f4ab78ac22ad62b7838a9567030c2094ab18692103a391c5e30be5191e323872307052abe0618a54955b1e3c3244aab8bfe1852554c7850f2d03c609080f082b317ac2c48505127d055e0ab805702b12a9e0918457095118de051826b0bbe0fda31ac6370baa18d2552c60b05892a8e2ec85dd0c652a8628985f8953f1e5c39bc7850e6d2a762f582849537076c1664a998bba185a54bc54f0c4d1aae39283828cc7198c3554a9585fe0c0402f4a93916a15a445c4a91893e190232dc65b0db90bc617782f0951f0bfc1664a8d8a5a17f2545c6ff0cbb19743c18a868cb7196c3c08a8695130f7421e84ce950f179c2fa4a8585ee0be402f4a3b94761b72541c7970c352a064d983f694ff076c0fc4a7d85ce188a53dc50114f320a453bc4d1105529d61748a73830a09e2353c7950d4d18a62b8862894e3153c2e64a6f8a0229b6519880694d7189c2bb880694d315a44aec61f09a62572533c3a9074e187a532c43b0bf9298e4268a618ad2187a52fc5770c3d29762cf863e94b715c430f4a5984e225b64b686dc94af19843c34a5586921052529c5e71471294623c8a4f8c0a185a526c5db0c2d292e36e8a498cb61e042fa4a478f8a25f445a4a4585ea18fa178c2f100bd290e104811b00bd290633086e08d5b199c35646d58ee61b5251fc7b512fa212251eca3d10cd284e5098a18947b1ee44be4a3b8cb61d2c25c4a39862a1a4637f865d0f0617d232ac6550d2128de25c865d0e9902ce1f680b2945b15dc5164a358ae21882519c4d1101128c64bb8314934719743c185f28e0b0c544d18704945f13444344a2d85ce1882369c7950da528ae3f1800494531f9c0024a13942617da513c45b080528963dc8004944328844144a2388b60ffa510c7b112f9287e2bb8620943b251437e4a1b8f6a001250cc46d07f51b3e3c786ce942f201c50ac7ad12f9284e4af8780932b26543534a11900e1fcc40782e9141f15dc3134a0d8a0217ca505c7d311c6017a504c7c50009281e3e08004940b22d40a9890694070b943114a01854e0aac40d49ff855e0aac41749fd920e246c4fdc49f0c7927e612485d093ef274c18749c18aca27024fac5170bf91a263c6868893e727343a449f192fe1b0a4f7c12301e527b61d3833e8dcf1b9c3d0869293d7014c1c1867713d31e3c39249e78a4617f24f2c5690c41278e248864093c3121420149df93220c5a4eec4b313b71c0c3a7c7510e9d276625989d78f261e543a549d5931e1dba4e9c631137b26f43cf46f18cce1bc24e8c46d028612ca4e7c143062527363d0879e8eb31d643c287a493971e143c149c98eaa13c208fc11f018d271e11189c582760c5a4e1c7a50dd71e1437549c18aea0e2a4dfc54f0c4126f63d086fa937715b412381fd00e6174a4dcc6670dc926de36e89b58f2a1a524d9c7390dc526c623c86168ef31de42f0466980a600dc33a878d0cd126be2f684f0935b116c30d467f8e2a196602986590cfd26ae23984b2935305d413449a7829e055402f49a58dca268e2fb86670f152686159881e933f0524188499d929e1e5a39cc6630e71266e12a826a933311f4241838a932f264418849958f2a1bf24c9c1490622185c4c8c6fd131f1e543c9498d87c6132a4c5c97f0efd26260a1897a930f03c422c49858f421d524c1c5ed04460664186828313031bec4bfc7a10dcd25f626a800492f717dc4bcc31112ef1e0c4bac7850dfd25ce0838105008e25c607580e912df000402986490f1e19da4b6c65b0dfa0c324b5c5d707e919c60838105009603ac338864d8002192e326864a92d31e0432d86dd04d5259e12a826892cb094c134496384a609aa4b0c6670e09257e3ca873492bb11fc243838a92b7015c02c830692b3023413c495780020e0c325877d0e4d2556242861e92a70b9431049518712123a4a7c65d0dbd195e00086590cad253630a894b8be625263c987950f01251e3c089458f2a1b724a1c053046a19d43c686d69283168c31f493f833213c249ec19d0b1613c249dc3c708e212e249cc8850a02221a49bc33907fd24d648989338a022452498c22b061d) (ReplayFast.packedGroup 6 0x185c087844707ce01ac32c87468f1f094c3b9826b0f1b2514374478580720f84040477d84ae0964326477b88aa0b4a3b9c25305091dc612982828ed3144c577476784b6260a3b0c7d700091d7e3f580048ebb1eb4002475b8f7a00123a8c7d300091d163ed80048e7b1fb4002472b8f62001238fc7cb00091c763e7838a8df31f3400243bd805200121a5c3bd06950d1e1da8346868b0ed41a2434786520d1a1a2c32906891b0637c86c08d471be435146738df219ca335c6f90cd50e0e3a2838280a71d1402940018e8a0002327c7690c9d1c6e3b487668d7b1df435e468d8efa1a32389c77d0e251aae3c786aa8c931e3c324470b8f1e1d82383c78f0e1519be3c7866e8ccb1e3433246f58f1a1cf208bc707022d005e38380168d9b1c1c36646838f0a1a0a35bc7850e3517863ca85e08d031e5434046b58f2a1bd233cc7510cf119d63a886748d671d4438f40718ee601c2329c7730ca51ac63b987708d5f1dcc3ad46878ee61c72342c7a10d09058e3d0816281171e8404545e18ef617822a1c75f0a851a163ae854287071cac1c141638d66058a341c6b702c51a0635a8162822f1ac408b467d8d5e045a045c685011519e6343808a80e31a0403846758d0601c2029c67d00a5199633a80528cbf19e402940178cca005a329c65f002d000632980008c9f193c0004b6397162eca59ac01d16692cee1dc8c02953b143459d4669803619a249ec5ed127916a62148a548b33096c54e41a3803e068a0cfc01f033d068600f81a087a70ecc1e94333864e0cca2cbc3b90b2d12661dc8598892f0edc24c43e7876e125a01bc01b006d0d1e0108346868b00841a240bf803a02fa05ec01d01790f061e08b628083008c020403f804600fa1ddc3bb07cd0f961dd83e4818f009406344a9878216a20d4c02703510efe1df84a88b570f042d54aa7877e2a9a08fc025023d30a643c850d110d309e24f84c88cf719ec0294c25817a2ab60008aad0d152f9623c8be48f0717d43c187850f2e308e23586169843096412b81790c99307e051899a93d30e0c4f4873e8c9319240004c1d833206fa60dc50f1229306605a8414982f18145674c0d88d63032392c3830e4a1e3c39f8496982b18143c986148def1c1c37b4c1384aa2be2521c2c70db61bce3d086f280f701ec5214c118bc60fbc5b94c0f8bfe178c606c7930c25302e2f28b8e8c8b1274320417d800205f4322878d0d710fbe12a896907de181412a85f50ef21dfa5e9c47917a5302628985f68cb7094c32d826a980f127c1ee842309893016123823b00bd2df62f38b7d0c0a094c2f385f512d21dfc1f787798f421de234fc46b16f9192e000864b0d3d300e1c185970e4a1e3c3b24c0196c22ffe4e6877e97fb124420747358bee1b963c587810e0e1e543728735165f2cbc1354a9f953e185a3aac7a10eaa13ba5fdc0c308211f0644b87c097f3166c31f4bef8bfe2fbc3914bf787460eb42e74a0d8bca28325fac32d17e715b42734bf18bee2fbe4a4861897db02d420c4beb868610525f4c025005210525f3c5830b952f960548b7497c7160c2dc4be18152266a27ac1990b1213d25efc5f3170229ea5eec5ff0c2d105e1a4841697b32f6444f4bdb90961344424467b8ed219ea5ecc4d111392f5e1298ade97ab15cc2e74bd381522daa5e8c0a908b62daa5e7c5e704a602a44b449c98f4227225e6c0a916b52f2e0ee82cc979309b436481bc978f1b241364bc581522f0e2f38bc18be61e2c38386e512c52efe22d8a838be61e0c3c28a82977b0cb404683f8977713444144bb991062ede2688884976b1f7c0024aa98bfe2aa25d9c5d10ba60eb42a2838a976324745d7c4d112292eb6280850d11b12eae268891a9753114c2074ba789a2201a57fc5e315fd2e9626888b497470e9c1d183749743077c1694b238bce094c5914b9f82ea20a25cec027005213f25cdc25313512e6624f840e972f2e5c289850710552e5e40f850911b12e563d885130f952e4e2138ab297230c0c182805e9567127c5594b8f96da22d25c6c7930c3525461c3895097170f041dd85d09713185c2ed83f2970f1e042fc4b858aae24525c1c02500092da626888828dbf0f2c2dd46dd96d226a436e86df0f2a1e143c087970bea175430b4b818a1e17ca5bfc4d112112df63c98a4e96f724245bcc4d1120d2dde2ec85d716b52dd6554826a96e717fc2f18b718f26185a5b7c025005210623e0c7c100bd2db626888b696d72da44b4826b0baa2aa636f8aa90c2d2da62ec879315312d9e05a8b658922104a5b1c4d109a616aa5b0c5ff0c652d7e3c6864500011c363be870c911b248c2f6888c96bb10942094b5b84d626ce4d983f496b325841884b578bea1e043ca873501522cbc4b44b558c0a2d4e23986168e5b1cb41c14b5193020c425a7c0a30d352d362a285d096970b7413c4b498a5a299234dc69b01b12d1e1298286967b2cf404d869b8d361d445a2c6e304d52d0e3f6897d12352d0620e84029493120422c479394921e4a59fc9790be92cf604d80d896770f2c2fc8a37946e1e0a59cc46b07e92cde2ed83f4966b02ec05c896e96671cd41ac87950e312cc61368b2f8bbe0fd2520c49108311b2652086c8965b186454fca9f07e9090e4ea85ba8473090c11c805e965704f425c4b298b06173a34bc6970f0a1d34587469d8f0a)) (q (ReplayFast.packedGroup 6 0x322e2cf83190c7d03de37086d50db61bcc0f881f303a203dc02482c70c1e1cb2644c25b0c16166416380eb017931ce0518c73133531ee0e782c4942331ec5084c87884a17f2642c2231907251437e830e99031bf41884a5b94b6228263fc7f118fb315437e8945135131ee13d830b04ca0ae263ccc7318ef026c1354c75814609aa639c9450dfa2c32638c425186131be28f8c6d885217f2635cadf18d32484633c4d11231319656f892113ea2462631c52312312bde2148af696cb1bec4e68b650c650f1e1e389ea98a70d0c208400180021b440eb4a1198a609ec5084c6189fe153c26784c9078617142dd849f12510fc60a483f098bf30b414243f1806a14441e58b0106ba0fc425c4c5b8696316626c83bc98af25fc56f4c5584460c3a629c27b08a11a5e09e846d0d2e2c5a626c5eb04b61664625c699050528461858c4d057a28446258c53013a04ec18886ff0d3a2c0421488de98a7027409d8b0d0dfe1a74580862305d210a442e4c4d8616312c15e8a11189a22946158856989b096c04e813b161a1bec37f897f0d3a2b7c5808c4c95ef2bdc069496b813a0364069802d0062314c23684b907f60ecc193869912d60a0a629c8c511ca244434c8c0298a32d9c2594c4d861617f415c8c2b1242147c46f4c4b90c6240c615c2e90c451a0601a8ae088a330ac2288681102a20c44178c4b1406206a625c7ef013a04ec58686fd0dfe1c0c4af869d0e9e03642148425103e209c23684b906aa0fea340c45118561a044278851106a1fc441b8c5118ad1a062288c2b0d022154444888b0fea317455ec09d044604ec18b86ff0d3a036401a842910f11a062288c2b0d02203c3fb87f3101a314c214825b04460c3c37d897f15be1bcc5d987030e9e27343fe8abd188b10944024abd90121fec2368143097212cc1e283cb0922202c6228abd1021311612d85eb0c162a94318849303a22cea340cc2b0d020d4c6224699832a312a1a9cc3f08520d4c390467d884a243a1a9c425189a31541a980350cf90d4e09e846d013a036434986950d321a744bf86f30d4e257c330874d020e0fec25984b9008a0c9c1db8a0310ba1edc1a94c55827a11b404e87c3115222b44558035160e1a4c34a86990d3a25fc37986a712be19843a6810707f612e4022835386a630f45d98972989b22cc50188648d03088c62888cd11e2228c04e813b0d020c3c37d86fd0dfe257c34e842301b2034c4868c4d08da25aa628c4290d011146615845118aa316462d8c5110aa222c62eca0310e9316e40a881b140620c262cc851106a315e501883a98ab203c3f98c5394061fe2628cc3b18923112627c1cd12dd3136018802d04b625fc37982831766312e0c98b3498932c0c45a82a910cd311e1728866987730ec622c8bb1256280c4364c4386620fea61dcc3b187f223c4528a0310ad30ee00b8721917a1c5e154886e8cfb280c42e4017813a17f427f8c3b006a19f409e812d027230fc26783c3002e035434c86b10c3e153c2e28717076b089c2dd4017878613fc00b83b48e2f22e4154886a876b00d43618717187a0d6c1ae8329076a0cc4161cb35032a08640e04017803a00d412d809d12fe1bcc5d98adf18720d6c39087190d9a257c61e82c3008e0cc40bb80168587007462182a910b6217c1614c43803a22a445682c28cfb30ec01a85fd09fe027406c86930d2a1a6434e897f0de61a9c4af86610e9a19f461f846d097212cc1fd8105079a0f2c0898327066203ac0768c3d1882166424b87410c9a1f6429187e09883027423683fb064e12e41d9801d058530f60c9816f037d19f604e803501b21a6434986f312fe1a7427f84cf09920f0c2488c410d0e0d6c0108c3d01d219f2620c035003a02ec61ec25b17662b7c61e4c3f90ca0aa44594c3d8d0e0d6c61c8225008a01c261dc8ab0552217261cc3b50cfe0d1a228cc2b08a220dc44488170fea088c61ac13b062e1bfc34e809d01b200d443c8b0311051a0e305863288a31144341882f160620a2341c6830fe21fdc406822304b60c3c37d897f15be2c7c4044683813a04ec341883904b62c3437d86ff12fe1a7456f80d315ee212a341c13b013a088c18b86ff0d3a034c05a868311461d9c52a891e8d07027409d8223062e1bfc34e80d301b200b400d86fd12be1a0c61c825d186930e644880b9013a0d345af8709186a177c61bc3f507ee11dc1994c358276260c58f889e8d0704ec04e8223062e1bfc34e80d9006200b406986fb0de625fc12d8767176630d40c9816f039e1a0a61ac5fd0a3e23ac4648b349867027423684b907f60ecc1938b3488a330cc409881910421ebc40e881f0fde2c3404e813b0df61bf437f86f312be1a7406980d9005e00cc161815b0e550b0e05c809d04b6195c59a81cd05860b1422885db0c1a0fd423b872c98671a04619880c8d03027409d83110df61bf437f897f0de61a7406980d9005a00d401888c111a220fc4498bb304b62cd40c9816f039e1a02619c7f10fee088c12d830f0df625fc56f8c2f101130c628c85fc985f27d44034c2b9132218c4808c2b10fd30b605a85a898572114412880304b61d4415488b10276260c26c88fc980717ac1414bb384b606540e682830baa0b125c5c8c511ca1f544b74aef844215444f547a187c6174a3cac5ff0efe1e2c3c089cd12c2263c5b08311061e) (ReplayFast.packedGroup 6 0x227264cc175109131ae635822314be298a635c0a318d6052455e8897114229a444d4c95803a006c06a4c91992a324444e4c97884a241a64ac22f014604ec6354c938d92070a648c22f157b028c55e4c6b991e297c6354c8f92da266a646c99b19170524644ca1d06210316062841498a331440694c7f8df6273431a4c6b907231960ba8a58957b320c4cd43f1802e0fc455e8c61989621aa62fc3d30c8e1cba625ca6110cd2af655e8c4a98bb148c45a4abd8ca60a5c55e4c498446212255ec62305d220dc1118abc87e3005c1f88c4918ba0a7442c4c5d87e2312e14b8c4998ba21521f8c3f110e60a5c42b4c2b845e27121f8c65307e230aa620c5750aca218261fc22f061d2186430838a986b02d406a4af78a8a12a21f8c22f052e0c3c38086b1186a187c1f88af710c90fc61f8885d112a219a61ac22f142221a4637885d1766219421289f510cd30ae11788550c460ba441b8abd957a30d243ec87d07152ece117814917652f6e4af8a7c97670fc418a40c5818a0efc20747758e9e1dd253ec09d08da0fd235bc60b03c50fc6381874f0dfe1adc34e83f08ca71fdc3fa865314fa0a743fc4b15939a078a570c80b14c2201a53ec80704aa187c2bb8c7e9423182c451c30f137a078a390c1e314d9194e3fa85c5852e1fca26fc80709be187a189cb150625078e2f485890c61005e5088017120622f440788a512561c842e2892f03c620fc48741fb89a224820f1c80f120622942558653124e228c0b6817510a22464122856d0a46172c2e984e70bfa166c2d184d507420dc40f183e500e607ea451c0a304b609b437086611146237c453c52d18d9228e01a8ad918d1194e407890304b6194a44fc0a304da1b84330803515b2227a329c65318d5227e051826d0dc61b8457686b30cc225ac01a8511160206fc5708135032a30e2329c0a30dd21bb437789450cc22bb4136817102f224644b588f5119e13444908653006a237c44ac4291605194e282819901aa070410f8b348b8b096c31585eb0ca6243c2e2892718d6182c37486eb128a1e94571863110a2160c12289190ada224e29185ca8ca7182c2f5825b084a132424886330f521bc463245c5925e23d446787e90b8a096c63545c584b6182c4bf85c4802f284400b888f114622643fb8c3f14fa20e40ba8253014609b437086d50dc62bb436d897f112a224432988a70c3e153c61d883f113604f42368b4f01a62ddc0168c4a8ca72b7c44f8a7d1072225444885eb050a0a0c62f81950326224c01a8b0102722cd40238652802f284400b8bb3117518a617386289767096c53e884f140621b457186db12fe2b7c5c5c91f15b7134448b4973941e245a4b8c493092a27aa4b5c031028e0362429c0350a22070a38dc4d1123d1716236813d185e17ac34987330e9225ac49d84b309721bac24987a50c62161c24a83d113d5099e53a8a2881ef036406980311669005e50880f704ce005a0b1c1cf02c516a62b4890681170fac05c808a84cf096c61585a90c46187c173854f0b8a1f4446188e1120a21140ba809b15b6099c37486db15be1bcc47e8bb30e36089c64588fe8e37096c04d82670dc21b5436d86f303e607c40228047039e2cd43b985d512e20b1a2e2c61f0a9e188c173825b014631d436d86e30dc225fc3798aed0daa2b7c38d81751766214c4b985c517b617543c7877103262e2c61dc225008a07ca5c5c0bb017230ec023842517152f6e35886d5058e0b1407480eb039e2f6c11281e71877109461d46538662194a61dcb8b005a194c198842911a9171630f85fd1876133c2e28c27125130ee4858c3112112f6e2a781f3008a011c61d497398ea1b8c3a78739014604f42368b4f09660fd400d83b7065625ca429c25b18ea1b6c4bf86f3176605d437086b10daa028c2a7822703e607c40e78853008a011c61d82c70baa1e3c05c80bb17b530ee07480eb17b72e2c57bc42518c217f2429c25b18ea1b8436a8175044e07c40e781f30dc61d3c39c8aed0db61bcc0518045008e04f462080d28e37214c38d8847107f1094613471b95be212c58b813d15ee20fa2d4c25b0bd6182c38d8a7d108a05d456d86e90d2a1e8c56f85990c6623f405a84910b52234c04d8b0711f210942644adb928a026c133471b8c1617ac12d8a7d18ea1b6c371897f0de6273457687390e9e2b7c319863115b62f6c2f58771032a166405d825b15be182c3158aa5058e07442cb871b089a1d0c4b583e69087210c55a884c95b7182c2f5825b18ea1b6c4e68633076e25fc3b881930b3202ec3188adb0dc21b5433086e30e9e1ce457686f3185e161c55282c7089a30ec1f3873f0e861b3c33d81d7044a00c40228175038616bc0f94c3b84b618ac4b5c4ab027a25aa615c26504f60ae21a9c3eb07e9005e6158c3b1406218c41a83531892005a61dcc2b116220ec1a98c49187530ae6158a7d10b130be2f581950b1a0a0c4e1863081ef1fe450187f314fa1fc412d880313521b6c379897f0ffe1eac3fd8adf1766202405480f712e611b461749738dc6198c36d86f3020a041c07480ed008a012432c89730e5a073c30682c481ef29f43f8817504b626a436d897f15be202431180f7185f20142128c2e81ef1b6c4bf825b15be20243798a7d0fe22ecc3ff87ab0ff60504098867b0cb21a3c64488110c3e153c07b82271016))) (q (q (ReplayFast.packedGroup 6 0x328244bc8f70715014600b80511132225c2878c6a912f200c31185f90f1625844dc889710c6228612a8c76912f0b9417488b1138e2112447c4910c65215e09d8b269073134447e40fd91c60e2a028c01700a203f43fb445198aa1fc207ec62301fa143c57040fd8bf21e2c4b089b9100e187c2bb87f115c61fcc1728c550ff1014600b805101fa2284530889c81fb225c28785f90f1626e431180fd10ae3374569888f02ea32ec44e8839113633644ae40fd8a1e0b94174888f107628c2028c05108a203f2549ca2f10cd06e638581b894c708940e144518bc617d43c589b908a2307c63044518c460b94228861e925300c409c80d888a3178c22885f491df15c42bd81f28e1715a42ba81f391de0e2a0dcc91511d22ad207ec09d00a207cc284851301fa187c0dc8255183e25a437185d70e7229f438585691252236c48588718846309a385c9151236244c2cf89fc8da715c438541f380a203f430f85f90f1626e460f81b990d615a443340fd8c46187c17282e910e22a4c30f8bdb0a9e04ec531831714721bec37e86ff0bb217542eb86f30da6257c34e83f501b206e40f980fd058d2f6e42685691091298e1118a63109122fe37e85d717b521c630f862305ca17e4228c78b12c22c34549405190e202742f1850f0bf21dfc4e6860b195230cc3c0895f0f16199c0288c95195a19643a38cbd0bc6143c2fc878b0cce1dfc4e68cad0c161e044af8c3319520144626813d08a121c628785f90f0e1ac43c589b912c222fc3118c1f187621c430f8c1f10ca153c66f885905ce20d411385bb0786338c2654c3b8a1e17e43c589b90f121d3c356861f183e219c09e8c3b1881338e24f886499bf153c1178c1f0b7621941e184cb093a315441a857b0ace218245fc50f0bf21e1c35886230c3e0b94174854f107616ec2db83c30b06337c65f88bf1166338624f84ca99bf0b942fc87890e9e28c445f813d08da12cc248863c9077089c117883a946304ec5184cdd85ce2b4c0ba883899b71df43934a97952e16da66cc5771139335e018814501b1335612a82c699a7050c1884cd18bc6333e2878ccd845e332e2f98cc98f1625841874cc7837a00240e04cc5806a06fa22ec45d0965330e2fa878b12c2267a660c01d0036035a1c8c391071e0fea65fc50f0bf21e2c386c961187d06ee06c81bb062d1c2e2bb89148abb2bb4381831088d31c3419943978cca19ec397874307a6125c25b4263843e1e1c358878b0d9a00d41e581c1040e16e20d1c3f5072e0fda036c67b0e860f9a028c5e30bea1e2c333803101b201b4035896b00a21e044af8c4d0efe27346568c950f0e1ac4366850f0b7607042dc81c30a7a16240ae84690bbe096c13183f70346005432486ba88d3057462689cd0c1611a465f870b0c9200540bb83fb073a157265fc73f0c1632f63198cb199620f9a626c32b064e0fda228c0d9005a2c0464a897f189a114265dc1491973143c1178a30996f04cc1884cb5843a0c3a656c60b021e32b40694cb3845a051418a4cb187d2111c1fa4675828e19d2657c3eb155b2ab405f4cad8c1604543194c378cca19dc384864907d630da087c10f0c6532a61dc83b70c5d1c1e19587788ceb00c411883d10ce9114606980d912d600b433b867b0e0e1a3c22880be994b12543194c338c1629a62c6863088d30fac3bc445187d60fd41fb84690665005e00b8831105e29a46198623194a09941748450994b0c2c15c482390460e2a619c819104a29a440b825b0fde206c50188151866028c419826b0dc62bb439c874f107e209c09e846d169e034c25c83fb096602d41aa8491082610a440f4c338c1617ac412825b0fde2054051826b0f1e1b6c05a897f0de627341418aa50c6618c410381610922329420980a304d61b8c3a78739084a10a434d8827103e00bc0198c32994b04f465284c9104d329609e8ca486f70dec1ba8079007d29a640c8a69052e2052534c8250fde0a7440d8ca914d220b2646c523105129a64118c8d104e29a44144c8d8fde32344124cab933e209a654c0a3053a206c4cd89450dfa20a430f85771262204a646c0a31919329e37e899e994b10944134017802e3282651c9bd0621328648c84d50ebd1d263a484b2993f10ec5814017802e323a64dc3e908ba0fd2649c61f192315a448b4c8f816e245a61dc09d08da041425980e70922116205bc4d51451005e00b80b710fe0a5c61d829d116130ee44c8803187631ae47f8a6111f5312650e82689877218c1178a5b813604ec647465391fa0fc626888fa83a3148c47d40b7802e194c1f88a5b03a202da52fc29d110d02de52f8c48809305d456986e10daa1b8c61d81f303e2012402380b694bf297c14e8a61110d297e53088b883a3194c52d8a5f03a2312645a8679853a220a0e8cc6b044e05d456986e10cc2214c62440b7814609540e781cd03a21c9c396864d0cb20fac07580b70cf1312644a8c4898d720ec14e8836989322ac14e8878915f22bc1c54a5f94be188c17388b494b7028c6488a5b18d6324c62480a3192632646418ad2992713fc29185291142213446d899b044605d401a8c9298d731ac64d861e993b32244cd4c9b8ae22452635c0a30a4614a445088db04aa00d455ec13b0d35296e6358abd0446212409d8a5b0146266c3718aed1602187c2fe85710852236a55ecc6b157a) (ReplayFast.packedGroup 6 0x9c4134809f0ef92a3621a8a8c9abf19dc32f86490efa024413542438486186a6aec5570c35356e23589b3814626cc3ce879713721cdc59749b381462a6430b8c750bb626ca6acc67702f205c412c86488b1714142c585b89aab15446aa4d5784422bbc4f58d558c0218526a9c5ff0b1218ba6a8c58d0b0e27aa610c271184209aa4ecc9d90c2d353e1888ae701ad275e4eb86169a9b04f44d54d4b939a18ba6a4c61313ae12ba6a3c38508a632ea6a2c5dd0c2534fe20a8d3f081d350e2bd86269a8334944cf4d3f824e031a25bc9db096d34f6214834a9a7702b42014d398902100a1e3c3d1078d34de2b88d3585d21882699c2230619082e2e985c9041616aa698c09b160d34be2e985c904160f02696c5df0bae1ae2695c63d092212dc4ed83149a530f2c28885b89a4f050c05483171a4b28741354d238902188a690c435163d347e1d686229a3b116c31149b784e226dc5834d1b98ae1b6a68cc41f0bf9345e14386e701a934560cc8bc89a2710c42fe4d11943a31d2687c21309513436051878e90a71b244294d0b815209c2684c5670715341e09d83f5136a034a682c22f16420c3a2ddc46d0796050c2dd493d927a2cd2681c13d01a5340656f898106291dd624286228b7712e43ba85ba99ff08bc42949ed93da100a67eca67067d33e64c284f299e704dc1884b7d84a62df2678c149169d2a06358870084db107c2074009813e002406c8695128a257c136801515f90026004800b15012b0e1258ac28e2f17f428c852d06951a5e34b88310a562462277c42517310d3e37d86ff0e02261434e86b109de03641a785b88c6f25144af86368d97238c34e86ff18551a5e34b87eb1232145c29488df06961b2c5768035013a035405a842508291b2e48c85171242318c49387030dde1b2c61588bd053a2f5c44546cb8d96246429488df006a145c4908c63124e13fc4378717117a08bc0e08199052e222a540ca8104d919fe27884ef032e19fa34bc69712313146576874f18a11a5e48785230a5214ac49388df0d2e20c233fc67f068933b608c80c699b30f741bf4cbb867e0ffa04cc02d0132036265bc5dd0c61310612e825f0c912f5612383db17a9305e0568b4a98230ce42024bd985fa2fe24efc9df0c352df60518b390e7626e463a49d5955627542db474d8d3a1d32599c9a902ea1b843308ad8933b18544ce8268946300d428585ed03322b6461e8287038205dc1128b34932706345f9498d87ba10ec26749598d461cb2471c09d02762c0242dc32906560c9c42d8b3315f91d8e074812d0209178642e851f10d103ee2358992802f03ec2848bd901f6142432980fb0a1229b400b80fb0ec61782400c47916e51d8e28483ee8bc314242878bb10bc21d8c67c85f48fa7179c5b847638bce178c47487db1226241c48d898d11051786302846b0c2e1e5c39b89cb0ab717d4224c5d714f90fbe268839789aa2ed207dccef002e181407d83970f5a200c3fd87ab0ffe20043f982550bf21e2c3c089b9131e266c1348a4f0c2a025c055817108d6118c23a83ef0c9a20146088b7d0bca1c9c40887f5101215444c6880a872f03ec00b860519e61f4446188e110c609542fc877f0f0233b4379898f0892185207dc0fb142d06c608681150965042e085831081f7005c67981b1072e17e43c0898f0c0a185c148887f04b6156c2fc877f0de6181407d82c68ab7305c47f85f90f02263c3c586670efe1bcc4bf855b11f21f4c302829110fe185c12d839d089224a45798b5f11c2230c3e8846713d5156e2fc8781131e2d52224c6050a7e0b121cbcc170aae23ec422818d05c62564148887f0bf21e044c786050c2e15542a885f90f16199c366877f12fe1e0447088c30fa224a42f38b5f04b6181465d84490bc106c667980171162310445885f90c0a1e044c786150c2e06c41118a30836323ec45885f90f16258465b87d111c232cc65a80530ec60e7432f877f139a1bcc461855b070214f429f8cd90362026404780fb19e219320d8c8ff0bf21e2c4b08cb3196e32d43c4874f0cce1dfc4c2839711f21f4c09d8a3101b206c42788838872f23843e8814901b200d41cb47d38fa6238c2f185e70bca241443f898d11f91d6e44184d50eb51be637c88e699f7081c10281bc99f31e044c78a508217042c1634cf7840a2cea579c25b15e52d7e12d80bb050905fe5af817e99e717e43c0898f002e1814679861699eb166c31e4cf388f2005a37cc4d50df126362cf898c99e309841644a6994d227aa677c89d09aa281a676c2550c0a1dfc3c587810de626e44c7899b04d2293c30a8091013e05c41ce864d0e4e112c1634ceb8bca20e2674c1710c91339e29e86308db3096c56f42378db208da672c55b07061d8a66eccdd120d305e60b85f88b27164c3184ce389aa1cf266fc4d51455337626a876099b3178c3184cbb84b632ec4f5821f032a070265ec4d115fd32ee018802d0d7132b623a8c958aaa184a63bc32b064e0fca620c22f1461005e00b8051103231044188a7b105a29844144c6b92f22b2a630c22b1025310641287ef106217e43c5896113722c3440d8a03183e205261dc5870c612c9e570864d0e5300b43944ae182de064c0de46b985061a64142417f8d7205fa55ac713138f0d14279498d893e26345c8864291ef31544bb8aca9133052418a405180a2)) (q (ReplayFast.packedGroup 6 0xe2e3e7838a80f71f3c03d4b918f9e2e4254ac7cf15292a163e78a84980b1f3c6024abb8f9e2aea4aec7cf12b9269e3e789a685e31f3c178405f8f9e017a732cc8b1755398e110830e9cc321d42f688b69c87028c5844c8b9916390a67eccfd07fd397e4b68c749cb7175c6f84b4598a22d12645cc8b1cb317ac2f48bb8991717a46458e5b1cb1397629085171051396e64582a117753966150882a95532aa41344e57853a22d2726c4851c9a0ffa72ac41d126d358e4c78d629917322c2f48b8f1c8617ac2f48e550bd6390c14e8b689cab0a74442497388b625ca729c13b167939462918c869c9f253c37f8c3e9c8f0d2401f4c8b991617a47218e471212321c48985231a4a2472723cc8b1c8e10945bc4e4d94ce36ba725c5e90e3519f633e892a9c93318c4934e47986227d469289149bb317646ec81c29a4b176404d8d25185539165ee845b1be5390e2f485e31715214636988510ada249a645cc8b0292176404d869b04d606d44b64c498bb2312418b4c8b8bb2322c1344e418d1a02fa5c1c4d9083a2e0c52a497992f217e2716ce2d062938fe1298e3d814635024dfc9bf0b6d38ee08f841892df05744b74e398aaa11ec30d4df59bea09c271bcde10efa025c1354e3588b62f720fac1f504f138ce1e5831282d305a40d44e319ad602446f04e2f85c2287a716ca810b7123a62c78ce48f9f1f3c4be88e89c571e2c2fa4e2982ea09c2713c41b081d38960c68b4a9c4706641404e2188e62dca70fc19b0c91300e12d8c029c3b0b6c3104e1b84a6300a70cc30f13222aaa143c25f01720a1a58ec25b163a300a567cacf019d385e1298d4093bf11ac4ef4e159c2a248e4918723123d385606785891259384e47d80a3100d384647f886b1016356c4854ddb943a258a4c0cc3f13022f5a144c19904a637646ed4281851217641404e0f97a222c24e9c5ff13a630fa706c0b515e1382e4bf89cd1aa238265b386329c0f35cc4434e0590d608bc40a4e03904e08bc4854d098af63422700c86711ce231c44189131ae622d26ffc8291226141448a4dfd922a144446b4dfb813604ec52c4d1f9a3e18826fcc5d50c2937de4a2898f153209aa6fac0a50ef926de04d89b69be710d449b4df181460fd2049c09306a537be29184e70ba617f41d0837107c937b62e883a50b9537ae0bd877c9bd3051c01880d69a0f107c6be8a8d1a0d379e4af898f0c2537964af8b309bc719ec34780be9bc305e40b8864c957313f426c8a45157206a26efc56b0abe225a373c6e70509360e5d989269aaf2a8c56f497592ea0702631cc630bf935462f587729a0f30c41a54ca98902187a534c5eb14d1254602c895091df02746834251865623ba045c0930115093e127805904a131361198d56869f140c1a74c37989a30da534cca914d125460148950913f094c44f4b3384a62cca03ac01b00e934b61dc8d50878f0ecc1e34caf803e360a61cc32b1a592f6e2f6893e84c714441314971876e25c2477c01d195d01460d580508b17087c2c5403f8a5a00fa38bc0290e2d058e13081628117097c0454021804230e2421c8430ace23ba385c5650e151b4e3698bda91e723cc1c54d3d805234f21a5c0290695377621e8cd89bb7141411781bc80eb00c401680749a0f11e46834dd98d9209a26a3c5670c412d465a88770976b0b7c311495189520d2c1ef895109890db620c836d0825060e0c18bb4818b09b46a380c49baf0f340a584b89bab0f341ae4dd385fa18fa6e8c6410c7a084c254838707121514245861e9b9f102c31e4b8992be263c5c44dcd931e26b24f6c9ed0809372e2a584a89b93155c5554dc78bd216543184dc58302286a6e1c2df059d37061d483409b7f0bdc4a04ca58bd6329433b4dbd84561fc26ddc149160136e604f802f01b1074e39381d30cbd278620d89e09b6f02a404d880293b311cc4ec4db58bfe2d4a6a2c945131e35141344db394c236c622d8b5a9b5f106c2428cba938323cc4e04ab791e62ada6d6c71d000906be0d782868c272cdc3094dab95aa17e26d4c3cb095d369e061842108293696239809b16d535c62338d7094af06f452b85f692931c8c4a48aaa9b472a641344ab98b4e2ae26d0c34908562c2a5abc46d16ad367e1a48b989b3b1af432f4d9b8ae225526ccc205040613c26cbc09504d536562cf89fa9b2710742074d918ac218826c7c59f0c7a04a431f40cf8bca14242f940cd819a033c644cc8904d5363637d83109b17107c2014d898c02154c30a4d87884a13bc2fe85210a660d2a526c98f12be11ac5268b389b0b2d844de899e95df08cc2aa8aee9b0706540c9896e835f06bc06a4d6384d6358c30b4beb92fe261414384f3016a2faa6c0c519042135fe0f187598eb2056203bc14908d612ca03acc410ced00fe21d83dd06fa00fc03a8077131a13342298b628423167c52e84fd09b208440d449f38c6627cc2594d7d883e34fa6bdc453077d27c60e089f1051135e623189ea9aef1bfc18740d1811a03426bac38f13d535ce0cc85eb0bfe094c3b88d051ad21ba43ce87a9128a185430b863116c226a41ce858f088e33926b4c25312c226e43788d69061d35c630186169adf11bc6b6c5550c3535ae30b8615073a117c3934d69850606b41344d679a0a162411789f68487089c1214d65813604ec592cb2504e1358e0468a269ac3) (ReplayFast.packedGroup 6 0x167c52288829b5b143c2fc878b0cce026c58388d69a4b179448982bf083a38f452a8c1b016a04f46924cf19cb617945bf8cf10bca13446d688d89cef1224733c5750c3d33c6064826519e139764b58b01026a008272dc1a9122e06a405b4e3d8692167c28d8ab89563108c5584db38bae17646d94e27815e27826cfc4231b3d292624f8e26948715a44ae49c18baa176424289550c4627042bb8645093a292442780e7059626a45218cee9c6313645f48004857f06a40648265057d2dd6202845b011a2dd2708c82f1052179453b4ad595aa2a826f8c1a9122d3766289850f11b536ee0d48ada9a7b244c5a2c149083a176419c8e55080a116c0468b449a4b026c5784cf1883a32ae19c8e76992f395463cc4890902134c4794c3598f220aa613cb910c8218fc25385a300bd2ce61a5840e8e33159c41143fd87fa1bf461f427f9916246a0d4c1a90542309c0d482a104fe175c05185d918ea1b8c39c8719167230d238cc1a90542309c38c4c838bda236238cc1a905421c6461acc871ccd1c660d482a10e32309e29585211cad1c660d482a11a120acc2ec827f0bae028c5ad845b0bfa1c6469e8c490c3e39842ec8c750dc62bb472180b51cae15942ba838b14bf129420c471983520acc5d285d91c7a09fa276c53318d909fe38c81a905420fc44a841a989da06a464b827e89db13b4224c5d918ea1b8c39c844889db33c40d4c0c904ca13b415c827f0bf61c6468485d70bb213444a880a316b6321c22d81a9189211ac41fc9090bda22020d4c1a9094a30d20d4c623063219020b2c165035113b6276882909da0a7445a84ed04fe10944838cf10bb231d43718aed014636ec41dc42911ad13b613f85fb0e32175c2ec84ed104a31d464386e3104e1ce453e44ed89a20a7413f85fb0e32175c2ec883b09da22c452f80a318ea2d6c64386e308b622cc39c8a61167222f2276c5fb0e32175c2ec8c83014631d45ad86e30e722bf4196883f08d610a421280c904ca384448488d50a1600d461388470ada2fcc0b68dd909da085c1e185d2907f17646418c750dc62bb42eb80a30bf617bc6438c6d107e36ec33e8db31215320e2fd871918da3a1446944ed8a16176413486e30dc21acc330835b09da06fa613c1750446376241dc4d1053a09fc2fd87190bae176441d8c271162028c5ad8c8708d622ca613c27f053a134441d86110b5a1c642128e30907717ec38c85d70bb2349445888bd116e028c63a8b5b190e31b428286e30dc2116c4598e7d0d66198430f8681006a15dc276883b03812df621288f8907f175c2ec88df1b66236a13fc5fd107e09fc40b85ed1cba20aa13fc0c904ca20fc15c8c831cae20fc06482650572320c2fe84ff0e3234242eb85d90a3e09fc44188fb014631d45be86e3120e235c57687391602396c095845b184d09fe2eb85d911ae00d447d80a318ea1b8c3708b5b1232220c576866108b60354311827f05ce39a40df4c8386161c642ec8b0313ea0d2c73e803512a2028c63a86e315da306406a4c49924217b44454c358c3e15942ba838a92a321fc2f688fc907f0a7441f881b116a176438c829d116231d43718aed014609ec6848b0313ea0d2c73e8b99160204f473c483f8e32342441f882512a220a256bc5d91c7925462ec8c75129e1bfc58189f506962e64655483f8bfa1c6468480c904ca39fc41f8c3515ae23ec6ad895106962e6448349518c2214b47088b990052127c548863d12a22e4256bc611019217542ec85ad045e2b5c29a89071c2609ac4a786ff0f2e0c5c30b812b08b621c261ac0c904ca17642918b030696312470888ff11b6028c63a849f006a1b8c2088aed18693126581834b0c2217641178ad71892320c63a4c49973223e241fc5fd1a12175c2ec883f189233c463a86e30e7224546318df10c3e16f42b0863d094a06e2678c71911f5312641f871911f617646244ad78b5a12ac56b483f8bfa1c6468485d70bb2148c5818e8111fe236c0518b5b006a1a6c22d8cf1025620fc4854e819d023a1601a8e838bb2394a740cb030bb21c6462488d29cff1c6406485d90a2e146448a822f1c26320c1354df188b637c238cc0c91cde107c38c4c798bda205a52fc91d117217b452f47198e3239fc63c8e57922617b44414c798e3239fc63c8e569cff2c0c1a58415004a25f273ec8ab11b20a742f688788e3317f428b8519122a17f428f851718f234240648e7d1cba0ff445a88d70e320a7469f834309f61a044fd89069cfb17f428f85170bb239f44188cfd090a116c413809b027a2d1273ec5fd0a3e145c46b8dad123239ee72689069cf322cc14e88809b5b04f401a85d91679358e2e883c3096d0ff62ea85d9128a358a0b3c3fd09ce059c2698dac9cef02bc2024e75890233f25aec28d16b912de0a484b7062139ce44385ed123939c652e859f051613f2737c2a11cd931e62ec8c789cdb107c2fe8e6b8a4214cc1a58d3e9cd32e7c64c881289cb116c25a44018802139430f4e67910217b45bd4e5f8e8e125a56bcad71cbd38c671888271cbf20c46ad88249c63176456b88f9121631267278c7495af032413285d50bb2052472f8e111ab608bc47087d111862b5c44c8c490aa21bf44a2898f1c6209aa72fc927120608bc72f4b538baa2d4a684cc8b16851f3e3e78d0893331f3c4cc4ac38f9e2b0a11cc7cf0471)))) (q (q (q (ReplayFast.packedGroup 6 0x2b947308c350696100462483fd1ce6279c72b43fd885a12d44a8842d07f925464a88b4516e9100621685fd080239cc2918e56880310b42fe8bf5069630d42d68535080212d65cc883e880308bc21685fd0bb20f2c727826b011a10046938950880310b4200826d08b612440a1831713b612d25facc8310f12b961318ae4974f397c25a4b9d85c21882572c4fb15ca1a022c5c2630b16225472b4b758baa308a2c5c4d10d0113ee00b87f50bda29b2131c01704c6203414f8263117613ec2c5892b002e20342ea85d9122e2dd45f2890096ef08b41874b758842369c5ba834a8b1720bc2c589169563136c479458b802e203455889010b1605d442785770c3e116c0548b768b17162c4928ad7815236ca558cda7192e0d2a2c5c5d91c9e09a203fc5c900fe172a27dcadb04c70a840c18263054613ec2c581c88f33109438b8b988b17109464f834b173113ee21289f515ad112e212849f190e18f427d8b9884c7060c00b844b04c60a8c3fc426395ae0a8c5d380170bae17542ec87ef100a203c131880b0a4617f420f880308d6185c3ce879713721cdc13489a907e605b45fa87f084c7005c40487ab0ff61ffc2ea8b9d083e10a440187fd08d60f2c1318617026e052c3ce879913721ac4558858a973b005c40487ab0ff61ffc2ea85d9173a0d2c3fe83cb1c9e09ac0468c0b100611ac558861704c61e6409b814b0d62162e2c58676981709b420284a500f12e7600b85d516ea2e744014b758baa176449b833916e92e9e00b82a3100e0a8c00b87ef100a2e9c20f8803175a202c6db8db2975b17641178d26974f005c2ec85fd0a46202c727826b135202343f885771b6e32a403c8404973b11ac30b8b458e1a1e7256bc2a303912ac62ec826b04d2004c04b8ce8807300e402f444b802e112a0c1c1831562223644685e90bd62212558cbab0bd62da251dc8110bd61fd24ebc53d19ed24d60a18c9c8307060c48b8e4b125914fe1a58b0a88970a8c5d34361802e2e9a0e4c017100d06a604b8de08307005c1518811009317a4536401786c2396c2f2891306c2396c2f28049191606a40e4849f002e032413285d70bb2112c490853f11fa028c63a8af90dc6253c27f87390f2e2bf46fc832d0a9e060c273453f8836103c655834a88970d8472d85e50bce22140248c8b0352072424f80c904ca389c31e8a9111fa0c0c0518b771b66116c25485650c3d112632288f2881b179c5b443978266357a1b0ce651b760d8402485d9093e2ac4206859f09a2269c1cb440d93f601221cbc0c91c262be21b0c049083638c21abc9a70bf1072657f892c8093005c0e485e50bce01241ab829911090d5e0e480490bce0d5a024c1c90bca2dec0e485e500920d8447e8ad7116d0d861b08ad717490d8602483f0839301240d4890d08922402024c39706c2179402485e7039222121cbc1a900920d8400b891f0bda0a6444443619b76179c024835783922da2125c4a50715072614c80168093396c2f28b8f1cb6179402481a5872e244a03cc4d30675012672d85e716d234240e4859f002e14742d68079034a2e0c27e84d1120e0524024808d0baa176447388c713da1034232889d06221bec37e86f3128a263c16382c504d2185430b844b03d614fc1ce8ce48393275c72d418f88060d84203407980f2302c72d40799cb6179449a80791242242469e88d9031e2984489418f8292176422d809b1d062be41358357147501e600b8d090bce14742cf8b9d00f2220431e8d8f09222b0c6b14079802e342428e859f173a09940d284d909a22464613824b0ba2172c03c8571031e072249ace5b0bca275c484891d029224d45d68978926b17645a2893501362be24ebc9d716f12e1e244838a93af05242688b8312f2269e1ec891488cb0bf414743d98a1a235a15fc37504ff0cd41c542638baa275c58740498bb2322200bc0170352384200bc2bf0092005c13182f51be2179c441426384c62a44024c27f002f0f642f382bf04c6349402480c9002e2f44232401787b2179c15f82631a4a03245c383ed19c20bd417982f70f7a269c00b4ce184c62a446924b878bce0324232ca9105ea119443f43d9857e098c69281a90fce2e1c05185d70baa176454882f505e60bdc542888919de269c2f6899b123e1b6c24f86f30c7a0b1c2d280e71b62127c67083d908b223ca5c3c1a901922404232c41b093e104c54882f505f2031a024c263057e01242328b870bce2a4417a8882997b108c2664b87809237c2232c2bf04c609fc024c04908ca179c2f28a9105ea2eda4e0c4871ccd119665e80498352322c496892b1382240405181a90fca23344788db316ee249422d84650c3e188c2a7857705b6213c67782270091098e2eb85d919d6028c1318abf88f22d6a131cabf120e396c2f28ceb157e244c68480a3057e098c55f8d091cb60afc71e8c1b1cb633ac05185d915f12afe6848e5b19d6028c2f385e5057e2afc4848881121e0bd452286410b4a12941c585750c3e116c5bb4abf9cb633ac26880a30bca175c4908db314fa24744af850f170d098e67885e70bca17e444188d704c62afa3e7c7cf0c49349665e8e5a99e3144c46b4ceb9cb633c467588fa957f2afc48a468189b21d1219dc33b0715098e3c486b30f16199c1318e5d0d0133c66848cf11cb6241c2f385e51a4a36b448982bf122a) (ReplayFast.packedGroup 6 0x1d3c3c0895f0efe27344c2897f10ea1f0c45488ad026212440a088b7082e0f320a0c1990a12388c05a8c5309e504c62368633154612cc25785db0c0e1824141814102620fcc0ca8d7499d706646014cc78406081465bccb7050532962bb81850e5529fe5d58ca5122d06160c28a7e994b2eac05b4bfd81522ece6ed8310970f08a418a4b6d8c1638242cc4417939a25fc1a48417016a0a145fe8aa2966301a425c425f8842097a455c481170d097e216825e84cf2794485425f84ce209c21580c9116600e444087d5121a17d43bf878b0d9a2314472825e84cf099c40d842d1155284e0548b3107ea0fac6f048ab88560f3645d8039116211b443a88ab0a26284c1e68141116a22b445487c3007221d445d85f50efe25fc4c289cd1156144c3c4874f16da27344bf863319d22a8c31a84af1b52181c3048283078a33aa1e6c8b11156144c50985f50f121d3c3bf89cd130a25fc23684b309720f345d988b49427029c1988a1297671f0c45488ad16db2db40cc8adf17b618b462085951949099e133842d028631ac4174267885a099a4cbc0a912c5099e1338ba5120224ac23681430e37265c5ee426797562ecc663842b0192099c37d86ff0d8e245c38d84d10d1d1c6e3f288cd11e2045438d426782860c54111884f01c2099a684c01d003e0a025d9cbab12022ecc4364cc78072222443f814316ae2154215887911062c64070803916372c6c41b46818d02244a347cb97123e142c46e425f91aa144c5bd8115930a25fc0cc8adf19d2388c5ed825d04be04542ca80bd0d161a3c663864899d7065459d4ce992fe27346ab4329959614241944b1b85d22c6a194c78b0d9a1dfc4e6898512fe066456f8e2317b613cc12f8aa3003a0ee42ca8329092a02f4345868f1882331e33d822d198d061e0c3872a807300e45a146878d0e1e1a01cc29f0071289e5138b7299c311e457a879d17b9325e29189069917120424481a699130b8441a4c8586221bec37e89cd128a2a8c1344c838e1a1dda01cc2a3007131961178a10922336d41decaf50f3900e601c8911018610541de8b9389b213544894b658f1617ca5a2c22d029628e201cc0391166243441387d5118a239414a8865019e2c2e3c58af592c226e45c98ad1968a09646cb4ac588e637da29fc3390a4a0dd21b5c9971b6900e6523803912220dac5628cef0c1614fc06e8af48a7f240427489110a7d2b161b5829510da20bc3f288cd11e22b140468a2902862b4449585ff1b6a1e443ce89cd12c226e46e38cf3062e09c4135822d1ab12b46436808d0b16213c0ed82e115360b4c17d8ad10c452b16061803906d624044888ac495eb2d94669453f818614fa562c4e90a7f10541a58413080610142298365077e0474072436b94422b5c06740b382ea32141384039852a02cc01c88bb052a2d5c42c41a789a60e2a01cc911052a030c5d9886d0bea1dfc4c288150a1200e4585834318ca069a01cc91109d214fc14a80c310da17d43bf878b12c22054284841506861d544358ac50071069e57a828e807303941b7803906d628940d3828f0412084c2e8445d89261172640c4d507792d6659786fc8ea72d643a94c658252104a624c4ff12f524be49783108eab16243aa4c359296185a611c77f0be92fd63188dc70b1e25c2316c62d09e1244614f89109347268c3d24911852a24445fa842d11752fd64888bf5085a2432206c4790819302e4858e0314212fd64888bf5085a21b25fac911176610b421089009767050c23680a919022cbe4a2895f165d24464888859116610845ab88b0975b0d2c20c49119756219448888e5118a1f544138acb0f1625844dc8aff168a2e4e65a8b9297572b5c2fa4ba5828631aa01cc02300712e6656b85f897270c445bac12f027e197a5a2cde115c92bfe12c809512d12b966fa826895af25dc6694ab3877e106209bc137096517660a185d893b330fc497ca1d12cd17662ff89d88b17088c632440d815217fc5f285df153d02162ff846b0c2e1e744dc8791139a09a4138808504ae02ac3248677092a2d820e4c5d501f5060e00b8815176621aa00bc1c903061794206890915fe005c40485e717262212206c183039217942f38885002e202414d81830bca072400b88090bce221414f81830bca072448981830bca072445b840d11fa162c48e882b0bae176456b892108d62dd436e879d0f2e212c4dc8737139609a41f985f902da0cb427f8bf28b1707240c185e50b1623f420689128b1707240c185e5175a20aa206c1830bca072400b880908420ff65f4897c86c30ff432041c9881a0d8414f8bbb03921036206818283930d8414d84d10b16060c2ec81c9084210ac6788af9015223ea2c5c92f06c2060c2f384d111062acc2c5492f974a24bc26883610306179c44181830bb22abc67880a915f124be26883610306179c441892f120d276e244895189ae0e2a497c0c3030617646d08cf1028617e457c8789011a1d3c47d84130922100c22d84b28b17060c2f18baa894f129c32143fd894e017a0c1c01707fa20340c1858b123e17b414d88888b172b6c1fec183056a005c2c5829d07f9162e15a836089f724bc2f5888a896b24bc2f48920880315ac2af88f284c7129431e41838306098c44485ed1715060e131801703062b9415b83fd8fea17b4404418384c6060c27d842d0b16)) (q (ReplayFast.packedGroup 6 0x2aaa133c9d3120e16245bf41f98ffe1fec3d58805101e17fc2358bdd0f221e744bf89cd12c226e43198c3f092a1fbc15087f512c6004c4b2400f922200e4007880311f205240fc88ff04ce33bc30583110df61c0c4e6874f0c62160c47d85230ad217241e184b908b62982133c8f90292026c13382e1108a162c41282a11c2e21fa133c9e511f507e60078039122223e4401809b0292334c37e894503f22094150826683f323843e883f111fa07e459c426792c621fa0fcc5050cfd003e4888039001e201446287d504ce07e44858a7f05c215c409d889b183e182c12a86db0dc6253c4bf86f3139a2bb437f8aa5058e0c3407480ed01d6085c55088270a5e0a842e588810b060a0c31c816107ce31b43a088d51b721932550c805183e1b8c57680a31602229c46a4a7f900a07e448588470276028c2c588270a5e0a8444082531a1a258c36d894f18da25fc37f8283061a086c46a80a312c61b8c5768253118a239434d8db900662cd40cd8b7a944f253c37f893084cf003c5138267120d289e01c800f100a07e609d83110df61bf44e6894518ea17740f18b7a83bb159c0ee81f8801f003c49ac0390ee7052405183111a821bec37e86ff0bba177c129825704b227344a2895f0d3a18cc57e8ad311661dcc5848495002a2ab2316c4951a59003e3168039001e0b843fb8db71269003e31680390f561fec3ff8a35101636dc0a1846d19a61bec37e89cd0d4e25144af810704e209ac00785dd0bbe095c12c8aa30c620fe432b84930b0e0e6c396462d922200e431687f093b32794403462d9b6e18b405987f505421fba4e4c9451bc92446488890d120211b401c8911101a243448080a3165e329a0a0c2590281244601c8911100a262e2fa896f8f1625845864911807217d43c5896116ae267c40148b98c12124c31948b386560c9c4618afd0ff51dce00e87d11c861eaa009c0130ee6020c4594087810e1de201cc039168508a60b986490cee052c1148a5291670c3c188877100d6080c4b748ad8bfe0f2201cc03919b921d635b87a91372206e054826a8eb30b84311474982f605cc324462d82862ff21e4c25317c90ca610b85d0807300e415b8328826f125409b4141812e05021b2c14b062a01bc25c4329948e2e94647425f87720edc31a41ad85562152020c77d02e609a201cc041120e0ca4020803904be0d940d682af10c90f1e3168758835b209c44081ad16fd0d964f3890a8653010448380410192239446287d50072220441388b3121a2dfc08ac509019e1dfc3c586cd0229030606080ce84db2a6456f41319b16101419c834b04da10540938d7a8083010452340c193162f5a02bc7910c2d010601c8057102e04c4060825f055e010440a4121859a0484169405781820abc12f803900ae215466986fb152603964bf8ce916ce388a02bc03904be04c4060875b0083050c18886fb0dfa25fc4a28d5112c602d404684150826362c2028453077e015c08e80e506ca010215dc3c70b2e2cec3b683c90cb1030615d813104be0304194882f10621d2440a4329818204c415d825f00720ca23e1c97f139a0a145b38b6086530ca41b5892a865303243e1832918d20dae0a1836a8f87222c42a8749815a289a060c1310576097c060882f102a02b420184810912208c3a484d710551d260a1882909d202b42028339172e25ea060c13104be0aec060886d122e02b463c8402818300e409882bb04be03243a483290f862b5c2f98cf110ce244c0568a550692100c060840f09020efa3e1c74901920ca456b8aa1145e02b4201840509020ce419d84d711b11d2642a8883015a10140a1833910f22c6458d42bb8072099415d464f8b1227220d6c62d0f8504c609881ad0c9e0abc42c464f8072097c09881ad0c9e1d2440d88750c5a2e3a327c039026206b440d887504be193c3a4c8b918ba17f2327c7c3171d06b60988039035a205c412814317fa0abc40a45d987d602f21a9c09706a506b6098825f0bb206b44ec8cd30df625fc5eb8652835b06b4248814308da2ff43278749055e21a44548e05062a1bec381841710ef1d3c3ddcb0f10b91d2631686a08c9f050c5fe81ad18620abc43485fd0a5a22b20d6c1ad19a61bec6748652835b06b432786a108da050c11789dd06291a86157886a8c9f06b4236814318620abc4348ce90e9106b60a182531a4e32140d68b508bb304c401c87bb10ee21ec43f85d909261254327888b12220fca327c64f07e5048609080f28cff16241178495062a38b437d83cb07a2261433f464f88da21dc3dd8143015232742c58cef106e0b8451a8887045e349c52c831704ae09640bc86fd0c9e1a9c35080ef0209176601c8a7f0bb2222a53fca7f07e52ce6117858918fe0c5253fc87b10ee1eec0a180a915ea32742c587a919de20dc1708a35110e08bc5518d268c5b18b46bf85dd15bd276615788629387182c60189c30c6522de6b487a916c122c64fa82af10d118b637587a50dda1abc0cc85050c5a078a000c60b04a631f461f89d9185e161c37d817102f225fc37987071a12166416382c501120002456c49109d22ce2454c869186221aa3acc5890eb218d2421c56110851f0e5eb85890dd61e9431a43f3855e21521e6c5ff08d6185c3ce8961196a26e432f8e37010905061f58b5a8263097c53f881b116222ec01c85f50f12) (ReplayFast.packedGroup 6 0x38bc05988368fbb0144268880b0ffa2024288822f0ffe1fec3d5858912ba153c2db8af50eed1a864038915054608bc441830f0dfa19f64a28996835306a43ee84d10cfa195a1f9c3f3087e0abc45883c710d519f61f986a100a210fc1e388b08caf202c32b87f48b8b0abc433437d906a2e742bd85670c4611fc43041a9854617120bcc051035205e42f784ab0cfa318a0bcc1a913e606a40bc8b4900a1038e38b83dd087614b41ba837d01c60d045d1898c82f323ac0d48a5910f605e446087c911a233820bcc26510b616b40288e5111ce05e242dc0351192142c42d41798146244c3ec817894b323ac52c81a8953f382c36d4685876e1a1252cc051190e146429182650616201c1518e0093e701446468c8690f7146443d403f88761c5c01f48eb87e206a43ee852310f7321c02847dd90ce18e61578806835318e463381a88c7306a431c8bae8efb04ec2ae88e28e4b0b1438ac16103411a1645b887a8c7306a453f8bba872f25144c782691aaa336a0d4c1a91062249c49083c711160a5c151886f03aa203a1a9c035038107562c4822f061e27dc68841a98bfe06a43d7881d104220b4415858906a620541cb80a303c61ea43d189611372263c6fb830f0622307c6568463044204cc57782330cee1b3c1158c4d0d561e443ce86851372075412b8c74802b00543be43978fde0a8c456881686a720b4410881d0f5e17fc15787ef03c61ea43d18961131e17fc656830f1cc60c4430b8d55046604cc6bc41a983521f8447688cb123a1c544358d73110e0a8c40580a302f30d4c0598c7515a6095c0bc8639062232d46598396879b0c5c52c86fd02f20f3238ac91d119623b43f082af052e202c44381990bfe01442558725196a0c4465981330cb21c543a387dd11d61e44555861708ea27ac29e86310f4e1abc5ed84f70a160d12475c3e719d11f7623183e90c2e1e444bf8e2301962a7a392c5ff0df61bf44bf89cd19d2263c71186310c2e02ec2c7847508c61c920d4c5ff13e606a415189350fba23ac46488691012028c1a989d3187e2b4c2c386fd02f2263c65683cc93e717fc1578297155a17fc1e389f30fe926560868012835317fc1178995110a1f7447588c910d2094c6b48c3f13a638643ce86fd0b0e155430b894508c6259413581a90e4d2ab64f988089543155c70c4a7f845e17fc4ec830e94e317fc4f9cc2b13b326444d8487584aa21d24cac58913a524d62ff88a3845e228a488cab711e623a6243861e8f3700f429883dd1bba37041a0838704151cde48f85030e6e245a3b9c1e317fe28323a4c13f170d1cde52189248e63109c5fd472f8be21c863c0898f13611c6e2318616830f062c0c343eb889e0fac07746d78fee0b743f846b983123712042c1450ced014666e862b06160fb404280508a4f00746f140858c560c2c1f680850a4d01460288ca0846b028411a452780a200e41b5880e88bb160c53843d18a4e245a1c8c6a70d29099e01a8513038502162ff80fa80a30144133808507220ab4413813b052e22041e8884704460c3409d809d0dfe1a7437e895f0df627344bf87d5118a239466b809915d61b5c35c80bb0e7e32c455143d1904e027409d82e907a228d470143d1862a1bfc34e8b0111aa0f44453890a87a30f1c5bd4391810a2434028813792de2b2a042c051029202742368cd307221c0c3a78149026e02121c8c6ff0e061a743a78b3101b10c4e11983d1062504de24a813713e61d2c193c95f166d021625c845d0df61bf437f89cd12be1a74660825f01b20fec59b8391064e021236bcc410d711876149882e87a70c5c4ca8104810b0d5404283d288a3134c48b43d387a61cc439786ab0cca181c2c94267801e28f2028c039001e1fcc133880b0dae19fc402846d100a1eac3fd861113b20b7c228815719de014437d87030286182c30e89cd0e9e27cc31884b9114e160c1e187fd0b92375c1e2851917ea202236bc039101a00e45d2880488a30ba422844d98fea0f1c26c88088caf0f1c4044267801e099c01c87f30cae19fe15687ee8caf003c1338039100e00e400787f3052e18b63fa83c71465099e01c87f3101a17d43c589610c5a347440685f50f02257c3c589610efe27343f9862d04ce0fd42ed872084cf0234403880d0bea1e2c4b08c3f0fe61fbc0c582668c5b0ba46de830e84cf09e43f9400f801e291a0b9c57b115d0216318862d0c65003e01c800f010a200c47c8173120507e6150882482e717fc47088c30fa2267c6c286fb0dfa124c4e68945131e18c45558bdd0a7a0e7439687271ac207e4672817302f6195c3be80911a8107e62ff81e30ca5021600781f9010a099c1f8890e8c7317fc37d86fd139a263c6fb86311556118c23a88e887e304ec1b2c4790e350d4e2ff86db129e273437f87970c620c4465a8cb315562f740998677073a14f423186aa84cf003c0fc8935010908d601680d8810b00e4402880f08d62f743cd874f0f2e1cdc3ce89610f2227342ff87ab0ff61ffc5b08631092a099c0d5830f06a60d9410280850cee199436b87490469099e2358bdd0f2227345b084950f361d3c3ce89610f561fec3ff87ef196a0d9413343cd928a37dc135846319b5099e0428179079907e60078911007207e43b9803903f2028c48785ff04ce209c150888112c61b6c4a789cd0dfe1e5c318830f0b62))) (q (q (ReplayFast.packedGroup 6 0xaac4364015833e0a7c2d6819f002a16bc40c830f0dfe272c5ef4819845e21d440c86db128a182c4e687810c6216cc2f948758b5a08bc40c829517c238122d7c5ad002a0004677882f045e0c3c37e894517c2067c000829510d9067e2d7819e845305ec11443138bd622da0a5c14b0625216e2f589c29083005c705441798ee284a1dcc5eb082d0aee1dc82ba907b005c4c5482185c2329240ec5eb1639206e00b8d688eab17a43aa47ff802e2bfa3d9c01712d11e3e00b878e8f5f005c68641dd85c207720c2c2dd03091e5620e8aae8ee3005c5ab4717802e1dc2347c0171701193e0d5868e875715a46ef433f884a1c5a106c3ab067d05a6106816884b314045494015802a096414f85af800229bc4064259800209641fcc50f14f509663c9882e802b067c14f801481670b7c644401f8df61bf44e6894504d617742d74015821e096400080b30c9e17cc3bf878b0f0227344b089b90d9a257c12f830f0622007c1178221103a204c5ba82951c0a02a400a826b1052177c507845b07f1193e315882f045e0c3c37e86ff128a272c14a886d015209ac48b89f709a23852059c2950165096600082df05c202cc4278813106a210441e87b30f2902ce000822b061e1bfc4e585f3105e21b405480b2833f09643f78001101a17cc3c589610ffe1eac13d830f062208cc110812f0cbe067c14987f284b30004666880c812f025c12c826a803f006c00f87af045e143c0e0419f8d7a02a42f9877f0f1626e41358257033e193c53647958a1e2bd45b241a9890e06a200acae5002a09aa3c9c50517150e5e2a785b6810b0c44731808501963104142410f872e043c000898b12551c8609d809d01a5043e1cb8927021e1c84437473f8efe1e2c4bf8961137235441888963132a2592390c001125631a436bc5890a0217cc3bf878b139a26e431885dd1035043e08783970556203a2dac6350c120f9a1cbc001072e249447687e10bea17fc3bf89cd0c621e2c4b0805109560c3c10287948b5f078c5c545878be62da449c43cd84562a821cbc5ff000218ac4d887910f3a1e5c4e689611396078c318830f0b6617cc56d8922832f1b5c3f9410f821e249c4188001199e24aa087c197021e232c476882d0fc23382087c001072e1ebc40e8821105e1e4c2ff8aab17ba32b423183cd061e0c4462685b51346043a1e6c6fb0dfe27344e586310b5e17ca1cbc5ff000201442558c3f13a61bec37e86ff0772161c4e6898f13962d845ee8cad1702118c46687e50d560e5c39f810f07cd0e5e11785ff062e1bf44c78d5517ba32b41e684630156025c3938de1072d065e0cb8c69032e2ec40cb8a7f14f10f1e6648b80832f00041e3872110621fa446788f51256249c282822f019e16243bf878b0f0e26144b086b10b7216dc1c987730c0e182427886ab032e021418b4721800217fc390882d11da232c49280cf0efe27345678ce7019e1e044c7878b12c217fc5678bdd073a118c3cfcc5519c91c862ff800114e21dcc41743c78e4220c4493880f10de0f1c14a888a8e4300042ff879f105a249439080ce8f3f17fc000879f10ea20bc40b850110b62b7243ac5ff00020f1c282872f11111e7e3cf8815052a1fba3cfc5ff000214143cf85f310b72c543bf479f90da0a5440641c7838e174a066c5ff03c61e7c4b1400180020334028852b190d033642d886710ea220c12988eb014634340668abc91d7000446cc2b7100d21d6150800090b70ab4000484b942233ba41bc5711739152609d809d15d50d3e2a384dc83ab0adc15687f282672a7c4b14085826602120bcc25318e90006028817903aa290c0ea800102f201442a48815106e0d3c6398cee869f0004028817903aa152440a8837014620b47178813027608ac18b8c9f103e13444158589069d20de2a48815105a1fbc21f82a313ea205c415887519de38bc40980a91bb624c22a4c83719de20b42688549105520de16f86230c42347c23f856510451526508822b102607d61748a1e83ab000441440e381c6204c734822b1bf5038e1708b9d106e159c311847f104500060288001193e01440fa80e3000210ec58f80c9007e24540ea891283eb05e4028800101c6032401f83ed03ea33bc028843b163e0df64898c65122907d642586230c42347c23f885b06fa152409080b103e9038e0288001193e0144000843b07da2364071803e91b30144000843b163e2326403891512260a8c458cd671105216e0f285498afe1524090484b85be219a000c05102f2000442d884b1162290c26888db03aa2362458c8d710970004028817910b6028c01a884b1486232435082e11cd23592425c0350146212c45888c999de095455e48b19c5e00d44718d650d3a05d437f8c2b1099216e000805102f2216c43d885d14861b2c435487b948613443be88d911b6359c430c29710f1216e000885b11ae01440bc88670d420ba4424813b11c6088c574485b91ae0004425c6cb122920de2438d428b8b219c14b8882800301440bc80010b8a290c425843f054630c44898837110517160008051109610fc4f385c49097000402881791486201a3eec2df0d4318843118d1f0ac206a623f838a800305e40d486a109a21f741518001110e247441bcbd70cfb19f43744001906e094c6b38d6918fa1ea44258e2f19de182c0008630906f221443a8cef0152) (ReplayFast.packedGroup 6 0x3d413844d98d4225541708561193206e4138808d1a71102669c840914ce1c644aa4365890a0d9223bc78d17ad0f9e0368233003e219c21682a307a704cc44143bd88b60ef430b431393c2037606e8414817b17ac05e401f861618ac119842d003e005c01c8001054621fc1c08313120627d447e82b7104a290c6b388fe8627005c0008313056e2092189c5ff002e000446188e10fa20c4c40d879d0f522aac5ee863113ce14f41ce844711fe1c9c61f8a1d15a10e0600b8259800223ea00fc06d003e218a119c06d04b21fbc11988070a5617f218ace6b190d04ce2ff81331082116c02b41338bfe005c6c5808d026509663f9823304b2203c00b80011006201c645880713ce202c1c088051466005c0008803045e16246418d2906290e0600b80011006121426f85fc86cb348467e42598466201c268880713ce096440543159be61ff212cc935101108ce3f980170002107c401406d84ca007c119880d052a27fc48b8901015a0c2c210862b111217ac01c8259124a0c5449585ff095623c43f2836508b60e0442784d11c4a247c677819904b6216c60186e912fe1ad437d82c716ee32d408580ed00d90e062f58c550df61bf44c78a990f850d9669d8900862b34e455b895484670abc40186390466202c17dc5231a3108ce1578233101e0bec20f8d39052e18ac51d82ad0fde16b432b89db08050bee1578233101e0ab43f782970eba09d417d880b0c4612242408d9107150bee3158a3b09b108ce157823306d62012119c297055e0ab43f784310c7208cc4f3880a846718ac51d862c84431d4426a88fa814f141c46b401f803e17ac110886d014e2032110c01f0bd6088405e87f284430abc14b87f4831317643bc416184421bec3a48311061e04bc10d865900a61d1c3b686bf02c21ea437886f70311058631881610c65088612d897f0de627346018aa50c62081c2a081890b2e1b043b641ad84b62c8462a41a18bfe0144255801506ca26c4097813f0f221e744e689610c6218cc18782050cf6014c3a1876b02c3165c1c083e6803f00046474015802a04ec635801e809304440448526803f058400a809d0092068400b8001003e2c3400a41a190da00042f5819f854221520b0c015027601240b0883d197220520b0c049002a067c37e86ff128a257c34e8161002a012404e886d105e09ac48b85dd09a2228c48f41618002175c00b85e914fa205443288e302c1067e00a8049027616b40cf8001002e381418b419f985620ba0b0c5e1190d012602485e313160052024c04902c2067c56d404982c2067c48f8015009233bc35b80b3937a2c32024c161033e222402480b305be005404e813b123e16242f5805111e223343f280b3034208cc110822b109e06b43d487a30f4e199c4af86af0e42036405d80b90cee0bec334800b12e60fea17dc91f119a1f9439b802f1c3e26ba0d6c5890bd60144255801503c618d42ee8609035202ec03641a98dce1c820d0c015013a04ec2c485eb00a212ac2a4831501761bec37e89cd12be078c31a85db0c0e182465881a313d1067e02480010bd60ab440b4161852e012430e40f388460d2a024c015045e01242f185f50f1625844e24049809218ac07980510bd60582079c04904ca18ac07985eb111a222464385170b8903ce024800104b101260248ccf01e5043e1fd839b020d03ce079829715b503ce14b822f123e212c14b891f00a202cc00a819f05f60b7c28285890fce043c313848708fe23cc0798ba10009067e05982df052e370c07380b3002a08bc48f85890a0a04ec087809d0c4e116c1e9410f845e153c2db877712c230aa059c5ad021e005c05985e9152502ce05985ad1cb2043a0b0cb69111902ce2d6810f0093178c2f482971715005600a80170bd6178c02480b310da02f615188548167012400a85e30bd602cc157888881670a5402440a7852a2222024c049002b029c34880b3061e0c447318cef025e058400a80a704b6182c0cf877f0be614042d986310f521bc437b8599058e062404486bf0caa02f20cfc97f0de62734684825f16ea1af435b818984b6182c3928c0282c333440534015814e02cc00a87f50b0e21cc3bf878b0c1627344b08631061e08bc2d98817035206b2053c0b3002a00044448cef0fca2334478825b0c1616340c486fb0dfa25fc37989cd0d4e300c2cc82c5058e30cc35b863102c202242a080ed03421aec35e86cf0c921aac5ba81d7008e11dc053810683131634000830f062206240cf458d8002005412cc259111102ce05986ff139617d42c64587802a16b42c3458d81661bf44a28015000222244cb8001002a22240cf82599ace2e2a0eec9cd12fe16340ca8cb6822727344bf811302222a8c14240b3802a16b405980a9061e0c440c481dd0f521e944dc89cb12c6161a0eec0a9035216cc31885dd0f6506a605480150dae1c8c3c589b912c62ee20c4c12f044208cc054801500a212ac00088890fca23c44b186590db61d1c4e68189171502ce00a85ad021e00041878311042e08bc115812f033e02cc0ee87a5139617cc0d482ab04b10776110823300a207740d682ab04b2097c25587230efe25fc68486590e8e062454941dd8b5a043c115822f042e06a640a8813104220a20c4c5890b6a078a059c5ad021e02cc02887f30fde1fc40c481dd035229aa0cfc82f101a)) (q (ReplayFast.packedGroup 6 0x6b405983970542222c068806c835b0ef40078397054201b4059843b0b6602cc2ff800f035a0ef47228791139a1e744dc8397054210ec0f184d1182222140468962877b246400781ad072e0a84059843b07a50e5e0d6806d0166003c064803f0a420e5c493882d077a39521cbc00f0a4214a40d680b30a5620c4117800f067201b42688c2b1bf62484380816d0b121414358839709cd14ae0d6800f0a4239143c8879d139a1c342ff81e314ed1486007806d019200fc48a80b3067f24640368829062b231c3ec88e70e1a1e7455580bd8aaa02f20d6c0b3002e00040078c9f11f502f66aa8c2b1ae21bf405e87268167003c0598c9f10cd02ce0d6800f0166348464f806d01920ab414b82df05d209646778315123a20b4443884d02761d9a18ac91318ca318450840b3835a003c21d831510ce02cc43583dd067e14fa059c1ad062a219c437806d09a202cc4344315801e0c5421d827518210c5603680c9001e096448a83150a4233ba293c6fb139a1adc4894521801e01b458686fb12fe273435b8913052e220c6168598862b0b74036813b109201b4064800f04b20c5448a44f98bfe078c489431584560c5c37e898f1b922462189c00f00da03244318015000221ac2f485eb10d221541508e46813f01b4064800f013e0966156803e835b003c64f81ac846717ac12c41ad801e2d2411940858a4e02fc0e6868b058a0984324400f810a003c05b4085922e003e03680c9010a003c20f8608833f107c1508314818b14842fe400f810a0c2c062819f0bd600040078c870a5623ea062c2ad010b031404281830b8a20920c1c0010626005c40a4085818a1714062808500da0c2c0d6863909f233bc0c18e510efa1a420c1c4f90616178434880150002060c48545e1884a13442c3867711fd161e00a8587000106b606280850c5617844f2829705be0ba467784d1111a000443f8845035a23f22f0c06d010a03142f086850efa23fc47c822f0a220f2c0a48e2d0b1220e22f0ce5109a221ec14b836591fa23fc6b3887e818b03144144313800217ac14b8816818b01b4064862b06160c4c1b286550bc2107c61882b9069603122f0c6550bc11a464318017001d1956189806d01921a4420f8c31052e1952348c06d0d221df447d469191a600042f5886086cb021418985ad084a0d942c380011c9a23ea2c3c0170bd222a227cc85d11a6005c0004365810a321c27f8313084a30c4036862b06ca1a4414b80011a6e234c3ee88fd10fe211401a8cef04462c4a189c06d010a0324315830b0b0e13e4189458781920c4c20f8be9052e161a348c9e11b5e12141ff827507521892342c8d3002a236a33bcc6511f9003e315800f10c510262188c9d125e02342048e688caf026c5924655869635f231cc639002e17a45174639800220944318e2f108a04ec316c09b0b1518261508d3f18b20d2a0cfc19f002e0004150887e89f3107c72685fd0572031427c834a8bc30e0443345d9883212d608f8458888f2aac5ee839d088e275a042c085016e021448b40bd928a0242042c085017a134431584b50002240c2e2c41f07f9021605e83fd083e02122dac6fb0dfa27344a2898f0c6202442c78d6a8b6703444f388868a0710c469f43f38a06141440f40b38bfe02cc0f143f1923a221c072813b1b1904ce1118974819b005c0074085810a01b41f8836b11f1021605e806d019a005c00087d111c2230c0998085104904ce00b800102660fca066c5b301990fce72888fe819b394404f83f31049027e00a80010bd22ec2042c2a110fe394447f8839002e17fc0f180cd0f52027c4b086f1010904ce00b80010bfe04ca048cd611bc2024461045b3854239442c685af855a218a2c6c015000217ac44343f38bfe23fc099c8a31071034609d809b176502f648c80d107e6107c0998883017a0a8441440bd81a2239c46387d90179161e62d8d7c89bf15cc2e943cd939a25fc5b640d19232219c06882ad105103461f9841f11ae01b40648035052e220c6be85eb01a2137c48340d18bd6235c0368035083e0cfc48a8dfd027630ac11786fb0dfe2c443e1869d0d8e05b41e6825b03822124677827d01a22d2a2a0c52f0bf9137e0a48d8516ce353a062c41f01890fce1c083f304b223ec48c84df00d9145e0e4888089bf072448343f3846618ac12c85e906ca31c44344365852e31c4446431391f6005448a423384b217a45d881fb802a23ea036c06d003e02da05ec5ff002e2bd43ce87a91556185c6b88631073a14f43938ad1129e1bfc61f879e80db245c00fc233056e0d9400f806d04660fcc151830b017a005c3158039085a07ec64f89f5062507ee05e842d03f604cc5db43f380da08cc00f8365017a005c315830b007210b427483f3193e0c4e1a5831287e708cc1b2842d07e620c4151888b1ace279c49344d989a6225a1f9c06d0466007c1b280bd085a0fcc1518133102d0fce036823306ca02f421682a3126a279c00b86851196381a1dec7e1119623b42ff83bc817b18ac18580bd0072205421682a313ce0fca1b2c23306ca0f9e15b882886cb01b4119801f10ce005c315830b00720f9c48c842d09b20d9448944d980da08cc00f8867002e18ac185803907ce2464151888304a610b42748d6717ae232437489450d6a1364677860b058e366c5eb86e9128a094c4248c991306) (ReplayFast.packedGroup 6 0x1eca0f1c3db048e137a0e4c4f709e20d441a241ad90aa356c440406d842e088c03680808343115c4f7419f88ea156430d4189931e06044af86170c362e2463b8601073219420c1c4751ad90606301871a82c304dc000413184c2073c5524051830209e200ac0b3002a337c07280510165039607287eb12fa02ca08ac4db071501465218050816f17fc3ce87a91556117431840ab808202ac0bd82708083010432640b391f6005448a80b7110601440b088490166039448c8d370262219a059c015122a239c46387d9100e045448c8d3710ce000457a87a9002a178c39f89970be6253c67886ff0165045600085e3022a06820b0c0b7110600040b08bcf10cd05860288001100e02dc44181831052039448c8015122a239c3ec84ab0c561f7444e816109d206243cd8afb11ad062612d860b0002178c3bf878b12fe25841878311043604bc5ba868d031216620c1c8f70001058600080150bc6182c0b041318152258c36d894f12fe273437f8130827f02a43d941318002097c68485e3061e0c4409f812f198e250a072c801000102f65658000816f00042f18807002a02dc2fa878b137225843bf89cd11ce231c3ec80bd10ce02a4685826b061e0c442ee813f025e18c41028b751bd6250a05ec295100d02de00085e30bea1e2c47388c70fb22bd414a886681670c3c11183dd087a0c3c188821702562a24266847f092218d42c188430b9d02be05482550f65027e22d8b731231014600085e30c560c2c01c8051100501d61418285033a066c59a4071815e34e2036c03b105d015e117861c807f085c11185d30a6220ba007cab1145100060078001016d003e48b8001801e01b4064862b000210a4156803f0542067c6be834900ae02bc098405780da0004156886700ae01c404d8e1680e301b40648001007e067c483405780020a84441403f8002003c21482ad0a660c2c2c38c870d2100060078071086a00041fe88288003003c038843517d225f4036803f00e2003c4538001019235f41a48057068624546ff822f11321bec3aa891280af01d4485400180e2003c00088a7086a00fc02b806d170602cc413882b105a052414b83fd00da032404f8cef19461ada059c071001e10d41fe806d007e003c00088a700e210d402b80c9052e241c04f8cef122a08bc2938898813f027c26e816b015e34e4090409f8712153409040759212359c4404071807e003c185842906ca0a5c2c38690807f000402b800f00da032421d803f163e1dd40728895067e0a5c2c388fa80030004007889512310006007809f00e200045c18071001e027c44a88290bfe01b4483899f0df61bf44e68945131e097c3ec88c710ce244c04880171ad6163c318400180da0c2c3488001002e0722038c06d01920a5c0388d7d1902003c03680c90852027c14b80711afa0d2403a836b104d01d648389131106078c669407180da003c214809f052e17fc0fd882511c21f4446188f910fe05242f583111b0a1bec37e86ff0e02124424a897f139a263c34e83b90c6223f42ca858f1c462b7c05c825d153201d46b5846f095a03643268971001a08b4038409f801e01b4064809f016602f42148caa817b003c03680c9007e027c4338183105102ce04f8313002e00044128653002e000446187d111c201b447d8e5111fe1c3411785050b121e7405e89d4813f003c03680c9013e02cc1a482970a0502ce03680c9001e096404f81ad08520a5c05941ad9caa134c4cc40b3905202cc1f8409f813e01b4064800f04b2209447f81ad11fa0a5c43f84d1046506b66b3829710fd060e48a831500d9033619c837a816722c44894057801e13b40078895001e015c0d6830b016610a42c38691151a0334036818319de182c48a899f0df6273435b837d002e18cc248840f0692244a1becb8310d1060e036814910ce060c41440cd801e225406641ad801e10a402b806d019218ac16f8cef0c1606b414b899f0df625fc4e6837d1afa0d2444686330c62124420980b50b3222142c48a8d110d0df614b8365801e03944538c6f067f16341b241ad8166015c16f8cef001e31b4296851f18162422071c43501c5060e1708e69070218b442640e58306209202bc00f09da015a066c0b3120d015e007806d0192015c07280cd086a0ce40d640cd816601b431589030002005c06684fa835b101413a80ae81cb039402b800f031f10d458140e5816601b4185818f104a1a4405988f9001e10a4036829710fe17ac4cf8d850df612441dc80e511f9063e00081fb002e033614b81c880af246400780cd170602cc02b8907105201b42ff80170fb2231c47389130b6a267a02bc00f019a10d40d68e4910ce0a5c036800f0166033421a80c91afa09d41a4818f08b6015c41489131106267c0f1c0e50df5015e2ff8827110224240728056819b02cc315830b019a02cc007806d0c5607240f18297163e223419f800112050cfe47d81fb800217ac28b41c990c6219443781c90001078e214800e835b003c44a800f09da0cfc007806d03f6348409d8867052e0c4437d89cd09f220c44908d67111502ce0078c9f001e10ec07180b3001e01b4064803f122902ce0078c9f001e10ec05980e38a6617f2059c1e3001e10ec0d68b1f00da02cc0718cef06fa04ec204437d8b5a0df2071c2e101c639a41c0c22f1bf5078e1c080b2835b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11b446688f1013a04ec68f856f07460ebc004830d0df61bf437f897f0d4e251434e810707660364003806305be03c2004c04f0c7a168c320830b0192055c10b85d300120c1c09281a88013222448f85ed0fce04ec0048a9505be13c4040836f072d03ce01b8491121a11b409d89dd161903c6677825b00e9024e311861f156e129422c8641059603c2027c90d013a0dec01dc6fd19a500de04e813b021209ec01d8093197e0c4459f86fd0dfe175c353895f0d3a272c1fb81a30e4203642fc800b0a1a0ccc384870f0d1219ac01b804f00c602fc044810081272b6c084803b0b5a03ca01dc0930212043c01d41bb84461c12087c49f152218f418282fd01e6169408781f308fe261a087c9c1122903ce5488303093e372c31e4093821200ec12f849f19ea0e2c54882fd060a098201dc0f30306249c0848183119e23d43f587e904f6027409d849f152227ec6ca8c2719ea0c1417e8583124222940dd889703a6116c04985bd00761e2c3c0896112be0c341fa85df166e043a01dc92107da0f4401d410f82760a3201dc5e50bee2bec28488df1062108c01d8cd88127179404e813b0392024c0878b368393179404e813b0bbe0fd4087c7330e7626144b08345061a366410b84ff0f41024e04e813b01260d4418686fd0d4e257c08741bb830606ec2b5891883770e340c189210bca018446788f50fd2027409d831508b606ec049860d0c1e2cdc39387330e761c4c4c289610cce0d1418680d9040607220ddc183119e23d43f4809d027606ea049c061013a04ec1a8809306190d4609d82170f4213fc2fb828d8efe0a343c543159242127c60388df06962bec3c5866717da1c820c1c13b167e17541f840f3924a03cc084825f0306127c5488cf5060a2444130c47f03a503ce079892483072f6417e844881e71f9c0848c2707c62a4417e8d95093e24ac0c185df11de02d40798418830724ac677860500c211e446688f10fca09ec09d8183061a09842a786190f221e74146c6f3068a08041624261842e174c14681a88307181423c809d02761bf40c186a7131e041c1cf861883a7127c4c341bb8bbe09841fa873b12c2199c3568345061a0364083821b000e19c20d4c41906da0d2a0c1c60508f20274049c6fb0dfa1bfc37986a70d3a0b143b1872112be0fd404983e91c82074a08dc84f04461872084c13b06fa06ec0c18a91093e18f4109813b061622241a88cef02360c1c22d848708fe042447983150b4a247c2f688890306247c12d88cd11e2027409d81a916b621b4174884f0ece08ac18686fb0dfa1bfc4bf86a712be1a74141810707f603640ce8063002200bc334435189f20c5417082df109e0ecc115896c830704ec0c18b3f0baa179c1f8888a830704ec44488f1119a24ac23c831107e21bec37e85dd0baa1804301860512fe1a9c4c7828506a2060c05d80b912b203ba21dca91093e18f41098d9509f6115c183843b024a2eb227dc25f093e33d4548838b09f311fc22c82cb0c4506ee0dd813b09f211d444344f98276365427188850bca2cfa271c13b08e912de2fb877f130a2f6a079c0f3082506ee06489250376127c6ca8cf5122211fc603834b096d002644485ed119a23c43f382df152a21b41d9806104a6002436d897f00e90ede1868ae711c506ee49283b7105e24ac23c888913f636542c1891f013a04ec0d483f50e661cec4c289610cce06ec5ed43b7925604ec1db8cef0c0a0fc21dbc3b711110f462718dc0876f06ac23c8925119a23c43f387e5013a04ec54889fb1b2a0c0454a8583123e2b0c03085ed035223bc1fa80bb0e661cec4bf898512c2199c356830d01b2041c1db8943000e067403a81c918821c421dbc479013a0fd4399897f0bda018446688f107a22cb42ee804700e906a648f85ed093e177c27881a9069602d41db43d18a9e0f443d044f18bbe106405a81a887e3276418843bb87e200a4277411b8c3e2a4424f83bb023618f4109830689bf094c12a887287772a4424f887112b618f426585bf07750ef621483bc896f12942ec43bb874a0eea23aca8b062106e638581b90ac2245222ec5470715115e08d8306867f38fc48740fb928a18dc569832d02da0cfc5f9884680ef21940a480fb062218143818cef0e9e0bf44f18076887b1464738443b87ba127c65e4409986214642cf8dcf09f90ff618580c9018b109406282b887e3361c15c43d388760ef62fe853305710ee61a584ee876f108c20943b390da05e4444437d86221bfc4e58a8706f90e5e43688f1119a222446e891f002e028c0a2c17904a61b6c34d897f005f00cc01780748197142c0cc8035038227c436186c50d8e02e44bf898512be1bfc56f8bdb061a177c12e814501960fd41fb81a308c60cc459a859112ad084661885190b3e373c108418983120ecc1db84b687231d4c587438185261ec21bec5f90bea17944428d951b3e30a20c4c161029211ac07d83110bba175430186fb0dfa1c0c4bf81890e9e0a143a180770176125a1bdc92b149a24321b5c25516b50d9605a872086a304ec04e8104868b027433380d9013a04ec33386ad0e420414083806300910cfe0ba82a1104d0ce62b7838a862b347c310854511e50c4e0a4809d0e420e44102426b8756246212fc56f11d109661f483f4848f190424889d08467243465c8826840b11b408241fb8146) (ReplayFast.packedGroup 6 0x12c2021c46d013a21bc46f8831165e1a54583403f9ab601da01bc86511aa209c4838c9711c603ec34a403380120a5c017c02f009e002404e813b0616032401b83bd008600fc236803306221bf43818b2f10ed00ce236809d0276058443588870fc223b446d817904a61ebc59786e30d362d6c05d86fd0dd21d2c39c803307d20c3438b83fb04060d5432c8ba680871464204859f042207141318ded12a100de0178009008600dc0498c6f08da04ec02b88db103e23440a583110df61bf437f897f12be1a7453e8235187221e202bc46d02760e445d74043805e013c004803718de0ab405f4037805e00241568210805f00dc017886901a2221201fc86501a22202017c037005e013c004809d02760c2c06483bd007e010c43c80d110b9010e236809d02760e444358887119623b4739806c807f219404288d4806f00bc027813b07da00dc484807508da37442488042806f015c049802f009e002409d83ed006e374444a8088806f04ec04e8037007e222c47a88cf121e249c282822f033211b40a588990a9225d468086fb005a09744c2893c80af024c017804f02760fb40408dd10922015c05fc8d5104e1b2c48540818276027401b803f0102360c4874093855a0022044c491120e015e236804393ba0c42017c30b019200bc15c802f0012229c1a5804f0086015c69b88d7122604ec4418829109200d428581990265015e04e83ed0a462794530856904e6015c273873b14ce199c2458721094a2fb2021c04f0012229c04e813b00ea020402180371231020646a88790312237a03ac909110a062449040438012148c01788a70696013c04e813b00ea010c01b888a80870024291809d027617b40c4804310620eac58380350a1606643498975130a085c5f38bda80eb027446288e50faa243c440883f104e11e406588e304461a54423895f160a264a017c009114e0d2c02782ad005e020403a88d71226027409d808508da2cbc34a872101b236e40198883013a11b459786e904a61c5c5ad819b033a0cac4738b34810b005c46288e5028a220203ac0090a5e013c04e83ed14c201d422d84a5165e106434a83648103002445382ad005e14bc1a5804f07da21a442a88650bda010c433807594c2122c2b48a670746071c2734043894a13c420c8a7d016a010a017c04f00ea02046ad802f11a90206027833f111500be00b809d027611e46ad81ad165e2314472890904a61ba4017869a80eb2154432818910dd013e004804f093e2d74548404f80120c2c064804f018a03241858009009e0f4c1dc404f8012112c03a804f00120c2c24f842509de321c548863d0696084c57b83690c42133416f845680eb013c185843a809f013c064830b00120f4c1fe83b880db094c34d8b2f0dd200ba027c009013a04ec3cc82ad007e013c34b892714ca08bc1db88de809f04ec04e8036807f20c401bc47906220fc419386fc805733bc3b18664801304ec01b8009005620f41888b3f009e179c119886505262202015c037001200fc0158b0d0dfa1bfc02789450d3a1f5c036807514ba167c17e8b911136307c4328293104e238c46a851b07c216a42e4406d806e2c34004804f16f201b2015c13b0056242a03ac03f013a2c3437e86ff009e257c4e589090bca17dc27f8509104e241c530805708b6062c597886480db00dc004803f013a2c3437e86ff128a257c4e5804f107e242444085f702f213fc2848865104e241c0c5890b00af29842b484e708b62c12027c6ff13961bf44af855a808726d4390403f830604ec487802b862222fc59f40098616032401b8157013a04ec3f3890d08da013c004803f0b5a0c4437e86ff0e021c0c3538b2f0d3a1ac43a7810710da03644e884b90086015c123802b09220f0c5c8863d0102160c149882f049e0ba43c989be807f2b6c492800904f600dc027890d08da233447887e70fca027409d8c2700c200fc18686fb0dfa1bfc37986a712be2cbc34e8205020e2cdc1fd886d0e42039c08880890736004405f868b0cde012c0428cef05fa370a01fc037009e2494049803f1922002401b804f0c820bf4677863d0b0633d410b80930fce309c030890d08da233447887e5061603240ab809d02760fb4310807511e6111407880b50e420c4c34a8aed01d21a9c4af8b2f020e2cdc1fd886d073601b2078c413083206a422183670ba501d610b806108da233447887e5013a04ec1c683a3075e020401580d90d2a2bb4353895f165e08140838763166e21b4076806d85d2213c10d81ef03ce150c4f5403f842e1f9c01b804f124a0024613890d08da0c2c0648157013a04ec1f684a5156e122c31083a3075e020401580d90d2a2cbc43682e90235002601b890d08da027409d81610012249418886fd0dfe1c0c353895f0d3a1d3c102810707f61c8406c8b0f096606c449d8007089a125c234874080132b6c4448037121a11b446688f1013a04ec48f85ed00120c3437d86fd0dfe25fc353895f0d3a041c06c800700c601d42ef8a7c801300dc02780f30c7a168c320830b042e00241838125083206a4209834b06ce32442e94009806e013c07980090c7a190418587e70192055c54a8301007e15c42df884f018e10641a5804d00d900fe3f38037009e03cc3208a95027618845ce82df109e0e5c1f0803e8013247c07988890bda00dc0278093121a)) (q (ReplayFast.packedGroup 6 0x124409e89ab09661fac22d8bb4819b000c3ae80cd006e1ee2066c0cd000628240728475004d033607280270bce000c3ae85f50f121d3c3c0898f0ec203340c380030ec200a401284190922188c6a687ea830f000c3b080270bce17d43c4874f0052009422d8a41096505ae01a8c1c8237144c0c387da80d300d41338ad900d206fa072c0030eba04f43b040cd80060b5c1728a0716aa1faa03bc7df005f13443ed402783c2009c12387b904aa1ef4001802f0fce0a6c3ae803781361eca017c027053a1ef2013c1e105821ef402e805b004e0094017862b03f500be0178003141207843de80370ea200243d68295015e1ee201fc577143500de01b87d701ca000c39e89550fb613444e08a43023500de017800314121ef401b875100121eb414a87710f7100de017800314121ef401b87b107020a7c3dc80770eb900de072802f005206ac3ed816b007e13fc2878b95019a00dc3f1416b8f7a00a46d3403f805e000c5cc8a08805f0394001873d14121ef43f382a305421d7401787610fb6015402e805b00061d740048a0b0f6205ac0c787e30f9608bc288803f15022262017c05500ba016c0048a0b00061cf421889551a2600bc3ed89f51382046e2b2811b0e3900be242861f0862097c01785610e39091e14887bc83f70c2414740e583c21fac30287bd0052000c12387b9002e09743a881fb141200243d680e505461cf43f387830fae127c39841fb8f7a07ec14d87ac83f7000c12e875103c2091c3dc82550f7a07ec14e87e684bb091c3dc87bd0052000c01284151b4e106c20f875d0ec236943f3424783c20b043de805d00b6015401480270006009414a828f0eba0a5c14887e714120c240048a0b1492024c3b041e18f7a017402d80550052009c00180250f8211943f6828f05da282400085e303c21fac20c8acb092230020f0c025004e11943f68003051e0bb4504800100ba016c02a8029048e1d740048a0b082a106c20c8aa7077e0e24229875903c20b4c16f883d0f71091e012802708ca1fb4001828f05da282400087c70f9a006414a829f0f721ec45858aca8487000c00a8750805f11f4563849d005d046e1c4811a846b11e459742339bee1e02118cb0f0e9a34c2108c2e71a8d01d60a18074840b08bc4e7420382ea2c8a100c557048507e6542836083e7108420141ef84aa0b220f3c0170be906b63c0898f0f1625840d641df8aae0ed20a3c5970eda124c24a82bb167611bc25c81470cb103ae2fa8dcd0f01022e4bf8af30cbe1934075808a83a7116c2a78c0e825b02ec09680d2836711cc5b8406984060082005c46d0bce02742fa877f0f161e043c489cd0cce257c3a780d901a6286464d8b37096606cc1aa80690176002c1c783330e121bd433286470b26125a0e1c5e7129906ce2368b2a802b002400a40938126334a07cc60504b61dfc3c587810de625844c782c7062203e430b410b84b6179c4b086f10dee0c3c1888283058a042c101806b0366367438a419f987a0b0a0c0c13d0cad01be0a38031097201bc0e140e19b12067c0c087268073005c2078ac9094a00e206ec0e101b907262398d5c838f182c1638aa501d203ac62741c58a32167c55c41b5885a10520d8ca2b09aa2452041c2e71469003600680830c9906b671c810881b7036c67641a385d228fa08ac3ff066a04520d0c0090192015c482892d1cde20ca0cec2310381066e3058630831705d40de41899832345a0c1c59f1ba505ce256835a82d7148c01b89e682cf159c0b940a18142310a0b0c50b06a5048e53088b480232a54008864102460b3a0acc52317e5055e118821f13d500fe0a4803e8297114c1c5414587c21742099c5ff0002178c3bf878b0f0227344b0898f16c218c41878aab0b62111a08dcac71a1e1912087c059078104266b8830f062204bc6264101974a000207dc1df059903ce000890500122042078c385071215fa065c41f07fd03164c28158817f11cc61a40938dfa1bfc4c789cb16a617d2044cd8910910216302877f0f161e043798961131e0b14085830f0c2a08040f48942810305ac0d082d480ef005c661406d87b615ac2e9405780ae2882015c4a5096a00aa02bcc8f0542323c036805680eb11cc587406d819239b2032c4d310cd015e0048065104a323c0648db700ad0196032800903f2323a032cc8f0012209402b887f12c6253c37f80c9133e099418583bb11f1015e00485ae809f026c4b1404396aa2644669403f87962f8c69540379cee15a45308ca902cd00ce39386031ad500be2e184c480571294209400982c2002448d800902c2338a008c05f152a2502004c02f009e002400882a1005600cc01b8c6f017d00ae21e8c310812167c205828b0c8500460048011006600ac01bc037085211b404e813b161a3144381403788da027409d83110dfa1c0c597874f0f7621aa015c011009e002401580bf112a241a015c02f05420022008c02f04f6013c004809d02760a844538033006e11b401f804300220c3437e86ff165e1a7442e88e310290046236809d0276015c353895f165e041c1fd87b710be205403280110736088c10e804b10ce20d43368e2f0055015e453809d02761a5439080d900ce015c42e881f11a206d410e8ad300921b8c331820480af1a5439080b50e96085c23688a7069604ec4718c8d105215a42e983c31482) (ReplayFast.packedGroup 6 0xe3624f8cdc87030f5c66e437d890633721bdc48719b90de625d8cdc86ef10cc66e436f890a33721b6c43f19b90d9e2128cdc86cb10bc66e43618a2600d41ad86870bed0d4e36480e486a3291c1a7c00116850d2e1e2846f09710d2626d8004867f36fc001401384a6005c2f98b2315f21dfc3c5897f12c2004c1424307931e257c23c8612859302a455f4209802e292c4b241c78356015a0c5c25d0c7904c620e82c8825f04c40e34125825e0c4208cc25d050601fe31f863d0b9601fc09481b5041206fc18340c7818e049408c832481cb089c0c5401381ca004a19ec441066d07ce05681f283f3094c68d89628243076c0904003800607e2008c00300210c9e001832685e3000c5614239800608e203dc00300f506fe0018b90836b000c54a419f80062a1206ac003180902c60018aba80bf000c178405d800625f202dc00300bd015623c861a807f11cc5c6402f8d9a199c4948035033e0352014c17515a9009e21a8404804b026c681400580060012011c5a305ee190a00cc5dd0bbe2cb2001c1bf000602c40148025083e1052001c00300321d740588029004a06d200cc0030e8a000c058805500ba016c505800914120aa4512872b005200941f780190bf6105200cc0030162225438f803500460cf402a805d00b6282c05180091412009c017875f00320b9c5998a1a805f000c05888950e3e015402e805b141600bc3b0802708d60cfc0b68175007e286a19fcad913921b1201fc05500ba016c5058003005e1d8423580230162225419e871f00520094273815909a6153c19f8a2b0e3a10641e58263092235242ff873c8033000c05888950e3e00bc3b0802700322794515889f02da05d401f84e6816302c43f341a58bc600020c1c18303490d164a881a4838b07140d2433f89d22bda0d4c4e903510cde58f81a4866b13a41a7433389d2193a193cac103490c563ca81a4862713a46ff420b89d2082a184cd2103490c1652e81a485a7363c0d242cf98620692166cc6f03490b2e2748b96859329540d242c393ea069215dc34903490a3e2d081a4851b169c0d2428b89d214d2141c51d034909ce274853684c3146c0d2425f89fa069212ec59f0349091e27484dc840f135c0d241fb89d216aa0f0c4e90695061e28a81a480ef14640d24023804600be05887e7084a2fa2011c02f074a0ea405887e70052008c03b87cb040e0de203bc02f07520eb405887e700ba016c02a80770196282a03bc02f04be1f6c00187610796061c01780b10fce009c2ba85790fd61ed423589b30f720ab43d884d100ee089c0ef81a50eee06643668160830f000c3b087ad04ba1ec40c3875103f61f2c12381e084bf1f8c2b587da83f700bc1d283a901621f9c014802308820dda0f0c003141200bc2a7807703f61f8c11785ba830f00bc1d483ad0162032c3f3402f800600bc3d88187141207843d6825d81620adc3f341e1800602c400080570e79061e05887e7005e0acc3d8402f800607845048029004a00bc20a805500ba016c0048a0b0162107c3f3402f81621f9c3d682af005e061c3f1800303c228243dc81a51302009a0f0c1e10f5a091e05882b50fcd078605887e703c21f2c44a87da83c31f6c5f4802701621f9c0f08187070e0174014800309de107c3b0875109a206942548243140e096c56f86ef15da2c5a121c2f30c7d081e29487da83c30e140148025082a02c43f3805b005200942128ab2830f00a4011818709fe06fc3d8807704861f2a0dfc0b1000606fc0f08a0900021fb203bc50b00ed061e02e805b00aa061c1238a0b01621fb400087c50fce0ad4103424780ee02c43f381870fda00043e2838700ba13a42d582470f72097405182b50f5909760df87b1004e066405887e704ba224c3ed424781621f9c0c387ed00020aa43e2418781621f9c0fd82b50006061c0fd82470f9607843d88027005202c43f3827b1b0206940cc80550eba341c3a887db05521ee412980a304ba37bc0b68bc702d509760138253042e09143da81751791091e01480b10fce008c296824387aa0de419b87da83f7000c50480b10fce009c13d805d00b601543ed89e703f602c421687e6840f02c43f3802704f600a46be41fb8eba00246838a0a83c302c43f38003035606fc5048057056e1eb20dfc0b105661f9a0cdc2531799046e0ba8509164504362318258819b0f3c2dc40b1804e179c05887b90bea1e2c4dc8003019a265c3a840e5821a0c42058c05500ba016c0588a0b019b033420d8be881630334014802507da02c400487ad084e104424f82430fd902c63e280cd01ca009c00182a70eba016c02a805d03361f041f680b1013a2fa421187cb0f16199c09682d70f121acc3668279054a05b408d87b112521da405c8035004e1f1c3e68069037e0d641988cae833703943bf89cd019a009c2f38029004a078434184910336109c208419b804e179c072877f139a03343c081e10d06066c4af878b0cce25fc25587cd0032000c3ae809d16be300c1038cb10e860a9433d89290f610786001873d030f127c5b740e5950e009a066c00301ca1d4401385e70bea1e2c4dc80cd132e1ee2066c187054e03320c3c0030ec2009c2f38bab1411019e52b8067037d0396066842117d1033602d805500ba009c066825b0f82000c12987b90bce1d742fa87890e9e1d8401480250832))) (q (q (ReplayFast.packedGroup 6 0x71e3fc81c70fde07bc453880a84e309c41f741c79006050c2f7800110220a840e38bfd0fe901d620f807483df11cc3fc8143045e0e544018075086a07ba1cac143062e1bf44c781c9147e11cc30d854f15321c0c3a7895f1a4e29444d88b0f147a33bc2ed87fd031a38942948bbd09cd01d63fc8cd30e061d3c03a880b13ce201a03ac0750ffa2c0c403419b85420ab43fa819b147909c623984fc83df38cc3fe415f80a6120c368846101da183c08286a50d521bcc4a781ef04e2057c0eb4007827a2bb4331874f01b2041c08284b30972018c0038395089a128a16cc39f0a29091612282d90649144602c88fe882f246c00088b487f70e7c20443f38aae2672197c199064d09a6004880684b3002411042018bda2faa051c0a3002e06ac698846d0d261a544c2894512be272412c83fb082e05b4196832f08c6139c1f7885107e6161449f41218cfe201c40787f5031e1ff40908d071015048622d83cb0a22080451f812104d233ba28bc1490a2d146602b87ee82430b7400281db0ef6048228bc22f1c65145607083f0881f11bc64a435f86de0ffc1c6840f06be0f7a286c5ed19f1142e14e8d7c82b306642858ad9038205b41118159147d14161228a3e837f0e3c1e8807d037e1902281c2d9147d13f6669826d8df61bf44bf898f04d9128e339847483ab2e7451f41c78bde071c0ea41e383c628fa1e6c2e7147d0b4e450889c80ff0b4c12e85cb016201fa09ac3cf079903162f380c51845044e09a8112892b04f454e40f7813203da0d9c6050365115e0aa83e107ba0e4422b445f8c06117c5b8434186de0d0426b411786ca128a089c0bb0226125408b40b3801202ca25bc5e70a1212da27dc39f08560fc21ccc51319890d761cc839306b913e671c8d7115a235542314023804605541f144f58912187a279c36f06ca100a134c26907dd13c628284f489df066426344eb816a06a2097c047008a096c09744e9879e103a07ac78b137225843bf86f3062213a407a899a89d3182c66a44dd86de189a0b0c3cf02c103860a8814d00b5025e2fa878b0f0226e44c7809701c10bae0f282ea88af0ebc02d41b58c7a19040df81b50426115a26dc0b5098d135e1b284d1873e0f72267c39f0b9113363898462899728043fc82a50fdd06963bf89cd12fe00042ff81a51c3618c409984eb0025112e05d8ab50895132602f8324898f005c5a3419d80620672262c09b002e11e439a44c384a600da260c39f16c505ee1e78402815714c41cf837e812f025c055404182f6010225fc36f0c3d12f61c68367081d12ee4e58722896b15d420544b185be188223bc38f0315053e0a7839707e1102e1bd861e87432834193437181f22a1a134c25b1a0907e61dd83de82ab053c0aa805a838b12345b24161871a103a07ec199006a05ac0b08c3d02ee0864112833080b3071414e82b310fe209432984770566209414e887f0ca6071412980fd03f217ec02c826902da05d442288fb09a62fcc2b68371041501660fc85fb0816194c1598825038a03f4258816d02ea211447d824509a62fcc2b68d2f0b960e840fd805907c912c60e2829d12ca21fa205cb7d03f3279c47d41d186ce17f20e2c2a910c503f607e81f904b903f6258819f049a07446f682b30bfa07e40e28263081633d407e44b1860a07e614e887f0566209415a88030552218c04d81f8895b179c07c85f28957252c5aa44298a6210a2254c38d0c8111fe1c8863b05e21742043c087092d11061ce853d08fd0a3e14785cc86830e7c20a42bb873e09841dd82bb082a11041ee8ba3068110560aa814f0829128e1e889368943045400242bf8576364c13082be8887026c221449f815a29ca025c38d19e9001e0038395009512761c7838a80671be401940138df2004a097c6f9025d051e37c814682171be408541ad8df206b2017c6f9005d002e37c800a81171be404540e18df203820abc6f902ad126e37c8c5e810b1be404241098df2042224bc6f912ad012637c804884531be4114448d8df22bd2245c6f916e9121e37c8a30890b1be461b44838df227aa23fc6f919c90e0e37c838288fb1be435544758df21cb2234c6f90cb1014e37c805288cb1be434c44638df21c9a225c6f90cbd03de37c80f686631be459a40e992ce02a423686db0dc61e3c0a0897f0de62bb439c8c03058e34c41fd819301d20cc4612444987020f72137c0a310a609ba223c0a910fd110e113817510a638a213ec27d09e5110615d83bb06e90afe1cf836507ae0aec10382be887f0f441c5443d8766067a21dc37d07a20d12219c2bb1b2501f61f0807d07bd10c61bd8422885f0dec3124429873e174a213c36f080510963118d1f08470f4c1c5442186de188a20dc3df07ba04740aa841580b602c414785d0881310ac0a983dc801704f4005416b8a1605aa0eec5eb03b9044e2f5811287fb12ac24643f78956122a1f2c4ab07c90efe25583be87e3133466e43e9898e33721f1c4cb19b90f862648cdc87bf131466e43dd899e33720a8c15119b905560aa8cdc829b053466e414f829e33721ebc49b19b90f4e23f8cdc87a311f466e415382a633721e7c41b19b90ef62138cdc8777108c66e43b9898233721dbc4bf19b90ed62618cdc87670f8c66e43af87be33721cfc3dd19b90e6e25e8cdc872f128466e4391894633721c7c49d19b9) (ReplayFast.packedGroup 6 0x376110808108720b3c4f388a703c203744f64081810208840018a470102002450a8026818f11341c540819a0e0a5c50b82fb0072000c52382a10bde28f428c808119de229c0a488d704aa00d459e40819a0e0bf40c18bf90c820bec040407781362b1202cc80f0012240a01cc8a70006291c02c8a3d00ee06ac01c82b909520bf4677825506ce279c40388d7006a394a040c081048d00e6254836d059e078402c8a3d000600e402580c707020e2a063c36d059e279c15180770006291c063812b01c201ec10982ff0b9e33bc1c5844b0ece220a063c38d07e101de29a8003148e17bc02b82cf06da04643f7406d8bfa0db450b4059855e000c52382971a0e08840048c4500060abc4f380268007000c126833e8007000c06382b303c5000e453816b04ba07842cd8dbf018e0a7415a82a910f21ff451e81990a16000c03b80590a4605e436d897f098e02d452f806d071505ae31f819f05f202c40c480c7134218fc0cf82f9016206240b583ef00ed0626296814482d7090c52282a9147a18fc17c80b119de031c43c8bd70dd225140b585230b962b8c01d416b8c7e0be40588076818f06240b580770a46031c2b585d307b60cfa063c2010b360e2c1a6816b00ee09b414e83ef03c20ad418c80c714bd08060b580770a46172c2af824b0c7905ae15982b5053a0c6c0588505040201744148b9f02d5080612e84a683c7229c40f407780ee06261548a3c80ef0acc4148259056a01dc48c830501062e7c14e816b114e235a0b5c8830402094c4038bc702d501de33c82b5056620a40f1826900b2005c12c8bf904da0e2c03b8199031214b41ea8b631bda174c2c185a30a9e112c1d48457173e0dd42358d4506861d5c27b4189856620a412c8bf9056a201c0f1826904da0e2c03b819904a6384c00b88d703c200d40c44269853a341a0f1c1e3067d01de12e80771bd9078e12c8bf905660ad4403829d0bf6220c136838b03c637b4134825c84db129432042699052094c5cf89a90dc219840b5883a84b30964131c2b31051096615a825904ba01dc6f682630689096617a888305e633bc12d8adf0dd225141548a3d1336080613d8d071c2507d619b8199040100ae1e988ae80230aa4157802b0022009e13488fa802307d414b8259148e00ac0138011001221fc138890284b3291c136800904b10046008880e84db00ac156882484b30ab415787ee805714a4015834e824312e4002411589660e2a015c3270056045429381f509720cd208ac327004e00ac1578e6f1b16107c14b84050bfa341c1d384e105160ff41b18ba881e71454002402b8bde0abc1938027000a135414b82ad04ea14640798d07005635f418981210686052444181990a1a3632079c52701e6188a015c41f1afa0784015811482cf235c28b891481e712cc455402782ce096420f8275004e0c2416189ec804f03cc01382598552291c07982af02ce0b7467782a904420024622822100120a5c3fa825b0bde0ab428c85fd04b234140d8852304d10966295822082cf0aa4157826d0842285c12c816684db03cc1368221064e009e14b8533083e17f425e838d06d20d8c1f8841301b6009a299c1e102c109b6154853304d914d60f084bc8a670024523452b87de09a2136c2af188a0abc14b87f5101e0ab43f782a90ff2201c4f382c3036230fc23c826c84d309a445a40f38bde0a5c15782a90a5203cc20f852b0a5e0b0c20b452f83c234fa295c5ef0a520abc079841f05522c0c20b45298552291a1a7c5ef069d09165168a3e82cf059c51f41e5848a28fa078c1e501e1149e69a8a3e8a43350c51f41f583ea28fa24fc49f147d147e41b8a3e8423084451f451d8eb228fa044c1e50111146e3e78a3e8a2b29cc51f4083810628fa27eca9b147d093e0f2824e89f3305c51f4239847228fa273c629147d035606a8a3e89cb2f2c51f44b994ea28fa11dc23b147d01360f2804c8967159c51f44a383ca160223fc1e50afd076e0ed8a3e88c315ec51f41fd83fa28fa226c563147d112e2b98a3e873315dc51f42e185c228fa16ec2dd147d09061208a3e85c70b8c51f427d95be388c05a8c5304f907b60188a6280cf179c0cc85090be21dfc4bf878b0d9a261425b80fd03da019c67d844b1c4507b60cc828702ee05bc3248711138d03f607e8e22838300d41cc81c103da18520c2c185147d0e560dc862086a7096c09f41d983b228fa0fbc1f7147d0ba63038c3a85cf14242f385f304b6315c3bf41eb815a05ea0f4c60504b6066456f86e90dda1ad44c78661058a18640f581e9037908de173823706a628fa0b3c2e91a6a188c1e98166846f0b9c4d48a3e80a7014c11b418d831a29821aac98f09f10d2624884e483df34dc51f41c787ae0f8203ec3e100fa06d20cdc0e50d8a25145cd4197873e098420a40858862187a035c25b15160c44187806b010a2a1a08cc30503160a0c23f838f02320e941a2418d87a60dec0d341598dca2bea03fcbd5147d01d600080f51595010e1a488aa802301d4008403b8ada28fa008c80300221fbc23982ad0542066c51e87f50bb60f22008c803038e1ff43fc847303de202c0088db71bee00ea008c5230bde00044088a3d052e1fd40218cef00fe28fc0cb818d1376004203fc52308e6050c11189cf13be1bf437f87030a9e2e24363874f00fe0cb425c835502b1)) (q (ReplayFast.packedGroup 6 0x5d41f9417b9bfa058e001891682a306e41d58926824702a411a408983562e7c2ff80010bc612343ce87a91c6a022430a8bdd1ae20e74231863315ca12444a783e90dfe04ac699411f8a26376400788de821f181439740ed813608cc39140e786fa2b32032c0591179008e16282c703ae03b40b1401b87a2100a007c003001e0f4c530891700462d0c0878a17001e0f4c0688a0314c20f5c22c80e700360ecc0c685c700ca047c20983b502460b6c264406581a2003c1e9806500462d0c0878a1702f6178c50184e714c20a640a881828247219c16984df0db61bcc44e860b058d006e0cb818901a2003c1e98065021e006c09583d700462d0c2f18a171406139c53081830506280c09185f70f16199c27580d2832f0624068817b001e0f4c032810f00360f5c22c80231686285c50185e309ce298420a81e103060a6471d418982f6003c1e9801b01a2298427f80a70829060e09185f70f1626e40c188631c5220920c1c867173e2b4a0bdc00f07a60e7c1eb81f88247027404d8862821f0ef400780d102a6043a032c0d1001e0f4c530806507f60ddc73a4065801e0f4c0018a61122e003c1e98a6101a2280c0118b430bc6285c21082db00ca17d2068c18301a2003c1e98c4a81a3003c0bd83d314c2034450b83771cea100c06f84d681a3048c007818907a6298406888828247003c1e98122831b003c0c5c3d30c3d062600783d70312285c06183bd0825060e0c18189801e0f4c0118a611686000c0b885e3131622d20c1c00f07a6285c0f5817b80462d0c00783d314c2013206dc0db02f502ce246878b019d003e0c6800e810b10ac214823d05e20e5c16c400f801e02cc1c5856f010902ce0118b430ac212fc026c8b5005702cc47d400f800600ac27f804d156e060c12485d30702003a0c1c003009a2adc015882f171613fc01180030666245c1cf8d2e809b00ac27f80230b5a01340c182cb00fa06e41cf84d30415060e1f7804d0056060c41482bb19e1060e27f836f14c201f41a0815199e220a203ec509105101361938249005613fc2d685070372060c2e988d70702069a015c023168601f42b081510bc6364416d804d142e134c015895310cd01963c589b905a6219a026c07d040e054c03e81511b220f3416d8561097e0e1c0118b43077a01941cf814f0162173c2ce805b009a1e12032c56112a60a6c0c4806510aa111c26f856112a61ecc42a40658bc615844a9806510ba02a45e0406580ca02a44b1894715f5062626988fa83070924214415180fa000c228407d800601f4479837b1925022e224838a80fb0ce40118b430bc60e2c1bd842f14c20b6c03e8a1700562984623407d86f6054c1de8448805726941694023809601f42b7849d011600ac011843d0c81022e03e856f0096108a03ec04b010900ae03e840b005501f62b7802b8056012c1c5838f07a601f2015c04b00560e3c19c802b06f2187a015c02b076e18f42df861e8057022c01588b48117060c025808b0012285c0a8843107c5022e0c5808b0441060e0258431036a0f8a015c04b14c212d4015418190b2383c45e41798456245c499870482e3000445d416b88ee2d0a0b1c3830da105861e6821101ba108c31141418332066a08cc48b062d044637f8797021338e4084410f87a6071a048c2550c0a0fca019c22f11321bf44a2898f012235546b78032820b25141aa40ef8286162a074c365032e134206ec37b0a41028e20e84a0811705841e7835f03c1020e2f28501010308ac6654049848210a2018c17104ae36aa016c199046d006e1eb83e28007020406e829d1a0e16b428882a9147a0a740b580dd0006006c016804904a6000c0b5829d055228f42d6851100360374016804900620cac16488ce8093356c445403182d6000c06e829d055228f42d68511003600b46ad85ad0a22000c06e816b053a0aa451e801b005a1a5c3f4810f1232225446f8119014500b640887f5115a203a00dc2a9147a03746db85ad0a2205ac236810f053a000c00d88110f561fec3fa8253010605d471486e3114e1ce43fe8807166e15a40748e1d19dd006e1548a3d01ba36dc2d68511006201240b5813d0b5a144406e82a9147a36dc236810f05660b0428f82db0c4638745cf8e29075a27240c081410dc60fdc34a801b005a198c39c844501a604144598005022203bc0ad864a806305ac09e846d021e0aa451e8017053a33bc26f8c1f06d62d3c59786db0dc6176c00d802d00621a5433180d30ec6022c04186f318f5022e195808b04a101260b5813d0b5a14441548a3d01ba36dc236810f0006148c122856913ca04640ba8e291c3a0c7c4e481810db61b8c67785cb0d2a006c01680310782198c39c80d303fe04143b188b3090a01242328162821f0acc0b58003114e098c2918179106215a44f2861f063e174c2e583a3021e0f920bcc16b056603743f782a9147a16b40bc8d5b0a2105e617d826282d7229c040829d06ce037429782ce823305d44db40dd80ba0ad400185ef082d02062f783510007020400182af1479000e02e800302d620a2001c0810006094c01cc2a31105000e0018a470072037408c817917ca246428f82231352253c37f89ce82f317742ed817901ba00e42368b5a82f302a406e4119810210b408c416b856e020208cccef01ba02042a082a3059e20a4441867d0db1) (ReplayFast.packedGroup 6 0x12e153854f08b6000c07e822107a2058c607804b122d058e00780fd04420f44135412597de245a07ec0a10a9e116c00780030b5a058c01d8171054a061c49588cd024a2374417809d1bce1ba436280fd052222220c3c5e90a9e116c2fb82830efe1e2c40788cf11be25fc366883101fa0a4444541718142153c22d800f00060ccc0b88c0f0a0e237a0b8c003054a20ba0b1c0a10006058c053891682c702842f4854f08b6003c0b18283123102860fd8171030e003c12e854f08b6000c050425d875a081c0b5838a83f700641d6800f073e09842e8827b0a0905c61f782a705220a9400c83ad0a9e116c007800302e217441e183b907660edc0fd844d05c60c94119825d0bd609c4407892b1062237c1b0889706862ea2138cc0f02c507ee1d6811f801e047a0b8c00f0a0a0eb408fc5470945028648c8c0f122d01962a382be80330eb42a2843f0142019415282910a8a160c1d68003003223cc43e8823096e0aea00cc2210a8a0eb40078003023e0064138803b122d006611085ad00ca0a9c08f8125013a0a94001882f0522222422a8453014216fc2e085450a9e116c0b881fb03fe084c107801906420b446778ceb1bce1ba200cc8cd03120c9446e82e31bce006437486c5090d05c62d68125013a000c0d08155031206642f688dd03c200d4123841903ae02d4677825b1a2d047e0508065054e0a94148830b0b06153c15d85e5023e02740b888170a1217c4183878082e312dc510411f899612dc3fa40a180ca0a9c15282910b7e15142de8583075a116c0078003101e24ac467889711160ae441883d10bce1054110809d0312237c08f8c090f161e044af80a1123200bc01d40658a8a160c1d6800f0006019414a82ab087e05c445e892b057200540bd417180ca16fc2a283ad00060af4479817108a6068407083bd07e10af603282bb0bca0aac1d6854f08b6003c2478453057a068406582cb15050af64a480150a12280215dc54f08b60af2032c545075a153c22d800f07160f4411082bb055a0194075c17b0bca153c07542ad942e002415642bf875a10fa15ecc0f02f50aee00185ad024a002445d42b9906212dc44542ad981e22f2150c453049108ce119822d00b50a36298839f13f10a0e2ff8bf084fb0684121427b840e09c61f784a284db0eb422e4269925633bc0f4882e84bb2224607888a84b328dc2fa41278262049c219414584c2051212bc3cf039e104a128c261099d092e0bc8244824f049c125424d86ce10442488d53039d04761cf84d70a620f7c08e807105e22d3413f40878e0e021a125c62b077d07ee31581fa849318f45a142478c822d0a122c63f1685090e3218b42847b0e445a1423785fe2d0a11ac301168508ce17c8b42845b0bdc5a1421d86062d0a105c4a5168507ae1468b4283af0bcc5a141bf85ea2d0a0d0c5a31685063e2cd8b4282f709745a1417985fa2d0a0bac5ad02f1057e2f6827c80d3144c034413580220af2083c5eb026902ce059800081df11b408340d1857e0aea065c42b05b103262f484f080f317fc31840778002068200ec1eb0001003600e800c80af0f4c501404b80061002019ccf102f5005600a8220803f17bc00f400780ba20f448b8077061600cc02580d1107a00045a18009044212fc00380f100ae0dbc0ba841f00f21b843308cff0942235a03cc83d00022d0c02b8033034e001a03bc03300960c2c0688914809720f40008b4300ae00cc003809b01dd00ce02e80cb009620f40008b4300ae245c3ec88c7000600cc48a404b819601dc02589150fb2231c0eb407786160324132883d00022d0c02b81ab01960874004822102be01e403b404b80ee20f40008b43001208840018917031e012c19d418f81ce14cc23b4077907a063c0008b430012088403b81bf122e039c29983ee831f063c03bc077194d063e10e80090442000c105822d11b6063c48a422d907a00045a180090442107c001822d05862452116c34d001214cc110421d907a323a105c83d0416323a0ebc83d00022d0c02b81d71855082e0048221083e20f40008009044202345a1805718561bf45118df68197246441e892b00120884065841f09c217f20dfc41f0809032e065883d1256002411081bf031e237a0dfc0090442116c41e892b0006249c0008b4300ae145c1be83d109b1032e41e892b0012032c1104071871e2d0a003c00904420324119800719520e6450b80011686015c0d5800704ca0c2c369891718561bfc34e815f1a62235c21a807082bf107c0df82b8800f001c1c5846109e9001e1058233000e33ba092c80d0006202a003ca17096612fc0008b4300ae026c0a1853b14b6266c117822d043a1b8c4a786ff024a001c46680031195001e5768cc10136001c238815e846720f450b420b85c208241c584b303a908262448520836f0fbc46387d9002608240db814314a508060528095092d041e04e813d020d07e651e8771044107ae2f18682834b06945a141bb8bca14240dd41e384460f1a0ecc20503af041437e41a583b22a3a08bc0010bc606942fa40e7822e0d9426980e70715073e1c68b42839b0a7c44141c78e8a06d64998b92834f026c714419f91f6003c60d8bc510cd066e0628326832f088c32e8d76831b33dc31840458bb6177c08382c5008a073c0e6833080370ddc00d418987760f5c1f841838bfe)))) (q (q (q (ReplayFast.packedGroup 6 0x9c403813b04560c5c37e898f0e021ac403b841f0bfa13fc02c89191b1609d4311409784ae052c0e7836f1cf6036c1b483e280b32e140e481df04ae26b40e783c301b60f8a025c005055e245a021c005052e245a002c30b000a009c06380050616009c008829501f9001604b88070096010c0088005039e082c0498919014601641ec885680b306e430f40058096025c403813b008600145a08979014e01644d34005812e201c09d808d000a027c20e8b9303c2029c7068418813f04ec20980b50aba034a04bc04303e5012e021813703e6201a021c04307a20df41c5804b0a9604a2025c04306de027a021c09300862462008c0ad0022245c0508611012e227405b8293009502de04b889d015a06ac0508011122e231c3ec8293110618140358a8b02121404085879c812f028405686b9012e004448b832709f200142f288070276024c4bd831109fe24cc053896104820e7c1b280b7030a005408e83fe815b025c008891701420c2c05680f5113a0b7409a849f0e8903d61b88882815b0a544038011122e20a44b780cf0d01025e1858027052a0c2c01380c70022245c44185e70bea1e2c4b0830b009a004448b80a10442025c056889d05ba06944418915061e0c4410b814301d62b743bf878112fe263c02d8adf0bba26c202dc17b040e05ac122838b046a016a075c1ab09fe33c403e839f02f61742056c8830bce245430887d900d6012c545869f05ce13fc678830f073e05ec19440978616009c05086110022245c04b889d015a012c28780c7855620a2056c097113a02841858027044211e4527879d12c20a7c61f8828812f0c2c02682dd015a220c0bc8096815b0c2c0138011122e179c05088c70fb20aac0d68b81105102860088917061624640f789150142009c14a82ab110620a41fc85e719990286050891903de24540088917015a201c06388290526138c44140c7900e04ec65c89168143048448c409789fa1d1203fc8c7012e220c09980f9113a081c122816b046a08dc03f4097918e04cc103824902d6039c11e807f8716016e03f805a81031e5c27f84ba80f708f412340758bc60d84257834709261332015c233005501660bd8248801305240048221122e220c00180770ece0c240b3404b923212b4441402b82f6091200ec919003a012c43381010055014617080508057003c0d880010bc6003c4d385f30f1625840158007142e0ddc1b780f5113a24c403a80048097000400e85e3005601641b2800f06de06c40258867000a01d4040800100560d94007836f000a01d460d8829012e023403d409789e600aa03dc007142e289c4b181cc80eb0b8428d8d39011a06d457c85dd0ee62e4a02cc01d10ce000456b81e68097219c03a889c803b007448c800100b2012c37f89cb0202003c1ab40598002178c02c8bab001d016600085e3134e26240d1802b00b201ec104838a80f712cc26e405980560dbc00089a7070a32ec1bb85f912de285a028c20903aa348c08a404b99a60c3c007822b0361007648c801d0202000400781c7001e06c402582df034622741158a11064d012e028802b015a285c09d804a80a30144002401d9232016450b807b0f1625844cf807b0f0e1ac4414801d0056000400784dd183624542a7822f0b6e1624193407b800217e4032c07d064d007602c8a1705be068c510813b1a661bec37f89cd1396227400e8491005600042fc807d086501660158437015a109c0158437015a34e400085e3024e01f44c4404b8002178c4bd403b8b96005600a826c803300ec0e98124802b00ec092854f08b6303c00c803b07a20054229800f120622f4025815309f5012e01d81250a9e116c607801907a200ec0078015117a049400788df0076178c22d804b10de02a43728c09056220c200cc3d1024a00ec2a7845b001e16b400c8059055a303c0258919012e0fba00cc3d1007604942a7845b001e006402ccc0f1205006601d81250a9e116c00782ad00b2203c5e887f30032028403d828d018e01f45f74059873e00ec092854f08b6019407585d1047e0162075cc0f001e149448c4065824a00ec2a7845b181e11542f1800f003221bc0328213041e38ac4dc88a105aa2292032c39f00b305540c4403b824a003c01d81590342058c22983d101960194075805880cb056401d816307a204940078019073e0604032818882c705642e085bd098200ea0acc2a104d90546121823d016103f644181971169039e10e824480cb055411680fc80770eb4032855f07160a840328125001e16b400c817b012e00ec2af83ad07160f44110409791be0544073886e807704940bd85e50032019401d815911821f2404b4159824a153c28385e5177d0196092800f00ca246446b88fb13fa00640bd886715f6048c3c04097812e21720a5c1cf09d104a60e78248824b000c647411f83ae091a07ec39b04fa0552073c45b07a2240c0548158818f157c1d68019018e012c0a58242818f00641d6800f073e031c29285d1047e05540c4848e80f70e7c00c80e70a4a1744058807b02520eec1f840e780320a34050800301ce01f448b40e780320a3407381d71052003c48c80e700320a9c148828d01420eb400780fd089a0a841c540fd8006116c07e875b03d222443fb87bf00cd039e001854f08b6003c0928918818f039c1e883ad023e031a07ec2691111) (ReplayFast.packedGroup 6 0x11c022400983160024441800d0c420f3416d889d195223ec002886706a6245c46387d9132e1b6c37182b50de6198c403812f01dd0036310861f08a60c6412340098c42001443382db113a095430f848111f602a4004800b853a245a004c0050f66219a002c0230016246400288b50012015c172821101ba0e2a004c00b1232008c0f78009122e008c0058919122a00841fc8829001a201c09e8005116a231c3ec8291110600643c586670d9a1d1404c826502b612e404680f715e2087c0ca80b902fe06f200cc0090032245a011c005116a0c9c0048917118e1f6401088290046220c1538067100d008e00282911169008600282a51169006660d8adc80230e8448a400d800a0a9c45a400b800a22d400582a7100d002e0048917000a22d415280650012245c00288b50522220c2f382a51052002c18d831d0632003400c85ff0e461dfc3c489cd0d6601e431985830922008448a809700c61dcc0ee88fb0022227402f82ef004610ec1f1402390520f0c1d7807311ae14e401a835b0686097c0b4816503ed00860048917000a22d414888830bce00642ff800b0e461dfc4e68633092201e42c1800d063a0c6c01080230766017c083889c80470f8c00a85ce8043002448b88fb100200660068005116a002c18e831b054a20a414888830012245c11981cf0042245404f83b307c600642e74021800a22d414888830012245c00581d7113a096c00685e7054a20a45c0877f12fe0a1405a8257021e23ea006c00b000a22d414888830046002448b8005116a0a444418a870f02263c3c586cd0cce1dfc4e687890bce0a9441488c70fb217fc08980791172008448a82e9081e34b4231896b1bd2067433a8193001900860048917000a22d414888830bce17fc0058a870efe2734319849100f2160c3c4874f0d6626144bf831b054a20a42d6802111f611ac606854f0a7a173c2e583c3005e0dcc0af8260805f245c41488c711ae09cc01a835d00e900860048917000a22d414888830bce17fc0058a870efe2734319849100f21e2c08987890e9e1acc3c0898f0d9a0c6c1528829118e1f6402988d7006a00bc03d81c1113a06640ca805f028e01842a9802102e62fba029c98512fe10740af8432801702b4005402f950e1e24359878b0d9a199c3bf811305c625242a7802f00a602345834053950e1e243a7878b0d9a1dfc4e6897f02260b8c2f3840708b609e40b6806f04ce331c029402f806a0cb41068dd506b207f40b680688017001445a800b005e14141718009122e0a4444185e7064a17dc3c58667000a22d409582a51052016446b80351602035c046809d016a23ec1e784030736104a02cc005116a0a9441482911106002448b839f077601dc00a844d08960f7c1eb838a805f01642a98559005e021c44e4059800a22d41488883005e0162043c009122e001445a82911106179c2fb878b0d9a199c3bf82a51052181446387d9010e1dfc379825b0ef2113c163408792fe2bcc5af825b0906118c0f68225164e05bc0bb80b9010e06ba03dc6050bce231c3ec8a870fa6117c60a877f0f1611bc2a9897f0cce1b345af85e708c601ec10c8195050e2c9a03dc5e700f61ca45708483092e02e46f4407b844a117c241402f8012245c00288b50522220c1528829001602843918781131e1dfc4e6897f00f6154c2ac878b0bfe0b5c2d685e7118e1f6401781ff047e0c940958d7108c6023c112818d0906066405d8280811f1b343338ae1164e023c07b402f815a028c0048917000a22d41488883054a20a400580a10e461e044c7878b0d9a01ec2a9855905ae231c3ec8155064a085c3948ae116e635c422d849707c6023c1cf802f11ad02b60048917000a22d41488883054a20a40058e210141028e0048917000a22d41488883054a20a400580a10e461dfc4e685ff0012245c00288b50522220c2f3888e8143002448b8245013f160c25b817a80f700244a489168017028400288b5054a20a400489170522220c2f3891517021e243a788c70fb201ec239800b092a353447d88d70922091c062843280f7001445a807b064605540ff8005116a0b8c0048917054a20a41488883013e069444e82e70145027e00288b505c60a944148009122e0a444418611013d01ee00288b505c60a944148009122e0a444418915064a08e40cd807a814707ac12240a1922a001445a82a51052089c00489170522220c2f38b810f0e1ac45c285b70b06025c122409f81e609dc3a2809f0022227204fc18503b603ec0fb83b10af9025e2ff8005116a002448b829111062e140e14063800a22d415288290012245c1488883122a231c3ec85e717021e044c78a510bfe179c23c809d0bea303c3bf878b0f0215442aa89cd0cce1ab44af812d021a0fd4534847502721a8c06c83eb00c6040a03bc39f077603440a784b701622ca202cc89d0012245c2f38009182a245a025c50901d233c2021cc1b0a1203ac0bd8150804f388448b40238012245c2f38005116a075c0d9889c8023096c2f185ff118e245460d8b81103a070c3bf81930aa2155437980228013001415488b4800b004400289170006245411580010616010c0258807004e04ec18b86fd0e02263c3588077083e17f427f80591232025c04f845b09021224004838b19de151c258409f80220014000891700062454021804b0616)) (q (ReplayFast.packedGroup 6 0xcc01a88fb1a320a2c007889d15e62d7c24c8157019a11a2007c503001600b4007403588f226ca008c829000a219c0048919118e1f6445a8007100e0044028891700a6245401a8b9f00ae00cc03e842b073e05ec128801507ba039c07040578446005c2f987050f161e044dc898f1c5203fc6d140358fb2231c002886700122464028891700a624540038807002e00d402b85f301d608ec06a823d0195015e00288670012246400388070f02048c47d80c304ad00d63ec88c7000a219c004891900a6245400b8cf10be61e0409188fb006a002448c817b00fd014e34781050f0101460028867000e0a8c4034011916a20a400288670012246446387d91106014448a8003122e03f4008889d002601f4075823b00b501461178111020a253c37e8ad11cc60462023c007053e201a022c00510ce002448c88c70fb2045c45a4039800a219c4418253001224644148b9f1736060c4a289150f02000c48b80fd15522f4c391845b009623ea01ac1e10295006e1ee83e108920ecc038801b071500be0418326803b00144338253173600a436d894511ae25fc3c080cf065e136c098401b831e08cc1224011801203d448c400f83ae091c192823d0471002600488b5000a003c01781f90036184400e8867000e201c01a8915008a00e444182eb0286092c0bd81bb002101166918394807300bc00d8009116a00140078867118e1f6401c821b002e17d43ff878b12c226e4679822912c900e60078009116a0014017814310ce005c51c4035805e006c00488b5000a219c00785ef002e050c0ba8326805f002445a8917000a219c00388070072002445a8917003600144338007100e094c63e83e680230a7c414400f801222d40028867000e201c01a8829039a00d44148009116a0014017801b001e24544338007100e231c3ec801309fe0f64280842b007a081c00888fb097e03c423f827f074a0dfa008c00510ce265c4a28781002100d600488b5000a00bc00d800f122a219c00b81e2805f002445a801b001e24540028867000e201c48b82b7054620a45cf8883051200bc10382eb084900be00288670c22002445a801d000e201c48b82a31106094c03684ff00360adc5cf800f049e20a41b68915045626a414486e10cc21b540728191040e10c430f854f08fe07c41d281cb07ba038411b81eb0429006e00488b5000a00bc00d81f90286184400e8867002e011448a86d31952187c244838b031e00d41208c490b9500d600488b5000a00bc00d81f9006a22740a18867000e201c00b8829008e220c4bd807d062a33c2023c2e7036d01160028867001222d400d802f000e201c0238829039a001443388c70fb201140094047802e08144bb8b80806b0014017801b00a207e200dc611001222d400e800510ce001c403803511f60dbc1bb801a808b14041934035806a20a400488b5000a219c0038807039a001443380a90cb600ba01ac00510ce02a41f6800f122a184400488b5003a00bc00b8b81183608bc0cf87871826220c358889d02f2092c17084e50b0610c454b402f8c22002445a801d000a219c0038807122e000c48a802f028600d447d82a308720adc44185fd105213fc102822f0df61c04381897f0d621d3c022889d0db20cf446b83cb0dbe34a42a785830c3e0d241244045922e00bc01a805111f500d600488b5000a219c003880707ce11b400288670152000c48a8b59040900be48b8003122a184400488b5003a00144338007100e0adc151836d1052220c117802f0442265c36d894f12fe1bfc01a889d0db20c3409582070862187c1f08461006f01c41c5403585c2075428e8d1f0966108a017c00510ce002445a8007100e245c1b68611003a0dbc00dc4bf096611841c5801b00e2037c1f040258562201a004c009004a0a644414025804a00bc40380050986219a017c2b1001100b60f58154804b0024006c2b3122d002e0eb8244801300144338017105200240058807001a0194011c5f70f1626e40d3400d922e003433c4019800620a418982cd006500364148009122e000c48a82270016201c0028867173e00342218018801b0014433825300062454414880711f6384c13788d7059a0c4c68a400b9052002c0328009001a008614d8882801b00141018866801300240028867002e0f3425984610716348c47d800d1c26008403285f11a3a1b92010c829000a219c0068807079a002425984610716348c70988fb122e188c0b0845b08a62cbc34a80251a6202d446b82cd035231b2006c005079a002425984610716348c47d88670536220c129813f00170ad448b4009800a219c00b800900163874108889d001a20a457189450f0201942f9400d800a219c70e889d04aa002c1588037100d002e48b82b5000a219c48b8e1d113a0954004861f0c420844001891507120e1c403800d07ee008400588d6804300144338003122a0b3414e888303a213b427f802d10510036403891700120844006801991ae10d414e88830612000c48a800510ce17f407184ff028220a2006c00510ce000c48a82110017110c131400980120e2c00584f511f5002e00688831c3a22740058005015e219a006c00510ce00241c58e1d113a09540548d1f0c3e0f3422d837b001a1ecc48b400d800a219c05488c7132e1b6c37182b50de62bb43318739100e04f401280ef14fa) (ReplayFast.packedGroup 5 0x201a01ac8830016008c1588044805b002c00680448047002c4418045001224640028867118e1f644148023005a245c5e9805311f62454282839f005e012c2048bc30136201a017c39f08b60f445ee808116c500b60058009123217fc0028867002e231c3ec8003122a0f2408288fb0dd21d5c3d1830909de032405a83430499008e00288290016220c00489190bfe219c00b88c70fb200cc00889170386014c391877f0f0227344c78bdd1ae200562208078802300140058883008a002448c85ff10ce0f2415a88fb100e107c02788410db5002e0058011002a006e14c88b4802b00440058005008e219a009c917000a002448c8867002e17d43c0898f0f16258446387d902122452008c883000a219c00889170026196c45a800b000a219c04d8024802700144338007100e004448b800b003623ec1bb8023005a004c1cf81cf010a00541ef4013918e001443387d90022245c00980a70d0100b60178914804700144338007100e006c47d83770016008c0168049007a005408e80aa805b008c46b802d039e091a016c011122e231c3ec80091232002c0d585ad00d622740028867046e004c283805a8047001443380091232002c0d588c70fb22454088894f0dd6258c4b28095014a05f40ae8716803700144338011122e00245e989188023002c00882b3116900460028867001f001c46c400b800a219c00b88290022002c0df800f122e010c00d829b0046201a00dc8c7000a219c00489191052003c48b87d900a62454008800b037e010c14d8807098a23ec0148365073e091c00d80710342063c0aa838b06fa022a014c00510ce026c463800912321f640298915002e235c604878b1372199c1698b0102560792007c00b053a0042005c0111052002448c800510ce231c3ec88830016245c5e988fb001e0d940298915013e0e7c00d811b073e098412880150835006e28285cf002a1134225803707bd003e4418829000a219c005891704a6235c00d88070052003a00dc017009e25143c08c08801f220c414800912320014433800b122e2f4c47d837700220c2c50288c70fb2014c48a809f0a0a006c1e88bf700760e2c13982068017000c48a800510ce220c00888290012246446387d9020a1dbc0078b9f17362e141138091129e22743cb800b00aa160c47d85b709fe3462007c829000a219c00189150fb2231c0048919020a1ba44418011056a201c007802d11f60c2427780b504ad00b6002886700122464027894f0f2e294444e81cf023d003e00489190006245400288671106004415a8807009e253c3cb8d551ae2231c71c847d0eca11d441487d9020a1dbc374801711ae))) (q (q (ReplayFast.packedGroup 4 0x2448c800103b224540018917028611cc00b88d7006602fc22f803116d6096430083c50401000600880130016002448c800510ce231c3ec88290002001c48b8053122a006c403840d11f600540d3894f128a1e5c3c08bdd0e46116c0254015802a001443380091232002c4148007122e006c403840d11f60d9446387d900a624541cf80010bfe005c282802f07be012c2488723129203b43bf84670882352a00dc829005a0002003c037000300540048919001617fc0028867002e231c3ec88b5009a001c00080b3091a008c1b2880700a61e743d484ff18362aac5ee8e351ae20e7c2a78089088218bc24883e9029a038406a828e802b004401480138036002c0048919000a219c00b88c70fb2000405e8b730ffe1dfc3c5878108f6119c4e689b9131e2aac00980151b12118c0208ae4802b16b400a4013800a219c0058007003e004a014c00b000a219c46387d9105200cc01188b5005200d440381a7128a00dc3c08723122d00a63ec88c7000a219c00588290066008c45a8011006a201c04d8037122e2be412a889d05da00a201bc29d002100d63ec88c7000a219c00588290066008c45a802d85360042011c017038a0002008c883000a219c0088917006e220c00580450562008c01c800a8047008c441800510ce00b401a80378986) (ReplayFast.packedGroup 3 0x1c463800510ce002448c88290006245c3ec8053122a00043b888fb013e007428280c1028a00aa005c007118e00144338009123220a400189170fb2014c48a800108e6005c46b80330bee12ac36e845f16e22dac0188789113a141430082010e9e075c281832502560d2a001c00700060a74003882900122464000800510ce220c12982b5100e00640278d5b0db623ec20f81f48007000c48a8829001224640008473000a219c46b800b100e04f4118400b856a001e463800510ce005c0048919000220a445a87d903b224540018917000e0d340a18473007e2d1422f8b7104b218041c9849a800f1f64463800510ce)) (q (ReplayFast.packedGroup 1 0x246400088b5000e024c48b400780060014433800f1169000e00489190002001c0018026800f001c0048919000200144338003122e369440380210016) (ReplayFast.packedGroup 0 0x2e80070006003400380050012246443380030002369401240078012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305422 : (runProg 6 (evenMask 217) (s2305422,get4 s2305422 0) p2305422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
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
  intro h14 h28 h30 h31 h43 h44 h50 h58 h64 h66 h73 h92 h107 h113 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3950,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1132 7),(R Z2165 u105 105),(R u57 Z3110 57)⟩,⟨⟨Z386,Z4043,Z386,Z386⟩,(R (R Z1362 u28 28) u31 31),Z2361,Z3395⟩,⟨⟨(R (R u14 Z673 14) u30 30),Z4137,(R (R u14 Z673 14) u30 30),(R (R u14 Z673 14) u30 30)⟩,Z1595,Z2652,Z3617⟩,⟨Z892,(R u37 Z1885 37),Z2804,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3988,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1191,(R u107 Z2253 107),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z455,Z4061,Z455,Z455⟩,(R u92 Z1429 92),(R u107 Z2415 107),Z3446⟩,⟨⟨(R u71 Z745 71),Z4160,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u92 Z1644 92),Z2682,Z3660⟩,⟨Z940,(R u101 Z1932 101),Z2839,Z3881⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4006,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1221,Z2269,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R u107 Z526 107),Z4079,(R u107 Z526 107),(R u107 Z526 107)⟩,Z1447,Z2476,Z3506⟩,⟨(R u14 Z773 14),(R (R Z1763 u66 66) u97 97),(R u37 Z2716 37),Z3753⟩,⟨(R Z995 u28 28),(R u101 (R u71 Z2000 71) 101),Z2889,Z3908⟩⟩,⟨⟨⟨Z334,Z4024,Z334,Z334⟩,(R u57 Z1253 57),(R u14 Z2333 14),Z3335⟩,⟨⟨(R u92 Z588 92),Z4114,(R u92 Z588 92),(R u92 Z588 92)⟩,Z1535,(R u113 Z2570 113),Z3568⟩,⟨(R u1 Z823 1),Z1846,Z2781,Z3811⟩,⟨(R Z1072 u69 69),Z2056,(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3955,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u71 Z1163 71),(R Z2169 u122 122),(R u57 Z3117 57)⟩,⟨⟨(R u1 Z398 1),Z4047,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1366 u28 28) u31 31),Z2372,Z3422⟩,⟨⟨Z705,Z4148,Z705,Z705⟩,Z1603,Z2656,Z3632⟩,⟨Z901,(R u101 Z1901 101),Z2811,Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3993 u50 50),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1196,(R u107 Z2257 107),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u14 Z459 14),Z4065,(R u14 Z459 14),(R u14 Z459 14)⟩,(R u92 Z1433 92),Z2432,Z3454⟩,⟨⟨(R u71 Z751 71),Z4164,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u37 (R u1 Z1672 1) 37),Z2687,Z3666⟩,⟨Z964,(R u101 Z1937 101),Z2855,Z3886⟩⟩,⟨⟨⟨(R u14 Z267 14),(R Z4011 u50 50),(R u14 Z267 14),(R u14 Z267 14)⟩,Z1226,(R u37 Z2281 37),Z3319⟩,⟨⟨Z546,Z4093,Z546,Z546⟩,(R Z1472 u30 30),(R Z2484 u128 128),Z3512⟩,⟨Z777,(R u107 Z1799 107),(R u101 Z2736 101),Z3758⟩,⟨Z1019,Z2026,(R Z2906 u128 128),Z3915⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4029,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2340,Z3351⟩,⟨⟨(R u14 Z602 14),(R Z4121 u50 50),(R u14 Z602 14),(R u14 Z602 14)⟩,Z1544,Z2594,Z3574⟩,⟨(R u65 Z849 65),Z1850,Z2790,Z3823⟩,⟨Z1080,(R u57 Z2070 57),(R u57 Z3010 57),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3959,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u71 Z1172 71),(R u107 (R Z2218 u105 105) 107),Z3158⟩,⟨⟨Z443,Z4051,Z443,Z443⟩,(R u92 Z1421 92),Z2382,Z3428⟩,⟨⟨(R u7 Z716 7),Z4152,(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z2666,Z3644⟩,⟨Z917,(R u37 Z1907 37),Z2819,Z3873⟩⟩,⟨⟨⟨Z158,Z3997,Z158,Z158⟩,Z1201,Z2261,(R (R Z3233 u31 31) u64 64)⟩,⟨⟨(R (R (R Z488 u66 66) u73 73) u78 78),Z4070,(R (R (R Z488 u66 66) u73 73) u78 78),(R (R (R Z488 u66 66) u73 73) u78 78)⟩,(R u92 Z1437 92),(R Z2457 u44 44),Z3467⟩,⟨(R u14 Z762 14),Z1727,Z2692,Z3690⟩,⟨Z976,(R u101 Z1941 101),Z2863,Z3900⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4015,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1234,(R u37 Z2296 37),Z3324⟩,⟨⟨(R Z567 u28 28),Z4103,(R Z567 u28 28),(R Z567 u28 28)⟩,(R Z1497 u125 125),(R u121 (R u113 Z2516 113) 121),Z3524⟩,⟨Z802,Z1828,Z2755,Z3763⟩,⟨Z1032,Z2031,(R Z2910 u128 128),Z3921⟩⟩,⟨⟨⟨Z360,Z4033,Z360,Z360⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u14 Z2344 14),Z3375⟩,⟨⟨(R (R (R Z646 u69 69) u73 73) u78 78),Z4126,(R (R (R Z646 u69 69) u73 73) u78 78),(R (R (R Z646 u69 69) u73 73) u78 78)⟩,Z1582,(R Z2616 u49 49),Z3579⟩,⟨Z866,Z1855,Z2794,Z3829⟩,⟨(R Z1098 u30 30),Z2135,(R (R (R Z3073 u44 44) u58 58) u64 64),Z3941⟩⟩⟩,⟨⟨⟨⟨Z88,Z3983,Z88,Z88⟩,Z1183,(R (R u107 (R Z2222 u105 105) 107) u123 123),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u14 Z451 14),Z4056,(R u14 Z451 14),(R u14 Z451 14)⟩,(R u92 Z1425 92),(R Z2408 u43 43),Z3436⟩,⟨⟨(R u71 Z736 71),(R Z4156 u50 50),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u92 Z1633 92),Z2678,Z3653⟩,⟨Z926,(R u37 Z1911 37),Z2832,Z3877⟩⟩,⟨⟨⟨Z185,Z4001,Z185,Z185⟩,Z1210,Z2265,(R Z3237 u31 31)⟩,⟨⟨Z496,Z4075,Z496,Z496⟩,(R u92 Z1441 92),(R (R Z2461 u44 44) u64 64),Z3488⟩,⟨(R u14 Z769 14),Z1752,Z2699,Z3713⟩,⟨Z986,(R u37 (R u7 Z1974 7) 37),(R Z2884 u64 64),Z3904⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4019,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1245 57),(R (R Z2325 u105 105) u125 125),Z3328⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4109,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1528,(R u121 (R u113 Z2529 113) 121),Z3550⟩,⟨(R Z810 u78 78),(R Z1842 u44 44),Z2773,Z3787⟩,⟨Z1051,Z2052,(R u57 Z2922 57),(R Z3927 u50 50)⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4038,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z1339 u89 89) u122 122),(R u14 Z2348 14),Z3385⟩,⟨⟨(R u14 Z656 14),Z4133,(R u14 Z656 14),(R u14 Z656 14)⟩,Z1589,(R u113 Z2623 113),Z3613⟩,⟨Z878,Z1867,Z2798,Z3833⟩,⟨Z1124,(R Z2142 u58 58),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3951,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1135 7),(R (R Z2166 u105 105) u122 122),(R u57 Z3111 57)⟩,⟨⟨(R u1 Z389 1),(R Z4044 u50 50),(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1363 u28 28) u31 31),Z2366,Z3397⟩,⟨⟨(R u14 Z674 14),Z4138,(R u14 Z674 14),(R u14 Z674 14)⟩,Z1597,Z2653,Z3618⟩,⟨Z894,(R u37 (R Z1888 u5 5) 37),Z2806,Z3860⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3989,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1193,(R u107 Z2254 107),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z456,Z4062,Z456,Z456⟩,(R u92 Z1430 92),Z2418,Z3449⟩,⟨⟨(R u71 Z746 71),Z4161,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u92 Z1649 92),Z2684,Z3661⟩,⟨Z943,(R u101 Z1933 101),Z2841,Z3882⟩⟩,⟨⟨⟨Z247,Z4007,Z247,Z247⟩,Z1222,Z2275,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u107 Z529 107),Z4085,(R u107 Z529 107),(R u107 Z529 107)⟩,(R (R Z1468 u30 30) u31 31),Z2479,Z3508⟩,⟨(R u14 Z774 14),Z1765,(R Z2722 u49 49),Z3754⟩,⟨(R Z996 u28 28),Z2011,Z2891,Z3909⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4025,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u57 Z1254 57),Z2335,Z3337⟩,⟨⟨(R u92 Z589 92),Z4115,(R u92 Z589 92),(R u92 Z589 92)⟩,Z1537,(R u113 Z2573 113),Z3569⟩,⟨(R Z833 u49 49),Z1847,Z2783,Z3816⟩,⟨(R Z1075 u69 69),Z2057,(R u57 Z3000 57),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3956,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1165 71),(R u107 Z2201 107),(R u57 Z3118 57)⟩,⟨⟨Z410,Z4048,Z410,Z410⟩,(R u92 Z1372 92),(R Z2377 u78 78),Z3424⟩,⟨⟨(R u7 Z707 7),Z4149,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1606,Z2657,Z3633⟩,⟨Z905,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2813,Z3864⟩⟩,⟨⟨⟨Z141,Z3994,Z141,Z141⟩,Z1197,(R u107 Z2258 107),Z3211⟩,⟨⟨Z460,Z4067,Z460,Z460⟩,(R u92 Z1434 92),Z2435,Z3456⟩,⟨⟨Z758,Z4165,Z758,Z758⟩,(R u37 (R u1 Z1677 1) 37),Z2688,Z3668⟩,⟨Z970,(R u101 Z1938 101),Z2858,Z3895⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4012,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1227,(R u37 Z2285 37),Z3321⟩,⟨⟨Z547,Z4095,Z547,Z547⟩,Z1476,(R Z2485 u128 128),Z3514⟩,⟨Z778,(R Z1814 u97 97),(R u113 (R u101 Z2738 101) 113),Z3759⟩,⟨Z1023,Z2028,(R Z2907 u128 128),Z3916⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4030,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2341,Z3359⟩,⟨⟨(R u14 Z605 14),Z4122,(R u14 Z605 14),(R u14 Z605 14)⟩,(R Z1547 u78 78),Z2601,Z3575⟩,⟨(R u113 (R u65 Z856 65) 113),Z1851,Z2791,Z3824⟩,⟨Z1083,(R u57 Z2074 57),(R u57 Z3012 57),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3980,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u71 Z1175 71),(R (R u107 (R Z2219 u105 105) 107) u123 123),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z444,Z4053,Z444,Z444⟩,(R u92 Z1422 92),Z2385,Z3432⟩,⟨⟨(R u7 Z720 7),(R Z4153 u50 50),(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R (R Z1630 u30 30) u31 31) u64 64),Z2667,Z3645⟩,⟨Z919,(R u37 Z1908 37),Z2821,Z3874⟩⟩,⟨⟨⟨Z159,Z3998,Z159,Z159⟩,Z1202,Z2262,(R (R Z3234 u31 31) u64 64)⟩,⟨⟨(R (R (R Z491 u66 66) u73 73) u78 78),Z4072,(R (R (R Z491 u66 66) u73 73) u78 78),(R (R (R Z491 u66 66) u73 73) u78 78)⟩,(R u92 Z1438 92),(R (R Z2458 u44 44) u64 64),Z3477⟩,⟨Z764,(R Z1735 u50 50),Z2693,Z3707⟩,⟨Z977,(R u37 (R u7 Z1962 7) 37),Z2866,Z3901⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4016,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u57 Z1239 57),(R u101 Z2304 101),Z3325⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4105,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R (R Z1498 u89 89) u125 125),(R u121 (R u113 Z2519 113) 121),Z3528⟩,⟨Z803,Z1830,Z2762,Z3764⟩,⟨Z1038,Z2034,(R Z2911 u128 128),Z3922⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4034,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u92 Z1325 92),(R u14 Z2345 14),Z3380⟩,⟨⟨(R (R (R Z647 u69 69) u73 73) u78 78),Z4127,(R (R (R Z647 u69 69) u73 73) u78 78),(R (R (R Z647 u69 69) u73 73) u78 78)⟩,Z1583,(R Z2618 u49 49),Z3589⟩,⟨Z869,Z1861,Z2795,Z3830⟩,⟨(R Z1102 u30 30),(R (R Z2138 u44 44) u58 58),(R (R (R Z3074 u28 28) u58 58) u64 64),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3984,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1184,(R u107 Z2250 107),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u14 Z452 14),Z4058,(R u14 Z452 14),(R u14 Z452 14)⟩,(R u92 Z1426 92),(R u107 Z2409 107),Z3437⟩,⟨⟨(R u71 Z739 71),(R Z4157 u50 50),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u92 Z1637 92),Z2679,Z3654⟩,⟨Z932,(R u37 Z1912 37),Z2834,Z3878⟩⟩,⟨⟨⟨Z186,Z4002,Z186,Z186⟩,Z1212,Z2266,Z3257⟩,⟨⟨Z499,Z4076,Z499,Z499⟩,(R u92 Z1442 92),Z2462,Z3500⟩,⟨(R u14 Z770 14),Z1755,Z2700,Z3715⟩,⟨Z989,(R u101 (R u71 Z1988 71) 101),(R Z2885 u64 64),Z3905⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4020,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u57 Z1248 57),Z2329,Z3331⟩,⟨⟨Z573,Z4110,Z573,Z573⟩,Z1530,(R u121 (R u113 Z2532 113) 121),Z3563⟩,⟨Z811,(R Z1843 u44 44),(R Z2776 u50 50),Z3789⟩,⟨Z1054,Z2053,(R u57 Z2924 57),(R Z3928 u50 50)⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4039,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1341,(R u14 Z2349 14),Z3386⟩,⟨⟨(R u14 Z659 14),(R Z4134 u50 50),(R u14 Z659 14),(R u14 Z659 14)⟩,Z1591,Z2626,Z3614⟩,⟨Z881,Z1868,Z2799,Z3835⟩,⟨Z1125,(R (R Z2143 u44 44) u58 58),(R u92 Z3098 92),Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z3953,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,(R u7 Z1139 7),(R (R Z2167 u105 105) u122 122),(R u57 Z3112 57)⟩,⟨⟨(R u1 Z395 1),Z4045,(R u1 Z395 1),(R u1 Z395 1)⟩,(R (R Z1364 u28 28) u31 31),Z2367,Z3401⟩,⟨⟨(R (R u14 Z675 14) u30 30),Z4139,(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,Z1598,Z2654,Z3619⟩,⟨Z895,(R u101 Z1891 101),Z2807,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3990,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1194,(R u107 Z2255 107),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u14 Z457 14),Z4063,(R u14 Z457 14),(R u14 Z457 14)⟩,(R u92 Z1431 92),(R u107 Z2420 107),Z3451⟩,⟨⟨(R u71 Z748 71),Z4162,(R u71 Z748 71),(R u71 Z748 71)⟩,(R Z1656 u128 128),Z2685,Z3663⟩,⟨Z952,(R u101 Z1934 101),Z2843,Z3883⟩⟩,⟨⟨⟨(R u14 Z261 14),Z4008,(R u14 Z261 14),(R u14 Z261 14)⟩,Z1223,Z2276,Z3317⟩,⟨⟨(R u107 Z538 107),Z4089,(R u107 Z538 107),(R u107 Z538 107)⟩,(R (R Z1469 u30 30) u31 31),(R Z2482 u128 128),Z3509⟩,⟨Z775,(R Z1787 u43 43),(R u101 Z2729 101),Z3756⟩,⟨(R u92 Z1001 92),Z2022,Z2897,Z3910⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4027,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1288,(R u14 Z2336 14),Z3338⟩,⟨⟨Z594,Z4118,Z594,Z594⟩,Z1539,Z2579,Z3570⟩,⟨(R u65 Z840 65),Z1848,Z2784,Z3820⟩,⟨Z1076,Z2059,(R u57 Z3001 57),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3957,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u71 Z1167 71),(R u107 Z2205 107),(R u57 Z3123 57)⟩,⟨⟨Z440,Z4049,Z440,Z440⟩,(R u92 Z1373 92),(R Z2379 u78 78),Z3425⟩,⟨⟨(R u7 Z710 7),Z4150,(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R (R Z1627 u28 28) u30 30) u31 31),Z2664,Z3635⟩,⟨Z908,Z1905,Z2815,Z3866⟩⟩,⟨⟨⟨Z155,Z3995,Z155,Z155⟩,Z1199,(R u107 Z2259 107),Z3225⟩,⟨⟨Z482,Z4068,Z482,Z482⟩,(R u92 Z1435 92),Z2437,Z3458⟩,⟨⟨(R u14 Z759 14),Z4166,(R u14 Z759 14),(R u14 Z759 14)⟩,Z1712,Z2690,Z3670⟩,⟨Z971,(R u101 Z1939 101),Z2859,Z3896⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u78 78),Z4013,(R (R (R Z298 u66 66) u69 69) u78 78),(R (R (R Z298 u66 66) u69 69) u78 78)⟩,Z1228,(R u37 Z2291 37),Z3322⟩,⟨⟨Z548,Z4097,Z548,Z548⟩,(R (R Z1495 u89 89) u125 125),(R Z2486 u128 128),Z3515⟩,⟨Z791,Z1818,(R u113 (R u101 Z2745 101) 113),Z3760⟩,⟨Z1025,Z2029,Z2908,Z3919⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4031,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z1312 u28 28) u58 58),(R u14 Z2342 14),Z3372⟩,⟨⟨(R u14 Z609 14),Z4124,(R u14 Z609 14),(R u14 Z609 14)⟩,Z1580,Z2614,Z3577⟩,⟨Z864,Z1852,Z2792,Z3825⟩,⟨Z1089,Z2117,(R u57 Z3014 57),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3981,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1177,(R (R u107 (R Z2220 u105 105) 107) u123 123),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u14 Z446 14),Z4054,(R u14 Z446 14),(R u14 Z446 14)⟩,(R u92 Z1423 92),Z2392,Z3433⟩,⟨⟨(R u7 Z723 7),(R Z4154 u50 50),(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R (R Z1631 u28 28) u31 31) u64 64),Z2674,Z3651⟩,⟨Z922,(R u37 Z1909 37),Z2824,Z3875⟩⟩,⟨⟨⟨Z161,Z3999,Z161,Z161⟩,Z1205,Z2263,(R (R Z3235 u31 31) u64 64)⟩,⟨⟨Z493,(R Z4073 u50 50),Z493,Z493⟩,(R u92 Z1439 92),(R Z2459 u64 64),Z3479⟩,⟨Z765,Z1749,Z2696,Z3708⟩,⟨Z982,(R u37 (R u7 Z1971 7) 37),Z2872,Z3902⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4017,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u57 Z1242 57),(R u101 Z2311 101),Z3326⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4107,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R (R Z1499 u89 89) u125 125),(R u121 (R u113 Z2523 113) 121),Z3531⟩,⟨Z804,Z1831,Z2767,Z3784⟩,⟨(R Z1044 u5 5),Z2049,(R u57 Z2919 57),Z3925⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4035,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u92 Z1326 92),Z2346,Z3382⟩,⟨⟨(R u14 Z653 14),Z4128,(R u14 Z653 14),(R u14 Z653 14)⟩,Z1586,Z2619,Z3591⟩,⟨Z875,Z1865,Z2796,Z3831⟩,⟨Z1109,(R (R Z2140 u44 44) u58 58),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3985,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1187,(R u107 Z2251 107),Z3204⟩,⟨⟨(R u14 Z453 14),(R Z4059 u50 50),(R u14 Z453 14),(R u14 Z453 14)⟩,(R u92 Z1427 92),Z2411,Z3439⟩,⟨⟨(R u71 Z740 71),Z4158,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u92 Z1638 92),Z2680,Z3656⟩,⟨Z935,(R u37 Z1913 37),Z2836,Z3879⟩⟩,⟨⟨⟨Z187,Z4003,Z187,Z187⟩,Z1215,Z2267,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R Z515 u43 43),Z4077,(R Z515 u43 43),(R Z515 u43 43)⟩,(R u92 Z1445 92),Z2465,Z3501⟩,⟨(R u14 Z771 14),(R (R Z1760 u66 66) u97 97),(R u37 Z2703 37),Z3750⟩,⟨(R Z992 u28 28),(R u101 (R u71 Z1997 71) 101),Z2886,Z3906⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4022,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u57 Z1250 57),Z2330,Z3333⟩,⟨⟨(R u92 Z575 92),Z4111,(R u92 Z575 92),(R u92 Z575 92)⟩,Z1531,(R u113 (R Z2537 u97 97) 113),Z3564⟩,⟨(R u1 Z814 1),(R Z1844 u44 44),(R Z2778 u50 50),Z3801⟩,⟨Z1058,Z2054,(R u57 Z2925 57),Z3929⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4040,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1355,Z2356,Z3388⟩,⟨⟨(R u14 Z661 14),Z4135,(R u14 Z661 14),(R u14 Z661 14)⟩,Z1592,(R Z2645 u123 123),Z3615⟩,⟨(R Z887 u50 50),Z1869,Z2800,Z3854⟩,⟨Z1128,Z2154,(R (R (R Z3099 u122 122) u123 123) u128 128),Z3948⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),(R Z3954 u50 50),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u7 Z1148 7),(R (R Z2168 u105 105) u122 122),(R u57 Z3116 57)⟩,⟨⟨(R u1 Z396 1),Z4046,(R u1 Z396 1),(R u1 Z396 1)⟩,(R Z1365 u28 28),Z2369,Z3408⟩,⟨⟨(R (R u14 Z678 14) u30 30),(R Z4147 u50 50),(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,Z1600,Z2655,Z3620⟩,⟨Z899,(R u101 Z1892 101),Z2808,Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3992,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1195,(R u107 Z2256 107),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u14 Z458 14),Z4064,(R u14 Z458 14),(R u14 Z458 14)⟩,(R u92 Z1432 92),(R u107 Z2427 107),Z3452⟩,⟨⟨(R u71 Z749 71),Z4163,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u37 (R u1 Z1666 1) 37),Z2686,Z3665⟩,⟨Z954,(R u101 Z1936 101),Z2850,Z3884⟩⟩,⟨⟨⟨(R u14 Z264 14),Z4010,(R u14 Z264 14),(R u14 Z264 14)⟩,Z1224,(R u37 Z2278 37),Z3318⟩,⟨⟨(R Z540 u73 73),(R Z4091 u50 50),(R Z540 u73 73),(R Z540 u73 73)⟩,(R (R Z1470 u30 30) u31 31),Z2483,Z3510⟩,⟨Z776,(R Z1791 u43 43),(R u113 (R u101 Z2732 101) 113),Z3757⟩,⟨(R u92 Z1007 92),Z2025,Z2901,Z3913⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z4028 u50 50),(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1309 u28 28) u30 30),(R u14 Z2339 14),Z3339⟩,⟨⟨Z599,(R Z4120 u50 50),Z599,Z599⟩,Z1541,(R Z2593 u122 122),Z3572⟩,⟨(R u113 (R u65 Z847 65) 113),Z1849,Z2788,Z3822⟩,⟨Z1079,Z2060,(R u57 Z3003 57),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3958,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u71 Z1171 71),(R (R u107 (R Z2217 u105 105) 107) u123 123),(R u57 Z3124 57)⟩,⟨⟨(R u14 Z441 14),Z4050,(R u14 Z441 14),(R u14 Z441 14)⟩,(R (R Z1393 u89 89) u123 123),(R Z2380 u78 78),Z3427⟩,⟨⟨(R u7 Z714 7),Z4151,(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z2665,Z3641⟩,⟨(R Z915 u66 66),(R u37 Z1906 37),Z2817,Z3868⟩⟩,⟨⟨⟨Z156,Z3996,Z156,Z156⟩,Z1200,Z2260,(R Z3232 u64 64)⟩,⟨⟨(R (R (R Z487 u66 66) u73 73) u78 78),Z4069,(R (R (R Z487 u66 66) u73 73) u78 78),(R (R (R Z487 u66 66) u73 73) u78 78)⟩,(R u92 Z1436 92),(R (R Z2456 u44 44) u64 64),Z3463⟩,⟨⟨(R u14 Z761 14),Z4167,(R u14 Z761 14),(R u14 Z761 14)⟩,Z1723,Z2691,Z3689⟩,⟨Z973,(R u101 Z1940 101),Z2860,Z3899⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4014,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1230,(R u37 Z2294 37),Z3323⟩,⟨⟨Z551,Z4099,Z551,Z551⟩,(R (R Z1496 u89 89) u125 125),(R Z2487 u128 128),Z3519⟩,⟨Z794,Z1825,Z2753,Z3762⟩,⟨Z1028,Z2030,(R Z2909 u128 128),Z3920⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4032,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z1313 u30 30) u58 58),Z2343,Z3373⟩,⟨⟨(R Z625 u5 5),Z4125,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1581,(R Z2615 u49 49),Z3578⟩,⟨Z865,Z1854,Z2793,Z3827⟩,⟨Z1092,Z2124,Z3052,Z3940⟩⟩⟩,⟨⟨⟨⟨Z61,Z3982,Z61,Z61⟩,Z1182,(R (R u107 Z2221 107) u123 123),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z450,Z4055,Z450,Z450⟩,(R u92 Z1424 92),(R Z2404 u43 43),Z3434⟩,⟨⟨(R Z728 u31 31),(R Z4155 u50 50),(R Z728 u31 31),(R Z728 u31 31)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2675,Z3652⟩,⟨Z924,(R u37 Z1910 37),Z2829,Z3876⟩⟩,⟨⟨⟨Z164,Z4000,Z164,Z164⟩,Z1206,Z2264,(R (R Z3236 u31 31) u64 64)⟩,⟨⟨Z494,Z4074,Z494,Z494⟩,(R u92 Z1440 92),(R (R Z2460 u44 44) u64 64),Z3481⟩,⟨Z768,Z1750,Z2697,Z3710⟩,⟨Z983,(R u37 (R u7 Z1973 7) 37),(R Z2881 u64 64),Z3903⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4018,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 Z1244 57),(R u101 Z2317 101),Z3327⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4108 u50 50),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1527,(R u121 (R u113 Z2525 113) 121),Z3545⟩,⟨(R Z807 u78 78),Z1837,Z2768,Z3786⟩,⟨(R Z1046 u5 5),Z2051,(R u57 Z2921 57),Z3926⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4036,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u92 Z1328 92),(R u14 Z2347 14),Z3384⟩,⟨⟨(R u14 Z654 14),Z4129,(R u14 Z654 14),(R u14 Z654 14)⟩,Z1588,(R Z2620 u49 49),Z3596⟩,⟨Z876,Z1866,Z2797,Z3832⟩,⟨Z1123,(R (R Z2141 u44 44) u58 58),(R (R (R Z3076 u28 28) u44 44) u58 58),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3987,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1189,(R u107 Z2252 107),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z454,Z4060,Z454,Z454⟩,(R u92 Z1428 92),(R u107 Z2414 107),Z3445⟩,⟨⟨(R u71 Z742 71),Z4159,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u92 Z1643 92),Z2681,Z3658⟩,⟨Z938,(R u37 Z1915 37),Z2837,Z3880⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4005,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1217,Z2268,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R Z519 u43 43),Z4078,(R Z519 u43 43),(R Z519 u43 43)⟩,(R u92 Z1446 92),Z2472,Z3505⟩,⟨(R u14 Z772 14),(R (R Z1761 u66 66) u97 97),(R u37 Z2710 37),Z3752⟩,⟨(R Z994 u28 28),(R u101 (R u71 Z1999 71) 101),Z2888,Z3907⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4023,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u57 Z1251 57),Z2332,Z3334⟩,⟨⟨(R u92 Z584 92),Z4112,(R u92 Z584 92),(R u92 Z584 92)⟩,Z1533,(R u113 Z2568 113),Z3566⟩,⟨(R u1 Z817 1),Z1845,Z2780,Z3808⟩,⟨Z1067,Z2055,(R u57 Z2928 57),Z3930⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4041,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1361,Z2358,Z3390⟩,⟨⟨(R u14 Z665 14),Z4136,(R u14 Z665 14),(R u14 Z665 14)⟩,Z1594,Z2647,Z3616⟩,⟨(R Z889 u50 50),Z1870,Z2802,Z3858⟩,⟨Z1129,(R (R Z2164 u105 105) u122 122),(R u57 Z3106 57),Z3949⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
