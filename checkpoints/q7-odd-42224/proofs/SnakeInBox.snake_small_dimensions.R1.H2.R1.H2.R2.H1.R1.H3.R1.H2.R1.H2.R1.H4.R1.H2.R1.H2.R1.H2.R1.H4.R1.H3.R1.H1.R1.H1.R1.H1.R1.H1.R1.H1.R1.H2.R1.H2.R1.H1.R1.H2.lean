import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2472822 : Store4 := (node (node (node (node (node (node (lf 2113570) (lf 125355869110316) (lf 2113570) (lf 2113570)) (lf 10994736881380318601250) (lf 1679555) (lf 7315497005)) (node (node (lf 2214731785) (lf 15034081376) (lf 2214731785) (lf 2214731785)) (lf 35737416605737) (lf 990910679573217476) (lf 17114783959)) (node (lf 270349) (lf 7010609527555859234970) (lf 123709890978005) (lf 3252619)) (node (lf 125905424130211) (lf 12953559225) (lf 55531914428452) (lf 3285391))) (node (node (node (lf 13221798021) (lf 139650191573046) (lf 13221798021) (lf 13221798021)) (lf 1417261) (lf 7315628109) (lf 8523735147)) (node (node (lf 7674638256168252833928) (lf 125358687682646) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751766673) (lf 119311441748167) (lf 114248139091603012690067514)) (node (lf 10805829783) (lf 35738356244527) (lf 52232909938719) (lf 3244303)) (node (lf 56628540153895) (lf 125907840344261) (lf 60480052543526) (lf 1736839))) (node (node (node (lf 110512261111941) (lf 13893107776) (lf 110512261111941) (lf 110512261111941)) (lf 8707655931444491223180) (lf 1695943) (lf 7315529777)) (node (lf 118209782161559) (lf 837769598262853778) (lf 123709622509769) (lf 16980599021)) (node (lf 6510092321) (lf 96114251527134608856825886) (lf 436900847076114464) (lf 3326247)) (node (lf 6715398561535624495238) (lf 1468229559387799623) (lf 128108608430249) (lf 1736856))) (node (node (node (lf 385041) (lf 16913031292) (lf 385041) (lf 385041)) (lf 11879702695) (lf 1008921229322190992) (lf 2007219)) (node (lf 7969822190145161576584) (lf 9076653869361651826838) (lf 16846135515) (lf 17114718431)) (node (lf 11476983971) (lf 140200551833775) (lf 6913024035) (lf 3195211)) (node (lf 128105521160359) (lf 119310502125765) (lf 16040943787) (lf 117659019165736)))) (node (node (node (node (lf 1597573) (lf 102266795671606) (lf 1597573) (lf 1597573)) (lf 102815948431523) (lf 1925327) (lf 110016824868412175078228012)) (node (node (lf 5436088337) (lf 15436734566) (lf 5436088337) (lf 5436088337)) (lf 4362477613) (lf 1098999269854716100) (lf 16577650871)) (node (lf 1302559) (lf 9224218816401005428890) (lf 139103322218709) (lf 3326211)) (node (lf 125905424130181) (lf 12953526433) (lf 134706081112293) (lf 3219847))) (node (node (node (lf 1368199) (lf 12482895930) (lf 1368199) (lf 1368199)) (lf 59926672416805) (lf 14832738501) (lf 8523735087)) (node (node (lf 12013756563) (lf 125359358771296) (lf 12013756563) (lf 12013756563)) (lf 864788446912512144) (lf 9076798002144061571222) (lf 16980598971)) (node (lf 12819095707) (lf 35738356211743) (lf 123710025195735) (lf 3211543)) (node (lf 10847144907794660253730) (lf 125907571875973) (lf 135805726957799) (lf 15436144742))) (node (node (node (lf 110512261243017) (lf 125357211287616) (lf 110512261243017) (lf 110512261243017)) (lf 1433647) (lf 5436448841) (lf 7248412720)) (node (lf 7895918115861830975622) (lf 34088551858214) (lf 123709622493337) (lf 16980484317)) (node (lf 106113677861009) (lf 106115691405471) (lf 15101321433) (lf 3244337)) (node (lf 26940786663461) (lf 8486466157489704943750) (lf 128108407095464) (lf 15436284006))) (node (node (node (lf 1216014783430770704) (lf 14228717640) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 12819226795) (lf 14430150867) (lf 2023603)) (node (lf 6107389979) (lf 101717107875993) (lf 14967070875) (lf 17114833121)) (node (lf 8338730055520019054755) (lf 9371806279240076607646) (lf 15369789603) (lf 3342667)) (node (lf 128104447385737) (lf 7969930299079227113608) (lf 1941613) (lf 138549740404776)))) (node (node (node (node (lf 1597587) (lf 12214460470) (lf 1597587) (lf 1597587)) (lf 129204361715875) (lf 1053962173398220994) (lf 139104127590605)) (node (node (lf 10805715085) (lf 17047347326) (lf 10805715085) (lf 10805715085)) (lf 3288670225) (lf 52232641470535) (lf 8389615723)) (node (lf 6375612447) (lf 139100906021037) (lf 1135030266232520908) (lf 3227913)) (node (lf 1026913085091496068) (lf 1630403) (lf 9003074085041039229092) (lf 11543830572))) (node (node (node (lf 145138219352073) (lf 123157785346106) (lf 145138219352073) (lf 145138219352073)) (lf 130304007577771) (lf 14832738445) (lf 131407411994799)) (node (node (lf 47832447049751) (lf 126459138850916) (lf 47832447049751) (lf 47832447049751)) (lf 417827) (lf 1777753) (lf 16846250171)) (node (lf 14966841503) (lf 34638576148527) (lf 140202699612375) (lf 3244315)) (node (lf 127004935774371) (lf 125908377182341) (lf 9076870068535266394310) (lf 11543969836))) (node (node (node (lf 3020038157) (lf 13423370312) (lf 3020038157) (lf 3020038157)) (lf 7449485359) (lf 53331750363153) (lf 811091)) (node (lf 101715094462601) (lf 105015642841239) (lf 1794139) (lf 9335178535360133824700)) (node (lf 1008911880453079184) (lf 140200686117047) (lf 15101272225) (lf 3326271)) (node (lf 22542538801160) (lf 44535120437257) (lf 7449960547) (lf 100066832859176))) (node (node (node (lf 1695889) (lf 126457259802696) (lf 1695889) (lf 1695889)) (lf 16040583343) (lf 14430134419) (lf 1859795)) (node (lf 120409073901723) (lf 101717040758936) (lf 1810525) (lf 17047716064)) (node (lf 3020202019) (lf 4362584096) (lf 8634112179769926238370) (lf 3277151)) (node (lf 8560081976655523119240) (lf 8560262142083443753096) (lf 68726792478821) (lf 105564659515436)))) (node (node (node (node (lf 11074084997) (lf 123157516910646) (lf 11074084997) (lf 11074084997)) (lf 1053937981860438178) (lf 7315529805) (lf 1067481769849749676)) (node (node (lf 14026940553) (lf 15436775526) (lf 14026940553) (lf 14026940553)) (lf 106114751783085) (lf 423386749323591750) (lf 8523833435)) (node (lf 6375596055) (lf 138551150198956) (lf 69825498701911) (lf 3195149)) (node (lf 30239321546787) (lf 55530505183301) (lf 9003074085041038983332) (lf 1597575))) (node (node (node (lf 92918464454789) (lf 139650460008506) (lf 92918464454789) (lf 92918464454789)) (lf 130304007577741) (lf 647239) (lf 1144045712696787118)) (node (node (lf 100615582834835) (lf 139653412798566) (lf 100615582834835) (lf 100615582834835)) (lf 12282388643) (lf 6510288969) (lf 68727664902236)) (node (lf 6509830175) (lf 69823216705567) (lf 9371950412022486253726) (lf 3227941)) (node (lf 100617059360931) (lf 1630279) (lf 9076870068535266164902) (lf 1597592))) (node (node (node (lf 112711552868493) (lf 14362894422) (lf 112711552868493) (lf 112711552868493)) (lf 4228243495) (lf 123709085556937) (lf 2023669)) (node (lf 828750302635278472) (lf 7010591510958326464662) (lf 8255168603) (lf 69827176546366)) (node (lf 6644080675) (lf 105015911309471) (lf 6913040483) (lf 3342661)) (node (lf 92919941079177) (lf 396356904081195016) (lf 16040960235) (lf 109962437656616))) (node (node (node (lf 1695903) (lf 1736911) (lf 1695903) (lf 1695903)) (lf 3288719405) (lf 119311307530437) (lf 16980549861)) (node (lf 119859250970779) (lf 549473243359494170) (lf 68725987057741) (lf 3162371)) (node (lf 6778331173) (lf 12953575609) (lf 55531981545509) (lf 3195245)) (node (lf 1400875) (lf 745551) (lf 7315693645) (lf 13892943916))))) (node (node (node (node (node (lf 1106053) (lf 126455380754476) (lf 1106053) (lf 1106053)) (lf 96218878664867) (lf 1794253) (lf 68726792429645)) (node (node (lf 3288473609) (lf 15301640271) (lf 3288473609) (lf 3288473609)) (lf 26941055115281) (lf 1098999269854716114) (lf 17114783927)) (node (lf 761889) (lf 9224227824150620029098) (lf 139103322218715) (lf 3260675)) (node (lf 125905692565667) (lf 12953559217) (lf 59380406452260) (lf 3342703))) (node (node (node (lf 882795696314450053) (lf 105565599039546) (lf 882795696314450053) (lf 882795696314450053)) (lf 26941055131685) (lf 14027432133) (lf 7449960495)) (node (node (lf 10403111059) (lf 126458199326806) (lf 10403111059) (lf 10403111059)) (lf 106114751733905) (lf 119311441649815) (lf 17114833147)) (node (lf 12819112095) (lf 35738356244511) (lf 69825364418591) (lf 3260687)) (node (lf 56628540137507) (lf 112713432342661) (lf 56631426072614) (lf 14362402902))) (node (node (node (lf 92919001391241) (lf 14228652096) (lf 92919001391241) (lf 92919001391241)) (lf 8707709976289488486540) (lf 1827023) (lf 7382859856)) (node (lf 100615985488019) (lf 409636) (lf 123709622509721) (lf 16980599005)) (node (lf 53330676293649) (lf 96114251522628260181950494) (lf 436900846807679008) (lf 3244331)) (node (lf 8486285992611741450374) (lf 127008023060679) (lf 128108474212521) (lf 14362542166))) (node (node (node (lf 647185) (lf 17047249022) (lf 647185) (lf 647185)) (lf 12819243183) (lf 1728595) (lf 2056439)) (node (lf 972878685320454280) (lf 9076653868811560468630) (lf 14832853147) (lf 17114718399)) (node (lf 12013854883) (lf 140200551833759) (lf 13060772241828668530722) (lf 3244363)) (node (lf 128104447402121) (lf 110514274869385) (lf 15772442795) (lf 123156577386536)))) (node (node (node (node (lf 1204359) (lf 105565330604086) (lf 1204359) (lf 1204359)) (lf 129204227498147) (lf 1794243) (lf 139104127639781)) (node (node (lf 5436219409) (lf 16912449615) (lf 5436219409) (lf 5436219409)) (lf 3288702993) (lf 1761367) (lf 1144050110474928310)) (node (lf 2214846491) (lf 9224227823600260169882) (lf 139103322218701) (lf 3350935)) (node (lf 125905692565637) (lf 12953460897) (lf 130307766132933) (lf 3309947))) (node (node (node (lf 1630343) (lf 13893058618) (lf 1630343) (lf 1630343)) (lf 216197523944275980) (lf 15906480325) (lf 69826438324327)) (node (node (lf 14161240211) (lf 126458870415456) (lf 14161240211) (lf 14161240211)) (lf 1466419) (lf 9076770979996205891734) (lf 17114816747)) (node (lf 14966579355) (lf 69823350956087) (lf 140202833862875) (lf 3227927)) (node (lf 10847144912193109418018) (lf 125908377247941) (lf 128108608413863) (lf 16912539772))) (node (node (node (lf 7379382255801213173892) (lf 126456722931776) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3288719403) (lf 6510223437) (lf 1007715)) (node (lf 7896026205551422750854) (lf 34088551858198) (lf 119311307448473) (lf 16980484285)) (node (lf 123705863905425) (lf 140200686117051) (lf 15101321377) (lf 3326257)) (node (lf 22542605918217) (lf 1646665) (lf 1925227) (lf 16912679036))) (node (node (node (lf 1187975) (lf 117661166649416) (lf 1187975) (lf 1187975)) (lf 16040452267) (lf 14698586323) (lf 2056419)) (node (lf 1270064576834289691) (lf 106115288604825) (lf 14698569883) (lf 17114833089)) (node (lf 1351717) (lf 1581121) (lf 15772475619) (lf 3244369)) (node (lf 128104984289417) (lf 8560226109437932765320) (lf 7315742821) (lf 139649252048936)))) (node (node (node (node (lf 1597603) (lf 13893025846) (lf 1597603) (lf 1597603)) (lf 129205167055019) (lf 1679437) (lf 139104127590573)) (node (node (lf 11879456909) (lf 14363033686) (lf 11879456909) (lf 11879456909)) (lf 4362477585) (lf 52232641470487) (lf 8389615707)) (node (lf 2080595991) (lf 139101174472877) (lf 1826911) (lf 3293449)) (node (lf 1026915284114751620) (lf 1728707) (lf 8707908163813707907236) (lf 12214919222))) (node (node (node (lf 145140366835721) (lf 125356808634426) (lf 145140366835721) (lf 145140366835721)) (lf 103915460059301) (lf 15906480269) (lf 140203773452463)) (node (node (lf 152835740385303) (lf 138553766936676) (lf 152835740385303) (lf 152835740385303)) (lf 3959873587) (lf 53332287348809) (lf 16846119099)) (node (lf 8191210140627843104918) (lf 34638576148511) (lf 140202699612319) (lf 3277083)) (node (lf 100617059377319) (lf 7822338331541218279556) (lf 9076870068535266394278) (lf 12215058486))) (node (node (node (lf 5167751181) (lf 1597519) (lf 5167751181) (lf 5167751181)) (lf 3154468903) (lf 5436416017) (lf 811059)) (node (lf 119307280507017) (lf 100617327796375) (lf 6376104027) (lf 2089087)) (node (lf 1335331) (lf 140200686117039) (lf 15101206689) (lf 3350935)) (node (lf 26391030841352) (lf 48933703852041) (lf 8255299691) (lf 102265856147496))) (node (node (node (lf 1302663) (lf 138551887888456) (lf 1302663) (lf 1302663)) (lf 8781505959783715651750) (lf 14698569875) (lf 1859763)) (node (lf 120409073868947) (lf 1531963) (lf 68725987057755) (lf 17047716032)) (node (lf 6778298403) (lf 35738289045536) (lf 1876069) (lf 3318163)) (node (lf 8560118005452542083208) (lf 647245) (lf 59930565189677) (lf 13087637548)))) (node (node (node (node (lf 13221568645) (lf 125356540198966) (lf 13221568645) (lf 13221568645)) (lf 1053944579064430763) (lf 5436448781) (lf 1135037413930401964)) (node (node (lf 11879587985) (lf 16913170556) (lf 11879587985) (lf 11879587985)) (lf 106114751783081) (lf 423386749323591702) (lf 8523833403)) (node (lf 6375858207) (lf 138551351550124) (lf 53332690001951) (lf 3244301)) (node (lf 56627600613411) (lf 178125984563269) (lf 1892455) (lf 13422878792))) (node (node (node (lf 110510650499205) (lf 13087801408) (lf 110510650499205) (lf 110510650499205)) (lf 103915460010125) (lf 778319) (lf 1144045712428351662)) (node (node (lf 118207768879251) (lf 139654889193596) (lf 118207768879251) (lf 118207768879251)) (lf 12282388627) (lf 123709622509781) (lf 8389607532)) (node (lf 53330676293663) (lf 69823216672815) (lf 1843297) (lf 3211559)) (node (lf 127005338427555) (lf 56630687899719) (lf 9076870067985174806694) (lf 13423018056))) (node (node (node (lf 112159850864772) (lf 15033983072) (lf 112159850864772) (lf 112159850864772)) (lf 7449468967) (lf 123709085556881) (lf 2056437)) (node (lf 972865490711134344) (lf 9076653869361651925158) (lf 6376087579) (lf 69827176415294)) (node (lf 11208532131) (lf 140200551866551) (lf 7181475939) (lf 3211591)) (node (lf 128104447402149) (lf 396360752573235208) (lf 15906726115) (lf 11274936360))) (node (node (node (lf 1695919) (lf 14362001487) (lf 1695919) (lf 1695919)) (lf 35737416622121) (lf 121510330785989) (lf 16980549845)) (node (lf 270363) (lf 549473243359428634) (lf 6510321741) (lf 3195139)) (node (lf 6778363941) (lf 12953575601) (lf 59930162274341) (lf 3244397)) (node (lf 32438747504683) (lf 876623) (lf 7315693613) (lf 14228488236))))) (node (node (node (node (node (lf 1204357) (lf 138550008840236) (lf 1204357) (lf 1204357)) (lf 102816082665643) (lf 1925325) (lf 68726792429613)) (node (node (lf 5435957257) (lf 15302516836) (lf 5435957257) (lf 5435957257)) (lf 3288703017) (lf 1098997070630109380) (lf 16577781975)) (node (lf 761869) (lf 9224227824150620029082) (lf 139103053766869) (lf 3285391)) (node (lf 95119098552453) (lf 106115288670369) (lf 130307766132963) (lf 3252619))) (node (node (node (lf 1122439) (lf 13087752250) (lf 1122439) (lf 1122439)) (lf 59926403964965) (lf 14832771277) (lf 8523735143)) (node (node (lf 12013723795) (lf 138552827412566) (lf 12013723795) (lf 12013723795)) (lf 797232803100295312) (lf 9076798002144061571270) (lf 16980599019)) (node (lf 14966595743) (lf 69823350956091) (lf 105784551419033653416149022) (lf 3326223)) (node (lf 56628540203047) (lf 125908377215173) (lf 60480052314150) (lf 15033491552))) (node (node (node (lf 110511187435657) (lf 117660629778496) (lf 110511187435657) (lf 110511187435657)) (lf 8707709974640019669132) (lf 1958095) (lf 7382859824)) (node (lf 118209782145171) (lf 1499191) (lf 119311441666201) (lf 16980598973)) (node (lf 106113677910169) (lf 106115691405495) (lf 436899747296051232) (lf 3309867)) (node (lf 8486322024707295297670) (lf 7896134315035445444742) (lf 128108541542600) (lf 15033630816))) (node (node (node (lf 647199) (lf 13422420040) (lf 647199) (lf 647199)) (lf 16040468655) (lf 6107619411) (lf 2023651)) (node (lf 1269787) (lf 106115288719529) (lf 14967070931) (lf 17114587327)) (node (lf 12013887651) (lf 9371810785588751483038) (lf 15504023779) (lf 3260747)) (node (lf 97318121808009) (lf 128106595131529) (lf 16846250155) (lf 125355600674856)))) (node (node (node (node (lf 1335431) (lf 13087719478) (lf 1335431) (lf 1335431)) (lf 129205167038635) (lf 1925315) (lf 130307900350637)) (node (node (lf 2951695242168969035784) (lf 16913129596) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 35737416572945) (lf 52232775721043) (lf 2056315)) (node (lf 2214846487) (lf 106115557187757) (lf 139103053717709) (lf 3178761)) (node (lf 774711505958748292) (lf 7121298999747529801888) (lf 130307497435301) (lf 1245319))) (node (node (node (lf 1122313) (lf 14228602938) (lf 1122313) (lf 1122313)) (lf 486415151055323172) (lf 13758931085) (lf 110621361574202983892762670)) (node (node (lf 945853788618670227) (lf 138553498501216) (lf 945853788618670227) (lf 945853788618670227)) (lf 450611) (lf 9076798002144061472918) (lf 17114816731)) (node (lf 12819095703) (lf 69823350956079) (lf 140202833862871) (lf 3277079)) (node (lf 96218610196643) (lf 117111747289221) (lf 131407143526567) (lf 17046757502))) (node (node (node (lf 7379454313395251101828) (lf 138551351017536) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3288719399) (lf 5436448785) (lf 1007699)) (node (lf 88520954929289) (lf 30239925518358) (lf 123709622395033) (lf 16980353213)) (node (lf 123708011454617) (lf 106115691372719) (lf 15101305041) (lf 3244351)) (node (lf 26940786647049) (lf 44535120453701) (lf 7449976939) (lf 17046896766))) (node (node (node (lf 1302673) (lf 123158724870216) (lf 1302673) (lf 1302673)) (lf 12819226791) (lf 14295916691) (lf 2056403)) (node (lf 102815008776339) (lf 105565532897448) (lf 16846119067) (lf 17114603713)) (node (lf 2751766563) (lf 35738356162593) (lf 15504007331) (lf 3342673)) (node (lf 6789194545579406164104) (lf 8560262138234951729288) (lf 8389501035) (lf 100067101294636)))) (node (node (node (node (lf 873787397950718084) (lf 14228570166) (lf 873787397950718084) (lf 873787397950718084)) (lf 129205167022243) (lf 5436448837) (lf 130307497500845)) (node (node (lf 10805715081) (lf 15034122336) (lf 10805715081) (lf 10805715081)) (lf 91880723694654925561987088) (lf 47834326425623) (lf 8389615675)) (node (lf 6375596059) (lf 105565801365676) (lf 53332690034775) (lf 3326217)) (node (lf 1026915284316102788) (lf 1859779) (lf 9003056068993060733092) (lf 12483354682))) (node (node (node (lf 145140367032329) (lf 126456320278586) (lf 145140367032329) (lf 145140367032329)) (lf 130303739125925) (lf 1695823) (lf 1144045712696983758)) (node (node (lf 152837887868951) (lf 139653278580836) (lf 152837887868951) (lf 152837887868951)) (lf 3959840803) (lf 6510288983) (lf 9372081034554964132026)) (node (lf 1318945) (lf 69823216705591) (lf 8265145767599913156766) (lf 3178789)) (node (lf 127005338443943) (lf 8412634141899923931268) (lf 8781695141208057757862) (lf 12483493946))) (node (node (node (lf 1207006484530069517) (lf 1695939) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 4228243499) (lf 6510223377) (lf 679987)) (node (lf 119307817394313) (lf 105015642742935) (lf 6241869907) (lf 69826438225983)) (node (lf 2617548835) (lf 140200686117023) (lf 8302034753247350751392) (lf 3178821)) (node (lf 26391030824968) (lf 396360752573235268) (lf 7449960491) (lf 105564391079976))) (node (node (node (lf 1433735) (lf 139651399532616) (lf 1433735) (lf 1433735)) (lf 1450033) (lf 8043744303020015894674) (lf 1728691)) (node (lf 102265185853586) (lf 279255615845777434) (lf 6510321755) (lf 17047486656)) (node (lf 3020234789) (lf 4362469408) (lf 59930162520133) (lf 3342687)) (node (lf 8560118009301034123400) (lf 745549) (lf 68726792478765) (lf 109962706092076)))) (node (node (node (node (lf 11074117765) (lf 126456051843126) (lf 11074117765) (lf 11074117765)) (lf 1053944578930204834) (lf 6241755205) (lf 1957999)) (node (node (lf 14027071633) (lf 17047388286) (lf 14027071633) (lf 14027071633)) (lf 106114751766697) (lf 396364601467912214) (lf 8255266875)) (node (lf 3468267126628559306774) (lf 1564735) (lf 69825498701855) (lf 3162383)) (node (lf 30239724216359) (lf 178127595208773) (lf 61029808136231) (lf 1105999))) (node (node (node (lf 92919001325701) (lf 109964048269376) (lf 92919001325701) (lf 92919001325701)) (lf 6936768500368374268044) (lf 909391) (lf 7449976881)) (node (lf 100615985504407) (lf 12550824099) (lf 119311441764553) (lf 8389607516)) (node (lf 4362346513) (lf 69823216672799) (lf 436900847076180048) (lf 3227943)) (node (lf 127005875298467) (lf 1468220762757857351) (lf 128108608659657) (lf 1245263))) (node (node (node (lf 112161729937549) (lf 15302418532) (lf 112161729937549) (lf 112161729937549)) (lf 7449600047) (lf 123709085524113) (lf 2007267)) (node (lf 972878685320454294) (lf 9076653869361651925142) (lf 14967087323) (lf 69826371108926)) (node (lf 11476967587) (lf 140200551866543) (lf 6778806307) (lf 3227975)) (node (lf 97318121824393) (lf 396360752573218824) (lf 15906726059) (lf 13892911144))) (node (node (node (lf 927837191354318982) (lf 14362992726) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288719401) (lf 121510599237829) (lf 16443547861)) (node (lf 6241394715) (lf 549471593488007194) (lf 8389402717) (lf 3219847)) (node (lf 10773348923201055662114) (lf 12953575585) (lf 59380406698052) (lf 3211631)) (node (lf 32438613270563) (lf 1486246157188972620) (lf 8389501005) (lf 117659287601196))))) (node (node (node (node (node (lf 1335429) (lf 139649520484396) (lf 1335429) (lf 1335429)) (lf 129204361732267) (lf 1794255) (lf 68726792233005)) (node (node (lf 3288604689) (lf 15435874383) (lf 3288604689) (lf 3288604689)) (lf 35737416605713) (lf 1098999269653364932) (lf 16577781943)) (node (lf 50579682574348) (lf 9224227824150619963546) (lf 123709890928845) (lf 3293443)) (node (lf 125905692598437) (lf 12953526449) (lf 130307497681093) (lf 3187075))) (node (node (node (lf 1237127) (lf 109963645616186) (lf 1237127) (lf 1237127)) (lf 26941055082509) (lf 15906513101) (lf 7449927727)) (node (node (lf 14161207443) (lf 139652339056726) (lf 14161207443) (lf 14161207443)) (lf 864788446912544912) (lf 8191327264458147414166) (lf 16980599003)) (node (lf 10671579287) (lf 35738356211759) (lf 105785658223678075989245982) (lf 3162391)) (node (lf 10846928735012546469922) (lf 117111478853765) (lf 131407277777123) (lf 15301927012))) (node (node (node (lf 110512261177481) (lf 123158187999296) (lf 110512261177481) (lf 110512261177481)) (lf 8707709976289488437388) (lf 1712209) (lf 7382630448)) (node (lf 118209782210711) (lf 34638307581975) (lf 123709622493385) (lf 16980549869)) (node (lf 123705863954585) (lf 106115691405487) (lf 15101321437) (lf 3178801)) (node (lf 1384489) (lf 8486430125394151096454) (lf 128108541313192) (lf 15302066276))) (node (node (node (lf 647215) (lf 13893173320) (lf 647215) (lf 647215)) (lf 11745452199) (lf 185823505596499) (lf 2023635)) (node (lf 3959676955) (lf 106115288719513) (lf 16846151899) (lf 9408965512754617893054)) (node (lf 15235113123) (lf 9371810785588483047582) (lf 15772459235) (lf 3293515)) (node (lf 128104984289445) (lf 8560262142083443769540) (lf 9224444023324234498218) (lf 126455112319016)))) (node (node (node (node (lf 1335443) (lf 109963377180726) (lf 1335443) (lf 1335443)) (lf 102816082649251) (lf 1925339) (lf 139104127639725)) (node (node (lf 9731940489) (lf 17046683727) (lf 9731940489) (lf 9731940489)) (lf 4362477609) (lf 52232775720983) (lf 8523849851)) (node (lf 4228128799) (lf 139101174472891) (lf 1008927827197329612) (lf 3211529)) (node (lf 1026915284316102818) (lf 1614019) (lf 9003074085041039229124) (lf 11275395112))) (node (node (node (lf 40134926016521) (lf 117660227125306) (lf 40134926016521) (lf 40134926016521)) (lf 486415151055273996) (lf 15906611405) (lf 140203773485287)) (node (node (lf 1237015) (lf 139653010145376) (lf 1237015) (lf 1237015)) (lf 483379) (lf 9076798001593970114710) (lf 17114816699)) (node (lf 14966579351) (lf 69823350956063) (lf 123710025162911) (lf 3195163)) (node (lf 100616656707747) (lf 125907840311429) (lf 131407143297191) (lf 11275534376))) (node (node (node (lf 1155085) (lf 139650862661696) (lf 1155085) (lf 1155085)) (lf 4228259887) (lf 6510223433) (lf 1007667)) (node (lf 119307817394327) (lf 135802505339063) (lf 1008925627905638600) (lf 139104127525053)) (node (lf 1008894837821472912) (lf 106115691372703) (lf 15101272273) (lf 3277119)) (node (lf 26391030841380) (lf 44535120453641) (lf 7315742763) (lf 94569274638376))) (node (node (node (lf 1433745) (lf 125357748158536) (lf 1433745) (lf 1433745)) (lf 16040452263) (lf 14698602707) (lf 2056371)) (node (lf 120407194820755) (lf 105565532897432) (lf 9224371956933029675162) (lf 16980385985)) (node (lf 55528088969251) (lf 4362584112) (lf 15772442787) (lf 3277139)) (node (lf 8560118009301034123428) (lf 8560262142083443769480) (lf 7315742765) (lf 102266124582956)))) (node (node (node (node (lf 9463472261) (lf 117659958689846) (lf 9463472261) (lf 9463472261)) (lf 837765199746654370) (lf 6241787981) (lf 139104127393965)) (node (node (lf 11879456905) (lf 15302557796) (lf 11879456905) (lf 11879456905)) (lf 97318524526761) (lf 52232641372183) (lf 8523833451)) (node (lf 4228112407) (lf 1135012671898730668) (lf 69825498701915) (lf 3178765)) (node (lf 1368103) (lf 1613893) (lf 9003074083391570215076) (lf 12886007872))) (node (node (node (lf 84122371432581) (lf 138550948364346) (lf 84122371432581) (lf 84122371432581)) (lf 130303739125901) (lf 663631) (lf 1076488969238724782)) (node (node (lf 87421443301523) (lf 138553901154406) (lf 87421443301523) (lf 87421443301523)) (lf 12550856883) (lf 5973401673) (lf 2072701)) (node (lf 4362346527) (lf 69823216705583) (lf 9371954918371161129118) (lf 3195173)) (node (lf 127005875314855) (lf 8412670172895966150788) (lf 9076843046387410583718) (lf 12886147136))) (node (node (node (lf 95117487743109) (lf 1736899) (lf 95117487743109) (lf 95117487743109)) (lf 7449468971) (lf 101553310987325458780586000) (lf 67076786634802)) (node (lf 119309428007049) (lf 135801968320663) (lf 6241869851) (lf 69827176546398)) (node (lf 2885984291) (lf 105015911309487) (lf 1859683) (lf 3227973)) (node (lf 97318121824421) (lf 360328107062231048) (lf 4501501009324950700074) (lf 13087604776))) (node (node (node (lf 1433759) (lf 1736783) (lf 1433759) (lf 1433759)) (lf 35737416622125) (lf 121510599237843) (lf 9224480056518695862450)) (node (lf 119857371898002) (lf 549473243359494186) (lf 8389369947) (lf 16913268928)) (node (lf 55528357437477) (lf 12953575613) (lf 59930162520101) (lf 3342691)) (node (lf 8560118009301034107016) (lf 876621) (lf 8389501029) (lf 11543371820)))) (node (node (node (node (lf 13221601413) (lf 138550679928886) (lf 13221601413) (lf 13221601413)) (lf 1053944579064422562) (lf 7315497029) (lf 7449960551)) (node (node (lf 14027202705) (lf 123159664394326) (lf 14027202705) (lf 14027202705)) (lf 97318390276241) (lf 423386749323493398) (lf 8255135803)) (node (lf 10805829787) (lf 35738356244535) (lf 69825364451415) (lf 3211535)) (node (lf 56628003282983) (lf 117111747322053) (lf 60480052543558) (lf 1695879))) (node (node (node (lf 110511187370117) (lf 12885549120) (lf 110511187370117) (lf 110511187370117)) (lf 8707709976289488486564) (lf 1712335) (lf 7449747505)) (node (lf 118208171548823) (lf 12550824083) (lf 119311441764505) (lf 8389492828)) (node (lf 6509830161) (lf 96111964126363120197550110) (lf 436900847076180000) (lf 3309863)) (node (lf 127005875364007) (lf 1468229558850879559) (lf 128108608659625) (lf 1695896))) (node (node (node (lf 112161729912964) (lf 15436636262) (lf 112161729912964) (lf 112161729912964)) (lf 11879702699) (lf 1008921229322191048) (lf 2007251)) (node (lf 972878684850667656) (lf 9076626847213796245654) (lf 14832853203) (lf 17114816751)) (node (lf 12013838499) (lf 140200551866527) (lf 7181492323) (lf 3342663)) (node (lf 101716168335497) (lf 114912455614661) (lf 16846282987) (lf 14228455464))) (node (node (node (lf 1187857) (lf 15033172047) (lf 1187857) (lf 1187857)) (lf 4362477615) (lf 9003002018649834406084) (lf 17114783975)) (node (lf 761883) (lf 105015911211163) (lf 8389369933) (lf 3227907)) (node (lf 95119098552483) (lf 106115557171361) (lf 59380406698020) (lf 3244399)) (node (lf 10994736874783114616866) (lf 1695949) (lf 8389500973) (lf 123156845821996))))))
set_option maxRecDepth 524288 in
private def p2472822 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29264158a48950701240714a818ce219b42f34a7f856e29f6358820d060529ee3d781790f8d29e603f891482c7058c33b4a7781ee0c1253ac5230a3e2452539c6590b7529c630e8642879b14f41e6849894df159434285ba94db01bc0368368895b068431285a4894f129c33384ac94d705f439d87378f121cda534c3410e9f1d3c03447238f021c8a183c4550522191a180c3070cde0c02533c1791001299615689ca89c31384271830494c720c441c8519105d0ede1c783b694c30ab44764a5f817612a22c9c1870aca164a4b4c2dd05b602f44b44a5d8172036252dc4df09ba129252cc34f069a01f252bc17b02ea1f9252ac2ad11e924ce151893286c70d841b1807c94a703040704a51808602822ccc5990cba164a527c44f0c9129360da86330b6526f602089bc94971a3c35e4a498f2a01f2523c5e10431291633c81890b21290e0bf8209047929061048168947f011c0fa49a78cb219744d34a3d88ca145424c4a3b8d1e1b6a51cc39b146f1d5451ac7870df200023abc7850ead28ce1268644946301240fa4a2f815e1272388c7850e2128b633f856d0ced24fe172893e945710c402d4a298d2a289e27e86bc8ed31da41fe4a2588d21212511c17903a928862f486d0943f0ab41664a1d8cce11fa50dc469097a120a37fc78511ce1bfc0b68000943314142774a1788a20f6a49cc2df05ba09b449c4a158ce216ea509c6750909122622785448903120432f84889423198c16d4a0f80920fb2506c55f0ac22362504c02d1411282e2f485969413065c0e94a078776168a502c2a1053201f2501c49707b51d1e14a874700d11c7e38f806894030eec4b7c5590b3d238e35188910d4a218c44e88e312de19b432d89ff8756121a4fec4c9090527ee140837493f30e5c1ec49f78cda196c243425f84be086a4fac1b705b527ce0a0837493e310b42cb49ef818a0b7a3b1c76307f927b606084aa93d70a3c1ba49e981820b724f3c66b0cb6170c2c849e581820ba416e49e38b7e16424f0c0cd03d9277e0d782da8ecb0eac2cb470587fa1c143b249dd833a0cc416449db84ce058410f49d9875216524ebc64b0afd2756188820d0489274e15788f4935715942df89aa93a326d40c481f30b221654215801b076523fe0a388fe939f030416f49cd8aca1a141e185bd0b6d272e0d082c8939317fc46b49c78b7e07ba4e2c57f0c961aea4e1c1a1039d26e628289b8832b0adc1a28304831f063c00381949383138c07b434380d20d0c3a7c7230f021d3a4dfc5f70d7526f60c481f293770eac23f49b988d6121a4dbc565074a16f42ca49b58cfa06241d885948a5314a423784a4936702f403e49b1826a0dc24d7c32b06dd26b6235847e935706042c849a98ace163a4d3c1b70b6d269601f83a707d9268e31285190db926862ac857e8df71e2437d499f8526267622a864893370f242e083c493330c1427486e6932f1a3c35d4995810602041b9499387b202141ea49918ab216824c7c69b05ed263632786da8aa704842a94977853a25da4c5c3350595262632786bc92f708144bd498789e2121a4c2c3a50b1d260e3128642930319ac368497f878612ba4bec5690b211d863b083fc92f70d5c181435f8d060b721aec35d06be01f24bcc335109d25de0bf81ec92eb1aa435788ba92830d1c4a049678a321b6a091c11f060a0c24091896692e70d6c16e45cf83660d5c16c4201845608bc2e7820092e319c4241496f8d4a1a9c208496d83ea056c0fb496b868a0b724b4c1b300f9259e134807c92cb06040f949638aca163a4b0c6130b21257e341836305b925760db81f292b70f0c34284aa92b31a3c30286ba92af0c7418549558d2a1af22a9c55302a1254e16e89518cc60c124a7c67d074a16524a6c1af05720b7a4a5c1af03d925262ac8580928f00544a2c38f07220fb24a1c23d047e10cc02d4941869201f249fc1b3126f24dc1a6893d8cd20b8249dc1af05720b62131c2631273048c03e4937869a0b6249ac29b036607d2499c29b00f924c61a58304925f11ac241492d87de0fb421183b69257053406d49298ce21212493c3c30b6d1cbe3c4872e924b061c2e181f09247132c06f485790ae0052490c7a110f201f248fc46d015920964128795002924763748846923721240a688a88e4f1e1c3934919825603da48bc3350db5245603483fd0e3e1e243b04913872e1212488c5090905243e23484aa809f013c123490d8aca16fc2d9490b88d212a2484c46b0ced241e0d085a0920b11a425249038bd21aea480c46d090523fe0a5807c91fb051403e48fb8b42194c16647258ebe1c2e034870b0e4923e627e853e91ef05ac16148f582ea0b0a479c17b058523c60b081c491df0ab416448ed82f20b0a475c2470486057410f40fd85f21af407e837091d311cc33b470180021c0437f48e7855e0b0a472c2ad0585238e282850d082123861a8835b0629237e18e88dd82820dc246dc2eb0292010c06c48d987fa1da4384c0010e161c2246bc6950d751d1e38e87870e8d2356034871f0dfb1bf437d8000881b103400a48d383421684468c6530591233e0d286270b412336058851b0652232e24d86550595232622584fb0a89231e27a85150a7d231646284b5097221aa462c89f096e21b2461c4b50f85230625884b5097221ac44988bf874a11fa45ec28906dd) (ReplayFast.packedGroup 6 0x15740b74b578aca16f42c84b55910624524bfc68512fd2d4e2b4859696a307540aa81d2969f107c3244b4d86660b2a5a5c77d0c592d264468013001200443dc4b47864a2d16147836e8ee321e43b84b43832e16825a0c285051e1fc259fc33d06761c7a0b7c16f0afd2cf609f854495ff192457f84550e3d2cee15782f896731bac37788ae923b24744274b37886e10f43234b35851e0dca599c393072a19da598c4370876150a597c88f0dd620fa596c27b06420dba595c6130cf21b42594c10f02221b6a593c43d08761b5a58ac69b0a3a2c5257fc6490c8a112c57f4b258d360cdc31486d8930326042cb4b1f8fba2c7a591c5f90ec52c8619286da963f002400980110ee52c761928b029637189436b4b198bd6156c2bf4b178c4217ac3224b1586721b6a589c3a10b7a163a588c6a50c161b423b8c0090ee12bc64208af0961f16ec4444a6782ea299a586c32d065e1c1a585c1770afd2c262ec8636960f204c009800900221e22582c69b12cd2c0e34d8af6960316c42db826f0c712bfe310872095fb159432486470bd218742c785b115f70e5c57cc3b907a92bde31286d8877f1c1c3ae83be95eb15642d148578012215a579c5170a3a245250aca15095d0a0e1418051045d2ba60048ae895e3004c00880090f0d2bbe225891495db144c1dc84a695d717543a2c0010e8a07fa574c01100261dba42bc013002220923b8c01310ad14963b8852483f707ec46a4ae7850a1922572c4390e4a0f02571c2890c912b862ca859108560eca56fc67f0c5e16c256ec1270146032a56dc65b0cda120a56cc8a902e62b5e43f88d495ab09fc2f6891495a7065c16680af03bf036c0ef80dc95a318bc2b585e6959f1d4c46a49718cba25c2566c5b9015e036a565c6e50aa92afe235852b157d2a1614f829715092b2615b820902fe06bc0b4866505be0b6c05e835700fa010c14f81ec958f02e443180d90b9e010c03e4299868a0c341738ac5071a0a6450280bd15852b1614e82eb07192b0e15b82d905ba198c34383030412070a53ec2bf14fa004255ecabd11012b0643384b911012afe35984ee957b12d443e42ff861a0bfc1bd824295771eec25b87c2957312e43dd4ab7894e12a434283c6956b19f42b38676917f0afc15e840a846f19f445f4235846e08d40114ab385621c02558c42f0856121a51dc6b310b20c1250cc2b706b627463578302933700e405049318d5e24c24a8c66912a123c633e859690c70afc23680b701da02b2430c6bf0d7613dc27f86910ec5217e15e830890bb196c336848490b7198433a84868b730ab416545b58b6a19942dc485981e6102a42bc0110f41215628c8a3a90a7198433a82bd10a30e3c243483b840a08243b0807c901b007c02d4735946a1c0439a87630c0605f2244c4b90911048e0398122802b1e9400a47b98f561ee23c5c78d0f151e263c987888f0f1e5c3c347a18f42215a3c2c7a30f091e063d487808ef31e9c3bc47778f5a1dda3b9c78f0ee51dbe3c8876e8ecf1e6c3b347f38d4e28623ebc441133510463cf84108ea71e743a9439180560e423ccc02911e10f2622083c8878b11041e243c788820f1a3b0c79f0ec10f0621c83c0877f10e41df43bd88720ef2208c7990821004e00984108013002420840118022104200ac85b00291ee643080148f171ee400a4789901a00523c3c83b00291e1642c80148f03217c00a477990ba00523bbc86300291dce3eb80148edf1fcc00a476790a200523b0c85500291d4e42980148817102c00a4391872200521c9c393002910062008014871f0e3c00a4395872a00523a8c7530ea11d2e3a9874a8e831d4c3a047158ea61c521fec77307f900063b980008e271dcc38947038f021c0a39ec7850e791ce63c287388e571e14395475d8f0a1d72390c7890ec11c763c487788e331e2438c40698f0e01a2350c78b0d41158e3bb856288cf1dbc23343fd8ece0ff2034c71d00d11c1e390806880031c1c00047038e0600021e6c4b3079925a61748968933300244e849458d662662091c079024524b64a2892c92a70adc4a94a4d8cfe29322c9c5bf0b2528662358a18934b132c4d249d58c1e27524cdc391133525ee15b897a8b9f0adc2e74553813a154a4c5c2b3131524d617289348c5b10f431645278876149a292c43b0a49115e21b845695530d6c55449b78cfa26da4dcc67b13710ece1c783b2809b0094026404b804a012a230c43f08c1117e21f845e8193009c06440cb804e032a478c26711e1070e01481c28c6f111431b41c1805207020e2c029038914de221853688eb0e4c23a43b5871e0ed231ac4450c6918e622286388c77111431d4571872a15c229cc4430a7114d6221853487930e441e443c587220f121e3c391078d291e1358a469547110c21f8aa2955f18944c84aad895e21f2555c685078616c2507c3c3141d1c8e39180688df702d400086fb0e512aa634186af0dcd2a9e36c864504fa1b5c322811b05221d3e3a7833e954b00e40f64aa38aaa2202550c20b047d098e04d8262953f15a40b44a9d8ca615fa54dc0c505b91be6000817d0df21e1c39a4a99815e2a5e0cb82cc952b08241814a938d620c0a548c20b02d12a3e02180e2951b144c25240c78d12031c16e4a8b885e10c41214a89804e009406c4a878182129a542ca4900fa0adc013802905b1)) (q (ReplayFast.packedGroup 6 0x314440482e903da065c2d086250c7e0d0c08d854298a305041ba8371049e2e7c46a4c4f85d202f40704c4d81c6048406f4bc78af20f2c2918bad85860ac451a87550b0215fc20f839a8af3148c4138579178e12e45d64b85858616041cb8b84978f2f1c2bc88270a460b0c2c082b1072e0e64380882d0f6a20a45c2883102820dc462584f516321d8a625c24f0a8a14fc045811b0e0d2f1e2bc852313e62eb641882c30b020e5c41687b5170b132424084f10a12262441b4579904e148c3ca817902e615e42cd83c7105a2eb44f9883110520dd41b78137027a1ed42648bc710122e1441783bb0b3e168c12e81a718871cf43834bc78e020dd41b78137027a0c9c3834bad905a05cc2918bad105212c425b84b9105e20c43da8b8516fa202441c832b18752eb641681731052000438086fd0f6a1cfc5d6808b01060f741ed83970af60eec4178bc7097e121433d8861106d2eb62918c05105a05cc0bc88290e3e04dc61d832f02360ca441c8bdb034e20c42d18b7d175930ee1b88137027a2354602c251049a16822bcc17902e620a42bc87010dfa30141b88137027a09fc38f4c05906a1f4c602867f0d0e30ec41c4c05849e0c743da827502d620a45c8880906522f4e1498706972306dc17482e105b607b405c82b9007a20922bcc579106e05e40bd817310521c041ba8861020617c460d87348af327cc418817310520dd409e836f0e022c34625455d85560ab440481b70d0e0ba416d45238ca615642ae8b910a46209c5b282c30af21bf43ad870f07ae00c409e808306e90f5e1ee83d7096e0f02291c559106a148c2e087d316cb194c47645239722156441a855b0ca6155c4148b6505861dfc0b581790aee1ed43e986430c92012430e825104ea0a4c55587070c5a07c4417852317a52e462238575106e156441a855b0ca6155c4148b65058605ac0bc817b105a1ed43e987ef0cf6301441384cb0b8201241f883ef073e0e9c1e1882f1886120c28488310282112c25a8b909887170441587950cea11b4235894710ae06c45484c058aea20dc329882d0cf61ed45b282c30aee1dfc2ad85591052113c22988310a121324241848108d220bc25b8c4306de1914586825d0c5915d632586bb0aea194c16185771809310e13f8c42988b05cc37e4c43872e310c4188829188a04dc3208371180a0cbc41b8c4b8dd220e2624c2c30ca61602622c08b072e311438f4c4782e61c02622c6410afa160c0ac86fc9887050424489f302820dc441484f509f6113c127854307ba046c04189150bd62daa620c565187f19e42c74c3d83b20faa61dc32b101130e604180850c91301660286ba986f0f0c5c249858cfa261261ac3bb0e0205642d14c33899a131c3e04c3196d2126256ac32915aa13cc27c8bf6985f1a442fa86ba95ab1af435f869315a930b61498ad58bfa2b52615c4f309f21c82614c19d03322352601cc030d79309e16685a3015e0ee42554c25865623ba611c19711dd30863478a26983f199c2424c1d89e6306e34986bc983313e460bc5fd0d7d305635e86bb084213cc3b14c1383920b0a608c31d026a0e32607c36f06ea2e7c1938143122930361468c0b82860dd2604c6670905301e28d851512293016325857c980713c42414c01953a0b0a5ffc5f10ec52ff604e83e897f70e942404bf9865a0cbc48a4bf58bda2fd25fbc27f15aa24545fac6910d752fce314862112292fc62278be897df113c4c142718dc609c41b24bed832e16925eecbdd0fdd2fae313864697d30eec1ed4be78e5602ca5f2c179039d25be312896e97c705e42c14a018c4a28025f0c5190a360d0a5efc3970af92f760c1818b1049244633d891097b7113c2a14bd995ee192c2cf4aff86e61b744b3813b028618a43108699122a2bfc57784210a792f5e0ba81d497ab11a42414bcb8d2e2f2a5e9c197036e2024195898d05912f460fa81f7032e06dc0c38835132220ca591c5eb16452f3e234847e979b189457b86dd0d2e2bca5e5c69912292f261cc83d4978f11a44164bc58ad619da5e1c4850036037a5e0c50509052efe34c86d6977b0e9c2424aef88aa2bba5ddc6510b3d2ee60bc89a0976f0eec2cf4bb5889e191a5d9c5fb0c892ec628c853c975f19345bd4bad877620ba5d5c4290b312ea60c1818b08192e9e2b285b6974b02bc2898ab68b1b121c2c686d09747132c24244db89b601540834ba181ee0c2a5cfc329173b04ec1b84b9b859a0b2438181170e5a02d25ccc75b07792e5e1338b96952b0af454a4b9782c208625cac2ad06560b2a4b5c2b712d52e4e1de875d0ec51c962d0859f033e1c941de4b91918e1d8a5c7c675171b19842414b8b814a032a5c4c64f0db126ce1738a5905b60b740df89b296e717cc5b94b8788ca23625c2c6890182243a5c1c21502d12e0615c82bb071d14863b185210e0d2dfe33e83a5125216525bec681099214b448249298cba24a25bdc5190dad2de613781c096ef0314238895a8ba3174432b433386660cc438344678dae195c28c846696eb197c2c74b738ab62c2a5b8c10d023214fa085c32302160dc25b7c25b04a2073a085c10b05f12db6316864696d7156c2be49dd856627725b4c6510b452d9e3b18b658aba1c025b1c27b065a0dba5b0c71f16bf05b437e4b5d8566272a5adc3350db10d7e1a8835e96b310dc21e864282df) (ReplayFast.packedGroup 6 0x26a2642c66919510fae2e183ea98eb170c63a4b838d0632124f6c68913d92ce615e8b82962715945894abf8a022afa091c06d024527be34489ee818b1a240624b118cf22c4248ecb3912392b463558ad095bf15ac56f4ae98ff22ba242bc82b10ad23f635888fc901b10b440647d780561f5a1e4c02b07910f1e01583c69543060c5504cd986de0dd419081430e0d32fe4488009197d335e0b081c299ab08141814cd3826a0372668cc4d0195333e04a804c999b08341844ccb863e0dc2664c3bb0966331e22783d496bf2d7c1614cc582da0a3446a4cc38bd21afa660c3a5090932fe448801300221dda1b6c64106d931861858127174128ee07982bf001e00142078a3b18c20c2265ec3bb17772eec24e4cbb8cca19642c84cb98cf20c3c354830513821b4265bc1b70d0e2e9a2ebc2a30bad32d63098246954b0a8c5524cb3868a0adc16d4cb1830a2a92653c5e917bd317e34480c8924f170434381b70786249c2db82a30536329a493c1b70b82317c4934b938a32145c5c949bd8b8626f262fc6730cca06dc2e08c5e995f170c2c749a9874a170c4d44cad8762165c4c085670a0a14340044ba78b7e2e9a655c31d160932a633a82d3095d329e3398ca4878b00ac1e24ca594b2031c03e404b970a012c0f94357856e06cc1ab82da994714645ed4b4396860b6a650c17b193f17ec4d049f18c4a27c264ec56d036216ca64dc3b5090d031623880c5095d11462288542993315645034c9788a20f7264ac39911b1324e16f812d05b5324634786d6991f006c0f64c8d89e21afa645c485090610a41da4c89804e00a416f4c8783de2e141534c8583660d8416d4c838c96168a640c1ef003207d263fc29f007231f60c281f693bf0ae44ef4c7b8ce2121a5b4cb6909390fae02083a907d531e60b8870098ef17fc4cb40c98146032262fcc5f05b607d40238a5898eb01040c481f698e70cd45824c71908a0a243fe4c6f90860a243fd4c6d90960a244014c6785720aec3c34c6587860fb2630c2690431317e012802903e931662fb89a081870aec52c807d01860b722ebc04703ed0db6577863f0bad092e0a1836d05ee055c12588d48193049c0644bd1899612025d6c2b9037a0b7a5c8c2b907210646002800f03212e160f7809703e52d9e20785e10612298e05180f693df0aec4f7493d8aca06240c083910b6d0b6649e82d893e30eec28c859f0c961b5a4bbc4690976244247ec6a90d662d22219c43313e10b0600982c08f2b1fb40ba87d085830044004841105822cca3a6c6910be21aea381c4f50a2e14fa2aec19703d9148e227853c88cf156c5b3433f98be20dc5d688310aba13ec27a8523104620a419f82c302e61c0c38087630ab61bac41c86210d2e119a19fc55d055a194c3278c5f106e2eb441884fb09ea148c411882915661d343b186eb107218842f586d90dae175c12a811b067d17ce31285a08abb1ed45c28523104620ac3ca8c65101217cc41a81b70d0e0b8447e804314b2157447b8b9091fb1e54415852310462e1463288090be620d40db868705c22eb441882eb18c220b447e882703da05ac2278489058614f409a855d18c60d4453142e185d60a8c14d8a5900fa02f417048fd836e0bac41587950b820124265893503ea0a8c47e8c588be7148c4118b85175a20c41758c65101220b462f88370ae6166c2ac8c670be61fbc14e86eb107218942d08bd1032e17140f68977030a2094635c0b9124517ce2cd8bad10623194404882d0f2a20a40bd89a112920b0c20f85f30caa0ac451c870107961d8c1e383cd105e31a60608689097e243a633c59b18c21e540168049104e0f1c2278be90a7a20bc28980c1097e129a632cb850a46208c1758c5f106e2eb44188573055a0b0c0b5817b02e61fbc37e829d0dd620e4632859b0ab218942d0819703de07b402485c498cb1d6c41a8c65005a012441384b9089e14f41ed85190781319641481ed03ee065c2e088ef104e2cfc09f848898c7030406c4c61897212d4413882d18a620ba62fcbad1062317627e85f70d7d316e0b9873498b320ac3ca82a3053601f4628c0bd01b92eb64148bad106e30ee5ff81730e02218430185f118371d8c27bc4f718352ffe161864f0562262438086bb09ee13fc5ff4bd382f618145e3c2c30c9e1aea5d6c5230dde208a5c2c7b50fa605e44168bad106e2f1c5b28b8510612eb65d6882702f2148c411882916ca1bbc3758831107212e422782c30afe2c642fc8ab30ec6145627a85170a790f3628a83cc93671a1c4d94bad82f20f2c5b28bac978f13f45424acd8bee265a542c989058515e62fd87ee8a4720b42bc8bc702d605e40b987d30a4620d42e087b500921c045428831028225744048829173e0dc41ba832717a52a165e3817302d605e43e98523106a15e42e087b500922574404817b0fde132c54289b115992576174895c8a472f1c0bd87ef02f21f4c0b9816b0af2148c4148c51106230ec54287b4987730ec1b74a858092131c4158795063a316440482e918b607b414b8a8511fe313a62dc2e910561e540d988ff01c531664148329064e1c043838c57827a3156149837498a32f1c0bc87d302e605ac2bc8523105205041b88375049e1ed462884b5105e314c4048b9f0e022f4a629c04909960ba406080de98a301240a0837504ea0dc412788290526))) (q (q (ReplayFast.packedGroup 6 0x265c34686951122215c15f830512620c745a288409adb0bc4203840907fe2fd46b688571a5a1fe4186884109ee0a3c5a28375021e04f46b78d718bfa13fc35f4d6f886a1d8c48a8ce504b2073a6b6c2f11a932fd421a8695055e34e44aa86bb1a920b0a6b2c409080e0ffc42b8443088a336c1a586e693fb01e420380f701560ffc2048d6510ae1efc1788435088611145fa84f713fa22445548813055a0b0c67288610bfa1d8a4fec2f1132e292c2fb84f109fa221444088790cfa27f26b4c02d03a534b617885ff1a593596203807905e603e269cc2f10d2a0abc67682fd05f22fd4161815704aa1d12696c2f1088611140ba899711222aa44728812958717fc35d4a158882110c2228a1486e70cd46b142f19aca2b0c409837310822234220840700f2102422183ff055a35a442b86a90dde0bc42588abd1a8a1efc69284a70cd20c7405d8a7685e322346b28409080e0ffc6b488570d5234e46b687f9165613c41b988410dde2204561881308861bac44882ad038e11046b788890342272c31282cd063a0cf419d85a1015e192c2af8b1b16f6145c43e8aef094e1514323813504ea0e3469682f09adf22346b28409080e0ffc6b488570d5234e46b687f9165613c4309867906e6210437788811586204c22286eb11220ab40e3844100f635bc433844f0a7a146443e8d2514de0c7454a81c09adf01ec5ab85bd030607046564d6d911a34e433c837310821bbc4408ac310261114204840707fe35a442b86eb11221aa46b28441050a05d40e78197034222245378cad10fa2af42de851910ce113c29e864909e228826b5c1a1155d34e65618d391109248e49188789ad32b0c40982ad06e621044468d6911220cd434d8d250db6357643e85191ab935a61b988411acf1bac4464d6586e62104446830f062620ac4e987f89ac71bac4484d358882110c69a4d5d8dde2202561c7bf111a0dcc42086eb11222b0c4158d5d110234842208435055e0b0c43c816d18d21bf443e8b25162a1c7c28c8d6188aa357e09f85429abb0dcc4208d5b8dde2232561c37310822234203807b00f210241a2830f0d520adc1828303158634fe10c800f01ed317e16d8c5f05b12b0e1b98841111a0d1435482b7061e0c14203807901ee0dcc420888d056e0d14354830f060a071c03d80a315860b9c3df4373911a0dcc4098d3f16893566220844502ce05842dd4d3f863a2bfc448828f06ea04f4197832d086a2c3438f8ab316bd310e62181aa966b0a3c4f94aff8886111435189958d061b9a1b9c88d06e622044ca86e91121265614789ae86e70ab414784350a760dcc448832b1a4a21f455e8afe86e722341b988850cf201c40e3807b06d60aa414789951a2a199433f88890342073c0b581750ff234fc3098247101a165a4cac2ad0882111453282c91112065c2b2867f0b750dce147843502f22f9451189c311120dcc448867f1a2a265459a4373851e288c5f2843506560dcc4cac995027630a26abc64d1635355627b8d5399ca1d8a6a8c4f11495353e23683929a9b110403d84450ce60af40e085ba9a9705840e04d4982da17f426b88d89a8f02bc24f4d458882110c2588abd120a21e268ac44307fe111468a4d4381720b7a6a0c19f03a527a634489e89a7f0c444158d3d863e2372125c6a90d4620ac12588909a77062c0c18760849710d41578b1511ce0c9434d836f04960dc2605c287181534e653088129a4334843df4d1b8882110c25d8d1a9a1f09d46874d3782861c2a69ac0c1095d2c3e331866b088211140cb81a1161d29ce32e8a729a671104222866b0cc616ea698c0af1a5f129c696c4bf10f134ae22084430d0a34a625f89049a4f05d40e74d258882110c22289cb05920b2c4448197015e2852690c4411a41348e26487be9a4321e46348abc9a3f1aec68ec4070812110c1ff84450d2a1a3c42b8aa91121346e34489049a330a1c48a4d178c9e0b0a68ac31d063e336c3734d13874a0f9a1b3c6d306cd34460bd89a09a1f0c741b74d0d8bd2265a50ac685142933de1598cf69a17065c6594d0999260d5c03e4d07889e190a682c17911612a364b78b1b07722a32681c2650c7134060198a350e1929060d88a4099ff090c11e85e902d615fa3b2c1830c2a1d9267ec28f0fc533e63068cf899f7185c307801299f318540094a17805e285a67bc335059133d6282850d160d33ce148827d15e533c63548b110da2184458349d186962742677c3b110b533b615782fd0586089435d485f842a217a675c34704260c0a42fc6b110bd33a6102823c952717745494a5f88e2297a673cc9305b605a4134836499cb05b43804ce385ce0b72670c6150b2d290615e856d02fe290266fc0c10f952dd63388b7499bb0e942658928958f002c56349bd801a26f251dc00b14752ce62b78b3899b71abc35586ad10ad32b622084450b692bfe28c8afe954f2c9c5534bf785262fda1b6c43706d90f3623283cc98972cc46254be188762f825f9c43d17e52bbe21b8aee980f10ec603458d8cf21632290c43b0a4129d621d8a74958f0ba45634af388762bca493c2e5124d2e4e21d8b9296cf1ac45b34ac98cf232b2061c00b018526f61748ac89273322449c4999937a266249ec5bf127932c613e8bea930319e44c04853857e214a550c60d154128ee3598a3a99530a7c65849a98cfa) (ReplayFast.packedGroup 6 0x359447e830f11221efc0f58995060a0c043398675057a16ec2578219111227f443e499580e2223418783ff11fa101c03c899500e22234187879f00f610244f3887d140632b42e08d5910ce086425b8ac50dde04d46518880940701c4446830f080e01ec03c8409111234fc4fec62500e222343cf8ac50dde04d44408d45134614645bd8703067a0cec2a1869715dd279e220840700f2110c257847101ed07ae203807914c601c4446830f07fe23f43cf844100f601e42048443060a0c0433a82bd1716129410c80cf158903563df8071111a005c409837305661d843cf82eb0b7202bc0f5831305861fe40bd89e7110a21e4016804901aa249443380dd111212c426484bf11022fc443e41eb815e1e7c1758071111a0dcc220844513ce03541c686eb03d622442da8b03111103563cf804910ce00b40578441088604d40a680d511023514253844f17b6280c43e49e78f3e0bac15980d9058605ac1c581ec8ec3005c40981970ec207144154761802e1efc4f387991026065c47787611a5621e24f3c071111a0c3c1ff88fd080e01e4180899586060afc07b476190fa01c444686eb1122204c19d833d061e0dac3cf82a9086a10243cc8b97124a088456286ef110a04d44408abd0a321c0c2a1845515de1d1c58b41c580e2223415983730591005e038888d15fe22443cf82e5038a22243128017032e16843258b1b0f7e01c44468aff11223574220844301823214671401780e2223457f88910f3e0b940e288890c4a277c220807b081210fc65982d905b6087c057867505761d8400b888507d6219c3df8d3510fa12dc65e401780e222343cf855919421fe414e8185062633fc00b81ec838b1e7c2208445036e0b6c33985ba80e3279c4408879132a22440e288410d6e1e7c203807108860ffc222851109fa28a44158d6515521964333881311ca1afc0b585e90bfe121c3fc880d053a0c3412349e7932a22440e286ed108126be06580dc924b1e7c22084451249265643c81c510821b4c35b86f10f7e053429d84c91aa22a8a492c5650b7e16c241dc79f088210fc2e18d128fbb05ac472479f85521f7239bc2f906de042c35e84d717ed0bc615487dd036e32b20e2c1c510561a5417889bf11090bc6178888905521f7422084450b7e159465685b1032e06dc33f8813184a2242178c79f110a0bc40e2882b055e1a541b586b705521f7422184450d7617a42fe85ed0bfe1fe40c3810b05861af441d831d063e0c8440986830dce19ac32d89e70b2e219c1cb873706ea1bdc09a84f1086a10fc22185550962249448a808901020f72492c4d309aa21e468d887d10af0eec24c47378bfe0aa421a8293185a1c7c26a87370cae15840be483b838a20ac1578695021610d417c836f09ae30b23cfc1c510561ad634a89be85e307144158b1d112107160e2836b0d6e1bca0e2c44508862aa440982f105121fe413f829304ea0ab421a88e50ac60ca468a871f0e0e19fc340887d038a0b340aa86fc838b222440982a90fba01ec1638c350dfa1efc433815302e601240e289251109158e21a83710b7223bc086844d82aa2352178c36f06ea0c9c194813d17ea10d438584f70206305c3b442a980f2071c60d82a910260bc4420828f05da2d141ba89af026a224468a87bf0cfe1a0444480cb034235a406c42f185e20aa440982ad089a2fd416188f502da1fe4186882b1a7213fc4aa444d85e211346a4882a889b0aa440982ad05e21ad43cf831d0696272c1648d250b72224443e80b10d1e1b6c36c851f0926188432b82a91026066417884350e021c2461487630522158c301844d0c911e7e17982f10552204c4fe81c70882110c18289510cea35346b2888911220684312868f059a1b5c2d280af092e2ab235ac2a910260ab44fe81c7088201ec22184450cd619b4331868d161e1abc16688ef112202bc18e84af060221f46a585bb1112189458d84970b490aa660d89fd05e21e7c03c80711a3a347c42b866b0552210435a83451a5a1aec3fc85e90bee0c344428879060234ec2cb83b110751ad6154884110ae0bc435b8407081220ac35a86ed14522202154c85705e21adc204899505e601c40e3807b06d60aa4147866b1a3e347460d843f08861aec2f485f70bfe22143fc83750d7a34ec2c88597026a13c437b85551866171c69981bd0ec2087c00f8240932b0dac42b82f10d6e0ffc66d485795860bc435b84070812110c1ff8445132a215c55486f2932b2b0c4208443088a2d145a3831d132a2242561c2f11a3a27f4561819510560abc17886bb0bfa17b4161816d1a730bc421a84f711b12b0e56187f905e210d4186882b055e34e42fe85ed1aaa0b0a69cc6bb05e12b0e56182f09a3f0bc468f85f7110a19f443c4d1f9a3e0bc260dc2f11ade17f460d8ce51a71306e1788bf5086a306a69cc9fd1ada34e415f8d73063a0c1433682c3055a204c05680b90f7d35ce1788d6d1a7235cc42089fd057e24c44488a4b0d1e35bc2fe8bf5086a1b6c2698d798ec635de6728d5395660b0a69cc2f11ade17f45fa843510561a5435e82af1a720b0c26b8d529ae70bc46b785ff0ff217a46b6800f038e01ec038840906d60aa46b9882b043e08fc6bac16b11cd35ce178828f06de0c741b58d6d13fa1adc1ff82f3057e0c1466dccdb0de535be1788d6d13fa101c20483ff0d76)) (q (ReplayFast.packedGroup 6 0x143468dc0090026346a69ac4bf108534ce57283d49a6304d42444d258cfa349249bc2e71a4206fc49b4b9185d206dc5c88ba714b20b7a697c2e9036e0b62117c1b705c1014e3008053045d34b60db82e103e934ae0a48145019e01f40df82d89a4b0ec42424d238762062c4784d218292051403e4d1f890a006c6454d1d818225aa4b0c679030e258268dc0110f15345606e80e3017e010c03e4d13864e09fc1b74d0980120044009877899ff08345684cfb8ffe183c5164cf98086052c0714cdb8c662c0a656c1610bcd3296309859699031ab45014c65837a16da62acc8906c61d824b2c1af12c930d62348cc098672ad45014a37946e0e72616c893096621a2612c03701c5306e022807c982f0a3c5da4b91807a0ba40db82d905be2b1c13180d8967b16fc4cc4b17807a037a587c67b09092c0e2dd87d70b652bfe317856b0b752bb60578aec9593182c2cb4ac78ce606dc2db8c8114b12b0e3558ab4958316fc2b289b514fa19da55ec50d14592ab6278848895470d6c15b82e294fb06dc52c8ba694e706cc03e4a678a1a141465f4a5985762e4252bc0090022004c3c24a2d802200240098014944319b432d8987930e255250ac0090319281600880130f01280e1d883ab082227f60088013071d279e008801300121e024f2c5690ced25ce15b8972937b0e9c24049a78d5e269a4d9c0130ecd269e15b8676933f009c01482d8932b17642084969830e200a488c397122125062b281870b2924e60578933832e249e18e82d8924b02a427741c182b60702491c50d15e12446278848091ff295c53387ce91fb144c5ed48918ce211ec2cb488d857e0052293c54509a6149a444c6c315b62272178c46905e1005e00b8d08910b005c4934881802e24ca43ec01719f521e600b8cf890cf005c56442e1802e0b82160c0170581030e00b80c29083005c652483b802e26ca004c0170011004600b80109057005c53e4813802e2b1a3fcc01714091efe00b89bc8027005c0094299802e0a623cfc01714b1098e00b826286c7005c1b1435d802e0d723b0c01712d11b0600b89388ac7005c47f44e7802e250203ec01700f90e8e02083a318c9111635782bd14590eb61d684808887005c2708011001210445994441927a271a21fc5c10786269a21ac5bf0aca24f44cc804a881328842be440789ce19da1b9c38906fa0b72178c4bd046d0aa63fd8b2b112d092e29f84170a8507ae192837081ab0adc16f407986221b42038c31f06dd005e00b884100e2223443c8373063a092c06a882b00f213c4284888102820dd413a82890ff21b24038888d0622210444081410886111437a8aff0dce204c4a888e501ca05ac027c04f020d01e643c807901aa20ac00b884106e6092c038888d0cf607ac36883110ff20a241ba813502820aa455141eb8bd207ac03c837310f2005c420824b063a01c4446867b0886111437a86e70cce120c154c4cb0f7d07ae03c837310f2005c4208071111a0aa421a84c710762214374889106560cb440982f1111226843128173132219140d382930e7a2c3203cc0d51056005c4208373049601c444688790cf6219c03c888503d6101c3688b2b0bd21fe414486450c92113c44086e911220cac312881311121a1c492440783d601c444683110ff20a241ba89f3026a22046918aa283d701c40f5888c80f3219c06a882b002e21041b9824b00e2223443c867b00f217a42fd87f906221b440f5c4f10a1222040a0848881ab0dcc18e8017108201c444680d5064a07ac409424b80e2223435186a911220c94415407980f2219c1b98071111a21e433d8017108210fc2218409049614242aa8911026a1ba4336837511221b4414483250ff20c44415407990ce0dcc18e8879002e2104038888d080e01e4204824b12221b2c36086e90cea11b444880f7064a0c14415424b802e21044338373063a01c44468435088611144408ac10495102600b884106e60c7443c8071111a10d422184450962348c440824b849605044cf89f3089e23242448bdb04fe190c27a811b0daa2454448861f0dce19fc44443ff8776331a1b9c879002e0dcc42042f18f3e1704178437380e222341b8813502821efc44084c90a122a8a1b4c689056e279210cc0850c8d050e0a18c5483d72bfc44841c582ae0bd206ac0171082239c18f836f052609fc2b1401780e2223400b8d6280f7115459e4017802e0c743cf807b00f21b4c06a887d038a20ac1b48b03111206dc50a80c10f7d071600b80d5063a0d1440985b90f7e21f422184411a61035606a80711ab503562458017063a01c4446879f088211144408abd160a259c28c89a310561a34325864d0d2e1a6436e8889061e0d1424d8629102602c4577853d09e223bc0cb8cad0b7e1704442886701aa17a453986d081ab10d42bf857d02e6325200bc7bf038a224400b8071111a1e7c17580d50d121a1c43e88890dde18944408d210a322dec325864d0b42126c0cb80af05b107160388d6681ab204c00b8071111a03544158373038a1a6c4c58b03032e1b6c0578889142a357206ac6630cd201c4446840700f601e4204830f06060c1469f879f05d601c4446840700f22b143778135110203dc05180d510fa2af428c8bdb10ce012449140d58882110c697401780e22234220807b0812110c1ff8445002e204c3b080d51056) (ReplayFast.packedGroup 6 0x6bc6c54cd199a2037a6d7c0271b5d392e012803d10a1336e0da8cda96bb0c7c5ae454b8a961b9a640c4871586320433b47378d2a1cda724c1190b71391e0a58d210de93916193827706dd330e2788cc29c8706dc4fa86730b6d378e3068de295370aec54d4e41830e2b2271fc1570e0138f63b18693182938ee0bd88e49c73055437c4e37836205a271ac2ad055e2022719c35b05b538c6418831f103138be18f881e9c5b178413586369c5710440088b889c5305dc0e74e2796721dda712ca7f0c6d246627489189c471a0c55489451231388634189de9c3f17845cb4e1d8c0e1afa15acb270d1e222a0fec2b503fa263a70dc1ad02d133363588ccc9bd710b46f54e198e02385e55981710585384e709889710ee363a70ac00b00061e2a709c89710ee0cb41978c5708353846369836b0de916060bc8b650b0118ae3158d449ba7374c6cc8e0f857e0e42706c1710e12382e30385f50ed138263588ab49c0f1acc33b4e058d66280a701c55f0b3d38060cb8aae974b1a6c5d2898a99cf05a41048ce69bff370c1da842b04812dfe2e18b7e80f31aa403c4d678d52359a6fec3b109010a361468df29bcb18942cf4db580420e3a6d2c46b1406120243ec87d0da1337e0248db48ae31d043c1447599be22920b3c5e302ce15c2055c0ab08e92e26004801316652ca60868b290c9e0b2a0cec629033a2e22089c1150226263416549618b7e2582696c6871a5933b634a8cec958319f45604b918d0e2e4200bc2b7002d31563418c54941f17045074d7b830635ea448c68911211d9633e876491131a8c4444227849e089a6a2cb311b49339e15c8ce699f30ba467c4d2d85ca34b2399c4050e652b063438ac09a5711a46a24c8985ce34aa5c8c5bf1721005e644801699e319e46784d8b801a362a62ac2e918a908be343822e958f19a45634a0f898a283a59ec56516790e8e2e083a29a3b0c446f24c458aca31125dec4cb177930de25e8c3694fb19a453e489185ce347232fc65f1121269e34189a6928316fc4a047658ad21d9255ec50915792b2633c8ac895471a0c55149738d0625ca57fc67f15fd31963438c649b8710b46e14d4b84ce352a4b0c56512c137ee02181ec9bf31914323841908ad37ce09e8374972b2e541b88df311c937de34382da939f1a244e74d8f86de0dc4149827f1b1d1cf639e81a69beb184457449b3802200244d94acf80122b3a6f9c10d089937c607c80ac97670a245d94def92660eec36a85a49bdb2e5c53bc40f0d6229da67cc99f19f21d824fac68713e937ae00f83b29bd309642d0476d8c2e2bc238ac7150ed9379e3ab839a9bcb183c106823e9bc7159c2c84de18c2e1b4262dc4f718b5371633686b30d62371268ccb9f185e34646074c29805e30a2605c1710dfa302c38f444d86de0dc44778087049a11326c9c3751aee364a6c7c13708352f663128bd89593159c5644bc18cf611ac5e04c458b7e363a399c60f062208344ea823f053e016a38bc81713e2203a20dc71f0e0e31146a942278a8a312c0458d530e4601a4399871701d6041c20d822700a9377e13a836e9bbb05540d44ddb887a10ec36e4dd9830a07c26ebc18502fe1e22674c29719d130c625983bb1861375628c84b30a452e965d286da9b930c0c6e483089ba715b415e8d989ba314646e7c4b50a7d37361d485989b7718946dd4dcb8dba1b6c34c8bf29b9304a407b48e9857e23a24c8c1a11321371e126825117132e24164492d925a00841f64abd8a0a2af269bc13b1a6d371650184869b87007c1da4dc18b6e16c40ad8b789b7f004400487669b2f021c6cb4dbd86560c944044c8b991600842424c2b98561c7a5b0cb2d16c135ee33c8d7a9b7716843258b1a9b730aec00a4933877624ca6dbc1b70d0e16fc49e895c9b6b00f46454db3809236c61d285c307d936be01280de87df0eec434409d80920ba42e1896507de0fb41d48947170202e4070809d0d81351e013802900e601d44cf80d506c924ce6a389329b5b118c24c49238a0a248a6d5c1f902d136a608b849a88eb13ac23a4da790ee2d8a6d2c24b118e24526d1c69b1635368634480c101be037404a86c09b3f146424d4d9d8562107c51c4d9b82f2239a6ccc6a90cf619da6cbc08b0a85330633e8cc09b2b04d406d4d93851a1c1a6b7c2b71add364633a8a5913d9363e33c85949b1b05542d14d8b82fe07b414b829f00f9362653a8b1a9b0f06cc0f64d858d361b626c1c6fd0e76069a499c4990c9a194436d89330b45360628c8d579aae126a4d8c9b101b107ae0a081eb06e220b418e836890a30e4c4284a73933e29cc16c4b218d362c826bfc2b706060b6c66bc26719ad35f6610889a9ae7146c24f4d6f9ae635ba60dc025183535ee3098b529ae70b8c0b083029adf0b8c1818267038535b6157869b064a07ac07d82f888a304fc2284b6396c635dc6b4837506e20a345864d69826e04f43834d6786222caa6b2c32f17390efe21c83be9ac705046aec28906e9331646e88e7165a27cc1918cc49ab70c9446e4d598cf614142868477178a19dc2088009002600441ca44af8a6e12ba5d6c68717592f163528bc498cb15b46324d5585d2030425f8c69078e012406f4d4d8e2200c26a4c3d9132600c26a2c0c1097e31a45e1839094fb198433981b7167a29f269fcc690fbd34ee37587b69a73)))) (q (q (q (ReplayFast.packedGroup 6 0x19f43d48dc5194a121c1d883ab10a6289c4c7868f1c6e200c45c830d13a224c454a820d1d1d329633e86710cea11ac236898f10060c346e48209041a1e044f38a03031633825a5ce9317ea265c35f84f90e422d2a615c323064230ac4aa4c6d847a0a0e29d86f6847b226433e82830fce08f469b8481090e19c46528c6d09961f22652c187194934de11e884b050622644438397074a21c422784b907ba31b46b3883511ba0c8c19081431a9a1c1a636c84b10e2113c29d8887100631b445e8ae31aba191c12e85ef1a6e1bd43c186d30c59252e0c0894a9d5f3484067893e93ff132c6d9423d847a3abc41a423d913227fc33e830f16221b4430889e713720e94438823d0f913abe44c89ff1d4a200c14187e70ae6221c15782c30f9205ac0b88b7f0e121c0451a88710eb21c3422784b91d5e192413c828b0e0e00c409c83dd11920e72757c8870bde18043b186eb0a2a22e2141c89913fe2cd4425828310063a961898b2a93ff19f433689ff1cc90a0e4e9828502ea23d441a81d505620c3c3548a351d4a1c343248283089e00ca756c1e90b1d3aae02482eb03ed3aa66238b189d4f0c745624ea58bd217ec36886791161294e2628a529d4709f45da4b7f89962dfa4b4c2bd068a25a40ca4ea18cf601e274fc2d501b13a762658898847708ec00e81929d3702f406c4e9988d212fc2414c0d855e0bf25b0cc0d16c13a4e34984f30d713a3e42c89e6833b0cec0ce49178d36245a732c6a70d4a279a71bc6950d1e20d41a588b89aab1f9c59a88aa98230c7c5cf844c97ff212c14787e718da0a4c13f8887113212fc2348d55103a23745cf841b063e22c441a8d251d1e0f1c749497d8cfa37f44808781030625f207ec695063e0acc07e4a798bee27124b4c2e5035e317a481c6a9116e1abc45c88990bca2b3445845e58b1a1f9c346865b0cd6179441a8e050d7617a42ff89690b2d17962f283ab14411796157858d0fce1a3432d866b110e2ffc45c89031822279c2e585e50d7639942fe85ff1096200c08a8e57030e0a742cb82410762016c27b8a7898232ffc45c82af0b1a1f9c34686630cde221c3d484d1022a395c16189550d762fd421085ff122a2bac3a2807f103a0c743b087c897ff1ab435589e692071a344814a058d661ac44f3458d8d6e163434686bd09e2281416182af106a371444c4a058cd6196c35b858d0d1a1aec2f4816b0b2e16440e38899074a171a2c6c8b11a0a22dc4438bfe847b163450288b1079619ec00489b90d4e2f041cb8dc30036008436884c90bd2186445585c5089e3a6413a823d17c61f9c0f881f705d21e62502cb11076226e4004458d98222c4450286a717822cac26488031156113c74c8c6d050a1f9c175858c98230f2c33d87a911620ed424089b910b6121c25884c9097e2814338866d08da0e4c45588a30b961b4443e844f0bd21774401817b1c6e15fc32483990c9609d46368285051609e437587e7180e22e41758bdb18221b6a2c6c67b1622281423589b90d4e2f042c683970da212c4264858b1156113c74c827503ee00b41ee4e998cf61a9c36885e90c9139ee33e847f16a62b242358e7a9d2f23940b886fd06de0dd4689810f0e3d3a5643c8b529d2719f425f868108d2285c23784850f020af46194e919162221c6828bfe9d1f061c5bf4e8d855e1a5435d85fd0e6d135626a8656972b0cac5ca4c318bee15f246ac1a1077630c450385a50a361584468825d11a9371633e8dc4978f05d42ff8bc698b701242e081f293c715944f146058d7e181435e869118b511be23784a50a5214c437a4dcd8b863732745c27d05221c8a50bc471017612aa4c7c4fd1cd5235650b88d483f71a6c17c898f01ce07ea05ac2cd0592045c05a47459cae263c36c85d502ae1d12575ce57066a33dc4c786d902aa2baa744cd131ae22fdc1948e5a97ef2fd427b8d71122a2fdc6f94a1d8cb22872743c4ff11b13a160c8815f1b693a0e71a82c29d0319d471549fd874e0e7c4fe4e7f92320c0273ecb7f0b8636cc4da81810721222637488889c6f160c2be816b02f623fc2ac876f1c6e200a444c4c711121424240839f0cf6120c33a8e77074e0e941cb846d12e222d43bb8e7d0b0231243f5816b02f6201c1058a910bce09bc0d8863a9cfb131c28484810cf6120c444839f0cea39dc1d283970bd2183c40388b502f6160a0c7c18f02b62c0a73dc6111cf11db63b687f09cf31044009800900220e3c1c9847e9cef19ec5e084830cce38aa6eec1cb1bb928be33a8463145e0b7a73ac627033e1692739c02f0522074a673c2b919cd2e9619a8ba496b71a6c5ad4e718c2a18345784e6f8fe22d0469344a189420f123b6c60f0ed938163588e049cdb0a4413e89149cd717fc35f4e698d2217c435c4e678eae1daa732c3251cc1398e35886769cc31a3c36c836f0c7a265a6a7c565136e08dc4da81811a9d38ce28c849e9bef0adc6fb4dab8d0638ca66ac2b305920bdc0cb8daa868f196c330834719a9045619c82f9022a1b6a72fc7af0626274c3d84e118a763842114c2290c8d34e62828d389cbb30bc35f84f90ec5380e30f8e029cb713dc1b78371026e2fda72cc2af11e531ee63d88f09caf0cdc17b82570db1395630a860d0021270e31e89c29ca712ec5e74e518936126405883be9c530a147144e4f8dae1b741278bca9c9b) (ReplayFast.packedGroup 6 0x1d3611e88ab06ba1bb4425458d90060ab445b8a4b114613c42c688348bcb200c15685e5047a22ac3e4835d1096053406e80af0b720c741c686ed061a22e445188348e8b05ac15685e5047a22ac3e4835d109605343d481c705d62b4c0f6874d01ba010c2ff85f7015e01f4166824902aa29ac0d446e5916e0d243c0823d11560d7442586ed11722b3445888990cfa22dc11e88ab06ba212c3e482e7029a1bb445c868f0bca1ea4525874d09e217a42ff89e710060ae40c18299141225f45a988350586300c1d287450cce171c18e8cf886930d2427888b706ba212c11e88ab14961b921a4c8b7047a22ac1ae884b0dda22e43478349106a0abc4438903103a0cd457549038bca08f445587c906ba212c0a682e718a1221e45b823d11560d7442586ed18ee22e21a4c23d11560d7442586ed117222dc1a4858d18ee200a2c6c899116e08f445587c906ba212c0a6830d158a1f9c652858d11622a544f3478186ba212c3d488810ff21f9c5e388028e9b08f4455835d1096265c372c6ed117118160ee82d88bcb1f2411e85e5115515c62b8862c8bcb132444c435d86ba20d468288b7110e3a34190832317ed0d76372835c8a8f1d3427b88e50c0a05cc743435d9a0a22dc443835d0ac61f9a1aec547103a0adc682836b06ba0c6c3e487bf1a0a22dc3e4823d1156221c44c84c90bca13c44f38c3b1161179668288b70f9208f44558a4b11721a0c67c456389ee2fd46b88d7886bb22641ae881d0a8f341466188b686bb0d7440185630a8e1f2411e88ab09920dac68288b7056e1e042f2867d06060c144808e2d1c461bca3c0cd05116e2f4c45845639a0a22dc2788e6a8a8f0c7445e435d9a0a22dc3e4823d11561ea42a38563063a226426485071b9e0d740a5845b1595158e44c8d05116e1f2411e88ab0f5213242838903152a279c1d6878110c60afc1818305040a028c748856300fa036c02187e693cf1f2411e88ab099219f46fe89010f01151e682836b140a151c37986e51a0a22dc4438e89103a25ec7128aa88dcb0c7468288b7110e1b941ad8e8910391b966828dcf116d151e68288b70a8e0c743728dce8a8f08f445585470a9228144f384e909ca0c145c6889893cf279c415820d1cfd373e73088b89a0b22646828dcf10061f2411e88ab099219ec2848ea10c1e185c49789e69b9f373c54e88b09b9f08f445588990a121f24264867b120237f43c0815305121ba445c888706ea22f41968d558e0235a2682c8351a0a08f445586e911720c9445e4d059a0a22e411e86e9115534161928bff8d360abc575c74511cd282615682af103a20d41a2830d071921c60a28e9a89c701240608a53127e348211ec4e30fce08f459a884a847b138c3f3823d09e2221c43888b70d7e2fd435e85fd0d2635e2438cbff1162138c3f3823d1412207415688f50586200c0b586130dd622e4451883515d60e1c1bd887095d70c4c68e824708623412451c69b15d521c65ff88b109c61f9c504881d055a23d440186eb11720c4c30982c302d61f2411e87a90d522a546e7838d0ff20a846aa80dd01b221c445184c50b8e013400d859890e308f42788dd51d3a21c26aac0b71aaa1e02504cbff1162138c3f387c9047a0b9c5048803050a23d44e98175039e0aac32a8835032e0d1444882d91b56228c05788b91b3f12d46cf4a098f52088437583131172333441a82af0d360b0c0b58745063a373c173838d04ea1fe405e80d914120b626e7c3130c260e2c0a48247145635564338898999b0c4c354829912f634825ffc4e30fce1f243d48ca502f2298454e88b70586207440182af106a0c44354897b17fe348414c4bff89c614ec6aa884a89c7138c44c4a5d8d361d12271ca5d1162138c45b823d0a1a3994666884b02821f2429d86f5047a13c44438d8f028627cc1278bff0836228c28d8dce999b138c45b823d0a0a14344f38a5d11621f243d482eb153a200c189829d0c1e1bac66688b9106a0abc34d82c302d61d1411f831d040e34841c64a9d91e605ec2fd8a9c94bb138c45b823d1132141428689e70c1626a4438844f0ace19e43e484f1091212e409a814110960bac52e802d07ba0e5c7568ac894bb141428689e71bf62b240b58181031223943c08a5d103937ee23e80e29b8b13c44aa44e3847a13c427189551069138e271823d09e239ac4014cc3910e3a22271c4e30a761adc37b44e38d6e1f2466184e302d6061c53c88b089c70a7418682eb047a14ec3d48247047e10c42888205140a138c6908195158a1e646fd84e69987330c11e4d059a0a279a666c20d0c1e0bac14e8d1d048600740bf8a2b0f02052402182bf01b2028c6664d378316165a682c505113133861a282b7060532962fb85730fce34144e2423d847a22625efc7071d52245211ec23d0f9127465ef89b8847b08f44588c5d116e19ec74c88a313a2132c652887088a3113c28a8dd50a3213ec2a1845102722fcc7278646994b221c11e88b1096a31b4425844f18ba22dc37588b91baa1464081854298db12d40a089f302862f6c13f851b0835274611e84b51162317445b867b110e120456d8bc1072e27444258141189223244638c4708ce2c8c2be49d193a2160c0bd880306261b44307861713cd27462f485fb0da20c4c401493189fa1afa11ec23d116e24c45148834926308f445b8c6d1132)) (q (ReplayFast.packedGroup 6 0xb3e2cd8634821716a411e40758b3618ea039c5a7047901ae2d6823c809f15ac11e402b8aca08f2014c59b0791009e2cd85c4804b166c1e3400d8b36171a005c59b0d15000e167836b009e042c014807500e601ac012879d001a000c013800b172a1ddc490878d0d5e132406d813506e20c741a4802b06ba0dfc1c2854b0cd2199c1858483041a142418d438580d6000c1bf840500b6042c16782ad0f1a0094013802900ea01cc49084c901b604d41ba8275058605ac2f085d9048235743c8437f8052013c08582cf0006002c006879d172a1ddc035807500e624843c684c9004a009c06d813506e20c741a4802b06ba2afc162836b1b5e0bb40e386af0822141c2408483140619d433387a70616152c2a38a4706221eaa1aecabf0d5e2544182854b0cea120c28383010bc210421a4c10b058a0b3c1b5878d005201ac03a8073124213246d782ed038e1e7433d867d0f56151c3d342cf8f2e00a403a807300d6009401389210f1a1324495404f801a000c005804f0f41089e22685b9021b04341b8404f801a000c0058825021600a4012800d0006009c005878d0992036c09a814d19961e1a015c07300160d22014c00d0006002c3d0810b059e0ab4161816b06ba1eac113802b0dca12fc3d184cb0f360034001800b002a00a4012879d004e013c3c888f511e605c43c787a70e120bac06c81f3026a16fc463823d11920eec7018768809f042c00680030016013c4128c730dd61dda027c003009e100c28289b91ace0ed21aec10b055a0b0c0b5822700561b9425f87a309961e6c00680030016005401484fd09ee1afc35e864b06ba1dbc1bf816d02aa05cc3c78a070f4e0bac14e89c70f510dfe27b84fd0d7a1a443ce8d7111b10d763ce8e0c844f042c167802b0dca12fc3d1800d0006002c00a8787119a0d741bf87ab0f3a042c16782ad05863044466844d028227cc46384fd044d0dfe039806b00ea1e7408582ad05863044524844d064e0c44605879086bb0034001800b002a0b3c085802b0dca12fc3d18787119a0ab43ce835d0f560b0c22689f302161e741498ad486bb1b9437a800d0016000c3c3802b097e1e8c265879b002a19ec351837f0da217a42278ae30ede2cac307861706b90dfe167810b119a1e74278814111ba27cc463831f044d00ae006802b1c290d2607b89c1125d05461cb83b50afa17042ac823c80570034001800b0f4200ac37a8025004e36bc1c480da809f013c750860f0bc9013e03580030a1a28ac4ea84108057009401380db026a36bc08582cf055a00ac3d1800d0006002c00a807300d61e74161816b02a2231c175837f070a1e3c47a8d770ede1cc437587ab11f228a427e88610a3603ac2f4804e805701cc015802706910b3e039802b001a000c013800b0962163416780150f1612d43d18349921e129c32c86810a6e137474c42cf801a38542c682cf0f5612c4085802b0f3a0034001800b06921e1c1cf81c7172a1ddc5be87a3096e151c3cd8db30f4d0e7e1a4810b09620b141768dae869312c4012802712550b3e006800300161e8416783490f3612dc4bb87a286930b3c1cf83490f4d0e7e28484b117f50d2616788890a1219ec258810b001a000c00589770f4612343d4839f0692209448b848f13150e7e284867b0bd21d341cb839f0afa155c241802b0052199c23589950b751d360158029004a287423f83e90ce2111c53885ba891b12c44bb87a31112142433d810b00ea01cc035802b004a15642468a49069217a42be839707d2111c4c143498d520d24368448d85661a6c48b8409891a195a1a4c10b0f3a0034001800b061e2e543c342cf8cf612c4085807500e601ac015800d0006009c0058015096a12e43d1879b08d2243c253895b0cc61a042898537047a1eb437a8505122e2f3c1788a49072e1e9c18785590811042e3c9810b0d061eb4167800d0016000c1a48d6d0f0d1d161dd89928bcb185c208410b82160d263c9800d0e8a00a4006802705b20df45448e1482171e4c085800d0016000c3c386d31a8e1e741a4878a8217003400580030f0e1e4c014802702160b6418e85e51c29042e006800300161ddc085874d0dd21e923a6c00d0f261d343c782e91c291d36006800300161e1c167879d19890d761da89b90821042e3d5810b0f2e0d743c98029004e1d3416c831d06a21eb43d18025004e1b9406c800d0006002c0a6885500291d363c9800d0e8b0b9c70a410b801a042c70a45e5804a009c4d8410b8f5600a43c98027059e1a54012800d0006002c2f2801511ce05ac085878f05d207b468782d882170abc085879d16c11796035807500e61eac1678793124213242f2878f05d236ba2f2c4c90d2a0abc012879d004e036c09a810b165a364a1aec00d0006002c3d085e50f250b3e3c9807500e601ac52482cf06b91796015800d18d238521aec00d1c2a009c0148aa30f5a00340058003056e0b8c1a2878701aa1e741a4c2e906910b3e3c98027005201cc035807514922a8c1ae8345059e1792372c00d1c29179637a800d0b1a38542648dae8b1b0034001800b0f410d763c9807300d601d4524899f004e00a455187ad0f3a0034001800b0f1a0b9c174878706932d8c3c740398072376211ec23d11560d7442586ef116e0d243c0835d10961b9440e82ad05861d143f38bc70bca1d3445c83790b19) (ReplayFast.packedGroup 6 0x2b246f183a5001a2d8c52488af165a1e6c41848b98c2621fc55e8ea110622cb452447338556194c15682af103220c43548311152a29fc1818abd1d421bd46b385e904621a0c4548ad50afd089e0ba88bd13f623d456881d504b2043c158808115ad07162ac825508360c84602836e80e712c45e0406b912a22b40e2806b106201cc41a87ff055e315c45e825505860c840b88ad680e70abc43f88a91b1e315c12a8aff058501ae0e2836b0dea01ac55e86c900e61e6c2db88a90ffe07e414485fb02f608b2035c06b080a103c03988a9153a1ffc67d8311044d01ce027848f0cf6182c20888b10b8e16b452285b5135611b4442406b891e1aa433d806b1d421ffc54e88a9082200ac2e389b50e66280a035c48f0d5219ec43f85e90d96315c45c88a9153a363c3ff831d0c2e18cc67d846b121230040358819056e269c4a2803980e600e2035cd1306522b6201cc48f0cee2514182830300d615940788231007201f2484c88d10b20c1245cc6a90cf61844208802b136a28b4399c88d121108ae26588b8838b2b8c1b5867b0dea08ac3ff8c57044e1b341888831055e239c0b587c51d32227c12a81c506422b6456b8b7f02aa0564503886c838b095462b836f06e209fc07d81c515ad0956191813706e1089e3518c570cf61b4455e82271062083450c88191a2623940b587331a3a219c14b829f15b2042403e42278d4619ec3688abd18ae21fc17988e7044e05ac12a88a91b1e0c8c57fc32115b1095634186a30cf61b4472088670cbe25f4561422b953a0a2445e88a906ea08ac0b58171021e21fc09e87c516fe2bfc12a832115ad2bfe1448e9684ab20c4436831d0da621fc40c834305d20da43138973113e23140578cbc8457043c43f82c3056204f408086fd0e3e09541154ae390fe17a43648ae30ffe2a7414488bd11520dd43228649021e182c308861f04ba022451684d108d62454224886d046e132c3e24ae38bd208845714afd872e26e2575ca1902ce269a571c6130c2e22a467d855913a12b7e273830495ab1aa40b58179115219e43098d67048e10c42214ad1850a349a565c31d158f02bc2dc4ac185d62afe1bd8881156f02f416c4aab8c4a0eec5f68902954722344188a8910320ae46dc4a898c4a2d6a446c2bd111929f641a867905d6065c0db81b51032265467b88ef10620c74354830f071a0c0c0eb8b970c1622c2538c31d184529be174884a94d7198432e848f036e0ba416f82db01821b8c33f4a4d85d206dc455422790fe20647188226889b02f403e410d821a1132524cd931aee35a2520c2bd041e386a507c2a314a1282600782091b912816234848d0ced27f615588f289c7265452884e71589048e273807d02460e32001c00309c527d60018ccc93cf000c75749e38006391a45cc0031171273600189fc938f000c74249b780062e924d5c0031b69267e0018b88813b000c04e485180062142117c003045d26560018d2092ff000c68a479380061e4a3c0c0030f011a2e001868a8d0f000c3434637800618da440c00311010b8600182e09083000c420497d80062e024b1c0031751170600185c092c3000c59948598006216245fc003117d1fe600187f890a7000c429438f80060e3a1cac0030729102e001840a928f000c4a3440d800610321c9c00307251006001840092bb000c55b429980060a623cfc0030f3d098e001826286c7000c1b1476180061d82273c00309cd01f6001807c92b717a449849419c32218249ec0c105ce037249bc67b0a12394a495c1b106b9249e1dd8d4889af1a5435d895519da135c7054921897a1292487c0030f160dac200840b081a1b4c37a87a10cf614ec2648abd1cf124361428644895f1a244f680c1098612ba481c3bb0c4a32f4057892717b1166e03b8ba082cf166c0b348f98b3638b211ecdf7047922e66a7823c916f336c11e418f831e08f2458c9e3047922ae62d823c9133166c58448879c8608f2442cdd30479215664e823c909727d411e483b996e08f241ac96104792076622823c9007166c6bf47e79ab208f23e4cdb704791eb62cd8d6e8f57370411e47a9986e08f23d3cbad04791e965e2823c845f08bc11e47a3921a08f23ceca7d04791e6e67f823c8f332b1c11e47979a5e08f23c9c93704791e464b1823c8f1f2bfc11e478d958208f23c0cc8904791d364a0823c8e63319411e46e5941e08f2345cd2d04791a1e5c8823c8d0b2cf411e467f960608f21d1c3a3047910fe21f823c8c77166c66b4441888208f2222c445047910d621a823c8c6f221411e463592fe08f2319ca41047918c65d3823c8c5f24f411e45e5955608f22f0cb010479171e620823c8b8b257411e45c1907608f22dfcb77047916f6589823c8b772d5c11e45b795a208f22dacadf047916ce57e823c8b6329bc11e45af949a08f22c9c593047916b64d5823c8b5726dc11e45a9938e08f22d3c9cd047916364ad823c837706ec11e41bf837e08f20dac1b5047915b62d7823c8ad716ac11e41b1836208f20dec1bd04790f0e1e1823c8acb18cc11e454b8c5e08f22a3c6310479129e2b6823c836f06dc11e448f8cfe08f2246c685047910462df823c8793170411e43c78d0e08f21cfc5bd04790e262cd87988387166c0e143858b3618da1bfc5bb04790d762da823c869316cc11e431b8b6e08f2185c5b10479))) (q (q (ReplayFast.packedGroup 6 0xbfc18688c510320d1415b82e50f8a22540a7807d0ec2198c4bd48958242047c4a947c58c32211c0a487c4903320644628619108e0bfc18687c5028a26540a4837d040a0c0417f82050c32211c1868347055a0a74161889502d633a44a1880d000a03dc4e084eb090d231630c884705fe0c344628ac50f89231630c8847063a0d1427388190f8a0ab430c884711b602bc16548b985d222ba086c2ad11ca043416548af817225ca120c9db048122b615d8d429157083430682449153055c606489f878e32ca20ac4150736399c22b488d8c3a0dfa436c6bb0c9615f46b88de710c11ffe2e189d88e8b37b467046f782921702345c3c90cd30124345461980161adc1b586f68c0b0eec64145e1856e36aa271c67d1d3110b61d2867d13fe289401442ff80160bfc3ff435d85d628c217fc5ff10fe25020e0c68f0db10546015867680e719cc1bf406b8786285a00fc4bd0b19002e456889500d6007c00585050d4e1ffc423867b02a21f8c03986d1061e247441882af0d362f044dc87c5164a045447988e7096212fc1cb84cb115205ac0b8889f10da22c43a28ad680e701cc0a8840f0d4e11ac3f187ff0806186406781c10f8a21b428284d10cf621fc161816b02e226e474c83970b0e162c44f83c505fe0eec70183d50892236217fc40f108e247417586d30bc219a453e81ef1a060d720e0c84705560ab4157881910621e34172830f068a0654670891d172e10b44488c5e82a31ffc28286a7108e19ec0a880cf10da07042f4828502ea134443f86450c92112448e86211aa61d8a0e0c6d1061e274c418415182a21ffa067c3a51371002e00587c48147182c2088790802b19ec55e84828017007c03588ad112a005400587e30ffe211c17389d315a220c40cb86a9061e0d140ca82d9024e02e407b4015803e1ffc456889500d6002c3f18a551031002e3ff8015072e002c50180cf1151002e00a884705d61ffc33d86a50016013c0e08819045e06dc1e380a305fe1e9415d897d094326ac64740a385d619d423c80a3151e1702220c3c7036e1e34236844083830e5c33d82ad019e22a430588f71161033e0bd85fb0b05002e3ff80cf00162062067c84705d6081c0e086c9123a033c216c89f10da231455541c1840e211c17581c10c16328445441c1913e1a94423867b0da20c3c48e88310d360abc0e08aab10da033e65084a080171a943ff88470cf610b400586d1061e247454488308017211c00a86a5055a1ffc23d847d058a0bac33d88f31152159c69286cd123a1bac5448aa3106219dc675800b132a25fa00ac7ff108e033c00a44a1935222a223bc60b135107ee0a48a8e819f2af40fd80cf103110b63058e3b115107ee175842d13ce07ec1708881017a181406c41fb90fe0c741a883450f3e22bc418807f055e07f40fd442d84d22c3a1a6c04301c10b86366838c84d30bac33a866708ee028c071804303331e7c3b040a38cce19d44ca8149069a1d8200ac8470ffe028c51680cf10322f4433d8487090211a4462845f10da11b4333867513ce005444f82eb007a036405e88810dd622bc55585c1036e266c00e8aa4802b0bac02f8015141e1e7c4ef4191899639f2067c2ad11ca23cc0b58ac91151028e42387ff0cf6101406786710cea199c2368469014610041d6803d099621b42508191103223940b5817b004610cc45441918962227c17586eb115e2aac2e081b700de18e41bf40a38146054654e88a881330bac0d789df05c20d343cf896d132a023c04c8a50819f19ec24340a38c2206045a9401f80d6211c45688950cf60c4c0c887e301462af43e2801f0cde19b435386a9145a185c24382eb053a10b4121824711d605fc4d5807704d224041c680cf1be1007e42381910fc6028c55e83130cf61b44595891d0c2e28b4235801f030a05fc00a89010996326a00fc46b06262cac454867b0da2185c2f481910fc60a74110888d103206644558831137205445de801f08be33a4271415182a23aac1da48ab855a228a446c67b06261b4430b85e916560bac14e89b911520e5c44681b7115607b401e83b4911b15642be4733867618a451988ee8813129c17fc3c7057219da0cccafd0b05028e42381910fc60a7418984050d4a183c48e8199041a3474121818502fe223400a805b0612028c46d87c4833306443f188310d360662103cc53004a31a20e0c89f118a26a44548b1b0ab210220ccc60f06260abc14e88e70f8a05ac11f81f9040e2654562831d05ed06460e38313044219ec43f87330dd622bc45c8191033220c4157869b164a239c08a8d770f8a05ac451870710ce2b246f1881900fe0e944be800d0b8106662b386a5081e1014189820d0bce06640c58963111a20ac184837906fa139c17f808f01da2d9c06c87c48333083433d83130d4a1b441228d1d10ce0a845154191915205e4473883106261ccc33d86eb115e22e435287c51152103c0e389f5041a20646b5819d009e179c30e85470322347413a87f917ca288c32381090332021456b4191832207046e486690cea22344e38bbd090a172425f83c5063522e61898abd1d4220c415782c30cf62af436886a702d605e44548a0313011cce2f486130c1e185c4548a2d044f2bf45f1406b912a22b403587e319fa089c3ff836b0cf621fc5a28375063a043c39982c302d605e445486131172) (ReplayFast.packedGroup 6 0x1cd2130c06310c109160318a0c83fb018c1a141c391ce20ba050c15b0385025e04b816b080e1aa405082c2831b0014007818c833320ec0db89ef0789035e0db87a2812f101c35386a50ee2101c354809701430abc41640978cd619e43088597075e108c21984eb080e238c35480970d1a19b4337866b105a1f042aa80d101422052068c6630cde066204bc6c5012d02864c5833519ee02bc17c82f7032e03940fc8169015a100204bc2450cd619e430885910b2e0ebc21183a1086613ac20388e30d461a9c35286a90d1a198c336866f087a0034161809701421f042e0882d0f2a0454451898b066a07f458286fa814301bc31c80a10aa21f02050c06300da14dc03f82c30f82028413082e701ae03443ca84a9078a0dfc0cb88ef19ee2cfc5af87d284c301b41c6831d14da259c13087e1105e274c3fe4261939e15ac257409787160e1c1bd8d030f82098404b80e301b2133c05784a313d216c454b879484c3013415280e301b2098426784a306fd091633586790c2216442cb83af074210cc27584070d461a9435486630626091c122829d0ff20a841c583871a06276c006804d0f820dfc1e286c3817e0362275c407108613ac20388e30d5213b64168b470fbd13ae2758407108513ae20388e30d4e1a9435486790ee220b43088b1d1161139657880110026002448744078d4a1a9c501866d0cf21b0c24343fb8bd22fba1fcc01314290fce2728406856b13ac27686768147189c13c864680c7018c43b406789862a1a032c14d01b9018e5ac82b510ca2254051888b07f60fe41f9806700ca018c2f485f716aa1bc61cf802b13091bbe1e189208ddb142c54346e98bee21b2334c69b1cad045634d81148b8b043c59445bf85d61f12216c4cb085907ee17581fa80d7131403545558292283a001c2e70005005621b80148aa301bc4f1454f899626f229dc53b0de1133e29d84ce829f14ec0a745118a761442287c53b0a1d153629d86f488c314ec230445f8a76117a29bc53b0a6d14d629d853480171554005414b8296002a0a3c1470015140e281800a8a031404005414d829a002a25dc4bb001515262a8800a8987130c00544cd899a002a297c54d0015116e22d800a8a5b153c005445d88ba002a295c52f001514a6295800a8a1714b400545078a0e002a284c50b0015116622c800a8993152400544c78992002a260c509001511fe374800a887f1bb4005443d8dde002a21bc4c700150e8e2178baa814721dc1d1883f014622a43ed43a3856a219444a83a3073e10da1d1c2b510ca22541d1804f086e10ee305898487470e8c21bc437110510e65b2857e886f028c3ed817906d62cbc68b8b2687470ad4432889504560e944dc8436845719e430885bc81470e8c33c889500560ad443287bd045621dc26583a51cfa143428280a3002108ae15a88650f7a22541d18877079208aa21bc013002200243a943a387460ad443287bd099621da1d1c3a3001610e44088437107e10ec69e882888770ad443283a3001610dc41f87bd112a1bd42478883153a1fdc43f843b096a21ec43b83c30dca11bc4e6443b82822cc221bc883056a219444a843b10521ef4187836b079210f421b8b370c8609d42fd835d0fee2cbc0da8ddb132a3a9a21dc43910220dac21e8b5b165d10e644a82b510ca0f2421c86690f7910e621c8829112a0ad443283c911ce05ac3de80490b8910e61d186f5112a0d6c15b8a6f0f790e8e44a82b510ca0f2421d843908fe242449b883f11d62c9c408868d0c9a1a6c1e381b7093220a443d82b707861304444843f0b7e14a4398804f0ea60e8c4cf49378f7a0ad443284cd009224da484c2b510ca12c43de8049121224de175814d01c5242641f847f1c2619ec2848c09056a219428489bd0cf624043a9883f07e60194031843b1b9623ac18e881105d2277a00ac66d0d4a0052444c48d07860c6a23fc889056b0ad441f847f00161bbc44589d912a50ad623f800b056a1f6c44a8439086e2d6459b85e905121fdc43b888f110617dc44585091d4220a4473857b12ee0f5425b887a911f19f40c388b088ff12e44c042b5879610e421b87bd13c20f5443b839707e610ec21c82b5111e260400584c91432126432a82c302f205b451b42b5887610dc15a847f1212002a23fc67b087610e426489370a1221ec6d6847e93c31ef41e584b1097212dc005887b10ee28644f0888e943321ec234852d12ba02bc0608811055a0b346098b3693c325dc15a49d9887610f46484981887610dc484c53d02062cc244ac3f3087210dc44a85590ac22604005890910ca12e451b83d4921321dc484888f112a15644418557087a10e421b867d074a169432386430bd232bc2cb87db02d60a140d087f71022062c0c1875311ce11b44d38828930322542ac85610ca610f421b8981107e22a432382890df20b0a4e3c17d0585260648489538dda223a484c8950c962c9a444c865111221da475c32b1bb5231625b8856915310f421b828f0c8d225621c843d0b3d21fe307879a908f0cd466a48318ca60b0a3f1c659183d0bfe2fb81791389002e17f87e3001621fc2b14819853e0a5c03e47c5932a06cc4f0893e8c3315647018af50b3e1d8c12d873c85ff002c30c88310d2a071c17f822110fe1aec2fb85fd0bda1af427b87630e721a5447380ff115205f230cc619108e)) (q (ReplayFast.packedGroup 6 0x32ec11dc6cb05a1078e174837713ce08ec16c81e301b108ee16f822f05d20ddc4f4838313ce12c40c780b9017a034c0f6894b032e06cc16b858510d2133c449843f0c0a08ec44e4585898e19f42bc8dfb0b2e1614170866b0ace14ec1c286e68b0b137429a45798cfa2b8c42845478776281c328849c85bf08bc174837713d20e0c0c785e90d9616242c282d1017a034c0f6819703660b5c44c82df098e14ec2a3866d0d1a1aac3568ab10d762d222a3c6770dce11ac29a42df913621a444986050d750b464f484b106be0b6429d8197098e227444d886911261a3c11dcdef15ed08be174822f047607b42df82d301b109a645d88731556229211dc22f05d221c4440422f85760ae401e82b7104a08bc3bb843f0dd628a43dc422f8576012415c803d0ece063c17481930f0a081c3d04193877612dc49c418f85d206dc117818f03da16a401e80430b821e7c330867505760ae43cb80d319be1e820c7c22f05d2063c02181e90f3217020c7c193029201bc343816b036e0f1c174823b14de273c18e835105a205fc253818f0c3a18e42ec85df05be09a4174853b08b7131c071426994de0f1c33d87a504d20ddc36842df948a225c44e86d913ae1a6c2bc42d1836e0ba411d89cf14de0d441e382df01720c740c9814900de1a1c1178a450d1626ac168801d030a266c071844708b6187431c840508be131c3218547116a36144194547913a17ec36c869b0fdd116e0a482e901c606dc1e3868b0cfe116c22f852c88b719c432e842508b6121c26742d1881a0e5431c867e8477064c0a482e918c6064c0a482e905a20aec15c89ab03260524343822f0d160ba41c6823b14a2038c29684cf08be109442d41938d0e08bc52281b7078e1a2c17485c10f3e19cc330867505760ae43cb89ab017a030403e867f116e151c57f838d1356038c0c98185063210f4170885b099d064e3bc840b0802064c3bb8acd06262d2257fc0c10d1605344f38485113a30b4434845111250b4616880d895fb130457ac67b1d312b8e33e8189076231ea56fc4f70f892b665698ad78296051e0a3807c95ab199c1748265035e0eec5174abd8092314c4ff8aa580521a1a1c9c46d07252a8e47389cd02e21c0413b8720850f088418a4277850e09dc17b42618cfa1afc13084f109fa1c042638153090624046fe8392952f129c0d88888951f065c0578a1e9507131c4974a7d8cf619e47094a6d898e13044804a69899a2a0a533c6d30a751da63ae83428d3300ac20889b51256102a24cc4b50d32126419d833d0a321da23ffc1890ffd2636533853e919700ac2c847699ac2146422883bf1ca228f45d7862117e62bbc27d853c8d33126428c84b51aae0b1c6dd459d8092132c07144998a3212d446589670dba2634058864d0d321a5c164849904b61674577853d14d201a472887470e1a10741ee8769006129a628c84b512ce1a6436e8697119602c44c682c904b62bbc6af4a67811214f2529c5191b2d1496195810c895f12bc2924a4984fe2faa522c2e5036e227a51bc2bf15be03b403e4a33841a0c34306867d0ace22ac11f8597054220324e2c5f7138928c645d85f7117627164e281730dd21aec32586910d261c7c2be4a2d94ce3a924fcc25b1b0511062e1894e84cb0f1c0db878d01ae1044220879d192611b413288190c5e321a4f0c36b13c220e415b8a25100e0a2445e8375063a04d442589f313f206040c4877710261f324fcc4c10f9a2dfc43a8207098e229c0718481096e0eec01689f8944b359c2a684c093c30abc5128807106a061c473825518ae1f344f0820716fe0c84453887506f61bf40ac8155140d2896144837506de239c190817111a9286652980c10aa21b0250ac4371781283e260889c941b0ae415d8776927318945dd8bd9127216923e4cce505ed1a1e34380b90f91278e18f810c93c30dbc1b8827f01f61c9471f82f4921324241b749d989ce0c0a2c1c4b70a3224ca20ac0e90f890f462fd8177050a07542c1864918720f4420a49cd86462e724dec48d0786296a35cc5f713ae1ae206bc3c701ad26163478af68a07140c28484e4930313a429b497788d6140411b49538a0e140465f4941874a10ec4dc8010926f023c0f646ef891a11a437749218eae0d0a48ac4cb0a9e24043c4490986ea043c2ff864504ba2042475ce9912023342471c61d0615018e0318e3c8ac7018c2b1461980c61862086c06302191ba603186e8838b018c0e2445180c6114246cc0631d1123560318d549153018c5a544d780c6135a44ac06317bd222e03189409107018c636487f80c630aa43dc06311a921de0318c4290db018c72e486580c63a2a430c063164520fe0318e6c9053018c727481180c62fda3fbc0631cb51cde03187368fb7018c70547c580c623623dec0631b1d1e560318bf88ed3018c614441b80c6106a3b1c06318151d4e0318d188e9f018c6c9474780c62f2a39ac06316c5119e03184668e63018c3a7472580c635a2391c0630e8d1c860318cd88e3f018c64a470b80c62f32383c06318291c160318c0e8df7018c5c346f580c629a2353c0630e490cce03183328b63018c586456b80c62cfa275c06312290ff603183fc895f018c38244a380c61c82211c0630ed1101e031870a875f018c391437b80c61c7a034c06300d10d0e031876285ef018c38342a580c6) (ReplayFast.packedGroup 6 0x33441c88e701720aec00182e9058a071c44e8207123e229c0c7819702aa0b646c1812904920d920c7ca071932158437c40cd857603320afc2bb028e315405c82e902be20e4066c5cf019a01f405683590cce0b720afc2bb028e31541748e5911ce22d40b8870909ae22ec4f0889c828f02e4174804301de154406c40ef81720aec1748683028e0b72011c023000620f405c82bb05d221a407788750d06056e62a82dd0086051e18e89b081df0aec05c891f01ca000c41e82e90da6034c41388130aa20332069c69b064a2cea066c0ed0b9e01f2011c02310d1024e14b8d8680af23e4066402381a621d404980570045024e01e80430ece017615c8c5480af05ac0af8767030205fc4378c9f0fe9008e0698875000620f4174805d036606bc3b3802318aa01f433982b705a6313441380d9098e04d40a181c51aba0a0c43787f50c26348a011c0930762008c02b80910fea038c14489f3098d024e013886f18fe2a743fa405d81a621d434182e903da07cc013867d00ba1d9c15c89df153e31546d58263053e097c2ee8ac316a611e4071405d85d207cc013867d03da034c43a83b10046024c62a86730b2e10cc11c805c81a7000c41e82e90da61894434820710d6034c3b3803d163a209c0778551028e005c332815f0cb2056a0afc189030a21bc65087f482b707b40f98275004e19141d88a0a828f065c0d981e3028d03be06c80e3015e12c46c084c681a3189406840d3800620f4434820710d6189458e88270f7e1fd4068c8bd05120cb4197864706ea191420c80890bde1d1c6c440cd8d061b9c55486ab13b5026601e8c7c80070ba40c780030092127c05780c101de010c066815f02fe06040ec81db00fa2e0c0f480990cce034c32c8c8b1126225c44e81e70ff50336077800303ca0ba424f80cd00861e7c1c680d3018202e405781d903b601f400c8049031e26ac3c2840d0ece0eec25b8bbb0c3a09cc3d08233043a1f8c65940038006056c06881d70b7e1e820ebc00301a224d44ca80ef031e0ba40c4801d0b0a0b8405e80c1110201f44cd852d0bbe133a068c15b126a2654077818f05d2081c2df80d11356075c0c4801d030a161422d80af017a220403e81f51336065c16a82d704d2117c2018405084a14d41c289f70dcd09a613488a1059f32843fe426987061fd4437887503cf2564134415b81de0ba40ad8abf12d9076e1a78ab683af03bc0ed81d71581076e06882e903ea065c2df818f040e1e143b38383015e1612068c18f040e00a42df8935132a0ba426589a5189e251c440896c8007063c07782e903b6144400185c30052177c2c484cb18d603441f481e703f61e7c2308401084a28744ef41e7831e000c01484cb07d20ba4635845d08b21e7c2978a1d13be0b6c206840b0cc239e2068c2e918d6170c07781db03ce0e5c4d5897d02ba181406883511c4103461748c6b0006063c077816b0ca205244ca80d10f3e24fc139861d059e103c6308949116a2284419869b16f51946174859c8c0b0ba422d458985d2063c07785110006170c2ef81db1126225c30285888a7314e4005460581de05ac0c782e9134231642fd889b0ff627d40bf882d0f421bac05c889d19560b622c4c2e9031e03bc28880030b86177c0a6822f01721e840bf85888bbf00a401081850b12132c2a7845b03f60fa421284608b13225c65087fa8a2303bc0c785890a221814077818f0d161e82288c0b90a2116260c780ef03b60ba42df86510b12177c3bb8683004e32cc0c388250ede1bac4e487b88b1319442df818f004a31a42c480ef0cba1e14345c181004d1976174845b031e0ba42c14651831e03bc302c189004d116e0a6845a8b1303bc2df85df0ece06242c445df81de06042c445bf817216122c4c027031d1616174893f132a0362288c93f132a0ba406c849f81de0ba40ec80430f3e0b62117c049099a0382077c0ef045e06cc1704383896e151a170c99505d207ec22680dc845f03bc117818f05d22b044e785bf03da00b4024803d008631543cf876105b20e3433280b9017a01f417086b7070614443c24383858a063c11782e9139e2b040f68049007a010c62a879f0ec2199416c80af017216fc1c680bd00fa03bc01682e107061adc24f87670a2329040b482030631127e0c782e903250e0e12481c7114e21d43bb83bb096e054c52081691072080c34a880716d21af424f81a711ae134c3a087da85c30b844538875117612dc5f8843c85c31964057866704d211d41708483112509a61348873087a0b7e25a8d8084d312dc13482d18b0610f20eec0430ab903be4f382e901de220456080bd03ba0362077c0ef13ce0ba41c6879f00863a7c0f640ef831e08bc174838306ee27a407780490996133475585c303da065c16886eb112e317444d42d1913a08ee0f18aaf1141078e28c8dba81df0ba41c1818f03c603bc069802703ed03be0f1822f05d20ddc4f4818f047603bc267843d05a103be263837705d20b640cb822f05ba199c32c835f127624fc4f48383031e279c25880d911b600b401e82df01de0b8424383970a2221bc55788748a23113c1ee40ef80fa218c18c80ef090e0ed46ff8405043d03be03e80ef14561014120423b86ee08bc174823b031d0b7e3c287670b061dda077c0ad01de14420f1c377070608bc0c782e903c607dc02180d30ec2))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa406a87f500920ba407782b70d0622bc1ad8c5513be1dbc0f487fa81ab1f3c04a84b705d203bc15b82c5070a194c32a82b10e020d941e381b706b203546d5816b015e201c600849b0a3e21821c2c7cf012a0b14161816b02e60d642ac8365993227e45db43598f9e0ba407782b70fe20f1c0db8a6f002e0c740218ddf03d903be3fd87ef055e1f3c3d88095091603bc402835910022af43fa83c510760d9416143598d6a1fba077c7cf0f621fbc3f8835911ce356c40386a301de1f3c04a82e910022af413287f506cb38e40c740ef8fe21ec41ac87ef139a356c403867b070a1fd402484cb01de0d9433a82b9177a1dba1c2c7b1012a0d6444187f086cb0ba43f887ef18aa01fc02180e3026a0dc41b1c32108350d663f787f108fe35b4403434f87922a5a17dc5690881054633c815085c30f0c2c682e112090bd60278e6285c304bc29b42d78342287a16ac60b1be90b3e0e48644852f14144d6426d900e18940988b7b0ff909a600187b08263030425f8c690d1211a40128bc3095229644f489cf143209b40988c1a80cb131c032425f830e24dc120c313196900860108c8e84730b941a7879f110228fa10ec04f0bcd081e08a82f683d70ad427741e989960e9c5fe8c2483cf13d426d853e83cb0f141bf41d9898e29b426089ab0901049626384c109020e5c4a440f9836e0f1c04a848b05d231541b1867305b222dc22640e1812a0e0c01140c58cea199c3b040ad85ea193c17d409580ba02b418e88dd01290176056805d0d12030417484c3018a36444e781b3036e0384360807d045e04c40128a8681c3010c0a580e0818b017426180c105d22c5a056c05d0d12030417489e90cea02b426184a901ba14ac0a58a72815b017417489e90cea02b406087970ab20b640cb8095040e15cc2d183b913da13147098125113902b6056805d01821e5c10382e913d2198433984c51b221ffc44b40ad812a01740608797040e04940f2409580ba0ba434480c1129a000c0568787057627bc54d8da1036e13140128094815b000c06082e9007a34d406f409585d2368426180c108e202b4062812909d226044b980f880bb07a4450809500ba06bc15c81eb059d025602e82b9035e07ac3fe80950d0607a44508003108a129c12f405d83d2228404a82e900ba08740db81e703b208e41c783a7112508e60ec81e9012a0ba415d80b9115e31544af80430482100c07c891f112501760ec81e9012a1a0c17487fd00ba0aec45788ad18aa20bc021829f048235d411c4241800a0ed463583b6847310142158059048101763fe81d9012a0ba402e89ab071e08e40f68ca910320d8c55b423983d222843fe8095036e15640ec83970472015c1888c311149015e357835b056e0c0c182891900ad08e60db882f03d222840018845038a0a4c6f981c483b307a445081d90ffa17ec68881d90ffa07a4450809505d206dc10ec2391b56087212fc67f0c3a2eca11cc2b7043b396441741d9812a1a0c17481d9036e22b40f58673057222dc3c28ca906c601f405e879683d702541748683115a017462a8c93195239343c241d9843a07a4001884503d6009c02487d7012a0ba426683e908ba315415582c302d631340ec421d83d607a4013821d03d607a401380490fae0fa4001884503d222840a1809505d20714417889312e6154c2ce4233931e22920f5c1eb0466079c04a8c55008607a445082e9047108ce17482bb05721e1412f8c7f04661ff212fc1eb078a02543418003108a0ba41b18125110d08ce0f489fd114107ae04a823303d63152119c04903d222841748233047306dc0fa829f153a1ff2119c04900520fb410ec4cb112507ae330867505760ae43c28bbd112507a60f48abd112507a61e2883b03cf025400181251089033663a809f07d502560018893012a15342634095800621144538d6d105e224c17481e70172204c06f80950199079e4538d6d105e224c17481e7017a07a43c2803d01c604d42a8837500fa09d40d9835703da26ac3f141e99ada20bc44980030f7e07a4638837483d304d417480e303d2010c03e41e9835e0ae41748357041e199432c866702d2060466f41e785d2079c49d831d19a60dc20f3cb170f0907960f5889c824b008c01282e90da61a0c0a38125040e03044a6897303ca27cc25c814104ea20b43d088e7007a23740b581ed063a27a447e8c8483cb130c37641258da6051c01181e90da6051c02e868300460ba444982c302d607944f984b9028223740928275063a1a3432581ed032e168430e88fd0dcd079602e82e9098e31340f241258da6051c011821d18aa0ae43c2866f0ce60d8c44982c302d6079c417805d0d060ba44f98aa304ea1ff40f681f701260b4c03e80d9024a1b9c44c8d23004d087644982c302d6079c417805d05d201fc03681e5154607140a08a270ffa22844528e4d0c261e145568ae283cf1b4c17482c505e60adc4b98c55017a01fc0f289f30282237412781fd0236079a0f4c05d05d20aac32982af156631544178dab032e1684357835b0d060ba430e86e703d2189c39241e98a26079c0a584c901c5079e25c8bda83cb017426381d880bb00f4021805d0f09076600182e901c604d40a5837500fa024c63841d7877612dc5b48bbb093a096c6c1865502aa0b0a0afc35900f9051e01182e9057602e40a38c5502be) (ReplayFast.packedGroup 6 0xf541dd802b091e320442980b2823310ac33e8385100a0f2c1ac83c50ffa0b8400b87ed023207840a58483098e126440385b50b6e1e3c2088d4a82970ec433e80170fda0f143fe846d08f20e9c3b788b10296126440385b702c21e3a0a5c017062e23ac026806d029626ba18bc381002e0bb20f0c2e106b21ff41e583c5070a201421581190ace0ec41cb867d002e0eec66383d9098e00b448088eb074e1dbc2c8800d03c20bac59c831682330e5c00b87ed17ea17a42c589970d7e1aec403864b0c9a1a4c2da88cf0776215c1ea8993093a046420b84ea885719f41c2880505c22fd41ac87fd0902121c263867108c6113c1d385970bd21afc527864309f20944454885717d230e460343a7802e1f743f64385802e1fb433d83a710020e144dc848705aa109633887dd11e1100e2638bc0870b0d643fe80170fda100c1c288068807100c1d3880107620e5c1ac87fd05c2005c3f6846d08d61dbc16a8a0308fe1bac22787f107aa278c1dd87ef042a16da201c3a710020ec41cb80970cf60d643fe82e1002e1fb424184c7089e0f541dd848f02a2214c37587ef13c61fc21e9c5e90b16161c4718642874f0e9c40383d307d71bac3f843d3874e201c1ac87fd05c20f4c1cb80170fda344c23f844f119a050c1ee82f714c235321e9c3590ffa120444184c6876b15f45b585590c590e9e1ac87fd002e1fb41c2c499087a1fc41958017021a1fb21acc4e310022bd44e2880485c312e41c284c1100a0b841ac8806870b12dc3fe87b1070a2bd44024385896e1ff423484b105c2201c34784830cfa26fc4004359897213c42608a4b10090b8625c8239802e1fb421f88d90fe108be45188e683c71a443498342839f19140e786428393170c024822f153207ca08ac729052207241bd80b501620b3200cc09702a1005e1ac8019002e0d143f7831d17fe201a077c1b7079208e2050c469097a0b8200cc359100e04544028019159a200200cc359100e0454402868f0ff619f405080190cce0f1c34486250ffa2dec07741cf81161c8a077c8050ff60e9c60140a18cfa201433a82bb05720adc3b787ef0762261a00cc67d100e0e1400c8625039e065c68685a50b42155c33b846d08d611a43fe83bb0fea0e9465780ef11e218ec3f7859b0141073e312801706d60b1416d82e50f9e073c2fe81a6839f1a3c46b8aa68033201c00b83b50cfa00ac50287fd0cee11b4231801705b60b740de80af0ede0ec46cf8d0d11e2006422d87b0822b1fec1ac8807002e073c1e9816b087a0454338846b08d20b543fe88f1096a0e9422887f4822b005c4038385087a078c1e9867b07d60adc08a87ee87d7005c33b81510aae18942d0819707d509b615c89e4822b201c34d82af02d6005c16287b105ce000c3e78b5f02da1cec334811504da0dec2d581ab1ce61fd20f1c0170cce0f1c34486250ffa078c34d8b7b08790f4e1c283d30cce0f1c34488e703c71ff433d801706d60b143f7830f080613c426084b50a32078c4d1853f131a096408787308807189436885e9087a260c32288c10a32268c5bd808b0896093c6ab81170e8d0f4e1c2801711ce1fbc15b830f06060f4c5888b9707d70b6c1dac2e70f61073e3fd8359100e20040e788ff076a005c33d838511ce1fbc15b830f032a0c0c1e986d10bd22a4c4d0857f172e155c16d82e3140a0b9c06443d3856e005c1878303032a19ec286850515d2178c33b846d14ee049c67187b0876b0d6440383c70d1218942ac87fd176e0d921c2c0170cde198c1c2809710020ed447f82e5076f212c70082da876b198c335866d0cde366447387ee870b1a34336865b100a073c3e7838511ce255446b8c0317ea05b42fe87c509e60e9e26387b0870b073c3e788050fde1acc3588ae90826069a1acc1cf002e1f3c3758563100909a63758804839f09a400b41a789ee35dc5fa834281df239c4aa816b09e231ea059ca290fdd005e00b87f1168202cc5a281d304b22d4446a89ea81671fc400b87350fe2005c5a08b4513d6020408782c5034e07f412c81cf02da340400b87f116822d144f58081021e0b140d381fd04b2073c0b6825d0c8e1fbc077880710020f4c1e785a50dfa1ca405987fb00561abc15b867d134e2814231849d0ff9069e3f8801713d602045a2810f165a1f24473415f9aee0bda077c0170fe20b140bc8d9b1682288c5f289eb05862d140878081156609642d881fc802f005c3d840e18dfa1d6c39d83bd0113167c2d1825b034d005e00b81970f9e025424580ef0112200406a802902be201c3128dbb0ff6169424b89ff01c1057e3e78017035e065c04a848b01de022440080d500520ba415b88af18aa25cc3b780af019a038200bc7cf01de022440080d5012a0ba415b8dab100e005c2e187f5096e240a00bc08910021f3c17480ef002e199432c899906b2057c05e80b900fa1dbc0c08a4082bf173c0af82d886b31f3c1748089100203bc00b86590cca266415b8dab008615444b2876f10261fea00bc2e9115a005c0218b8512ca06243b740d585d20f1c20881b7115a005c3178b8481131f3c17480ef056e1fc406a87f5009202240db83c914de343c0fa40898f9e03543fa804905d21fc41628359100e3804557862506ca05ac0b981ed04ea0dd41b7864701120cb439e85b086cb0b0c6248d9d18010d663e780950916)) (q (ReplayFast.packedGroup 6 0xd2208fc313002d031e23484d6812310f417286eb00060adc1a28a450d5233840ca8c5f018e047c5cb8405081e182c58885670a1e02444d487cd0f760b443e140c780060b941a282b70d52065462f81970dd6291421e8ce102ce024411d852a8123000c1728345056e1aa40ca8c5f036625a44208689018e0a8c54d838d01ee1d140488859056a061436382468a57000c3e64431861a0c4c41b411f9d4a0a740c3824108620b9415b8345032a3474270838d023e004407b44d992420e72232c4650cae136442b452189762412288c7e11a7e1eba279c7c109761f0a277c09518d21f82269c4d30a89138e28b8bbe89a7134c2a144db84ba37a2044c0891a921c4c39f44d7897626da250ce1910d9033e36680ce884b2d7c39480b4819f1284212883d019e0b1433e81510622208c243839709061edc2588e99098e3a0c422844f02d60f541ee83bb11621f546bb81cb005e135619988ee8943109441e80cf0ae619c433a846d08d6054411083111a46208c3c381530eca060c5788701152223940cb88ef0df239cc1994425819e0e94212867d074a121c49187dd1591033e305861115e2033c367860b0c222bc430980170bd219ec497883d0942131c3db44a18cf624bc258846b090e0e5c22788e514aa05c437e83dd0e1e30e4018449f81ba333c06f447182720c5609f82f682a319ec00b86cd0d9611744248315107a054415687b71d32295416188450faa05ac0b884b7116211c437e83bb072e1c3c6a4431597f6132c3db4151862a202c15b86c5093e11a43448151004a31a43db449f907a0c5436586cd0cf621141e2849f109e247447087b7107a113c4278683096e12841dd8cc7072e135417489df117215e226ac00d16ea121a250c01701aa1f546bb8b411cde1dfc323864904b617bc316449f896e19ec00b84510f6e29b42638dfd0f0e15a424f80d5078e06f43ea837f1aee05d45a088f51cde18740ea86470c8a193c36c802f089217bc36b82590a41127e25b83bb15563794174865311ea1f5224dc69b108d117654e8016888b0abc34d833505f1104e145899c87d7060417d438189321f0a045c625077a1d7c3ae838113061914045844b080e0cf438543818bde18045c98bbf06850d7644984991029001e00384a086b3104c57842e1836a07b216ac6a9012e20ca165c62515ee193c5ec82cb15da1b7200bc0170ff509a60da835c83c313340a680e2819711b423480ca814326f4050412b89d204ac29a4055874a0e7c3c8401785aa201c02a87f1002e09a2059c5f703c2244435f40178166005c3f682ad058605ac1ac86bf0bd217dc400867d074a165c170892886b302cc1e584f106b21ba4400435997f60b8626587b081670b5440380b3091e0fac40280170fda0ab4161816b06b213c44aa86bd0d7e1fbc34685e90bee200433e802b0cbe19dc4788445057e0e02088c85b0762214a059c7f501661fd402a87f105aa201c21f844f07d6201400b87ed05c22fd427886bd0d7e122429e864b0d2617f408888cf094604fc1bd43eb85aa201c02a83ea8143123405042d588ba201433d80170fda0ab402a87f105aa126c28284c10a1a2ba424c86a50ffa11a425e87b1090a2ef41d282c311fe228c17581fb00921fbc626807d01be0c3c67580bb057a1dba24dc2d508ba201433d80170fda01543f88a1b0ffa126421e42d5802e1fb415687f505860b5405988ff08ba201433d80170fda01543f884f1098212643fe84690f6212fc66f82eb1a62038a220c13f02721c8a16ac0170fda05ac3fa845d100a0ab402a87f1087a228c3f7844105aa1414059444180aa1fc418780170fda12643fe8469012e1fd4170867b0da2219c27885050a1a148c57487b10a2612fc4ae80bf017603dc220445d802e1fb4156845d1002265c2f482c3149605ac2788471074a0d62238c67d18f5117600b87ed055a116634789970be2180c1618a4b188e15dc26a83428883217c3b7443395ae002a215c4690976120a1d3c43712ed0d6605987f480ab0154402801711b21fb20d2c5d30ba1041e46781a5064e2342075c03303a501563fd83a7002e1fb408687b1002e1fb4156835906560ca4193880708fe0504215837513d60a4c3e7837b0586232438c872f02d601540f380eb16fe041c3fa84f1016510ae23f867b09620b8425a87f5186a1ff21ecc39710b50e9e00b87ed10020e163de8c571a260ca420d438187621dba1acc01713c61fb211ccac701b1052e23484bf12b904662b482bd0ced02ce3d882e1002e1fb41ac87fd070a20140a5867d0232131c24c844f100e08e41cb83b108f202ca11cc42b029504660a5867d0232005c3f682e1070a0f2c1ac83c50ffa37f44b8848115b62404241892f072e1dbc3338a0304721264227880707aa0eec2a5878f07a632b211cc0170fda20144728239002e1fb4156876f171e2b6c40388a30fde0c5e10a8dc882970e1440288010296131c240839703c315d4618414b802e1fb417083590ffa0e14402814b0bee113c3218a4f04a222a20b0c44f0c8609441ed8c39039a00c43868069016235ca0a5c55919320eec61881a31c060e5c24084c7147a1c7a08cc385100a046440085f7137e1afc3258c31072e120427e84c682330e1440280170fda0b841ac87fd0cfa10ac1cb83b10232280c235892f098e126422788070167) (ReplayFast.packedGroup 6 0x5c21c884d1092184c33c809708ae16244214457819e210a21cc11500d20a3c0e981a1087a10fc45d84ad05ae125c6dd41d3914a10f44224069822a068446989070b4a23ec329811703a610e4432872d00d20eec05a406991a6068447d81170432169408a843904fa01a438680328873086432286470bfa0f3c22b871501d50866148821883a706840e8c1d304fa234c47d811705220bdc67281d0884706844838561055a2e6a20cc39309090fee74a8016876f149c2a14115920e157c2b0864b0ca6068446989910586339437e8707058623d41db824f02290c562f48613062a19121dbcbb503a619143238085083203ac304871d0e1d0c4e18988f5002d0d8e2b187ca862b0a1400b41878cc6061a0fac683007106361e3803881171564312896f119e138c1de808b0ebe1d743a588610c86191422a8294830f00e40c38017012e1f1c3d986a90f6a0acc47941878d4600e43d987cd04421aa43da8127856608ba064ccf70db2065c446407381e21eda01cc7c1062a1f1c04b803903ea005c03987af0f6e0a141b189d30f6a33840fc80c902ea17a411640c980721edc03981f5002e0d8c18a87c7012e1ebc4e987b5032a0adc1a280c9074a19ec02a81871a722b240c68cb9024e1eb21b1c7af061e274c3da4187812e19ec0c386d0862b11740fac0c900721edc18a81f50f8d0c5633d8097074a184c7528d7b1a72159c5648d2312c60a8e1c982bb0ced07d603980390f6e0c4c33d857314f607d42f488e70f6a0d1453f8d3900f107d603985730f5e29ec21c40c980e61ebc33d80390f6e034c3dd818701921f1c0fa87b50d520d1415b8195089e0a8c00b8a7f1a7201e46f085e91a360ad42ab8a7b0afd0a8e2fd8ae683eb1eec064807314f6239a064c0390f6e01cc06987af012e1bac3e680c90f6a2c5459289d3002e3a9427884891aee0c52064c0390f6e01cc0c386eb0f9a034c04b87af0cf60d1415b819503ea00ac50287c301920b8c0cb8dd515a213c4136cea5002d07d601c87b700e6061c04b8195056e0d1437587cd01a619ec3d680c908d2382469c83fb0da1061e1878e5f0f6901ce33d80390f6e0b9403981870332034c01c87b700e6061c3dd84b9012e02443da82e50cf61bac3e6869b0c4a0d8c57b8bef08d20c742f4826d15361e2c1d8818911e2155c3398b42830f1edc04887b505ca034c07784771a720bc43e1814f0dd61f320a7c5191b4501ce01c87b701221ed417280d30f8e061c3e6869b00e61eec0fa879f029e0b940db863710961f0c33985190cfe187436b41f580e61eec01c87b705ca0a8c02383b7036e0f240fa43b780721edc0c380730f7602443da87cd0d36034c3e382e5029f189457b86d7063a14641db87c30cea12f45464073830e1f3406980390f6e02443da87c709722c545928423002e01cc2fc85eb099201fc0a78197155e06da264c44f0a2a13aa0a7c29d06260b943cf82d9071a04840a74073889e0b940e38bef039e19240db861d0e4601fc61c879f07b60edc1dc80728847034c22785fb17de190c32486210516114428a8ae5080e2f242114187807234ea048c30f012100e606980f10f9a1a8c26487b506b60adc0c387c7153a005c188830514fe2a543e0867b1a7201e46f08d1b166a11ac4a28859056a1ebc5758038830f13243da80d302821f041ba8275051e0a243d78017030e359c68e8d3889e71c8413f82f68993034c0a084c906ea0dc418e824f0646239c5518017038e034c0a080f10f9a1a8c149841b080e1f1c37c88350ac205542d0861d0c7e187c37385130a8213d427d84228993034c0a087af06ea0dc413d83230e9d07f612c81fc81a711fc21e87cd01a61eda077c0ef0a5d0d8e3e187bb078a2aac41d425584aa0d8a14bc67b052d114e51487b481e33844069c0d30f9603c411bc32d1cc103c606987cb01e20cbc1b840f181a61f2c09b881081cb10dc11b40d381a61aa42d840d38f82130406987c701ca005c6b385b081cb22f46ae832d11aa385c39240d3953a005c2da80170f82130453e836b0b12378430784e501e21ed434d83250db6144c3f980e501a503c63e0836b002e29f42c4860f0982378427285e901e228543dd40f18f8211ac2608a7d09060f2c26880170f8213242a484f30a5a1fcc07885d10c96156c2cd86450c9218a4229459b8f8211ac2b98275051e1ebc4dc859b1b860614674899b00f9114e224845314ea1e5436d45d193a21f02197c32f102116fe59580168b6f2fd427542fb88d211b41c983c50c5e0bea2dac3110b6335b43da4331917e19da129c33111de094c056459f89961f322cdc67b086e130464d458989821b42128c64904a2190a2c3c5c3030e3aaa2c2c625089e115422584e30b0a36ec36e86d7033e192c32686970e8e167c25184f917311616312844f08aa112c28c851d0d4e157c5798b931ce904761ce83d48227147419e8b710226171408e41838306005a217ccc117f619d4236846b085e267a2bac013001200441c84569894e0e522a9c187002d15462358e710cbd14be3ce884a89f3146c6d444d7983a39143a984f91c3910d606086590cc20b9c671835f143201143cf4405897611a454686590855066e2b0819b0be50d1e69b8016833306640db8434861b20fc5da42d1861a005a11dc30d068d085e21181530e11059e523821704ce))) (q (q (ReplayFast.packedGroup 6 0x83455a8839078e1a2447388a702d612d41ff8ac9074a21d2029c28502ea014a20bc4fb0842105c324828f087a213a026c04d00da032a0bbc5090d7105be0bb85fb050a268432285fb02ee38a45b78b7302de15c40d547079b360cfa1a6c31d0696139c1be85b90a7602bc1a64703854a1914126824f11dd1bde39987230c910d3626382eb06990f4e1cb8af907a50a86168867d16a6082415e8e0513b20a8411f40f387262e8a076c44f09720f7202cc2bf06060c1410280f301da01f42c6866300b2091a376c28912111ba62f48078803f11a400f4017853a005a36ec3c900920d3c03589468db7053414c46d9965a0dea367c27b1a811b360b682b105850e8e2e183a31b9a143c45f84e08d9701a44e189a088cf056423386f88d8f34945de84851916370c12346c585320adc37b43fb83060fea0f8c181036207c2250c4a1185e386410887068bc719ec2c44587812a205a2b7c56f0416179a159c2b316e22d32110c5e30b21005e2c380168133026400b41678442059a12fc25f002d05461108150886310c400b40938126005a120c241002d1ae66f080168d4f28cc00b4697945a005a349cd23002d1a4651280168d1b22ac00b468b9412005a334c22118dd198e40c801687f308841fc465d911e005a32cc74d002d164e2c980168c6718cc00b465393ea005a328c79b002d19367508016847708ec00b463f9c9a005a31dce55002d18de43e8016835b06b400b461b99ce005a30bcce9002d185672080168c27378c00b460f8442387a306cd67002d01e603c80168c0b20d400b46039bae005a2fbcd1d002d17ce6c580168be335ec00b45e390f2005a2efcaa1002d177654a80168ba732a400b45d18eca005a2dac221147516c64b180168b3708845a04235846a005a2c6c82b002d159656280168ab71fe400b45518f7e005a2a4ca8b002d0a6614c80168a5f290c00b452d94fe005a293c9d5002d13d64bd80168993250c00b42038406005a118c231002d017e110805e841b083400b420b8416005a256c2210c35124e30780168923183400b42098412005a14ec29d002d0a9e11082a68437088410d42438486005a02cc059002d117630a8016886b185c00b423f847e005a123c247002d0c661108318862f184c00b43118622005a0c2c185002d05fe0bf80168317062c00b429f853e005a150c2a1002d09ce354830284930d1440142118c0e38640f1414585d607b4440814501b1083e01e845a835b15bc54841698ade06b41088168801f141428684c10cf61aa4187820f001e0af418b8012841f0bac23484bf03f6121410984e7041e01245de80df01760e3a109c2eb00ee05144bf420f897e14dc03e807708d2257405d89c112a20c04694821300120e42003c67b132a0524107837d0716051421e830f0dd6000c1758249096212e425a886b08d23a64282853712ba02ec3b389c1090a001c18083890369092621a89950292083c1be838b026a10f418786eb06d60ab433d82490d520bcc13988751192113c5ed848909a6038427886d11d3217a4453864308ba0694248849307b616e461c86f488bb190c25184eb0efa30e45f4862c84e71264124870304e613c42868505091215140898aef0b9636fa139c67b0d521b442f48e9910d6113c38188c90a8614745f786430c9206d430e8bf304e60a2c102c205002d10d64ca8149041e092409a843d0dd6000c41080a1086a1c0c40a867b08ba203c22784510a8a205c2788bd488bb19ec48a84f119ea14fc2a285cb0a3a2bba107c30f0d520af410789d8886b028440a84bf0996205c651880e87cb07b40f78049004d0a9612d825d11dd038608d8e488143028425c880f102a1ecc1f287d101c2207c216881b17a613f453c8e690d7e13dc0b982a481c30f943e880a1102a12d440b84690972203c258867b086a33d423b881b01c2244c4a440e18ab205cc07044358cf6286a1f2c4b5102e205425c880f086a207c33d80a108d212c41f28484886b205425a881708d212e440784b105fe330440d43e5872e0e9440d8179129106ee3f18a168143205425a881708d212e440787b309620f0c246858d00d602fc21787d108ba1e242b48435183606ec444837f07ca1594050848088bb2ef42a78d250cf613c440d881f08af05e435c443589621ecc25a8817102a12e4407842f0fa210d41cf881b087305e41b2443589621ecc25a8817102a12e4407842f0fa20f0c1f68397074a160440d442f891a01ac1e1804907920d3c4d2894686bf02543ef87e10fb211a406087a9086a2f0c0988d9106bd0c7e344803885fb202c04a87d483a31894034411585fa28a408a842f03420acc5ae88e702ea05ac0bc8017043212d443d831f113622cc43984cb03a10c7e35186eb1086212441e867b019e2cac26583a50aa2121208ac42f03420bf415989cb19ee0c7c2b188bb113a239c0ba8179002e086445a84b510f6025c51688750ace132c08a442f96ba1edc17e8a290f961bac0d08cf70f99109606987ca85fb158c0d082b3139633dc5ae842505fa0c7a212c2fd084710f445d42fd923a10fc4264225844a180420a82fc863f0c7c4bc4219855a1092034c0690916108a0e8ccdd022b0e9433e82c302d623c43f1885d0c1a10ba034c1a103a204540d080690b4a086432383cf01d61c546fc4069932201a408a828f050a) (ReplayFast.packedGroup 6 0x100e15b8e068193199c338869b019106fe1e3800307fe26540a481bf0b8219cc33a831b1a4a17221ffc2e7184a038c2e0801b0cc2284a0dcc1b9101e12c463b8127104e0ab4161845902d621bc434867d0d1e292c4cb8c0309e217a42368dfd054221420dcc7bb0da612c400187d907fe209c4aa86b511ae239c4e9886f0bd205ac43484f10cfa37f456d8b8f09060e4c6d281ad0ade06e403a81bc87ff1eec00187d9112221ac25a8bc70db50fd633e850713750d1e2b08d8c860f0ea41a342fb8fbe000c40a427990aa24ac24683c484cb0bac14d838c84c32f5c3f44239902a135c44d422588ba1dc2111c0b9093d084623484bd1981083e1d283a707f5080e24c87e0839303842e28bda82df1f644f887e0825b2b741848301025a2e2a0a3c5f90f89001e00387cc81cf025c2df4007800e227202ac77f05ee18b41834007800e1fac07388b514c20152073c0070fd6015452a80e7117619ec18b814710ea132c1d28cdd0be21a4c20c414781ce22ec04b80070fd6051c427826d09e21a5c02a82ad058635dc0b584230d4e122441c8139027e277417b414780aa0dac4f186911071039e00385630fd5001e11188a7040622d444e867d01ce1bcc175816f028e22ec0038055055a0b0c0b581c901ba2b4c43a83c5015e12dc107821108c6199c24e83bb0c61084660184830d2a254c59c8838841f039c45d8055055a0b0c37982eb040622d40b7814701ba02bc50f8155113a001c107867d038e0e4c60186f904220982111c203116a227433e80e70de60bac0b781471176001c02a82ad08d234941618c0302d61a5421580dd15a620e44a980bb1c4d080e0738a3082df001c0b7419187521b920bbc67d074a06442368ba2828f039c45d800700aa053446c884e81cf039c45a8007123a0e1402a40e7800e039c3058611197e100c44e40e7913a051c33c80e7000e131c5368dfd0eee06045a98bc11405051e33c80e7000e247402a82ad0ace22742638a6d1bfa1ddc0c089e31072290456c8b38828b131424686dc81cf283c003c145116a0154156889d04060b0c0b5817116fe1c0437e8875089e001c41c800f0c9218042f783430d3e0892007c2790516088c199837b01ce02b2003c89d028a22d402a8147055a080c0bb88bb04ca0b0c0b58b7f10ea05c438487590e021dfc175830f000e003c13a838d063a139c0218238801f0c3c227889d116a025c33c80550c92191c2f486010bde0a9431686d1073a003c1ff88a684cb358c4274203913a01540a288b502ee22ec1628265109e1a4410142658c0a0c5c2a9809705d60a7408f826d048e08fc433838904be28aa116c2ad05862e7c6898762828b227402a82ad11e605142a642039a7a20e20a2c2eb00aa0ab414e82c302d605142cf804903f3037c54781ec828b015415681771176047c1618173053a21d425c844f188e1bf439d8145063a159409a80070912134c464883901fe21841a186430d3a17546064145855a0b0c0b9816b05d615cc0e385b911de02bc0cb814507ca00b40d480ed0af61c0a0bbc6b70a75051e25884b5097222744538875085a10ba02ac1770a9a01543e64125907610440db802b078e1e344da82fa80ab051c09280970cf201543f588210006017444e84c1157a131c53688751bfa12dc3bb8ad50905079e1748003078e00ac0db841104ca1a1404e88ad0c5e2b82092c8b5028e01543f58821024a1f340f3883911ce05ac44e82e90006130433d84c714da076c24189710366024c333861b1c95079e092889d028e1aa433d831109821ae43268493150632fa092ce5910721f340bd889d00aa1fac410814705d2131c09281db078e0d5a0a3c7cd1176051c4e288b4828f208402a87eb03ce21d40a38839113a035402e82e9098e076c2e781d7815e075a0f3c1471072208402a87eb00ba122c17488bb099a01240ed8357078e2714014889d1b6222d20a3c82100aa1fac45d89c5116a051c55e889c828f01543f588bb1042000c42789c5116a1a5402e848b10ea0f1425b883b0d7a13c435d889d0bd2131c33e8adb0906051c56a8578813b017424584cd00922a9404e41db95ae038c06e8043089905de02a87eb0a5620820b7c4c7113904c60dc8203153d03a61cb8cc880ab20842b188bb00aa22d40b781790e0e30044ba83110bd222743e6867b0b12194c2a640559aee158c45d8055109e2d144f58177063a1c94596825910722b44188852c80ab158c45d809700aa274c142817511ea2b4441c82ab032e0c3c1a28ce10f9a07e4173822d05b2076c2f480b9197101561fa8d77082e0d0c2b188bb012e19e42b9877b0c120c5c136843d09e2227407484b9096a21d445387cd00aa0b9c09840e98e3601ec0f381390f9a0bdc329827d10721914074869f04ae303220bc5631176025c2e58177109e105c34b889c882f274c14281750bde20e4116830f03f233820bbc5631176025c33c8d77166a2d144f5831d0e4a2cb412c883915a20adc306831109c205dc65f43f59aee1dac1fa8421116a105c4278b35168a0a3414789eb0e4a09746fc84490c8d10860bc8b6510c215fa20bc89d0ac622ec0298317012e047c20b8d77087a112c34b85670d262834210827504fa0a442ef82f7072604e455a85410d12146c4534421862e159c3498a0d0896025c3248647083e18742b785e70726)) (q (ReplayFast.packedGroup 6 0x1a13bc6ad000d09b6355800684bf1a0400342398d06001a11bc6af000d08c625e890a845b1a8c0034225855a271a111c4b7126508864e68720843b0b9c1af421b8676371a107c667145d001600282228333029c0cc41f5853a097a0f8cadb1ced07a60c182a083b70ba40ed41e7830608820ecc67b03b100ee01d81e8837712d452941898d6623a20bec6b1043905de33e820e8263060c09840ef85ca03ba0aec2bd0d15056625f81ba81fb159c21d40f98ace108a07bc09704d9036e33d8a6c80d7123403540d78016210a066ccdd02ed029e04a883b09160f1204ec2c30d7e05ac281409b8ce211e447840818a52001a036c45d0922346a01ec03d01e2001c28281f50f6601b418b83850f8d01b6078800703ea1ecc32689e30f6900f601e80f1000d00f601e87b503ea278c3d9403d8cf60c4402e8d1b092619342c48141041a124c188837506e209d418e803d0602163403680f680bb19ec28686b880af15842d0403d8486152400ec23f003a016a005c03d102a002c4f1882c8017017401e881513e62e7c472800b18f209da005c03d102a0174472816b11ba0c74005814101021f7c02b809b11360c5c306831109e20e8c2448868813700f446c88148103299419483270e9d00f601e87df051e27cc02e403d8f82026c416805d00ae0ba404a848b010219cc33082bb05721e840c4803d0ffe133c06f8c4d05a62a8c33181ec8103015c005805d046e001c3418c5511be0254245802905d20b6c4ef82dd032e02bc05c8080813708dc00386830016015c15b835b0f8222e43b0836905d2025401485e112e6277c0cb80af01031e841c180cd10d10176276889b00162fd43768237000e020440a86830a12015c6b884f70686354c39c81c70ae605f40aa81590f82168c02e809d07dd02062768324801708dc003809b102a002c02b8679113602043e0856301f21f7a04dc057001619e41924081810220b404d89d30fbd026e02b800b0cf2226c41680fd102a08dc0038a6b0f81020602b800b01021f7c33c87c101aa0c9440a408180ae002c33c8bc7113501c614089088017079c02b8237000e002c3ef828f013620b403880a702ea23d456888bd13f629540ea82b1021e09640408876814f029c0c581830f4218ec2de86510ee1029e1cf85bb0c26089204dc00b0fbe079c02b89d311ce05ac2dd85e9062e235c44d407180161f7c02b81e7073e00ac03882ab117e23d41d4842080e308dc003848f00ae00ac14f88e900161f7c14781e7073e0fcc15a80710c3a19142f485bb0f2226ac0c1815d12ae22f2038c48f15520d243738a711029002e02b81e7073e0a7c0158237000e123c3ff807101361dc400588550f4211cc198850a8137015c0f3839f0136154c309409b80ae08dc003854b01ae205404d822d08fd026e0f3805700561ffc1cf8237000e123c2a588550f42035c40a85af113608e407e87c115ae13344168049057e0bd405380da80e3015c0f3839f045616f41d0845d084e1f0402483f10d0e08e4266400b846e001c2478057055218c40f3802b0ffe0e7c2d7829f06d601c445f867707e611cc26f862f0f42165431983e107c60f7c0f882a70136358c0054071846e001c2478057055218c42a581e700561ffc1cf85af105a142c31787a1116216541f181f104ea01c440a8a59153e086c118450b905a0a7c02b802b046e001c24784730cee0aec2858814855308dc003854b03ce015c01587ff053e123c2b681b1036e1e8440a82a90ee211cc33b82bf105a142e07e889b08fe08b430242a9873e00ac2de83a1084e30f42ca41e78552079c284c7df09da158c44d45038bd2232a276c237065f11fc00341e7846e001c15481e7102a11fc192c8d91135079e02b82a9053e079c3e042a990d212e411b8007091e015c59a87df0822113c2d982890aa619641e988b0853f08dc00386af0dbe015c04b889b105a03f440a80d702b7158c3ef405780ae2a7444b405780ae1f7c1478237000e056c4f9847e82b7015c3ef889705fe226a02bc8970f820aa40ad8385102a0ba411b8007138a226c62b81c5105a1784188805682b70a7c11b800705d21a0c15d80b902b50aa63e08897046e001c07c829f870a205207cc48f05d206dc07c88ad00da010c2e9863f0f4108de078829f0d1e1aec2928237102a0aa4197836e85530a7c2fe85ed0d1e0a3c149863d0fbe1b5c53a8094853f0c944168da70fbe0a7c0788e130552149440a42a9812a034406a429f864a20b444d83110a16369c3ef86a906d613b444b82a90aa61424281829f0c2a2034346450b9c2627cc13a8da70fbe226c192882d06d619a4284c6d30c1a154c2fb854d0a0513b62b98e12843b083410e432585e6226c19281c709d90c963ef8e13064a2c7445e860489c3142c00344d78d2a20ca264c5ff111510be265842e8197000c40d80cb05d60dac44b8c211236265c2ff806515961592065c007087e1bac45980cb093b28a441940cb8dd622cc21f84fd0696032c4378489183a04d42508564819710fc001881b0dd622cc44b84cb00920ab4175859d03f6037c626838b132a032c161898f040a08ec5de816b099111663378a10801f03b4227800f073a1804324444d88fe14e206cc46b098e1404241408f811e0362224cceb146d108e24886928843062c2ca44199a96179a20bc0bb093d) (ReplayFast.packedGroup 6 0x9a600182e70fca274c5688833032e0d14448889f05b2228405782de84bb176c2ec85e484b705ac0b886fd19be084c39488810aba02d212bc23905420b72129c30105b5007600e8242849712d45d8424588f60ec44be8c328477159c0c18693054616c2111ce2f106d07c61cd8b6a815b0a041a5826d08320dfa022c2e701a205241a880ad008a038c265889a8297000c4e987e8822323d43f440d18b820ae415d87b90cea1984068889b177a0ffc05684c681a3170415c82bb0f7219d4330879f0f261e04060889b177a0f140df40ad8f9621cc22780d1026a04e409f8141109a000c3f48d7705ee09f4323825b04ba095c5688299106e03ec05640d18f9621cc22784b90a86144c44d814b0a3621cc244889b09e212e4464844f09a6150c06887e91aee27ac211834302220bdc03f802f0b820f641ee414b8f96229423a814a8223188c75140d1814e000c04a88b3109a146c0a189f304fe2252007c873089e12e400780d1109a050c0a089f311ba1f2c2a1827f0236088a007c873103e003c42681430282041c5cf82230f95003e40f8873038e1f2c088883711ce08ec72c81710e1228d438086fd0eb21c340f8800f027e00c211dc2ad048a04e409f80fb04a6106c17b86f90e5615840d1823a848b0ab422784b909a623241228173188e1f1443083a2848b12e422784d3119209143e581f10df21d540d187270477281c05a42238836101c3ac81f08223207c43982eb022215cc6508027053a0b4444d809914ce0d3411b85dd071a1ee44ca82bf040a0c0a088c81f055a113c459811101460b0c0b887090e021d6423881f19166226c33e844f0972122446484f1023a3a641dd88a482230bac14e82d114ce08dc169838d026a2654244820509e20c0c088889a832322cc3f481f110e505160c8814483e31f2c066889a83b309a44ca41bb897e22920bdc8b300d606ec1b2884d02f60a740b5889b0f9621cc0e3884d1d56000c17580490792207c22d8499011506ee1e5889b03761f2c459806b109a000c175881f055a23cc161829d02d6228c41b843103b2229424c814d069a0e320ecc29d05d611a425f81fb042601f411d8d1f05c106ee44d83cb116601ac42681bb103e0ab447982c302d6228c41b84310f9628044528469097e07ec109807d0476185c6e18484837701ac42680d180061f2a035c00b00d622cc3e58d6d106e149440f87350fd20254174848b0f7a03442ac802901e2088c36a8bb681e30ba44398365099601240b5817b18d6024c2a887b9189a00ec03e40d1863a0cac40f82b714dd01ae0358e1106d601cc00584c1098e034454e81bb01e21aa412541bb80160dac03980db098e130448783ad09022e3c0ec81f11b86149c07840d180160dac03984c7098214946b6881b10660b5415b80d1062210ec02e81f080d7002c1b5806b086e130400a81bb00e6036c2a7890f057a092c54e85251036034645e831d01a21cd43f240d186d601cc04a80d114dd092e33d8311178218da0ddc43f01e335b419f406b81e2092c0dd401f88d22ef400f86ef00d6123445f856907e5092e0a083751aca23741968293083506ee21c83cd114212640dd82b7103506ee6b284991036146425a81410e6a23744f9824b0fca0c7419681bb105218ac53743cd89161cd43f28095079910e621c843f9ada20ca21cc3cb087e35b421c87d2887f10fc04a851916420cfa21fcdbd11b910ee35284930bc510864de801e83c300b40f043d18e6a1fa21e6c52510350e8620d87e481cf039c3ea436989c2097c290432780d22c7a192c7e900d2207a131c327064a01f2118c2810cd609dc1368575061504be25e812e82c7129c0b1401f803e0da437741ed878235220d7c1af099601242f981ed017a313c13182d8841711a425d825f09c208c44ae41ab8a2602bc31a40e78f6e026e06b83d1084619ec10584b1097e132c3668845107a114437e8281045a1cec04d82c311ce239415588230fce039c3068079109217a460040e78b362b445da8b6f0355026e0b5817902ea212418b802b11e2026c349847d0032039c63380cf1015082e1e884230cf635dc105884902f216045308a9d07421c1c6008365072e202c15b86a900f221844948a0509e20f34422420b87a235dc211802b012e082c27889230c161bc441e84b9091201ec09c80fb05ee09f45da861d16de097412b85e702ea02b4106882284172f0433d890109062e3c240820b08410f461e884238ac621321e8c4c71782036c33d84c109062e3c105842310920f44260876d0c9a109e4738822884713042638481178210865018b1102a20b0c30682af1045082e0b5817902ea21240738da51bfa033c3c3880b037a082c54f43f189e22b6a1f7c5e90bfe154c2c843ed8a0224ba1f3ccc910890f8e15083df11f20c0a023c3ed07ce011c23043e182560c121efc2370542001a126c24d0c8d0e8e30f8642874317a43b68be3072e0a5a1aacdc30a4d04be00f86ef025e2f041aa438389560da60978354815719dc055830486c305fc1afc1850f0d0d6e369854c86ab1b4c29b40758da601d21a9c6d30c71001e373800686a310fc003434b8a96001a198c533000d0c9e1aa8006864b0d4c003430186c2001a17ac531000d0b4e1a58006856b0d4400342a98dc6001a153c6e1000d0a861ad8006853f1bac0034281891e)))) (q (q (q (ReplayFast.packedGroup 6 0x8e41168311056e0a841f083e2813f156425a81c701ae0ab4467809f1046239c0b98c470e9207b42be80b11472112c27d864900f60a52058c55908ca2edc30f871e813f12d42ac88cf058a122c014822d0d6e0bcc188805d016220f42658049013e17a42f585f90c9a13c4491807b041a301c0968d950a7d027e2ac89a10afa05ac1cb83e9052e118404f85f715e102c61568559096a11946648bb7140e0e6430f81a307fa1bec35086568043122c3db81c701ae0a040dd88230002202c17481b7038a22b441e844f016219fc30e834b0c8e248c13a82a914de319c010885a816306dc1408673094e0e541298c930ba601f2000c2af096a23940b98c4700021dfc39f81ed0e0606940d48a1f059202c419981cf027e0ed44648a3883db17ac2fc857710c21bec34f8656834b113c38186490c8606a40b0862d143e12540d241bb8cf608b40e3831101e201744918af10da226e45e085e9072e132c5b5883d089e03b412886490c8630e431682950e961e0a0c2c7b7006e026c0e380d70cf60074059884505fa097c23484bf055a07b42ac88cf184e068c0c2882311ce3a642428c4712460e5c3a185cb0afa07fc2fc8861082a06ea0c2c01d006e035c25f8469013619ec11a8185177a120c2428355124508d61168311097e11a433d8e99090a2f04491839702ba25243c3816b10c6198c2fb41ed8f6e211425f8469038e19ec217883d097208d441188e702e61c2451a84850ebe1c341cb81ec846b19ec07889231d31024e1298093030a319a0e2c2e9036e22b41b08a4c83771a7c60640f189260b6a04dc09b006e02cc00e825b01ae1f2c1c2881f012a122c0dd8143038a00a411a80f1106d06ee0a182e9036e08f441b81bb11cd08d62278a49096605043de823502862f842a14235855e050c16181bb939a311c279409b803a27144264037803a2a7404d87d50f5e06ec01b80d6821312243ec40378166050433d801d045a0e141b883750fa20c7413f829304720e8412a81090fa60c4429682b709ea09a402e8b1f060a09cc03e844308d6216401b86d105b2329c11a427b847200e204dc09b166a02ca04dc01d0f6e09ec2fd809b0ab22c2a13dc7b70376007406b82dd101609ec2f482df0cf608b4368892302ae1c1a16ec0d704f617a416e82df86221c1a16ec67b02f208b436889230e0e1b2c16dc34b02f909ee5dc809a837706ec12d87e883770b6c06b82dd03750796338846903c906ee3e580b3003a05e41b284b911da312432a8ab3072e05044f988dd04f6312c3a784f109f206ec24042dd8166007427e845685b700743ea82ff10990b662ab8559050219da16ac4230fa9096646784ea81670d4419780b30257096c3e540b38256096416a80d7098e0074059881f05d208e43de8c5704aa20dc1ab81da85ab04ac151c385003902ce06b84c701660072148c61d000d094e11c82528257096c09542538366094a12cc25904b60cbc3f4425b938a007212cc01d04b60a3c3de8d7717ca0dd412c872484d30a842ee425b8ac604ae197884c81970f14056401d84d2007445984c9003a22cc12d812b0f8e032c168849c84d3096c00e88b3025613f442481410f8e09a404a8931096a09f62a2864106e909a642482691035075e0a084fd091104ae095827d003a31dc459412b83ae0b6c09541d78256096c16c812b04fa21bc12d87c7012a12dc6b68833056e0ba40eb8aab078d04ae15187c71036096c00e88b304fa0a4415680cb05a220cc19a895501fe04aa148c525109109f613e8291003a1bb4459423d854208f2148c2d505220b6e12d87c705d2012444b8c6b099a0b6c04981da85b705fc0c2877885ab0a4412d82d505b3212400187c685ab0a4411c825b0f8e225c26382d503af0074459886f0f8e025417482c5038e35c43fb831d1096075c16e42d5803a22cc3308675056e135c60142918522206a151c01d099222ca148c26904fb0d444244269803a2364459425b8fca00742b188b284af08e415b82a104ae0b6c05781970a8d055e150852c82571a3c17c401d825600744248d6304b504ae00e88490f8e096c0a08b350fca04ac41989e31036025425a88e706ea0a4c13f89cd118e232437c846709d6055c34e8c0d06da03fc2a2412b803a212412d8b350fca1adc035822d0f8e0c44134881b0472025415b82a109160c14537812b07c509a600e884904b6002c3e3826909961adc035822d062201740a088e506ea05ac13a8bc10bee3422134cb35028221bc4f98489021a0a4c13f84fb06520bdc3ab8711073a00c4076425b8d6e0074424806b065d007614f843d003a1f1c134881b055a126445088f50fca0bac44b867b08d212fc12d82c2803b10f414f87c704fa1f94001881b0932228400e88331512225c2178469097e26da00ec29f087a1f1c13e87e50006206c24c88a1053a047c35488970cf611a425f805d003a18cc217848d1d3221bc27886c90972148c363851314be1de200ec29d06d61894165831d067a0cec2b281cf029226542f48205003909f621e829f0d6e09f441982af162a2c944738d7714ba1dec17b8455027e0a4432386490b9a1b5430484fb0a8109f614f811f087a1aa4329881b093207440ce88a1112e19ec02e8469097e007c43784830972113c0e484f10a0a1b2403d8d09080e2b940be875907aa047430e841f0c85) (ReplayFast.packedGroup 6 0x424c88930fbe00b4434844f003a072428a818f10c21d741e083d50af62392016c0d700421314024807907860f24496401f805a007c0628015000200740108003012602c407186530e0e0cfc0a787e081c702c4014801d00060b9c00a80010042038c2c18c210fd221cc38384cb05a20a6409a899503520fc427a40e3803a13bc17f88a48163007424584bf18d22244012870707960872049c0c5003e000c16280150002007401086c50e0e0cfc12d87e90cf600ec3f084b50a322c1419b833908a2358400080b1002900ee00182e7097e1ea406080050f4e34aa00fc01f005b00541ad8000803f031400a8001003a00b40bc870714f200ec050881f0cf62c64049881708d212fc00f84830c4a26842c284f10c8e17e4679853c8127000400a801d02f211441b2401f804219ec00e8015000211a425f848d003e120c0d2880f09e233d41dc8523089e124c0be83d50a2e147430e8399061900ee0168a61003900b6062801500020074010812b0cf600ec3e8829d05d600b4557896f032e0ee41f2816b0c06252423683971746056438b402d802a000405082eb0cf600b44078451102e11a4049403b82560054000801d0042126401d8559025e0cfc31288cf0116113c5f786470bd21104556864c8077000400a849900420314095867b003a04bc19f803b0fc211a425f848d01c62f540d287d909e20ee425c844f039201ec1ed85150dee3534430412f80020ab4010822e8077031433d801d0002005409782eb0932008401d886b0972113c0e48515031e17a42f58861030a1932097c2eb08d2038c049412b802a0004610817b0fd1038e00a8001003a007c071833e818b1f04000812f00e60084095811f0cf600740d58707068a14b40c68d390dd203120d5c12b003a0054000818d00721ebc34480910f86053c19f418798421f2a097c00100e60054000801d02561ecc24c87c3030e12e43dd812f0016022a0c3c01d0f66298400a8001003a04ac01081870f66126408f867b03561564312808b119e113c5f786470bd2110455686d083570054000801d025600840c387b309321f0c08f867b025e1eec22781c90a2a063c2f485eb10c21b440c2c1850e2213c403d8030831f005422780010932008432186f70c42063a0d4c0151ba200020c7cc39030b005422784b9003a0f6c07683c107321da20bfc4cb097e21aa0aec58504961f0a037c43d1135005600a806f04b6226a037c43d00dd04a6175829d0aca0c7427381dd11dd0326001843d0fd101e614e818480df035c00ac0c9002a01bc000806b109a130433d801d00421c1c03c85e9044e1db2064c01505fe0072037c06f002a007401082ff0e0e1b6c21e8a61103d031e358815c818b0074000862513420b3c557406f802a007417f8424802b000400e801500de1f54566806a80ef02e4032406f803a005421e89c50fd1005603b81c5000200745668001031e10dc010806b109a130406d80150a9e1e1c0bf806f1046031417481ae818b1e1c4058a890ad22e3c24d406f8cf6008400080790622214c10485dd0aa210d418481290cc60d9c297806f00b501de0e281ab003a06a400084c7004201ac426867b0982073c3268823018e0004035884d0982008426381cf0c9a19ec41e801d012a28040ed8483078e06dc0378077018a09c40f240c78002202c0dd8335018e0f140648482839f19ec010892f0ed906ae00e81a90355071612d84248377000434d801d151210144b7880f0776205a0d5c001087a05ea0d4cacd0001069652d8195870612920c7c14d05d629a20b9c26b06a504862f2825d111209bc1a940e387860cd448b898b019206aa059c3c30f5502c61df82f717ce38ca016c4cb05d600b204dc2b504720a7411b82d112d60adc5228195071a04841f184e914c5009e32184dd0521002e0bc86ca800300040598c5d00390006010800b003a009c00081c70f961c1c11b82d114c2207c11c82e704921b12000c00b0042009c3f4829d003a0dac05987cb0006207c15680b102d605cc04d818510e612e42278c470dfa1dfc394873b01c60b2405a831d0002069421888610aca04d446340e383520a94126409b8136009c059800b0006207c1758021053a038c007418587923aaa0abc18f0169038e02484cb03f102c6013800b0fd2000c04fc8e5103d013e140804f06960d2204dc0271135024e25f8c8b19be084c071888105c22652016c049079200b4071403b879216744ca829b03b100de29a860f07bd00b6626888103b1009e14f800b8016008654e801c8017008404d803701660074013802d045a00f4005402d82820dd41b88293005a0c4412a833e805b05041ba829304fe0dc4005822d00ba00b401d832311ce05cc04984d1178212c446488948127004c0088ace807708b402e831d0cf60cfc2ee803b0da23a642f48587180212d40b988c9118e1c245f087c50eb22f6c0f8403b8cf608b42828cf50022002411c82b712c100b6005822d00ba05041b8831d06ea0a4c13f8275005a0cfc191841a805b103c0ab85f70b1a180a013c2a30043035c04d8037016600743db818509160084014809f101608e417480b110460abc013883d099601246268c6b012601f431f803b0f0d009e40582e9003a156425a81c70796113c2328cc90776281c5f48399004e065c016861903e622b40a9835e8163)) (q (ReplayFast.packedGroup 6 0x27c00a8003005a1fa4068807f0d8a20dc5928039855e35dc103402d98ee343404f801500f200ec17f83c500560cb436282e7025e308403b808100d5005600a803904f600b2038c097024a039a027c159031e38aa016c01500f21f2c027802d0f6e06b403887ae835b1f2c01c8015024a08dc4e487b4805b00b45e387ae809f1f2c0988039002a00ac0db82c9024a0cfc027827706ad069e1e3807900561fa40d3832d025e004c33b826d04ee08dc0f88a210fa5004e235839303ba06f40c181ad0025069e2f481790332235c58f80490fa500e600a83c70072069a098c5630f5d01ae1e3802b01de0e3c09881bd00d504be15d897d056e03bc040cd7503750056040801501a604bc3d982ad04161ebc47a8097053e00f43db420b8f660a0403c820b0f76113c47280b782d602da105c02b059206a4115830505ba1e2a00ac0150f9502de164802b06c1020605b808101a50276260807905fe0bc421b822b031e39e2040c09d016e020404b807900561ecc3d784990f86281415588f4813b0ccc04e414787021eca04ec2c9025e02dc03c802b04fe09a408587b30f761264227809d0f85044e067880a813b12341a640818666034c015831700f203bc09787b3012e0cdc18b82ff072e00f424c804b09e2044c3d787bb089e067403d8d3280970c5c04b80790da203dc06740158d6e0ccc3d9809d013e005404082ef009629543d7404b84fe0a040158079059206a4025818d0362051c1c9838f04aa0f142b6820b0462029433b425585920a04015836d0615020604e809f06a1005604e809f06a20bbc00a88d901cd005613f828100560b240d4804b06ca06c413b846b002a140404089250815027604e87b2848b344c10bcb9f0286307460c85b6834b062c0c1833f050200ac03c87ab0722095409581f104da0d2c20c804e825f230c1088ab8824f01e40d5848510ba0664740409d80f20ab427e8563013a0b243d740cb805601e4240848303e2061423480ca813f027c10b881f0a4a2132063c6ed101502de039809f834e085c40f81a5018e02dc0b5809e816f207c05b82c901bb29543f440b780f2036413f814d098e0ab401582d9031a04bc0f885d911ea1fa41758ad304f203740f787b9016e2202063c81f055a23dc0d2802b00f203640938431106e00745a481f104890076015836500f2066407c80ef018e1ee40cc82bf0039069624c88a5097e12341bf8873097206921bfc42103d9069622784bf08d201e474c848515f606921b6c2c9005601e4151818d0bb2051c2564367867e0d9a10bc1a7042e30841b68c77067e158c3e8436d98ee158c1b387d0842f069c1568c2111ee131c347802b00f20d7c09780d9149613dc60181f109fe0e4c2e5821686cf00ac03c82c901b20d9603c818d04a207c20d3c1a70f950d86151834d03190cce0b588e50f65069e63b81a70f9504663598118834f0ccc52584ff034e1eba1afcd0d03550cce686833286af07c468d824582f206aa000c245000106461f78000828b0514000400b8016064211dc23b00010d561fa800081f303e4000406d80da0002183c30700010d4e6778000814f029c000409d813a00020f4c1e900010d361e98000824b049400040cd819a0002108c211000105de0bb8000826304c4000418b831600021a4c61500010cfe2a98000867b11dc0004017802e000219dccdd00010ce62d88000862b0c540004317862e000219bc60500010476005811c866b164c00043338cba0002196c6930001079e0f380008307060c000432b8c1a0002072c0e5000103de07b8000861b330400043098cb200020fac1f50001046608c800081ab0354000430587d60002120c2410001006600c800085ff1bc400042f980161362067c0cf0001025e04b800085e30e9c00042e18d32000216fc00b0df10b764a0800085b3232c00040fd81fa0002167c42d000108960058224845708ac00042c988220002154c7a300010a8e4588000805700ac00042a18b8e000214dc5ad00010a662dd8000852b18c40004291873e000213fc5ab000109ce5fd800084e3169c000426f8b520002135c3fb000109a640e800084bb30fc000425b9cf6000212ac63b0001094e5a9800084a3184c000424d9c12000211acdfd000108b66d88000844f2b840004209959200020ffc5f1000107e6692800083e7197c00041f1940600020f6c2f1000107ae678800083bb174400041d990ce00020e7c94f0001071663a800083772f7400041af962200020d5c8f1000106a64da800083331244000418f8c1600020c6c595000106162c5800083030604000417d875200020bdc00b073905e622e800082b31844000414787560002097c3b1000104ae2c780008217164400040ef8b2e0002071c599000103162b38000816319e40004093874a0002045c5c3000101e633e800080d706b41a9837e8093000433e846b080500b600083c701de0b940cc4021800200ac33e8597015a280a00fc4bf082d0076000802b0d2619f40f4817d1c0a0e4c0858676802b000433e82770102140423581ea801715cc000c00b002a0004610806a8017008400e80c5003e035c005881505f6096c38386531135002e00a8001003a1264016800b155e189404581a309c62fbc2f58146805b0ab400e88ed003e000400a8499112603143ef802d10d212e400a801f018a) (ReplayFast.packedGroup 6 0x9fa009c00b087a004c008801d005a008471a88f4805b005425f837f003a002c0098011012e005403c802b097e11a450282ab11ea1f444db87d2803b004c0058015019a00b40ac818f005e007424c886b105e111407d80ff091100be00a809700f212fc2468bc1058100b603c82a302d63a0a00ec81701421144407401380160dac00882f3087a004c00e8021005a17a447a864f0caa0ac4156881701422a9c568841312ce13e43148876805b002c04b830f087a004c00e8021002201e417f86d109e229544078dd5102d008610187d0803b002c187843d0026004400a802b019a0b240d483c5003a05640c786c908be017c2aa84e7004207ac24c8a56804300ac16481a90022002c04b85b5117e0b840b98302803b00ac16481a9061e025c00a807905361b4412e850508fa0e3c0f881fb057e1122009c015005612fc246846900fe07e400e4011801600440108071066e0c5c17f8c57005a0cbc0098141166a23743e987d906420c8c25c844f05ee23243ab875d0e2205ec01883d6805b0044005802100e20cdc0168d6d0e6a1f4a010c00b062e0bfc00883c7012e005403c802b053e00ec07b843d09e21414286800101de08ec52b8dd5136500460058011004200bc1978337006e2cd407340378fa21f544f187d2805f002c18b82ff0042004404b831101e20cac02e85e3124613c42828141091226ca010c00b066e004418b8097005a00bc2f181131b7a2d14010402f80220d6a016c00b062e025c188835b0bc50046005802b053e0c5c21e82ff066e01e400880211c6a3a0c0b580ef072e00b459288a30072203c050802f192d00b64048827093208640e580ec804338d43e8822f0fa5004607b850d0a0a0c5c04b843d023e0a7c015832d002a07a41c9801d00221e2424c87848023218c2c680110ab6139c1bc837d041a090c096808e803b005401584bf091a22140ca400b805a002c010801d014e039c14482c5006e0bcc1ba88bd021e1bb43f4828d03fa2b4201bc05500f90076010800b014e00b4009801d01ce00dc3f48837051e0abc1ba813d026e2d7c36c4037823200dc14783750206255201bc695055e0054263807900561aec2f486bd05860b7c19684f102a62404428401d8016029c010802d0026039c00e87e9106e0a3c37f822080270a0403c802b056e012411b8677002603e41968179001100860168351005a002c0538021006e011403ec0810fd10116016800b004200dc0538054806f0ad403c801500760b9c140802b056e012411b823d12d602e405e803718c10086005802d002a011400ec00b005a306405381a709fa289c5428ce503c5002e00e802100fa002c073809f103e088c086409f8dda039a005c07d0042002c40f809f1099002e016800b00fa00740638281002a2394052816b15ae0db40da82a8814b00ac16481a9002a0334263828100f223940b5836d04aa06341548855078a0e3c05d81de80fb00b4005835080ab2f1c02a402180160074016802106a2039c376807d103d027e4f1883680fb0374010c237050201e401582c9035200841b6834b03020e4c33b88bf057e07c420084ad02550086015830b002a01e406681a910aa03441e2400b803a00b4010881f055a0a040888079038e002c25c844f00c302dc161405593921f4a010c98f003b00b4010881f003a015441b89e306a2213202ac015098e0a04015807f014a009e0bc819916910076010802d003a20dc40f89e3109a01f404f88730fd212e436682ad058627746bb8b5f0e121cec3ac802701da05ec1fb841d05660152013c9dd005e377426a401d804200b4141809f10e6113c40f82d1055a0a0403c802b058605ac013801d169207c40bc80ee804f08dc16882d30bba01e423581890cee102c19683530bd2009a010c02d002a01e40158021098e018404f80d51d0605ac06c83650196371408cc5630fa5035600a84c7050201e4015807f014a17a40bc8199191a39e2052c02b002a0a04263807f00f20cb416d81f101de09ac0b5839311ca0d54583407f80f211ac0c4811903f2102a030c36700290086016802100fe018471a80a505aa050c60e8bf5183203543e98809051e1c1206ac87f0e6d029603c802b0592064446b8823048a2022030c0210502029416a8b3500c1029603c802b059206a419f83090c660d940c4838e80430d440528c1d00423a0c0b68bf518321f12010c09f00f200ac11b82d305a21774010895b078a0cb4068ce0f1409008603e828100f200ac11b82d305a217744ad832d00420e4c0b5867705560b0a010c28100f200ac19680210312102a052c07d013e018603087d8810700ac18d8b79061501862278c1d17ea306425182f90e1e1df4076803100c2020c5b6409f802a132c148827f034a11ac186407d8502005403c802b05d60b240d4833f053a0d940fb81ef08d609dc02181b5036219dc131807d132a102c05480a5066204ca016c09f005a034405380e718ee0f42053c015019a029a068c02d013e0054068884d1ada20dc06a83d081a3005404f80790056308426389970bd20cb40978d510026120a03fc015099609fc0c1818b00d70e4c186402d802a027c1738003078e00b406887e9029201ac03f84c700ee30943dc81bd196602064e9883680ff005400187e900f200ec45282e7078e052c41b896b015e367c32a88f480d7))) (q (q (ReplayFast.packedGroup 6 0x763e58017804e005c00e4029860e03ca00bc02918ee005c0ad40298676024c0038c7702ee0d7c525818b09e20e4c0724027800e0d4200ec7c1000e10dc1788093004e00742788507005100463f180c5002100a65e38a8502d624a43f18126803b001c00e4027800a001c10880290f5e10dc182822d008201aa00ec43704e5001e00e889b000a007401588a5000e0b3c3f4803109e200dc01682e70472009c4e98ad11a1620da013c00505ce0b3c19d809300f200bc41b88e702d62e8c0d5846b004d00b625a8005059e1fa440f8a6505ae045c19282a5005a00c201bc005096a16141254031899609ca017c005056a08e411b82d110050076003801d005e000c0ad402f8676024c27e86bf0bd206ac0b58a84803b158c003802f0fbe0074003402f800a024c167833b0fa20ab449885e911ee06aa015c02b0422226a015c0070422131400e802b05ce005434480c102921b046c8803f01bd00ae24583cb06d61f7c6108a2909fa1af44c4864b102a00140d089cb059a168c26d8117077a0d043a8875e803b13f473580168037060c12940078f9604c43e0808b09fa006c73580068037024c27e87b3055a0b0c35f816b0bd2038a00ac4c51279004619c81268017045c37a400980f2121c3338079090e216c338866d08d60e4c19680f902f238aa003c2e5060a022c14e833f038a07bc0e785d7072a06cc33280c2800b001406b800700220014005801500120b1400d40138a461f62004c009002a03dc278811f087a0a7c18b800510d220b46ea82af11260b0c0b580128013002400a82c5000a006e17d801993a620b200ac09701620f1c002802b056e22441a2830f01550026115829101620f1c002802b062e10f407b82a1060e00244be80188017001406b8011000e001444d80030029001e003800b000a10f406b400b8016001c002835101ad002e002800b11360056002815a8017001444d800501ae002c63b829d067e0b24002802b102a1f04175809904de07dc1138197036a010c330865b19ee20b41688122801731dc00d400989be143a003c00501ae002414f8005113600140ad80051136001c60e84a105a228a441640078012001c4c782c905020014015801b10d20f14005830b0bd21874683400789920a0400280150bd205e40cc877104ee0bd400d8869089e235c321882d0c3a0b4c003401b800a005c3e04015867e0a74164800500560a8c19a800b047e196c1a785e504e205f4133834b0f42087c16980588013001406b80090029004e04b80b10da2001401580ef1bd610a41d9824100360e1c1c586c30ab500260588005102a0d74156848d00120c5c009886911ea12e422780610fbd00260028815055a0d7404b80b10022002443484b9039200743ef819d06261b44016c4f100f6057a00ec0b111ee0a8a004c1450011002e002833f053a002c19a4015800a35f2009c02b05220482008c0050f81002e6f5824680131234015829107861eac14c40058022002c04b801500f2004c1e3801d001200bc00284c1098e036c11a843d065e01142f181510512243c15c81bd0812079430e8375026a0dbc323831d088e0b8c05e844c8013005403c802b18d212fc2348a0503f22962002c01300220014016800b1ac601c2002c00b002600c400284f1005e029c0388b3502820422002c013014e002c04b801d078e00c4000850d0022001415582b9057600dc00488f7041100de47a8772800b00bc03c8015002600ec1e282e7014e002c04b801d078e00c428687e7003201247158005037e118c0f9840d02d6127c0de80af1966367c0e14031802601e4018867505720aec1a9838f090d00c60058013078e007403c8011005e025c018835b0032017c1878377006d012604b804e806f118c00a83c5078e338c0578d9f09de274c4174031802a01e401584bf171e281200ec3c7012e01e423585050812006415d83530815004e0058037065e007401b828100260044005809700f200bc1e2804900aa00c4286807f058200240268e2a80ff00ac0c780ac8063015401b800b00260a040088079006219d402f8d63022501f641389e3101d017e04b86d1035e0564715403180aa00bc01b800b009200741e28281012e01e40188487005607c40c280ac80ab00bc01b800b0092004c00e83c50502004404b807908d6141400c8353009a00c414386d1030a26e2018c02b006101260098037001600bc00e83c50502004404b807900560b240d48295061606c41a58393003201240f882a102b201341604049806e0a04005802b059206a400e802f078a0a540d8839300320c2c20580a9054e1fca017c015019a00ba00ec015001600ac01b82810092007425f846903f201e404b8a0500260044026828700aa1434160818f0696179c02f80ad02ca0bb400f839080bf00ac164829b02cd015603c8bcf035e07c2026c2bd057e358c3c3404988d212fc03c850505ea01fc48080490fe5007600a80cd003900de0058037013a004c02a805f002a036c26384c105da08d403c848319a2013424f405f802a036c03c802b0592017c02282a3053626ac12e405f802a131c03c83ec80ab005457e800a809312a405f80f4808b05640c784e4806f0d6c009c00b00260a7a018c31b02c6020a017c0110016005404984cb052209fc11580fd052e0fe2016c29f0015007601582910166) (ReplayFast.packedGroup 6 0x1f54167883c803b000c25c883c802f097c48240078006035c00384c9084a001c6b1801c800f005c0138007065e1f2a003c005004e005c2b187af09ee2fd46b883431aa6008401287bb06d2001c3e1402185e201b40104027803a009c3e580970079008619f80930041009e00e84fd03ae1eec0498b350d7e1ebc2f4833f0043022c071401d80061eda00bc00300e5002e001809702a2178a001c00b00060d42003c3bb068e2b7a001c00500160dac001801d002e18940e88027050a05d44e98ad103aa191c0cf8085000e0f3c5ec8de50e62192c08d8b1a800f001c0104027800a18940e38007004a0dac21e8873064a0b9c36d88370d36064c36b81d30a26019a008c0050326004200ec00b084a005e2b18003800a002c0038017004e189400e80030fb212dc1dd8cbd00562f62001c007000612dc010c43d10e5000e0018007087a00143128873103e0eec65e8bd9058e169200ec00b002e009c63b8005029a10f401080050c4a001c347801d0fb212dc1dd8af7197a00ae2d282c70fa20b9c555401d800e007425b81b8803b0014001868f0c4a001c58d851f17ea35c41a187570e221ce40bd801d124e203a013c00b084a31dc3d7800b084a001400b86250d1e2c6c28f8bf51ae20d0c39c801d0f660014003848b15760b9455587ba803b001411281a300ad005e002800b003a053400b87e10b0e2a24417802718ee10f44524027867e0b440944017802e009c63b806e804f001463b8007004a31a421e881f0fd2001417584c308d207e403c814d055a0b2c161831d02d625fc06c842b090a019413281f1098202ec18c80c514821ee200bc005029a10f400b802181921fa440f833f151210c40948836802f130c0108005029a000c00b8027102a0b44544882c802f130c00b4011800a1a3c31281c1163613dc5fa8d710021009e0028565063a261200ec7c30f82002c21e801d0f95008600b87de803b002c25d801788d21a3c03c8c028023046c257400b80220a7c002800b0022001c0128017003a0b9c01084b9004e224401782570465009e00284b9089e009c3f4883711ce05b444d8a3518d21d5445283bb19922fa408e81cd169d009e5148118803b005c1b187ae802f00140058011000e000c172800f131e026c229400b80220a7c005401382720bda005c011000e0dac00e8017004212e4005800509fa158c60c8bf5183a289c009807b0fa2192c07082588017001440f83250fd2189c00580048043001c43985630fb1005e0038017003f001425c844f001e13f460c8bf5183a289c03d85450c9604e42758c0517d5005e0038873131e001c19f829d145213f441386bf05a60b442f480170ac90076008800706d62ae400f801d089e00143d987af1962002e0d0811505ae2994739800a803f001c002800f09fa1eec60c8a2717ea307403d84890f66192c09c8258803300143128020802f08fc1028994802300140038011058a005c0138869003e0b9c17d858311262244416801901ee13c42448625176a2c940438038804f005c008801f000a001c0128c6905ce000c0b7803f01ee194c27880270972160c227807b105e32c401c4027800a21ac0a78826803f001400b8011003a27c418f87c2803b001c3dd40179afa00440c38005000e0b9c0128c69184221cc2c188a4802b0adc126401194ce00440158017000a299c008802b000e0034003801d002a028401387d0802b00143128069002a1f6200ec0050c4a025c0588007062e047c07b805d0a0a007406280f904a2079c095816b1356239c47287171012007c1bc858c8057001431281c7000e0dac0158869102a113c00a864701ee086c2788441091100ae00282eb038e001c312802b005a203c0508021889e138c010402d800a0ab424c82c3002a05c40bf886b0dfa0b2c387856b006a11541458051027e0232015c005012e0c5c08f805d053a0cfc12081d9047e016c1c481f480432fbc32380a30c0217bc1458af309d604e45ed4015800a189400a401180221ecc00281d10f5d004653387c10f6600143128007151200443dd801591ca113c1148bee8023001431281c7012e001c1b5811f01ee017414e833f09e21414008844f0912191c10d8440802326cc2fb8826800f00ac003829f00220084001802d002a00fc3ef4015800e194c01b8007062e02c4262801501821a241b98673060e364201bc0051126053c416402d800e0f2c04984cb005a00dc01d803f800a1894271819b00a624342f787c480770014001821d029e1f4a01bc00505ce000c04b803680530cec0498028806f0c3c3f18248804300440038021053e005c045881506ba0ab426282c3042605ac4408eaa804f001431280268043008414f800680430014003801109960b3c31284e3005a0014312809304221204010801d0336014c2e587c4805b0cec0498007005302c418b81ff00510046003801101a500ae21e80068023001c008829e804f16141428646802f00143ef81d1102900463e08007002208440028625012e02c43d78315004e13c4368830f002d009e00288c302b90076002850d0a0a0c9c67a4011800e00440a38091002f00143e1814f0f69004619e808b012607b425e85050a1a15d40234007804e005c44d8005002e007400382cf0fd2189419282e700ee00c42838011050a0784130401185e22d2404984cd0021)) (q (ReplayFast.packedGroup 5 0x131c167800f0046004428380131692207c04a81db05d212dc1dd81b30326083c136823900021212009c007000a002427882cf004600945fa8d5113121af427b8d7106d20b0c32582f90b0e281c25b83bb02aa0222008c005000e0b3c011800900f203642638901046a10ac2408483171e21442c3839703e2118c0c084b707760f544628169088e144c219400f800e001416780250016002408388e5001e21cc292810d06d20ca445283bb068e1bf462b837a801f2364005c007000a003c0e38009098e01e406c8011098200ac11a8483171e25c400683930cce012400581e68023000c211800f80061f5400780070006002426384c101b608d43c3818104b601e406c8b8f03e205a40d781db0225003e0018007000a002403c80d9098e213401087d517ea35c427b83430e561ce46a9800f10160bf40ed82e9096e0eec0d98011041e08e41808483090a1164000400f800a0ab400782250346055a007c88b0bea181c56f817111c900260078009000a0a140ba88f513a6354c56881d505621d0c0cf8a3504021c340288101020a12240194009801e2cd40028003001e009c18b801f003a20f42278cb1001213c4244807b0272057a004c0070006001403c8e99001203a4422400980f2006c004400f802605046ae8005001e004c00c801f004a1f6425c800502820dd41498371049e232400b87d10a222f6c1dd8e03180d007e0148006803300140038003002605041ba8275001e0b3c19f8025003212c425a84b9012a008c435807d0a4a097c19585f708de14344d94019800e000c00282cf02820dd41498371049e232400b8023089e2f6c269811b09d6101c2af861f06b61dd45db83b6802f00140a0837505260dc412782ad11ca2e7c16f83af03460d1c3968057143e02d430f84971a89003e0038005003e1fa4167800e8027001c0028003004212e400b80190faa004c40582fd005a0ba40b58257084d004e00280030972007c426844f0146033c47281710e0200bc278848900f6004a017c0070006001400f884d012e113c03c8e990da221142f483bb02c2192200bc007000a000c3ea82cf004a007c4268021089e12e419f802d009613c4491835b0a7a0d24289839708fa005c1f3402d800e00140018021003e213417e83bb199228f4701839705f226e41048358805700c4003401f8d6e007c013800513d604ec0a18c1d18322fd4147806309d61c44313819f182e03aa013c0030845007e002801f096a12e401380210fb2008c0838216803f007c27e814104fa24c2011c007000a008c4074027800e084406687e0803f000c00380050d6e1f5401082cf003d00860018007000a) (ReplayFast.packedGroup 3 0x10006035a000c0050002002c004828f18ae0dd41b7810f1aee1dac17b8627196239d436783cf1bf100060038005001201e406c84c700021304015842b09062e3c4b8832f0cce0124312800f001a1f643f0810b176e05ac418400f800a001c00484c100f20364263848103e20cbc2418667171e012406d823510a2025c005818102d2076c03a8a810ade08541448dbd06dd0006003800900f2036400580010fd21bb446c87d1001e141c6e28d51191a2c7c3e9826d047217a400a823b03e5003e0038005001201e406c84c70056240411a8971001a079c4284001800e0014004807901b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472822 : (runProg 6 (evenMask 217) (s2472822,get4 s2472822 0) p2472822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h3 h10 h14 h26 h28 h30 h33 h52 h56 h58 h59 h60 h64 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u9 := (R u26 (R u14 (R u10 Z446 10) 14) 26)
  have u12 := (R u26 (R u14 (R u10 Z452 10) 14) 26)
  have u2 := (R u26 (R u14 (R u10 Z457 10) 14) 26)
  have u42 := (R u26 (R u14 (R u10 Z459 10) 14) 26)
  have u78 := (R u14 Z652 14)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2472822 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33),Z4011,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u33 33)⟩,(R Z1049 u5 5),(R u101 Z1890 101),(R u56 Z2769 56)⟩,⟨⟨(R u7 Z339 7),Z4119,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1193,(R Z2165 u74 74),(R u121 Z3037 121)⟩,⟨(R u14 (R u10 Z663 10) 14),Z1494,Z2356,Z3322⟩,⟨Z894,(R u128 Z1645 128),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3823⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4049,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1076,(R u37 Z1913 37),(R u56 Z2808 56)⟩,⟨⟨Z386,Z4141,Z386,Z386⟩,Z1222,Z2198,Z3129⟩,⟨(R u71 Z736 71),Z1555,Z2395,Z3385⟩,⟨Z926,Z1750,(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z3922 u42 42)⟩⟩,⟨⟨⟨Z183,Z4069,Z183,Z183⟩,Z1125,(R u101 (R u71 Z1997 71) 101),(R u56 Z2875 56)⟩,⟨Z529,(R Z1282 u90 90),Z2254,(R u128 Z3186 128)⟩,⟨(R u14 Z774 14),Z1577,(R (R Z2459 u64 64) u176 176),Z3506⟩,⟨Z964,(R (R Z1791 u3 3) u33 33),Z2683,(R (R Z3951 u12 12) u42 42)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4100,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1161 71),(R Z2061 u120 120),(R u121 Z2934 121)⟩,⟨Z597,Z1392,(R u101 Z2310 101),(R u128 Z3245 128)⟩,⟨(R u65 Z849 65),Z1597,(R u57 Z2503 57),Z3663⟩,⟨Z1005,Z1846,(R u101 Z2742 101),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4034,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1054,(R u101 Z1896 101),Z2778⟩,⟨⟨(R u7 Z343 7),Z4123,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u56 Z1197 56),(R Z2169 u74 74),(R u121 Z3041 121)⟩,⟨Z705,Z1498,Z2367,Z3327⟩,⟨Z906,(R u128 Z1651 128),Z2578,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4054,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1089,(R u101 Z1936 101),(R u56 Z2815 56)⟩,⟨⟨(R u65 Z430 65),Z4147,(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1233 u120 120),Z2219,(R u121 Z3138 121)⟩,⟨(R u71 Z745 71),Z1559,Z2409,Z3424⟩,⟨(R Z940 u3 3),Z1754,Z2625,Z3930⟩⟩,⟨⟨⟨Z187,Z4073,Z187,Z187⟩,Z1129,(R u56 Z2023 56),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184)⟩,⟨Z541,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2262,(R u128 Z3198 128)⟩,⟨Z801,Z1582,(R u128 Z2467 128),Z3547⟩,⟨Z971,Z1817,(R (R Z2699 u120 120) u124 124),(R Z3955 u12 12)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z4105 u42 42),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u71 Z1169 71),(R u121 Z2093 121),(R u121 Z2938 121)⟩,⟨(R u14 Z609 14),Z1428,(R u101 Z2317 101),(R u128 Z3293 128)⟩,⟨Z859,Z1605,(R u121 Z2523 121),Z3670⟩,⟨Z1012,Z1866,Z2753,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4039,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1062,(R u101 (R Z1904 u69 69) 101),Z2796⟩,⟨⟨(R u71 Z362 71),Z4131,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u56 Z1201 56),Z2181,(R u57 Z3110 57)⟩,⟨(R u7 Z714 7),Z1535,(R Z2379 u78 78),Z3353⟩,⟨(R Z914 u90 90),(R u101 (R u65 Z1698 65) 101),Z2589,Z3902⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u12 12),Z4058,(R (R (R Z162 u2 2) u3 3) u12 12),(R (R (R Z162 u2 2) u3 3) u12 12)⟩,Z1106,(R u101 Z1940 101),Z2845⟩,⟨⟨Z512,Z4153,Z512,Z512⟩,(R u57 (R u26 Z1244 26) 57),Z2223,(R u121 Z3149 121)⟩,⟨(R u71 Z751 71),Z1564,Z2420,Z3445⟩,⟨Z947,Z1758,Z2641,(R Z3941 u12 12)⟩⟩,⟨⟨⟨(R u14 Z261 14),Z4080,(R u14 Z261 14),(R u14 Z261 14)⟩,(R u7 Z1139 7),Z2029,(R u57 Z2926 57)⟩,⟨Z580,Z1379,Z2276,Z3209⟩,⟨(R Z808 u78 78),Z1586,(R u128 Z2480 128),Z3612⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),Z1831,(R u37 Z2712 37),Z3982⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4109,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1175 71),(R u121 Z2106 121),(R u121 Z2942 121)⟩,⟨Z641,(R (R Z1444 u90 90) u124 124),Z2329,(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩,⟨(R u26 Z869 26),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2537,Z3754⟩,⟨Z1019,Z1870,Z2758,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4043,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1072 u69 69),(R u37 Z1908 37),(R Z2802 u120 120)⟩,⟨⟨(R u71 Z367 71),(R Z4135 u42 42),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1210,(R (R Z2191 u59 59) u171 171),(R u57 Z3117 57)⟩,⟨(R u7 Z723 7),(R (R Z1551 u78 78) u90 90),Z2388,Z3373⟩,⟨Z919,Z1724,Z2593,Z3914⟩⟩,⟨⟨⟨Z179,Z4064,Z179,Z179⟩,Z1118,(R u37 (R u7 Z1971 7) 37),(R Z2856 u120 120)⟩,⟨⟨Z522,Z4161,Z522,Z522⟩,(R u121 Z1276 121),(R u60 Z2240 60),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u14 Z762 14),Z1569,Z2434,Z3491⟩,⟨Z954,Z1765,Z2645,(R Z3947 u12 12)⟩⟩,⟨⟨⟨Z289,Z4088,Z289,Z289⟩,(R u7 Z1146 7),Z2048,(R u121 Z2930 121)⟩,⟨(R Z593 u74 74),Z1388,(R u37 Z2290 37),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z821 1),Z1591,(R u57 Z2490 57),Z3641⟩,⟨Z999,(R (R Z1842 u52 52) u164 164),(R u101 Z2729 101),Z3987⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4115 u42 42),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u56 Z1186 56),Z2145,(R u121 Z2977 121)⟩,⟨(R (R Z649 u69 69) u78 78),(R (R Z1470 u30 30) u157 157),Z2343,Z3317⟩,⟨(R u26 Z879 26),(R u128 Z1639 128),Z2551,Z3811⟩,⟨Z1023,(R u37 Z1879 37),(R u56 Z2765 56),Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4012,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1050,(R u101 Z1891 101),Z2770⟩,⟨⟨(R u7 Z340 7),Z4120,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1194,(R Z2166 u74 74),(R u121 Z3038 121)⟩,⟨(R u14 (R u10 Z665 10) 14),Z1495,Z2358,Z3323⟩,⟨Z897,(R u128 Z1647 128),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3825⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4050,(R Z87 u74 74),(R Z87 u74 74)⟩,Z1077,(R u101 Z1932 101),(R u56 Z2810 56)⟩,⟨⟨(R u65 Z424 65),Z4142,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1225,Z2205,(R u121 Z3132 121)⟩,⟨(R u71 Z739 71),Z1556,Z2401,Z3386⟩,⟨Z932,Z1751,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3924⟩⟩,⟨⟨⟨Z184,(R Z4070 u42 42),Z184,Z184⟩,Z1126,(R u101 (R u71 Z1999 71) 101),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184)⟩,⟨Z531,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2256,(R u128 Z3187 128)⟩,⟨Z778,Z1579,(R (R Z2460 u64 64) u176 176),Z3521⟩,⟨Z966,Z1799,Z2689,(R Z3952 u12 12)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4102,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1163 71),Z2064,(R u121 Z2935 121)⟩,⟨(R Z598 u74 74),Z1393,(R u101 Z2311 101),(R u128 Z3246 128)⟩,⟨(R u65 Z851 65),Z1598,(R Z2511 u33 33),Z3665⟩,⟨Z1006,Z1848,(R u101 Z2745 101),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4035,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1056,(R u101 Z1898 101),Z2784⟩,⟨⟨(R u7 Z344 7),Z4128,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u56 Z1198 56),Z2170,(R Z3050 u124 124)⟩,⟨(R u7 Z707 7),Z1499,Z2369,Z3328⟩,⟨Z909,(R u128 Z1652 128),Z2579,Z3871⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4055,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1097 u30 30) u150 150),(R u101 Z1937 101),Z2817⟩,⟨⟨(R u65 Z431 65),Z4148,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1235,Z2220,(R u121 Z3142 121)⟩,⟨(R u71 Z746 71),Z1560,Z2411,Z3425⟩,⟨(R Z943 u3 3),Z1755,Z2630,Z3936⟩⟩,⟨⟨⟨Z189,Z4074,Z189,Z189⟩,(R u7 Z1132 7),(R u56 Z2025 56),(R u57 Z2923 57)⟩,⟨Z545,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2264,(R u128 Z3199 128)⟩,⟨Z802,Z1583,(R u128 Z2471 128),Z3551⟩,⟨Z973,Z1818,Z2700,(R Z3958 u12 12)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4106,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1171 71),(R u121 Z2096 121),(R u121 Z2939 121)⟩,⟨(R (R Z625 u5 5) u9 9),Z1437,(R u101 Z2320 101),(R u128 Z3294 128)⟩,⟨Z864,Z1606,(R u121 Z2525 121),Z3691⟩,⟨Z1015,Z1867,(R u56 Z2754 56),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4040,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1064,Z1905,Z2797⟩,⟨⟨(R u71 Z363 71),(R Z4132 u42 42),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u56 Z1202 56),Z2183,(R u57 Z3111 57)⟩,⟨(R u7 Z716 7),Z1541,Z2382,Z3357⟩,⟨(R Z915 u90 90),(R u101 (R u65 Z1703 65) 101),Z2590,Z3906⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u12 12),Z4059,(R (R (R Z163 u2 2) u3 3) u12 12),(R (R (R Z163 u2 2) u3 3) u12 12)⟩,Z1107,(R u101 Z1941 101),Z2850⟩,⟨⟨(R (R (R Z514 u3 3) u9 9) u12 12),Z4156,(R (R (R Z514 u3 3) u9 9) u12 12),(R (R (R Z514 u3 3) u9 9) u12 12)⟩,(R u57 Z1248 57),Z2228,(R u121 Z3150 121)⟩,⟨Z754,Z1565,Z2424,Z3446⟩,⟨Z948,Z1760,Z2642,(R Z3943 u12 12)⟩⟩,⟨⟨⟨(R u14 Z267 14),Z4083,(R u14 Z267 14),(R u14 Z267 14)⟩,(R u7 Z1141 7),(R u56 Z2030 56),(R u57 Z2927 57)⟩,⟨Z581,Z1381,(R u37 Z2278 37),Z3211⟩,⟨Z811,Z1588,(R u128 Z2481 128),Z3613⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),Z1836,(R u37 Z2714 37),Z3983⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4112,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1177,(R u121 Z2109 121),(R u121 Z2943 121)⟩,⟨Z644,Z1447,Z2332,(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩,⟨(R u26 Z873 26),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2541,Z3756⟩,⟨Z1020,(R u37 Z1873 37),Z2760,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4044,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1073 u69 69),(R u37 Z1909 37),(R Z2803 u120 120)⟩,⟨⟨(R u71 Z368 71),(R Z4138 u42 42),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1213,(R (R Z2193 u59 59) u171 171),(R u57 Z3118 57)⟩,⟨(R u7 Z725 7),(R (R Z1552 u78 78) u90 90),Z2389,Z3375⟩,⟨Z921,(R (R (R Z1734 u2 2) u33 33) u42 42),Z2594,Z3916⟩⟩,⟨⟨⟨Z180,Z4066,Z180,Z180⟩,Z1119,(R u37 (R u7 Z1973 7) 37),(R Z2857 u120 120)⟩,⟨⟨Z523,Z4167,Z523,Z523⟩,(R u121 Z1277 121),Z2250,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z768,Z1571,Z2435,Z3500⟩,⟨Z956,Z1773,Z2646,(R Z3948 u12 12)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),Z4090,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,(R u7 Z1148 7),Z2052,(R u121 Z2931 121)⟩,⟨(R Z594 u74 74),Z1389,(R u37 Z2291 37),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z840 65),Z1592,(R u57 Z2493 57),Z3644⟩,⟨Z1000,(R (R Z1843 u52 52) u164 164),(R u101 Z2732 101),Z3988⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4116,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1187,Z2148,(R u121 Z2978 121)⟩,⟨(R u14 (R u10 Z653 10) 14),(R (R Z1471 u30 30) u157 157),(R u14 Z2344 14),Z3319⟩,⟨(R u26 Z882 26),(R u128 Z1641 128),Z2560,Z3813⟩,⟨Z1025,(R u37 Z1880 37),(R u56 Z2766 56),(R Z4008 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4015,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1051,(R u101 Z1892 101),Z2771⟩,⟨⟨(R u7 Z341 7),Z4121,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u56 Z1195 56),(R Z2167 u74 74),(R u121 Z3039 121)⟩,⟨(R u14 (R u10 Z670 10) 14),Z1496,Z2361,Z3324⟩,⟨Z902,Z1649,Z2568,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4052,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1083,(R u101 Z1933 101),(R u56 Z2811 56)⟩,⟨⟨(R u65 Z427 65),Z4145,(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1231 u120 120),Z2217,(R u121 Z3136 121)⟩,⟨(R u71 Z740 71),Z1557,Z2404,Z3390⟩,⟨Z935,Z1752,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3926⟩⟩,⟨⟨⟨Z185,Z4071,Z185,Z185⟩,Z1127,(R u101 (R u71 Z2000 71) 101),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184)⟩,⟨Z535,Z1341,Z2258,(R u128 Z3188 128)⟩,⟨Z790,Z1580,(R (R Z2461 u64 64) u176 176),Z3524⟩,⟨Z969,Z1813,(R (R Z2694 u120 120) u124 124),(R Z3953 u12 12)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4103,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1165 71),(R u57 Z2076 57),(R u121 Z2936 121)⟩,⟨Z599,Z1425,(R u101 Z2313 101),(R u128 Z3247 128)⟩,⟨(R u65 Z854 65),Z1603,(R u121 Z2516 121),Z3666⟩,⟨Z1008,Z1860,(R u101 Z2746 101),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4037,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1058,(R u101 Z1899 101),Z2786⟩,⟨⟨(R Z360 u136 136),Z4129,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1199,Z2171,Z3105⟩,⟨(R u7 Z710 7),Z1528,Z2372,Z3351⟩,⟨(R Z911 u90 90),Z1653,Z2586,(R Z3896 u12 12)⟩⟩,⟨⟨⟨Z141,(R Z4056 u42 42),Z141,Z141⟩,(R (R Z1098 u30 30) u150 150),(R u101 Z1938 101),Z2832⟩,⟨⟨(R Z436 u74 74),Z4151,(R Z436 u74 74),(R Z436 u74 74)⟩,(R u57 (R u26 Z1239 26) 57),Z2221,(R u121 Z3143 121)⟩,⟨(R u71 Z748 71),Z1562,Z2414,Z3427⟩,⟨Z944,Z1756,Z2633,Z3938⟩⟩,⟨⟨⟨Z190,Z4077,Z190,Z190⟩,(R u7 Z1135 7),(R u56 Z2027 56),(R u57 Z2924 57)⟩,⟨Z577,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2267,(R u128 Z3200 128)⟩,⟨Z803,Z1584,(R u128 Z2475 128),Z3609⟩,⟨Z982,Z1819,(R u37 Z2703 37),(R Z3959 u12 12)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4107,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1172 71),(R u121 Z2100 121),(R u121 Z2940 121)⟩,⟨Z637,(R (R Z1442 u90 90) u124 124),(R u101 Z2322 101),(R u128 Z3300 128)⟩,⟨(R u26 Z866 26),Z1614,(R u121 Z2529 121),Z3696⟩,⟨Z1017,Z1868,(R u56 Z2755 56),Z4000⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4041 u42 42),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1067,(R u37 Z1906 37),Z2798⟩,⟨⟨(R u71 Z365 71),(R Z4133 u42 42),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1203,Z2185,(R u57 Z3112 57)⟩,⟨(R u7 Z720 7),(R (R Z1547 u78 78) u90 90),Z2383,Z3359⟩,⟨(R Z916 u90 90),(R u101 (R u65 Z1704 65) 101),Z2591,Z3908⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u12 12),Z4060,(R (R (R Z165 u2 2) u3 3) u12 12),(R (R (R Z165 u2 2) u3 3) u12 12)⟩,Z1109,Z1958,(R Z2853 u120 120)⟩,⟨⟨(R (R (R Z515 u3 3) u9 9) u12 12),Z4157,(R (R (R Z515 u3 3) u9 9) u12 12),(R (R (R Z515 u3 3) u9 9) u12 12)⟩,(R u57 Z1253 57),(R u60 Z2229 60),Z3155⟩,⟨Z758,Z1566,Z2430,Z3488⟩,⟨Z950,Z1761,Z2643,(R Z3944 u12 12)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4084,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,(R u7 Z1143 7),(R u56 Z2031 56),(R u57 Z2928 57)⟩,⟨Z590,Z1384,(R u37 Z2281 37),Z3231⟩,⟨(R u1 Z814 1),Z1589,Z2483,Z3632⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),(R (R Z1839 u52 52) u164 164),(R u37 Z2716 37),Z3984⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4113,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1182,Z2112,(R u121 Z2944 121)⟩,⟨(R (R Z646 u69 69) u78 78),(R (R Z1468 u30 30) u157 157),(R u14 Z2333 14),(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩,⟨(R u26 Z875 26),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2547,Z3757⟩,⟨Z1021,(R u37 Z1875 37),Z2762,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4045,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1074 u69 69),(R u37 Z1910 37),Z2806⟩,⟨⟨(R u71 Z369 71),(R Z4139 u42 42),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1219,(R (R Z2194 u59 59) u171 171),(R u57 Z3123 57)⟩,⟨(R Z728 u143 143),Z1553,Z2392,Z3382⟩,⟨Z922,(R (R (R Z1737 u2 2) u33 33) u42 42),Z2613,Z3919⟩⟩,⟨⟨⟨Z181,Z4067,Z181,Z181⟩,Z1123,(R u37 (R u7 Z1974 7) 37),(R u56 Z2863 56)⟩,⟨Z525,(R u121 Z1279 121),Z2251,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u14 Z772 14),Z1572,(R (R Z2456 u64 64) u176 176),Z3501⟩,⟨Z958,(R (R Z1787 u3 3) u33 33),Z2676,(R Z3949 u12 12)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u78 78),Z4092,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,(R u7 Z1149 7),Z2055,(R u121 Z2932 121)⟩,⟨(R Z595 u74 74),Z1390,(R u101 Z2304 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z843 65),Z1594,(R u57 Z2497 57),Z3645⟩,⟨Z1002,(R (R Z1844 u52 52) u164 164),(R u101 Z2736 101),Z3989⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4117,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u56 Z1189 56),Z2154,(R u121 Z2980 121)⟩,⟨(R u14 Z656 14),(R (R Z1472 u30 30) u157 157),(R u14 Z2345 14),Z3320⟩,⟨(R Z887 u2 2),(R u128 Z1642 128),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3820⟩,⟨Z1028,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u56 Z2767 56),Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4016,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1053,(R u101 Z1895 101),Z2773⟩,⟨⟨(R u7 Z342 7),Z4122,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1196,(R Z2168 u74 74),(R u121 Z3040 121)⟩,⟨(R (R (R u14 Z676 14) u30 30) u142 142),Z1497,Z2366,Z3325⟩,⟨Z903,(R u128 Z1650 128),Z2573,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4053,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1088,(R u101 Z1934 101),(R u56 Z2813 56)⟩,⟨⟨(R u65 Z428 65),Z4146,(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1232 u120 120),Z2218,(R u121 Z3137 121)⟩,⟨(R u71 Z742 71),Z1558,Z2408,Z3422⟩,⟨(R Z938 u3 3),Z1753,Z2621,Z3928⟩⟩,⟨⟨⟨Z186,Z4072,Z186,Z186⟩,Z1128,Z2011,(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184)⟩,⟨Z538,Z1358,Z2260,(R u128 Z3195 128)⟩,⟨Z791,Z1581,(R u128 Z2464 128),Z3545⟩,⟨Z970,Z1814,(R (R Z2698 u120 120) u124 124),(R Z3954 u12 12)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4104,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1167 71),(R (R (R Z2086 u9 9) u33 33) u42 42),(R u121 Z2937 121)⟩,⟨(R u14 Z602 14),Z1426,(R u101 Z2316 101),Z3263⟩,⟨(R u65 Z856 65),Z1604,(R u121 Z2519 121),Z3668⟩,⟨Z1009,Z1865,Z2748,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4038,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1060,(R u101 Z1901 101),Z2788⟩,⟨⟨(R u71 Z361 71),Z4130,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u56 Z1200 56),Z2177,(R u57 Z3106 57)⟩,⟨(R u7 Z713 7),Z1530,(R Z2377 u78 78),Z3352⟩,⟨(R Z912 u90 90),(R u101 (R u65 Z1692 65) 101),Z2588,Z3900⟩⟩,⟨⟨⟨Z160,Z4057,Z160,Z160⟩,(R (R Z1102 u30 30) u150 150),(R u101 Z1939 101),Z2843⟩,⟨⟨Z493,Z4152,Z493,Z493⟩,(R u57 (R u26 Z1242 26) 57),Z2222,(R u121 Z3144 121)⟩,⟨(R u71 Z749 71),Z1563,Z2415,Z3443⟩,⟨Z945,Z1757,Z2639,(R Z3940 u12 12)⟩⟩,⟨⟨⟨Z247,Z4078,Z247,Z247⟩,(R u7 Z1137 7),(R u56 Z2028 56),(R u57 Z2925 57)⟩,⟨Z579,Z1374,(R Z2270 u124 124),Z3204⟩,⟨(R Z806 u78 78),Z1585,(R u128 Z2478 128),Z3610⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),Z1825,(R u37 Z2710 37),Z3980⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4108,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1174 71),(R u121 Z2102 121),(R u121 Z2941 121)⟩,⟨Z638,(R (R Z1443 u90 90) u124 124),Z2325,(R u128 Z3306 128)⟩,⟨Z868,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u121 Z2532 121),Z3703⟩,⟨Z1018,Z1869,(R u56 Z2757 56),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4042,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1070 u69 69),(R u37 Z1907 37),Z2799⟩,⟨⟨(R u71 Z366 71),(R Z4134 u42 42),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1209,Z2188,(R u57 Z3116 57)⟩,⟨(R u7 Z722 7),(R Z1548 u90 90),Z2385,Z3372⟩,⟨Z917,Z1712,Z2592,Z3910⟩⟩,⟨⟨⟨Z178,Z4063,Z178,Z178⟩,Z1112,(R u37 (R u7 Z1962 7) 37),(R Z2855 u120 120)⟩,⟨⟨Z520,Z4160,Z520,Z520⟩,(R u121 Z1274 121),(R u60 Z2231 60),Z3158⟩,⟨(R u14 Z761 14),Z1568,Z2432,Z3489⟩,⟨Z952,Z1763,Z2644,(R Z3945 u12 12)⟩⟩,⟨⟨⟨Z285,(R Z4086 u42 42),Z285,Z285⟩,(R u7 Z1145 7),Z2033,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z592,Z1387,(R u37 Z2285 37),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z817 1),Z1590,Z2488,Z3635⟩,⟨Z997,(R (R Z1841 u52 52) u164 164),(R Z2722 u181 181),Z3986⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4114 u42 42),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1184,Z2144,(R u121 Z2945 121)⟩,⟨(R (R Z647 u69 69) u78 78),(R (R Z1469 u30 30) u157 157),(R u14 Z2339 14),(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩,⟨Z877,(R u128 Z1636 128),Z2548,Z3774⟩,⟨Z1022,(R u37 Z1876 37),(R u56 Z2764 56),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4048,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1075 u69 69),(R u37 Z1911 37),(R u56 Z2807 56)⟩,⟨⟨(R u71 Z370 71),Z4140,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1220,(R (R Z2195 u59 59) u171 171),(R u57 Z3124 57)⟩,⟨(R u71 Z733 71),Z1554,Z2394,Z3384⟩,⟨Z924,Z1749,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3920⟩⟩,⟨⟨⟨Z182,Z4068,Z182,Z182⟩,Z1124,(R u101 (R u71 Z1988 71) 101),(R u56 Z2869 56)⟩,⟨Z526,(R u121 Z1280 121),Z2253,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u14 Z773 14),Z1574,(R (R Z2458 u64 64) u176 176),Z3505⟩,⟨Z961,(R (R Z1788 u3 3) u33 33),Z2677,(R Z3950 u12 12)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z4094,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u71 Z1158 71),(R Z2058 u120 120),(R u121 Z2933 121)⟩,⟨(R Z596 u74 74),Z1391,(R u101 Z2307 101),(R u128 Z3239 128)⟩,⟨(R u65 Z845 65),Z1595,(R u57 Z2499 57),Z3651⟩,⟨Z1004,Z1845,(R u101 Z2740 101),(R Z3990 u42 42)⟩⟩,⟨⟨⟨Z334,Z4118,Z334,Z334⟩,(R u56 Z1191 56),Z2164,(R u121 Z3036 121)⟩,⟨(R u14 (R u10 Z659 10) 14),Z1487,(R u14 Z2349 14),Z3321⟩,⟨Z891,Z1644,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3821⟩,⟨(R Z1046 u5 5),(R u101 Z1889 101),(R u56 Z2768 56),Z4010⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472822 ok2472822)
