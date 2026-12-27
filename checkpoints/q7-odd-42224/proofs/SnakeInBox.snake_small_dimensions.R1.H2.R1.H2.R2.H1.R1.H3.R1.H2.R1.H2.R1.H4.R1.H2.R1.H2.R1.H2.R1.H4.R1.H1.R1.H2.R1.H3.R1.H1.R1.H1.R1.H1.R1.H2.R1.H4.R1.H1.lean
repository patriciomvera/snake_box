import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s1859764 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 11363464594523139899412) (lf 131407143526567) (lf 13087473688)) (node (lf 1220629) (lf 1564735) (lf 130857723101360) (lf 105565330604086)) (node (lf 18144022470681) (lf 1044953874766004360) (lf 3383707) (lf 15436873830)) (node (lf 58827831877675) (lf 16711885013) (lf 3539285) (lf 58827831877675))) (node (node (lf 10000343173) (lf 12282306713) (lf 16712016101) (lf 13087506460)) (node (lf 47832447000599) (lf 140200686117023) (lf 135255098540210) (lf 125356808634426)) (node (lf 87650737709102135901454371) (lf 909391) (lf 3277083) (lf 87650737709102135901454371)) (node (lf 7449485359) (lf 1794205) (lf 3539301) (lf 7449485359))) (node (node (lf 22541666230281) (lf 1531963) (lf 16040943787) (lf 116559507521576)) (node (lf 10330573015638421454868) (lf 106115691421873) (lf 16577781943) (lf 14362894422)) (node (lf 125906229469349) (lf 8043744303020015894674) (lf 3473717) (lf 125906229469349)) (node (lf 35737416572945) (lf 140202699612375) (lf 3383707) (lf 35737416572945))) (node (node (lf 1695889) (lf 35738221977645) (lf 15906676941) (lf 126455380754476)) (node (lf 10478020867438799962132) (lf 13758931077) (lf 115457101795695841518534718) (lf 15436734566)) (node (lf 8486285992611741450374) (lf 122610110881991) (lf 3408193) (lf 8486285992611741450374)) (node (lf 3959873587) (lf 15772475619) (lf 14362402902) (lf 3959873587)))) (node (node (node (lf 1597573) (lf 1499191) (lf 9076843046387410583718) (lf 117657945423896)) (node (lf 29139004497941) (lf 35738356211743) (lf 974947) (lf 116560447045686)) (node (lf 35736342732817) (lf 1794255) (lf 3211535) (lf 139653278580836)) (node (lf 837765199746654370) (lf 136904298930329) (lf 3539287) (lf 837765199746654370))) (node (node (lf 13221798021) (lf 16711688373) (lf 136904835899561) (lf 117658213859356)) (node (lf 84023517546408279781031942) (lf 140200551833775) (lf 8523800631) (lf 13087801408)) (node (lf 1351717) (lf 1958095) (lf 3522845) (lf 1351717)) (node (lf 12819243183) (lf 1745101) (lf 3285391) (lf 12819243183))) (node (node (lf 11342520453) (lf 94905178115550791936065562) (lf 59930162339885) (lf 16644374568)) (node (lf 7969714099905612644488) (lf 680003) (lf 16712016089) (lf 15436636262)) (node (lf 8412490009117514285188) (lf 12544182333624451366932) (lf 3408183) (lf 8412490009117514285188)) (node (lf 11879686313) (lf 15101321433) (lf 11275395112) (lf 11879686313))) (node (node (lf 927837191354318982) (lf 12953559227) (lf 13503516619794991923246) (lf 102266661453876)) (node (lf 2080595991) (lf 1630279) (lf 140203706269886) (lf 17047347326)) (node (lf 10920688686960707141640) (lf 9076770979996205891734) (lf 3178821) (lf 10920688686960707141640)) (node (lf 12282405043) (lf 13134568226422340206628) (lf 15436144742) (lf 12282405043)))) (node (node (node (lf 1597587) (lf 11437512780695877238806) (lf 15638257893) (lf 139648178307096)) (node (lf 46731190509573) (lf 34638576148527) (lf 811091) (lf 16644489270)) (node (lf 123705863954585) (lf 14027432133) (lf 3326223) (lf 123705863954585)) (node (lf 90673421238059478307602444) (lf 1827035) (lf 3211615) (lf 90673421238059478307602444))) (node (node (lf 581639) (lf 12953395353) (lf 1908905) (lf 139648446742556)) (node (lf 6715326495144419672198) (lf 1581121) (lf 17114800375) (lf 117660629778496)) (node (lf 55528357437477) (lf 1712273) (lf 3408169) (lf 55528357437477)) (node (lf 16040452267) (lf 1826911) (lf 3359091) (lf 16040452267))) (node (node (lf 24740957921293) (lf 855786745484361882) (lf 15906726061) (lf 102266124582956)) (node (lf 50031738724379) (lf 1728707) (lf 8523833403) (lf 17047249022)) (node (lf 30239724216359) (lf 972894631594852500) (lf 3359035) (lf 30239724216359)) (node (lf 11879653521) (lf 6913040483) (lf 12214919222) (lf 11879653521))) (node (node (lf 10805715081) (lf 12685107357) (lf 16040943791) (lf 13893009460)) (node (lf 12819112095) (lf 14027382981) (lf 3252619) (lf 126458065109076)) (node (lf 11879653543) (lf 48934106603545) (lf 3195211) (lf 11879653543)) (node (lf 12282388627) (lf 1062977070778040484) (lf 17046757502) (lf 12282388627)))) (node (node (node (lf 2483101701) (lf 12282405017) (lf 15638257833) (lf 100066027552796)) (node (lf 1237015) (lf 96114251522628260181950494) (lf 2023635) (lf 13893058618)) (node (lf 123705863905425) (lf 1941709) (lf 3408153) (lf 123705863905425)) (node (lf 8707709976289488486540) (lf 14698569883) (lf 3375461) (lf 8707709976289488486540))) (node (node (lf 1630343) (lf 864791196094234776) (lf 8255299691) (lf 105564391079976)) (node (lf 18143619768341) (lf 70922862583841) (lf 17114783975) (lf 16644571200)) (node (lf 29140078338053) (lf 6107603027) (lf 3440941) (lf 29140078338053)) (node (lf 1450033) (lf 140202833862875) (lf 3187075) (lf 1450033))) (node (node (lf 918820095555379332) (lf 35738222026781) (lf 15906676941) (lf 116559775957036)) (node (lf 120409073885339) (lf 46734412128261) (lf 70927023726655) (lf 14362992726)) (node (lf 100617059377319) (lf 47834326425623) (lf 3244351) (lf 100617059377319)) (node (lf 3691421747) (lf 6913024035) (lf 1105999) (lf 3691421747))) (node (node (lf 1812127763) (lf 12685058221) (lf 140203773485231) (lf 126455917625396)) (node (lf 12819095703) (lf 972891882010476680) (lf 3457285) (lf 126458199326806)) (node (lf 11879653513) (lf 123709622509721) (lf 3375445) (lf 11879653513)) (node (lf 11363464594523139899412) (lf 108203214782563847118798918) (lf 98966247473176) (lf 11363464594523139899412))))) (node (node (node (node (lf 1106053) (lf 1387141674136010772) (lf 9076870068535266394310) (lf 10201194520)) (node (lf 46730922074131) (lf 35738356244535) (lf 130857454665904) (lf 13087719478)) (node (lf 35736342749213) (lf 12175328519692063703106) (lf 3178761) (lf 2031840)) (node (lf 102816082665643) (lf 14564368537) (lf 3359063) (lf 102816082665643))) (node (node (lf 11074084997) (lf 16711606441) (lf 1908965) (lf 10469629980)) (node (lf 47832446984211) (lf 105015911309487) (lf 2023543) (lf 126456320278586)) (node (lf 11476967587) (lf 1712335) (lf 3391773) (lf 11476967587)) (node (lf 4228243499) (lf 1843413) (lf 3359079) (lf 4228243499))) (node (node (lf 9739988966106397196292) (lf 34638576050203) (lf 15772442795) (lf 117659019165736)) (node (lf 10330573011789929414664) (lf 869299194305052832) (lf 16577650871) (lf 1835075)) (node (lf 125906229502117) (lf 1744981) (lf 3506485) (lf 125906229502117)) (node (lf 11879702701) (lf 140202699579551) (lf 3408255) (lf 11879702701))) (node (node (lf 1433759) (lf 35738221977629) (lf 15906676909) (lf 16644407340)) (node (lf 10478020865789331144716) (lf 15369674949) (lf 140204243271902) (lf 2031695)) (node (lf 1384489) (lf 9076798002144061571270) (lf 3440961) (lf 1384489)) (node (lf 3691405347) (lf 15504007331) (lf 1835015) (lf 3691405347)))) (node (node (node (lf 1204359) (lf 11437260579116744491030) (lf 9076870068535266164902) (lf 15033630744)) (node (lf 46731190542357) (lf 69823350956087) (lf 974931) (lf 117659958689846)) (node (lf 35736342700049) (lf 1925327) (lf 3244303) (lf 16644882534)) (node (lf 1053937981860438178) (lf 16711884953) (lf 3227993) (lf 1053937981860438178))) (node (node (lf 73735) (lf 12148088985) (lf 15638241449) (lf 15033663516)) (node (lf 118209782161559) (lf 140200551833759) (lf 7986798679) (lf 12885549120)) (node (lf 29139809902627) (lf 15101206733) (lf 3244321) (lf 29139809902627)) (node (lf 16040468655) (lf 1745053) (lf 3309935) (lf 16040468655))) (node (node (lf 10268844169) (lf 105016045559979) (lf 1639370194860736556) (lf 139649252048936)) (node (lf 1269787) (lf 811075) (lf 136905708339416) (lf 2031683)) (node (lf 1368103) (lf 1531270608053633044) (lf 3424567) (lf 1368103)) (node (lf 12953460909) (lf 15101321425) (lf 11543085063) (lf 12953460909))) (node (node (lf 1187857) (lf 12685107381) (lf 13503584176538449985582) (lf 105565196386356)) (node (lf 4228112407) (lf 12027664488512300269574) (lf 3187075) (lf 117661971955796)) (node (lf 10920940892388331929636) (lf 9076798002144061472918) (lf 3227975) (lf 10920940892388331929636)) (node (lf 12550840499) (lf 13134550210374361710628) (lf 2031623) (lf 12550840499)))) (node (node (node (lf 1597603) (lf 11437512784544503480342) (lf 136904835916005) (lf 92369446043676)) (node (lf 46732801187861) (lf 69823216705591) (lf 679987) (lf 139650191573046)) (node (lf 123708011454623) (lf 1712333) (lf 3227927) (lf 123708011454623)) (node (lf 103915728511147) (lf 1794203) (lf 3318163) (lf 103915728511147))) (node (node (lf 1122439) (lf 16711688361) (lf 16712016041) (lf 94569274638376)) (node (lf 7895918115861830975622) (lf 35738356260897) (lf 16712130791) (lf 15033958464)) (node (lf 29139809902597) (lf 15101206673) (lf 3457321) (lf 29139809902597)) (node (lf 12819226791) (lf 69825364451415) (lf 3424627) (lf 12819226791))) (node (node (lf 24740957888517) (lf 1548349) (lf 15906726117) (lf 105564659515436)) (node (lf 10404368998033204142098) (lf 1859779) (lf 1941693) (lf 14227767375)) (node (lf 56628003282983) (lf 1761367) (lf 3391803) (lf 56628003282983)) (node (lf 12953460881) (lf 7181475939) (lf 12483354682) (lf 12953460881))) (node (node (lf 11879456905) (lf 12953559221) (lf 17114718439) (lf 116560312827956)) (node (lf 14966595743) (lf 14564335815) (lf 3326211) (lf 16644735060)) (node (lf 15637749927) (lf 189121973370904) (lf 3244363) (lf 15637749927)) (node (lf 12550824099) (lf 1044961022799544484) (lf 85772107743256) (lf 12550824099)))) (node (node (node (lf 4630585349) (lf 16711606453) (lf 16712016103) (lf 102265050841116)) (node (lf 47830433718291) (lf 140200686117051) (lf 2023603) (lf 116560715481146)) (node (lf 123708011454617) (lf 1679501) (lf 3424537) (lf 123708011454617)) (node (lf 3288719403) (lf 15101288661) (lf 3391845) (lf 3288719403))) (node (node (lf 1122313) (lf 1116998272919437480) (lf 16040960235) (lf 13087604776)) (node (lf 18143619768329) (lf 11806208975238779502624) (lf 17114783959) (lf 139650862661696)) (node (lf 55528894341157) (lf 5704933395) (lf 3375413) (lf 55528894341157)) (node (lf 35737416605737) (lf 140202833862871) (lf 3219847) (lf 35737416605737))) (node (node (lf 9961593105864873607174) (lf 33539064504365) (lf 15906676909) (lf 117659287601196)) (node (lf 1286173) (lf 55531042021381) (lf 70927023595583) (lf 1835087)) (node (lf 127005875314855) (lf 103367511432038939215151174) (lf 3277119) (lf 127005875314855)) (node (lf 3959857203) (lf 15504023779) (lf 1695879) (lf 3959857203))) (node (node (lf 10403111059) (lf 12685058205) (lf 9372022478413690945710) (lf 16644472884)) (node (lf 14966579351) (lf 1044949476048404616) (lf 3482023) (lf 16644751446)) (node (lf 1400875) (lf 16711885015) (lf 3391829) (lf 1400875)) (node (lf 1387141674136125476) (lf 108203214782563847118798886) (lf 100065759117336) (lf 1387141674136125476))))) (node (node (node (node (lf 1204357) (lf 12685058213) (lf 9076870068535266394278) (lf 13892780056)) (node (lf 46731190509587) (lf 69823350956091) (lf 129757943038128) (lf 12214460470)) (node (lf 35736342749209) (lf 1695949) (lf 3227913) (lf 17047486590)) (node (lf 102815948431523) (lf 16711950553) (lf 3408215) (lf 102815948431523))) (node (node (lf 13221568645) (lf 16711606425) (lf 15638241449) (lf 13892812828)) (node (lf 47832447049751) (lf 105015911309471) (lf 8523800679) (lf 16644522042)) (node (lf 11476983971) (lf 1695943) (lf 3440925) (lf 11476983971)) (node (lf 4228243495) (lf 1843405) (lf 3457383) (lf 4228243495))) (node (node (lf 9740061023700435124228) (lf 94905178124558541550665770) (lf 1071986469458690218) (lf 15033761832)) (node (lf 10330573015638421454856) (lf 565315) (lf 16712130793) (lf 1835203)) (node (lf 125906229436549) (lf 48933972369477) (lf 3522869) (lf 125906229436549)) (node (lf 11879702697) (lf 8265145767599913156766) (lf 10201653272) (lf 11879702697))) (node (node (lf 1695903) (lf 35738221912093) (lf 1957999) (lf 139649520484396)) (node (lf 10478020867438799912972) (lf 15369543813) (lf 140204243271870) (lf 2031823)) (node (lf 22542605918217) (lf 8191327264458147414166) (lf 3522881) (lf 22542605918217)) (node (lf 3691405331) (lf 15772442787) (lf 1835143) (lf 3691405331)))) (node (node (node (lf 1335431) (lf 11437512784544503578662) (lf 1908841) (lf 126454038577176)) (node (lf 46730922074117) (lf 69823350956079) (lf 974899) (lf 15033876534)) (node (lf 10625612834976808763408) (lf 1925339) (lf 3260687) (lf 139653412798566)) (node (lf 1417261) (lf 9150593986187843240088) (lf 3342681) (lf 1417261))) (node (node (lf 188423) (lf 16711590057) (lf 2040041) (lf 126454307012636)) (node (lf 118209782145171) (lf 7084410014100092207262) (lf 7986798647) (lf 13893107776)) (node (lf 29140078370853) (lf 1843409) (lf 3359011) (lf 29140078370853)) (node (lf 11745452199) (lf 1679517) (lf 3342703) (lf 11745452199))) (node (node (lf 11342651529) (lf 855787295844221098) (lf 15906726117) (lf 98967589650476)) (node (lf 32437673631771) (lf 1614019) (lf 8523833451) (lf 2031811)) (node (lf 30239321546787) (lf 1531272257522401300) (lf 3473719) (lf 30239321546787)) (node (lf 11879686289) (lf 15101272273) (lf 11543830572) (lf 11879686289))) (node (node (lf 2214731785) (lf 103916399599773) (lf 16040943847) (lf 13087703092)) (node (lf 6375596055) (lf 15503909063) (lf 3195139) (lf 15034122324)) (node (lf 10920940888539839889416) (lf 9076798001593970114710) (lf 3342663) (lf 10920940888539839889416)) (node (lf 12550856883) (lf 13134568224772871192612) (lf 2031751) (lf 12550856883)))) (node (node (node (lf 873787397950718084) (lf 9076653868811560468630) (lf 16712016103) (lf 94568469331996)) (node (lf 99516339626131) (lf 69823216705583) (lf 13651140118577370775602) (lf 105565599039546)) (node (lf 123705863938193) (lf 15906513101) (lf 3277079) (lf 123705863938193)) (node (lf 103915460059301) (lf 14967070931) (lf 3342687) (lf 103915460059301))) (node (node (lf 1237127) (lf 16711688345) (lf 1925227) (lf 100066832859176)) (node (lf 7896026205551422750854) (lf 70922862583869) (lf 16712130775) (lf 125357211287616)) (node (lf 55528894308389) (lf 1728595) (lf 3522857) (lf 55528894308389)) (node (lf 16040452263) (lf 12913148743045081579550) (lf 3252619) (lf 16040452263))) (node (node (lf 42334217805837) (lf 35738222026805) (lf 15906726061) (lf 13087637548)) (node (lf 102815008792731) (lf 1613893) (lf 1933500) (lf 14228774996)) (node (lf 56628540153895) (lf 52232775720983) (lf 3440955) (lf 56628540153895)) (node (lf 7084346957107568115856) (lf 6778806307) (lf 12886007872) (lf 7084346957107568115856))) (node (node (lf 14026940553) (lf 12953559213) (lf 17114718383) (lf 117659824472116)) (node (lf 10671579287) (lf 14564335813) (lf 3350935) (lf 139652204838996)) (node (lf 11879653541) (lf 15101272279) (lf 3293515) (lf 11879653541)) (node (lf 12550824083) (lf 1062977070777794724) (lf 92369177608216) (lf 12550824083)))) (node (node (node (lf 4630814725) (lf 12953510041) (lf 136904835915945) (lf 105563585773596)) (node (lf 30238650343447) (lf 140200686117047) (lf 1859795) (lf 117660227125306)) (node (lf 123708011454609) (lf 647239) (lf 3490073) (lf 123708011454609)) (node (lf 3288719399) (lf 1843419) (lf 3424613) (lf 3288719399))) (node (node (lf 22541129293829) (lf 1116998272919437464) (lf 15906726059) (lf 11274936360)) (node (lf 18143619751945) (lf 11806492703664705601568) (lf 17114783927) (lf 1597519)) (node (lf 125906229436579) (lf 14698602707) (lf 3391797) (lf 125906229436579)) (node (lf 26941055115281) (lf 123710025162911) (lf 3416479) (lf 26941055115281))) (node (node (lf 1302673) (lf 33539064504349) (lf 1941709) (lf 15033794604)) (node (lf 18143888236565) (lf 11953940561512599404548) (lf 69827243663423) (lf 15301640271)) (node (lf 127005875298467) (lf 103367511432038939215151126) (lf 3350935) (lf 127005875298467)) (node (lf 3557187619) (lf 15772459235) (lf 14228185172) (lf 3557187619))) (node (node (lf 14161240211) (lf 12684992669) (lf 130857723298000) (lf 139650057355316)) (node (lf 14966841503) (lf 1044953874094915720) (lf 3514795) (lf 139652339056726)) (node (lf 32438747504683) (lf 136903762043033) (lf 3424597) (lf 32438747504683)) (node (lf 1387141674136125460) (lf 108203214755541699262988326) (lf 102264782405656) (lf 1387141674136125460))))) (node (node (node (node (lf 1335429) (lf 846776247694688404) (lf 8781695141208057757862) (lf 116558433779736)) (node (lf 15944596496389) (lf 35738356211759) (lf 1007735) (lf 13893025846)) (node (lf 35736342732825) (lf 1925325) (lf 3162383) (lf 16644866148)) (node (lf 129205167038635) (lf 15101272217) (lf 3473751) (lf 129205167038635))) (node (node (lf 13221666949) (lf 12953493673) (lf 16712016101) (lf 116558702215196)) (node (lf 84023517438318590189256710) (lf 140200551866551) (lf 8523800663) (lf 139650460008506)) (node (lf 15235080355) (lf 1827023) (lf 3490077) (lf 15235080355)) (node (lf 11879702699) (lf 1843357) (lf 3309933) (lf 11879702699))) (node (node (lf 10268778629) (lf 94905178124558541550665754) (lf 1941613) (lf 126455112319016)) (node (lf 10330573015638421438472) (lf 581699) (lf 16712130777) (lf 15302418532)) (node (lf 6641602578041397330052) (lf 1531272257522515988) (lf 3359031) (lf 6641602578041397330052)) (node (lf 12953460911) (lf 9371954918371161129118) (lf 10470088732) (lf 12953460911))) (node (node (lf 1695919) (lf 33538661785629) (lf 69826438291503) (lf 100067638165556)) (node (lf 4228128799) (lf 8412670172895966150788) (lf 140204243140798) (lf 17046683727)) (node (lf 26940786663433) (lf 9076798002144061571222) (lf 3547567) (lf 26940786663433)) (node (lf 3959840803) (lf 1876069) (lf 15301927012) (lf 3959840803)))) (node (node (node (lf 1335443) (lf 11437512784544503578646) (lf 57731273498665) (lf 16644243480)) (node (lf 46732801155093) (lf 69823350956063) (lf 1007699) (lf 126456051843126)) (node (lf 123705863954589) (lf 1053962173398220994) (lf 3293455) (lf 17047683198)) (node (lf 90673421238059478307651620) (lf 12765696389844703002650) (lf 3490139) (lf 90673421238059478307651620))) (node (node (lf 319495) (lf 16711590041) (lf 16712016041) (lf 16644276252)) (node (lf 118209782210711) (lf 9371810785588483047582) (lf 7986667575) (lf 116561118134336)) (node (lf 24741763391493) (lf 15101206673) (lf 3375401) (lf 24741763391493)) (node (lf 12819226795) (lf 1008926177527169180) (lf 3482023) (lf 12819226795))) (node (node (lf 6198790635083801870468) (lf 855787295844221082) (lf 1941739) (lf 100067101294636)) (node (lf 32437539397651) (lf 1630403) (lf 8523833435) (lf 17046683715)) (node (lf 56627600613411) (lf 14295802005) (lf 3522871) (lf 56627600613411)) (node (lf 12953460905) (lf 1013431976446263456) (lf 12080701492) (lf 12953460905))) (node (node (lf 3288473609) (lf 12685107373) (lf 17114718443) (lf 12080242740)) (node (lf 6375858207) (lf 8486466157489704943750) (lf 3227907) (lf 125358553464916)) (node (lf 10920940892388331913224) (lf 1777753) (lf 3162443) (lf 10920940892388331913224)) (node (lf 12282388643) (lf 1062977070778040516) (lf 17046683655) (lf 12282388643)))) (node (node (node (lf 1409359877) (lf 12282405033) (lf 1908967) (lf 98966515908636)) (node (lf 7822122132367603810436) (lf 69823216705567) (lf 2023651) (lf 13087752250)) (node (lf 123708011454621) (lf 1679557) (lf 3375385) (lf 123708011454621)) (node (lf 103915728511141) (lf 14967070875) (lf 3514795) (lf 103915728511141))) (node (node (lf 1368199) (lf 16711491737) (lf 7315742763) (lf 102265856147496)) (node (lf 1253401) (lf 70922862583857) (lf 16712130743) (lf 126456722931776)) (node (lf 55528088969221) (lf 5839167571) (lf 3391789) (lf 55528088969221)) (node (lf 16040583343) (lf 123710025195735) (lf 3449251) (lf 16040583343))) (node (node (lf 95118293082253) (lf 35738222026797) (lf 1941733) (lf 13892943916)) (node (lf 102814874558611) (lf 55531042086981) (lf 2089087) (lf 14362001487)) (node (lf 56628540203047) (lf 48934106488855) (lf 3506491) (lf 56628540203047)) (node (lf 1466419) (lf 7181492323) (lf 1597575) (lf 1466419))) (node (node (lf 11879587985) (lf 12953559197) (lf 140203773485287) (lf 15033860148)) (node (lf 14966579355) (lf 1044953874766020804) (lf 3449251) (lf 15034138710)) (node (lf 11342749833) (lf 136904298930391) (lf 3342667) (lf 11342749833)) (node (lf 1482805) (lf 1892455) (lf 94568200896536) (lf 1482805)))) (node (node (node (lf 78582687194285503361908741) (lf 16711688375) (lf 15638257833) (lf 10469531676)) (node (lf 47830836387863) (lf 140200686117039) (lf 1859763) (lf 15033909306)) (node (lf 6644129827) (lf 778319) (lf 3522841) (lf 6644129827)) (node (lf 4228259887) (lf 1794261) (lf 3457381) (lf 4228259887))) (node (node (lf 22541666164741) (lf 1116998272785121432) (lf 16040943843) (lf 13892911144)) (node (lf 10330320810210796666888) (lf 11806492703664571285536) (lf 16577781975) (lf 14228676692)) (node (lf 125905692598437) (lf 14430134419) (lf 3424565) (lf 125905692598437)) (node (lf 35737416605713) (lf 140202833862815) (lf 3359103) (lf 35737416605713))) (node (node (lf 1433745) (lf 33539064438813) (lf 1941677) (lf 125355869110316)) (node (lf 18143888236557) (lf 15369609413) (lf 115457138711704186634747998) (lf 15302516836)) (node (lf 6715398561535624495238) (lf 103367511405016791359471638) (lf 3375425) (lf 6715398561535624495238)) (node (lf 3557187603) (lf 15369789603) (lf 14362001415) (lf 3557187603))) (node (node (lf 7748434236364146507923) (lf 7084401006900703232156) (lf 130857723297968) (lf 102266795671606)) (node (lf 1318945) (lf 1044953874766020744) (lf 3547567) (lf 15302656100)) (node (lf 32438613270563) (lf 136904298930389) (lf 3490133) (lf 32438613270563)) (node (lf 1387137825643986964) (lf 108203214782563847118569510) (lf 105563317338136) (lf 1387137825643986964))))))
set_option maxRecDepth 524288 in
private def p1859764 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xa9c12841dd83ba077c27745bd83da0a9c12645bb87aa140a2c9c1d9041d101e2038497081509b6008859281ab09b406a45b783c21c9a2c8c4af0b2100562f280148b6b17142da45b38bda16ca2d7c5d10b5d16962ea85a48b2f173c2cb45938bba1afa2c7c5e10b25162e2f4858e8aeb171c2c5456b8bce15d22b3c5f10ad515762e485668aa717342ae430f8bb60c3a177c5d90aa50b3e01c82ce81670c9405942eb864a0bba163c31d058e0baa187c5d7061d004e009830e80130024187401180220c3a00ac6c5002916d630080148b671b3400a45af8d0600522d2c6a90029165e33680148b271b0400a458f8d9200522c5c621002915d636380148ad71b4400a45678c7600522aec6550029154e35e8014859f0b3c00a42d185a20052166c2cd00290b4e16980148003157400043038b260c0a02dc59300b514d62da858a8a2716d4289452d8b6a15aa276c5bb09d9143e2b38534892b16dc24a450b8b7a154a1c7c597071d007e2d7801e89f316bc2d241218b82048224ac5b309290e3e2c7838e860715d418141218a5a048202dc50f00b513ce285805a803f13e400f400189e600023b7c79d0f3d03560f680d48e4f095c3934729881e1ca2022c02b008916461b885908e330b4c38c475186f61dba0c1c1e1030511ae190846a85bb0b1416e4469864211a21dac31f0769010e015804285d700c417540a9805a02a2053c02d014d0586194879281e70c9c07940b3859e1d42027c033009d00d601a80b2816b00d405a40b1806a02c201bc03702c1057e01b815e86830b441a043c5864e0f12177c2cf05dd11ee194847a836306c43c843c7864e0f1a3d8c3d107f51ebe25f82ed0805164619b80a106b91436286805a8ae30ed418185710b2113b627680008aa317042a847ad8772139a281c5c10a05070e0e681c300d106160c2824c8f570e4427347a9806a00dc2f884bd04291e9e24e84448b5307b424cc18704990dae21d843d09ca126c126436586ca12641b5450d8b5214323d0c1d90efd0e4e1c9824e8f3f1e7c3d042e7859a0b9a3d2c41708e6120a299c1ff0a6605aa3d1c337068d1e862418485063210ec1874313862e0c4c17b479f859a0b3c17b42ab85520aac03447958f2a0fb23cec3290646120a3cdc33706bd1e66246848b06351e5e1ed878e8f2b0b54180479387b60f7423d47918882062a282c5b50a091e3e25c847308051e3638684ad0d25141e37e84af0d250c6e0fe8507068d016618d80588aef15dc181459b87a2103c3be859b07d11e2e0ed825503f91c9614181e105761c9428f4789891e0d1a3a4c1350e9514ce3a485328a3f0284257820e8a3716dc28d44ff89fe147a284c50900b51c4629e80c68a03140425780a10e2113ee27d853285bf118416f842307dd15ee20883f08ae715cc18145118a2215ea2cdc59b0a611e1e01d816e8f0b0fac24883488f070b541a64781870a16e228ec08f06910a460a88291041904662cb851c8223044408c476f8966106c3b7477f895a0554106477d881e05540b5477b811e080a2c1c5c10b05156e02d82990a1a16a42ad40f381e601dc034477988de1dca3bbc45709091dd61db833d06c51dce227847c82eb05d424241d3889a0f741f741c783a6071c034456f86660f3a275c4eb0ade0c0a3b8c1db04aa07ea3b7c2ed0eaa127420443c781ee0e5c1e3476d866e0d723b5c4d1048915f633d81350e0d0a8e2db857c830712a4149820e81ab060c06a80688307060c151452785c60fba1efc3df07e10a8e151824c89fb13f429347698cfe096c327476788ae1ad23b2c3bb0976139a3b1c28b0d4d1d861d3868c854b07b406ac0d5054a093a29cc42d09950a860c885390af90a7e14f82a100d11d7e28383488ebb117c13a84d48eb70f6c1f745238b7a148a15fc2bf0e7b1cf4101473f8962132a0e4c1c90e7d1c661ee87188eb312e43abc47309c91d5617684bf06d11d4e141869e8ea312cc25a82ee8e9f125c1f8474d85c60fca3a5c1d903fd07160e280688e9313ec2a0452989fe14a22cdc5bd0b351d1e22b83f08e8b094c3a1c45f09a91d0619b83488e7f117c24245378b7a14da29fc53f0a7316dc29c473b88c613520fcc2630e7607e439ec1150ac11cee13182ba8d7f1afc00a4697865a0bfa2cec19107da14e42db859c8ba71a5c2e980148e730cdc1a547378c0e0e8c305422b845e08ac3244525839e120a27bc53f09ee149407244138966104c265472785061c9a39ac45709a914be391852e87cb0f9425045478a8e170428b473380b60c0c28485718b7615c2398c4b30b7f105426545b98842132a2a7c4ff0a9d16c62e085be8a9716dc2a5454589fe151229ec53d0a2316f428c45078afe150a08cc11900d1140e2d88494808b016c02285070b72140a27ac05b09ea1442396c12d03f5116e210872c8287116c0a183f08e5f06e4242472d88b60fc2395c13503f515fe27e857e8e5312b41e8813102aa0fa41fd85998b32168e2e085a28e4f12b40dd815505760834392c55f0e4717042a344f18002016c27685bb0a1113be00084f109dd1c862a0859f8b5e167a38fc1d903f9159627f85648e3b0a74153827e8e3716f42bd4719873a0e94187405d80ba017c156471780020c0c27785b50ae51c5613984d48e2713dc29f47118a8e083a08ac5bd0a79043e08a810f00d1) (q (ReplayFast.packedGroup 6 0x145c280801709621cac37a808f096a1bf4373879306ae1aa21ecc4c705f90d5e0478371014215e42c0858309fe1644060835701850f5e04781d906e2028419b87bd0a3a00642bc85810e46160c27f851f04221644060815706af03bc052c06d0089028e00b84b10e561bd4047879303b204a425a86fd014212cc38684a3092e055409a82110e1215241f9871b0e21005e25884970ebe19f43b1864b002e04a409a812d0e12116c3324017802e12c4308842d0ec6192c259870d07161e7c3c981550be202cc05181690a6204543cb40a380760bfc1968704802f12c4259870d0ec6192c00b840f0e1210b438281b9065a1dda00bc4b109661c343c987630c96055439586f50ebe19f40ec84b50dfa0cdc37385ef0d9e128c3d7878f03f614ec2a087230b4613ec3bf821102da067c05280a300de13cc27a85ad08720f641eb84ef08d6005c1ff8357003510e62d1850307f610e4235478f89621d7c33e861104a61e3c3cf47af896212cc38687930ec6192c0aa861102d614c408a87970f3f08d435d47978f2612c43af867d03b207ec3c8c2530f1f09843a186648ec712c411b86108ebf12c411786108eb709ac09f474d892e109c3a647578b82147a395c4b107461c122ccc45509a9159e37480130022159a215c42b07dd0db619f80ad06d911ee242847b09050fe62cc83f8887f0d8427140fd81fa0f12128c43f094103d6220825080f701ec07a471185aa1d02363c1eb04d6093a23dc43b08f51a9630586ed0d470dc437b46a184d609cc35282850d7103d607a80348d2b009417346258126022430345758c4a15d233fc6e508ba113c2ec416582ca08421eac3d307a9068616a83ed088e12120cec1a1033a0fea334c13f0d4913c622f827e892710443ad440b88da0f843d74391889e13521b2c4110f2d05460ec81fa829b05440a684f082cb05940614363896210540d940f987760d8c1b2833f016203e427341e383c61422038c385065a0bdc17f8025009e01c403983cf07221dba0d9c4730eae1e3c20583e30366057a1afc49306bd18de04481070c371c4410145d3870214e22e2c42d0f3d04fe09f869e899f0c5c17344cd899a133a1adc33706b5133e2678732862310841f783110b7f121423e81ab08f515a621681f282c3121423e81ab02c1144609a86c688530764395436789660e042df41f3896a0d9a0e8c2110a8e030a09fc13f045219a4119863707461a6c11a85fd043e19fc0e885430afe023c21687bf0d521a720e8c08f0ad21d240e886a0827f07cc09f420d811e17120f9c699074a0e740f9413f827e0e8c34d413f827e1a5421686a10f7e1a7419b84d504a60e1426584a3096212dc25986a70cfe1a8c1d3828b0c3608342fe83710142022c08383470a220302106c237045e18dc334813502aa076410685c103f50506281853a827f1a640e8871907461a6c2e9863708520fc40a0813f074e09fa360c0a1011e1f1a2e9c1d104a61a6438c842107e20fbc3df812905aa1a7419b85d30cd21b0425b8225099617f41b787910ef51b0633481630d2a19fc0ec81fb0a761c8c11c83890826132c35184b10ec61dfa2e9c20503a11096102823886bb0d7436080c083eb12dc26541d189aa0e740e841f3889e174a0e8c69908a611842e941b5884a1d1a0c5c1b3036a1392092c1ad0249006e00c801b0ebd06160f9818481af07d406b824e824b04940c541c583a207123e3c28b0b891f160ec828b041d1d7e3af81fe83cb0cb418040c789f21532043c03f010e031a04fc1ef03e20b3204dc09f013613c20f1c1e303ca13b23e1c1310b35127617183f306a312741a8447988f213923e0c4b30812100c0da815e8f7f12d41bb84ca8f7b0d2428880c28f7702b419f87548e830dc43a04101819a0404070472780aa1cca148c1e105211b7e23784e287ab15cc1ea84ee8b4f13041f1815d08090c0e18185a68af70f6c2bd42c98e4e0b2439945bb807e04dc0b7426d8daa09b22b5c4570ad515de22e85a48ad71b7c22e8013001215aa2b4c25304ea1dec096865089d7010408580c685bb0b4416984a0800315dc27580010ad2079c2dd82dc85930b24162834881db041407680c08f730ce41a347b7811e1e2a3dac4a70df509b6004826c8b4b1ab42d247b3870a1aca2bac0090ae91e7e1c284ca8f2712c425b86928f23150c2bf851c8e4f00b401580c28a5b14b40ee82c703fe0fe4368c4f90a811b3609682be8d930a3414784f28d8f0f4420783e88cdb117c33645978ce2165a362c1070c5516be3438013001200442d746c18b06145a35fc4ad02aa103c1e883fc8ba700242e945d98012176235ec5c103fd1aa61b887a2832306f402881908d070dec37b466d8cae11742a9c0090aa515ae008856a8cab12c429c45978026004400485968b4b004c00880090b4918ee1c287308c43196c33085e90cb9180604781fc8bd30ddc39845e788360d9e1bd84ca867b0d941b38039067a0cfc00982d08aa7004400985528ba7004c00885d28aeb004c00885748bcb1cc4378426d802609b22f0c51f0b220a041d884e68bbb1bec1ba87028bb7030405086f68bb3004c00885b28baf05f427845d58186151c0c145d1888e0fa22e7c4a90419173625c84770805172619984848b8f11dc1f08444893307d424c80108b8b07642c981fd0b8304542a441df83da) (ReplayFast.packedGroup 6 0xb4e1c082d1841a0aae2168382838b071415542cf8d66087c34641c5895a0712155c68f095e1be20e2c4ab0d15018603081c480130184004401180c2004214fc0610679004e030801285370184155425b80c20a7a0e1c0610385071e03081c6849b018438c411180c2044206ac06101a901a60308068821f018408740b18162088c119824d0e8a096c12984a306320a6c3408653095a099c35b861d083a0e8426585a508ee10fc1ec429b84a60c64251826104c6193c30a84ad074219841eb841d08ee0f6421f84ca84b70a6c130825a8537193c257865a84b71a0425786b0849b083405882330f221aea058c24d0e8a02c4334876904b612b425786208163094c05b81f7049a08e426a8319059e0a6c03084a306d61eac00980b0859f083434984ad095e1c3420586fc81630044004830f05a20b4c03084a309ce1eac2d78009095a12bc2c582cf0b1e1f041e184c901610c2603083930022002418782dc849b094c10684a3043e0c241308263049a0c9e18c84d5074e0e742ba84550c290c2612986bb0632135418485a508aa10f432985bd04b619a2184c7ab07420a9c30e825d0cd10936129820d0946098412a8669049a199418c84d5054e16f43d5843d07ad093610682550cd2128c12682a70e09093612a866903da094c3d4818504a6098412a8669049a0e4c18c830903621394332430980c216a424c800905b9083625483270d221294385820d0c92129c37d84a30652056e0ad841f06ea1eec176877508120f841f18357061216ca194c703064f0ca42548327094e1a2c1bb868c86530c9c10684a706520ddc11186428653088c1068644864f083425384a9094a0c9c347868b0c6a10743df84a90d1a0c9e10684a50e62088c323432587c21142191c3a30e050c2e21087be86130b8419582f6860b0bb4038420d841a1294182818f0e010c16398837b094e0e1437b420d841a129c37d84a50e161c0c0b180b709460c14176877507fe19fc20b832d06ae0bfc24282e10a010c1625386fb094a1c2c38182ed044f105c19682f6841b129c2ee418f894617120b6c0a10419010e282804280c31b94194832300c210b423e4025804a013a0afc0430a0a13ca0a6c1bb0ef903e60f0836880cf09a426a4065897603e2030c6e506120c2c2b5806508be10b432b813102c6111c033806106460ca424181b903aa087c343814d0b361b820a6c32500ce0ca42598403029a0f8c0af40ed826a05b2032c45f0c7e01940b981710f39019632b84190dc2063c2238309061615ac032869901da1ab4372822d044e19c2157c1070e49089e1e8813b060a14c41f440ed86460ca41934065888e03b41578671044e0abc33881eb049a019437242af86460ca415786ad064f10c429242af87a204ec18283e90b4215141308151055e1a1a182c13b06460ca420685250dca1ab41938223046e07cc13086870c0a1b640ec815105161d5a076c3d1088e0c94184830b06460c14129826b04e219c42ba813b055e1a1c0a885430a8215fc2cf83ed07d21b9416a840d046e07cc17b83810c0a1b6407686d4855f088c372406580ce0194193822309ae0aba0c7c309061605ec22f866d0ad60494223818f0c7e04c42a3814d0dc2154c2d0850f0ace1e740dc86e5043e1df4343456780ce0184191832903aa120a2a9c63f00ce018428886e50ce21e7411481d48a8f10b43724419883205320c7c431088e0c8c19485250d5a1b943ce822303721a1c1168671027609840a8853f031d14f60dd812d031d14c63908770864f005c194832709c61ba2296c0eb0181084e297877c8417084c246820a8a2f14f40604515894e19d2280c073009d131e25283d102de16ec020852d0d9111fe0ec851e857f022408382be86330c6426a43698526173a18ac08f068d02c6058836883bb120c18a847e827304e40ee449388460fc2235c44d07e104ce21e824c8153143428a80a8825704cc09584ee841f151c107445b881e0f4409a84fb0b3e14441f5844705aa121418081b90f0d0ff620783fc88b312a43e243fd87a212b40aa87490da20ff2228c18708a211b42224383802e132a1a8c52705c60e0c1a8431188b20c42162c0b30a7105361928329080d0006162800081db022c354402b805603b2017c02f0299026e016809a836712e40d9443984c618da038c42d00e1102e25a85e686db130c1b643ff882e102a1f9c45709250f661f085cc87af195c2a943578dca1762059c03901650bae01c82ea82af125c0d781b70889006e37480090acd005e258801b0d76005c119864a802f12c400b842d02ad078e1398734803710b400d80170962055e2f880b302c602dc1eb40ed808200fc0f1401d83b2023c35e821080371e4c00b801d09621cac37a84b50dfa0dc4050833709661c3437384a30c9608b433e81d9011e07fc29d85430e46160c08c82110b22030406180ed02ae01b400d8044803b12c400e867d06ae08b43254357885a12c4094849706ae1d1c38443d780e21c121abc4b10262199400e867d03a309e43a1401d896200740518135084e1c22051c4330c95007600b84b10e561bd4047879303b212d437e8371014217c405984b30e1a1b9c25180a307ae0b5400e835703a200ec17e83850e090d5e25884b30e1a005c39586f5011e1e4c0ec84b50dfa0dc405085f10166055c1ec803b0186))) (q (ReplayFast.packedGroup 6 0x7cc38d87a30ded082e1b785d501421a0a0b4c7250d0502f63a8870081731cd437f4083811a020c05e80b9005e082c297816887b31d8430c4361813619da195c0810c15066e145812b843617ea04dc09b0d65047e129874309aa194c201832a81371bb4043c7030102182c215825306c20dac137862b0d8a1a7c3db84d1050a076c29d87130aa2158c3b5824705760334067841d0336182c3db85430232023c2f186c30db60704279812b085a07cc35286f70182021c19b809b023e05021b0c60b04a6023c32e83610d8a112c145868d0446191409683d88897023c20e841b837604b439e82ba86c3094c305808f01b609c41b0869f08421edc268828503b614ec2a187130aa204642bf85630ed6091c0be841b0bc61b6c25b82230b7219141b781bb09d60aec082850d0a420d1c069c3390676034a215c0810e060cfc39a836086db0c641b6441d883a19121b0c60b06c21bfa20ec42f0446106e346816d03e61bda1b0c361011e04ec1ecc2030a8615fc21681f30d521bda1d7c3c70c5504e630081390ef50db61c983ae84270b6c28e408181021c120fec44f00350666109877e8103020411b8702830f061c0cc41f187ba11aa040c0810cee08bc381408186da1a340fe86b30c8a0a2c1ec87030e621c043d085490a9a045427d80810cba0dac22f862b04c610a437f85b90842125c2934081837604b4130877d04061bfc040845703e107f638186ed0d6619141b6868d05160f64398870103fa08bc33b41fd83b21e842a48115083619741b5862b012607f220dc2610e591026213852688070e84133861c85cb0b941fa43f3866e0cec05343e38e6219e21cfc44f0cd90e660aa87b0826f04dc1cc4145827a05142d943038606112a169c39f05a50f661c58702878f0dac32e439b88c605721ccc2db07d50df613884d50266107a0a0c1db02810db6112870286a30e641a041f188460d4203fc1f100fd05060a0877086d709f43a1436984e20d9626a8319089e0e841f4436184a6098419fc7430cb90ca6130853c860b115c24942f1820604242794031805a00c43cd85de855306ec366420d88ae15ea056c263040501fe19f80ad00fe0f1c1b6415b87c6056a0fdc7b50e1d073603285150cf9063e13a873a81ab002400981fa80ef0e942d7406580ca01dc0c7860f01aa1c2c25681cc81ab0aa40c784a301aa1a44257820d0df50aa603b83d901a9073610e8690831f01dc11a8065031e087c0e6418f846a102c032821f031d089e38284a70ded03fe2718361080501de07f80770d2212bc37d84ad0e160354251820d8e060eec2718477077106de1e084e281ff01dc03280ff036e08dc0e6c5fb095a18320dbc0ff00ee08dc0db8065083a07320fdc0110b6907363df860a836f019411b818f8bf612bc304415d84de135207fc07701aa057407f837d0ca9057607f838b038a106c39f40ff83ee08e203bc07702ba019407f415d80ee03540ae80650c1e17b438183bb06f21d94154829b022215ba0aec0770d7203540fb864902ba15f438383a9091212342518703031e07ec2a0859f065a06dc2e88368831f098c317825304c209543318669083e0a9c2d4415d87520d9422b83f305e20da20adc15d081101de0c7807681ab03540ad870f09521a420adc20d039a17a40ad420d8f1a1294254868e839b1c14254868c82b7141c25484a70d15043e30884a90bf5035603280d5044603fe110860e81ab03fc06a80650c1e1c3c25386fb094a1c2c251837905da0ffc3ba8227062e0d5a06ac0ff0e05015e2f6825304c6098412a862f0cc619a422f80d5039a015c0cc8187083d03fe03b8065044a184407f84a7060a182207fc611094a183203bc065044a182a032c07700ca0ca2058c39b0edd01de05880770e0e056c38584ad0d221ae42f685eb0d961b8c194820d0e1e0ea41dd84750916121c24683a30eca1bcc14082a705520a6c04786010cd201ac29d85430e26154427e857f0ac6091c1228375065e0f3c07f810f074a0e7415d862f06960d5c0cd810101a20b5c21a873280ef02c4194847500ee122c24683a3074a1bcc04786010a8615fc1b5845307ba0d2c16a842a82b70834058815b0e1e1a4405884af0df611cc19483bb0946138a0adc32900ee02c4251815b016211d437d84830de6023c1b8879889070e8c1944475865202c435c845184c610f61d3862e883f0e841d6835687531bec255870a85a70ea41f4429d854e07b410a4077865201dc032c2d3016202dc20f86fb0eca0a7434884ad06ea1c2c1768064883f02c425584af0e160f64348441980120044009858e87d30044004801300290f6614e875880ef02c419482d309460e8c379807706e21bec1e1c3bb09c611bc1dcc3a506d70e741ab4077891a07dc058864900ee15f419483a30de6023c0ff85430afe122c18a436988e6105c23e41b7881a103c385847309c611f41dc867e80ef0ca416980b10d72128c1d186f306d20dbc1b886fb07761d9427181b7065a115c2118735079e121412683f1032e01dc0ea436981620da41d186f3011e1e621b4c25304c6098412a862f0cc619a41d683a108c60d5c0c385bd0b8e1a44256870a867b07b4250432b889e15da0fec26303f90ca6058870285a70834058870e85a311d403440b189161234169808f01620b441b7831a85a70b4416983850dd9) (q (ReplayFast.packedGroup 6 0x17b437185eb00b614ec2a185b109fa15fc1c38423065a0c141f7848508fa0b540d5819708ca044433183cf074e0ec4317809306960d34247833709be13841b982b9051e0a342c680e500a213d2021c02f00861c2c26b82b10c1e02041968417008e05a423e404788da0ee2021c02f0e0e01e433d84d70562183c04085ed07ee0f44021804b0d221144023804d08620cb40f281c905aa198c09d81510a761504391859f08b20fb404c844708fa16fc183847105ce044405c80c8809700bc30787070442010a023c2b1070e0202021c079005e19ec26b82b10c1e020432480430d220a2c2288402808700bc30780790cf6135c15880810de6192409a8387081e0f441fb805700b614ec2a087130aa213ec2cf8563026e14441f5844705aa0b5c02383a7005e183c05584c3005e18bc22380790cf6135c158860f01021b8c365820b008606340ae8669050a13440ed8247048a034421b8302808718bc37185eb0562198c13f81bb03da05bc0b5814b02a6085414082bb0212010c178404780f200bc33d84d70562183c04086f3065a1bec175833705f200ec023804b02de06e40dd866300d619a41d3826f074a0e7402c818706ad01ae268814080b7080c049843c805f024401782b109ae016a017c2b109ae0244017808100d608dc15883d680d7019405e82b109ae029c112868901021bbc193806b0516019405e84290a761c8c3d085e4805f01e40178672814f0e24040409180f217e43058065017a0e8c303407989ae0ac40fb802f00f21bcc02d860e80f308bc39b406b846e190202dc3a3010100be01784a900f200bc254805b0bf20894333405b845e04aa017c0e9010602f433d860f04ae082c129827b04d609e43178669025e1c2c1158219040a1a4410681e1017a198c0dd870b0dc61b2c2f5870700d615542ab85510a16152c15184fd0abe170c0c180f905220aec081810905e2016c28985ab07e612541e9846909c200bc0678085083a0e3a017c3f3005e029c04882db06aa0d22035c0bd0cc61c1c09881e103761b8c36585eb01061dac123817d02fe060406780cd01a2043c248806b02120bc406e80df0e6613bc16c844905420d2a035c663026206ec0b186e30d960ac415d855f0ac21c8c291853701f2105c196814300d60644223848506d211f20a1c3b3005d043e0f08247019a02f4383813103761b8c36585eb0106050c15d8109021d050e0f0860f0abe1c8c2818183066a0cdc04c86fb06f21d52097c0bd0c1e020c11582190d22082c135866903c20fdc13c866304f618bc12982570dc61b2c2f5860f09ae0ac40b181bb0efe16dc2a4854d02060424285871b09f61dac123817d02fe060406780d101ba0bc4399853509de0b64097834d0efa0dcc383814306a60baa087c76b048e05f40bf8181019e034406f850909da1ccc16c84490b3903a6074828b09ae066c0878667045e1a420cdc19b0bf2089433d419b8432066a074c28b017a01e633d860f04321a42016c0e900f200b21a8c67b0c920aa4331420f841e081a03ec07d06a10b76004801305b9066e307819b0bf10ece029809101c90e3e08182f10a6a0ecc266873306720e3a1d9c3b309ea16541da873287670ecc1b987b8876b0ed416b8738855f12b415743d5881e131a1ccc26108350506032814081ff12fc07f42cb85960f52154c26105510afe13182be855f103c1cc416d895e05b212cc259055d118e09a859a803b019400e433d897a0cf2230c0650b250b4e1d182d2836f12ec0db444b8962139214ec4bd0539056e260815a858b0e1416244218196093a20ec05501c5081e083808b018102f6041841d040e02f41858223045a112c21040bd840e107404183f706160bac05d838502ee02f2225c083083a08dc2258327070a1cc437c86c10d1d112e31d860c884318ec33c4317885e1efc1758385065a02f417b83170d290fc60ec860087af108422b824d07e21cd41c482c5065a0f5a215c0b706c1107604183850562081c3c08427092e02cc19683610e6a115c18283d785fe11f4242804b032e0da60d581d4840f020c1c28343058a0da20a4c46107ad025e13581eb074e1d0c26a8319073a113c00880090026052404b820688071e842e08428833306ec09887c30332111c0f0875b09a90c9e129826304c20c9a1efc39d0ae90ebe1d3861686230c1c1884369865a0e1421682f706270bfc189869486c30e141628070867f0e941ab432b85ce0be20a1c38708ae0cb4211824d0b7e050c17f848508fa012c23881d484af1344334826b041713540b4c39d0cfd04f624b8444817b10c434b40bb849a06d205cc021004e0792041c70309ae0ac41a1809b0cee020c116864481071c0c15884d70102182c1a1809b0cee02ec04182790cba06ec129826b04f604fc31586c50576157c391821b0d1a060c07c82af0b6e02640a580bd0ded020e041833f026202e2085c13d07bd02ee26b82b10686026c33b828b0d1a02a610d87028107135c1588343010500b601680a88107020419583610e06020c05d822d0c8a022c083821b0d1a074432e826503760aec2b1851b0ad21a942ed40838e060d8405d822d010502ee145821b0d19020e32283610c5609ec38186c30db60cac1d781bb04361a341b487350d3e1bfc12b81e103321c0420a873106de05a408581050106082c05d81830a92) (ReplayFast.packedGroup 6 0x29a02ac31d06b61b5a027c4e709ca0efc168404d88820492024c1e702fe1daa022c08b01c100be26a8319074e00ba021c093015900be22783de805b04c40a64029809e0c8c027802f0de600b422b842300521a4414584a901060cb4105824d074e121412983050c5e06e409481070576158408a877b008a19ea014c04f0de600b4211845709ae00a431783a70106019425281fb0cf61c2c02c82ed012a01fa014c04f0e06013c379802f0116041c06d802d0846115c2f682b1065a082c126848508fa094c18282df07de06e409481970052027c021867b04fe1dec2a1871309fa158c1ce82bb01c20d5c14080cb01e9010e016804f049a0c14102820a805b013c379802d0d2212a4041843d009e1a442548083065a0a2c0178707020e022c022867b00860764228815103f214ec0dc85a30092198c22f8485090210c420b84650c920abc3854049865a05a405d4045805e041c02784a901060cb414582570416094c13582790cd2198c04884d301760aec2af85b109c2119423e8431082e19242db870a805b013c37984d70562013433d8065010e10f4017804f0de6013433d80650562135c0438451065a010c3bd87130ac615042cf854309fa046429d85a3011e01d402282090e0e1b8c08382bb0372015437d84c300ae1c2c1e8809b017e0264024866308be12142068431033a19240e0802d01c1012619683990176025c324867f08ba113c02483b7053d026e1e881b900ca00ec04b866308be1214240840d086211941fd81670c91025e1cc80bb0c92111c218879480ab00bc1b88096809b013c37984d7009a18bc13d820b0106129404d81fa809b013c381804f0de600bc045810700ea011437185eb0d960cb412b820b04a609ac13c86690cc602bc048804d06e21bec02b870b074a0e742698357017610d415d855f0ac216c429184e101c20394080846701a20144393404d805e013c379804500ea082c135866904f2198c048832d015e094c12b808b020e1b8c02686fb00ae1c2c1d2839d09a60d5c21a80bb0576157c2b085630b62148c38d851b09c2039408087b908ce014402a82c88123094c19681070122158426982bb017706e40dd848508621922057c4d7094a07ec02b870a81231c6c291808b0dc61b2c1d2839d0d52040407080e506ae034402a84350ae101d602786f3005e135c15880750cf60194043832d00860244228877a812300bc02786f3008a0a04142866900ea19ec03282b109ae021c047832d008607b41d3862f0122136c26c82b7020e1c1c2f686e30bd61b2c05b85430a82046427d859f01ba0dc437d805701761c2c04c80af07a20f5405f8649007610c403081a1060103762a1857f023214ec2c180430de619ec0478065016e0ac421c82070076026405d86fb0e820d6c16a82e905f102ee2618057042a08fc0b9815902e211ea048c0ab065a19ec08382bf06a206e421881690909011602786f3005e0dbc381832d06ea1bec19b8045009a19ec02184510121025e19b802f01231dec2a1857f06290136027820b04a609e413d86630c5e013410b8648809b00bc0458107066e06ec15d85610e360d1a022c04f0de6011438183750df60cdc26b81fb065a0dbc01780b705620ad415c84db009a19ec021808f0ef6186c29d85430076160c2bf835b0a3a0ba416a82fb086208fa026c2850cd2013c381802f016e085c04b4045809e0114129806a808b0dbc02786f30e0e00bc26b82b1012219ec0328087065a0dd437d8337008a010c026843c808719ec383857d0276010c3244045809e1b8c0178281050a0a3c14686690156198c022843c815707b413785a9074a0e4c1ab4045820e023c09d82a90ef60afc21c8543037e15fc10980448123013c379802f016e01d4048862f04f6082c041838d094a026e38583ff083d0246027802f020e0af42b087030e36022c1ba86a90df501d602786a100d7082c38140598216051417285b280af0bb43dd841702b60bdc17f85b305c21a52027c057009e12d42e9404f809e015c1bd822d08660ac404887bf00d5015e02b80590135016e0cc865c80430e042138020809f013c02b8058809f15a4055805a804704d4101402185c60bf417b8075009e008c010849c81730a9401a4079886607ca02bc569017200bc03c80dd01be015c33b80bb0dee1a3437f828b014203a42e0846081770e0421980ba81d3094c0a8871f0276022432e827d0c55037e1168079805e02dc158809b070201e421384cb096e10943a6407981360e0405c80dd00f219dc05c82530c8a1bfc34685390516100c259870080f302e4017826b04f209ec33480790c89037604d8381096e14e204dc0b900b5015e26b82b1039a026c26b805680b7135c02d40bb86ce0b8c26582eb05fa05dc3a640b9805e02dc05c8427065a0d8422b8175017502e605583a3070a1cc418b40ab885600ba053c22d06c1024604880bc80d719cc032806a8123019425283e280f31bdc315865d0d1a06ec12c406b89ae026c339405b844e02f4376405989aa113c169404b81421c8c2c1804a80af19cc0e680bc809b041c044873d0579012e1af851e8087198c21881c8805f00bc30784d7056202041d18042808f00a41664043805e135c158860f0102010c126804702520c12023c02f00861bcc03c867b00ca135c158860f0102115c126820b08a2)))) (q (q (ReplayFast.packedGroup 6 0x13c1fa858105ea159402b407b8ad2011202dc01b0d1a1bfc02d864480eb00a403a40378116028401b40798052011403ac0170b89013e22b878307e90116381839d0062011403a86fb0116041c00d867f067e013c2378333090206e415d80b90ac101d625e83c280d7113c2e340458062006c348806b00ea011437d826b06e20284257866903c2083a03ac4bb0785015e39782ba806301ec315807500fe01ec02b807d027e15a4111836b0f6e1a8c29d858300ca021c01887b70a8615fc08c853b0aa2023c00d865d0c8a13ac1cc810500f101fe25e8271054e07b4056407d80f61c0a01ac4bd054e00d203dc3a700ea12f42e2862e80f3076c3c48245048e05f4286852101a60c6a03bc16d0ded01d602b81f700360ac405b80ab00ea18640b680770c5101d601480ab002e015c00d83a7075a0e8403c807508de1b7c07e84e480f30ac405b81f700ed01d62d7816d0831011602286fa80af015c03a867680ef01e411c4075875e015e02b862b00ae09ec1b2404b895e012a038c0f10559015e1d380570c5d013e25e85ed0536013a026c731082a11cc21f8406808b19ec0b6869080571cc420a8473087e06ca011c77f018e1afa00dc01b04a601da00dc01b01b60ac403d804d008a008c12084f080470114014802b0046006c083804d0cfa01d4349808b066e0dc41a981cd00fe01ec22380710d4e09bc33280950046041c03a802900561b3c37385ef0122068c0574045805600a4026867d0036022c0118371066e0a0418a831b0b02075c0ed85290d4e1084022404d80e200a401582810e0a013403e407b8036022c083802900e2008c1b883370056135403d867d00ea0c5418d86930b02076c2a286a70ef605743328223025a192a03dc02900e200ac135807c806f081c05c8518803700ac014863100f601c40118371066e0a041a180370cfa023c269801a812b088c325401b86320e8418d801b03ae076c09986a6806f0a041d3803700fb1a9c141821b0d2501ee0118371066e00a401584d504f609c433e86a7011e031203bc0290056135418c807b0e0901160838044804700a4140802b00ee1bf4261807d0cfa025403880230e090256129826104aa0c6426a86650d4e061422a81ed061101f603b802b0052086c387407b873a07f203bc02900561bf403b8704806f07ac363826b0152036418c803709a901de014802b0d260a0c35382b1050202dc02680710f7e08e40b180a280e300ac014870e809b07ac135831909aa0e7401bc133003500ae04f8371066e0d4c014804d002e0a04015808f068602dc03b82b300e2032c01ac4e7089607b401b80ad00f603ec13781df006a003c0d84071805200ac026809f00ee0acc038810707b101de1a1802b013e0dc4014804d002e0a0427383b1066e023c032835306ba026403b80370cd20954062403789ce112c0f6829d015a088c04a826f006e06c4200807c80ef027c015808f066e01941b88029009a005c14084e707620d74050844b00ee1a32057c08f0532156c2ac805109ee04e204fc04d0052005c140809f0ad21bda04fc44b0eca027a026c04d020e02ae31783a70e05013601580af05020134129826304aa02aa05cc71b0d5102ae1a982b1016e18bc33480d7015602e405d40ab83ee02dc11e40778f5a01da026c02b015e01d4047837100ca0cdc0fb828105621a4425e84e709ca0ec41ae8099019617b41a980b7053a08fc0b9815902e202ac137804d03be0e5c07b8069017e0f12065c669018b076c18d40bf8cfe172205dc29d015707b412785bd097a139c272839701ee013405583c4815f02bc37d409f88de027a057c2810eca1c0a038c3f10a76160c39181d9002e1782015c071005619dc038802b015e199c25e82810f5a139423783a50b2d00de25e84e7006e0852057c071005602bc258867a815f01c401582810cee02841b884e7076216442c484ff040e0eba056c4e50f560c6426a843b012d02a6135836c81371d4c346407788de01da04bc30f012d00ae1a98281068600ac054809903d200a43d484bd06e20cdc1a987590436026c27383a90c5e0ec405740a983d212f410a82170eb2139c01bc18b006e0256007812709420e541a0402b85020d0c04a802b093612c434882830cd209ac1be820b06d900ae1408353015a02a405d86c506e20cdc140875909ce0ec43b6835d0b12022c27f854f0c3218bc311861f0c5a03141438289045a184c0aa802b042102ee140827b0eb20eb427284d50742119423784470cfe15ac33680090b5e0044009822d0b161ca42ae40a985020d4c0568371066e139c1d383b1015202be083808b06b902b63ac81c481531864141866904d600ba04ac0a10d22015c346407180e20a0c14080950d1612f4272846f0dee027e3d683a50831025603882810eca19dc14082830129026e1d684e50f5611bc04bc01105b902563b280a90eca1a32038c28100e219d434e826b03d60c6426a8393089e1062038c28100e21a7c33b8281097609ac27384e506320f0423783e880e31d9433a869d04d60c6426a844f073a1062011c377011e00a405b830b0e12088c3258023065a01c421682ed0a82116c3864091825a0ca429f877a810f0c7c02a407f81de01fa03ec1df00fa0cf2041c0e70a5901fe07380eb06b901d604783f106e2028428b405980c210bc2424057816e) (q (ReplayFast.packedGroup 6 0x2a41608480804710c40114031802209b2001c07d012e07c40e9844d088a02c405d81230005002e055808701820264189803080130024005401d8012007206dc0090e2d036600482ca81af0024399400180120002069c0090ae5032e00484f2817700140078146813b17dc00d8652809b02ec06580188083027c27440318132030417b40218976027436f400980621b9c00480210cde1b8c01482290d5500c600480210cde1b8c114822f0d5600c4301402381561212004c0090d561b8c014802300721b9c337822f0e7e180c1c0804080130134337827301a60c64008800881a7013433782730721002e12f800a803b103c00e4019879e0062065c11d0031031e08980188187046c00c40c186ea006205fc387003102f61e6801881770cbc00c40ab865a0062054c3cb003102961de8018813f0efc00c409d8776006204dc3a50031023e1d3801881030f2400c407f87120062037c37f003101ae08b8018809b021c0108019065a004c1ce83a50011004e04b877280230e7400c40098026004400482ee80470084026860300461aac00d80ab0da5008e10f8685009a180c011863d0042024418f831d00ca02ac369808f014a1b5c1b8835b003216243c085450e921b7202ac38500310136010809c804708dc30182330d5600a401886e680431b8c010804d06de10b43718383046a00a43554021809a0dbc371860300aa0e0c0f984cb00521b5c25b86ab06e21a1411986d30c7a008401186dc80ab10b4371404d8dc60124369804d0c7a08dc301801b04661aaa026c065063e013402a858709f2161438d86d7066e1b8c03586ab046a0c54301406b864202f400d80170c060e2c2dc86dd044a0abc342404d8ad21b8a024c3a30031008e0ec8321063a013401184470526010e03386688083006c36940198e0601043598029003219dc117860b00621c12020c0190cee08a4381403588ae02a2017c081012e1112005c0490015006600c8702805b111c0334019806a1bb400c801b0c1600b432e83c70c56024c11b8645005e1bfc1cd806b027e1e2c29d8723044a1a3404d87a0805f006c3058135008614ec2a0872309f6167c04e81350c16178c36d83d1081e04dc02082250d1900b601a86ed0032006c305807f0dfe00b411b8644805b04ec1308065017a1c14016802f00de1a32016c01b0c16150411284fb0036182c346802d013b0e2c051407f8dda006c3058065017a005c1c585b880df010c3b8862b00fe19a2035c38b013d006635982350ad200d430586ed0db61bdc3528019059d011e12e8200806b00d416980290d6601dc32e83ab0c56099c055821f0d1a01ac37f804704661912035c45307ba1022023c0290d66100c149839104d219a2020c15503b2019410887a101d61df4076819f00de057a00ec15507a20764032808f003a1d2c1fe85330142027429d8541058e168c27d856d033a03b402084f48007000c023405980060162030c00300c101a6001825a80af000c0e140338006071a00ac00301e5003600180688017097c02b40038016000c00680150bda0e14196803280970fdc025405f80d6017a05cc3f708f502c6192805e815f0fdc2df40ad87fe017a055c36700bd02a62bd805e814f169c02f40a58816017a051c73100bd027e209805e81330bb402f409788da017a04ac4b900bd0246259805e8117130402f4087882e017a041c40500bd02061f0805e80fb0f6c02f407b87ee0baa03ac41100bd00e620a805e806717b401c8033085a0bfa02fc07500be1c2a03cc44f00cd01d6385860d0e0201e403a86b680f31c04119836080330cdc00c831480ef09d42cc407580360e8c378405f846a1adc014870d0716195200cc0a1011e076403285790b021c8c2a284ff08fe08440ff80c30182020c0d281650032029202dc06503b61344281405789a2091c3b580cd019e175a027c25109c900ee21687b30e7e015c35a84130996125c188804f058a00ec11b839d0ece1cd42d2874f065a1dbc17f8773032e01cc1b440578076013c02b873f0d760894340822f0cd6076403282370c7210a429d87230b461efc39886b10d6e05543bf83d10d7e0abc108835909ba140a02bc22f023e19aa027c03b0e7e020201dc6b3065a00ec162836105fe05e4058403b83ea00ea026c06507a2103c1fc851080771abc2ff803b06e215a4358403b8d66029c340866b0d5e17fc047832d058a1efc17f82f70d6200ec16a80a1066e1ef2025c07300be0cc423d404580521bd400d8610806f092c0d7818880430e0401080b30b7100d600b85d2806300c400d84d7002e174c2e286ec80631c0c00d83a30de500be09d8150803700bc018801b04a61d0c00d865d04ca18aa017c01b04a613541ce8253073e099401740318036094c1d383648037006c014870f0052006c03a87048057053c090401b816e011403c801b00f6086c3518031011619dc37b8337068600d4065401b80f2006c015804f00f200ac3518037008a00c4083801b0e6208b41b182e905e61e940dc82bb0abe1a3402586f6805700dc0148045002e1054398804d08e600ac0b881b701fe077424f83e1012d013e027868c806f01ec01b80790d1a006c027c0770ced00de03c807b0d46011401480170062022c083801b085a132c02780570df200dc3474057808a0744116807900b5013e39a8457040a) (ReplayFast.packedGroup 5 0x11bc00b809f015212040188033011e001c22287a7092e127c02784d5000a028c016821900360292002c44f08de001c22283dd0092008402f807b0152120404f806b001a01cc04082f9099e00140138015006602d40648036800f003c25e809f08de113c05484810066018426a806b00620c1c024800d00e602042218095004201ec00380b104d6005c11d4037814a01140164007800e048c249832a801f110c04f846f089e02a4240803300d600c40248021061a139426a807f006e0ab400781ef00c5011600b801b80361ae201ac0910cf500a601486b880070f7422b808b00ea00d404b802f0006029c04180868077005c38740258c5e005e00b8099085a009200bc0b9009610bc119803b0052011400b806e804b07cc03d80b90096015401240b9846a10b41c5803b00520e0a025c4d70095009e1a78027099d021619d8085068d023616d808d0f0900760c7801c8107063404140318062007203bc077003900de0c68036816f064c00e40b3831a0752058c18d0311028e0c6871c810f065400e406386820f9202cc0ab08461212009c087002500e630780ab0146113c024808f0be6029430880290bfe1354033875d04e617f400e85f90c4a00e405885f500b210bc0e78063017102c609680470a761c8c10f85fb05261e8201cc03900250296052842d0c1d029605587790147004404d80d48143026c1ab409d83960072048c055012219ac01482aa812314e41198235085a024425880b30049020e0d88189035a020a044c275003901fe23784450496139200ec6630132198c02a8663013a087c327807f003a197a03fc09d0cc6087c32780a1002e12d432d807f0022022203fc09d00fe012403384d50cb219441298273052605b432640a1813a198c10f864f09960074213865e8113114c0a4401d8cc6027411986330452193409a807f0b960074044406f80de132a04ec07f016e0274044c0490cb101fe2fb866300fe00a411a865280ff17dc331807f055500660558018808f076c023404180660b04020407d818e029400c402d805a1bca035c1a9034e04f423c40578862073c3b7402d805a1abc014804b802e10b402a84ca8063015c240402d80fa019411a821f0466181c344864103b202640aa802d0a761c8c10880a10ad21baa016c099046608d40188055005a02cc262802581560bdc17f804b004900b604c82330c82087c34482350c0e01f401886f50b721bbc214874904a60224313806b01460a0414982c30d3606e4016846281471e842a6842d0156116a04cc055014501f611486728047073c0114031896201f422e844f006101f626a809b002209b423786df09ca))) (q (ReplayFast.packedGroup 4 0xac277401380a6007c07180e5007e00f4066810d06e614d42954001889e1c5401a8049002e1bcc04980650bd610d4002803b026a01e433484d103b60974023853b0a8615042a8857f0b3e004c24883d1005e05ec12480d1019e0d2c16b82db0001004e02d834507d5002e003844f0016010a006c0ab0025002e003844f0e2a00d412e800d0072076c02480170de6024c2f586cb086a01dc00a87070276080429d85430a8215fc2cf80ab011a1ee43c280850d520b5c06c86fb01b6002c060817f0242015c0a78648802b09740ed809307ba006400a82008033005c00c400d800e012400b86f3006a024c006870700ee0f7400a8047003304a409681b50c9100562a1857f069a003e16a842303a500360038049002e1bcc01a8093018610d40068089013a0874161869104620a040628649066e100c05686fa801b0f9c01a81db002e1bcc04985eb0d9604ec100853b0a8615042bf859f015602fc3dc878500ae0b5c16d8085068e192406984ef01b20cdc0bf81210df6053c0054007802e0282002c09b000a004400b8356800b11bc227800509c613a426a8497097a055c222824b000e02f43bc8481008202dc02e84310165001e237800509d2001c0268068800f113c237800509c613a426a8497088a092c0ab84bd00e20062002c44f0092) (q (ReplayFast.packedGroup 3 0x5c33f8023002e19fc0008649000600340504003881a001400b840f0e0e02ac39a805900ce078c00e80af02c2094c13b80330cd200d402481d3003200940ed86f305aa024c10085430afe0d341a5836f066e01f437d4001811e0094003844f002e002c00080230c91000600b80010e0e003c2278715006a012400b86f30126000403b812d00ce19a4023854109f6150c2bf84fd0a7615440ed84d504a61c1c2f586cb086a0ac4002803b0696124419b83390676004c00a800900060a5414b841d01ad005609681bd00a20394036816e800703342a8803503b604b40b180170bd61b2c0048293052a090c34880cb0006) (ReplayFast.packedGroup 0 0x22001401d80170052)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1859764 : (runProg 5 (evenMask 217) (s1859764,get4 s1859764 0) p1859764).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h48 h58 h60 h92 h100 h110 h120 h122 h125 h126 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1859764 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1313 u58 58),Z2633,Z3947⟩,⟨Z440,Z1553,(R (R u120 Z2909 120) u128 128),Z4035⟩,⟨Z759,(R u100 Z1870 100),Z3341,(R Z4148 u48 48)⟩,⟨Z1032,(R u100 Z2263 100),Z3715,Z1032⟩⟩,⟨⟨(R u65 Z63 65),(R u92 Z1428 92),(R u120 Z2684 120),Z3967⟩,⟨Z503,Z1589,(R (R (R u121 Z2945 121) u122 122) u125 125),Z4059⟩,⟨Z833,(R u37 (R u7 Z1974 7) 37),Z3446,Z833⟩,⟨(R u7 Z1139 7),(R u126 (R u110 Z2365 110) 126),Z3783,(R u7 Z1139 7)⟩⟩,⟨⟨Z158,Z1447,(R u101 Z2742 101),Z3990⟩,⟨(R Z569 u28 28),Z1634,(R u121 Z3040 121),Z4088⟩,⟨Z905,Z2112,Z3568,Z905⟩,⟨Z1199,Z2420,Z3881,Z1199⟩⟩,⟨⟨(R u71 Z322 71),Z1511,(R u126 Z2796 126),Z4012⟩,⟨(R Z675 u46 46),(R u100 Z1751 100),Z3237,Z4123⟩,⟨Z966,Z2201,Z3615,Z966⟩,⟨(R u57 Z1248 57),(R u121 Z2525 121),Z3924,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1341,Z2644,Z3952⟩,⟨Z452,Z1559,(R u57 Z2920 57),Z4041⟩,⟨Z772,(R u101 Z1895 101),Z3384,Z4157⟩,⟨(R Z1070 u69 69),Z2268,Z3724,(R Z1070 u69 69)⟩⟩,⟨⟨(R u65 Z71 65),(R u92 Z1433 92),Z2688,Z3972⟩,⟨Z519,Z1597,(R u57 Z3012 57),Z4066⟩,⟨Z864,(R u101 (R u71 Z2000 71) 101),Z3458,Z864⟩,⟨(R u71 Z1163 71),(R u126 (R u110 Z2372 110) 126),Z3823,(R u71 Z1163 71)⟩⟩,⟨⟨(R u100 Z183 100),Z1472,Z2772,(R Z3996 u60 60)⟩,⟨Z594,(R u37 (R u1 Z1677 1) 37),(R u92 Z3098 92),Z4094⟩,⟨Z913,(R Z2141 u58 58),Z3574,Z913⟩,⟨(R u120 Z1221 120),(R u110 Z2462 110),Z3900,(R u120 Z1221 120)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u126 Z1530 126),(R Z2829 u56 56),Z4018⟩,⟨(R u7 Z716 7),Z1765,(R (R Z3261 u125 125) u128 128),Z4131⟩,⟨(R Z991 u28 28),Z2220,Z3632,(R Z991 u28 28)⟩,⟨(R u121 Z1265 121),(R Z2563 u58 58),Z3930,(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1365 u28 28),(R u120 Z2674 120),Z3959⟩,⟨Z458,Z1564,(R u57 Z2926 57),(R Z4047 u60 60)⟩,⟨Z791,(R u101 Z1932 101),Z3390,Z791⟩,⟨Z1102,(R u110 (R u101 Z2304 101) 110),Z3752,Z1102⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u92 Z1437 92),(R u120 (R u100 Z2692 100) 120),Z3979⟩,⟨Z540,Z1606,(R u121 Z3026 121),Z4071⟩,⟨Z877,(R u120 (R u100 Z2056 100) 120),Z3509,Z877⟩,⟨(R u71 Z1171 71),Z2382,Z3833,(R u71 Z1171 71)⟩⟩,⟨⟨Z261,(R Z1499 u125 125),(R u120 Z2783 120),Z4001⟩,⟨Z609,(R u101 (R u65 Z1703 65) 101),(R u57 Z3118 57),Z4102⟩,⟨Z922,(R Z2167 u122 122),Z3589,Z922⟩,⟨(R u120 Z1227 120),(R u57 Z2490 57),Z3906,(R u120 Z1227 120)⟩⟩,⟨⟨(R u71 Z365 71),(R u126 Z1536 126),(R u120 Z2836 120),Z4024⟩,⟨(R u71 Z739 71),(R u100 Z1845 100),Z3322,Z4135⟩,⟨(R u92 Z1001 92),Z2227,Z3663,(R u92 Z1001 92)⟩,⟨(R u121 Z1277 121),(R Z2589 u122 122),Z3938,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u92 Z1423 92),(R u120 Z2680 120),Z3963⟩,⟨Z493,Z1579,(R u121 Z2937 121),Z4055⟩,⟨Z802,(R u110 (R u101 Z1939 101) 110),Z3433,Z802⟩,⟨Z1126,(R u101 Z2320 101),Z3775,Z1126⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u92 Z1441 92),(R u37 Z2714 37),Z3984⟩,⟨Z547,Z1616,(R u121 Z3036 121),(R Z4076 u60 60)⟩,⟨Z881,(R u57 Z2070 57),Z3530,Z881⟩,⟨Z1182,Z2411,Z3866,Z1182⟩⟩,⟨⟨(R Z295 u69 69),Z1503,(R u120 Z2791 120),Z4008⟩,⟨Z635,Z1730,Z3220,Z4117⟩,⟨Z948,Z2185,Z3609,Z948⟩,⟨(R u57 Z1239 57),(R u57 Z2503 57),Z3919,(R u57 Z1239 57)⟩⟩,⟨⟨(R u1 Z398 1),(R u126 Z1544 126),Z2847,Z4029⟩,⟨(R u71 Z748 71),(R u100 Z1866 100),Z3334,Z4142⟩,⟨(R u92 Z1013 92),Z2256,Z3707,(R u92 Z1013 92)⟩,⟨(R Z1309 u28 28),Z2615,Z3942,(R Z1309 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1314 u28 28) u58 58),Z2641,Z3949⟩,⟨Z444,Z1554,(R (R u120 Z2910 120) u128 128),Z4037⟩,⟨Z761,(R u37 (R Z1888 u5 5) 37),Z3351,(R (R Z4150 u48 48) u60 60)⟩,⟨Z1051,(R u100 Z2264 100),Z3716,Z1051⟩⟩,⟨⟨(R u65 Z64 65),(R u92 Z1429 92),(R u120 (R u100 Z2685 100) 120),Z3969⟩,⟨Z509,Z1590,Z2999,Z4060⟩,⟨(R u65 Z843 65),(R u101 (R u71 Z1988 71) 101),Z3452,(R u65 Z843 65)⟩,⟨(R u7 Z1143 7),(R u126 (R u110 Z2367 110) 126),Z3784,(R u7 Z1143 7)⟩⟩,⟨⟨(R Z163 u36 36),Z1461,(R u101 Z2745 101),Z3991⟩,⟨(R Z570 u28 28),(R Z1656 u128 128),(R u121 Z3041 121),(R Z4089 u48 48)⟩,⟨Z908,Z2117,Z3569,Z908⟩,⟨(R u120 Z1212 120),Z2427,Z3882,(R u120 Z1212 120)⟩⟩,⟨⟨(R u71 Z330 71),Z1512,(R u126 Z2797 126),(R Z4014 u60 60)⟩,⟨(R Z677 u46 46),(R u100 Z1752 100),(R (R Z3258 u125 125) u128 128),(R Z4126 u60 60)⟩,⟨Z970,Z2217,Z3616,Z970⟩,⟨(R u57 Z1250 57),(R u121 Z2529 121),(R Z3925 u48 48),(R u57 Z1250 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1362 u28 28),Z2645,(R Z3953 u48 48)⟩,⟨Z453,Z1560,(R u57 Z2921 57),Z4042⟩,⟨Z775,(R u101 Z1896 101),Z3385,(R Z4159 u60 60)⟩,⟨(R Z1072 u69 69),(R u100 Z2269 100),Z3727,(R Z1072 u69 69)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u92 Z1434 92),(R u100 Z2689 100),(R Z3973 u48 48)⟩,⟨Z529,Z1598,(R u57 Z3013 57),Z4068⟩,⟨Z866,(R u100 Z2048 100),Z3471,Z866⟩,⟨(R u71 Z1165 71),(R u126 (R u110 Z2374 110) 126),Z3824,(R u71 Z1165 71)⟩⟩,⟨⟨(R u100 Z185 100),Z1475,(R (R Z2777 u56 56) u62 62),Z3998⟩,⟨Z599,(R u37 (R u1 Z1678 1) 37),(R (R Z3099 u122 122) u128 128),(R Z4097 u60 60)⟩,⟨Z917,(R (R Z2142 u46 46) u58 58),Z3575,Z917⟩,⟨(R u120 Z1223 120),(R u110 Z2463 110),Z3901,(R u120 Z1223 120)⟩⟩,⟨⟨Z334,(R u126 Z1533 126),(R Z2830 u56 56),Z4019⟩,⟨(R u7 Z722 7),(R Z1787 u36 36),Z3318,Z4132⟩,⟨(R Z992 u28 28),Z2221,Z3645,(R Z992 u28 28)⟩,⟨(R u121 Z1268 121),(R Z2565 u58 58),(R Z3933 u60 60),(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1366 u28 28),Z2675,Z3960⟩,⟨Z459,Z1566,(R u57 Z2928 57),Z4049⟩,⟨Z794,(R u110 (R u101 Z1933 101) 110),Z3425,Z794⟩,⟨Z1104,(R u110 (R u101 Z2311 101) 110),Z3756,Z1104⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u92 Z1438 92),(R u100 Z2693 100),Z3980⟩,⟨Z541,Z1609,(R u121 Z3027 121),(R Z4072 u48 48)⟩,⟨Z878,(R u120 Z2057 120),Z3512,Z878⟩,⟨(R u71 Z1172 71),Z2394,Z3837,(R u71 Z1172 71)⟩⟩,⟨⟨Z264,Z1500,(R u126 Z2784 126),Z4002⟩,⟨(R Z621 u5 5),(R u101 (R u65 Z1704 65) 101),(R u126 (R u110 Z3204 110) 126),Z4114⟩,⟨Z924,Z2170,Z3591,Z924⟩,⟨(R u120 Z1228 120),(R u57 Z2493 57),Z3908,(R u120 Z1228 120)⟩⟩,⟨⟨(R u71 Z366 71),(R u126 Z1539 126),(R u120 Z2837 120),Z4025⟩,⟨(R u71 Z740 71),(R u100 Z1849 100),Z3327,(R Z4137 u60 60)⟩,⟨(R u92 Z1005 92),(R (R (R Z2248 u36 36) u48 48) u60 60),Z3665,(R u92 Z1005 92)⟩,⟨(R u121 Z1279 121),(R Z2591 u122 122),Z3939,(R u121 Z1279 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u92 Z1424 92),(R u100 Z2681 100),Z3964⟩,⟨Z497,Z1583,(R u121 Z2938 121),Z4056⟩,⟨Z803,(R u110 (R u101 Z1940 101) 110),Z3434,Z803⟩,⟨(R u7 Z1132 7),(R u110 Z2356 110),Z3776,(R u7 Z1132 7)⟩⟩,⟨⟨Z141,(R u92 Z1442 92),(R u101 Z2729 101),Z3986⟩,⟨Z551,(R Z1627 u28 28),(R u121 Z3037 121),Z4078⟩,⟨Z882,(R u57 Z2074 57),Z3563,Z882⟩,⟨Z1193,Z2414,Z3868,Z1193⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1505,(R u120 Z2792 120),Z4009⟩,⟨Z652,Z1732,Z3221,(R Z4118 u48 48)⟩,⟨Z952,Z2191,Z3610,Z952⟩,⟨(R u57 Z1242 57),(R u121 Z2516 121),Z3920,(R u57 Z1242 57)⟩⟩,⟨⟨(R u65 Z424 65),(R u126 Z1545 126),Z2858,(R Z4031 u60 60)⟩,⟨(R u71 Z749 71),(R u100 Z1867 100),Z3335,(R Z4144 u60 60)⟩,⟨Z1023,(R u100 Z2257 100),Z3708,Z1023⟩,⟨(R (R Z1310 u28 28) u58 58),Z2616,Z3943,(R (R Z1310 u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u92 Z1325 92),Z2642,Z3950⟩,⟨Z447,Z1557,(R (R u120 Z2911 120) u128 128),Z4039⟩,⟨Z764,(R u101 Z1889 101),Z3353,(R Z4152 u48 48)⟩,⟨Z1054,(R u100 Z2266 100),Z3718,Z1054⟩⟩,⟨⟨(R u65 Z65 65),(R u92 Z1430 92),(R u120 Z2686 120),Z3970⟩,⟨Z512,Z1591,(R u57 Z3010 57),(R Z4062 u60 60)⟩,⟨(R u65 Z849 65),(R u101 (R u71 Z1997 71) 101),Z3454,(R u65 Z849 65)⟩,⟨(R u7 Z1146 7),(R u126 (R u110 Z2369 110) 126),Z3789,(R u7 Z1146 7)⟩⟩,⟨⟨(R Z164 u36 36),Z1469,(R Z2748 u125 125),(R Z3992 u48 48)⟩,⟨(R Z571 u28 28),(R u37 (R u1 Z1666 1) 37),(R u92 Z3087 92),(R Z4090 u48 48)⟩,⟨Z910,Z2119,Z3570,Z910⟩,⟨(R u120 Z1215 120),Z2430,Z3896,(R u120 Z1215 120)⟩⟩,⟨⟨(R u71 Z331 71),Z1514,Z2806,Z4016⟩,⟨(R Z678 u46 46),(R u100 Z1754 100),(R (R Z3259 u125 125) u128 128),(R Z4127 u60 60)⟩,⟨Z973,Z2218,Z3619,Z973⟩,⟨(R u57 Z1251 57),(R u121 Z2532 121),(R Z3926 u48 48),(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1363 u28 28),Z2647,Z3955⟩,⟨Z455,Z1562,(R u57 Z2922 57),(R Z4043 u48 48)⟩,⟨(R Z783 u48 48),(R u101 Z1901 101),Z3386,Z4161⟩,⟨Z1076,Z2272,Z3732,Z1076⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u92 Z1435 92),(R u120 (R u100 Z2690 100) 120),Z3975⟩,⟨Z535,Z1600,(R u57 Z3014 57),Z4069⟩,⟨Z875,(R u120 (R u100 Z2054 100) 120),Z3477,Z875⟩,⟨(R u71 Z1167 71),(R u126 (R u110 Z2375 110) 126),Z3825,(R u71 Z1167 71)⟩⟩,⟨⟨(R u100 Z187 100),(R Z1495 u125 125),(R u120 Z2780 120),Z3999⟩,⟨Z602,(R u101 (R u65 Z1692 65) 101),(R u57 Z3116 57),(R Z4098 u60 60)⟩,⟨Z919,(R (R Z2143 u46 46) u58 58),Z3577,Z919⟩,⟨(R u120 Z1224 120),(R u110 Z2472 110),Z3902,(R u120 Z1224 120)⟩⟩,⟨⟨(R u7 Z339 7),Z1534,(R u120 Z2833 120),Z4021⟩,⟨(R u7 Z723 7),(R u100 Z1799 100),Z3319,(R Z4133 u48 48)⟩,⟨(R Z994 u28 28),Z2222,Z3651,(R Z994 u28 28)⟩,⟨(R u121 Z1274 121),(R Z2566 u58 58),(R Z3934 u60 60),(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1393,(R u120 Z2678 120),Z3961⟩,⟨Z472,Z1568,(R (R u57 Z2929 57) u58 58),Z4050⟩,⟨Z799,(R u101 Z1934 101),Z3427,Z799⟩,⟨Z1107,(R u101 Z2313 101),Z3757,Z1107⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u92 Z1439 92),Z2700,Z3982⟩,⟨Z545,Z1610,(R u121 Z3028 121),Z4073⟩,⟨Z879,Z2064,Z3515,Z879⟩,⟨(R u71 Z1174 71),(R Z2404 u48 48),Z3854,(R u71 Z1174 71)⟩⟩,⟨⟨Z267,Z1501,(R u126 Z2788 126),Z4004⟩,⟨Z628,Z1712,(R (R u126 (R (R Z3206 u122 122) u125 125) 126) u128 128),Z4115⟩,⟨Z926,Z2177,Z3593,Z926⟩,⟨Z1229,(R u57 Z2497 57),Z3910,Z1229⟩⟩,⟨⟨(R u71 Z367 71),(R u126 Z1541 126),(R u120 Z2841 120),Z4026⟩,⟨(R u71 Z742 71),(R u100 Z1855 100),Z3328,Z4139⟩,⟨(R u92 Z1007 92),(R u100 Z2254 100),Z3668,(R u92 Z1007 92)⟩,⟨(R u121 Z1280 121),(R Z2593 u122 122),Z3940,(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u92 Z1426 92),Z2682,Z3965⟩,⟨Z499,Z1586,(R u121 Z2942 121),Z4057⟩,⟨Z804,(R u37 (R u7 Z1971 7) 37),Z3437,Z804⟩,⟨(R u7 Z1135 7),(R u126 (R u110 Z2358 110) 126),Z3778,(R u7 Z1135 7)⟩⟩,⟨⟨Z153,(R u92 Z1443 92),(R u101 Z2736 101),Z3988⟩,⟨Z557,(R Z1629 u28 28),(R u121 Z3038 121),Z4083⟩,⟨Z899,(R u121 Z2102 121),Z3564,Z899⟩,⟨Z1194,Z2415,Z3875,Z1194⟩⟩,⟨⟨(R u71 Z320 71),Z1506,(R u126 (R u120 Z2793 120) 126),(R Z4010 u48 48)⟩,⟨Z653,(R Z1735 u36 36),Z3226,Z4120⟩,⟨Z958,Z2193,Z3613,Z958⟩,⟨(R u57 Z1244 57),(R u121 Z2519 121),Z3922,(R u57 Z1244 57)⟩⟩,⟨⟨(R u65 Z431 65),(R u126 Z1546 126),(R (R u120 Z2906 120) u128 128),Z4033⟩,⟨(R u71 Z751 71),(R u100 Z1868 100),Z3337,Z4146⟩,⟨Z1025,Z2259,Z3710,Z1025⟩,⟨(R (R Z1311 u28 28) u58 58),Z2618,Z3944,(R (R Z1311 u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1339 u122 122),Z2643,Z3951⟩,⟨Z451,Z1558,(R u57 Z2919 57),Z4040⟩,⟨Z770,(R u101 Z1892 101),Z3382,(R Z4155 u60 60)⟩,⟨Z1058,(R u100 Z2267 100),Z3721,Z1058⟩⟩,⟨⟨(R u65 Z70 65),(R u92 Z1431 92),(R u100 Z2687 100),Z3971⟩,⟨Z515,Z1592,(R u57 Z3011 57),Z4064⟩,⟨(R u65 Z853 65),(R u101 (R u71 Z1999 71) 101),Z3456,(R u65 Z853 65)⟩,⟨(R u71 Z1158 71),(R u126 (R u110 Z2371 110) 126),Z3816,(R u71 Z1158 71)⟩⟩,⟨⟨(R u100 Z182 100),Z1470,Z2753,Z3994⟩,⟨(R Z572 u28 28),(R u37 (R u1 Z1672 1) 37),(R u92 Z3088 92),Z4092⟩,⟨Z911,(R (R Z2140 u46 46) u58 58),Z3572,Z911⟩,⟨(R u120 Z1217 120),Z2432,Z3898,(R u120 Z1217 120)⟩⟩,⟨⟨(R u71 Z332 71),Z1517,Z2824,Z4017⟩,⟨(R u7 Z713 7),Z1763,(R (R Z3260 u125 125) u128 128),Z4130⟩,⟨Z976,Z2219,Z3620,Z976⟩,⟨(R u57 Z1253 57),Z2541,Z3928,(R u57 Z1253 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1364 u28 28),Z2651,(R Z3957 u60 60)⟩,⟨Z456,Z1563,(R u57 Z2924 57),Z4045⟩,⟨Z788,(R u101 (R Z1904 u69 69) 101),Z3388,(R Z4166 u60 60)⟩,⟨Z1098,(R Z2299 u46 46),Z3739,Z1098⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u92 Z1436 92),(R u120 Z2691 120),(R Z3977 u60 60)⟩,⟨Z538,Z1604,(R u57 Z3015 57),Z4070⟩,⟨Z876,(R u100 Z2055 100),Z3508,Z876⟩,⟨(R u71 Z1169 71),(R u110 Z2377 110),Z3830,(R u71 Z1169 71)⟩⟩,⟨⟨Z188,(R Z1496 u125 125),(R u126 (R u120 Z2781 120) 126),Z4000⟩,⟨Z605,(R u101 (R u65 Z1698 65) 101),(R u57 Z3117 57),Z4101⟩,⟨Z921,(R u110 Z2161 110),Z3579,Z921⟩,⟨(R u120 Z1226 120),(R Z2486 u128 128),Z3904,(R u120 Z1226 120)⟩⟩,⟨⟨(R u7 Z340 7),(R u126 Z1535 126),(R u120 Z2834 120),Z4023⟩,⟨(R u7 Z725 7),Z1817,Z3321,Z4134⟩,⟨(R Z996 u28 28),Z2223,Z3661,(R Z996 u28 28)⟩,⟨(R u121 Z1276 121),(R Z2588 u122 122),Z3937,(R u121 Z1276 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u92 Z1422 92),(R u120 (R u100 Z2679 100) 120),Z3962⟩,⟨Z488,Z1569,(R u121 Z2936 121),Z4052⟩,⟨Z800,(R u110 (R u101 Z1936 101) 110),Z3432,Z800⟩,⟨Z1113,(R u101 Z2317 101),Z3763,Z1113⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u92 Z1440 92),(R u37 Z2710 37),Z3983⟩,⟨Z546,Z1615,(R u121 Z3029 121),Z4074⟩,⟨Z880,(R u57 Z2067 57),Z3528,Z880⟩,⟨(R u71 Z1175 71),Z2409,Z3861,(R u71 Z1175 71)⟩⟩,⟨⟨Z287,Z1502,(R u126 (R u120 Z2790 120) 126),Z4007⟩,⟨Z631,Z1729,Z3211,Z4116⟩,⟨Z935,Z2179,Z3595,Z935⟩,⟨Z1235,(R u57 Z2499 57),Z3914,Z1235⟩⟩,⟨⟨(R u71 Z368 71),(R u126 Z1542 126),Z2843,(R Z4027 u48 48)⟩,⟨(R u71 Z746 71),(R u100 Z1865 100),Z3333,(R Z4140 u48 48)⟩,⟨(R u92 Z1010 92),Z2255,Z3670,(R u92 Z1010 92)⟩,⟨Z1288,Z2594,Z3941,Z1288⟩⟩⟩,⟨⟨⟨Z61,(R u92 Z1427 92),(R u100 Z2683 100),Z3966⟩,⟨Z500,Z1588,(R u121 Z2943 121),(R Z4058 u48 48)⟩,⟨(R u1 Z830 1),(R u37 (R u7 Z1973 7) 37),Z3439,(R u1 Z830 1)⟩,⟨(R u7 Z1137 7),(R u126 (R u110 Z2361 110) 126),Z3780,(R u7 Z1137 7)⟩⟩,⟨⟨Z155,(R u92 Z1446 92),(R u101 Z2738 101),Z3989⟩,⟨(R Z567 u28 28),(R Z1632 u28 28),(R u121 Z3039 121),Z4086⟩,⟨Z903,(R u121 Z2106 121),Z3566,Z903⟩,⟨Z1196,Z2418,Z3880,Z1196⟩⟩,⟨⟨(R u71 Z321 71),Z1508,(R u126 (R u120 Z2794 120) 126),Z4011⟩,⟨Z654,(R u100 Z1750 100),Z3232,Z4121⟩,⟨Z964,Z2194,Z3614,Z964⟩,⟨(R u57 Z1245 57),(R u121 Z2523 121),Z3923,(R u57 Z1245 57)⟩⟩,⟨⟨Z436,Z1547,(R (R u120 Z2907 120) u128 128),Z4034⟩,⟨Z758,(R u100 Z1869 100),Z3339,(R Z4147 u48 48)⟩,⟨Z1028,Z2261,Z3713,Z1028⟩,⟨(R (R Z1312 u28 28) u58 58),Z2619,Z3945,(R (R Z1312 u28 28) u58 58)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1859764 ok1859764)
