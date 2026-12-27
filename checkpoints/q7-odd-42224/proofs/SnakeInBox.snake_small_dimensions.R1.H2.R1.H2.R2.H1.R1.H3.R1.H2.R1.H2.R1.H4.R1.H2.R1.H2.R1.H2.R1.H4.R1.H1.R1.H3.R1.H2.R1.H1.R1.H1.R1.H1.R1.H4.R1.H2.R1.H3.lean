import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s1191667 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1477224663142137864) (lf 3539297) (lf 9518817198302440767492)) (node (lf 7969714099905612644488) (lf 136903762026697) (lf 14362574876) (lf 7969714099905612644488)) (node (lf 101716168319113) (lf 136904835915945) (lf 1884227) (lf 101716168319113)) (node (lf 136901614280857) (lf 140754602934462) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 22541666230281) (lf 1925339) (lf 3416479) (lf 22541666230281)) (node (lf 10671579287) (lf 139103322218715) (lf 131952670539816) (lf 10671579287)) (node (lf 1062946280693907596) (lf 132507057873069) (lf 2080975) (lf 1062946280693907596)) (node (lf 3959857181) (lf 3195139) (lf 3959857181) (lf 3959857181))) (node (node (lf 1433745) (lf 1958095) (lf 14228185172) (lf 1433745)) (node (lf 123705863938201) (lf 140202699579551) (lf 16644407340) (lf 123705863938201)) (node (lf 35737416572945) (lf 1974385) (lf 138553498501216) (lf 35737416572945)) (node (lf 106115691405487) (lf 3522841) (lf 106115691405487) (lf 106115691405487))) (node (node (lf 46732801122309) (lf 120960776315076) (lf 109961363914776) (lf 46732801122309)) (node (lf 99517145063587) (lf 1892515) (lf 14362820666) (lf 99517145063587)) (node (lf 132503030800529) (lf 140754200232120) (lf 132503030800529) (lf 132503030800529)) (node (lf 1153027619828400288) (lf 3547567) (lf 1153027619828400288) (lf 1153027619828400288)))) (node (node (node (lf 2483101701) (lf 8560262142083443769540) (lf 3506533) (lf 2483101701)) (node (lf 102815008792731) (lf 136903761928345) (lf 16644276252) (lf 102815008792731)) (node (lf 102816082665643) (lf 136904835670185) (lf 123158724870216) (lf 102816082665643)) (node (lf 136901614182553) (lf 141304359002337) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 110511187435657) (lf 14832771277) (lf 10201653272) (lf 110511187435657)) (node (lf 14966841503) (lf 139103053766813) (lf 98967589650476) (lf 14966841503)) (node (lf 12819243183) (lf 132507057627309) (lf 131955623329876) (lf 12819243183)) (node (lf 4362510365) (lf 3416479) (lf 4362510365) (lf 4362510365))) (node (node (lf 927837191354318982) (lf 123709085556881) (lf 16107233392) (lf 927837191354318982)) (node (lf 8265006124671624773776) (lf 1843297) (lf 105565196386356) (lf 8265006124671624773776)) (node (lf 97318524526761) (lf 1657386792661942320) (lf 16913318012) (lf 97318524526761)) (node (lf 140200686117023) (lf 3522857) (lf 140200686117023) (lf 140200686117023))) (node (node (lf 116558702772373) (lf 122060287959238) (lf 15436283928) (lf 116558702772373)) (node (lf 98967322140834) (lf 23891640388) (lf 17047175226) (lf 98967322140834)) (node (lf 1482805) (lf 208915598770268) (lf 1482805) (lf 1482805)) (node (lf 117111747322053) (lf 3457353) (lf 117111747322053) (lf 117111747322053)))) (node (node (node (lf 73735) (lf 8560262142083443769480) (lf 3457393) (lf 73735)) (node (lf 88521223397525) (lf 14967087323) (lf 98967321215016) (lf 88521223397525)) (node (lf 1053937981860438178) (lf 15906726059) (lf 138551887888456) (lf 1053937981860438178)) (node (lf 12752216234) (lf 141304358969537) (lf 12752216234) (lf 12752216234))) (node (node (lf 95118293082253) (lf 15906611405) (lf 11543830572) (lf 95118293082253)) (node (lf 35736342732825) (lf 121510330736797) (lf 109962706092076) (lf 35736342732825)) (node (lf 16040452263) (lf 1957999) (lf 15034138720) (lf 16040452263)) (node (lf 8389140509) (lf 3178761) (lf 8389140509) (lf 8389140509))) (node (node (lf 7674638256168252833928) (lf 8855446076609906966728) (lf 2080775) (lf 7674638256168252833928)) (node (lf 1351843) (lf 123710025212121) (lf 14362771508) (lf 1351843)) (node (lf 106114751766697) (lf 9445818464107210014928) (lf 17047617648) (lf 106114751766697)) (node (lf 1144019871287591070) (lf 3522869) (lf 1144019871287591070) (lf 1144019871287591070))) (node (node (lf 1677910035) (lf 122060220711062) (lf 92369446043676) (lf 1677910035)) (node (lf 3154452519) (lf 195720318058532) (lf 14362869824) (lf 3154452519)) (node (lf 12349513876) (lf 17181941980) (lf 12349513876) (lf 12349513876)) (node (lf 1468216364241534982) (lf 3424597) (lf 1468216364241534982) (lf 1468216364241534982)))) (node (node (node (lf 1237127) (lf 876623) (lf 3449251) (lf 1237127)) (node (lf 990879889489084564) (lf 1810525) (lf 116559507521576) (lf 990879889489084564)) (node (lf 95119232770189) (lf 68727060930667) (lf 1884367) (lf 95119232770189)) (node (lf 4362559533) (lf 141303956250849) (lf 4362559533) (lf 4362559533))) (node (node (lf 647215) (lf 909391) (lf 1105987) (lf 647215)) (node (lf 53328528744465) (lf 9298154428528259072156) (lf 14362705964) (lf 53328528744465)) (node (lf 35737416622121) (lf 140203773452463) (lf 16913186940) (lf 35737416622121)) (node (lf 1564735) (lf 3408153) (lf 1564735) (lf 1564735))) (node (node (lf 29139004497941) (lf 186923151433796) (lf 94568200896536) (lf 29139004497941)) (node (lf 29140078370853) (lf 9445746397716005191840) (lf 16644472884) (lf 29140078370853)) (node (lf 132504104607917) (lf 141303956054201) (lf 132504104607917) (lf 132504104607917)) (node (lf 869299194036617376) (lf 3440961) (lf 869299194036617376) (lf 869299194036617376))) (node (node (lf 1261025489527685140) (lf 123709622509721) (lf 105563585773596) (lf 1261025489527685140)) (node (lf 1333091880732508196) (lf 1071984270166769830) (lf 16644571200) (lf 1333091880732508196)) (node (lf 516135) (lf 141304358887615) (lf 516135) (lf 516135)) (node (lf 1646665) (lf 3408225) (lf 1646665) (lf 1646665))))) (node (node (node (node (lf 1335431) (lf 119311039013063) (lf 3391845) (lf 1335431)) (node (lf 7969822186296669536392) (lf 136903762026649) (lf 123155772080156) (lf 7969822186296669536392)) (node (lf 8560081976655523119240) (lf 128108608430249) (lf 16912449603) (lf 8560081976655523119240)) (node (lf 106115288604825) (lf 140203706269886) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 40134926016521) (lf 128657491869900) (lf 3441021) (lf 40134926016521)) (node (lf 12819095707) (lf 123709890977949) (lf 16644374568) (lf 12819095707)) (node (lf 1062944631225090188) (lf 139104127639725) (lf 14363033684) (lf 1062944631225090188)) (node (lf 8389091381) (lf 3219847) (lf 8389091381) (lf 8389091381))) (node (node (lf 1302663) (lf 1712209) (lf 1753223) (lf 1302663)) (node (lf 106113677893777) (lf 8265145767599913156766) (lf 138550008840236) (lf 106113677893777)) (node (lf 62126769446953) (lf 1657386792662171728) (lf 17047486560) (lf 62126769446953)) (node (lf 106115691405471) (lf 3408169) (lf 106115691405471) (lf 106115691405471))) (node (node (lf 99516339658901) (lf 120960776315028) (lf 116558433779736) (lf 99516339658901)) (node (lf 99517413499043) (lf 1925283) (lf 15436562490) (lf 99517413499043)) (node (lf 8855234388183685070992) (lf 136904768684216) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 581699) (lf 3342663) (lf 581699) (lf 581699)))) (node (node (node (lf 4630585349) (lf 7969930299079227113608) (lf 3539301) (lf 4630585349)) (node (lf 120409073885339) (lf 8265118743802991411352) (lf 138548935098396) (lf 120409073885339)) (node (lf 102815948431523) (lf 1080992019110232232) (lf 15436677192) (lf 102815948431523)) (node (lf 864792845361676440) (lf 141304359002305) (lf 864792845361676440) (lf 864792845361676440))) (node (node (lf 110512261243017) (lf 15906513101) (lf 10470088732) (lf 110512261243017)) (node (lf 1318945) (lf 139103322218701) (lf 102266124582956) (lf 1318945)) (node (lf 16040468655) (lf 139104127393965) (lf 16644735060) (lf 16040468655)) (node (lf 8389140533) (lf 3482023) (lf 8389140533) (lf 8389140533))) (node (node (lf 10805715081) (lf 132506252353737) (lf 2031751) (lf 10805715081)) (node (lf 8265006124671624741008) (lf 1585320401457348640) (lf 109963242962996) (lf 8265006124671624741008)) (node (lf 106114751783085) (lf 1657386792527724592) (lf 2080998) (lf 106114751783085)) (node (lf 140200551866543) (lf 3391797) (lf 140200551866543) (lf 140200551866543))) (node (node (lf 116560313385109) (lf 999917878962077846) (lf 131951596797976) (lf 116560313385109)) (node (lf 98967590576290) (lf 23891640356) (lf 109964048269376) (lf 98967590576290)) (node (lf 3557072917) (lf 141304224653533) (lf 3557072917) (lf 3557072917)) (node (lf 13691846853) (lf 3490121) (lf 13691846853) (lf 13691846853)))) (node (node (node (lf 319495) (lf 8560262142083443753096) (lf 3482023) (lf 319495)) (node (lf 121506840682651) (lf 14832853147) (lf 105564391079976) (lf 121506840682651)) (node (lf 1053944579064422562) (lf 1958123) (lf 17047289928) (lf 1053944579064422562)) (node (lf 12752216218) (lf 141304224751857) (lf 12752216218) (lf 12752216218))) (node (node (lf 112711552966797) (lf 14832738445) (lf 12080701492) (lf 112711552966797)) (node (lf 53328528777241) (lf 139103053717661) (lf 11543371820) (lf 53328528777241)) (node (lf 16040583343) (lf 140203907735787) (lf 1884374) (lf 16040583343)) (node (lf 3557138461) (lf 3162383) (lf 3557138461) (lf 3557138461))) (node (node (lf 1220629) (lf 8855446076609906966672) (lf 2080903) (lf 1220629)) (node (lf 1400995) (lf 141302345474265) (lf 123157382692916) (lf 1400995)) (node (lf 97318390276241) (lf 9445818464106941382832) (lf 16913465468) (lf 97318390276241)) (node (lf 1581121) (lf 3359031) (lf 1581121) (lf 1581121))) (node (node (lf 2080579607) (lf 119311441764553) (lf 94568469331996) (lf 2080579607)) (node (lf 127005338443943) (lf 16040927463) (lf 123158187999296) (lf 127005338443943)) (node (lf 101167217803412) (lf 140754468831452) (lf 101167217803412) (lf 101167217803412)) (node (lf 127008023060679) (lf 3473749) (lf 127008023060679) (lf 127008023060679)))) (node (node (node (lf 1368199) (lf 12175328519692063703106) (lf 3187075) (lf 1368199)) (node (lf 990879889489084556) (lf 53332555817045) (lf 14362673192) (lf 990879889489084556)) (node (lf 130303739125925) (lf 8389533805) (lf 16107823216) (lf 130303739125925)) (node (lf 4362559517) (lf 141303956250817) (lf 4362559517) (lf 4362559517))) (node (node (lf 9961593105864873607174) (lf 1712335) (lf 13422878792) (lf 9961593105864873607174)) (node (lf 53330676293657) (lf 1826911) (lf 123156845821996) (lf 53330676293657)) (node (lf 35737416605737) (lf 9372026984762366017742) (lf 2080982) (lf 35737416605737)) (node (lf 4362592315) (lf 3424537) (lf 4362592315) (lf 4362592315))) (node (node (lf 46731190542357) (lf 186923151433748) (lf 98966247473176) (lf 46731190542357)) (node (lf 3020234789) (lf 9445746397715736690848) (lf 138550545711156) (lf 3020234789)) (node (lf 132503030833297) (lf 136904835801273) (lf 132503030833297) (lf 132503030833297)) (node (lf 1153027620231119024) (lf 3473729) (lf 1153027620231119024) (lf 1153027620231119024))) (node (node (lf 1261025489527685128) (lf 136903762043081) (lf 109961632350236) (lf 1261025489527685128)) (node (lf 1333088032240467976) (lf 136905372803303) (lf 138551351017536) (lf 1333088032240467976)) (node (lf 170428463366166) (lf 141304358756543) (lf 170428463366166) (lf 170428463366166)) (node (lf 1477224663142154308) (lf 3440993) (lf 1477224663142154308) (lf 1477224663142154308))))) (node (node (node (node (lf 1327238) (lf 128107668906183) (lf 3424613) (lf 1327238)) (node (lf 7969822190145161576584) (lf 136904298930377) (lf 15436316700) (lf 7969822190145161576584)) (node (lf 8560118005452542083208) (lf 136905372803273) (lf 116561655005256) (lf 8560118005452542083208)) (node (lf 136902151184553) (lf 141304359002361) (lf 136902151184553) (lf 136902151184553))) (node (node (lf 40134926082057) (lf 1679437) (lf 3473789) (lf 40134926082057)) (node (lf 14966579355) (lf 139103053766869) (lf 138549740404776) (lf 14966579355)) (node (lf 7449485359) (lf 139104396091597) (lf 123159530176596) (lf 7449485359)) (node (lf 3959791645) (lf 3326211) (lf 3959791645) (lf 3959791645))) (node (node (lf 1433735) (lf 62128917192777) (lf 15033491552) (lf 1433735)) (node (lf 123705863938193) (lf 9371954918371161129118) (lf 17047060524) (lf 123705863938193)) (node (lf 62125695639569) (lf 1657386792662171696) (lf 16108011632) (lf 62125695639569)) (node (lf 140200686117051) (lf 3424553) (lf 140200686117051) (lf 140200686117051))) (node (node (lf 117108525703317) (lf 118761551593620) (lf 14362542104) (lf 117108525703317)) (node (lf 99517413531813) (lf 15705358498) (lf 16644522042) (lf 99517413531813)) (node (lf 8855301943827497320592) (lf 1153058409375531192) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1613893) (lf 3408201) (lf 1613893) (lf 1613893)))) (node (node (node (lf 4630814725) (lf 8560226109437932765320) (lf 3408241) (lf 4630814725)) (node (lf 119857371906203) (lf 9150593986187843240088) (lf 17046929436) (lf 119857371906203)) (node (lf 129204227498147) (lf 16040960235) (lf 131954818023496) (lf 129204227498147)) (node (lf 1116998273120665752) (lf 141304358969585) (lf 1116998273120665752) (lf 1116998273120665752))) (node (node (lf 756688309946753158) (lf 14832738501) (lf 11275395112) (lf 756688309946753158)) (node (lf 53328528793625) (lf 139103322218653) (lf 105564659515436) (lf 53328528793625)) (node (lf 11745452199) (lf 1080994218401956012) (lf 138552693194836) (lf 11745452199)) (node (lf 4362444829) (lf 3514795) (lf 4362444829) (lf 4362444829))) (node (node (lf 11879456905) (lf 123709085524113) (lf 16912449543) (lf 11879456905)) (node (lf 8265006124671490523280) (lf 1585320401457250336) (lf 13893009460) (lf 8265006124671490523280)) (node (lf 132503030849709) (lf 132507192107241) (lf 16644964464) (lf 132503030849709)) (node (lf 140200551866527) (lf 3473717) (lf 140200551866527) (lf 140200551866527))) (node (node (lf 116560313417877) (lf 122060287959190) (lf 138548666662936) (lf 116560313417877)) (node (lf 1368103) (lf 23891312676) (lf 13893107776) (lf 1368103)) (node (lf 169328347742228) (lf 140754468831452) (lf 169328347742228) (lf 169328347742228)) (node (lf 14228750533) (lf 3195211) (lf 14228750533) (lf 14228750533)))) (node (node (node (lf 581639) (lf 647245) (lf 3506545) (lf 581639)) (node (lf 121506572230805) (lf 14967070875) (lf 109962437656616) (lf 121506572230805)) (node (lf 1417261) (lf 1925291) (lf 14227767375) (lf 1417261)) (node (lf 12550750362) (lf 141304224751841) (lf 12550750362) (lf 12550750362))) (node (node (lf 647185) (lf 663631) (lf 12483354682) (lf 647185)) (node (lf 53330676293661) (lf 139103053652125) (lf 13892943916) (lf 53330676293661)) (node (lf 8781505959783715651750) (lf 140203907735783) (lf 16107880560) (lf 8781505959783715651750)) (node (lf 8389042221) (lf 3211535) (lf 8389042221) (lf 8389042221))) (node (node (lf 29138736029715) (lf 1744981) (lf 85772107743256) (lf 29138736029715)) (node (lf 1351717) (lf 9445746397716005191888) (lf 15436513332) (lf 1351717)) (node (lf 132503030833321) (lf 9445818463007429755056) (lf 2081016) (lf 132503030833321)) (node (lf 1441187619047604256) (lf 3375425) (lf 1441187619047604256) (lf 1441187619047604256))) (node (node (lf 86871620378758) (lf 136903762043093) (lf 98966515908636) (lf 86871620378758)) (node (lf 783718705347707014) (lf 131407277777095) (lf 15436611648) (lf 783718705347707014)) (node (lf 12148048020) (lf 16980476124) (lf 12148048020) (lf 12148048020)) (node (lf 963883583378350214) (lf 3490133) (lf 963883583378350214) (lf 963883583378350214)))) (node (node (node (lf 1630343) (lf 1794253) (lf 3219847) (lf 1630343)) (node (lf 990879889489035404) (lf 68725987057749) (lf 123156577386536) (lf 990879889489035404)) (node (lf 130303739125901) (lf 7584194605) (lf 2031823) (lf 130303739125901)) (node (lf 8389140539) (lf 141303956119745) (lf 8389140539) (lf 8389140539))) (node (node (lf 1187975) (lf 1695943) (lf 1105999) (lf 1187975)) (node (lf 106113677910173) (lf 140202833862871) (lf 15436447788) (lf 106113677910173)) (node (lf 62125695672361) (lf 8855513644349823500462) (lf 15436873824) (lf 62125695672361)) (node (lf 4362592303) (lf 3473689) (lf 4362592303) (lf 4362592303))) (node (node (lf 29138736029701) (lf 186922681532436) (lf 102264782405656) (lf 29138736029701)) (node (lf 3557105701) (lf 9445746396616225063072) (lf 17047126068) (lf 3557105701)) (node (lf 106114751733905) (lf 140754200363224) (lf 106114751733905) (lf 106114751733905)) (node (lf 1153027620231119008) (lf 3506497) (lf 1153027620231119008) (lf 1153027620231119008))) (node (node (lf 1261025489527668744) (lf 136903762043033) (lf 13892812828) (lf 1261025489527668744)) (node (lf 1333091880732508168) (lf 132506789404873) (lf 17047224384) (lf 1333091880732508168)) (node (lf 136902151184565) (lf 140754603065566) (lf 136902151184565) (lf 136902151184565)) (node (lf 1477220814650114056) (lf 3490145) (lf 1477220814650114056) (lf 1477220814650114056))))) (node (node (node (node (lf 1409359877) (lf 119310502125705) (lf 3457381) (lf 1409359877)) (node (lf 7969822190145161560200) (lf 136904298930329) (lf 131951865233436) (lf 7969822190145161560200)) (node (lf 8560118009301034123400) (lf 136905372803241) (lf 14362935368) (lf 8560118009301034123400)) (node (lf 136902151184537) (lf 141304359002353) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 79791760533807327459983364) (lf 14027432133) (lf 3383707) (lf 79791760533807327459983364)) (node (lf 14966579351) (lf 121510733455517) (lf 17047027752) (lf 14966579351)) (node (lf 7449468967) (lf 139104396091565) (lf 15436775508) (lf 7449468967)) (node (lf 4362510381) (lf 3350935) (lf 4362510381) (lf 4362510381))) (node (node (lf 1433759) (lf 62128917192721) (lf 1884295) (lf 1433759)) (node (lf 8265006124671624773784) (lf 9371950412022486253726) (lf 102266661453876) (lf 8265006124671624773784)) (node (lf 62126769446929) (lf 13577312605488510795824) (lf 2031846) (lf 62126769446929)) (node (lf 140200686117039) (lf 3457321) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 117110136348821) (lf 122610110881991) (lf 123155503644696) (lf 117110136348821)) (node (lf 94569275629730) (lf 7315431461) (lf 138550948364346) (lf 94569275629730)) (node (lf 8855301943827497287824) (lf 2072701) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 5704851525) (lf 3424585) (lf 5704851525) (lf 5704851525)))) (node (node (node (lf 1105927) (lf 8560262138234951729288) (lf 3441009) (lf 1105927)) (node (lf 1286173) (lf 9150593986187708924056) (lf 94569274638376) (lf 1286173)) (node (lf 129205167038635) (lf 1941739) (lf 16644636744) (lf 129205167038635)) (node (lf 104466155389082) (lf 141304358969569) (lf 104466155389082) (lf 104466155389082))) (node (node (lf 900812294652502150) (lf 15906480325) (lf 11543085063) (lf 900812294652502150)) (node (lf 53330676293663) (lf 139103053717709) (lf 11543273516) (lf 53330676293663)) (node (lf 12819226791) (lf 1135037413930401964) (lf 17047388244) (lf 12819226791)) (node (lf 8389140525) (lf 3547567) (lf 8389140525) (lf 8389140525))) (node (node (lf 11879587985) (lf 132506252353681) (lf 16912539772) (lf 11879587985)) (node (lf 11208532131) (lf 1585320401323032608) (lf 116560312827956) (lf 11208532131)) (node (lf 106114751783081) (lf 132507192074417) (lf 138554572243056) (lf 106114751783081)) (node (lf 864796144299262110) (lf 3506485) (lf 864796144299262110) (lf 864796144299262110))) (node (node (lf 1237015) (lf 118761685827734) (lf 17046896664) (lf 1237015)) (node (lf 2751782947) (lf 195720318058532) (lf 116561118134336) (lf 2751782947)) (node (lf 12349513892) (lf 17181941996) (lf 12349513892) (lf 12349513892)) (node (lf 1630279) (lf 3391829) (lf 1630279) (lf 1630279)))) (node (node (node (lf 1122439) (lf 745551) (lf 3539313) (lf 1122439)) (node (lf 121506572181645) (lf 122060556427418) (lf 13892911144) (lf 121506572181645)) (node (lf 130304007577771) (lf 1941613) (lf 14228774996) (lf 130304007577771)) (node (lf 4362559541) (lf 141304224751809) (lf 4362559541) (lf 4362559541))) (node (node (lf 647199) (lf 647239) (lf 12886007872) (lf 647199)) (node (lf 35736342700049) (lf 8265136760400524181660) (lf 116559775957036) (lf 35736342700049)) (node (lf 1450033) (lf 140203773485287) (lf 2031830) (lf 1450033)) (node (lf 8389042205) (lf 3326223) (lf 8389042205) (lf 8389042205))) (node (node (lf 46732801122323) (lf 51132995510293) (lf 92369177608216) (lf 46732801122323)) (node (lf 3557072931) (lf 8302034753247350751392) (lf 131953475846196) (lf 3557072931)) (node (lf 106114751766673) (lf 141303956185273) (lf 17047715964) (lf 106114751766673)) (node (lf 106115691389105) (lf 3408193) (lf 106115691389105) (lf 106115691389105))) (node (node (lf 1253401) (lf 136904298930391) (lf 102265050841116) (lf 1253401)) (node (lf 1384489) (lf 16040911047) (lf 131954281152576) (lf 1384489)) (node (lf 4228177943) (lf 141304358887647) (lf 4228177943) (lf 4228177943)) (node (lf 1035941177416278150) (lf 3539285) (lf 1035941177416278150) (lf 1035941177416278150)))) (node (node (node (lf 1122313) (lf 1925325) (lf 3391869) (lf 1122313)) (node (lf 12819112095) (lf 53332555767837) (lf 15436415016) (lf 12819112095)) (node (lf 792728653582860428) (lf 139104396091627) (lf 16913129596) (lf 792728653582860428)) (node (lf 3959857197) (lf 3162371) (lf 3959857197) (lf 3959857197))) (node (node (lf 1302673) (lf 1827023) (lf 1695879) (lf 1302673)) (node (lf 106113677893785) (lf 140202699612375) (lf 131952938975276) (lf 106113677893785)) (node (lf 62126769446957) (lf 9372026984762365821102) (lf 16644833376) (lf 62126769446957)) (node (lf 4362592287) (lf 3490073) (lf 4362592287) (lf 4362592287))) (node (node (lf 46732801155093) (lf 1531274456545656852) (lf 105563317338136) (lf 46732801155093)) (node (lf 95119098552483) (lf 1925351) (lf 105565599039546) (lf 95119098552483)) (node (lf 132504104607913) (lf 140754200363192) (lf 132504104607913) (lf 132504104607913)) (node (lf 1153027620231053472) (lf 3522881) (lf 1153027620231053472) (lf 1153027620231053472))) (node (node (lf 101715094446217) (lf 136904298930389) (lf 116558702215196) (lf 101715094446217)) (node (lf 1333091880732491784) (lf 136904835915977) (lf 14227767363) (lf 1333091880732491784)) (node (lf 136901614280873) (lf 140754603065534) (lf 136901614280873) (lf 136901614280873)) (node (lf 1477224663142154248) (lf 3514795) (lf 1477224663142154248) (lf 1477224663142154248))))))
set_option maxRecDepth 524288 in
private def p1191667 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x6ec2fc814303aa11641ec83dd07760f9c1fe85f9013218cc13d84d10b4210aa319c4cb0b4210422fcc4d70b42162222ec4d30b42110222cc4cf0b4210e20d2c393070a0e540dd852f0a76150c2a585510176050c1ba81d5062e0f641ed83dd07760f141f383b307fa0d1404c834b0662144c12181f305fe17e2052c3e707fa026203cc1a50bae01e40cc845880f3029403c426b85f60d7a052c1bb06e20e541c283930c660f641ee83bb07ce0ff4052425781760262052c52f0a76150c2a8827b01760264289407980f2029209dc0d502dd029622c819908b901e61b88395070a0e4c03c84e88133009412285dd0402095c1674079837618cc1ec83bb027614ec2a1854b017607cc03c805301320284052826a827706ec31983db076613142a185130aa20dd409d8245062e0d2a319c199097612fc05d814303a918c62d084348c5f0634316c5a10b0d175e1b8838509d1137e0f9820a80f3175c03c43a7804a07fa18cc1b90701069623b81a50982130c18c84ac834b0e9c27281a509110e9e1d381a509bd18ae06d82ea89bf11e418c848a874f137c18c84e6846f08dc1d381e28c5304fc1a544778c5211cc0cc84768c53066c0d684aa8c4f0e4c308c2fb06b90c661cb837085af0c6410d415785ba0dec16b414b8296055c0c74603863612820c7c1c1031e01222afc0dd08e10c8609083210445111623e855e88831114002443f889e001221ec429000910e622080048857110c002441b8856001220cc4530009104e2168004882310ec00243ff887e088a1f5c43d0009003e007800487c30074002423d887200120fac23d03e907de11e81f683e310fc00241e3846e078c0f8403b883600ea1e4c3e107910f9e20c83e687d30ffc1f543b3882610421aac41307d100ee1d9803a867b18441aa42c584f61672013c011004d07c600a81f084a70e64301402d802e00b211dc23b04a5094611d825080eb006403a424184820cf207ac01b01e908fe11f82c48677090419d433f84820cfa163c23f058d0b0e11f82c2805f005c01740a5847e0292050c0190141189615e82d8874303c41d0415b85760e0a04fc04f013d05360ad814d009117a61488380846708c41198120810f014c0b585e9010d188e06e84568c430c341bf461f838a06421d0c3a10075187619882f88c370a4c0c94619838a077a30bc44700090d561a9835504620c34111422d845a08a410446158036007417c4613857a09a2127c21f049d1846120823b06a5183e122834a8847037c085811e873f108c1b4400188360e7c000460d85120c2401582128c1706ac27e460981ba03fa103c26d040e09c2303c05300f9181614e825a8c070c1414283648bf3084417c801f0bf1180606e816c8bff079c17445fd873a17ee13b83608bf303b407e418f8112063a212c15702960122203c369084a101a1e0c3fb0be10eee20c83ba875f0ebc1e045f780ce05c2201c2ff06b90f1e019812287530ea41eb43ab87560f1a1d4c3a908050f1620c83c48beb0e4c2b645f3872a150a2b3c0ff03aa159c1e245f1848a0b3a2bac5750bc517be03e83bd878e104c1de45ed8b2e0f0a2f5c1e705e117a600f80fe8bcf02ec03c45e584fa0d8a2f1c1e704bd178613e83608bbf02cc2eec02500f9176e14383608bb3017c12e45d780de16721dfc3ff077d17561d5840705d507fe12281fe8807100c17545d385c200122e8c1c706fd091e18f8147864a088a066c147048e0d2a063c0c7007e0332052c0a5052a0b121f8c41907e1173e0d884708b9b042c0c845cb857e0a5a2e4c31706e9171e1c5836e80d3039403481748b8b15040d784ba8b87072c0e680488b830e242dfc2bd070116f6156838906e116ee0858194838701942d441c18382070a2dcc149009116de15683708abf120c245848d08e60e242af41c9838e072402445b5853a0b3a2d9c39706bd16c62b7825c8b5f0e141ae45ad835611b22d5c1a70356130a2d4c2b304c5169e17182228b4b038c0ba45a3835a123a2d0c0e302dd167e19a837e8b3b07cc137420f841e089a212c4130849166e1408362841f084410781e904a5070e0e180488b33101c20983f2813f04a404f8048884308ec11e821087df0fbc210840c8b2f1084201459581c205ba2c9c2f10b23100c1d4840d0695163e0e281928b1b0c241b142278422083c11381ec810301b4040458b864e0dba2c4c4490009161e22580048aeb0b3c2ba83ee8b07160c0b64585886600122c1c3cd0756101c176458188620012177c3f30756101c17741838312060c27c457f8882145c024457d886e0012202c419080910d621a800482bf057c083441d845a07aa1f6c27506c10ed6068816e843700ec10d83b5083a0fb22afc36f06e20c8c2af457b85660dc22bcc3dd07fb0ffc1fe457785060d8a2bac42107f115ce0c8857181a60012050c0a100e90f461d783d08adf0eb41e743b780ce05d21d3c3e300760e9c1db43f584b6014c0b843ad875a0fd22b6c307084d107e210841e8ad70a0c1b0442782fe0d7a1e9c42707a515a6183835e8acf10641ec456585d6158e1e685618826101a1efc3af07bd157e15282af04450ae621083ee849f088415c4161849e05841a943a580020e9c1d243cb88420f2a2aec0e502dd0e8e0f3825887430ed41d183a101de00022adc2a9056a088a2acc1990981) (ReplayFast.packedGroup 6 0x22c0a6832082531734019810b02520f1e06881228253000c18b86830b76028c0a681290092054c085814b026e06e4307867d078e1a1402984f108b613ca307c27503d5116e22d83d907b60eec1d986890c1e19fa344c4a108d61984286445b88b60752343c1ab09251a160018683013e00cc045809d0562169a279c54109a606ac279467f8cfe144222dc0bb0b5a116a341c0330d03042c068811e8cff132c0d584ea85df050c1774033811600ca33ec08b05660dd4321c32b0c8500ce01985a6864304841948320878f038c1db41eb8116025433e85a683a304a40a581d0812b042c13281eb04c202540ca41eb821607ac11780d1078d19f60f482b104c119be0bf864a8c8f0e14312c64706dd17b6260838f098913f627e838f09e517ae00184108117022c2dd42e780be0b9c0b6441f80be096a09ec1e7027900be017805086d30a441be42d9883e0da213cc08b0325056e154837081fb0af413c82d8814b144405285410bd6155a052c54f0286009405d8257014a06e419880fd0aae10040ad82cc8bd70e3c29c84218bae0af413b85490cde184a062c5ed0bd5026604c835c80830104062413d81b604f2062c01d0189071e11081c68743004c1d0420f8842083a026c38d009900b6182802c846f00743124015802a08da0a3c239028d15ae0c3856a8cf7018c21e4239864608e225ac4b50445147628e822283ef00740fb46798726162a33bc32306dd148629082228ceb159429d424f87b20752126c17f0b2a1062062c24103ee093416d82d5018a093a102c271040a09b2339c019003a09ba0fac01d03e919c615a8372829f076c0ee814f0ca518be1c0837d026704cc31782408cdf0bd41be426784ce0df220ec37f01530df405482c284cb1074132417380a605ca336c16f01c21602335c54f070a1542334c66509fa0e3427b41d983b204d43294667870a0d7a332c39107361542331c29d04b1198605d85dc8a3f06dc28f447d88fa088a123c51d048d197e002842b07c20064138465d87fe001202ac0dd00aa05b2173c2e704b9196e1ba831705d1174619c85d08cb30ad419283748ca7030c329428d83e60a32329c0bd0091071e14885e9038e0df2259c33506fa02a41bf436384ea0d8a131c27504c510d61dc82b90c090b2e16584aa867b0c1c32942cb82fe131a125c17d086908462cb80b6809b0bec32b404b81760a74165402d850a0e641258211005a012c02684b305b60a4419e4657866a167c17c82e1025e03d2271c27500e90f161e284e281fb0ebc1e480fd00f519560c485e48ca70e341af46518b3217fa327c38d0ad9176e1c785da8ad70e442b540b7863602da07cc0dd01f1166e184859a862b017c3024113862a044a2c6c30105f1159613d858c89cb0c6c30080dd0ac910d61c88360878b0b8421a42cd848a0b3203ac26f00ea09a2053c16b07f501d60538074868f014c272416b878a0eec03e816b01fd0bbe0ea82ef068d193614c85c88c970c041af457986fa0dfc15d81b9059a15e40ea4649848a0d22323c23106e115d605d81d4838f071c12041e185320dc2059c24500b602cc14f857482bb030c0ae81e08c7318e41dc46458552088a28dc1e70a35190e19182228c830c3c196451b80be146a31fc27f06c118f61778344876b0a7c12280b5076918ee1ca85d68c6f0e141bf45db8302176a317c30d06dd0ef607f83bd00f50ed616783b50695178e1c283608b63050c317441d883a098a263c1ab033a131a255c19d09550bbe1d983da801b05fc2ae400b83ce0bbc2f1400980ba002403e83b907960ae40b6800d0bb10026004800b0b6118c62e6843e8c4b0e641ae82fb060a07da2f7c2770c2516c62d8816c8a3f06a427d451b81ba160a264c245004a0c6c0f382e9099a0802255c1ab035e131c31884aa89670e64125828505b912be02d80b10bb910be1c782770c490cce1c8835e824f132c17f84d4824b049c09280f882ef0ccc1be40fd82ee03f2056c19d03461322039c0ad00e601ea10dc4b3085e12bc10d45178a3e088a14dc517044508e6193832b0a36088a05bc0dd05d5008601080b700f908d611a8239069101e603c84a50536128a24bc49704450a6e1b88385094d059e2cb82ec808f0a6c12d403f808e00fc0b3459385c2161a276c4ed044513962f78608899b165c1f2441787720ae42f14415899a088a1f3c30d04810efe05d80b10905095e0a180bb04ae0752052c2450692105c2078415075e02921dac3fd0829095e1ee83fd07b20f9c1dd8256827b04f418e82450b2507fe13d82ff06c501e603c84e50aa618dc1da846d0a5a037429c805f02da0f342b081fe87570c1422e41ff8a9217e417685108173017c0b683cf079a0efc1f483ab017200942ee80fb03fe02b4078823685db079c1764639879618021dac4fb09b605f41da843e8c6f154c27d83910aad139603c84e506e213e41c585548173008405c807c8c5f009407f45598b4a161a272c07909c9051e25a8147097d13961b88459872e0e1427e407980f213940cb807909ca156403c84d903a618ba03cc07908b2065c27345d784ee0d7222cc1970bad01e603c84588c6b0c742f54633803e089a2fcc2ff08bb09ec1ae44598a920b8421f41a58a8209dc29c409985f6152203cc0790bae02641b8838508dd02661b88393072a06941ac845d0176)) (q (ReplayFast.packedGroup 6 0xebc1aa807102d9042e160827f04c6029401886750aae144c1c984590cd6091405d812907e60fc42b083fb021617fa13fc0a5006203641c28539074a152206cc54b074a14ea052c0a504fe0362166c39d0722150a13fc0a5059a0e44169827f00be06ac33484e509250b4e1668391014a1a1c0d582b10cd10b3616480a506ce00c4253854b0a7607fc28984f3014f14ec2a5807709c60d8c0f782fb0aa2037418d83a7099a0baa052c03105820b341c28391071a13ec25285390a9219ac05d81ff028602942888263004a09d405382bb04da037403783bc859b0b0401884a70aae0e4c22c866b0176152c29d81a9028607fc2468513004a0b3428d852e859b09d41a385a881b303641c881ab09f9036616083670a860e7406c42c1858217cc2ab42c1870a0e3c2a0427f835613ba131c52f070a14b2111c2a9023d08461b8853883c70a1429e41df81ba0bac18b836d0a71075e2b1851109d60bac18b85c6839309d413f8530834300cc209419f8066106204dc09b0ab501fe04d807e8067026c0194029813600a20a9c09b0c85053604d8152823f026c11140d78136170a067c09b0299012604d8048806300c40c28137019e11441c2864706e2035c25681b309ea11e415482f081af0e141b88647034e06a423982a9097a0b7c25a40cf826e00c40c2816901d2047c056c3c5032e02b427d407188b607ec06b8071019e078a08fc09b026e00c40c280e903ea00cc08f8135813600cc21f411f835615f2089c539035613c2074c09b070a191c1b8836f064e0c8c32280b901d212140d484f481d30e141b7831706e2191c18085f90c760d7413a82b7057e0df419880e9035213ac1f184ee81d3121c23d848308fe091409483ef068502e624081a909e1024e15483230a4100c603b81690172062c0188093072203a40d181b5078a07141bf84bd066e0ce417081110c3d03a60498391094a130c29c819f036615241e285f9038a14441bf833701d1024e26281b50aad00c605c8093078a068c0d08031091503a606e851b0a5a04d416940318136152403b81690316155c22781df03ae07241c885d102d20b84018811301d2047a0efc1df0aad024e03b81690316024c0e2813788a6174c2a5409380ee05a40c580b90b9a13b40ef81b7083601dc0b4818b07220e0415d837f0662173416080190826185c21583350b7e0b142c484410bd609142c780930c3204dc1a482110819024e055809301220b3413183f908720ae418a42c1872214620efc09b07220e04252844f0a7216fc16085490a8210942e885f903be1444329848b00b218e42ef44f3846614ba14ac4ed07220e042798295032513ce1bf85cd09e606dc28f851907fe0cdc30b451f88fa0cdc24245198702173404d8617085617441608653084a1862279c517066e1522276c5cd083111462d584fb036a12b20fac51f091606ac23c40d98c16155a05cc07702d2062c1cb8371053202e406c83c5033e068424784730af612dc0e3c0dd03e9036605c807702d2062c1cb836f0c4a0dc406c81c5013618842f4822281b30dc414c84a7098a03640d9848d0af607d429740b9813601dc0b4818b072e0dbc3128371064e0c8c05c8451078a088c0d082a5038e0aa4238847f0a3612042fc847a88a307142f485cd0cb902e629082a1094e11442a185510a420374152854b0a7614bc2fc80b90a25137e1b8862506de0254150847d064611ca22dc05f0bcd10be15282af0a39108e0cb83c483eb017c0fa841e880f126424a84a50c060f8e3288128878f125409481e707e6158432d43a586020d8a1ccc1f300e90cee18082ff09290c860ec83c485e30b7c27642d384ea098c130805303ca160a158c4f101ba139418d805305d60f1c13142a783420f12119c0dd00be146c0b685110a120f3c1d6860483eb15bc0b6414b829614320f8c4c106e20aac15086770a39076604d80330b0d0746198863c8383148c28d8506834b06a4244418f8a4a146c284415d835212020abc1a50aa5053e1cc80988297146c29441358a5a122c15882a70a2d04a60f385d882430c040c485768217193416740df83ca0832067c3a507c5030e18d809e814f02ec0a18025014e0b3204fc29d080e17fa04dc51905c207c204ac3950b6d022e122859080ff05740e0814e80d70a1413b81f480a309141a1403f82fe1652019c2e10053022c10f80950006042c019803f0296187c2118121023e08cc18b832904560354071833b00fe07040618051013a014c0358029094e135430083cd0ac20bc429381e70a1501fe08580330006052c08f80e3019e022c090822b046602540ec8135031e194c028809d00fe01aa01fc08b0006042c01985cd0d02027c01f80df0252048c044809a807f127c01f83210a8900fe07b808b02a60254001810b00660d0416980e3023e048c09b803f062e08c4115817502de06440ca809100c607440c684f508d2149c217859705d2079c28581570a7a0a7416c442f83720f5c2ba853d085e14ca169c15309ea06ac26a408b8116169a168c2d105a60df21e1c3c301fd055e1428156878f0a6420341538116054c32183c6813708c404d43c785c215220f5c27b09bd054e0858033078d025617080948253000c21181530b7102562a38095050207aa04ac12904fe0252094c12905060252190c10b0322065405180330006) (ReplayFast.packedGroup 6 0x4e0d580fb017206a40d3800703ea1294288801300760172009c24501ba050c0f382ed081610241ef83c907d203e430481fb02f203c40118013002900ee07d80610171009e0d580fb017206a40d38197078a001c25281430a2211440fa82e104fa0b0406e802700760d5c030805d05da102c1ef83d1079205b404380f9015605e40ea406184fa015a01dc1ab01ba14440fa827d0076017402bc06504c900ee12281e705da102420283e9081e07ec095814a804f03d40978630800f09f41c286270b5e191c1b78371004e001c24384bf055208e2013c47104c6123a003c31702860374175840b080a165c1ef83d10792103c0b680f9000e009c179837c804f0af415f801182c612ea003c14300120f0c1a580cd068a08d40088007048a009c09283b102f200ec009c0af03a90006089849f026e02e407d827d09ea03740fc8009035606a40d38549090a0e142d7836f038602540a383170a4e14f42a282eb0286102c20283d10792103c0b680f901fe033402b80610026009c1d8850101de0002096c1ab0a91044e09b80fb017209f417f81f30b5e01340a68113025a124c27d84f709fa0ac418d80b700ba101414e839e829b07cc17f827d05f204b41bb8268822704dc05c80fb04fa0bfc2d78112825b0bfc13e835c822707d422880ad0356053407a812d025e064205cc53305be044c05c83850c8e088c1b840fb801205a422f818b08ca03ec13a827b08c611842d68009070a188c0c7c2ed03ce10241d6816b83c2096207dc5e301f5058e191811e82b309dc15e863b01b20bd4309414b828619220a2c2a90a4104ae0f7861c82530b842be410b835604d207dc00901f5024e1b8862506de123404984c481f716b422f40e986560ad41ba40d987120df2056c1690159029e27c81ab014e13e202ec4ef035614b2004c00900ba151a05ec1ab014f06a40d38197091213041e2814d0b0d01fe15482b50a3901c61c3837080bb00242c94059871615ea02ac33505fa0d42027c01503f901260fb82688083010402440318aae14bc2a8810b0a8500260188009009e015402c85fb0a7901662998055809e00c4004835f06020bfc02a85fb07da063c24e4055806200241af830105fe0bec02a80590382101a02cc0310012013c0e4836080ab01dc018800906be0c0417f836106de18941b880550516025415081c102510156018800906be0c0402c404f80aa01c4018800901b201742a5804f0592029c1f68569017a15240d181b7036a0f1424281c500fe076c00181510b0102f627b84fb018613ba027c031001201c42a5835f09ea15240d183c5038a0dfc0ed834f001200c4038854b09ea15240d183c5038a07740ed804f06fe04ac0b18241043e0a52053c4f10a72068c0db81b5078a120425c81c507020dfc0ed81dd0256056405e824104420b0a02ec05d01b20154018800906c20d7c285827b0a4e14e414e8309014d036602a80e900120dbc18b80d907c6149a074c03100120d8413a853281b3002402a803106be017406c83090a15036600483710532029e29381c7093d0176018800906c20a0406c4055806200241af82ff05f60c0407480a700ba101c1648025029608cc296831b00a9017605380e9006200241af836f062e017418083e309310176004836f062e00c41af80e9014e0bfc17d80250296146c02ac51509fe0374175840b07a20ebc1e4816d00aa03fc07d805d028a01cc1d040a7806200241af8301059203a41b0827500b2029c29c81a3036e06d41e28113097212040e281dd052a0e0405e821d0585029e004803106be0c042ab80a7094d01661b7862506e215ec18b82a500b204a6238849703660c8c247405981ba0bac20583d102da016424040e9806200241af82ff05f601c419d85130a1a037406c850500be13940eb816c81b300c4004836104ea141a038c071006200241b081ab02ae00c400480710356069c0d480d906de0dc418b8299025203a429282ad08fd04a60048371035201c4018835f02520c2428482ad08f504a6004803106be069c03881a906e205ac0a383610252078c18541298062002403881ab034e06a406c835f05fe04a20b5c543055a123206cc63f088a15ec2a040a586e20c8c154829a80e301c40d58549014a0364004807106de0dc418b82990a4e03a6328841e814b074c0b581a7035600c4004835f014a0c2428880e9096105ae038854a814b01c4164803100120d7c2a580a5061603640d581a7028e14b411984a4828f0d041b78371069a0c7c1b48146814b01c4018800906c209ec1408527093e017c0d580dd02da0f3c1e683ad0ac2096c14c81de80e300c4004835f06020bec17f80d9014a0364018800906c20d7c18082ff00e206ac0d381a9025205ac2528499091e11c41e3864706de098e1548323092d05ae12280bb028600942bc816b0662103c3244129892a141428880dd00be18041b783cd062e175206cc03100120d840e98275022615ec05c40a582961282038c4a70a26146c29782750a75002603880a500120b3427e40a589ea0e442a5400980e219a400480a500620c0406c8129072213c42778565018613aa094c52f0cea042e061851281b303641b1839109e101c60d58009814a00c4160827f04c6017c085833d070a0e44335844d0a0613ec29c80bb0aca002428882450252079c1fb83f307a2))) (q (q (ReplayFast.packedGroup 6 0x3e00781b901721364010c385008d003e0dd80390372003c05c802104aa074c03b83c502da0e1424481ad098201e63168069031900e60dd8038809715642c380e3012e0dd403c81530122172a01cc3c5037202e40258385037200e2010c3890b8216dc01084810336138205cc00f037206ec2738191089e15c204ec3250ce102261c2864706de0c3420a404786fe0dc42f48625008e0dba025c37f06e218941b782a9008f0c3408f40398322034c2c34037864a043201ac3850c8e0dbc3108414804314e41c4862506de0dc40c88311038d003e00783670245003e0d9800f0372086410b8215007200dc01a81af043617341f5400f835e06e40a6800f037206c40b5400f80ee06e40c980a1037e06f40c882330212043c2e6808904f2088c0d781b1032e003c0ba8119017205c41f0829d059206e412a81d300ee001400b803d07fe032c04e802106320dfc15d82c30096011c1fc8051082100861f0838d06ae0d642c4822d09921042007c19700ee028414e823d03b2003c002801707fe0894010842b07c2014c12a80470822105c330404784f60b14113830504810086029829d07060dfc15d838d0096162420083f9075e0ae416c8021008e0b5a119c1b9032206bc069858082d706bc0b58472844706e40d781b1029a088c2e680130856173409a8440844712ec25c85ed0b7d065e0668197002504d61c785be8077015c09a803a81a3034430b402d84a605fc0164211891203941db402380460eda0ffc03f087107f61ca81c5038107ee13880a1052d067e0a284a480f7067c03d41b7836206bc0db817f0199048e09184c6818b036c06241ef80b6079c25783b90572097201dc1d3007501ae035823683c7181c0ba41e1850a100a0efc30f05c907761e582b905cd076e0bf81af036902361508163065a0c4404641d782a612c20e1c37103860dba0e4c2ab06560dca0e3c2a1023d07161ca81a9034e137a0e1c323054211f20e0c157035a16dc23a415789520dbc195832306e20a8420a414f8592055c0a7402d850a08dc016402980521212062c0c50b61048e02b81ab01f10436155836c813706c42424097812e0aa404d8153021a048a0dbc1af036212ac06681b58aba19b207cc1b101f211d209ac135091506ce0ce83c480930a3c02441a3807e17d42c4419f8776093a066c0cd08e1065e01f800d0b01002600484a2831f0dc433b807e83070c2422e40318062097a0b6c3710c4a05b20bcc05d090505b630d82b682d7173420d4087810e0dba0aec143075207520a6c4ed0989052e0cf84c4828f00fc2204145807e10fa09bc1b1035a130a096c553035e1302095c48b035e11ca094c31d048a18a2092c1ad0911022e18e813f011618d2046c191011a0652089c55301df06c4077848881ff0b7c2a340fd897a168430b408d8146023207dc0330b1103e6019858481eb0e4c32c837106de0aa418f841481bb018c06e40f18352133a077c1af0982067419040e1897a169430b40dd830205c2066c1a1091d02961b7832b014902e60718586816f079c25840af834e06a424684c5032e067c27440ab86de0cac1918371054a047a041c017010500a625e80290c2d029e0708438813306a40d884da810f0c7c1114075863e0512032c15d09a100ae0158061895206b423a405d8066110202cc23f04e1015e2d584db035e12a2028c1e70572096201dc4c7015a136a018c3f1078100ae0d481a708e5009e019842a804703842c340098b2a161a000c0010012151a009c0130981005615f83828027076424440098b26000600080150046004c004827d0a65008e0188009801211a4009c023030e178400980230ad600ac18082fb05fe00ec14380270a6a141c291849b03ce02dc20483ad04b20a742984027804e14e201dc0230063061c1b0402b8046061c1998012804f008c0c380130ad60d9c2d9864b05fe141c24d852303ce03741768409075a096414c82108047004c004802700460fb4231833306020bfc311846105da079c20483ad02d611b41f684630bfa198c2334023804e0024009818508ae00ac236802305f60bfc2358461063602dc202840f03460f140e285bf06fe119c198805080470024015846d030a188c01385f906ba175c230827508ce118c14e802305d900ae00481850c46009c00985f908c200c4015835b001201d402c82f508aa18dc0e282a6806300242d782750057063c231402780121192009c0090a76004c13e846e802700240098360804716641d1401580020e442a5800900020e441cb839b073a00542378289050600c200ac0010cca0e741c8854307220e5c0048013002a155c0db81ff0046144c2468057018614ba011c39108dd00561c8853a8027061c2374007885e0dd2000c0a7026e0024000800709ea14cc234818904fa178c096400780020024180800708be060c2f284f0800f00041808137001206ac05c800700261954236401380120e1433385af06de0dc40c48275062e0a6423084630ca20e8a003c301001209ec0f985af08da0624015859b044d000600384f5000204dc07d80b904fa06ac0d38549070a16bc0a3830a800f04a4000813701f602e413e81ab0352069c00380130a9e0e3404c4013835603ec05c81a9034e065c1e28007089e07d413e80270026150415e85bf01820b6c1be80d701fa092419b82a30a2d) (ReplayFast.packedGroup 6 0x7142388473077e19e4243855f02b90056008802700120e141b7831706e2191c002800f078a11dc0cc819b0cf20c8c0848471090e11f41df8143052207540e8837c802700440138009000a003c0e980770026124423a81fd035a134c254867909ae062c12b81270ccd004e008802700120e141b7831706e20a643238005001e095403b802103960054009802d077e0adc110829105260df40ca833101a6044433c811b07ce05d417f82f700a614d424d814305de075412183d707b20ae41dd825f012601f2016c38506de0dc4323802d0119004e1c285f900260eac15b82910c5d00560138009004200441c2836f06e2191c002825503a601dc00a802f056e0a2c14885af06fa0d34179830a805f01dc0e98255004e001400480110042005408f806a802b072c1c2836f06e2191c00980c7056e08841488293032a043c06980d7022219e408e811704a200ba009c385006e056406c4011804e00241c2837105520dbc32380f280130014013800f0946002424480b100b606b42608041008e153414f814303aa0f5c15c825a8013000429b802706ce001426c825500ee00241e2819900961302004c08f0026009c26c85bd0a7e02ec00284a300721534007814303aa0f5c2cb82b903a6002414c8077031a0fd2004c5c90c5500160138005070a0dc414c800902d206a40d381c5002211cc24183bf0cf2121c032818308f617c40f38030802307140d3838506de0dc432382a9002200540c181630971005605d83710552069c02f829906de058c00a403180660fe200ac1d7096a0c7c25f80b7006100260138005001200541c280350612109c2684035870a095403b8035022a19e4006815709ae134c26580b308e900d61c2836f06e2191c030864f02fe178c196828b061a0b4200ac38503060dbc00a81c109a6132c23a81ad095219e405984d6802b00fc33781de8013009c002838506e2025415480090612060c2138035011202a2004c027000a0e141b882a906de191c0b18027000a0254004838506e20aa404a80f509a6022426584a909ae02ec122813f0af100260bf803f028e05bc0da81a3082203540454005817a13640028489035a130412a807700d1001629b802709b2023c00281d300ee0024260801301ca063c074801506f600ec1b583230a3a0a5c05080a3040e08140e7812f009d00ee26c80e50075005607484d901ca00e4024807f0a3a0dd415f8101002a0a5c0f980a107ce081c1028131009f0524081404989b20394191803b86ea03fc26c4009804e16f429f80390a9a02ec07b84d900120014007813f03aa0f641dd809d018a021c1ba4005817a009c12a807709b200ec1e281990336130424480e50b7a14dc2258175000a025c1ba8153057e0b84024403b804e143c01d8489008e06b4260804101661532020c3870b1500ee013850f001e023c2de8071002614fc2a6813f017607541ed83b3025100ce2cb81dd05d1009e013803b004e048a014c2bf04d9009e0138553009e051429c854f094a050c00782550196150405d82570a22152413d82ff0b3a07cc037863300f5009e0ce83c5004e00a4027819d078a03bc0ed81af0362033402081b1001e01dc0198483090e050c2ba83d507a6038c24240338082015413d800f0066017405d829d00e603ec0a1857507ae0f7415c83fd0b6a090c12c860503ca014c0b8835707c20822039c0330bf2185a02ac1af001e01dc2e284bf028615d41ea83d301c612f2014c04f033a0f140778041035e06c41c781e1005101060208027835e06c42408027097101060d781b104aa01040db805502f201cc007848704ae11ea039c03300e5014602883f880ab003c2e284bf04ae12c2027c04f00aa00ee04c803a80ab048c027c0ed009e154c1c6814d094a037c1d58538809f0534077838d01da013c05c830506ba04e419a8615009a12cc1be820305860d4c02a821d0442033c1974139833a0f140d781b10972009c24240b980ee03bc1c6825505161844299404f829a03bc1c6819d078a06bc0d880ed075602e4066814f036204e4241804f08f504e6019805d00e71044027c29d0176003c012815b03ce014c0ba80d500a2159c1dc83e5028204e4039804e829f06bc25e40ed81da053c2a940ed83a606c40d7819d078a03bc076802882b702ec21a85dc829b193c08941358a9614ec13d839882670dc40e483230542148208fc50703de126a08cc03f03be0dba06cc38f057a170409980d8806f00dc15e8177023e0a841b8410f8006197a086c01d0bdd040615f81fa81ff05d404b858681e70c3c08f40c584aa01dc08a854706061904115822f04260a34106409d803e04040f1408781fe01fa038c387013a021c038406b871216dc084806b090e03cc23880c508f607842424109871211cc32381c281e70e24337848480d70e242db806b0bde1202076c38f00d6013418383350c2a167c2c6816101e6035c25981ce818b0c7406240e385fe09ec22e81f304de01bc050817b032603b41bc82f881bf0e3407b825500ee152430880b90515032e1c7842081730e3430882fb066a099c32b4041826a0e3c2eb8277057a17bc0e681cb06fa007417a8040801f003c22981b9037615cc2744093803e037a048c1990336024a007c001001d011e244853f035a0e240f84039870e0dc41b782a9048d00d61c2815b0069)) (q (ReplayFast.packedGroup 6 0x112c00e801904ea09ba000c003008a010c01e857f0002002421580030afa0014009843c8013112c0018391083100060018009087a112c007818100021612009c44b003a006400f400f8006002421e844b0bc210aa004c003082610ac0098003007a0114021857f089600240f680170822008400785888043000c01484410a3616140f38025048a08041f2813b02cd005e225827b0041004e001842b007a0114021857f000a15f420980290896002400e801702fa16140f6851b082209ec0098226804300a42258009007a007400b83650027082c182823a801f09ac010400d8ba60082005c58d00410026004844b001609dc221400b8012004c11582310896000c005857d08320e3c16e800f001a10e2007c013045e08c4130400d8012000c20c844b000a10a42ed80c1004e10ca005c043043a0024009822b0462112c1ce82d5005a19cc1634009802608ac117844b003a005c004843b041609ec2214009802608bc118844b008a010c01e8009001e15fa004c0090006110400983170896001421b800d089200441928329085a039c227843101b6146c14e8433001605f40b9400d8026000c2208009001a113c19584310896001421b8397027a10b40c2864b0041003618b809e8013112c214803b0852000c2208023085a00ac21c800d0876002401c8452801b004c115822f0896007400b828904150026001857d083210a40098317089607e40188449001a050c1da841b007e060433d80088057004c11782310896003e00784428047112c0228043007a008c2bf81210041008e2258011043e011400e801b006a008c22580110312087c10e8045072200e401780368047000c2208013045608bc225860d087600442248189043e087402280150602106412080230186113a009c44b000600cc009842d005615f40038429002a011e18080208047178c13e8022802b112c0c480030832011401e801b002e041c082866702ca039400a40078006001c20c402b8056110a020c01b002e112c0c2810702a204140018391084e03aa01ac33f0b1a111a015c013085a112c0c2802b07220084017c64b089500ae014821d0086007400c80588053110c0158452802700cc2258003006a15f420c8013005210a402085db005d010622580030afa00a42148289007a007400b820f08960bfc010402988960114021803d003a005c002857f03d20a04105822904c1004e00180350afa007400c8013005200f40228043000a15fc2258275088500a613784428027000c01a84190066112c021803d002e0064214800d0026176c0c08085001219ec0644013806600d40068003006a106410f844b008600f400b801900260e141b682b500520abc06480808027000c01a80130af90036224843b0006112c1438441050610e401f844b000615f406e800d083500fe001802f083100d62258453006a10a401c803b84fa110a01cc44b030e15ac00b8019010a002412580bf00d900de120827d083900d601a843b0886112c00e801904f609ba01ac0770896114c0198449003a000c22185ef09c6110421c84c90b8e113a008c01108a500ce2298031803a112c008804d004100be225864700290046225838d0036005c00180f70ada0c1c017857d000e10a40c48010805f112c183801b002e06140af402d888600ae086844a80530a8415583fe804f06a420d4023870a1072010c02100021352010c547004e13d40108527000a11a40c080dd0045008601480210a9100a62a5838506e2191c1b782a501e5008601384f50052008404d4029804e13d40d780e0804f009c0be85468047008c242402781a205ba011c1ad01f9008603380630a4e0014234401f84fa09ba00ac437002710cc0d5844e80230414083815501d5003e13a8260801b02d414f80510be1002600c8082800f00140048007001e003424c83850c8e0dbc1b88323054a125a006c009000e003c0068385015500360028385014a11fc00680f0801f003c25281b3001e129400481a10b9d003e00781d3015a003c0e981f50012042c007c0070012003c00684da801f001c16580070012003407c40078012001c26c842303b20692003c53700120014295811300ee001c1e2819b001d001e22585d30022001c05082930025001e2c3815305c6001a007c00f0945004e014810104e607da008c5710329003e108852a8013002400785a308e1003e008800f001200ac1c2866f0231004600481370255003e0048125098100260028009001e0e14008857b096d00460028009001e0e1400881a70af6133a008c371056607fc24c400f800a128c29584c1034e008c26c4009825a015c002800f0012123a007c1af033d00260bf816f0bee029a002c005001202bc26e4009800a1554002800909d206742ab819b091a093425380910582003c00880130cd5002600480050aa900260028009091a00542a1829f035a13140d8855700b602c40078679001a154425382570286144c0ea83d707b20f7415c83bb07fa097c03e82cf03ca007c12180050a7607ac2a54015800a002424681ad098a06c42ab8015072a09540e9807700f10056099836e801300142aa8009049a025400880050a86129c2a8800f0027095c2898077026900461c9865906e201d41b74009800a155c0d7814a800b003c013800500120e141b783170022005400981a9034e) (ReplayFast.packedGroup 1 0xd0002004407b80030896011400e801b008e002c189833f008215f400a80070879000600180010856))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1191667 : (runProg 5 (evenMask 217) (s1191667,get4 s1191667 0) p1191667).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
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
  intro h27 h28 h30 h44 h50 h52 h58 h59 h64 h66 h73 h113
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u60 := (R u59 (R u57 (R u27 Z3003 27) 57) 59)
  have u63 := (R u59 (R u57 (R u27 Z3012 27) 57) 59)
  have u51 := (R u59 (R u57 (R u27 Z3014 27) 57) 59)
  have u43 := (R u59 (R u57 (R u27 Z3015 27) 57) 59)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s1191667 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1844 u44 44) u52 52),Z3764,(R (R u1 Z18 1) u5 5)⟩,⟨Z594,Z2263,(R Z3972 u43 43),Z594⟩,⟨Z1010,Z2682,(R Z4093 u51 51),Z1010⟩,⟨Z1436,(R (R Z3260 u123 123) u125 125),Z1436,Z1436⟩⟩,⟨⟨Z158,(R u101 Z1901 101),Z3875,Z158⟩,⟨(R u71 Z742 71),Z2358,Z3995,(R u71 Z742 71)⟩,⟨(R Z1126 u94 94),Z2783,(R Z4131 u63 63),(R Z1126 u94 94)⟩,⟨(R u30 Z1506 30),Z3319,(R u30 Z1506 30),(R u30 Z1506 30)⟩⟩,⟨⟨(R u71 Z321 71),(R u101 (R u71 Z2000 71) 101),Z3922,(R u71 Z321 71)⟩,⟨Z797,Z2427,(R Z4014 u60 60),Z797⟩,⟨Z1199,Z2859,Z4151,Z1199⟩,⟨Z1581,Z3439,Z1581,Z1581⟩⟩,⟨⟨Z460,(R (R Z2164 u105 105) u122 122),Z3948,Z460⟩,⟨Z892,(R u121 (R u113 Z2529 113) 121),(R Z4057 u43 43),Z892⟩,⟨Z1227,(R (R Z3101 u122 122) u123 123),Z1227,Z1227⟩,⟨(R Z1658 u94 94),Z3620,(R Z1658 u94 94),(R Z1658 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1865,Z3782,(R u1 Z38 1)⟩,⟨Z628,Z2269,(R Z3977 u60 60),Z628⟩,⟨Z1051,Z2693,Z4107,Z1051⟩,⟨Z1440,Z3293,Z1440,Z1440⟩⟩,⟨⟨Z185,(R u101 Z1933 101),Z3896,Z185⟩,⟨(R u71 Z751 71),Z2365,Z3999,(R u71 Z751 71)⟩,⟨(R u71 Z1163 71),Z2795,Z4136,(R u71 Z1163 71)⟩,⟨(R u30 Z1512 30),Z3331,(R u30 Z1512 30),(R u30 Z1512 30)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z2052,Z3932,(R u71 (R Z333 u69 69) 71)⟩,⟨Z808,Z2435,Z4019,Z808⟩,⟨Z1209,(R (R Z2884 u52 52) u64 64),(R Z4160 u51 51),Z1209⟩,⟨Z1589,Z3515,Z1589,Z1589⟩⟩,⟨⟨(R (R Z488 u66 66) u73 73),(R (R Z2217 u105 105) u123 123),(R Z3955 u51 51),(R (R Z488 u66 66) u73 73)⟩,⟨(R (R Z914 u66 66) u114 114),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),(R Z4064 u63 63),(R (R Z914 u66 66) u114 114)⟩,⟨Z1288,(R (R (R Z3179 u58 58) u61 61) u64 64),Z1288,Z1288⟩,⟨Z1749,Z3656,Z1749,Z1749⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1869,Z3829,(R u7 (R u1 Z89 1) 7)⟩,⟨Z679,(R u101 Z2304 101),Z3981,Z679⟩,⟨(R Z1072 u69 69),(R u101 Z2736 101),Z4112,(R Z1072 u69 69)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z3297,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩⟩,⟨⟨Z287,(R u101 Z1939 101),Z3902,Z287⟩,⟨Z770,Z2373,Z4005,Z770⟩,⟨(R u71 Z1174 71),Z2806,(R Z4140 u43 43),(R u71 Z1174 71)⟩,⟨(R u30 Z1516 30),Z3351,(R u30 Z1516 30),(R u30 Z1516 30)⟩⟩,⟨⟨Z386,Z2058,(R Z3937 u63 63),Z386⟩,⟨(R u113 (R u65 Z847 65) 113),Z2462,(R Z4026 u43 43),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1219,Z2906,(R Z4164 u63 63),Z1219⟩,⟨(R Z1604 u91 91),Z3570,(R Z1604 u91 91),(R Z1604 u91 91)⟩⟩,⟨⟨(R u27 Z496 27),(R (R Z2222 u105 105) u123 123),Z3960,(R u27 Z496 27)⟩,⟨(R u27 Z922 27),(R (R (R u50 Z2567 50) u52 52) u58 58),(R Z4071 u43 43),(R u27 Z922 27)⟩,⟨(R (R (R Z1337 u89 89) u94 94) u122 122),(R (R (R Z3207 u94 94) u122 122) u125 125),(R (R (R Z1337 u89 89) u94 94) u122 122),(R (R (R Z1337 u89 89) u94 94) u122 122)⟩,⟨(R (R Z1791 u43 43) u51 51),Z3710,(R (R Z1791 u43 43) u51 51),(R (R Z1791 u43 43) u51 51)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u37 Z1880 37),Z3861,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z701 u94 94),Z2329,Z3990,(R Z701 u94 94)⟩,⟨Z1108,Z2755,(R Z4123 u51 51),Z1108⟩,⟨(R u30 Z1502 30),Z3307,(R u30 Z1502 30),(R u30 Z1502 30)⟩⟩,⟨⟨(R u7 Z316 7),(R u37 (R u7 Z1974 7) 37),Z3913,(R u7 Z316 7)⟩,⟨Z776,Z2380,(R Z4009 u43 43),Z776⟩,⟨Z1187,Z2850,(R Z4145 u43 43),Z1187⟩,⟨Z1553,Z3433,Z1553,Z1553⟩⟩,⟨⟨Z452,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3941,Z452⟩,⟨Z875,Z2484,(R Z4031 u60 60),Z875⟩,⟨Z1223,Z3097,Z1223,Z1223⟩,⟨(R Z1653 u94 94),Z3616,(R Z1653 u94 94),(R Z1653 u94 94)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z2256,Z3965,(R (R Z569 u28 28) u44 44)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z2645 u123 123),(R Z4076 u60 60),(R (R Z992 u28 28) u52 52)⟩,⟨(R u59 (R u27 Z1359 27) 59),Z3246,(R u59 (R u27 Z1359 27) 59),(R u59 (R u27 Z1359 27) 59)⟩,⟨Z1818,Z3759,Z1818,Z1818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1849,Z3776,(R u65 Z26 65)⟩,⟨Z596,Z2265,Z3973,Z596⟩,⟨Z1019,Z2683,Z4099,Z1019⟩,⟨Z1437,(R (R Z3263 u123 123) u125 125),Z1437,Z1437⟩⟩,⟨⟨Z160,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3876,Z160⟩,⟨(R u71 Z745 71),Z2359,(R Z3996 u60 60),(R u71 Z745 71)⟩,⟨(R Z1127 u94 94),Z2788,(R Z4132 u43 43),(R Z1127 u94 94)⟩,⟨(R u30 Z1507 30),Z3320,(R u30 Z1507 30),(R u30 Z1507 30)⟩⟩,⟨⟨(R u71 Z327 71),Z2011,(R Z3924 u43 43),(R u71 Z327 71)⟩,⟨Z798,Z2430,Z4015,Z798⟩,⟨Z1200,(R (R Z2880 u52 52) u64 64),(R Z4152 u63 63),Z1200⟩,⟨Z1582,Z3509,Z1582,Z1582⟩⟩,⟨⟨Z478,(R (R Z2166 u105 105) u122 122),Z3951,Z478⟩,⟨Z895,(R u121 (R u113 Z2532 113) 121),(R Z4060 u51 51),Z895⟩,⟨Z1231,(R (R Z3102 u122 122) u123 123),Z1231,Z1231⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3651,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1866,Z3783,(R u1 Z39 1)⟩,⟨Z635,Z2271,Z3978,Z635⟩,⟨Z1054,(R Z2696 u114 114),(R Z4109 u51 51),Z1054⟩,⟨(R Z1441 u91 91),Z3294,(R Z1441 u91 91),(R Z1441 u91 91)⟩⟩,⟨⟨Z187,(R u101 Z1934 101),Z3898,Z187⟩,⟨Z758,Z2369,Z4001,Z758⟩,⟨(R u71 Z1165 71),Z2799,(R Z4137 u60 60),(R u71 Z1165 71)⟩,⟨(R u30 Z1513 30),Z3335,(R u30 Z1513 30),(R u30 Z1513 30)⟩⟩,⟨⟨(R u71 Z365 71),Z2054,(R Z3934 u60 60),(R u71 Z365 71)⟩,⟨Z809,(R (R Z2458 u44 44) u64 64),Z4022,Z809⟩,⟨Z1210,(R (R Z2885 u52 52) u64 64),(R (R Z4161 u51 51) u63 63),Z1210⟩,⟨Z1594,Z3564,Z1594,Z1594⟩⟩,⟨⟨(R (R Z490 u66 66) u73 73),(R Z2218 u105 105),Z3956,(R (R Z490 u66 66) u73 73)⟩,⟨(R (R Z915 u66 66) u114 114),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z4067,(R (R Z915 u66 66) u114 114)⟩,⟨(R u30 Z1305 30),Z3198,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z3658,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1870,Z3830,(R u7 (R u1 Z100 1) 7)⟩,⟨Z682,(R u101 Z2311 101),Z3984,Z682⟩,⟨(R Z1075 u69 69),(R u113 (R u101 Z2738 101) 113),(R Z4113 u63 63),(R Z1075 u69 69)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z3301,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩⟩,⟨⟨Z293,(R u101 Z1940 101),Z3904,Z293⟩,⟨Z771,Z2374,Z4006,Z771⟩,⟨(R u71 Z1175 71),Z2834,(R (R Z4142 u43 43) u51 51),(R u71 Z1175 71)⟩,⟨(R u30 Z1517 30),Z3382,(R u30 Z1517 30),(R u30 Z1517 30)⟩⟩,⟨⟨Z440,Z2061,(R Z3938 u63 63),Z440⟩,⟨(R u113 (R u65 Z856 65) 113),Z2473,Z4027,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1220,Z2910,(R Z4165 u60 60),Z1220⟩,⟨Z1606,Z3572,Z1606,Z1606⟩⟩,⟨⟨(R u27 Z499 27),Z2251,Z3961,(R u27 Z499 27)⟩,⟨Z950,(R u113 Z2621 113),Z4072,Z950⟩,⟨(R (R Z1338 u89 89) u122 122),(R (R Z3208 u94 94) u125 125),(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,⟨Z1799,Z3712,Z1799,Z1799⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u37 (R Z1888 u5 5) 37),Z3866,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z702 u94 94),Z2330,(R Z3991 u43 43),(R Z702 u94 94)⟩,⟨Z1109,(R u50 Z2764 50),Z4125,Z1109⟩,⟨(R u30 Z1503 30),Z3308,(R u30 Z1503 30),(R u30 Z1503 30)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u101 (R u71 Z1988 71) 101),Z3916,(R u7 (R Z317 u5 5) 7)⟩,⟨Z777,Z2382,Z4010,Z777⟩,⟨Z1193,Z2853,(R (R Z4146 u43 43) u63 63),Z1193⟩,⟨(R u27 Z1554 27),Z3434,(R u27 Z1554 27),(R u27 Z1554 27)⟩⟩,⟨⟨Z453,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3942,Z453⟩,⟨(R u50 Z877 50),Z2486,Z4032,(R u50 Z877 50)⟩,⟨Z1224,Z3098,Z1224,Z1224⟩,⟨(R Z1654 u94 94),Z3617,(R Z1654 u94 94),(R Z1654 u94 94)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z2257,Z3968,(R (R Z571 u28 28) u44 44)⟩,⟨(R (R Z994 u28 28) u52 52),Z2678,Z4077,(R (R Z994 u28 28) u52 52)⟩,⟨(R (R u27 (R Z1362 u25 25) 27) u28 28),Z3247,(R (R u27 (R Z1362 u25 25) 27) u28 28),(R (R u27 (R Z1362 u25 25) 27) u28 28)⟩,⟨(R (R Z1839 u44 44) u52 52),Z3760,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z1852,Z3778,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,⟨Z597,Z2266,(R Z3975 u51 51),Z597⟩,⟨Z1020,Z2690,Z4105,Z1020⟩,⟨Z1438,Z3291,Z1438,Z1438⟩⟩,⟨⟨Z161,Z1905,Z3877,Z161⟩,⟨(R u71 Z746 71),Z2361,Z3997,(R u71 Z746 71)⟩,⟨(R u7 Z1139 7),Z2793,Z4133,(R u7 Z1139 7)⟩,⟨(R u30 Z1508 30),Z3327,(R u30 Z1508 30),(R u30 Z1508 30)⟩⟩,⟨⟨(R u71 Z328 71),Z2028,Z3926,(R u71 Z328 71)⟩,⟨Z799,Z2432,(R Z4016 u63 63),Z799⟩,⟨Z1201,(R (R Z2881 u52 52) u64 64),(R Z4158 u51 51),Z1201⟩,⟨Z1583,Z3510,Z1583,Z1583⟩⟩,⟨⟨Z479,(R (R Z2167 u105 105) u122 122),(R Z3952 u43 43),Z479⟩,⟨Z901,(R (R u113 (R Z2537 u97 97) 113) u114 114),(R Z4062 u60 60),Z901⟩,⟨Z1232,(R Z3103 u123 123),Z1232,Z1232⟩,⟨Z1712,Z3653,Z1712,Z1712⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1867,Z3827,(R u1 Z45 1)⟩,⟨(R (R Z647 u69 69) u73 73),Z2272,(R Z3979 u63 63),(R (R Z647 u69 69) u73 73)⟩,⟨Z1056,(R u101 Z2729 101),Z4110,Z1056⟩,⟨(R Z1445 u91 91),Z3295,(R Z1445 u91 91),(R Z1445 u91 91)⟩⟩,⟨⟨(R Z188 u66 66),(R u101 Z1936 101),Z3900,(R Z188 u66 66)⟩,⟨Z765,Z2371,Z4002,Z765⟩,⟨(R u71 Z1167 71),(R Z2802 u114 114),Z4138,(R u71 Z1167 71)⟩,⟨(R u30 Z1514 30),Z3337,(R u30 Z1514 30),(R u30 Z1514 30)⟩⟩,⟨⟨(R u71 Z366 71),Z2055,Z3935,(R u71 Z366 71)⟩,⟨Z810,(R (R Z2460 u44 44) u64 64),Z4024,Z810⟩,⟨Z1212,Z2886,(R Z4162 u60 60),Z1212⟩,⟨Z1595,Z3568,Z1595,Z1595⟩⟩,⟨⟨(R (R Z491 u66 66) u73 73),(R (R Z2219 u105 105) u123 123),Z3958,(R (R Z491 u66 66) u73 73)⟩,⟨Z917,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z4069,Z917⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R Z3205 u122 122) u125 125),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z3663,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u37 Z1873 37),Z3831,(R u7 (R u1 Z101 1) 7)⟩,⟨Z685,(R u101 Z2317 101),Z3987,Z685⟩,⟨Z1076,(R u113 (R u101 Z2745 101) 113),Z4114,Z1076⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z3302,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩⟩,⟨⟨(R u7 Z306 7),(R u37 (R u7 Z1962 7) 37),Z3908,(R u7 Z306 7)⟩,⟨Z774,Z2375,Z4007,Z774⟩,⟨Z1177,Z2837,(R Z4143 u43 43),Z1177⟩,⟨(R u30 Z1518 30),Z3384,(R u30 Z1518 30),(R u30 Z1518 30)⟩⟩,⟨⟨Z443,Z2117,Z3939,Z443⟩,⟨Z864,Z2482,(R Z4029 u51 51),Z864⟩,⟨Z1221,Z2911,(R (R Z4166 u60 60) u63 63),Z1221⟩,⟨(R (R Z1631 u28 28) u64 64),Z3614,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z540 u73 73) u91 91),Z2252,Z3962,(R (R Z540 u73 73) u91 91)⟩,⟨(R Z964 u91 91),Z2626,(R Z4074 u51 51),(R Z964 u91 91)⟩,⟨(R (R (R Z1339 u89 89) u94 94) u122 122),(R (R (R Z3209 u94 94) u122 122) u125 125),(R (R (R Z1339 u89 89) u94 94) u122 122),(R (R (R Z1339 u89 89) u94 94) u122 122)⟩,⟨(R Z1813 u97 97),Z3713,(R Z1813 u97 97),(R Z1813 u97 97)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u101 Z1891 101),Z3868,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z704 u94 94),Z2341,Z3992,(R Z704 u94 94)⟩,⟨Z1112,(R u50 Z2766 50),(R Z4127 u60 60),Z1112⟩,⟨(R u30 Z1504 30),Z3309,(R u30 Z1504 30),(R u30 Z1504 30)⟩⟩,⟨⟨(R u71 Z319 71),(R u101 (R u71 Z1997 71) 101),Z3919,(R u71 Z319 71)⟩,⟨Z787,Z2414,(R Z4012 u51 51),Z787⟩,⟨Z1195,Z2855,(R Z4148 u51 51),Z1195⟩,⟨(R u27 Z1558 27),Z3436,(R u27 Z1558 27),(R u27 Z1558 27)⟩⟩,⟨⟨Z454,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3944,Z454⟩,⟨(R u50 Z879 50),Z2487,(R Z4033 u63 63),(R u50 Z879 50)⟩,⟨Z1225,(R (R Z3099 u122 122) u123 123),Z1225,Z1225⟩,⟨(R Z1655 u94 94),Z3618,(R Z1655 u94 94),(R Z1655 u94 94)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z2259,Z3970,(R (R Z572 u28 28) u44 44)⟩,⟨(R (R Z995 u28 28) u52 52),Z2679,(R Z4078 u63 63),(R (R Z995 u28 28) u52 52)⟩,⟨Z1433,(R (R Z3258 u123 123) u125 125),Z1433,Z1433⟩,⟨(R (R Z1842 u44 44) u52 52),Z3762,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z1853,Z3780,(R u1 Z37 1)⟩,⟨Z598,Z2268,Z3976,Z598⟩,⟨Z1021,Z2691,(R Z4106 u43 43),Z1021⟩,⟨Z1439,Z3292,Z1439,Z1439⟩⟩,⟨⟨Z163,(R u101 Z1932 101),Z3881,Z163⟩,⟨(R u71 Z749 71),Z2362,(R Z3998 u63 63),(R u71 Z749 71)⟩,⟨(R u7 Z1148 7),Z2794,(R Z4135 u51 51),(R u7 Z1148 7)⟩,⟨(R u30 Z1511 30),Z3328,(R u30 Z1511 30),(R u30 Z1511 30)⟩⟩,⟨⟨(R u71 Z330 71),Z2031,(R Z3930 u51 51),(R u71 Z330 71)⟩,⟨Z807,Z2434,Z4018,Z807⟩,⟨Z1202,(R Z2883 u64 64),(R (R Z4159 u51 51) u60 60),Z1202⟩,⟨Z1588,Z3512,Z1588,Z1588⟩⟩,⟨⟨Z485,Z2201,Z3953,Z485⟩,⟨(R (R Z913 u66 66) u114 114),(R u50 Z2560 50),Z4063,(R (R Z913 u66 66) u114 114)⟩,⟨Z1233,Z3158,Z1233,Z1233⟩,⟨(R u50 Z1726 50),Z3654,(R u50 Z1726 50),(R u50 Z1726 50)⟩⟩⟩,⟨⟨⟨Z88,Z1868,Z3828,Z88⟩,⟨Z652,Z2275,Z3980,Z652⟩,⟨Z1058,(R u113 (R u101 Z2732 101) 113),(R Z4111 u60 60),Z1058⟩,⟨(R (R Z1494 u89 89) u94 94),Z3296,(R (R Z1494 u89 89) u94 94),(R (R Z1494 u89 89) u94 94)⟩⟩,⟨⟨(R Z191 u66 66),(R u101 Z1937 101),Z3901,(R Z191 u66 66)⟩,⟨Z768,Z2372,Z4003,Z768⟩,⟨(R u71 Z1172 71),(R Z2804 u114 114),(R Z4139 u63 63),(R u71 Z1172 71)⟩,⟨(R u30 Z1515 30),Z3339,(R u30 Z1515 30),(R u30 Z1515 30)⟩⟩,⟨⟨(R u71 Z368 71),Z2057,Z3936,(R u71 Z368 71)⟩,⟨(R u65 Z840 65),(R (R Z2461 u44 44) u64 64),Z4025,(R u65 Z840 65)⟩,⟨Z1213,Z2892,Z4163,Z1213⟩,⟨(R Z1600 u91 91),Z3569,(R Z1600 u91 91),(R Z1600 u91 91)⟩⟩,⟨⟨Z493,(R (R Z2220 u105 105) u123 123),(R Z3959 u63 63),Z493⟩,⟨(R u27 Z919 27),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z4070,(R u27 Z919 27)⟩,⟨(R (R (R Z1336 u89 89) u94 94) u122 122),(R (R (R Z3206 u94 94) u122 122) u125 125),(R (R (R Z1336 u89 89) u94 94) u122 122),(R (R (R Z1336 u89 89) u94 94) u122 122)⟩,⟨Z1765,Z3708,Z1765,Z1765⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u37 Z1879 37),Z3832,(R u71 (R u65 Z115 65) 71)⟩,⟨Z696,(R (R Z2325 u105 105) u125 125),Z3989,Z696⟩,⟨Z1106,Z2753,Z4115,Z1106⟩,⟨(R u30 Z1501 30),Z3303,(R u30 Z1501 30),(R u30 Z1501 30)⟩⟩,⟨⟨(R u7 Z315 7),(R u37 (R u7 Z1971 7) 37),Z3910,(R u7 Z315 7)⟩,⟨Z775,Z2377,Z4008,Z775⟩,⟨Z1182,Z2843,(R (R Z4144 u43 43) u60 60),Z1182⟩,⟨(R u30 Z1519 30),Z3390,(R u30 Z1519 30),(R u30 Z1519 30)⟩⟩,⟨⟨Z450,Z2135,Z3940,Z450⟩,⟨(R u50 Z873 50),Z2483,Z4030,(R u50 Z873 50)⟩,⟨Z1222,Z3096,(R Z4167 u63 63),Z1222⟩,⟨Z1637,Z3615,Z1637,Z1637⟩⟩,⟨⟨Z546,Z2255,Z3964,Z546⟩,⟨Z970,(R u113 Z2632 113),Z4075,Z970⟩,⟨(R u27 Z1358 27),Z3245,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R Z1814 u97 97),Z3715,(R Z1814 u97 97),(R Z1814 u97 97)⟩⟩⟩,⟨⟨⟨Z141,(R u101 Z1892 101),Z3874,Z141⟩,⟨(R u71 Z739 71),Z2342,(R Z3994 u51 51),(R u71 Z739 71)⟩,⟨(R Z1123 u94 94),Z2781,Z4129,(R Z1123 u94 94)⟩,⟨(R u30 Z1505 30),Z3317,(R u30 Z1505 30),(R u30 Z1505 30)⟩⟩,⟨⟨(R u71 Z320 71),(R u101 (R u71 Z1999 71) 101),Z3920,(R u71 Z320 71)⟩,⟨Z796,Z2420,Z4013,Z796⟩,⟨Z1197,Z2856,(R Z4150 u60 60),Z1197⟩,⟨(R u27 Z1559 27),Z3437,(R u27 Z1559 27),(R u27 Z1559 27)⟩⟩,⟨⟨Z456,(R (R Z2143 u44 44) u58 58),Z3945,Z456⟩,⟨Z891,(R u121 (R u113 Z2525 113) 121),Z4050,Z891⟩,⟨Z1226,(R (R Z3100 u122 122) u123 123),Z1226,Z1226⟩,⟨(R Z1656 u94 94),Z3619,(R Z1656 u94 94),(R Z1656 u94 94)⟩⟩,⟨⟨Z586,Z2261,Z3971,Z586⟩,⟨(R (R Z996 u28 28) u52 52),Z2681,Z4085,(R (R Z996 u28 28) u52 52)⟩,⟨Z1435,(R (R Z3259 u123 123) u125 125),Z1435,Z1435⟩,⟨(R (R Z1843 u44 44) u52 52),Z3763,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1191667 ok1191667)
