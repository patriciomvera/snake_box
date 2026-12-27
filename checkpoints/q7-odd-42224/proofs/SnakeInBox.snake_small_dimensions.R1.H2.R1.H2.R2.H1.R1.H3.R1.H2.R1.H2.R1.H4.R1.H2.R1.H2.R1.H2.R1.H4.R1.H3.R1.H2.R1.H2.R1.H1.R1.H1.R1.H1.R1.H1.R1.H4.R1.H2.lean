import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s1021965 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 15033983072) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8412526040113757855906) (lf 8707854109071898083468) (lf 974903)) (node (lf 918820095555379332) (lf 130303739076749) (lf 14967070875) (lf 17249042656)) (node (lf 17044108140563) (lf 29140413874196) (lf 486444291670442020) (lf 10200743943)) (node (lf 18144022470681) (lf 565315) (lf 68726792478765) (lf 13087604776))) (node (node (node (lf 9463472261) (lf 14227767375) (lf 9463472261) (lf 9463472261)) (lf 6715398561535624495238) (lf 6510223377) (lf 17249018089)) (node (lf 927837191354318982) (lf 16040468655) (lf 51132995575837) (lf 3244301)) (node (lf 17593863929864) (lf 7010591510958326464662) (lf 9076870068535266394278) (lf 1695879)) (node (lf 1008894837687255184) (lf 125908377215173) (lf 139104127393965) (lf 116559775957036))) (node (node (node (lf 1237127) (lf 126458870415456) (lf 1237127) (lf 1237127)) (lf 8560118009301034123400) (lf 50583239802900) (lf 16980599003)) (node (lf 10403094675) (lf 3288670225) (lf 1826911) (lf 3309861)) (node (lf 87421711769747) (lf 1116994424628641944) (lf 7047258185) (lf 102264782405656)) (node (lf 29139809902627) (lf 468418346611163204) (lf 7449976881) (lf 126455917625396))) (node (node (lf 110512261111941) (lf 1053944579064430763) (lf 1843401) (lf 141304224522429)) (node (lf 46732801122309) (lf 3959840803) (lf 9445746397716005126304) (lf 3244363)) (node (lf 8117414157133615939732) (lf 103916399665309) (lf 136904835670185) (lf 102265050841116)) (node (lf 95119098552483) (lf 1053962173398220994) (lf 549504032302579762) (lf 13087752250)))) (node (node (node (node (lf 1597573) (lf 16643981379) (lf 1597573) (lf 1597573)) (lf 30239321546787) (lf 909391) (lf 16712130743)) (node (lf 385041) (lf 8707709974640019669132) (lf 53332555817045) (lf 3195139)) (node (lf 10256632915856606773254) (lf 846777897163571364) (lf 1062977070778040484) (lf 11274616839)) (node (lf 53328528777241) (lf 1614019) (lf 8389501005) (lf 123156577386536))) (node (node (node (lf 10000375941) (lf 15302516836) (lf 10000375941) (lf 10000375941)) (lf 22542605918217) (lf 5704933395) (lf 1153058410315186360)) (node (lf 3288473609) (lf 12819226791) (lf 139103322218715) (lf 3244303)) (node (lf 12416393367) (lf 9076653869361651826838) (lf 9076870067985174806694) (lf 15033491552)) (node (lf 2886000675) (lf 125908377182341) (lf 909419) (lf 136350985551916))) (node (node (node (lf 13745036271621) (lf 136354743648356) (lf 13745036271621) (lf 13745036271621)) (lf 32438747504683) (lf 14832804037) (lf 1135045110511911098)) (node (lf 1220629) (lf 97318524526761) (lf 12913153249393756454942) (lf 3326247)) (node (lf 120409073885339) (lf 67074169126938) (lf 8121032777) (lf 10201194520)) (node (lf 55528894275619) (lf 468418346611163144) (lf 60480119504944) (lf 12214362166))) (node (node (lf 1155085) (lf 59926403964965) (lf 1646745) (lf 1153060609606779068)) (node (lf 117108525670547) (lf 12148170915) (lf 6778806307) (lf 3277139)) (node (lf 2080595991) (lf 139100906021021) (lf 7449976939) (lf 10469629980)) (node (lf 125905692565667) (lf 5436448781) (lf 2056419) (lf 116560715481146)))) (node (node (node (node (lf 1597587) (lf 13422420040) (lf 1597587) (lf 1597587)) (lf 88859811084653856798556166) (lf 1958095) (lf 2039929)) (node (lf 1302673) (lf 7449485359) (lf 51133398294557) (lf 3285391)) (node (lf 12282159251) (lf 846777897163456660) (lf 1892455) (lf 12080701492)) (node (lf 53328528744465) (lf 1613893) (lf 68726792429613) (lf 138549740404776))) (node (node (node (lf 13221666949) (lf 16912449615) (lf 13221666949) (lf 13221666949)) (lf 468400752277372964) (lf 1794259) (lf 8389615707)) (node (lf 10805715081) (lf 1450033) (lf 139103322218701) (lf 3211543)) (node (lf 12416458905) (lf 136901614297269) (lf 57731273498665) (lf 16644104312)) (node (lf 11476967587) (lf 8412670170696942895236) (lf 7449960551) (lf 12080144436))) (node (node (node (lf 22541666230281) (lf 138555109113976) (lf 22541666230281) (lf 22541666230281)) (lf 10994736881380318601250) (lf 1728711) (lf 8389607516)) (node (lf 46732801122323) (lf 1466419) (lf 1843297) (lf 3326251)) (node (lf 51129237020685) (lf 105015911211163) (lf 136904835916005) (lf 125354526933016)) (node (lf 29139809902597) (lf 12175328519692063703106) (lf 974931) (lf 13893025846))) (node (node (lf 42334217805837) (lf 486415151055323148) (lf 16711950537) (lf 7986864223)) (node (lf 99516071190661) (lf 12282388627) (lf 15772475619) (lf 3211615)) (node (lf 10805829783) (lf 139100905906333) (lf 16040960235) (lf 125354795368476)) (node (lf 125905692598437) (lf 7315628109) (lf 1859763) (lf 136351925076026)))) (node (node (node (node (lf 2483101701) (lf 125357748158536) (lf 2483101701) (lf 2483101701)) (lf 100617059377319) (lf 6510223437) (lf 8121139304)) (node (lf 1433735) (lf 495422350444281894) (lf 53332555767837) (lf 3178761)) (node (lf 13745439023113) (lf 64874877435942) (lf 128108608643271) (lf 12483354682)) (node (lf 88521223381137) (lf 55531042086981) (lf 139104127639725) (lf 11543273516))) (node (node (node (lf 188423) (lf 126458065109076) (lf 188423) (lf 188423)) (lf 6789194545579406164104) (lf 51132995624981) (lf 1007675)) (node (lf 1543675923) (lf 3288703017) (lf 121510330736797) (lf 3244315)) (node (lf 32437673631771) (lf 101716973658265) (lf 66527500755017) (lf 92369177608216)) (node (lf 15235113123) (lf 15503794375) (lf 131407344681134) (lf 13893009460))) (node (node (lf 79791760605864921497911300) (lf 129205167038635) (lf 1843413) (lf 141304224768189)) (node (lf 29138736029701) (lf 3557187603) (lf 53332622835744) (lf 3227975)) (node (lf 88521223397525) (lf 9224227824150620029082) (lf 136904835915945) (lf 92369446043676)) (node (lf 55528894341157) (lf 1925327) (lf 1007667) (lf 126456051843126))) (node (node (lf 95118293082253) (lf 130303739125925) (lf 6376087579) (lf 8188182622)) (node (lf 117110136283269) (lf 29140480991253) (lf 59930162274341) (lf 3285391)) (node (lf 14966579355) (lf 105015911309471) (lf 1941613) (lf 94569274638376)) (node (lf 99517413499013) (lf 13758931085) (lf 991351) (lf 1695939))))) (node (node (node (node (node (lf 1106053) (lf 15301640259) (lf 1106053) (lf 1106053)) (lf 8412490009117514285188) (lf 663631) (lf 7986798647)) (node (lf 918828891648401540) (lf 6936768500368374268044) (lf 14698569883) (lf 17249009888)) (node (lf 30238247673875) (lf 3557064724) (lf 486445941139210276) (lf 10201653272)) (node (lf 2214846489) (lf 581699) (lf 8389501029) (lf 109962437656616))) (node (node (node (lf 10000343173) (lf 14228774996) (lf 10000343173) (lf 10000343173)) (lf 8486285992611741450374) (lf 101553310987325458780586000) (lf 141303956185273)) (node (lf 1187857) (lf 11745452199) (lf 68725718556701) (lf 3326221)) (node (lf 84122774184073) (lf 9076653869361651925158) (lf 8781695141208057757862) (lf 14227767303)) (node (lf 1335331) (lf 125907571875973) (lf 1067481769849749676) (lf 123156845821996))) (node (node (node (lf 1368199) (lf 136354475212896) (lf 1368199) (lf 1368199)) (lf 8560118009301034107016) (lf 46734747664404) (lf 16980598971)) (node (lf 14161191059) (lf 401449) (lf 6510338139) (lf 3211559)) (node (lf 102815008792731) (lf 1116994424494424216) (lf 7047258153) (lf 10201096216)) (node (lf 55528088969251) (lf 360328107062231048) (lf 60480388137040) (lf 136351522422836))) (node (node (lf 92919001391241) (lf 1053944579064422562) (lf 2040033) (lf 139104127525053)) (node (lf 86321931657363) (lf 3959840787) (lf 1859683) (lf 3260747)) (node (lf 8117414157133615939724) (lf 139100906021045) (lf 1117020816129196200) (lf 10469531676)) (node (lf 99517145063587) (lf 1679437) (lf 2056439) (lf 109963645616186)))) (node (node (node (node (lf 1204359) (lf 16644595832) (lf 1204359) (lf 1204359)) (lf 30239724216359) (lf 1712335) (lf 2023655)) (node (lf 647185) (lf 8707709976289488437388) (lf 68725987057755) (lf 3227907)) (node (lf 100615582834835) (lf 846777897163571348) (lf 1044961022799544484) (lf 11275395112)) (node (lf 53328528777233) (lf 1630403) (lf 8389500973) (lf 125355600674856))) (node (node (node (lf 11074117765) (lf 15436734566) (lf 11074117765) (lf 11074117765)) (lf 57727112241189) (lf 12470404363979179180050) (lf 2056315)) (node (lf 5435957257) (lf 16040452263) (lf 123709890977949) (lf 3260687)) (node (lf 10805780629) (lf 9076653868811560468630) (lf 1908841) (lf 15301927012)) (node (lf 6644129827) (lf 8412670172896167502018) (lf 7449960495) (lf 138550008840236))) (node (node (node (lf 22541666164741) (lf 138553766936676) (lf 22541666164741) (lf 22541666164741)) (lf 32438613270563) (lf 14295802005) (lf 2072701)) (node (lf 15944596496403) (lf 97318390276241) (lf 15101321435) (lf 3244331)) (node (lf 120409073868947) (lf 67074169061402) (lf 8121032745) (lf 13892780056)) (node (lf 29140078370853) (lf 468418346611146760) (lf 59380607877168) (lf 13087719478))) (node (node (lf 24740152582149) (lf 216197523944275980) (lf 2039961) (lf 1139548160517701820)) (node (lf 117110136283283) (lf 12148170899) (lf 15504023779) (lf 3178845)) (node (lf 6375596059) (lf 103915996946589) (lf 7315742763) (lf 13892812828)) (node (lf 125906229436579) (lf 6241755205) (lf 2056403) (lf 123157785346106)))) (node (node (node (node (lf 1597603) (lf 13893173320) (lf 1597603) (lf 1597603)) (lf 88859811120685952352403462) (lf 1712209) (lf 8121139304)) (node (lf 1433745) (lf 3154468903) (lf 68725718605853) (lf 3293443)) (node (lf 12282224791) (lf 1499191) (lf 61029808136231) (lf 12214255623)) (node (lf 6509830169) (lf 55530505183301) (lf 68726792233005) (lf 98967589650476))) (node (node (node (lf 13221798021) (lf 16913129596) (lf 13221798021) (lf 13221798021)) (lf 468396903785332744) (lf 1728659) (lf 8389615675)) (node (lf 11879456905) (lf 3288719401) (lf 123709890863261) (lf 3277079)) (node (lf 12416393353) (lf 101717107875993) (lf 8121032807) (lf 16912449543)) (node (lf 15235063971) (lf 1630279) (lf 7449960495) (lf 13087703092))) (node (node (lf 40133852274697) (lf 102816082665643) (lf 1728663) (lf 8389492828)) (node (lf 15944596496389) (lf 3691421747) (lf 53332690051153) (lf 3350935)) (node (lf 144131132739452940) (lf 138001528610971) (lf 128108608659657) (lf 126454038577176)) (node (lf 55528894308389) (lf 1695949) (lf 974899) (lf 116560447045686))) (node (node (lf 9887797112474236461060) (lf 486415151055273996) (lf 16711753881) (lf 67078129041502)) (node (lf 99516339626117) (lf 12550824099) (lf 15504007331) (lf 3244383)) (node (lf 12819112095) (lf 851282596235411612) (lf 15906726059) (lf 126454307012636)) (node (lf 99517145063557) (lf 7315496973) (lf 1728691) (lf 138550948364346)))) (node (node (node (node (lf 2483134469) (lf 126457259802696) (lf 2483134469) (lf 2483134469)) (lf 127005875314855) (lf 6510223433) (lf 991336)) (node (lf 1433759) (lf 11879702699) (lf 53332555702301) (lf 3227913)) (node (lf 17593863946260) (lf 64874877435926) (lf 131407143526599) (lf 1105987)) (node (lf 123705863938193) (lf 55531042021381) (lf 139104127590605) (lf 13087637548))) (node (node (node (lf 319495) (lf 136353669906516) (lf 319495) (lf 319495)) (lf 8560118009301034123428) (lf 46734814781461) (lf 8255266875)) (node (lf 1812127763) (lf 26941055115281) (lf 139103053717661) (lf 3277083)) (node (lf 32437539397651) (lf 136901614280873) (lf 66527500754985) (lf 94568200896536)) (node (lf 8338730055520019054755) (lf 8486430125394151096454) (lf 131407076245678) (lf 116560312827956))) (node (node (lf 84122371432581) (lf 102816082649251) (lf 1745097) (lf 139105067180221)) (node (lf 46730922074117) (lf 3959873587) (lf 53332488618016) (lf 3342663)) (node (lf 103914654638229) (lf 9224227824150619963546) (lf 136904835899593) (lf 94568469331996)) (node (lf 55528894275589) (lf 1794243) (lf 811091) (lf 136351656640566))) (node (node (lf 95118293049477) (lf 130303739125901) (lf 4501428942933745877018) (lf 7919747166)) (node (lf 7822122132367603810436) (lf 29140413874196) (lf 486445941139456068) (lf 3252619)) (node (lf 12819095703) (lf 105015844126878) (lf 7315742821) (lf 98967321215016)) (node (lf 125906229502117) (lf 15906611405) (lf 8121147495) (lf 14227767363))))) (node (node (node (node (node (lf 1204357) (lf 15302418532) (lf 1204357) (lf 1204357)) (lf 8412526040113757855876) (lf 647239) (lf 16712130791)) (node (lf 139271) (lf 8707709976289488486564) (lf 9224371956933029675162) (lf 3162371)) (node (lf 30238650343447) (lf 103916265447603) (lf 130307766132963) (lf 10469212167)) (node (lf 6509830175) (lf 680003) (lf 7315693645) (lf 13892911144))) (node (node (node (lf 11074084997) (lf 15033172047) (lf 11074084997) (lf 11074084997)) (lf 8486322024707295297670) (lf 1728595) (lf 17249018041)) (node (lf 1140957193) (lf 12819226795) (lf 105181121531399715726917660) (lf 3162383)) (node (lf 10268893333) (lf 9076653869361651925142) (lf 9076843046387410583718) (lf 14228185172)) (node (lf 2617548835) (lf 125908377247941) (lf 1135037413930401964) (lf 125355869110316))) (node (node (node (lf 1630343) (lf 138553498501216) (lf 1630343) (lf 1630343)) (lf 1400875) (lf 414377900465750036) (lf 16846250171)) (node (lf 10403111059) (lf 3288670225) (lf 6510338079) (lf 3260711)) (node (lf 102814874558611) (lf 1531963) (lf 66527500738601) (lf 13087473688)) (node (lf 29140078338083) (lf 3837283095438648967176) (lf 60480388137008) (lf 138550545711156))) (node (node (lf 7379382255801213173892) (lf 1417261) (lf 1843353) (lf 1153060609606910172)) (node (lf 99516071190675) (lf 12282405043) (lf 6913040483) (lf 3342667)) (node (lf 8117414155484147122316) (lf 103916399599773) (lf 1117020815994978472) (lf 13087506460)) (node (lf 125905424130211) (lf 5436448837) (lf 2023651) (lf 12482895930)))) (node (node (node (node (lf 1335431) (lf 16912449603) (lf 1335431) (lf 1335431)) (lf 56628003282983) (lf 1695943) (lf 16577781943)) (node (lf 385055) (lf 1433647) (lf 53332555816989) (lf 3252619)) (node (lf 12282175639) (lf 828761849185206420) (lf 1062975421309026468) (lf 11543830572)) (node (lf 6509830173) (lf 1728707) (lf 7315497005) (lf 126455112319016))) (node (node (node (lf 13221601413) (lf 16643981391) (lf 13221601413) (lf 13221601413)) (lf 57727112224777) (lf 1745107) (lf 1024123)) (node (lf 2951695242168969035784) (lf 16040583343) (lf 139103053766869) (lf 3293455)) (node (lf 10268876937) (lf 101717107974313) (lf 7047274597) (lf 15436144742)) (node (lf 3615787041520735256611) (lf 7822338331541218279556) (lf 909415) (lf 100067638165556))) (node (node (node (lf 40133852209157) (lf 136354877866086) (lf 40133852209157) (lf 40133852209157)) (lf 58827831877675) (lf 121510330671253) (lf 68727664902236)) (node (lf 29138736029715) (lf 97318457409680) (lf 14967070879) (lf 3260715)) (node (lf 981886983952621714) (lf 549471593488007194) (lf 7047028777) (lf 116558433779736)) (node (lf 24741763391493) (lf 13490495625) (lf 1007735) (lf 109963377180726))) (node (node (lf 24740957921293) (lf 486415151055323172) (lf 16711852233) (lf 1153060608667254972)) (node (lf 86321931657349) (lf 12550856883) (lf 15772459235) (lf 3244381)) (node (lf 6375596055) (lf 139100905971885) (lf 7449960547) (lf 116558702215196)) (node (lf 99517413531813) (lf 7315497029) (lf 2056371) (lf 125356808634426)))) (node (node (node (node (lf 873787397950718084) (lf 116561655005256) (lf 873787397950718084) (lf 873787397950718084)) (lf 100616656707747) (lf 53331750395977) (lf 8121139304)) (node (lf 1695889) (lf 7449468971) (lf 53332555767885) (lf 3326211)) (node (lf 6715326495144419672198) (lf 30239992635415) (lf 4353927054535982596166) (lf 12214919222)) (node (lf 6509830161) (lf 55531042054213) (lf 139104127639781) (lf 100067101294636))) (node (node (node (lf 7231862348606289805445) (lf 123159530176596) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 468400752277372936) (lf 14698569875) (lf 1007723)) (node (lf 11879587985) (lf 3288719401) (lf 139103322218653) (lf 3326231)) (node (lf 6789122479188201341064) (lf 136901614297257) (lf 7047274569) (lf 16912539772)) (node (lf 11476983971) (lf 12027628456416746422278) (lf 7449927727) (lf 109963242962996))) (node (node (lf 40134926016521) (lf 102815948431523) (lf 1630359) (lf 141304224768237)) (node (lf 29139004497941) (lf 3959857203) (lf 53332622934096) (lf 3178821)) (node (lf 414348759850500116) (lf 7010609527555859234970) (lf 128108608659625) (lf 136349643374616)) (node (lf 55528088969221) (lf 1925325) (lf 1007715) (lf 123157516910646))) (node (node (lf 9887797121271134789636) (lf 103915728511147) (lf 6376104027) (lf 8188248174)) (node (lf 117108525670533) (lf 12550824083) (lf 15772442787) (lf 3293535)) (node (lf 10671579287) (lf 1135011022429847708) (lf 16040943787) (lf 136349911810076)) (node (lf 125906229469349) (lf 14832738501) (lf 1126035161941164210) (lf 13422362691)))) (node (node (node (node (lf 4630618117) (lf 136352864600136) (lf 4630618117) (lf 4630618117)) (lf 127005875298467) (lf 53331750363153) (lf 17249018103)) (node (lf 1695903) (lf 11879702695) (lf 68725987057693) (lf 3178765)) (node (lf 13745371906056) (lf 531454995955236886) (lf 127008828350631) (lf 1597575)) (node (lf 1008894837821505688) (lf 97926681079912863791333380) (lf 139104127590573) (lf 109962706092076))) (node (node (node (lf 581639) (lf 138552693194836) (lf 581639) (lf 581639)) (lf 8560081976655523119240) (lf 51132995510293) (lf 8255135803)) (node (lf 3025491222364862709779) (lf 3288703017) (lf 139103053652125) (lf 3326235)) (node (lf 50031738724379) (lf 136901614182553) (lf 57731273269289) (lf 98966247473176)) (node (lf 1351717) (lf 1646665) (lf 7449976937) (lf 123157382692916))) (node (node (lf 92918464454789) (lf 129205167022243) (lf 2040021) (lf 141304224653533)) (node (lf 46732801155093) (lf 3691405347) (lf 17248821469) (lf 3162443)) (node (lf 121506572181645) (lf 9224218816401005428890) (lf 136904835899561) (lf 98966515908636)) (node (lf 88253503491431971867082756) (lf 1925315) (lf 811059) (lf 138550679928886))) (node (node (lf 112710479093893) (lf 130304007577765) (lf 14832853203) (lf 141304224751841)) (node (lf 7822230218758660702340) (lf 3557179428) (lf 486445941139456036) (lf 3187075)) (node (lf 14966841503) (lf 105015575691422) (lf 8389501035) (lf 100066832859176)) (node (lf 125905692565637) (lf 14832738445) (lf 8121147447) (lf 14228676692))))) (node (node (node (node (node (lf 1335429) (lf 15436636262) (lf 1335429) (lf 1335429)) (lf 1368103) (lf 778319) (lf 2040055)) (node (lf 253969) (lf 8707709976289488486540) (lf 1810525) (lf 3187075)) (node (lf 10256524826167014998022) (lf 101716973625493) (lf 1062977070778040516) (lf 10470088732)) (node (lf 2214830105) (lf 811075) (lf 7315693613) (lf 116559507521576))) (node (node (node (lf 13221568645) (lf 15034081376) (lf 13221568645) (lf 13221568645)) (lf 1384489) (lf 6107603027) (lf 16712016057)) (node (lf 5435957261) (lf 16040452267) (lf 105181121517887267174711324) (lf 3211535)) (node (lf 10805780631) (lf 9076626847213796245654) (lf 9076870068535266164902) (lf 15033171975)) (node (lf 2885984291) (lf 125907840311429) (lf 1957999) (lf 126455380754476))) (node (node (node (lf 1122313) (lf 126459138850916) (lf 1122313) (lf 1122313)) (lf 25841543503907) (lf 50583239688212) (lf 16846119099)) (node (lf 7748434236364146507923) (lf 401425) (lf 6376087583) (lf 3309863)) (node (lf 120407060603027) (lf 67074169126954) (lf 57731139051561) (lf 109961363914776)) (node (lf 55528357404707) (lf 468414498119122952) (lf 60480387940400) (lf 102266795671606))) (node (node (lf 7379454313395251101828) (lf 24741897609229) (lf 2040009) (lf 1153060609606910140)) (node (lf 99516339626131) (lf 12550840499) (lf 7181475939) (lf 3211601)) (node (lf 8117414157133615890572) (lf 139100906021037) (lf 1925227) (lf 109961632350236)) (node (lf 99517413499043) (lf 6241787981) (lf 2023603) (lf 13893058618)))) (node (node (node (node (lf 1335443) (lf 16913031292) (lf 1335443) (lf 1335443)) (lf 56628540153895) (lf 1827023) (lf 2023607)) (node (lf 9961593105864873607174) (lf 3288719399) (lf 68725718605909) (lf 3260675)) (node (lf 100615985488019) (lf 846776247694688404) (lf 1062977070777794724) (lf 12080021511)) (node (lf 2214797329) (lf 1859779) (lf 68726792429645) (lf 136350717116456))) (node (node (node (lf 11074183301) (lf 16644694136) (lf 11074183301) (lf 11074183301)) (lf 216195324652584968) (lf 14698586323) (lf 8389615723)) (node (lf 10805715085) (lf 8781505959783715651750) (lf 139103053766813) (lf 3326223)) (node (lf 12416393365) (lf 101717107974297) (lf 57731273498697) (lf 16643981319)) (node (lf 11208532131) (lf 8412634141899923931268) (lf 909359) (lf 102266661453876))) (node (node (node (lf 40134925950981) (lf 138553901154406) (lf 40134925950981) (lf 40134925950981)) (lf 10994736874783114616866) (lf 990909030104334484) (lf 8389607532)) (node (lf 46730922074131) (lf 97318457376912) (lf 1008928926708908190) (lf 3309867)) (node (lf 1286173) (lf 105016045559979) (lf 66527500509225) (lf 123155503644696)) (node (lf 55528357437477) (lf 8560226109437932765320) (lf 974947) (lf 12214460470))) (node (node (lf 24740957888517) (lf 3984712917445207425036) (lf 16711852185) (lf 8255299679)) (node (lf 99516339658901) (lf 12282388643) (lf 15369789603) (lf 3277149)) (node (lf 10805829787) (lf 139100905971869) (lf 7449960491) (lf 123155772080156)) (node (lf 95119098552453) (lf 5167947789) (lf 1859795) (lf 126456320278586)))) (node (node (node (node (lf 1089541) (lf 123158724870216) (lf 1089541) (lf 1089541)) (lf 127004935774371) (lf 5436448841) (lf 991350)) (node (lf 1302663) (lf 7449468967) (lf 68725987057749) (lf 3350935)) (node (lf 1253401) (lf 30239925518358) (lf 4353927054535982596134) (lf 12482723847)) (node (lf 123705863954589) (lf 55530236715013) (lf 130307900350637) (lf 102266124582956))) (node (node (node (lf 73735) (lf 125358553464916) (lf 73735) (lf 73735)) (lf 468400752277356552) (lf 1744981) (lf 1007707)) (node (lf 1204243) (lf 401455) (lf 139103053717709) (lf 3195163)) (node (lf 1269787) (lf 136901614297241) (lf 7047274537) (lf 85772107743256)) (node (lf 15235080355) (lf 12027736546106338197510) (lf 131407411994799) (lf 12080242740))) (node (node (lf 40134926082057) (lf 129204227498147) (lf 1108007568218308758) (lf 141304224768221)) (node (lf 46731190542357) (lf 3557187619) (lf 53332622934048) (lf 3211591)) (node (lf 414348759850450956) (lf 9224227824150620029098) (lf 136904835915977) (lf 138548666662936)) (node (lf 29140078338053) (lf 1794255) (lf 1007699) (lf 125356540198966))) (node (node (lf 86321394720901) (lf 95119232770189) (lf 6241869851) (lf 8188248158)) (node (lf 117110136348821) (lf 1482805) (lf 57731139018789) (lf 3318163)) (node (lf 12819095707) (lf 105015911309487) (lf 9224444023324234498218) (lf 138548935098396)) (node (lf 125905424130181) (lf 15906480325) (lf 2023543) (lf 13423370312)))) (node (node (node (node (lf 4630814725) (lf 138551887888456) (lf 4630814725) (lf 4630814725)) (lf 127005875364007) (lf 5436416017) (lf 141303956299961)) (node (lf 1695919) (lf 12819243183) (lf 68725718556749) (lf 3195149)) (node (lf 17593863946248) (lf 64874877337622) (lf 9076870068535266394310) (lf 13422878792)) (node (lf 1008894837821472912) (lf 125907840344261) (lf 130307497500845) (lf 13892943916))) (node (node (node (lf 1122439) (lf 125359358771296) (lf 1122439) (lf 1122439)) (lf 8560118005452542083208) (lf 50583239802948) (lf 16980599019)) (node (lf 10134659219) (lf 401453) (lf 8265136760400524181660) (lf 3178789)) (node (lf 10404368998033204142098) (lf 1116994424628740264) (lf 8121032805) (lf 100065759117336)) (node (lf 24741763391523) (lf 44535120437257) (lf 7449976913) (lf 125356405981236))) (node (node (lf 92919001325701) (lf 1053937981860438178) (lf 1745049) (lf 141304224653501)) (node (lf 46732801187861) (lf 3691405331) (lf 17248821409) (lf 3195211)) (node (lf 6936696433977169445004) (lf 103916399665325) (lf 128108474212521) (lf 100066027552796)) (node (lf 88255274378863047984037892) (lf 1925339) (lf 679987) (lf 12482797626))) (node (node (lf 112711552966797) (lf 130304812916909) (lf 14832853147) (lf 17249042680)) (node (lf 1237015) (lf 3557179412) (lf 468429893160960036) (lf 3219847)) (node (lf 1318945) (lf 1597507) (lf 7315742765) (lf 102265856147496)) (node (lf 125906229436549) (lf 15906480269) (lf 974951) (lf 15033172035))))))
set_option maxRecDepth 524288 in
private def p1021965 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5237dc80700291be63b280148def201400a46f58f020052374c79b00291b7e3fb80148da71fe400a43db87b600521c5c38b00290dfe1bf8014871b0e3400a4389871200521c7c38f00291a5636986948d931b4c36446bd8da61af235ac6d30d691a8e36986a2811f1bdc04740018dee000236cc6f70de91a3e37c868e8d5b1bec36c46a98dfe1b7a344c6ff0d111a7e37f869e8d4b1bf4352442b8dd210aa047c6ad011d1a96352808e8d271aa404740018d260002347c68f00011a5634a800090eb0cb443a49238a9a248a49bc039126d009e004802691cb180447648cf85da233a2a4c5490c350a9e20882a6885f10bc49f48d38b322392461c2ed118522ce17488b289930b6c46942138076084a108c03b042110ae1c2842a873b0e041ce43b7880e132202cc03700b100f601e83b6876b00f41da44238806108a084c0390211041e01c810690fb182443e48ad85d222b21d6c3890759019e01f806680cb00fc03242238086088a110c043044108960218224899f103c26743ab87120eaa1d7c389075d0ec61c483b08b7310442dc45bb882216ea1ddc38b077505e62078178822b010408a45398fde14e43f1435b86b6023a4c3c10710ab000442a86b091130b6416b81d10d190f461e888890de11a263448000930b03240b0489d816a22724c1c3430645260627781ba92ff0444192497d859602824bdc25506ad1b4632283568d1704fc000868b0d711a5e12783d10d2e1b424bcc93505fd25de1fd83fd050d25d62a586dc92e70bb4322825906ad25c639c81d30ea125be1ca84fa887710ec21f496d89d6182c294496b8c1621e24b4c1f10a1d259e2d687ee8d57037c17f435b8df21aaa1aac35b0bda0d524b2c07b03de0a2221dc5db087613fa4b1c411081a149a2a7c9630a9e14e43c649638f0614ec40d496181920bfa4afc5d10881257620d85ca92b7152c30a495989d6147a474c06111d1255e316865092ab07dc284495383c20954141495184aa06ea4a7c14502c125363168676929701e40cc81668d0b1bf434280008d371bec34d494986760c424a3c42d089d1b9637283d0928b0374090494385ce0d7c187494183a6150c11b487d866221f249fc4ad090924f620e83c891370c9c19282a9113524ee2eb844092730b4c17e4937820a040c42e4921872a248249ac5df08811a9e353808e926703dc185493180fe0a22431c09310c524662ed8918925f17b42f485090c460c22496c0d7122124ae2f685e30c521964185492988360f2a493c41b09b5249608883268dc31b841e849238586015c11b492189ca13ea471c63f0bd2178c471491f872a150428141758326046a062c0c502e9247606f891b8932245248cc58709f9245e27f85db088524561ca844692270434192491183122432487c391088d243602b8120921703240b3490980fe059a483c0dd088524162fd86198a721862481c215064524061d2850c8dc7073411b469187a21a4437148ff84160c620bac175029923f619380ff023523ee2e483c10b4e0ecc29448e586ce0964144402791ca07dc11f85090a160fdc01383ac91f3153420d83c891ef043419348f589d6182c1dc85530a49180e301820f06310c7601c803b063923ce27e85d50c9d23c6298820f046123be2ec85d30ce923b61698318840b037418142018402001c10248eb8b06193a474c1f7047d239e05a80a0874313ac1d085530a1523960fb83a90a15238e28f8525055616e236ec5f90c291a1e34386dd07a1238616a82fc90ab1bfc3444481858e10842e542a78ae216e415682a706ad068630085ad0a6e21520cec19d012206820bcc1790902133a46fc3c701560f0233dc0dd05fe177c22146798cf6173433c48dd8c720d1a46dc5d30bb219da46cc5f90c2d235e3e181d31091235615582a10481234e300831a91a3176432848cf91860284466c14306f20d62461c2531185232e2f4866a91930ee422b46df8dbe0f42463c2db06912316316864e91870ddc1ab48c18d0619a245fc25506b91a5e34b86e4916b0d641ae8173116922f616480a091770da433448b981ce0c2a45bc241035e090a45ac2a5014117f62fe861491670db40f3830e916307ec457c59d0a1122b60f388a8915707b4454c36d0611229e2ce873a8b2318b42c8864e914b128c451c6330ca122861d0850a913f085417783268653179c194489d853e226e0b980a09133078c184489785d20c2229fc53f0c3122561dc852491271ac435bc6ff0d6d22462ce8666911f17b4335488d8be214223fec7fd00290ce619e83390f851f86392882301411c663f0871900291b3635d86f90d991b1637c86c49117023c1e886a711131bfc36f4887897619a2442c6050aa218a2441c2eb01d60c2a440c55d0a1121fe09b834890fb0b94192487b8c8617d243cc4eb0aaa148208ac175018a045243bc5ad0b8921d6172821b0646149429384f1055a16e2439c499088d21c621785f490df128c328486d837a1422435c0f7061d1b6e36d86af811e1a5c357486983960bf2433c1d305f9219616a82fe90c70a2c14381b104c52186198862890bf055c0aa806f027604e442ec001011e1a2437f86a68d1b0004345c68d0d15216e16982fe90b300041e8868b0df61b820cbc19b032e028242bc395087d0f761ee801490ab083c28b85dd0631214e20c849b09b5) (ReplayFast.packedGroup 6 0xc6407f86f9040e118c22b8529099e026c2dc44e1835a0c4c27087610fce1fa43a087af030e035c05b836d063a19f43f58499126a257a270c1ad06260b6c27087430e021d2c05b80170c0218e42648319069219dc0b687fd817608244c344e1835a099418984e10cfa189431087fd016e005c04489a50eba1da43b1876f06da07e41888309006217c42f6850b0cd61dc42bc86970a8612023fec823134a1daa044c2db0e461fec41086010c72132434b831911ba19d40818089041215bc367c0010d9e093a270c1ad0626138405b831d06da1eec3ae80d7030e24344d644e1881e102c411876b09c2269218ec6690cda18fc32085a1001106b60d687fd063a203c3d7431d863a1cec39e87430e020dbc07989c102ce18940158310863b0c743c9880f86de03cc0b3802b061e0c442f688078c4a19a218ec01705b6053c30086b709920c741b78103020a1ec44c847fd8ffa1e5c3f4898b0e811ff60d680170ffa1d344cc87368ffb1ff440787a08ffb0b6c30084c9063a040c082880713261ff2403c763132106b640381ad07a6025404e83d70f72020c1b7816702c6039c0a641ad835a1e5c3f487410f5e26ec4e1c67d0fd6064c4db899693770dbc334866d0c7e19044d3859b0fda073c4d841ad829e0b6c0d6873b0e7a1d0c380836f138219f44dd49c185b6053c334866d0c5615e41a484c910fe02ec0b481cd132106b60d6836f0f7626f623384630f6a1fdc3de41ad937a19f423386b70f3a06b43d187f7832626da35bc7f705b6180431c84c9063a19d433b8103020a1ada4dec6690c5626f24dfc01100261b7a4dec60105b6132418e83190206041410589bd0f42118c3d1819308ce26dc3ce49bd8cea1adc33b49bb8e9e180431c84c9137319dc1a4816d098602ec09f8893020d26de02b854d083624341e589b5887a136a35bc4090c72053c15c8349026e11e40b1813f00d21aec35b835b0de201440c780ad08420eda4cac5790b9521fe15c8349026e058c0348272835b0b6c41a81930c7206b4064887f02c1201e18988068def19a4336863f0c8216844c646978c020b6c2648989063102de05b885110761d543f887750f860d0416d80d7030e0db4456870705d60c2c301890d018602fc426881d0c1611841dc884308ae12644ca40b78d2e1d5c3a0873d0e9a1d0c38087490e6e0b6c1b689ab0c4a19f4456874f0e0612640c686010c7202dc175830b01920c641a48157088e136c10582090272029c00e885c8d2f1a5c37b89b38eee035c0c3890d13411bde37b87af06da26a431288ad0e320bac45481bd1363248c4cbc4670fc51bde4cb86250cfa26943ae876f06da22b40c986f705d60c2c064890d135f119c3b349a585b6061c4af4997932e1d741b689a4932f0b6c06b8187121a265c1b689ad88ce1ed24cbc0d7121a19a4336863f0c8216844af8013002211c4369469784ca1fa43dd87fb104220f43b682db06da061c4cb867d106a214c300863911ba0c641a48675052a15bc104813d0d2d26ae334866d0c7e19042d0801300221c0a4d4c6690cda18fc32085a1134f004c0088718934b19a4336863f0c8216844d1c01300221bda4d0c467103d257e06b81210236012c02889a10932136c2238403070226244af831893431ffc41289890ff1267e02b88f8932f19a4336863f0c8216842c7c0130b1d201e40389970eb21e3c1dfc73901ae061c090846708c61e0c3c4849909b60efc2234997900e265c3d4873b0f2a203e3ad8467101d265e40389970fb61cfc4cec75f01ae061c09080571337119c3e64997900e265c39b87551333119c3a3880b08c61d3a4cbc98b100d26261058988932b130426b498b9326202441687f10eea035c0c3880f08c2048408d8843131612644af499388ce203c3b087050ec61d9c02b84630ede064c0d6811f019e036c082899185b6180431c88dd069219dc12584790d15263e35c813e931b004c00887069317014402582db06321fdc4c4c209126d101620286db007924fe15f85ca922318e433b48cf88661c1a43ac55109d6142c284881187ee0eb2407c0d7030e06b608d81210096015c02887f510221e743f187f705b624dc10481bf04960c642e781ac901712640c68926900f1fa43a6878710761f4c3b687a10ffb20843fd818705721fdc2338463102a20d402b8911023e034c40287fd126d20160368801883a02b23fec209037e08ba3fcc60106311fde16d820b04920c642e683468f970d9403c82828f67095436880128f37191c24247818c8e052c26584848ecb13b42fa474585ea0bcc1ed473585ae0b64346471d8c8e1c741ac472d89d21782395c5830f151c96179835c8e430b4c18d45238a461794293471d82960f6a35fc82304aa0964004858f80221bea0efc6850d1a1afc370858f03bd1c6e30688748e230d9446740158e520052386c7350f011c0e38187448e0f1cc43b246ff8e2a1bfa37ec7110df91bee39287fc8df31cb437d46f78e0e1be237ac72b0ded1ba638586f48dbf1c3437446d38e3e1b7a217c641085d0f8639083e0871701141c5437f8e360dfa1ddc40d07750ed639086d2807b101401e4383880a0ed201ec38300790ed61c183b487c31c741f0401380260f82004c00907c1004600883e0802b200400a4781901e00523a2c74500291d9640580148dff1f2c00a46fd8f66)) (q (ReplayFast.packedGroup 6 0x243c436899d13d9276e01c80370239267606e855b049e1f8c4ed899d0ec227a60c3890c90db037443689e893db093c3f689eb83a608124a0c057128127a643287ed03a60c0a436c90f01ba21b24edc797039608124cec371035921b643289e90b3a199418185e910d9243e33e80dd10ca1fac16180dd121e26743f681d312461f8c2ab87ef13661764180499d8a56156c2a887e30fde24662d689da921f03744f4899d0fda24642ce837106061d840de8499121e143a4f4c7971363072c181499d83a626c248cc7e70b3a19ac2f4863f0c82141c284898d037a0e7c49187e28a63139429884fc8227044c04488a7058624643e387af0c120cc4314852b13ae015c4cb4919914e24644ce49e78b36165435bc7b90d6d27860e784fc93af0b9411b8235037a081c1868327019203fc08e49bd8f3a1d9c45680e70da524664f089bd06da0dbc231846713ca275c4e0891893af205c3b780d71219246630483310c5214ac3fb881b0ece1e7444289d31032275c48c49e58326061c3b749e1858619a42f689e11379278e23187bc93c3182419889d50c520c2c0de846308ce14ac06489df846e08c402b8207102e0c9c4eec0ff02e926763d689dd06de26724eec66d0cd215e431f8641138616842cd87950fae073c233891f0f99270e3e880130012004437f41138112229c08989c293b7106c2e441138112044a4e9c0d709321102089c1130c0a18244e087d88227229c08989d293b30aa4111471f89d61544284411382262764233871e93b319f43fb89c110811c7e4e0881a822719f438f811313b21fdc23389d693b306f43de883f06620b940e788a90f45275e0de87b510320cc417281cf11521e72089c71f1246188423382c30f6a206419882e50a8608c410383270646044c22a837b055a148a38fc67d09d61544233871f124606f428585090722197c4ea88010f791c7e2a884eb0cfa204c38f87b5102e0cc417288e308aa114419385f5043a19544958507019200c41c884470da61264073876693ab0cc4172830893a719f44dbc7d51337064c4db899a93a3147c29282ab0b71269e1dc84eb11ea147c15585b9044215c40d78508914f1d044d388a712e223824e2c0d101c22162453c9c509d6154447081bd0396229c28449cf857a27362c3895c93971a544e4c489092a1b924dfc4eb0aa222ba4d3c73f0e821cf44d389bf0e79271e20e8415133126fe16183310c1218a429584670e8e118c3a7841b137e1d4444289c58ea6270631c89b2937f172c2bc85870cda0db439d49a78e7e269c3a046938b5e1a4a4ddc4670e8d238e2a884eb05ca182447185250a3e17d410e821f0b7210cc1c6857103fe14224d5c4eb0b9617242bc85a70a0e147c1c883b30781269e31c89b30ea619f43a782e50662119c3a3841b134e06f4184836f0e6e12640c684da934f0b0c30483310cfa119c3a3854d0e9e106c2e485a70b960b944d382310192081c185832706da26ac39d85870ea126ce2ff85ad0ce9269e161867d0e9e0b9419886090a9a106c11885c9040e169c2d683270ea626ac4d38750935711544b649a98a8e269e1ca8916931b00244d346f78012263218ec82f063a1bda4d2c13f0699266626184c51115264e02881910241264602b854d046d262e2d08599105e22cc0b3816100f626340a38706930f048408d8051126d0aee15d806d04e5203e00489be8d9b10a422046b78026004400486fc816f180447f4089811220ec3aa87f1049e02243f88755107621443e180b70f52262c1b786b6816f022442887c30fe20b6c1898341105e1d5441d836d115a187405b877503f2061c06b88a9062217c42f385ed005219ac301890d0af21674426881d10920ee416185430b8a169c2948221053a0a8c141461d915a0db404d830b0622059c2f682810cd5026e07980e70e0d022604d8089107a1d5c17dc7f3049f0374432408985a602243f488b90e8106b63f3861c81130b4c04481ad11721c8c3fd88210f42072c17d80d501b2203a0d6c8690e7502261698265035a093c45c876d01aa0bec0e88088849f06b413282d3029e180431c84c911da23741a486770cea040c082820b041215bc23c813f0d9a093a4c2c2d31173037417f41ad85a61d340d686ab0e6d06b616983710c720d2417f81371309026e04d883d0eae1fcc3e281ad0f56262c3ab8831101a1ccc41e814f08ce118c40f884500ae064c08f8121020622e2407c4c90206203a4afc587123d22e606d880f9322021c34b41ad8eae20f44d9836b107a1d5c418880d08ce118c40f81ad1089200602b854d125106b60c9805705b6180426481ad0632082c10481210192036c0b3893700d22002270c463108906b602b82c10d2e036c090409b835a13841b8809b0fce1fa43a089c30c3b0c744d4409b86e2026c39e861d00f603cc0b3461d86e21d2c30e8625115a178c381461d863a26aa04dc371013619f430e801700f6059c06480f30f621edc3de81930d2e0144090461d8cfa1894310861d12be064c40782db0c06180431c8319040e19d42d389b708ce0dc43da881b115a148436985f11171257e1b887bd115a24d62f18014901f0dc43dd88ad0df6178e17588b8899f1064445409b8cd219b42f485eb0bc618fc32085a1099e0c7404d44cf881e103426480ff08ad026e00880130716180416d84c90c06) (q (ReplayFast.packedGroup 6 0x15b42f04181827206040aa4413827a104a251c4a312ad287e24b8650943b0ee440b46f98ee6039c37c4a1b80f2059a50cc03d079128460648a108e5b0b843964291852e0a4411849a58ade269247fc2db11fd16ae16d810506350ad615a85aa942f1b84274868c942b1834279821d0a411c66184831105d60ba438c49178736075448b4a1385d61c0a508c1fb0ddd283e2d48674941b05a41a4434d8ede039c0798014835717840d5834c9417127c2c4864c94130e141c0843e940f0b4416d830f03f61e52495c4e91255281627585530a11276e4ed8505111501a646c80689407014c09048c98c162322371ca030d1a012c3714a03837e08241184a018632262418d49ff8096075411b49fd846e069411a48cb919614824fcc05113ef084c11a45ab8b56171215ec08f057a161435449f5819e21624f8c83300260024008870c934f130433b458f9046163a4c5c5990d6d24be39a86e09257070c27e471981e61c62471c97500d1232e10381bd04611296213844107d6129243fc0e701e61c0a439c5ab0dc121b63d181fb107d21561df82db0f911c2e24484d68e1300e401b811e8ddf0c3c18882e506811b1620184090b911a7e1f383e5088d19ce1b6836f0eb50e3e1c6838f0be9196e201840709b1196620c849509a90fae22083eb0885129634886ef0949187621383b68a0b0e141c084428923182c2a989a688f71674335442980a2063c0904427884e11d422042c583220b12209c4270912130c23d440190aa04221f4c6a50d4e1b5434484290882110c1f5839c878f10242038672877f0e141c385e0858b0144162842101590e7e31c8399898a19da17dc6390b5e19d215ec08f0a060e64354408991961432034c0690efe1e1c3c8878f01121df439c83bf04c50aee2d3852084c718e430082db09920c6446e8349138219dc33a8103020a0a5c0d48479027e084436286ba818b15e433240898efe03143bd87870e72098c062877b0c120cc431482e508ce02243c187870e720bec15d42638efe119c3c1833105ca0bec13142bb85761e2c15e813a8577154415d42fb8192035c185836f0eb1098e33e878904c6109415e878b0576188433e878905ca0cc430487850e16238c27584550bea0c9c32c8655125e24ac10e850703fe0e441c480e710e61d6215ec9c10a820e5420d87090ba2177c31c88dd069219dc33a83cb07820a540b580530809098e09d878b04c60aee4e0878c84c7188417286090f0a1c2c47184eb08a217d432a85070722110a09dc395088503163c3824f0e710226231878880d3022403488510fba18243f98757018a0cc409d8629058614ac19886091382213c2ab881f00ae275a09dc2c3066218243ab868108e221b440f4113861606bc01780e70e1903163ab883d05f61f12053c54d12b901a604481130fe201a405340bd903a0ee429440a78f861d54127883a811f15ec27384fc80d3023c3f8882f0eaa20ec05e85e90c7e190437b80c506da0dbc32d87a90eea0b0c4e0818701ae2134486881d014e21242a18587039e172c13980690a05031641d87550fe2023c05e863f105e190437b862b0cda0c742bc859b0f5221240e78543057a1cbc40489c104e609b428184fd0462092c124801d0bba084c43f83490d8604ec3ba40bd8fb60b94416872f101219a4332836d06de15e43d487750586061c06b80bd1092150c0e785c5057609cc13684fd04620a5c038824b049a1394109885f0d86124435440bd8cca20bc2cd85950dee229c4fb84eb086217d2053c39f0aa6141a034c0690722104c200408f8eaa1f6c3f8882d0e5e20ec40482c304c621242a180c50f52161c0e7827304da13f428182310b960fa4053824b049217742ed84e50736084c36186c70d3e1a240478073019602f2062c755107603143ba818701ae243440e84610d05053627e823109c6081c29040c58fe227dc3f888a706da0b9441783c70c7e190437b807f02ce058c04d80e7018a053410e817706550f1e30e836d05ca20bc33585990b42262c37b8307013613cc10e81bb0bea09ec241816284c71d5417287f11076098c3d489f5037a27c41e3836f0eea061c06b890d13f220721e3c52b0eaa0b0c4fb82e5105e0c3c06489fb0a0a19ac2f486410a1a1bdc4e08391073e213440e8057078e08d408e83b3040e03fc1958529055a16e2282c82f0caa166c28285f508621bda4fdc63f0b2a19aa4f8c75513ea06f44fd865f13e214224fdc75513ea06f416189f7114e0b941878731105e13ac285850907ee00c42bc86550b2a17d437b80c309060e2407d8163043a01a40dd8271848a09c24fac2c313ee264440e89f513f3154c45349f78c1a229a4fac2e513ea196432f89c1109a13ac28488cf8bea07fc0f588ce93eb0b0c4c8881d105e27d433585e90c7e1904283839f0ded27d641786550b36165437b84310bea27c627588a793822132131c82f06da07ec2ce830f0cd617a431f86410a1a1bdc01883f905120a2c14d8263059e003c048814d02c603ea089c08902261fa43e988a713e21eea2c7c0090b1d27ce06a886493e3270441c88e1037a072c0e987a113df26fc41b49ed86de19a2453c8a70e99268e2338814914f0cc430482c308ce2054436c0570a9a275a089c089114e21b4089413b82761a224cec455064d02f609d81010179243e00489a290db) (ReplayFast.packedGroup 6 0xc060e982d9019a0c022edc4430bb613ea246c48d0986135a215c6e10856178631a85e08c63139c50b4493892618c229dc5fb0a761852317c62f0b02193a053c463014e1fcc3f587c714bb125c4ab4a59848208ec012846700c92176105820910b9295e51d86a6949f07ec38f4a4b819e036c34446318c6219424e2c6510c9e0fc424586e08a07160c28149b586060bf406c8734932f182419a89698aba18a2496c4971259259e19a8512925b234445c492983a6248a444c1d30a05219e2a187608afb15f4317864e8fdb16bc2d4888a8fd313c42dc47e5804600bc11f47df8a5a13f2293c5590a4d1ebe156837a8f2f048408f80cf02111dfe17f888906051d860e982308e3318b4475449d893a255a38bc2ef0c1a087419546a5875a166c1fa867b8cd617a4284457f89de142c284859b07590af620d84d8814f029c31282bc80671c7c019850687871a9434e8072857b118c3f583c30afe0af426281850e3115fe23187eb083211ac22e87410fd2064c3b043c388c61fac261867b09b213540c9848914c10af64cb82bd08c61fac20d85410a6a15343f687ef0efe0f0c2d4857f0e2e1e5c15f85c68e2f1674494457f8af215fc38f81f10f2d0f0e3f787ed0fd6106c38b87df0fca1b8435486ad10ce11ac22e803d0e821fa41e189990b5e0adc2e385790e3e06f40fa82050f5d0f0e0c9841b00a604844da83c29233115429248678e2e1f9443386a7032a1362433c5af0cf10af623187eb057a1c640c98a668e33136433dc41b132d101631a867a857b029c31084630c0e1fac38b87df0fca11ac233845d0e821f8c3f4819308361c6443382bd07220e543f684050fde13ac28385790b8510161ca87ed07221f943ef871708c61fac0c9871910ce106c48c877f0b92170c15f857912d21e5a15ec7e50fbe1c5c23187eb014e119c3f1845d0fd211ac3a081930c0e188438c88670836130c262840512321dfc1e585c9008e0ac415f82b704861e5c35381bd03e20af43f644058fca1f7c38b886708361314202492983e21c7a202c3c10b920adc2024867883616bc2d489990ec3125426d471988360b1c02985c90b5a1fbc494839513561fb2355c5ad136619e431a89988cf718dc445453189e217d2267c421099d12fe0e98530835b122424a89c4806700cc1d640a794ce029c3bf86070d5618a42ae87ed08ce1f8c25f82bf0f2e118c3f5867b0f5e07b41b68719035a1d8448d87e88cf719ec3e3c45d0fd119ee053877f0c0e1aac314855d0fda119c3f183950cf51aae053877f067a0cec19a87410f5e1f1c169845d11721fa225fc4670fc6029c3bf84bf0f5e0cec28987ef0a6a118c3f5841b0b92029c3bf84bf0f5e0cec35544bf88c61fac23387e30836029c3bf84bf0e820cf428987ef0a6a1724053877f067a1aae4b385138c0a156431444bf88c61fac23387e30836029c3bf84bf0a5615644b385c8897f181c053877f0c52117419a87e9130a1f1a236c1d90605029e28987c7097e029c3f4846d0f5e0b4c355876106e221a43cb4665883615342e4446d814e1fa425f84630fd60dbc3b08499031a119c49387e2814f12fc28987c708c61fac05387ed08da0db422487ae88db1e5c2c3892c88930b4c43340a78586118c3f580a708da292c27684490a5629b452f44498892141a236c0a70586118c3f587e70cca17a4320863f08de26343a083a50a0e14ac53640a78586118c3f5857908da029c3f144bf88c61fac25f87e914ae15e449687ed149e19042568668925b0b0c2a1846d12ba1f8a25fc997097e15e41618463014e1faa25fc4370a261f1c23187eb0e2e1f7c3f2866d0cce2964243862b0c821d8425f8601031a0f8c33a86770b5216bc4cc88f98842136a289c6090a2614ac2a185370a9a218431487ed0fde1f8c3d7833714ba11b43a082050fd1144e53384630fd6299430482c3125a29ac3f68a6d132e106c02b85c9135608d447c85130fdd29b62ad85510fc61fbc20d80570b9208d428988f894d7161c3cb836d06e21ebc3b081d314d30354181492d88c61fac532857914ae29643f48761125a265a532c4630fd629944cb4a6788d61d02532c2c312b929663f3866d0cce12bc25e8a589237035c48d4a638c7e199a530c7e914bf11bc3a04a5d837a072c38f859d0f2d296e29a887694b318fc4c641ad94ae06b42cc8a4a94af199c336863f149529560c9890c94a706dc11d823f08da02cc0324a4b8fce12b4525488d867607d42ae8a5112920c3432f888c923314dc161891894a30cec0fa855d061a179c3144a4f8fce16542cd898c949b13ac2924a4b896e26324a2c1931289292619d8514948f03641818019024125ee179897a948b0bd40a283588db71804390418988c6062228ac1ed05ce0d7c18443838a2e145410686db0705062642284990312119c493881e81a7012c06981209487035417f4a4185ca0cbc1934a3f84ba06ea51ec2ef05e20e2251dc2dd05be1a2251cc64d0c5e18c43724a378b06194a51ac2e50662047c09080ff01920c9c5118207037a08ba519c6050a4a147c155c2ab04412186304886094630d2405d8a2f868e0d242b5813f0d7a1b924f4c0d713d128b62c5864e945707ec0ff81eb14531d6c2f186de8df31dcc07986f8944f1d7c07986fe944b0dac073830e94470cc4172830c94430bac17487068adb)))) (q (q (ReplayFast.packedGroup 6 0x17a403f859f028617ec33f878b0e321e4233fc00d12a60b2c45e45fb91b212e422e884d08ba0d944bd85e9001a001c3a287b30b3e0bcc3e388d7153e21445218848897312e454f845d0cfd12e65518365001a221c48084b902ee17ec46a89528bf70bcc3e38aa306ca221c00680070e8a09542cb845d152a1f7c2fd88d70f1d17ee550878d0bf61852550caa10f8a29d43e04aa183a62a923efcaa306ca221c00680070e8a09542cb87df08ba0d9400680070e8a0954551859715322a843c58aa58a76211a550c45d06ca0034003874504aa2a8c2cb8a990b061e4429d884e953321242c188508fbf0d9444388c510961f7c427490186ca0034003874504aa2a8c2cb845d113a2a8414382830af206f448048878c86221a480ca99118a25d4428453f8bf214fa2cbc1e90b2e0a222cfc1e90b3e240254dc2c30f1112e612a800d000e1d141b281630da212e400945978b2e2a6a551c255001a001c3a2836505e601fc03c801309ea1b4432281770e220df452f82ad050215da550c255001a001c3a2836505e607844a987cb00fe004c27a86d114be05dc0504a9f801a001c3a283650c8612ec3358a9d8b42166400947c783ce1f1a54dc59f00252a663c5879114861e3254bc29f06f92a5654a85430a6e211a54ac78b0a5a1e32549c5430a9a2062027c1d5009e08da546c33b0a2529c633383fb0cd1223e447830e94af1734327493d80aa24f2468c16102ca02bc04148bf91a20bfa3a2c3650292191c3a288be94a70374220491781b6245a366c0cf0d9928fe32189fb0cd6166c4e14a35884a110250cc31106120ba451349cf83f61f1a392c14902c506460c88051023d1b46322872486b3191c0a483588ae715cc36849a786b61acc0844649950e0c8c0dd82a506f50f761c783dd07b619224c4c0ef14e11b5e0e881c10d19047640f854d0586015c21b88310e6620343ee86d70306063c4d38235023a083c40f884f139e264208ec9890239273e0de801703aa21d442544a58b5212924d3c0cf01b6269a36bc54d0586015c11a820f04160824090811f01b6292c49b86d7083e28624e3c5e3113229ac38649a7807608d24a8c2f309e607844a840b1816208f24ccc2070575238e0a4879a894b141425240338c0a00ca2f2c00711c5002e19d85e4800b002c002403f8c1a00fa490c4f5147d148e02180450a45243e20684110a450fa628283e891d3182451a44a5880e1292471c1b314a521762a689ce8e3b00dc38e439787020e5a3f6c5d1134d1a9620389c687631a941d844cf88121fb2201c403099d00ee01d885c9143101c4cc457f800e15fa402c22711c5062e0c588048f670bcc3d9489b94fe226a013c8e9004d18f619a890e83ef15540fb455f8abe22822f2c9970bc9104e31e8412800b191c002452f8a5e2482030c55f00c100fe19a803e8a4f18142934a3f85e628fa512c2eb14491e06219878088ab183c22a4a518c1e2a3243fc0ef10fd203e3cf880e931b1f9c4c646f7905e1bda29cc5390fe127c632289f0877701141dd47f1814e1fc238ec0510096295a1efc25906b9097e2cc8666829710b441d400582960bd4007800507be1c7412f835c949b0bc438340f581ea1c1a474c55f11d115c62aa8a4c806713ac28f89d107aa15c401940b38166019411f421985da08641bb8322902307642c387de8bcb15744b481f514a21794548850b0a12112c4084a91800e008c3f280310486142c14e84eb04492a3e0bb837a951b10cc0888456951707cc51180230485243e304890e883b10740ca84da95130d940a28164872f0e4c1cb8858950f0c9c0bd8322950b05f422b4a83844a001c45bc065116d29ce1b08a729503078c0f9838c94e729cc3274a7f8082010c1934a7d85d6039c18642cd847602cc16649038476009412043cf85de240a030c06107460f3a53dc58b11891ebe10d85210f5e0c8a53cc5ff0b6a19d253bc18d0932135a53ac62d136522860fa88a09427252418581e303e6284a539c633014d2266174889894d703cc5354a7186c20c2a537c1bd03ea1f7c41f46f58dea039c3b84a6d8c860b9c1b1835894d707cc4a44a67890e12644f6875e94cb0afc3d04a61857e1e9212fc2a504bd290e2c187de873318041cc86a68fbf13943ef4a1d8c5211c4340451789ca14b428b463b86b61aec445813f0c760d22026c0d9009a04824bec2ef12c70874193438b85de0e2a4a2ca1d0e9e1e24494883e816708ec059823e8f5f0c9c0bd87ae924b037c06a874c91ab0a7c4be403f843600fc22ac2f1124900fe2ac890f043600fc11f824111aa086c3f4852508aa0c9c19082ef05da0e2c3d781ef01220b32487c21b0ab2149c29084550be20c9a0fbc4eb03ee07941c5852480bb15042e4403f88ce1564231846b08ba243c10d8047007e115419385f105a20bbc17685210716029c2d3802712c6017439b876d128a1d7202ec63900b9258e3a78835049e1ef202ec6750ba2017439e874d0e8e24743a8405d93a6290c3dd403f807e086c2ac89630a4e14942f485f109e60c9c191838f02f60ab402e80a0921f156410d896305ca0c9c22a871a86531dac487432186520c82473c82f0b2a166c37b416f82de239a4d3c4250bae269c24249f18c86191c4f84a5f854a0aa40dd489783d6225a50bc435018212123f9c79503961df23e3c36b10d5) (ReplayFast.packedGroup 6 0x32430083190bbe119c09d8782809f0a7405a804f0a7d02d6180829c81270a7415087df09e6083445e825506ca0bcc08e81e705060a2404983fb016a059c07783410611047614e82af0fbe0d9412a88bd0ef6013c08e8288859f20dc06e8750853b00dc1b2800d117a001c3a282550b2e29d44628583108d08361b2800d000e1d1412a88bd00261ecc27a8645053a0a1c2bb829f0b760a7412a8365001a001c3a280130da2050c150820c853b00dc13ec579118907562a181d50736140a11ac31f0ba60c5a027c7df09e622f412a836505e6013c049811d823a0c02049c28303760a74167404f800e0d94006874504aa22f425c803706020abc15087df05e6024c048837d12f61ecc31583e307f6013c08e8282809f028c161854309e6068c007814f04fa02d40dd8167040e013c3d68a1901de1cfc1a084670f9a015c11a404f8586150c1a987fb0f7620843008675061203bc18f85af06821d3449b8467009e20521a9c6010a2e160c2a1831f06a60e0427d4353807219d420485af06a6133c357848f14710d4e0b6894c86030abc15087df09720d9400680070e8a095445e859705e61efc0f38943061203bc1a0846708c60c02157c2a109e600dc1b2800d000e1d1412a88bd0b2e0bcc1a9843d037a074c14487d70af20b4c157443d85420d9400680070e8a095445e8597087a151649c87d6887b12e401b82a106a614fc2bc85430ca622242248303087a1f4a29fc8bd04aa0d9408e828886a70d9400680070e8a095445e8597006e1f7c39588c4855f06ec1038a5706310a863ef84f306ca0034003874504aa22f42cb821d0c1a0a84157859f0d8a1e3a157c2a106ca095400680070e8a22f42cb84f3043a183415789750d8a2122157c25505e613cc10e811d03750a86150836504aa003417984f3043a06ec25c80070e8a22f42cb81bd0fbe00dc157811d1032248c1a944bf8c5a19d21a9c3370ea10abe395853e85430d9412a800d055e0bcc279821d000e1d1445e85970c1a1f7c2b28a150a4a0a842fd834388a217d2157c2f304aa13cc10e81bb03ce18341b287df006e12e400680070e8a22f42cb8287097e0abc2b28a15054e17ec1568717064604341a142af84aa0d94143857905e613cc10e81bb037a1f7c19b853f055e1d8441b42af8fbe0d9412a82f309e608740dd81bd050e15e41a9853f055e08143a8453f8f161e1c48f8782897f0d9412a82f309e608740dd81e70fbe22f4143860d0d8a0ee429482a70bf60ab4234898286a709541b2828705e613cc10e81bb03ce06f43ef87bf0ef60abe2bc8760823b00dc0de811c841b095445e8365050e00340038745152e1eca08ec5830ec100de00680070e8a00dc54e825506ca22f408e828303ce1f144a987910b2e212c2bc820d097e213a106c36505e60954106800d000e1d1401b8a9d117a047414181b3035e06f42cb84b90a7e214441e8579054e181442585210aae247c40f420d801a001c3a28037153a09541b288bd023a0a0c0f3853f10a212e400789f112ee08340b3846b01f908361b288bd097200340038745006e2a7429f885104aa047414181e713e225dc10683530286254c3c881af0b2e212c2bc8159055e1e443e2884b0eae24a44d042af8586150c006894b01420abc2d385c4841b001c007816302ca04ac07e411d800e0d94006874504aa22f42cb84b9006e14fc54e88510af20bcc13e811d0f2219fc0a1835506ba22744f883fb02c50476158884b107a0d9410687c5128603bc3ab87c513aa119c08e45178bba173c18c420d8a86095417981d30a8900de1b28255117a0a1c01b854b109e1f1c1b288bd04aa0a240de82870562003400387450b2e212c0f0879111e21f742ff85ad0a7e214440687330366145c4d98679041a18ac31a87110aee028c00983e3114213823e3c2a10b75152e1b288bd04aa0a2401b853f10a206cc0d786050a961b162ab88948bf719142dc454b806e0d9445e8255051207843c881e70f8a003400387450b2e212c40f89290eae14fc2358850884b0a842dc403786ca190c335836504aa003445e82870c860a240f082f306ae0a7c1ae81770562079c0d981af037a12e400387450b2e068c24384b5097a004c2b385770b4e199c1be86830b7618242fa8425066e119c01b83018ea2206441b883f0fee1e2a01bc0370f061e2420d805c806f00dc39e87b50f761ef41ca8800806f152c01b86650e8d00de2a18679060208dc4ff86c50b8a130c01b858514a61fec42c454b928a1d3c29289290aae205a19bc609066e23da2a2c23109fa081c27181ba8a7f25d41b2800d000e1d1412a88bd0b2e14fc0f0859e8a7f0d9400680070e8a095445e859705122a7429f884a89730bcc12a84b909e615140dd81bd0fbe22f42fd8a9f08ba0d9400680070e8a165c2a5897510922a643b0c54311e5152e00688bd04aa12e43ef85fb153e11741b280070e8a165c46a454589721f7c45e85fb08ba0bcc3e38365001a001c3a282550b2e081c0d7821d05060ac44a88545109211243ed45458a8a1f5c2a585fc8a8b15143b049518f7e1f0c3d685450bf9235642588d510a1240646c87c291ab151436e48bd801a001c3a2836500fe2a8c3d947df842e25422fdc365001a001c3a282550b2e11743c7859f8a7e1e2a25cca9f04aa0034003874506ca12e44bd87b306aa)) (q (ReplayFast.packedGroup 6 0x213440e88f5109106e63d0847b106d06de41d877509762142096c4d707ce136205ac80908ba1fea04fc45d10790256176832680c30e544834021816a11ac010857908ce204c2318827083606dc2d685350b8500860968625025a119c40981b70a2216b429a809f00c220cc33e882708ce204c20d809500420ac42e4409588361e7c15f85c88043103c2068a510442119c3a5845d104602543108021116e0ed2010c0611066088454581ef0f72090c12780210fce0d9c145409f80c220cc33e88270442119c409841b013e025431085c905622a0c52c41b7881a103c3038221082220ac23785270ab21f44103851f0bde115c07f8234825b1d2c22e88230442118c41381b7025a144c415412d88ba208c0db8467025a204a0dbc221066a0cec3e889850f7104b622e88230c0e0184419822107a625a4414891b0ed627043f389f106d2199a091c36f0735020e341866680c318b403088eb1051019600086c103b90186032882f00c217dc30b4065837229d441540618c96088404a82750aba0184236812303ea0cec5488329010608fc0968a1d00c9020e110855d067607d454881b9013e0f4c1068225036e0c24041850b04fe112c12183cd07590ca60dc82210aba027c1ec83d30b4a0b34041822484eb0ca403087d0844308843c2412380c21f442368123105209d4194c82f0bfa1034208852b0a662564415427584421e140fa855d06760c342f882e905d6083401383b48247048c3f3863311d50986103823a824718b423682e704421e14475882903ea0c3419d80b591b220ba030c3d907ae0f4c030898d04421e14236832d0a2a29ec3cf406180c218344e0882a80c311b417282210f0a0cb438c882903ea0c34184809f04c214ac030836b016a0854166406184421e14236832d0e3220a417281f5061a0984030864b068a048c184837508e60ed410a827480c314ac1108785081a102c03087e51026086c29a882a84c3192c23683450e3220a417282210f0a0cb40fa830d07ae0f641e98261042a02d41948473076a03e4452882288e710342078a50816b29f405a426182460b941108785065a07d41868309013e0f6419380bf08e60dac079826113020ed2239c2e504421e1419681f5061a0c241ba82750fca157430d882e84eb0b941108785065a07d41868309012a0ed407d84ef0376157c13a80650471048e17282210f0a0cb40fa830d061203c407780e506ea0ed410a84ef03760c9c13a8123047111b63dc862d04421e144d9882b08e61f4430088c511da160c103846d105111ce1108785043611bc487882f0a561b72237c2210f0a086c2ac890e88db1554487445381e601ec0b24221844225d4417443d86d60e6a1ffc6b513910fee2bc826e873703bc18b43538c8619aa1a1c19305790cf624389568443118c413845d1046119c23588130fee1d2a0dac1b504410cde4778868863f163409d41b98aa206e218bc2e5065e0c2a180c60f12250bce1b1830a855b07ec4a142a1832a1aba13bc27702bd083e107823484b707bc014828a84770b6c3fc420d881a027c20885f105ca0ba428f822483731034208860512b104ee15c81cb04d9047619a823a816b03cc1da40b18bde115a04ec4bd095e004a006c0530795001e18080b50c0e190c1b482a105e6001c3358487097612f4041800d027613d412e857701620d5a006c2f3013a027c3dc882b104620a4006837d102225ec3cf400d842a0032041c4ef0239003619b84670e96204c06e8914800f0da42bc800d07a60f6404e809f1056001c25d865d1046020c1be8335132e18a441485610a5e204a041c1b90c8625ec2d1855d08ce15fa003c5ff0c860da40d982a10f720f5c04f809d012a0f641e980070cd2096c4e1837d05a625ec2d18083041a0cf40cf890b05fd096e1e983d903720bcc0038215066a0cdc2338621016506e60f281e10b4506ce33e84b50cd102c615685ba801b0bcc3218369001a04ec12e83570da2050c27a85f5009e0a842bc8595016206cc1be8a5f037a06e4233825a837315143df41b3866a085422983268163003409d82f30c8613d421685f4801b013c1b4864305420bcc53884bd0cfa19ac2bc859b07fe0c5c2fa81b7036606e41ab835d02860034312862108de1792006c00d04b62984423883f103214d44ae400d801a001c007856108e603f40b3819f113a02c218bc2a108ce10b412d8a61108e296c40c425b84b616b418b82bf14ca14bc3ce43178a5a171212dc7a70f8220e440d81d9123d04ee02783690c860a841798007001e004c0a484af06ba19ac46881b504b606e42d1813b10e20cf407e4301854202d4419884f009e1f143d58811109613bc0f2855d0a12142c1fb85a51242081c10a88e50fb90a861b08092841b04ec1038318827707942ae82cc823b079444040b589e6181410b8559121e148408e833b066a02d43e287dd05e624e40de81bb1242096c2dc40b58c0a13cc17986430bea0da432182f30169047630284f3042e156429282f308ba04743218342816b0a9c05a411d907a118c3ef87ab0c0a11ac3ab8681151a25a43e2884b01ba11b205ac4f305e617ac335847d097a004c12e86d10aee16dc1ab814306f9024e19d8898809f0bcc006800706ca1d1412a88bd0b2e12e414e84f30fbe0a841578093009e1e2c3c3877d0ef6079c0dd8943040e) (q (ReplayFast.packedGroup 6 0x1fc43e188e111ae072c2a287a880b7066402d807702ce00d425e83aa83d3183410f8377065504ee23587c308d2207422f883b10860434306813b0866031c09b81e90fe2190c0a285f50eea13ac29a41e98c720b541a4413b88d61f0c3c7884308d22074397880903d211fc38384f3043a06ec122813b0f5209543f8863905aa0d1a09dc21d09e6183415c81cb066e169c2948a1504d604ec17e83b30a560fcc2b488db127a0a44450447f88d61f0c4218469103a117c41d847f0f5213d43ba80df10ca1fc432185350a8b1a0c44845358f8614ce48e884889eb11ac3e1847f0f52043403d853488ff11ac22f883b03961514235884308d2207423f885d109111fe30684eb08d6210c234881d0d06106c2a6847f005a13d428641e988d61f0c3c7884308d2207422f883b021a18340de81e90e0e00ac29982010d0611fc2a2c77501be0c0a23fc46b021a11fc29fc13104eb066413a447f82be059c23f847311ce298a299c02b108607f442485330a6b183429a8167129604c413a453588e618fc157c599010507a60de860d09e608740f487a9066e169c29488e108a221ec3f841e9837a07a442482af0a6724743ba42af855e23843f8453188660444063817914a114be0f181f30e0d145e5068a3089c3226418584e10611145631f85308a27225c456875110ba1cea212c0450fee1dea0b8c145018d009e2f8821b004e05c2009c0090026109227ec0310a1913d62bc82c30b9501162fc804486430ccc10d832089c300bc38344d58e6210c4219838d11ce016c09a8031005e143225cc6010fb912de2ff884e896307c4457448b91ce2812212c0110e0507061b3866681670b0c2a6823113320b0c33240458166011430087da808b011423581c083ef17fc30087d88383180439f40b3808a17dc0e080b30e621d542ff8333109a086c0868327064217c4207846900be207422f883b004e21241ca85d1091606f411c827f026a032422140278aaa009a059c46308d617dc02284a90ab2119c4b3821b066a11540fb87510e8e11743a6863d007e1a0424581bd03b20474059873b084a01ec1b885990aea0a22245c541072a173c27f41c18916070402284650ea90706245878f0586210c02287550e5e202441685d308d2117c40e883b0836199433885a905fa0bfc26a81d1038203444e5448b88c6122c23580450ba625c417e448b808a12c42358551008a17dc2458738896311ac254c5ff0ea5122e161874f08ce1d1c2a6841b135503d6207897f0e0d03a607480f488fb12bc25e89c282d305a41164473895e12f437b446f8b421bda236c5950a190e2e2bc858b0a1207c43d4417184360e2c2b840af82c205940b880af033d104621985f487170bc41c543e1886212121d2c0110012004c00a438987520e941f0801100260e22109c6c70425103e1778a4c881b01040218320881712bc2c743f786e2224204ec19309b10086010809c809f0084027429d80420a72157c021055d0f4e0108a9c806f008401b416f804205ba004c02100110046010801080270084009427f8042227213ac021113509a601088b4844b008438841df80421c6a050c0210141065e01081968297174424b885681b303740ba40458ba622e42fc827f008a02d622c883a808b17e413f80b510a2210c3978809105a01142e685d3044a122c0a587f110ca0364066834705fa23140d3856b04d2077a0a5c27f0bf202d442886010fb60894243892d029620ec2ff884d0bee0bb41e980c9089e09d42fc83e990a20f9e54c88c484eb13ac1d285f50c8a191c37b412d8862239a05ac2750bf209fc41d84590bf2192c13f88430e5e20242e685d303260f9c3f8886501b203540668347069223840d380b50d0a1a3c23b86eb0d76129c09f84c502590f9e2fc827f107617e413f868307a603543ba8369110d0f4e2e982fe879b12b425b86f684ff09fc300845d04ea1f4a13fc5ff079a117413f43cd88c617dc1e6845d0bf20f4c1eb83d9849e1fc21ebc21b066a18f42ac82ed04321fa41ce43d38ab20cd410d811710421c8c3fd883508ce18f422a8193102a169c20d81f7106e150415e85c90b86130c26282b7058e16142bd888a83ef13ac0fb802701650f36022845d04ea1e1a1dac4eb13f627421d0c43111c50e7648c83268653173c19443758a8613f2194c5870a86278215ac31d096212a437b825f8c7e097a116c0bb027e224c08440458bf208b4022429988b2210a13ec1bd04fa1c7a13fc83904eb174c45c424388ce205a019c5510065011602288430ba6116445c883a845b01142e9846308ba22e441a422189c22142022c5ff022e17342e98221037a074c116827f008a193c2bc82ff04861c7c13a427f858608b411081d3037a17fc2fc884d107621241d0881d0686153420d86710b91011611685ff04ea08b411081d30c02045c2fb8045106e090c52a845b103101160e581bd044e1544275871f0a160fdc04f859d0b2a1e843f9880f13a20ea43208871008a28f213ac45d1071090e22e82ce845b0b0c0c980dd044207040e881d30ba2090c24a84890a0a241c3848a55023604844c9865b073a08b411486d50d0e1a1408083e90b660a642b582b48487174452942258b9a194205ac1930bf217342e98865019a02d41a4870909ae11e434784c50d7604fa110c5d305f908362e688ea83bb) (ReplayFast.packedGroup 6 0x1a0c095431f8aa213ac302813113a2165438f4305899e101433a42f38cf219dc31b84ce855f16b416184c50b92106c21084190706175402f412f8aa213ac2ce847b0922142428383f5025d0aae2d6867883fb0bd40a283df00210026321836908f612bc25e807b03fa234c00442a38d961b84128831e84f3190c1b4825904f211f433542a190761f0c06fc0df10b50a760f581ff0e0d09fe05584da8077117c01d42758aa613ac458403b88d600ea12ec185054100ee01d86170eea20ec12ac4690736207201dc45f007502660f58098842b12ec1b78933040317b446041bb918227ec2f586410712113a0d6c6431181018e01683ae807711ac01a846b0076018a0a3c2e705e500ee01d814711b211a4077883b03760c4440e830b144207fc0fc884910ba1ea20a3c469028e185c41d414791b209543e1802b028e20743978809105a08044248547035908063ed82d310d21ea42a2863f08e61a0c18e41c185ea025a0b8c17306f9051e1d587c2825f07f41d6403b88d600ec097405b8292016a098c5250a3e06bc155412f89ea210a094c2e710f500ee235803b00c723643c7403b80560cfc098812f00c60b4418282e712ea20b440484690fb628843f8881d002e18e418c831b06920e7c09b80bb02c200ec243841c80c7018c015833f025204c4097897508d220ec40e81bb02e2212442e87a90c160c3c0fc81e70e0e10cc04b80c7028e1fc431c8a1f10a214542398909002105c630584eb02e106ee1b0827482e31f6c18781ff03d61c1c2198097018e17d43f881370c56231a09ac04f0da5018e031813508d2236440e4135805604d4482878e827707fc0f586e8826b14f430d81a10fb502660ff86fe812f10cc0b84043842a0f3c2778649069e06ea020c0410086025c04c840d012a0dea093c8db05f904961768643009e29fc1c740f18d060fda076c363061101f6261870a805711ac015406783c607cc00a402b805600d630b88428057043401a802b00ce01f423483bb05ca0ccc307889f08fe038c13f407d806a0b94015833300ce183c234889f14fe0eec03e84c108ae2944540838d01e20c3203ec0ed0cee18b431c884f00fa1fba076c6770c7203b403e85390c2503b64a68619103d00d601a86170641038e1788530806b11a4033802b006a043430783bb0c2e1f0c3ba849901be29dc2608a3508ad017e33a8a790b62228201ac10d066600d407180ed00be185c207405f8c1e0c9c10a86170e0d00d6086860f077600d42f982ed08ae130402f406391b2213202fc05f00c6186448887e280c724443f7405f92221fc201ac10d0c1e0ccc53f8325064e049c2988215055204d402f8063071a2a14050402b88d600ac01a8842805711ac01588d9064100ae01580e591b20952015c02b00ce048c30b87750932048c3ba818d109a1cbc404882d065e0b94234860f021a207403e8a41064a1fc4154863906f6088c01281a3115a03243d48a79083a217a03ec32f05ca0d8c1858309024a29040d780e48057185c015846b108500ae30b802b08d61f0a015c617005601f2099c2ed012a2764192407d826611ac12a402b8c2e00ac235878e8057185c015807d026711ac190412b8c86070203ec46b0eea126406f89788057185c033846b08be20ec1d5802b0fe211ac453402b88d6117c41d884d0e621cbc404882d021a183c1768643119a00ac3d481cb00fa0ddc19b80a10b6a028c434830305ae0b6446d80e10d121314353407d8c860bb403e402b8c1e0434176853f0c8611a422f846b053a230c1118327025e04cc015813a80fb01f409541798976190c0afc369118101f61b4864306ae097401088c0806b019c234854f0c3500ae03e860f119a04ac1bb802b0069016e2578160806b0da41dd80030142016c03b815f006a05e40a483a708ae00242f785950ac61422095c32b06ae0a8c111402b86d2190c015815f02ce052425e800902560abc100431783f20052012c0250619039619782e514fe0d8c321831701ca03c41c744f592b61e22274c07b0df506b61ca81d30359139e306897c89ab1a0c336407d8c8218fc00484bd00fa059a0d6c4ff087626a427384e9035910ee1ca843b122904ae2ca80828217061426b40678c2e183409582e5065e019c10d846b1482042c092827f8a5e0c32033c469025611ac13f87750642210c19782e50c1a12640868a41064a087c10e847f06160c34012837b06c6255c4284025812205cc09a802500cd11fe07280f10e0d0e6e405884284ff04ac235827f0643117c41d427f90860cbc172839b131209d61b787f110a218e450f412b8256117c23587c304ea1dd4234846b108620ec199821b0c1a20740868327004e14ca13ac46b10761cc4199821b0c1a04342348321064e11fc40e840f004e017c424813504fe08e40de81ef12be1ea20f4c5a91391049e09382748333236c434413b8e62013c1128707033201e40a2815e82571834086846b08be11a43e1873110861e3c41d881d075604ec064812b025e11fc3ba84990a6a21944ab84eb0fe2214417681e9012a190c192821d0bea0de426a80a088ff183407180ed081e258c38343ab87561dd406f849910ca1fc44ab885106ce0fce4d887a887572974428837106d21ea43f882918396238209dc46b1086117c41d813b04ab2974428413b88d61e3c09d85ed05da))))) (q (q (q (ReplayFast.packedGroup 6 0x1a0442280770f12028c42d87d4814718b44b389b3108101de4f584bf107e16b4420827d0409016e1ef874e8037000441a802b0e9a057c02d8077014e18e433a85a70146006c3b640a38e9a27040a7837101461e8203bc36900ed016e000802b02be016c41a874d00ef1db406a8303024e01dc41087fb0e46042c41c80df81be0aaa093c76d01aa1e844d880778f0e01dc42d87d280ef00fc09382fe80b701dc0a7800100561d340af805b014e18e44e086751072169c097878704c618f43e9412f938220e4470810b837a074c4f7405b825e00ac000874d02be01dc321833f02160ac40c2866b0b32163c0a484310f36130426688db12c2016a085c10b106904be01580010e9a057c03b8643067e1e1c09782ed118623343f0807902ea248c4d1405b8292016c0b28079033d06160278643095e0a1c0fe84e88217268c3218193077a106c493810b090e20dc3358541132904be3e982d30e9a1e1c1618603107204bc2338837128220520bac64304ca06f40e988d3081606e206fc537055d01de01580010e9a1e840a7815f00ee029c31c89c10cea169c051c0df0fa6028c113826281bf20e431e82910f0d01de01580010f4220d40af80770fa6216c3a686db0326291c08187fb0e4624e40e281d90d1a0b3c37689a30c86053c32582bd124e13042618487094e27ec1f1858f02920f82051c7d305a61d343c381cb1362248c3018449102a20e424882ce80ef190c1a2802b00021d3441a815f0c120bb446680df0f0e0cd410c87e101460cd43048193148e01dc47e82ff0436049e2ec89b3107101de41087fb0e46033403b82f911b6131412840778f42299441087fb0e460bf40de81c500ee1a3434788390b5a26cc2ea86370856163420c85c681bf1e8441a88210ff61c8c0e583370b5216bc4348199136a0b5c26182a2800300ac000874f02be049c3b780df0faa22e410285d9037a26cc420803f0f12072c0e987a3137e20fa093c14f0c96037445c85df11b6129447741078b32096414240d9895e1c92000c0010056007e06e82ff0bb2177c16982d705b219dc4838205070a03640ba84c5003e1002078c4950832136a009c4cf060a004c1794077866a156410d82cc805b16b4355867900270adc26985c6800713142674001800600ac000837106ce1cdc00d87408003000c0af802b00021d0400d80130e6d006e4928864802723840de801b00261d440e488650e021d0c07080d10d1e1acc1cf802d020e1c8439f402d8c7203c2009c59d0aba142433d84ed097a12bc009401b837a25c44e0859d00131c7c3a9400180561c043a1874900021cdc492818d0932055c18182ff003617642ef82d705b2236c33a84450d2a130c2d483ef0dc90006015800302be002400083cf04f6032442d82ff0e7e176407840018ea21c043a1873912e20b0c224830305fa219c07080d10bb20b5c4778297000226cc109400382be00ac39d802d0e6e000c1b48076800700ac0af873b005a000c03bc0770e8103c64d986750ea602362d3863c80ef0a4439c863913821d4c33a808d0b4e18f439f40038056057c0018737005b249424c897880071cec38087430e92000c4bc82ff06060b5c16c88ef03ae1a540f440038e76192c0648127037a072c0ec87390ea215740038003097a12bc07880128007190c33589fb0b36004c0a4800500b60594381802d00ee000c28585f104d1049e07087010e861d240938185032a094617e87350d2623ba093c643068a1c043a1812709860bf42ec85df05ae1cd433a86cb06aa19ac2bc82bf0b5216bc128826c86ab1d0c3a48487097a12bc26d843f00260f942b386e0867f12f42d0866a8013190c325803708f6002425e84af03fa1c0a13dc6430cd616842cc801302e7052402d816500f209ec0cf817306a9057e19f815f005600d41ef892d01c90f7e52e8756849f183410d887882bf185c01587551076210c12787f10c860f7c243849902be1dd21efc02b0c2e1d5441d80dd12f106b624381ac850f12f4257858f0d7e166414343cf8c9600dc32184bd095e07f400987030b3209644b24385870a0e043fd89070e85036601c872301b21c02015c46b00550ebe276846c875713b42ca8954805700ac01a43a78aaa142a1cdc59906ce0964469828505960202095c599025500ae22f802b11b211ac41d43898d02002a1c1c13f06731af44e440e58c2e2142015c46b00560392192c0c906210bde46c87748543236442841db8a82161c20d893e805711ac015410b8aba16740f880090762143a078c4ed0b2a1422046c63905a626e436d403b898a042a015c02b107611a42a48814805700ac01d846911b2207419c87c3011a202c3ba408d86de03bc2f1852f062100ae19f802b064a0bdc01d88d907060a843ba80f1109207240ed872111ca21243978809105a089c08b885b05a6034400086950d1e1b1c3598107011a13140c2821109ae139421c85e1139103c62ce837109aa11cc31f80f0870724e4015434f8812101c33c4325864a0cfe46c883a864b00ac01d8325044e045c46c882d10121cbc47286db10b624e407080d1038a000434786c70d66041c0468087098a084432c86aa864b23643d4405b86d2016a015c46b00560c92199c75f06560dbc2f181e303e61bfa195c75f06de178c50c432591b21f6a18bc76f069a178c18b83108257) (ReplayFast.packedGroup 6 0xee4098408580d60154006802b012e04940c88639010e022c0428499032619d42d482790357122424a84990192036c0678439038a21544e486e10d1a1af4170813f0355064624380a70c860b9c33582a7090e190c33585790932064c16384210b8e16b42e584d90a5619bc303819104f304844c9805304f2097e23387828323121c321866b05ce125424c80c901b6033c0e28171061e09ec0c8878d0eb21de4291804f03f20a04544838e8323021402882c5032208bc03a831504121a841df868c824b00ac02a800d00d6025c244849504fe049431c834f073e19d417d81d38b52276a073c76301ce03cc1bf4125890e029c321866b0af20b9c24c8193024a1c2408d81d304be0d3c244849509321fdc148810500260a8e23387f485230b9c3ca875f0e2a013c07380f30c0e0e3a0e9c1930e12074a12fc29101260cec524825f06110a463ac8779009e0a1e07380f30dd104961738609066207144ea8277005e28ac09282c3023603fc1938207035e08c42a186f4824b1d643bc80e7024909fe0158055001a01ac04b8489092a064c06481c50e12074c31c88550005074e1a781c50912125424c8487014e190c173866b061e15e413d827f06360414009838703a509fe2ec85dd0006074e3cc82ad03a509ee3ca875f11660a040fc8a890dfd025e13d809684fb09fc090427b832623e213cc171067626bc5358467137909de0b8833b01262754039825f805e28a204bc193012e029c38480a882e3024c19d8949061607cc0f682eb0dbd02a631c8677098603c45048002812f064c04b817104be02a4090425f812e05c412ec1930363136c03e825e82e30b9c064830b06760c3c06b86430326135c26082c30ef21d6445981f9067e075c0fe86e8812f064c01d84db0842136c03e8709069e0b9c321825f0192035c06d8171038a0c2c1878a0914da0d5c19d81150362097404b824702321a9a04bc2e70ef21d640fc80970dd1097e384844712761a7c1c0800282e301f41a782e70192035c0e2830b061e0cec504817101e20c120b8c0c90c860a341be817102ee0d7412e81190ef209dc3ac4119841608bc08c823484bb1e5413c875e848f28ec50040ab8c860b9c1ab866b048a0fea039c2e5065a22aa035c61700d61dd424c805501ae1cbc40481931276048403e803b09b603c433a80ab099d01ae00680550d06236441688090e5e09443d4801f857e053c0c9807d01e201cc24389ed003e19b431587f10af201ac0014073832603c403e82bf0076136c2108305000618ac2eb86350d9a199c22086e50af2036c351869500e6091c1374251863a097c239406b84e609b403580a5049a092c4fa812083a70e04280880283730b9c04b852f061d003602a801b0f7a074c0dc800d011b09443bd814f06d2029c31c826313821eb43e0808d0ce9003600d87bd00aa06e400682518eba07c624c8218801b006c0dc800d135907a63bd8561000e19e42d687c10c0a0ee41da400d80361ef402a81d3037208642448495090e064c3d8870f08360af426080070f7e15041ca895f0f2607a40538639001a000a0f4c64306a6075c19f898a800f181c260814f0ef6157400380a704c627043d687c1066a009a093c1f1024d001e2ae86070c96001c0eb81e88433064c109c927135907a632189e70cd612f435b84ed07561bf417a841083af12bc1d041c9803607243de41d380361ef402a81b903931fdc4d641b98036185c3e141998e9e21fc28989ba830b0454057405580561d3c00d873d030a066424c873700ba015439c405d86de075c0e940558056006c39e874f030a066424c873706de1c043a1874900aa21fc07980b30ea226ec2a182c30912125420d839500ba16bc2d685a913921b8412e86ad057a228401e88de8167089c44b81eb06621cfc0d08753063e0ee443a4055844e00ac00d873d0e9e06140cc84990e6e0dbc2448495090e0714059873f0ea206843a980550e8e155c1dc81b9038a1cfc0d087530772155c3028227026217a42f886690c4a0c2a02ac5430586089c3a787010e86192c20d885d0e7609ec034817f057a172426284cf00aa08da0dcc30f0be20ba4519419980360614015874f0e7a06e40e487390332075e1b7809310fd07260dc818500560724113802b00361cf432581d703d20dbc1b1819d014e01a44e080098cc600220f4c22713aa1cfc0d087530aa213ac285803109220ec20ebc02b0e9e07ac43f81988373006c0c2802b0e7a06e43a881c90e72074c1b6873b12be26ea0e9c33b1425072e1dc8a3283931d442a1843b137507161728331061506e600d818500561cf40dc888d0e7106e600d818500561d3c39e80b306de066639b818d032b249c4dd40b3832a2754187873f0be2179c17582e903421c0c3a985510a160e8c0598746832b089c0ff81eb0e060bac18583310e7e06843a986050aa213ac05984910e8d061601581758c2e1d520b2c589099d009e27580270f5d057e2cd866a825f040c34a41278aba167433d410b8006016431a86870d31028e09f856f0671007e32188ba800719d400186768037007c0af801b00561d3441a883d0c5a20843fd8723129a130c33a88c512ae15a41f886e1136a06f42bc862d1366160c41c871f106d01de251876e8097012c090405b917e0bfc247892e803f006c0af802b00b6007c015805b01ba)) (q (ReplayFast.packedGroup 6 0x20140ad819c81db019c0538a5d001a06f401584370eae03b439f82db02320db41b7873b033a073c40286030ea21984442875282330b6c3a187010c720c2417582e90e06005c18c84c906920e7c3fe40ed80561d0c52e87570e02019c0538639001a06f417289d5144622a41b780c90e761cdc0c684990826055c03680710005019e52e800d037a00ac173805506121d5c02fc36102ed015617380ec80a31ea40288774801b10dc00d8005001a015452e805f0676019a02fc437000a2974418880d00561d5c399800d0036015408c879100be0b4417582e705d20b94053870d0fba18e402380170eee29ac233836b103e1eac0c084c9068e040c126824b1395017e21b800514ba04643c8802b001a006c02a8757032620c44068171014e18e4023877702be1eac1cf807d08ce207c0c0849500be0b6c26483470692040c126838280bf19d42d38677032620c440687330fba18f442785b100be1a4402986b30f2d060631c86750b4e064c03e8677073e011c418880d0e66136c20e841504ba017c067884f0c7a1f7416d823b052e18ea0b8c437000a297408c87910056003400d80550eae05c40bbc0470eed05c61b089c682bf0dac184830b0bc600bc0f3870c823310dc0028a5d00561d5c08c800c82ab0dac184830b0bc600bc0f383dc82270b9c1b081130611021630382e514fe0c340ff81eb07ba044422a8433010a21f20a6c35f03f60c2201cc039134d04fe4c9825c82631dc43d2804f0de9019e006800500ce1e4408cc7f7134103d602580f4812f0b0415980968097036c02540f59402025c2ec82df05ba19d4346887280cf001401583de80ab00ac3e2873d092e0862028c04f01350036002800c801f03cc386400d94ba0392002c02b00aa003400280f500a2053c0ce800f02320afc03487d50676089c03383630261019e113806702631fac31c82db047616ac46e89c105f60d2433b824b027a0844092c3b70db21b1a033c64305ce051c184806703ea030441f835d0b0e0914136411980d21f5419d814f0f460db452488ab03da05c43f582d105d618e407d8023063226cc10388410ab208fa034c14f00e600fc3d188411382029c1b189d503ea29bc2c3883e801f1e2400787d5030e035c39387ff104a10a4069811b048e280408286f10c3a236a007c78901ae061c0a78119121a205c0a78265001e0d8c3f58639030e1c9c3ff864b00d219d424381550302055c09e806d00e2133a007c33105ca182432581c513aa00bc07d800f017e030c101887d064e156c154822310c213ac09485f50cae01a208cc33105ca18243c487a306da22a40e2886d005e03ec05f8327040e2a6c2a1823080a303d4002800d0ede0dbc028808f81260cec535893480a3001400680f500aa01443c482b9011d025625e815e811f264412140518f121dbc3d1836f012a0cc43ea81a110822a6c3ff882500a2063c0c18991102e09d441f8543122e08c411b8a0104161c72028c1a110821c9c3ff88251322205c13a883f0a86245c1188237011e082c1048051130e292c50080cf0d4e177446d868d098e0dd427f83ed0dc103d600288d9108502564568316800b003402a8005012a02ae02380a586de1c143b187690ce60d8c053863903260e7c33a807d014a1d7c16d84c90476040c46e8349052e06a4126813f0d721aec35e868d06b6272406d827c814b0d8c053836f014a00fc4e08772814b19cc1b78759057223a402b89ae812b0034002806b00a9021e172830d03e6078c29780f5022210cc22a8085818e0aa4547406b86de0bdc023c49901ae007e0c9801e80771e0c4af878a805b00b43bc877d0eb222b414381c4805b09dc199400580d6015400680850326001406b8499003f09f412e4005832600140538639069e0e7c03e801f062618241728331038a2754064811b01fe08b41938349069606bc2ef82e3049a039c22083ff0211007e0c9807d0c7219d41cf834f05f603c42d4801f03a6264c131877d06760cca00fc19301e20afc38480db035623e426d83c30b7e09ca002c01f0192001418982e70c86064c15f8121008e00b447c899300a6029424380ab0cd615e4240826f0a5609141ae817706fa0aa414f825f06760902016c1930192021a002c01f01920b9c321826503260afc090811b01fe00b447c842113260294243866b0af2171c13785ad048a181c1ae80c1000a024c19d86f9144e086c04a4005800a1df2016c1930192046c07f80f10e120d3c173864304ba121c33585790076024c19d80e7066600b4304832704361be201dc643090e19ac07f800513361df2002c2e70c86182419889d5064e010401781af04060e3c2ca859b000a004200fc2e7038a051c187803b003e064c0a3833b0242022c4c9809980a6097a045c193010f046c08280f100fa0d3c38486430362121c33585790a0a004a00fc33b0c86099430881930e261f3c3e4875f0efa037c00f87f713261f6430f86230f9a01f40788087000619ac04585d50af20dd43eb4097869e280412385d9073100ee0a3833b0c860afc04b803b090e201a01dc19301e201f438488f90076249c12f834f02320a8c182409783260afc384834f028e0cec173830f038a190c13286110f921d7c3be80df003e1fdc3ec861f0c461f34043866b0af20a9c04587d70a860532045c099000a28fa043c47d09e2) (q (ReplayFast.packedGroup 6 0x18e40d08841047619d410385a70c4e1482004c0150192000c00488450f4610dc00d87bd000e06f4015874f001a053c1a68021100a05fc4868242802b000c00487a3086e006c3de8015029e00dc1a64015800600ac3a7800d8ede27a4121400980061e8c21b801b0f7a001c0de87290c5a01dc0a78a2500120d3400a807b12ae193c243857908a6059c144828b053605ba004c00300ee053c31687a3086e006c3de8007037a27543ea87ff104a013c00480a6800f10dc0018005108a18b45168003086e00144228007014e01dc0a7862d00361ef43ff8825002e0d340e2800c802f000c3d18437000a211400380a700ee053c316801b0f7a1ffc41281e713aa00363ea800985b6255c327849f091e145c2644007800610dc00288450c5a28b421b801b00061ef4173802b000a211403b814f0f46013c1a6830f03f200540048487000d00260a280af1512031c03f85eb086a07f2003c0030f46000c21b8005108a01dc027801b0f7a053c1a682ad146e20fa001c43700360024480802b086e006c004873d03261edc3d8870f14ba1f1400681bd002e1dec046801f00fa03c41098487008e001c09080190006014c4d640038006004c31a84c50d0e0af434c8058808f15e42c3866b0f7e17a44404007805610dc00d80090e7a036c067819314ba00343e28017011a007c10982bf03e21d743db87b10e1e011c21085c709b216a400389c90f7e071c34a4047805610dc00d80090e7a036c067819314ba00343e28017011a007c109848701e201f40f8875d0f6e1ec43878003002618d426289c9057a1a543da81c703d21efa00fc009086e006c015873d03261ec438780470096029c31c801f091212544d68a030005012e0238009086e006c3c9800d00561cf452e87c5002e1dec04681f10eba064c3db87b10e1e190c19f801f090e122424a8353024e15e42cc87bf0d6e05243f68121088600641ca84f70902042a023c009086e006c3c9800d00561cf452e87c5002e1dec04687b10e1e032406780db008e029c31c804b090e10e409387bf0e5a0192025c19311f202a2023c009086e006c015873d14ba1f1400b808d03e21d74321833f008e121c1a9859902e61ada023c4370036002401582190e79005e0048437003600ac0e4873c801f033c080811a80132974004800f054201ac46c800d037a012c004800f00560c3c17382d10dde0c4419681930e12202451087db0fe2005c31c80470b560c6c18c834900fa0694081868a80972974004800f0542185c035806701920034004800f0096064c3848809105a1e3c3ba809b0346226419687db003e122424a811b0242040c00c868d0dc218d45074067808e003a02fc07304b60a2c14280fb07fa020412980c101220df4536404b801e002452e82a100d60034004800f0056064c3848227037a1bbc0648993027e122424a804b11b220243f886390005012e0068009001e00ac0de8a5d0542089c37780c9035a04fa007c02b02ea002652e800f06760024025879100be0dbc023875880bf012c007833b0012017c05380470662098c3be405f801e0024198833b00961df452e8791032600340de82e7061e032404580990241012e0048193001e0cc452e800d00ce1c24025807d00be029c023809680bf0d8c02f40678012064c0078331067600340de8067014e18e402380a3061e17c416882e9014a1c242d584c911fe08ec1e38675009601f408182090452048442a80ab09b610e42b681aa81571a3c20186bb134902963e787130f921fdc06f87cd0fb2155c0e540a38012003c03380a70c72064c198800d0192028c11d82290241028e4c987130f92097424484950005019e0338009001a06f4173830f0192264c0458009001e00340de82e7061e03244c980670c860cc412e862514cd019e004800f0662297400681bd0e66203441887dd0146019c064830f0be2029c16d86390c0e08ec3018675040e189c15d884e80cf064c03e806681472974007800906621f740c9880d0e6601f4418800d037a0b9c18780c900cf264c09f849501e9002600783310676297400681bd005610dc3ab87390e7e019c1b1836d06de029c39d819d05b6073c402860300121d42033c02b001e0cc439f833b0e7200340de80670e6e028c05380ab061e17c405240ab814e06843a9887f09e60292010c15d095e00841e982570511029631c82db016e06843a986050e861c0411d839f0cea19dc103822b0452169c2d484c308ce14a4201874707660f22051c02b001e0cec39c8a5d0eae019c39b800d037a10dc173830f10fe03cc01b873b039e02cc3a84067893206340158194801f00ac52e8067014e02940738047001a06f400780a313aa098c19540a3801a06f452e8067014e029401580e70156003e0238639101a20c43c8800f0fba0b6c2d58467103e060424484c911ba0d2433a81030145003e3bb8a7d14461824064800f13ba227a073c7570e72017439b818d09320652052c067014e297400680ed0326011c08c80e70e12012c03e8097814a0e7c31c880d0eee1f7404b836b05b6132411d87ab0692040c11586e3131d039e03380ed0232029c023800d037a0c2418882eb05d22864073815b01e6119c3fb86d282b7064c32d80c9132600ac21b80fb002e1a5a007c00f0eed046652e800d037a00ac21b89d5144603244c9825d090e) (ReplayFast.packedGroup 6 0x1ea402880250056250a012c1110381008605785cd0662009401080f10f2200d4442805d88c61a02012c0af0bee0cc402082e50b9a007c02e802508ce019c3b3881f02aa29ec3ce4067803e0cc42a6809880bb007c198846700ba0d842f189d5038a06f40798923103e1b4c53d804f0f39017600f80af0b9a009419884670eee1d9c53d87f70eb601dc034808106be160c045402590de0622010c0af0bfe173425b886f00cd007e00f80210bf21804012846b0fb50096012801f004217e4022805d016e119412a4025803e00842fc86010bfe01142fb805d0f8621343ed810d065e290410d878f01ea009202ec46b003f00842fc8601008a1cfc25487550e7a007c02e80210c021cfc022873d0bf21d54198801f08c61d3c08080ec803f007c01080450e7a180439f85f90eaa0cc43ab85f705ca29fc2e680ef14f6055439d401f8042011439e86010e7e17e43aa83310eae03b42e6801f01dd017639c805d007d0406405873706de06640e24025844e17dc172846b109a0c0408684691482139c10f847f004a0dea07ac5cd08d62144426810d08ca11a42738843103a11fc0a58849055a28b43d440f188c61a0454640ef90de1cda00fc36113aa07140de887f003e225c3a840ed93761d52046c2db0c72023411d40e78c1613ac46740db8c86055c0a98487026e19ac1ae857904e1028e1a784c702da0c6c11a85d905ba19d44d985a9014500a6469802901b502de3ba81230f8502ce2aa80b680430084059404383ca010a013c60d004d029e30080a6802f0d9400b404385de010a012c17b0049039630687ae81c3011430b40278aaa009a06fc60f073900b6339802c81b70f541cd401186ca004206cc37104a100de178803681a30dc419f40cf86d20362061c367020d030627583a6817f0dac229406387f2018a05bc4eb096102ce047817480d70c0c17f81d90bb223bc42489b300d502be04780e5001f185c007405b90b61f6a007c08f001e231454c8a7500b62132035c84d0b4e093a02dc55509d60e2a025c1ed00a2250a00bc04f0e620d641ab8a4504a6096438381970dee01ec025400f801e1e44047895b10a1003e007808f002e1e3c31688c50cea16f430a4017811e12fc204895b10121cbc316857d12ae282c02d848f01c2034437086d700d5003e047800f10a2256c3c8400f811e02bc00b80b3001e256c316886f0586045c04787c3109a1dd4275867514f61ea40fd836b0dde231404d85790b7e16f444b8a050a1a0d0440e83910c1a087447d400f92b6023c404872f105a212454c800e802f023c00b80af8c2e1e3a00bc0b712b6023c3aa808f0f8620b4404862d10de29ec50588c512ae1dd43d480af002e123c077836b140e1f6c28b831a816f256c04783e68167023c53a87910a762142057c7c30f521fc402882ac815727043f840a9830e035c08d40a7846a19d410385a70a4d02961ca85410bb613ec06780db0c61028e35486c30421025e2d484cf0d5204143618097063500560c180148133015c16189d6812f08d416e8210812327f44fb408f88c6000a046c34703520842007c2c30a86172c49581d50c5a19d42d7864d091e282c2d4800309a2003c37286a90dc21b24373808d13f2108a046c54303aa24ac346810305be0c6a007c62d0586150c33a85af0b52247c2e581c3082e107c326848f0dc2222c3468183001d022e19889d5038a11c40de802f0262247c3b3879d0bc604d2040c77106d627540e281f903ce1bd2008c14500220582039c6050aa213ac465871e80d70bf42be892e80b70c0c0e8805a802312ac25981fd0c8a0042034c2e70299019e3b9806706d629ec3d3406793aa071437c81eb03ce211c2c887a680cb18442688220809712cc0b3404785ca0c8c1938a87017e14bc270805506de0dec07d829f004608e201bc10f0282031a00fc541003d00d6395864e805707e40f3870680431194001401f872a140a00bc7a9087a1dd2006c1bd064900260948055028e030c017838c800f14bc3c7400583ea04ea001c003001a10dc00d87bd002e21141b187eb0c7200ac3a7836f13ca1dbc00280070f1200243d187ff104a19dc00f87d500d200d200fc0d70c720b6c2d5834911ba04f41db824d04ce1bc40ab84a10d51005e001801f0faa005c01a401f800610dc00d87bd001a00ac3a7807706c21fac0a7862d0ffe209416d84c90b560d24328864f020611dc24f8a2e802f000c0038789086e006c3de833b001a01dc0a780090f460b943048591107e07d4021834d1445003600180070f1210dc00d87bd005600344228005037a00d419d808f13aa252402a83090faa029c17580fb138221042ac82610fc9003600180070f1210dc00d87bd00ee023c01a4007800600d4001802b0e9e10dc00d87bd000e005c422836f0019005e21b801b00061ef400380090f4601dc2c58a72802b063c353400986da0dac03b8844800f000c00389751085001e00180070012073c41f81bf039a10dc00d87bd037a27543ea8227002a21140d088410c0a1c7c2a884eb0b2a166c1d28017014e18e400cc23b133219d200bc64105ce04a415384830a4229b41ae82a90369005601580030e9e1ffc3938825118a15e42c085930e3e25344ab884108ea083c09786e48013000c3d1843700361ef400381bd13aa1f54004894306220c3c05385f10bce)))) (q (q (ReplayFast.packedGroup 6 0x1c2fb80450bfe18043e187ad0f820f5c00f8007008a0014010864300021d743e18369036600263de84251359001e00080050042007c08b84370006023c3e1877501ba002400387a900d6016a003c4b506d21cc4321804f000e0044383807b001a0b2c16480a1032e050c0b140118e620bd40a28a4506ba0a9412c819706fa058c008817d00fe285c37b400d86d21cc40f7807b01860a0c14582530b42065c06786f6800f12d41b487310c860894003819b00f20b2c0b18167028a0d4407e802f0f9500260478021000600043ba84b506d2190c00f80050f8603743c789b10f5211ec46b8204800f0da417683590c8629143988225009e005c4b982cb0e0e11bc12d400191b2001c00f80d7029e0014010843700120114000808f05fe216c2ec85df0fb601ac4d987a9109a02cc424806100b900263e1808f0bfe18043d6803f0f81001e002800701c225d43bd4007800a007c004801f000a035c01087c30f1e001c10282ff13d206f446b85d9103a167450289b31099002604785d1008a274c4f140078f860fcc3c7400591b2007c08b8021000a0034004878f0fb61804001802d00461dd41b78007006a098c3f840358eea12d41b7873105ce190c33582a7006a066c134811502b206e201ac4b506de00d42978307129d00d61b782e70c160c3c04d84f3042e04a42288528804700b42888005001a1f6c300800309a2007c00480230fe20b6c31c85ab06920bec33b813d024a0232011c01f029e00b4002800d0fb6180400180090f1e008408b8437004600d401d8848806b182c275855503ea04a4096850880470d8c15882bf0f5207b415a8943006a07b406189430fbe0d8c321860b0e6219ac2d086f70f02132c218848507b604a408a802308ae147428c823c807700841b18643000a00343ed8601000601f400f8005001a1f6c05480ff005a182c3008003004215e401d87a90b32168437b84cb08622324094881d09c615044b7403b803e001400687db030e035c09080a9020a00841b182e70c02000c268882d10121cbc00480db00da01c403782f3084e187405286f30d360162016c005001a21340558021000a00343ed8601000600b43ba84b506de2134004878f0c8619ac02082bf0af21dd42d686790076130442481d711cd010602587a8807714b443b402d800a003401687da806b197402f402d909a20b4404801f01ae16b4300800309a202a408289b30cf2175c31a86370c3a0fac1e840078f1e22642f1809b000e0c42006c0090042007c04785d10c021df419d833308c6274c3ea40058012008400f8117086e00143c7832d001a17dc2ff802d1099003600f8005004200243c7832d022e10dc001860f001a00b610d8047028e021a006c32d05ca21342d689c10cf21fc4260836309c2294423083ba800b0b9418980090042007c304808f066217442ff8463001a053c1b785e3005a27540e28005037a00d4233803b0ab2086c4ce81de806b1e3404986f8801b003401f878913a61d62006c9e510821dcc2338499124e206a004c9750012007c00680030c0226dc3ed400d8012003430084630fb50036004801f0586089c010864b022e10dc04787db0682068442680350eea0dbc25a8041100a05fc230881d121a00344c840418eea0dbc30582e70c8601540a3866b01ce014404d8579054e212427981af011602f201ac08f01010026010801f001201042fb85d10bfe17e4426803510861a0c3fb881d0772274c3ba836f01b21ea4194884903ba154c10e83b5013612bc0718090806b002402085f910121cc439785ff109a174c189801f058600843258117086e00d43f88067096a20140bf8197051a087c04a87a9065223740ee824b0a9a015c03b890c812b0dbc26f82b480cf01042fc801f0012019c3ba4091853a122a01ac7310069010630b80030012007c16182270042192c08b8437008202443ba836f096a20140bf8461103a24344c880c9037a1bba048c00900060206033801e80ef292c36180908083010400487310006008400f80358c860d8c01a837906ee02840338775096a065c33580770af2118440e808b01022122045c1cf123d0106004884d01560024426800300820082040c8e70996075a020c3630c8614dc2d6804100fb199c26e866a80ef1dd43d48051143500d61b186430c1a0b9408b843700ee13ac01a80e702520c3c219843101f6239c27e407786c60b94321884900ce1dd425a83590cd615e42b986f701a21ea40e7891f00b9019e4f4805d88c22072020c2c30af2171201ac643096a0d6404a89fb0ded0026189801f0042184404785d30b9a17442ff80090fe2118c2338035102e064c4e9807d0ece0dbc0e28349019205a408d40358c12019a004c60906620104172822706c601540a381bd019200d4231846700ba13ac44b800880bb0b0c54989de806b182423188410326046c07f8133035e0c9a010c0af008a17fc30085f900421f0c3d687c1006a1dec02e8966806b02bc02280210bf21f0c4d6801f044e02bc02280210bf21f0c21289e28043008405786010bf21f6c0fb87dd14f61e5452b820d0af2293c3eb4021815e17e42ff8021109a21442e685d3086e21bc3ba80350fe229ec3d4836b0692237452b8651026e09142bc8a99090e13ac0fd80bf140a143449883ac806b008405785f90b9a2144437877514f6) (ReplayFast.packedGroup 6 0xd1c1a486770cea0a4c09b84c10ade1a9421784db11ce121c447844b0111006632182e711820c3c1e6844d075d005e000800f0036000c00587db086e089c00a8843000a2074416872f1012192c00380190fe2005c3d481ed003e1dd40db820110d5007e16d86390c02064c264823b068e19dc33a848d020606a4149856f072e1a9436789c110a6150404b804907950066001800f0036005400280010c96001c08b86430032053c00b87a903da23044a180290799006600584370eea06dc07b81850371005e000881d002a076c4214003801e006c00a80050002001c08b883b000617fc3008019109a1f6c173821b065a1154270400f8002006c00a8843000e064c40e882d0e5e202400281170f1e002400b801f0fe2003c01087a914222432007c4370c961dd40db800e803f10b432182e711820f3401f860f0682220c14e8308802f0024216843700022074003878f00ae006c00a80050c96045c4248547002e1ea400f80230eea06dc07b80d91182251c37782150c7e195403181bd00560d040b38237006e067c15888628047001c08b80050002005400d80091086064c3c7881d00ae151c00b87a9003e1fc431c842d105a202408f80ff121a034c06480cb0dde06f40158233046e0bac063828f058204dc34b80230071007e321801d918204ac1e6401b800e000440e80151086064c002882d0e5e20241b1836d06de1fc43d487750c72007400f80210f1e006c3ed8601047619d410385a712d6229a010c0250c72064c02b82b9121a034c0c5811f01961a5c01040258c7204e4011c4c511b60d22010c03902120924358834705c21a2200fc001000a0dbc3ba8363002a207400381171076000c00c89e90f1d0076000800506da1ea440e80151086076c424401b865a183c04380c901f203ac08d870701fe227a00cc5f70bfe180442687db04360cb40238086802b0004010400f81ee06ea006c3431085002e172832d005d0026008800188ba002400780050676003400581f500aa1fc400089c11072030438f88750cbe00c4188400d801e001c231800d002a1fc431c8001106e1c8c4108835083626cc41c801b0fa600641d9860105b6150420d8639013a130c11d84c911ba19d41e08103035216a41cb40198ab218e4303809d014e006426080ff0161006e2ac833b05ca18f40ef851b01c900565248001106e20d43d0854114ca2732007c01508ba001c0078463001a000441a82c30a9a106c4cf85c9076616b40198838801f003c00ac00108ba1e1a007c00708c61174549800d00ae000416188370e461fec41a81930836200411b82bd0b920e4c27c84c509861204267400d80022052004c01f0011001600680050fb621443168601000e006c01d800f107619d44a68227103a20b43978809118a255c2b483f108ea1a1c37086a90b5e028c4d985c102ca16f42df869d0d5a005402980ad007a01041e2801d00e9006e00680050fb61e3c013883b00361f0c16980228037006c00680050fb61e3c01d87a9004e20ec0038117068201a43f882db0047003400287db10a218b430086750b4e001c00d881d0c060c64426820708b225b40258842800b0034428882d000e008c3e18025000a1fc2012c00d10a2006c01d87a9000220ec0208775009e03a4012870707520cf44a34023801a214400d860f004607d419682e506120c34021809b0eea128c41d80f901d61c1a011c01b001a2144416800700461fc401a803b0f5201043ba802d000a1f0a020c00d10a2127414c403b801a29ec428402d85ca273a011c007001a1e3c428862d105a1cbc404803500761f0c0228459108619d40168023118900ee003801b001a207422c884300761ea415680c914a900ee003800d103a006c17684591086295401d80c90eea00941b0829d10d500ee0038187001a214415c881d00ae20b4397880901a6047c09080b9007500fe3228764807723144ab862f0926164c0a886e50d2a06fc11781a904d500d60068010805f220c27040278c02003a010c0010169006e00683e8802f073c010400f801e2142006c017001a006c017803b066a1174013883d096e023a017c03b0c0e0f5c01f401b801a00d400b80070f22010401d881f108a2954064802f0f8a011422e801a80831e44020803b897200ea025c3b3133d010640f803f013e13ac2a882ed011e01143e2833101be044c4f48776807f12dc01dc08f013d00d60068064804715a44e2400593e60b54022862d077e0012006c45d0019001616a80450c5a0d244a68865118a228c0b58479019a001200cc60100310036231800d008a006a006c463002e003400083890f7500362318017000e008c00088150f7620d43c38a5501920034017c3310109008e00088150f7620d43c380570326008c19880690f420ae4474402d936a1b5c066877e80470004006c7d3058618040d0800d1071008615c8236802f117400b401f808a118c00d4017800220f438c88368023000441d400d8c5a19d42d388c50af216f4039400980021eea003c001000e0c84235800780021d3422e8754800b0fc4517400191b2001400083d9003d001646c8001000a1f0c04785ff0c021f043d6800708c60cd410d89ad0ab218f43de802708aa106c2d387bf0a82172415882bf023a240c3c981e10df9001e00287c3011e007c004800508c61f0a000c8d9000a)) (q (ReplayFast.packedGroup 3 0x43218459001e00743d4400f80020014005800908b2190c00788c1095a239c041400f8002000c3e18007000a002422c884903b229a40bc87748017001c00080030f86011440e872f1012001400587f10c720b5400a884303260d2446e839f0cea19dc026856f052a130c006800f0f521b3c1b881a714d21dd2007c26504960dcc0a7868a801b033405d811a8017000440e8007000a0da43ba818700061f0c06a801510860484029848d0c860114416872f1012003449388530d06131424380c50025000e000881d0e5e20240028007002a210c0c9801b001e000c00587db0c02005c42481f500321fc431c82db0476) (q (ReplayFast.packedGroup 1 0x11400287f10c720b5400a884303260d2446e839f0cea19dc026800d0ade0a5426186a509b600240d388e080131a2c346849b0dc1001600280090016) (ReplayFast.packedGroup 0 0x2364001845b0001000e00884670003001c00088090e5e20b440e80030f86))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1021965 : (runProg 6 (evenMask 217) (s1021965,get4 s1021965 0) p1021965).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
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
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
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
  intro h28 h30 h31 h32 h43 h56 h58 h63 h107 h108 h122 h160
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u160 := posOk (f:=f) (i:=160) ((endpointIff z 31 (by decide)).mpr h160)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u206 := (R u160 Z3614 160)
  have u208 := (R u160 Z3615 160)
  have u210 := (R u160 Z3616 160)
  have u212 := (R u160 Z3617 160)
  have u215 := (R u160 Z3619 160)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u170 := (R Z3715 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u179 := (R Z3792 u216 216)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3832 u216 216)
  have u185 := (R Z3841 u216 216)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3864 u216 216)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3879 u216 216)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3886 u216 216)
  have u5 := Z3893
  have u69 := Z3894
  have u136 := (R Z3395 u211 211)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3510 u209 209)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have good : Claims4 f s1021965 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4090,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z912,Z1957,(R u63 (R u57 Z3012 57) 63)⟩,⟨(R Z295 u69 69),Z1121,(R u101 Z2317 101),(R (R (R Z3314 u96 96) u120 120) u127 127)⟩,⟨Z494,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2566 u58 58) u178 178),Z3895⟩,⟨Z759,(R u37 (R u1 Z1666 1) 37),Z2762,Z3986⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4114,(R u65 Z62 65),(R u65 Z62 65)⟩,Z964,(R u56 Z2031 56),(R u108 Z3095 108)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u71 Z1165 71),Z2347,Z3375⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1388,Z2642,Z3920⟩,⟨(R Z810 u96 96),Z1752,Z2799,Z4008⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4148,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1021,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3137 121)⟩,⟨(R u65 Z418 65),(R u32 Z1199 32),Z2382,Z3495⟩,⟨Z626,(R Z1445 u96 96),(R u56 Z2659 56),Z3944⟩,⟨Z866,(R (R Z1839 u44 44) u164 164),(R u56 Z2863 56),Z4029⟩⟩,⟨⟨Z183,(R Z1073 u69 69),(R u108 (R u107 Z2254 107) 108),Z3200⟩,⟨Z460,(R u57 Z1253 57),Z2485,Z3665⟩,⟨Z701,Z1532,Z2693,Z3964⟩,⟨Z891,(R u101 (R Z1904 u69 69) 101),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4097,(R u65 Z23 65),(R u65 Z23 65)⟩,Z919,(R u37 (R u7 Z1974 7) 37),(R u121 Z3029 121)⟩,⟨(R u7 Z305 7),Z1127,Z2330,Z3319⟩,⟨(R Z519 u43 43),(R Z1336 u122 122),(R Z2589 u122 122),Z3899⟩,⟨Z771,(R u101 (R u65 Z1692 65) 101),(R u56 Z2767 56),Z3992⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4121,(R u65 Z66 65),(R u65 Z66 65)⟩,Z973,(R u57 Z2074 57),(R Z3100 u122 122)⟩,⟨(R u7 Z340 7),(R u71 Z1172 71),Z2358,Z3385⟩,⟨(R u108 Z582 108),Z1392,Z2646,Z3926⟩,⟨(R u1 Z823 1),Z1758,(R u63 (R u56 Z2808 56) 63),Z4014⟩⟩,⟨⟨⟨Z152,Z4155,Z152,Z152⟩,Z1025,(R u108 Z2154 108),(R Z3155 u127 127)⟩,⟨Z440,Z1209,(R Z2404 u43 43),Z3506⟩,⟨Z635,(R (R (R Z1470 u30 30) u31 31) u157 157),(R u56 Z2664 56),Z3949⟩,⟨Z873,(R (R Z1843 u44 44) u164 164),(R (R (R u56 Z2884 56) u64 64) u184 184),Z4036⟩⟩,⟨⟨Z247,Z1083,(R u108 (R u107 Z2258 107) 108),(R Z3207 u122 122)⟩,⟨Z473,(R u121 Z1270 121),(R u57 Z2497 57),Z3703⟩,⟨(R u7 Z716 7),Z1536,(R u37 Z2703 37),Z3969⟩,⟨Z897,(R u37 Z1909 37),(R u121 Z2939 121),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4103,(R u65 Z32 65),(R u65 Z32 65)⟩,Z940,(R u101 (R u71 Z2000 71) 101),Z3052⟩,⟨(R u71 Z320 71),(R u7 Z1139 7),Z2336,Z3324⟩,⟨(R u107 Z535 107),(R Z1340 u122 122),Z2594,Z3904⟩,⟨Z776,Z1712,Z2771,Z3997⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4128,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z992 u28 28) u148 148),(R u121 (R u107 Z2102 107) 121),(R u57 Z3111 57)⟩,⟨(R u71 Z365 71),Z1182,Z2369,Z3424⟩,⟨(R u108 Z591 108),Z1424,Z2651,Z3934⟩,⟨(R u65 Z843 65),Z1762,(R u63 Z2817 63),Z4020⟩⟩,⟨⟨⟨Z158,Z4165,Z158,Z158⟩,(R Z1049 u5 5),(R u108 (R u107 Z2198 107) 108),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z450,Z1235,Z2435,Z3525⟩,⟨Z670,Z1487,Z2675,Z3954⟩,⟨Z878,(R u37 (R Z1888 u5 5) 37),(R u57 Z2921 57),Z4040⟩⟩,⟨⟨Z267,(R (R Z1100 u30 30) u150 150),(R u108 Z2266 108),(R u63 Z3228 63)⟩,⟨Z480,(R u121 Z1277 121),(R u121 Z2525 121),Z3752⟩,⟨(R u71 Z736 71),Z1546,(R u101 Z2729 101),Z3974⟩,⟨Z903,(R u37 Z1913 37),(R u121 Z2943 121),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4108,(R u1 Z38 1),(R u1 Z38 1)⟩,Z948,(R u56 Z2025 56),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u188 188)⟩,⟨(R u71 Z328 71),(R (R Z1151 u31 31) u151 151),Z2342,Z3351⟩,⟨Z548,(R (R (R Z1363 u28 28) u31 31) u155 155),Z2623,Z3908⟩,⟨Z795,Z1729,Z2788,Z4003⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4135,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1017,Z2124,(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u1 Z389 1),(R u32 Z1193 32),Z2373,Z3445⟩,⟨Z602,Z1434,Z2655,Z3940⟩,⟨(R u65 Z856 65),(R u107 Z1799 107),(R (R Z2856 u120 120) u127 127),Z4024⟩⟩,⟨⟨Z164,Z1058,(R u108 (R u107 Z2250 107) 108),Z3188⟩,⟨Z454,(R u57 Z1245 57),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3645⟩,⟨Z679,Z1496,Z2682,Z3960⟩,⟨Z882,(R u101 Z1896 101),(R u57 Z2925 57),Z4045⟩⟩,⟨⟨Z287,Z1109,(R u37 Z2291 37),(R (R (R u63 (R Z3235 u31 31) 63) u64 64) u191 191)⟩,⟨Z486,Z1296,Z2560,Z3823⟩,⟨(R u71 Z746 71),Z1591,Z2753,Z3980⟩,⟨Z907,(R u101 Z1938 101),(R u63 (R u57 Z3000 57) 63),Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4091,(R u65 Z19 65),(R u65 Z19 65)⟩,Z913,(R u37 (R u7 Z1962 7) 37),(R u57 Z3014 57)⟩,⟨(R Z296 u69 69),Z1123,(R u101 Z2320 101),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩,⟨Z496,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z2567 u58 58) u178 178),Z3896⟩,⟨(R u32 Z764 32),(R u37 (R u1 Z1672 1) 37),(R u56 Z2764 56),Z3987⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4115,(R u65 Z63 65),(R u65 Z63 65)⟩,Z966,Z2033,Z3096⟩,⟨Z334,(R u71 Z1167 71),Z2348,Z3380⟩,⟨Z574,Z1389,Z2643,Z3921⟩,⟨Z811,Z1754,(R Z2802 u120 120),Z4010⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4150,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1022,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3138 121)⟩,⟨(R u65 Z422 65),(R u56 (R u32 Z1200 32) 56),(R u63 Z2385 63),Z3500⟩,⟨Z628,(R Z1446 u96 96),(R u56 Z2660 56),Z3946⟩,⟨Z868,(R (R Z1840 u44 44) u164 164),(R (R (R u56 Z2880 56) u64 64) u184 184),Z4031⟩⟩,⟨⟨Z184,(R Z1075 u69 69),(R u108 (R u107 Z2255 107) 108),Z3204⟩,⟨Z467,(R u57 Z1254 57),Z2488,Z3666⟩,⟨Z702,Z1533,(R Z2698 u120 120),Z3966⟩,⟨Z892,Z1905,(R u121 Z2935 121),Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4098,(R u65 Z25 65),(R u65 Z25 65)⟩,Z922,(R u101 (R u71 Z1988 71) 101),(R u121 (R u107 Z3039 107) 121)⟩,⟨(R u7 Z306 7),Z1128,Z2332,Z3321⟩,⟨Z522,(R Z1337 u122 122),(R Z2591 u122 122),Z3900⟩,⟨Z773,(R u101 (R u65 Z1698 65) 101),(R u56 Z2768 56),Z3993⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4123,(R u65 Z67 65),(R u65 Z67 65)⟩,Z974,(R Z2086 u43 43),Z3105⟩,⟨(R u7 Z341 7),(R u71 Z1174 71),Z2359,Z3386⟩,⟨(R u108 Z585 108),Z1393,Z2647,Z3928⟩,⟨(R u1 Z830 1),Z1759,(R u56 Z2810 56),Z4015⟩⟩,⟨⟨⟨Z155,Z4156,Z155,Z155⟩,Z1028,(R u108 Z2158 108),Z3158⟩,⟨Z441,Z1220,(R u107 Z2409 107),Z3521⟩,⟨Z644,(R (R (R Z1471 u30 30) u31 31) u157 157),(R u56 Z2665 56),Z3950⟩,⟨Z875,(R (R Z1844 u44 44) u164 164),(R (R (R u56 Z2885 56) u64 64) u184 184),Z4037⟩⟩,⟨⟨Z259,(R (R Z1097 u30 30) u150 150),(R u108 (R u107 Z2259 107) 108),(R Z3209 u122 122)⟩,⟨Z476,(R u121 Z1271 121),(R u121 Z2516 121),Z3742⟩,⟨(R u7 Z720 7),Z1543,(R u37 Z2710 37),Z3970⟩,⟨Z899,(R u37 Z1910 37),(R u121 Z2940 121),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4104,(R u65 Z33 65),(R u65 Z33 65)⟩,Z943,Z2011,(R (R (R (R Z3073 u44 44) u58 58) u64 64) u188 188)⟩,⟨(R u71 Z321 71),(R u7 Z1141 7),Z2339,Z3325⟩,⟨(R u107 Z538 107),Z1341,Z2613,Z3905⟩,⟨(R u32 Z777 32),Z1724,Z2773,Z3999⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4129,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z994 u28 28) u148 148),(R u121 (R u107 Z2106 107) 121),(R u57 Z3112 57)⟩,⟨(R u71 Z366 71),(R u32 Z1187 32),Z2370,Z3427⟩,⟨(R u108 Z592 108),Z1428,(R u56 Z2652 56),Z3935⟩,⟨(R u65 Z847 65),Z1765,(R u63 Z2821 63),Z4021⟩⟩,⟨⟨Z159,Z1051,(R u108 (R u107 Z2200 107) 108),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z451,(R u57 Z1239 57),Z2437,Z3613⟩,⟨(R (R Z673 u30 30) u142 142),Z1489,Z2676,Z3955⟩,⟨Z879,(R u101 Z1889 101),(R u57 Z2922 57),Z4041⟩⟩,⟨⟨(R Z269 u5 5),(R (R Z1102 u30 30) u150 150),(R u108 Z2269 108),(R (R (R u63 Z3232 63) u64 64) u191 191)⟩,⟨Z483,(R u121 Z1279 121),(R u121 Z2529 121),Z3753⟩,⟨(R u71 Z739 71),(R Z1547 u96 96),(R u101 Z2736 101),Z3975⟩,⟨Z904,(R u37 Z1915 37),(R u121 Z2944 121),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4109,(R u1 Z41 1),(R u1 Z41 1)⟩,Z952,(R u56 Z2028 56),(R (R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64) u188 188)⟩,⟨(R u71 Z330 71),(R u71 Z1158 71),Z2344,Z3353⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z1364 u28 28) u31 31) u155 155),Z2632,Z3913⟩,⟨Z799,Z1732,Z2796,Z4004⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4137,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1018,Z2126,(R u57 Z3123 57)⟩,⟨(R u1 Z398 1),Z1194,Z2374,Z3446⟩,⟨Z605,Z1435,Z2656,Z3941⟩,⟨Z859,Z1814,(R (R Z2857 u120 120) u127 127),Z4025⟩⟩,⟨⟨Z178,Z1060,(R u108 (R u107 Z2251 107) 108),Z3193⟩,⟨Z455,(R u57 Z1248 57),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3651⟩,⟨Z690,Z1497,Z2687,Z3961⟩,⟨Z884,(R u101 Z1898 101),(R u57 Z2926 57),Z4047⟩⟩,⟨⟨Z290,Z1112,(R Z2299 u173 173),(R (R (R u63 (R Z3236 u31 31) 63) u64 64) u191 191)⟩,⟨Z488,(R (R (R Z1309 u28 28) u30 30) u154 154),(R (R Z2562 u58 58) u178 178),Z3854⟩,⟨(R u71 Z748 71),(R (R Z1603 u96 96) u127 127),(R u56 Z2754 56),Z3981⟩,⟨Z908,(R u101 Z1939 101),(R u57 Z3001 57),Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4092,(R u65 Z21 65),(R u65 Z21 65)⟩,Z916,(R u37 (R u7 Z1971 7) 37),(R u121 Z3027 121)⟩,⟨(R u7 Z303 7),Z1124,Z2325,Z3317⟩,⟨Z499,Z1315,Z2568,Z3897⟩,⟨(R u32 Z768 32),(R u37 (R u1 Z1677 1) 37),(R u56 Z2765 56),Z3989⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4118,(R u65 Z64 65),(R u65 Z64 65)⟩,Z969,Z2064,(R u108 Z3097 108)⟩,⟨(R u7 Z335 7),(R u71 Z1169 71),Z2353,Z3382⟩,⟨(R u108 Z576 108),Z1390,Z2644,Z3922⟩,⟨(R u1 Z814 1),Z1755,(R Z2803 u120 120),Z4011⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4151,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1023,(R (R Z2142 u58 58) u170 170),(R u121 Z3149 121)⟩,⟨(R u65 Z424 65),(R u56 Z1201 56),(R u63 Z2392 63),Z3503⟩,⟨Z631,Z1447,Z2662,Z3947⟩,⟨Z869,(R Z1841 u164 164),(R (R (R u56 Z2881 56) u64 64) u184 184),Z4032⟩⟩,⟨⟨Z189,Z1076,(R u108 (R u107 Z2256 107) 108),(R Z3205 u122 122)⟩,⟨Z469,(R u121 Z1265 121),(R u57 Z2490 57),Z3670⟩,⟨Z703,Z1534,(R Z2699 u120 120),Z3967⟩,⟨Z894,(R u37 Z1906 37),(R u121 Z2936 121),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4099,(R u65 Z26 65),(R u65 Z26 65)⟩,Z924,(R u101 (R u71 Z1997 71) 101),(R u121 Z3040 121)⟩,⟨(R u7 Z314 7),Z1129,Z2333,Z3322⟩,⟨(R u107 Z529 107),(R Z1338 u122 122),(R Z2592 u122 122),Z3902⟩,⟨(R u32 Z774 32),(R u101 (R u65 Z1703 65) 101),(R u56 Z2769 56),Z3994⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4126,(R u65 Z68 65),(R u65 Z68 65)⟩,Z986,(R u121 (R u107 Z2093 107) 121),(R u63 (R u57 Z3106 57) 63)⟩,⟨(R Z360 u136 136),(R u71 Z1175 71),Z2361,Z3388⟩,⟨(R u108 Z587 108),Z1422,(R u56 Z2648 56),Z3930⟩,⟨(R Z833 u145 145),Z1760,(R u63 (R u56 Z2811 56) 63),Z4017⟩⟩,⟨⟨⟨Z156,Z4159,Z156,Z156⟩,Z1032,Z2161,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z443,(R (R Z1232 u96 96) u120 120),(R u107 Z2421 107),Z3522⟩,⟨(R Z651 u69 69),(R (R Z1473 u31 31) u157 157),(R u56 Z2666 56),Z3951⟩,⟨Z876,(R u108 Z1859 108),(R u57 Z2919 57),Z4038⟩⟩,⟨⟨Z261,(R (R Z1098 u30 30) u150 150),(R u108 Z2263 108),(R Z3210 u122 122)⟩,⟨Z477,(R u121 Z1274 121),(R u121 Z2519 121),Z3745⟩,⟨(R u7 Z723 7),Z1544,(R u37 Z2712 37),Z3971⟩,⟨Z901,(R u37 Z1911 37),(R u121 Z2941 121),Z4059⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4105,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z945,Z2022,(R (R (R (R Z3074 u28 28) u58 58) u64 64) u188 188)⟩,⟨(R u71 Z322 71),(R u7 Z1145 7),Z2340,Z3327⟩,⟨Z540,Z1355,(R Z2615 u179 179),Z3906⟩,⟨(R u32 Z778 32),Z1726,Z2784,Z4000⟩⟩,⟨⟨⟨Z87,Z4133,Z87,Z87⟩,(R (R Z995 u28 28) u148 148),(R u121 Z2109 121),(R u63 (R u57 Z3116 57) 63)⟩,⟨(R u71 Z368 71),(R u56 Z1189 56),Z2371,Z3430⟩,⟨Z593,Z1429,(R u56 Z2653 56),Z3936⟩,⟨(R u65 Z849 65),(R Z1787 u43 43),(R u63 Z2824 63),Z4022⟩⟩,⟨⟨Z160,Z1054,(R u108 (R u107 Z2205 107) 108),Z3186⟩,⟨Z452,(R u57 Z1242 57),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3632⟩,⟨(R (R Z675 u30 30) u142 142),Z1494,Z2677,Z3957⟩,⟨Z880,(R u101 Z1892 101),(R u57 Z2923 57),Z4043⟩⟩,⟨⟨(R Z272 u5 5),Z1104,(R u37 Z2278 37),(R (R (R u63 (R Z3233 u31 31) 63) u64 64) u191 191)⟩,⟨Z484,(R u121 Z1280 121),(R u121 Z2532 121),Z3755⟩,⟨(R u71 Z742 71),(R Z1550 u96 96),(R u101 Z2742 101),Z3977⟩,⟨Z905,(R u101 Z1936 101),(R (R u121 Z2945 121) u122 122),Z4079⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4111,(R u1 Z42 1),(R u1 Z42 1)⟩,Z958,Z2029,(R u108 Z3084 108)⟩,⟨(R u71 Z331 71),(R u71 Z1161 71),Z2345,Z3372⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R Z1365 u28 28) u155 155),Z2636,Z3914⟩,⟨(R Z807 u96 96),Z1735,Z2797,Z4005⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4138,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1019,Z2135,(R u57 Z3124 57)⟩,⟨(R Z410 u137 137),(R u56 Z1195 56),Z2375,Z3449⟩,⟨Z609,Z1440,Z2657,Z3942⟩,⟨Z864,Z1818,(R u56 Z2860 56),Z4027⟩⟩,⟨⟨Z179,Z1067,(R u108 (R u107 Z2252 107) 108),Z3198⟩,⟨Z456,(R u57 Z1250 57),(R u108 Z2473 108),Z3661⟩,⟨Z696,Z1498,Z2688,Z3962⟩,⟨Z885,(R u101 Z1899 101),(R u57 Z2927 57),Z4048⟩⟩,⟨⟨Z291,Z1115,(R u101 Z2307 101),Z3302⟩,⟨Z490,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z2563 u58 58) u178 178),Z3866⟩,⟨(R u71 Z751 71),(R (R Z1604 u96 96) u127 127),(R u56 Z2755 56),Z3982⟩,⟨Z909,(R u101 Z1940 101),(R u57 Z3003 57),Z4086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4094,(R u65 Z22 65),(R u65 Z22 65)⟩,Z917,(R u37 (R u7 Z1973 7) 37),(R u121 (R u107 Z3028 107) 121)⟩,⟨(R u7 Z304 7),Z1126,Z2329,Z3318⟩,⟨(R Z515 u43 43),Z1328,(R Z2588 u122 122),Z3898⟩,⟨(R u32 Z770 32),(R u37 (R u1 Z1678 1) 37),(R u56 Z2766 56),Z3990⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4119,(R u65 Z65 65),(R u65 Z65 65)⟩,Z970,(R u57 Z2070 57),(R u108 Z3098 108)⟩,⟨(R u7 Z338 7),(R u71 Z1171 71),Z2354,Z3384⟩,⟨(R u108 Z579 108),Z1391,Z2645,Z3925⟩,⟨(R u1 Z817 1),Z1757,Z2806,Z4012⟩⟩,⟨⟨⟨Z141,Z4153,Z141,Z141⟩,Z1024,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3150 121)⟩,⟨Z436,(R u56 (R u32 Z1202 32) 56),(R u63 Z2398 63),Z3505⟩,⟨Z632,(R (R (R Z1469 u30 30) u31 31) u157 157),Z2663,Z3948⟩,⟨Z871,(R (R Z1842 u44 44) u164 164),(R (R (R u56 Z2883 56) u64 64) u184 184),Z4034⟩⟩,⟨⟨Z190,Z1082,(R u108 (R u107 Z2257 107) 108),(R Z3206 u122 122)⟩,⟨Z472,(R u121 Z1268 121),(R u57 Z2493 57),Z3690⟩,⟨Z704,Z1535,Z2700,Z3968⟩,⟨Z895,(R u37 Z1907 37),(R u121 Z2938 121),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4100,(R u65 Z31 65),(R u65 Z31 65)⟩,Z926,(R u101 (R u71 Z1999 71) 101),(R u121 (R u107 Z3041 107) 121)⟩,⟨(R u7 (R Z317 u5 5) 7),(R u7 Z1135 7),Z2335,Z3323⟩,⟨Z531,(R Z1339 u122 122),(R Z2593 u122 122),Z3903⟩,⟨(R u32 Z775 32),(R u101 (R u65 Z1704 65) 101),Z2770,Z3996⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4127,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z991 u28 28) u148 148),(R u121 Z2096 121),(R u57 Z3110 57)⟩,⟨(R u71 Z362 71),Z1177,Z2365,Z3390⟩,⟨(R u108 Z588 108),Z1423,Z2650,Z3933⟩,⟨(R u65 Z840 65),Z1761,(R u63 (R u56 Z2815 56) 63),Z4018⟩⟩,⟨⟨⟨Z157,Z4160,Z157,Z157⟩,(R Z1046 u5 5),(R Z2168 u122 122),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z444,(R (R Z1233 u96 96) u120 120),(R Z2432 u127 127),Z3524⟩,⟨Z652,Z1475,Z2667,Z3953⟩,⟨Z877,Z1867,(R u57 Z2920 57),Z4039⟩⟩,⟨⟨Z264,(R Z1099 u150 150),(R u108 Z2265 108),(R u63 Z3225 63)⟩,⟨Z478,(R u121 Z1276 121),(R u121 Z2523 121),Z3746⟩,⟨(R u71 Z733 71),Z1545,(R u37 Z2716 37),Z3973⟩,⟨Z902,(R u37 Z1912 37),(R u121 Z2942 121),Z4060⟩⟩⟩,⟨⟨⟨⟨Z35,Z4107,Z35,Z35⟩,Z947,(R u56 Z2023 56),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64) u188 188)⟩,⟨(R u71 Z327 71),(R u7 Z1148 7),Z2341,Z3328⟩,⟨Z546,(R (R (R Z1362 u28 28) u31 31) u155 155),(R Z2616 u179 179),Z3907⟩,⟨Z788,Z1728,Z2786,Z4001⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4134,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z996 u28 28) u148 148),Z2117,(R u63 (R u57 Z3117 57) 63)⟩,⟨Z387,(R u56 (R u32 Z1191 32) 56),Z2372,Z3443⟩,⟨Z599,Z1430,(R u56 Z2654 56),Z3939⟩,⟨(R u65 Z853 65),(R Z1791 u43 43),Z2845,Z4023⟩⟩,⟨⟨Z161,Z1056,(R u107 Z2222 107),Z3187⟩,⟨Z453,(R u57 Z1244 57),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3644⟩,⟨(R (R Z678 u30 30) u142 142),Z1495,Z2681,Z3958⟩,⟨Z881,(R u101 Z1895 101),(R u57 Z2924 57),Z4044⟩⟩,⟨⟨Z284,Z1108,(R u37 Z2285 37),(R (R (R u63 (R Z3234 u31 31) 63) u64 64) u191 191)⟩,⟨Z485,Z1288,Z2557,Z3756⟩,⟨(R u71 Z745 71),Z1590,Z2748,Z3978⟩,⟨Z906,(R u101 Z1937 101),Z2999,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4112,(R u1 Z45 1),(R u1 Z45 1)⟩,Z961,(R u56 Z2030 56),Z3085⟩,⟨(R u71 Z332 71),(R u71 Z1163 71),Z2346,Z3373⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z1366 u28 28) u31 31) u155 155),Z2641,Z3916⟩,⟨(R Z809 u96 96),Z1750,Z2798,Z4007⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4147,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1020,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3136 121)⟩,⟨(R u65 Z415 65),(R u56 (R u32 Z1197 32) 56),Z2377,Z3488⟩,⟨(R Z621 u5 5),(R Z1442 u96 96),(R u56 Z2658 56),Z3943⟩,⟨Z865,Z1831,(R u56 Z2862 56),Z4028⟩⟩,⟨⟨Z181,(R Z1072 u69 69),(R u108 (R u107 Z2253 107) 108),Z3199⟩,⟨Z459,(R u57 Z1251 57),(R u108 Z2480 108),Z3663⟩,⟨Z699,Z1531,Z2689,Z3963⟩,⟨Z887,(R u101 Z1901 101),(R u57 Z2928 57),Z4051⟩⟩,⟨⟨Z293,Z1117,(R u101 Z2311 101),(R (R (R Z3312 u96 96) u120 120) u127 127)⟩,⟨Z493,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z2565 u58 58) u178 178),Z3868⟩,⟨Z758,Z1659,(R u56 Z2757 56),Z3983⟩,⟨Z910,(R u101 Z1941 101),(R u63 (R u57 Z3010 57) 63),Z4089⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1021965 ok1021965)
