import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1482805) (lf 139104396091597) (lf 12080701492)) (node (lf 5570224147) (lf 140200686117051) (lf 16980599019) (lf 12886278184)) (node (lf 1318945) (lf 1728595) (lf 3195163) (lf 1572943)) (node (lf 792726454291169416) (lf 7181492323) (lf 3359067) (lf 792726454291169416))) (node (node (lf 78582687194285503361908741) (lf 100617327796375) (lf 8855513644349823500462) (lf 15301927012)) (node (lf 46732801155093) (lf 1728707) (lf 115457138711704186634747998) (lf 11543273516)) (node (lf 8338730055520019054755) (lf 122059885166742) (lf 3457321) (lf 15435874371)) (node (lf 11068532859376786243596) (lf 1892455) (lf 3457381) (lf 11068532859376786243596))) (node (node (lf 22541666230281) (lf 11585104749883086422042) (lf 1007735) (lf 548888)) (node (lf 31337759285257) (lf 180325276237832) (lf 3227907) (lf 13893009460)) (node (lf 55528894275589) (lf 53332555767885) (lf 3424567) (lf 16107823216)) (node (lf 16040583343) (lf 1974441) (lf 3457393) (lf 16040583343))) (node (node (lf 1695903) (lf 12148121757) (lf 137454121795762) (lf 12886179868)) (node (lf 15944730714125) (lf 1695823) (lf 3211535) (lf 131953610063926)) (node (lf 56628540203047) (lf 12913288357382577569822) (lf 3457353) (lf 126459138850916)) (node (lf 132504104607889) (lf 68727060930661) (lf 3539325) (lf 132504104607889)))) (node (node (node (lf 1597573) (lf 1387139475112869908) (lf 139104127393965) (lf 1572871)) (node (lf 7748434236364146507923) (lf 140200686117039) (lf 17114816731) (lf 13892911144)) (node (lf 53328528777241) (lf 12470404363979179180050) (lf 3391773) (lf 15302393956)) (node (lf 58827831877675) (lf 8634112179769926238370) (lf 3318163) (lf 58827831877675))) (node (node (lf 188423) (lf 100617260679318) (lf 62129856946257) (lf 16107233392)) (node (lf 99516339626117) (lf 6778626117) (lf 115457138711701987074490430) (lf 11543511084)) (node (lf 55528088969251) (lf 6107586587) (lf 3440941) (lf 16913031292)) (node (lf 3288719399) (lf 13208400242012121219110) (lf 3408231) (lf 3288719399))) (node (node (lf 92918464454789) (lf 12953542813) (lf 1007715) (lf 688152)) (node (lf 10330428896601853558792) (lf 1679555) (lf 3326211) (lf 126455917625396)) (node (lf 95119098552453) (lf 68725987057693) (lf 3359035) (lf 17047347326)) (node (lf 62125695688745) (lf 16040960235) (lf 3359091) (lf 62125695688745))) (node (node (lf 1140957193) (lf 1135009372759752860) (lf 1684415537855905846) (lf 13892812828)) (node (lf 10478164982626875768844) (lf 909391) (lf 3326223) (lf 13087752250)) (node (lf 127005875314855) (lf 70925010329693) (lf 3195211) (lf 131956831289446)) (node (lf 3557187619) (lf 68727060930605) (lf 3441023) (lf 3557187619)))) (node (node (node (lf 1597587) (lf 99517749035156) (lf 69826572574827) (lf 1695751)) (node (lf 46730922074131) (lf 140200551833759) (lf 1711438235534573676) (lf 126455112319016)) (node (lf 106113677910173) (lf 1531274456545771588) (lf 3211553) (lf 17047224446)) (node (lf 1053944579064430763) (lf 1603340847750594628) (lf 3440993) (lf 1053944579064430763))) (node (node (lf 1237127) (lf 31339772813337) (lf 13577380161132323242032) (lf 17046757502)) (node (lf 1237015) (lf 55531042086981) (lf 140204511576254) (lf 138550008840236)) (node (lf 29140078370853) (lf 14832853203) (lf 3375413) (lf 1695828)) (node (lf 7449468971) (lf 16040911015) (lf 3309933) (lf 7449468971))) (node (node (lf 9887797112474236461060) (lf 16980074677) (lf 811059) (lf 16107044888)) (node (lf 32437673631771) (lf 1925327) (lf 3457285) (lf 102266795671606)) (node (lf 125906229436549) (lf 68725718491165) (lf 3309887) (lf 16107044948)) (node (lf 62125695639569) (lf 16040943787) (lf 3187075) (lf 62125695639569))) (node (node (lf 5435957257) (lf 69823216705591) (lf 8389615707) (lf 126454307012636)) (node (lf 6375612447) (lf 1958095) (lf 3277079) (lf 12483035194)) (node (lf 31338833174565) (lf 12987084341976450695248) (lf 3342667) (lf 139654083887216)) (node (lf 3959840803) (lf 59930162339885) (lf 1105944) (lf 3959840803)))) (node (node (node (lf 872488965) (lf 93696104730989123407855654) (lf 110620845065368920025317422) (lf 1106004)) (node (lf 29139004497941) (lf 581699) (lf 16980599021) (lf 98967589650476)) (node (lf 87650737709102135901454371) (lf 1531274456545656852) (lf 3227943) (lf 786499)) (node (lf 59926672416811) (lf 1603340847750348836) (lf 3539297) (lf 59926672416811))) (node (node (lf 1140924421) (lf 34638576050203) (lf 13577380161132188794928) (lf 12080021528)) (node (lf 10256632915856606773254) (lf 1035941177349128326) (lf 70927023841377) (lf 12886376500)) (node (lf 55528894308389) (lf 68725987057755) (lf 3506485) (lf 15302516836)) (node (lf 11745452199) (lf 1892521) (lf 3342703) (lf 11745452199))) (node (node (lf 1433745) (lf 16980123829) (lf 2056403) (lf 94568469331996)) (node (lf 10404369013426501148690) (lf 5436448781) (lf 3547567) (lf 12214501430)) (node (lf 30239724216359) (lf 1826911) (lf 3342663) (lf 15435874400)) (node (lf 106114751766697) (lf 62129722712109) (lf 3416479) (lf 106114751766697))) (node (node (lf 1204243) (lf 69823216672799) (lf 8523833403) (lf 94569274638376)) (node (lf 6375858207) (lf 53331750395921) (lf 3424537) (lf 138550948364346)) (node (lf 10920724719606218145800) (lf 12987084341976316379168) (lf 3424597) (lf 10920724719606218145800)) (node (lf 12148170899) (lf 132507057873069) (lf 11275395112) (lf 12148170899))))) (node (node (node (node (lf 1106053) (lf 31339638464533) (lf 139104396091565) (lf 12214919222)) (node (lf 82814444134824463330082835) (lf 106115691372719) (lf 16980599003) (lf 11274838056)) (node (lf 53328528793629) (lf 6107603027) (lf 3244315) (lf 1695936)) (node (lf 1400875) (lf 6913024035) (lf 3490139) (lf 1400875))) (node (node (lf 13221666949) (lf 105015642742935) (lf 9372026984762365821102) (lf 15435874311)) (node (lf 29139004465157) (lf 1859779) (lf 115457138711704186634747966) (lf 13087637548)) (node (lf 1351717) (lf 6376104027) (lf 3506473) (lf 16107044931)) (node (lf 15906218155) (lf 65428391780423) (lf 3506533) (lf 15906218155))) (node (node (lf 1677860873) (lf 9224227823600260169882) (lf 974947) (lf 1597464)) (node (lf 31338296188937) (lf 180325276221448) (lf 3252619) (lf 12080283700)) (node (lf 125905692565667) (lf 68725987057749) (lf 3473719) (lf 16912449615)) (node (lf 1450033) (lf 131956832239784) (lf 3482023) (lf 1450033))) (node (node (lf 1695919) (lf 16980025517) (lf 8523800679) (lf 10469531676)) (node (lf 10478164982626875818004) (lf 663631) (lf 3244303) (lf 138550679928886)) (node (lf 88859811120685952352403462) (lf 17114587355) (lf 3490121) (lf 131956697071716)) (node (lf 1466419) (lf 62129722662989) (lf 3359103) (lf 1466419)))) (node (node (node (lf 1204359) (lf 11363446580124630417428) (lf 9298226494919463764140) (lf 1572999)) (node (lf 1220629) (lf 140200686117023) (lf 17114816699) (lf 11274977320)) (node (lf 53328528777233) (lf 1728659) (lf 3440925) (lf 15436611686)) (node (lf 58827831861283) (lf 1876069) (lf 3342687) (lf 58827831861283))) (node (node (lf 319495) (lf 104465886920854) (lf 70926084202545) (lf 16912449543)) (node (lf 85771907383428) (lf 6778691653) (lf 115457101795695841518534718) (lf 125355869110316)) (node (lf 29140078338083) (lf 8255135771) (lf 3457325) (lf 17046683715)) (node (lf 4228259887) (lf 13208400238163494748198) (lf 3424615) (lf 4228259887))) (node (node (lf 24740957921293) (lf 16980123835) (lf 1007699) (lf 786456)) (node (lf 10330428900450345598984) (lf 1794253) (lf 3350935) (lf 131953475846196)) (node (lf 125906229469349) (lf 68725718556749) (lf 3391803) (lf 786516)) (node (lf 26941055115281) (lf 15906726115) (lf 3252619) (lf 26941055115281))) (node (node (lf 2214731789) (lf 1564735) (lf 2056315) (lf 10469670940)) (node (lf 14832345237) (lf 1712335) (lf 3358995) (lf 12482895930)) (node (lf 8486285992611741450374) (lf 53332690051105) (lf 3244363) (lf 138553901154406)) (node (lf 3557187603) (lf 62129722466349) (lf 3473791) (lf 3557187603)))) (node (node (node (lf 1597603) (lf 1499191) (lf 69826572574823) (lf 1105999)) (node (lf 29139004465171) (lf 9371810785588751483038) (lf 1711438235534573660) (lf 131952670539816)) (node (lf 106113677893777) (lf 1531274456545771540) (lf 3359011) (lf 1695811)) (node (lf 1417261) (lf 1603340847750594596) (lf 3473761) (lf 1417261))) (node (node (lf 1368199) (lf 31339772715033) (lf 13577312605488510795824) (lf 10469212184)) (node (lf 30238247673875) (lf 55531042021381) (lf 140203706269886) (lf 139649520484396)) (node (lf 24741763391493) (lf 16846135515) (lf 3391797) (lf 786511)) (node (lf 4228243495) (lf 1071983720075411622) (lf 3211631) (lf 4228243495))) (node (node (lf 95117487743109) (lf 16980074653) (lf 679987) (lf 16912449560)) (node (lf 32437539397651) (lf 1925339) (lf 3482023) (lf 12886392886)) (node (lf 1368103) (lf 139103053766813) (lf 3350935) (lf 16912449620)) (node (lf 11215841098488869093392) (lf 1941613) (lf 3219847) (lf 11215841098488869093392))) (node (node (lf 3288604689) (lf 69823216705583) (lf 8389615675) (lf 131951865233436)) (node (lf 2080595991) (lf 1712209) (lf 3326231) (lf 125356808634426)) (node (lf 10920724719606218145828) (lf 12986944728738600452128) (lf 3277139) (lf 139654889193596)) (node (lf 3959840787) (lf 68726792233005) (lf 10469212167) (lf 3959840787)))) (node (node (node (lf 2483101701) (lf 93696104730989123407855638) (lf 110621361574202983892762670) (lf 786439)) (node (lf 46731190542357) (lf 680003) (lf 139105000063196) (lf 100067101294636)) (node (lf 11208532131) (lf 1827027) (lf 3375401) (lf 1597536)) (node (lf 59926403915789) (lf 15906676901) (lf 3375461) (lf 59926403915789))) (node (node (lf 22541666164741) (lf 11584834533905444192282) (lf 16175194349) (lf 12214255640)) (node (lf 12282159251) (lf 4765294601) (lf 70927023743073) (lf 12080144436)) (node (lf 55528088969221) (lf 53332555816989) (lf 3522869) (lf 15435874383)) (node (lf 16040452267) (lf 1974501) (lf 3375473) (lf 16040452267))) (node (node (lf 1302663) (lf 12953428125) (lf 2056371) (lf 98966515908636)) (node (lf 981871590655615122) (lf 5167947789) (lf 3178765) (lf 12214599734)) (node (lf 56628003282983) (lf 69825498701915) (lf 3375433) (lf 16107044960)) (node (lf 97318390276241) (lf 68726792478821) (lf 3441021) (lf 97318390276241))) (node (node (lf 1543675923) (lf 11732412989545260630046) (lf 8255266875) (lf 98967321215016)) (node (lf 10805829783) (lf 7584096337) (lf 3473689) (lf 139650460008506)) (node (lf 10920724719606218129416) (lf 6913040483) (lf 3473749) (lf 10920724719606218129416)) (node (lf 12550856883) (lf 139104127639781) (lf 11543085063) (lf 12550856883))))) (node (node (node (node (lf 1204357) (lf 11363446580124630417428) (lf 132507057627309) (lf 12482723847)) (node (lf 10134659219) (lf 106115691372703) (lf 16980598971) (lf 13087604776)) (node (lf 53328528793625) (lf 5704933395) (lf 3277083) (lf 1572948)) (node (lf 32438747504683) (lf 15772459235) (lf 3211615) (lf 32438747504683))) (node (node (lf 1105927) (lf 104465887019174) (lf 1974385) (lf 15436144742)) (node (lf 46732801187861) (lf 1613893) (lf 115457138711704186634616894) (lf 13892943916)) (node (lf 24741763391523) (lf 6241869851) (lf 3522857) (lf 16107724912)) (node (lf 11611185293) (lf 61029808136231) (lf 3539301) (lf 11611185293))) (node (node (lf 2751602697) (lf 12953542837) (lf 974931) (lf 647192)) (node (lf 10330320810210796666888) (lf 12175328519692063703106) (lf 3260675) (lf 12080382004)) (node (lf 125906229436579) (lf 53332555767837) (lf 3506487) (lf 16913129596)) (node (lf 26941189365801) (lf 7449976939) (lf 3506545) (lf 26941189365801))) (node (node (lf 927837191354318982) (lf 16980025501) (lf 8523800631) (lf 13087506460)) (node (lf 10478164982626875817996) (lf 647239) (lf 3260687) (lf 12886425658)) (node (lf 100616656707747) (lf 17114587295) (lf 3539273) (lf 138553766936676)) (node (lf 3691421747) (lf 62129722662957) (lf 3383707) (lf 3691421747)))) (node (node (node (lf 1335431) (lf 1387137825643986964) (lf 1957999) (lf 1105987)) (node (lf 15944596496403) (lf 140200551866551) (lf 2072701) (lf 11275075624)) (node (lf 53328528744465) (lf 46734814781461) (lf 3490077) (lf 16107700336)) (node (lf 10994736874783114616866) (lf 59930162520101) (lf 3375457) (lf 10994736874783114616866))) (node (node (lf 581639) (lf 855784546461073558) (lf 70926084186161) (lf 16912539772)) (node (lf 98966516703378) (lf 5704818693) (lf 140204511707358) (lf 126455380754476)) (node (lf 55528357404707) (lf 104576584825608357357961242) (lf 3522861) (lf 17047249022)) (node (lf 7449485359) (lf 13208400242012120989734) (lf 3457383) (lf 7449485359))) (node (node (lf 24740957888517) (lf 12550840493) (lf 1007667) (lf 15301640216)) (node (lf 10330428900450345582600) (lf 1925325) (lf 3416479) (lf 138550545711156)) (node (lf 125906229502117) (lf 51132995575837) (lf 3440955) (lf 15301640276)) (node (lf 62125695672361) (lf 16040943843) (lf 3277175) (lf 62125695672361))) (node (node (lf 5435957261) (lf 34638576148527) (lf 8523849851) (lf 10469769244)) (node (lf 2214846487) (lf 1695943) (lf 3211543) (lf 13893058618)) (node (lf 8486322024707362447494) (lf 53332689952801) (lf 3260747) (lf 139653412798566)) (node (lf 3959873587) (lf 68726792429645) (lf 3506559) (lf 3959873587)))) (node (node (node (lf 873787397950718084) (lf 34638307581975) (lf 62129856897071) (lf 1695879)) (node (lf 46732801122323) (lf 106115624206496) (lf 1711436586065690716) (lf 138549740404776)) (node (lf 88521290514576) (lf 1531270608053633044) (lf 3457315) (lf 688195)) (node (lf 26941055131685) (lf 1603336999258325028) (lf 3490145) (lf 26941055131685))) (node (node (lf 1630343) (lf 31339638497305) (lf 111225898279995991998988336) (lf 11274616856)) (node (lf 30238650343447) (lf 125907840311429) (lf 1148555359906676926) (lf 100067638165556)) (node (lf 55528357437477) (lf 1810525) (lf 3424565) (lf 1695840)) (node (lf 11879702695) (lf 1892581) (lf 3260783) (lf 11879702695))) (node (node (lf 9961593105864873607174) (lf 12953493677) (lf 13651140118577370775602) (lf 17046683672)) (node (lf 50031738724379) (lf 1053962173398220994) (lf 3490053) (lf 13087719478)) (node (lf 30239321546787) (lf 139103053652125) (lf 3547567) (lf 17046683732)) (node (lf 106114751783081) (lf 62129722712165) (lf 3375485) (lf 106114751783081))) (node (node (lf 5436219409) (lf 69823216705567) (lf 8523833451) (lf 138548935098396)) (node (lf 6375596059) (lf 6510223437) (lf 3375385) (lf 126456320278586)) (node (lf 10920688686960707141640) (lf 12987084341976450695200) (lf 3375445) (lf 10920688686960707141640)) (node (lf 12282405043) (lf 110016382146554406048989228) (lf 10470088732) (lf 12282405043)))) (node (node (node (lf 4630618117) (lf 93696104703966975552176150) (lf 140203907735783) (lf 1106016)) (node (lf 29138736029701) (lf 811075) (lf 2089087) (lf 102266124582956)) (node (lf 11476983971) (lf 1728663) (lf 3408169) (lf 15301640259)) (node (lf 11068532859376786292772) (lf 15369543845) (lf 3391845) (lf 11068532859376786292772))) (node (node (lf 1677795333) (lf 11585104751532957909034) (lf 16175194289) (lf 12482723864)) (node (lf 12282224791) (lf 5436383241) (lf 70926889525345) (lf 13087703092)) (node (lf 29140078338053) (lf 68725718605909) (lf 3359031) (lf 15436734566)) (node (lf 12819226791) (lf 16175112361) (lf 3408241) (lf 12819226791))) (node (node (lf 1433735) (lf 16980123821) (lf 1859795) (lf 100066027552796)) (node (lf 1286173) (lf 7315496973) (lf 3244301) (lf 125356540198966)) (node (lf 56628540153895) (lf 69825498701855) (lf 3408201) (lf 16912449632)) (node (lf 132504104607917) (lf 59930565189677) (lf 3473789) (lf 132504104607917))) (node (node (lf 1812111379) (lf 11732696719070564040734) (lf 8255135803) (lf 100066832859176)) (node (lf 14966595743) (lf 6510223377) (lf 3490073) (lf 1572931)) (node (lf 11342766245) (lf 7181475939) (lf 3490133) (lf 11342766245)) (node (lf 12282388643) (lf 139104127639725) (lf 11543830572) (lf 12282388643))))) (node (node (node (node (lf 1335429) (lf 1387139475112869924) (lf 139104127590605) (lf 12483354682)) (node (lf 10403111059) (lf 140200686117047) (lf 17114816747) (lf 11274936360)) (node (lf 18143888220177) (lf 6107586579) (lf 3326235) (lf 1572960)) (node (lf 32438613270563) (lf 15772442787) (lf 3277151) (lf 32438613270563))) (node (node (lf 73735) (lf 104465887019158) (lf 70926084202605) (lf 16107044871)) (node (lf 46732801122309) (lf 5704884293) (lf 115457138711704186097745982) (lf 11543412780)) (node (lf 29139809902627) (lf 6376087579) (lf 3195179) (lf 16912449603)) (node (lf 8707655931444491223180) (lf 13208400242012121219142) (lf 3359079) (lf 8707655931444491223180))) (node (node (lf 2751668233) (lf 12953542829) (lf 974899) (lf 1695768)) (node (lf 10330428900450345598996) (lf 1695949) (lf 3285391) (lf 125356405981236)) (node (lf 99517413531813) (lf 68725987057741) (lf 3522871) (lf 17046683727)) (node (lf 62125695688749) (lf 7449960491) (lf 3539313) (lf 62125695688749))) (node (node (lf 1187857) (lf 16979959965) (lf 7986798647) (lf 10469629980)) (node (lf 10478164980977407000588) (lf 778319) (lf 3293455) (lf 12482797626)) (node (lf 100617059377319) (lf 1144036915530023070) (lf 3162443) (lf 139653278580836)) (node (lf 3959857203) (lf 68727060930637) (lf 3408255) (lf 3959857203)))) (node (node (node (lf 1335443) (lf 1387139475112755220) (lf 62129856929895) (lf 1597575)) (node (lf 29138736029715) (lf 140200551833775) (lf 14020102025499227553884) (lf 125355600674856)) (node (lf 10625473221738958618640) (lf 51132995510293) (lf 3522845) (lf 16913006716)) (node (lf 1053937981860438178) (lf 59930162274341) (lf 3408225) (lf 1053937981860438178))) (node (node (lf 1122439) (lf 31339772813353) (lf 13577380161132323242064) (lf 17046683655)) (node (lf 98966516703364) (lf 6778560517) (lf 140204511707326) (lf 131952938975276)) (node (lf 55528894275619) (lf 14967087323) (lf 3178801) (lf 688207)) (node (lf 4228243499) (lf 16040911047) (lf 3506535) (lf 4228243499))) (node (node (lf 42334217805837) (lf 12550840477) (lf 811091) (lf 15435874328)) (node (lf 1269787) (lf 1794255) (lf 3449251) (lf 139650057355316)) (node (lf 125905692565637) (lf 68725718556701) (lf 3211583) (lf 15435874388)) (node (lf 62125695672337) (lf 16846282987) (lf 3449251) (lf 62125695672337))) (node (node (lf 3288473609) (lf 34638576148511) (lf 8389615723) (lf 125354795368476)) (node (lf 4228128799) (lf 1827023) (lf 3227927) (lf 12482936890)) (node (lf 1384489) (lf 70925010313249) (lf 3293515) (lf 138554572243056)) (node (lf 3691405331) (lf 68726792429613) (lf 196615) (lf 3691405331)))) (node (node (node (lf 1089541) (lf 65424633159703) (lf 69826572574767) (lf 688135)) (node (lf 15944596496389) (lf 565315) (lf 1711438235534458972) (lf 139649252048936)) (node (lf 2617548835) (lf 12544200348022960848916) (lf 3211559) (lf 1597524)) (node (lf 26941055131661) (lf 13134568224772871192612) (lf 3514795) (lf 26941055131661))) (node (node (lf 1122313) (lf 1531963) (lf 13577380161132323012656) (lf 11543085080)) (node (lf 10256524826167014998022) (lf 12027736546106338197510) (lf 70927023841393) (lf 102266661453876)) (node (lf 29139809902597) (lf 53332555817045) (lf 3473717) (lf 15301640271)) (node (lf 16040468655) (lf 1974503) (lf 3285391) (lf 16040468655))) (node (node (lf 1187975) (lf 12953493661) (lf 2056419) (lf 92369446043676)) (node (lf 10404368998033204142098) (lf 1679437) (lf 3514795) (lf 13893025846)) (node (lf 56627600613411) (lf 121510666272924) (lf 3260743) (lf 15301640288)) (node (lf 132504104607919) (lf 68727060930667) (lf 3391869) (lf 132504104607919))) (node (node (lf 10805715085) (lf 69823216672815) (lf 8523833435) (lf 139648446742556)) (node (lf 4228112407) (lf 62128917192781) (lf 3408153) (lf 131953878499386)) (node (lf 10920724715757726105608) (lf 12987084341976450596896) (lf 3391829) (lf 10920724715757726105608)) (node (lf 12148170915) (lf 139104396091627) (lf 11274616839) (lf 12148170915)))) (node (node (node (lf 2483200005) (lf 105015642841255) (lf 140203907735727) (lf 15301640199)) (node (lf 46730922074117) (lf 1630403) (lf 69826438225983) (lf 12886310956)) (node (lf 15235080355) (lf 1826967) (lf 3424553) (lf 15302418532)) (node (lf 11068532857727317475340) (lf 1062975421309026468) (lf 3424613) (lf 11068532857727317475340))) (node (node (lf 2751537157) (lf 11585104751532957909018) (lf 1085498367919390896) (lf 1572888)) (node (lf 31338296188949) (lf 180325276237892) (lf 3195139) (lf 12080242740)) (node (lf 55528894341157) (lf 68725718605853) (lf 3408183) (lf 16107044943)) (node (lf 16040452263) (lf 1876137) (lf 3441009) (lf 16040452263))) (node (node (lf 1433759) (lf 16980123805) (lf 1728691) (lf 102265050841116)) (node (lf 18143888236557) (lf 8707854109071898083468) (lf 3162383) (lf 126456051843126)) (node (lf 56628540137507) (lf 12913153249393756454942) (lf 3424585) (lf 17046683744)) (node (lf 106114751733905) (lf 68726792478765) (lf 3506557) (lf 106114751733905))) (node (node (lf 1812127763) (lf 106115691405495) (lf 17114833147) (lf 102265856147496)) (node (lf 14966579351) (lf 62128917192721) (lf 3522841) (lf 1597632)) (node (lf 11879653543) (lf 6778806307) (lf 3539285) (lf 11879653543)) (node (lf 12282388627) (lf 139104396091621) (lf 12080021511) (lf 12282388627))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x144c08c44df8a2a0462041c4eb01050156273805489ab137c02a44d189c60152010c4d10041131626a80208003131400044c9899200021c0c2a707011e5600887948eeb00a442d456785c6159a2b4c2e90ad1108e2338774884307b43ff41638056058a184c29b06111066174841888370ba420d436185ce0d821afc2e706bd0ade01682b6817300a405c40b7805202da0b6c03302d905ae019816a87130bc4210436785de0d9a15cc2f108450a8e1518388853f0a7c15c48a986f60ea2453c85d09252296143829489cb139402a4535869e14d2451c1eb03d204dc26144bf897e0002024c049030115262f28548914311441c9489f8176089a22ac5e508a9140e06b82408983035c00084c10a0515a616284190ad2174c2d9489d817a089a44dc45b09610cce199832f09611f563ea820890a7214c24946078dda181a44cc6350272193244bc1390ec5225614084b291270c341884535814a14d2448c46d092513962db84e4911f04e4355488d83ca20722d3c5e50b4d222e105852102e50c36227830d07292226058822a850b0a141418064910f0bc417786d70d121cf4259826b1039221609f81310d1d220e0f287a8910312cc25882f108b60f3c1128169084121fe222831290fb0fbc1f4876290f70bec21c4809888e111443945358a6a0822303c60700c914d629a8809092521e60f3820c90ef176c24748758f32146a439c20910e31ebc189486f88e621b61a484928ae315c4162486b814221a240ac37b102a20e41c94869819a1ed4104445d90be200424943b388ba0eca433c59106f1219601b81230301218e2268451092a21862d08392881f1f741c84381855a0e041d583a702be103c3c1438187020e0c3c1485f86860c4a42ec44b0625216e05a80b30f1d216609c885783ca082a40dc2ab1035215610587d588a60c4a290c7d50a41214e4008312909b0f041df884d0ee12146248884f8f7a10e2426c3e10ecd1dee0e9877b00a9212e2d0839090930bec3f2c10906f11f6624785a18fca168227ec7d909f913fe1f0849089f3173c27c44d989b213fa423c47f099a1d52270c4e100a921163be855c90871ed406648418f160832269c4d30a411e5622d800f010a1e5411481bd044d147e2e7851e907f026c418483d85f60de241dc0bb045115ae2b582c4899b11fc26687108f6714842e184fa8aef1ecc2bb48398b3a147240dc37b0721133612c847f090a1bec36781e7099a195411a80a10d2e1c441df87670556206c2d084d30a6e083409f882690370efc3b3825d103520de1558398899b11fc2668710906b0294419481b8d6604fc40d839507ca0dec3b883b70ed915f61ca844f0629133623f84850df61b3c266876704be19dc05281e7041214e42cb857d0ebe20ce1a2882f85560c62266c47f099a19dc299c25f0e21133623f86cf090a1bec0f3882f040e02943af8533099a13dc1df86970caa20c6084882a905f11fc36783bf0d2e04c4416c6b304ba1c42415c047019920a60508314904f0974359456d826605ea263c2c5098e15b2412c59709f9133e29a8537099e134c2ed85a1092a208e22483929043079c3d4481f85f60b0240ec46702ba086240dc39107320dec09f81390d5a0ee433c4819805200ac10e481787261124248481582ba05ca409c15d02ed159e17b82ff058a01442b385d109b52046050820e8fd711fc3f541d783c2075c032480f85fe10e2406c46d0921202e0f3820d0f461242404c5cf0bb512a6050820908a60c52253c4a90882129a403c47904792016223844d0949200e3c582069003176c2bcc5cf0af11ffe232827104351ff622684928ff7104c217450d8ad20b1226bc4d70a19132e27982c5099615c2145c289051601923fcc4bd06860de23fbc27f044d1fd61bd87de8fe71ebc18a45098bb214223f8c33509351fbe14882268fdb11fc24d47eb883a12ba2abc5b70aad1fa623683ef09211f9e23984928fa706843e984908fcb170c2ee47e382ca07f411447e1850e12ba3efc78b07291f762d085c30af51f6e0b3828304551f662cb85de8faf07641b947d589a614da287c4d90a1d1f4e2ee852b8b8614aa3e8c43907321f3e2de859d8bb216723e6c34f092913b627685018ba614023dfc37903b31efc2bb414783b2051c0c045278ba6149a3e5c1d903011c5e38b80148f93186439880648b3f173c2cf46e98dd2181c00a47c78942178c2c647c58f2e146a29ec53d0bca13d23e1c055058a13842e985688b2b165c2ca47c186ea175e2eb87bf8bb2163a3dec79d0b791eee2f185ba8b57173c2d5454789b2151a2f1c5e50bc51ee60fa82268b4f169c1d447b78bd215062e785408a77136429d47b58a661ece2ec84f68f630a1c25847af8f4214e22e4c34f092511562e484548f5b1564274c055099613a23d5c34906e91ea609882068f4f04fc10347a58272081a3d1c7810bb51e8626b857c8f3f079c104479d8bb2175a3cdc46706f604d40ae83930752166c3ccc5e50b4d1e5e2f2853c8f2b00540b5808504511e4e07480e3009a1e4606980d10f1f000402a84bf0ba61382261c0010983130c260478d87261e2e29b87898b8616823c3c1e504111e162ec85768f07000416284c10b9615aa3c0c4cf0a691dfe23984908efb1764299477b89be174429747798de61bbc3bbc2ab06211dd60b084150751) (ReplayFast.packedGroup 6 0x8f406880d3030e037c0e581970acf174c01d8021855a008206fc3d301be06822aac85b0a7216543d080a102120d1443583750626009c173829b08f5149e33983b70ce1106e11981ed10b614c43cb85490bca04c429b852b0a72209405083d3039a06840ce8187083619b4025804d01be08fc22085d1016602d42e940df81be20aa20dc23303da216c29b852b026207340ce8187034214e42ca87a1104a14c42a480a10836012c02684c1821208ec063441b846607b442d85370a5604c40e6819d0312068429887970a92179440e851309a614e43d080a10cce198c260844510120c5419b8341003a14342b385b3083610d2260c2330cc6199c0e681310ba21a8c0bd435f8cb21aa4119883e831b08cc0f6818d04ba1a9c098832709ee097c335809910621d2a193c77d040a097c04c866a831b11e4232823303da097442d85310a721e5c2a485e3104a1e842ca881d094a128c0c683270d5a0edc3574327846611942e18159084202d405981ed103a11e424e8807047e062420c8555064e161c282835f0e4a035a0c6c47908ca07b4119825d10b614c42f184a505ce1e5c2e18155084202d425188190a6e134c29c85950f4220942a4887f0822097c403823f064e13041af85850b0e149c272818d039601043d6c13102f5130623c8465094a07b411f832705ce08cc21080b50166206424e87250cb2035c260850500761394086886a8e4b08cc08487248a8308cc0f687050a82211c24d83d310b614c429b87970f12207438583b50e1204e441b4541846607b442d85310f2e207438583b70e1a15043834665860a0c4a2a0c1ed046611e443f80a108ca011c17d8665016a150440e870b0f5a0ed438447ad82720aac10588450585150602386090a8615043d684e70bd2043440f84a308260d32456c8ad1166096434c86c304be142245bc25f0cb522d6009801100121602459c8ad0d721a7c38282650a1122c61328660915f004c00880090b051eb62a1854509ce20943d648ad84c622ae12e86b890ff11940ac841704321edc25148678c7e096431c822f04ba18dc31c864903da1ea429b851310ce09ac1388655099a126c25783d3081a21fc32881cd086121fe20683d3083a0ffc327879b0c99219e31c825d0c6e07b432487a90a6215243cb86450bde19042f2825f0c660294433847b068a192a23dc53909ae14c42a480e301d2034406a804b009e13a43c98571030e11ec11e486784ba18dc09881ed0f52192c298879703da2074327854904ba18dc2f286450bde1904085810309ca13a42788867099a126c1e9887f039a0edc328487f8a6e14ac2988549033a06840c480df009e08fc23e857090cf07b423c8421047e034c05b485b81420822405c4e709f50bde17b87c28fff157c3d6c5950f59130633184c08f5b011c17d882b05860c3c1bc461582120d1430a883e8f2b20743e281728f1f1a1410c472d802600443744729802600442b7472581360334063803b00821c941a2837906320b8c14b868510fe0862392c7190e661d7c34285f48e3f011c40f468582b21a12284c71f0e36142433a471f8e36142432d82590cc11c6e37286f90dff096435b45098a1218ac39387430eba011c04d8233068a042438f45098dfe1c940238109068a026c11980cd09ea13dc27d84f90f2e1524284878509a61644074831906ea012c14b82e704b217fc38d472582120d1404d82330c121bf438080470e3f20c427a84f709f61e5c2a4850909a603a4025871b8bfa1e4c38bc26d0bc91bfe38386d584b21b12260c1ed08ca11e4403823f094a061c19384c08d7b06143c746a3808200ec0f687970a9208642f2868582aa1dd2332c0c90a7a1082321c2ad0631186602380c88c2b0bec27c88668c1f073421c432b8a3e16fa11dc09b068a0c6414b837905c600a4195826d047517f60aa812502ed0d3617287ad05310cae04d834506f20c6417182970ee908ee059809b03da13243ba8185047608f4195844b08f60c4c1a685708beb119410c45e583da05640c28219088208f22ecc6870d061e3a2e9c7190e66186c3c745d183ca172c10485cf8efa14fa263c1e903d6130a184c35b0ae2131c18484c906fe11522e6c68f07c21a4a2e5c1e50435170e0f282188703119c1c045c180161e522dbc4731015005631480148b6b18742da45ad8c5a16b22cbc5f10b2d162630185888b07182c2c145818c0216022b9c6190e2d15be2fa85728ac718842b745618c62158a2a9c5f90ac10b562fe8552856f185416a429f85da0a7a14cc2e505320ada16ac60f05a9004e00982d48013002416a401180220b5200ac725002916d638d80148b5b1ca400a45978c8600522c4c6d50029160e37f80148b031af400a45738cca00522b7c71f0029158e39680148ac31a1400a45538d460052150c2a100290b2616480148993154c26445078aa6141a279c55309e50b162c482c480ab162402a40018b6e00022aac5b70b6914662e5851889df172c277450d8ba6143225fc5d3097d13562e884d48a4b1554292452d8aaa14b22afc5cf0abd152e2ec854a89c7165c27144c58b2e131228ac5970ac5137e2e184de8043170c01045138b861702275c5c30b59139e2e18560865b179419641198bca0462041c5e5010511a62e68468865b160419644e38b060cb2184c57306110b162b782c48233)) (q (ReplayFast.packedGroup 6 0x1f4442287ff00e604c43cd83bb0d5d01ce050823500e61bdc1dd83b70de61bd4155837b10530e542d285a30a761e841058453105101ce11a81e710b614c42a48539104a14dc26988af0f121e8405088b30386011c41583b302ee032403986dd0c3e1cdc3b1871d02a606a405880ed076e08a411584e1114a1d840ff81fd04d6097c3b381570ac622b433748b3846a079c43f885a915f079c050823507760ed437087230e7e189c3578769008e20ac0bd8177019201cc0e181c502a6055c05880ed052a08a4270825f04d60a1c0ff81fd0ce61dc400a88ad88f2005c11f80d3097d1ffe05082350dca1a7c386882102620eec29c85370ffe1c22455c0d3048121160508235108a0eec12e870c8fa30ffc05082350fa222b43cd820f0a7214dc3d08789115607341d986aa91570ffc11a80a10fa222b43cd88aa915b1f4411a83b5115a070c0e6869f0d3a1a6c35681e710b60a54298826b050e178c45748ad876a028411a88ad02621a7c34e869b0d5a079c023885b0a6214e429b85e3104a134c06481790162054c115826b050e22be29386b2915b028411a88ab840a223e28e877d041d2226408887f8a6e134c10248678e0622ba422c25d0dca1c240f388198272216c29c85370fff1e843c483b28fa308d412e82670cc2185438347b590221ed4415472980121ca23cdc131111d1e4609882048f1f054c444472d8a6e144c29885e30826118c21b836d09411c6e275853685bb00841ff82dd0e361b2c35c88ab0776097c34c86c70cb604d41db809b0d920aac1bd83950b461e8418c83450d891c961bd8392878b026c1a283c5107d1c6e1ff826304b20994386869f0cc20eec1db809b0e121c2c1bd81350ccd1a8e2ce855c8ccf1c1c1a2882f0556132e2bd878907290f1627b8785105d0b7601083ff078a1ae435b88ab0d32073412f865b01361afc35d82dd0d890f161ff826304b2099434f8661039a1b9404d87010dfa1c1c16ec109068a011c17d83790b32164c28784d90a26038c07480c5087210dc03f80d101aa0b7405c83c50995101e20383fb0cc71b0445a452b8a560842302c135072517961e483888ba70bec21b85c70b7e171426c87fe86bf0d7c21b45b383ea05140a88583017616ca2e5c09b068a0c4a2e1c1cd0d3d16ce11382290b0f06f40b5452b801e001c055452788f2065a1ffc63d0c760ffc0f3863f04ba18dc098864b0a56193415585550ca20edc327837b072a149c2d24555839a0f9417d87d08a57097431b813107760ed4328864f039a0bec29586550a831334143849b095e0a541fd81b7836e0e22295c1e7082610dc2e385278a76142610680a504be18ca282c2ab072910d619b83410ae10ffe31c82590c7d0d7e2e2859506f1065e23184130945008601087530e1e194c0cb875d0ca61d4c37c84350ede0d7c05081ed0466082c29885390a6e1e5c41284d307fe08cc02380c9042a05da1ffc23307fd10d6329875303da08cc21a81310d62185412d86748983157c2df44358c56106e0508233041614dc269804710260284119820b0a7214dc412851509a608cc11d8047105605dc40f810502b20d321ffc81d076e1daa1d9c2ab0af90d7e09c827987761d920cbc70f0d9a095412b85090d61037e04d80d984ae19d2010c0df0dca1bbc31e823304ba1c6c34e81e5014204c41058539104a135c2ca802104d6036437d84cd09620d6412f865f032e1bc206cc6eb0c0a09e413b825f0cbe0364378410780121cb206cc233047604241a284e5018e0dd4071850501660d6c06c402184ba1a7409881e50466028410585370a5614e441285310f2e1bac3738021099a126c12f83d30cbe159c3788109068a21ac063880900761e3a010c23304ba1a7437586e708ca086c10c815902aa011c415825f0cbe041c3ba804d00410c1e1ad835d0f8508ee020810d01990816023817a831b0ecc19040df83da219c11988ad01be09ac138884709360f4c0c686170e2a1cbc382875504ba1a9c12f84af026219ac2068099040a14c429b852b0ace08ec0e6875107fe10743a6879b0e9d08ee137826d09d213440f681a1033a013c0268239030e06242b884c30eea0c1c041418d84e2211c24d826b046607b4050885b0a6214e429b88250f4216542958513031a097412f835f0262106c21a823b108e130424d4119830e0e0c08c44c187a6211c3ad875f07fe12bc3ab840d083a1e6c3ac423b826208cc0f6885b0a7216543d084d7104a14c42a480a102120d1443580c701c60c4c01d8041042a08ec11c844f023110d612f83d3108e19cc33b83ff095e19bc293840d0f35106e2a483d304da09bc138826b046607b40e681a1033a08e40c3841b0096013426085d3060a02cc041441b8cee12bc206843505f619b21afc6b30cb212c41ac86a9032f04241a28374831b0f4c38884af081a10ec386842f05f61c1a06fc23303da15040c688470936097412f83d301be185c38a872f0d4e19ac0988099064e081429f8531103a15243a785e5032e07341db8750832f07b404c82050a6e14ac298854903420674025804d030e1dd42e584410f2208fa06fc84709360f4c12f825d046607b4050885b0a6214e429b87970a922094295881d06be04c42f2841b0a4e155406f84410ba2170c0aa81970acf072c02581a0832f02d40598567009a174a06fc52b047e) (q (ReplayFast.packedGroup 6 0x24360f280a10462217c414c7af04111fde3cb8218837b06f43f9c1bf095d1cb6155882f0fba0e620c7c1b9023a063a254c77d0f0a12a2215c1f504490f3e0fd87f683b308d409c81d908a2113c3f9820a87870e841e141d9827220a20a3c75d068a042404d872d0ede0764371842b0d2a0ee41df876b0eca0bec1bd8467105e0aac1e785750af615e4118879909ce1e242c886cd0e1e0b0c1c88379006e0f9421386b10752054c0a3442b8e5a1dbc04d8233079e1d941da876b08ce057430a8047106213d427b84fb0f321e1426981790856108e1d4844f0b950f3e1a2809b084620ba0ecc75d0e5a1dbc1a281090136076434a890f11a62432141c1f511d21ee4114811b050605aa0ecc76f077e1d9417d882f03b20f3a487c72d068a042404d82350d9a1c3c0fa876f008e0bec1e7858d0b32163c2f184d90f0a031441780b10eca089c1da826b050e09fc3b587730df212ec293472d868a026c1e083b707761a543b5876506f620bc15583c50af608d43c486cd0e1e1cb41ca490d85f60f3a469c59909b220aa1e7c76f06e60de41ac84bb0e1e1dcc14384b10966116c1e78225076206fc1c444238afe136408480cd018e15e42c8857b0f1215d43cc83450e861c9c41882ab008600f434a83c107721dbc3b582fb06f6119c1bc839108460e542138775022e0ea21eec3dd11a5205609a81cd07ca2052485c46d0686065247cc23311f12426050809b0d6e241e12b865e920b15fc29d885a903f0bec02383e1103e0aac22483910d460b0a456c23308ce05741d4840d115a0862481c80d0f7a10c2480c4f90b2123fe47b83ef11fb1e242ee849091f712443de842e91eb0f8409c847b89221e8c103430d86320c9c15387c282770d0c24985db0b3e15e42ea82ab105e23d446b831107da0f6c2298445060a0c342b8847b0276132247cc04708ce057440985fd043a05e409981cb0ee918ae31587a30fcd23de1f786048aef15dc06448f5855623ce1c8844f0621235e181833d11ae124a478c3e9039a21423ddc1c900e61eec21b47c78f8e0dc2477c6a911db096c33648eb8cb6096c34c48d98686236424748e983ea0842473c4e70af5239611986d291c717242eb88de91c30bfc08687f891bf0bec08487f8903f0f8402382ab11b9065617d848f0bb617742ef855f0a26165440f8439085e0dc40e481d10826065246ec34305f6123c161855f0bb51ede0f68271103a1edc29348db84de09b426847d181aa1f4246cc5db0af20c6246bc5db0af20c4246ac3050629234e1be86048b9311cc2e448c183da02d446048d18ad60dfc261450388a60c1428142b38b3a1e14159813b0af916c60f6881c87eb09c425142c587ea0b142d848cf8822128a466c287044d232e12b82550cb123261a588c787ce123a2c4c2e305ce0dc20fcc1f90b1121161bf88448adb010c066403b807615b20aac12502aa05ca462c2190d0a086a461c17b022e05e2460c26f043522fe0fa8287044922f61f183d5071e15c4264830501220c5245dc7450026002400885ac91730d6425248b5839605ea200c86708021c32459c40308121d04009800900220052457c1e710b522b613584ae908b04a41c9481982160de23ffc25911611fd614d829706291f46181833706b60cb22acc0ef01e212922a0c29b053a115223dc12906fe0c3422a407388f209cc20b84a28043008434a867f0d1601cc33e81ed0c6a1a0412c867b0462028412f82090cae14e43d085950d1a04241a2886b06f20af418c40738cfe01cc33d81b584b21a020cac35d069901ce34586350d02079c050825d0cf201cc34983bb076e1a3c442869105561fd410640738d1a079c12e867901421a0c2fb868705f601cc0e181c7052a097c13582870cae1a5c1a2810906f211ec2c6820d0a920654403407383ce097433c82fb084a028403985c70a76083444283b50d2206d42a08696836b104c1af80df84be195a039c439086e0f4c1f2849b0d1e211c1da84130d21008601080730ea6194c37c81b50ede1564366870f01be0eec1db87650ed61cb4155837b072a168c3d083190eba0d1406c45598ab21dba3c7c0a105b91566050862b077614e429b87650f421e2416ec139076506d637182dd0e1e1d4c0fa86530ab21e3c3b98287052a08940da815304aa095c35880470fa21d941da816b001e001c0a280ab04211f4639683e5106e20e40ba4559839a15623c7c0df0f1e1d941da82570ed619d4209875d06bf04241a282fb06bd1e3e396875d008e0aac17d82c30aba1e142ce83b28e5b04d42acc2550d610b7637186f90ea61b343878653014208d431585390a6e209426982dd0ee60a1c14a81c3008e05e43c780c885bb18ac29885e305ba070c14a826b0a4e1dac1da855885bb18ac16e875c8c57079c11a885a8ab31d940f380a1046a206216ec479014208d43a1862b0a6214e429b85e3104a145426985130476011c415881f02f21cb416e855905310ffe28c816286db104c23184a0864f0c0c19b831285bb041427481b3082e10dc1b684a6833310441ea843080e701cc377864905ba1b0c11a81e70e0a09743538131064e1d441dd83b70e9a1d3c103804706f614c429b854909a61e240bd839303860f4c0cc8295093609ac235823c864f1b0c12e86a7039a04c411a8205064e147216ec2590e0901ce01083ff05ba) (ReplayFast.packedGroup 6 0xcd441780a10d712206387817d884a25b407d817d050202bc44086e304621b3412b892d0ce922061dc825f04ba096444082310cb6250c04d86c2928708c434c83e512a61b244a1881b0d85250e11885a30f4220cc36148818d6a1b7c32e869b03ce0264420c3e5027e2104392417d884a03ec4b688811286097c0be494392da1b8c11886cd04ae05f2496c1470ea5220621283b9110212744968847090e0e242598745128524b621283b91102252425884af07120b3416983c9125a250e1b2875300ca051c0ef867500e20a52496c49b04be0d5a440c6030c5a08c40bfc2590c0103ee14380fb01ff00c4019822a81f70a1c0bf888105de03ec03880ff052905fe14387db12ca116c18f84b081f70a1c0be888105de03ea0bec05900be07544a140fb850e220407d80ff83be05fc03280ff045503ee1438881052a03ec032807702fa116c496417d850e22041dc87e107120b3416983c907a20c7c1ab87b9044e08ac24d81fb02fa25e60d3826892ef0bec25e85d691e712542ed85790b3e23ca4bac65d04b61a6a101c2ab0af2167c101892e92e709240574203840620da4b6c96d0ca625c631f83bf0c9a0ee432783c10ca225c412c825f04ba092c31c86330c6e02bc09f81e70e4a169429d886d041925c61f2896f84ba18da4b6c3c10ca225b425e864a92db0f0432883bf0c9a0f841dc864f0c9619244b5c3431036168424b49698016000c006858292cf00c401982288baf04241a483790bae125a4b2c167051e0892108c37b055615e42cf882f072a022c0918210929f0f8447e894e879b0f34230495783ce02841a1895692c7054c454496188da0d0c249495f85a60d5a4aec3450ffd256e1f0890292b3026c1a78852903f0f8440f894e927724ec43c4957927608324aac6d904621b0a4a9c6c504621b6a4a8c289083e12ba4a7c3e10e4925361ae84a492970c5c369494985e20bbc25649478162040406244fd89fa03124a2c6e104621b2a4a1c115052925061a18310862f1ae4118863e85370a6c14b8316927f1a0449ec2350c7d24ee29c87810f42176c45349398ebe1d7425b875a90db029404c8648907711b4436472983fe20ea334c6690e5124d642e848e925f0c542278390871f0e3c45e8303062923461be88d0923f104c1d4491d90c21fa228cc51909a124260d681a90751133609784c2822304e41cc407182260444032406f80de01c421c4333865e0ccc26684ac90970f5c183481f8b4220323dec4bd103d130621c84c105851be604684c28d470e4435182be8def125c227884a8cff0d0c1b840fd891e1ef426540af8c7a1bc437280fd0d6e1bdc1dd86f3076e1bd41bd83c10cfe02bc37c86ef12120d0c417857b0f1223dc48e46f781fa1adc37b892f0cfe02bc37c89350d3a073437282570cbe247c25e86f0923f247c377493785f60d24427491f923e02bc37c834f109e0bec378493581fa1adc12a86e4923f03f435b891f0dc924c60e6884e925f18f41dc86f5077e1bcc05786f907c21bbc40d85a30f420aac49889090dc91fbe27084d1097e131c04782088f6b22841034779850e075c21e87e10966116c07f87ee81fb1de437740fb81f603f43da4779815e1be449786f70ef21bcc1df867f0c7a1bc411a8343097a21c2427c84f092d24ce1f484968ef302bc37c892f0dee0f84155863d0de2028425e8779089623623bcc2ab07c20e2c1a184bd0ef215ec2bc87890bb60e44224848e925f24bc31e4871814221c42f085db0a7615e43ea487181421ff4249885b089621c2498c0af0df20c641a186f0925f0f041dd867f0de61e3e11a878e925b0c7c113478f8272204429c85370f421e243c7492b896e2032494c415086d249e1eb846f0921249620b84110f85228e10788a3041111761a1845c8f831f0424949238bae124a490c2fb0995247e05786f907d2247612a869c91cf239c161491b85f60d0c236848f0bb617742ef85790a26165421788e106f2105c20880bf020a0c3246ec3e10556236406088dc922f0f84428489b891e175c1b847fb808e0794233815d102614f409b81270ee91ed644d82268f4b0bec1bb40af815e1b9226dc4d509b601422f6c2bf074e1e642ad43e38826065c2538475060d060617d837b07c60aa426587cf072100de2f385ed0bd6167428a8513072a0b0c21b8123006e070c0c0447788ee128217bc2ff05ed0e5e22783968dff02843da46eb813220c2373c1390e491b4617d84368d0b0f9421844f983ca1e92266c289071102be31e84cd0dde02bc33f82350dfd1336266867f015e1bba265c4bb0ff502be1df86f305560ee437a837b0de213e412c86b704be097432f869d068a04fc265882e815b02b400280ae899b1a1436886ef099a13e605086fe899b133412f865e899b1bc40848831078a0d1427c86f30b220eec37b82fb0c2a0dcc25d83590df613343d846858dfe1a1405086ee8d0b1bc434286f503ca1b9c37589170411246625d8614922f07940ae8467008e14f429885390a6e1e5c41284d3103a08ec4098179024e04dc0d587748d0b1b9c37583b5076e1bcc37b885902720bec02385390a6e209428a84d3019208ec1618177055e1a1229ec21d0a7a032248ac1cd0409244e1c889118fba0c42444c1311111076605081d8921f042406345878b0e1ee2000c21d0432000407b84f1016d)))) (q (q (ReplayFast.packedGroup 6 0x65427581d5077e0e3c1d082fb006e1d344b18753113a25fa01bc02b0826118c17d8213097602840e987f5022e0dec0c082ab040620bc01b83150bda132c21b844b060a0b941ea81a9094210d4183835d06d613cc02180b90586202c06241178142104c23183a105f6084c25d86210e6e261414f83010896113c18281170eca097c3378109068a0de418c87c70b1a16641ac879909b20c841d380b10576031208bc0a10fea0c9c015841308c60bec25d83430bd6246c1eb83e706321f1c0d9850d0ae20ab41ae854f099209ec08b893a83a700ac20982fb097615ec2bc84e70f12144c2c884cb086e070c0d482850e6e108c0828109021a1354337852f04be074c1f4876488471fe41bc8765068a1fc2142c37b05560a121c7c3bf09820bec25d870911022274387869f0e0a1efc1338660850b0b0c4328394840716f42df87850b3a157c1c7820283bf02c406241d58442130427585a7077e12ec0ea841308c600c4305862104560f3c454826b015e16ac2f4852683ab0bec2d787390e12108c0ef81d5050a019405e822a8b5f104c23182fb1102260c45485a90b5e167428a8705071e206a211c7090826118c25d874d01422614225844f075216bc2d585950bd2128c135829502021fe4211896a930b217c2e5896b8eca1fc612f866e8b4f104c231822105f613ac25d85750af615e43cc85e30a26164445483a9099610dc22483d30386128c135822508b60efc384874d052a04043fc83790fe21d92211c3450b960de422785a70b1908861df894b0826118c110815305f612ec4b587090eca097c337874d02120d141bc858d0b1e1e643c2842292d7252c1108153098225ac4c1c2fb08c6104c44e88a90b5216bc3cc87850b3a14542dd84cb071e26063a9897f84ba1a9a1c7c37b01420aac3fa85ed058615f401682e5071d25ae26084eb02d2054c17d86fd0c121c043858463082622a42d485af0e0a1e142ce851501420aac40d82c30afa0e3e01e812f071d0886275816905f60efc110870b11021c224b1c2fb0e9e22043a64221877e11b4275816900660a7c0b382fb0976252c231841311021d3439c871d0c3e1cdc1a185eb12361f1c1eb83e707d20d6435582211096019c183827312c3091c057422188be0884190494b87721c2c3a7894b077e1d824a5c2fb097623743df89178ed6242e12f8670913b0f944a287cf0995220620984bb08da0f8447d484b850a227403244c189821b1c17d84bb0d8623743df87bb8d9a196c12f86b8898306541df867a832b08d42ff86b9008e13043dd86c707c206541a4884b039a23aa3ddc4c1046a011c27583b50d92242c3dd888103f602ba485c1d10392242a0cac46d09760652473c8e70621242e23685ff0d761afc17d84bb08c6104c361834312161f1c1eb83e7060d220626082350d720bec27584bb0f7602bc13f822502a6212c1da86c908c6104c36885bb0b7a17143cc87850b2a1b0c1d487f9089e02fc42f484b846a11b417d84bb10951eee23682fb09761eec36483b51097245c36347bb8bfe1aec35f804705f612ec23184130da21eec2dd85bf0b8a178c2af85950d86220416182a711c2212c48544c1846a1ae436689630d92011c1da86c712960bec25d896112d613024a5c3e5129525b62df855f058625ae15586c292c71b0c20984bb12c20d7c45b4961839a252e12e8698928b04fc1f287248bd711b425d81970bce1e744b044eb85f625944a584bb077e13ac11886dd12aa23743df894504be1972275c965077e0bec4a584bb0d8e255446e87bf116e251201bc37b0bd600dc275896292cb257435a82330cf5257611882350cf9237625d846d11b9254e34786c7045e1b724a2c0fb0d990f2e1e080c112961c4438683bf0e121c1c17d84bb0e0a0f2c3df88b191621c3a3dfc109068a1efc4a1c09b1065244e3ee883686170c2c05d8320855f0aa4157878281f703ec329488188da12e425040fb84621b8a060c3c1110203044b6876f122603ec12c894492270304386488181821f5c1e08913018222044b6491381820efc1e0875b0ec6091412a80af0d5e11cc1f787510686238e15588f2910303ec4a247d787821c32060c3bf02ca1c240b280c112da0f2e0be83e10e0a1c1c1a188dd05561124225891282fb12f43834165818210944b680fb02ca05f44a98245015e0f2c12b866c87970f84239874b05560d3c479417d87c20ee425e897702fa19c44b5866a82fb12f412b8249015e11cc46e895482cb0efc36e82310d8e095c122866f015e1d5c3a680c3897a238a060c42512da0efc0608765018603ec36e825904621b1a061c3bf0e1203061dc896d02fa22040b2894b084a0f2c1ac87050e0e257417d89430182030c3eb882e92870bec155892d058602fc2af859106e524b615582fb11ce20ba1e5c47f096212b40e083ca82cb11fc1dc842512da24b40fa896502ca12b41e5c389059a0b4c1e4894282cb07d423f83b9077e0c7c1b1831b045211840b282a3059a0f2c4a1c26506ae126a496c47f0e160dec383870505f60aac49682c30182030c4a183d3103616942d1853b0f4220cc18a845312fb1ae4330820d12f704fc4afc2670d3d250e15582fb08fe109424d8335105e15ec2bc87890b220e441b983e506b212c4256869f051e0e2413382cd12bd24b6155855d0f0a16741c883d30936) (ReplayFast.packedGroup 6 0x1cf40b2841308c612dc23682d10e060f8440685d5048a1e642f186ed1152065c138815304d610ac36b4165858e1c0c0b2806085a30b1c381806105a205960b2874885db0efc39c42eb85de0bc425942d180c2191c01b8734820f041c3a442cf87720b1e03e868885270f9c24b410785a20b3c163810705de0bc4184828109690a161f48490832314640b1416d83da086203ec7030e6a018414284bb0c8e01f43608191059e0b44163816c850b191c030807d0d82064416782d1058e1d244a4847f0e8a12f40b6c7310c2a05b213bc245015d064639a81910dae08cc323425185560f8418881a39002123a0c8c07d0d82018439886470e06018c3a484bb03221ce429382550d49064603084bb059e0b4416383b504aa1cf43528413039a0d7c0b6407d87f2191c0c8807d03461cd436b8277008e1b5c03084bb08ca0794389861105c21cc4050841b0f1e04dc0938739076a1cf4209815d0a7a1dd40e8810d0ba5068e0c8826b00fa1c0c03082cf05a20b1c3988735014212ec30a86690346089c11280b102a61ecc0e6825b0d49068e03084bb03f61bb42d381a283230bb417787310e06191c050819100fa05bc39a80470f1e1ce41da873d04a2032406680b102020c8418082850bce1e1442f83130e8a0cd40ea428580c2104c17d87130c22129c0cb836b08ea0c4c473857b054e144c2d986d084a3018420982fb0e26184427a84fb0bc6139c28984a7032e0b0c3688475054e16ca0d1c25f0e89064603e806109761cd203ec0610e92252423f874500fa047e25e873480fb1c0c3a488030dda252423f874500c61b5c0f2822f08d60bbc17884b304d605bc03087130c220b8447a8739076a221c29f877d0a961e743c38207047e12442498927003e01f409383e7064a1e0a030c7350e820bc417580610e060f04344811f0e7210fc0ee86a5026a0edc39e837b059e0b4416386470e620aac3c783950d82168c3d0894302db095c334411f87761d0206dc131041d021e0f685ea80c70bbc178881e80c31d0403083bb0e7101861de816f03220f4c3a0806300c20b44163838b050a1a9420583b7034605b404381f504a2096424c82930f7208940b5811f063a1182043c73d02de1b0437385a50a761ff4057808704fe1c0a043c1fb090a0b3c03180610486094c06d8087001e05ac11647fd90420fe611a864682db0edc39e86d702da1bb40f687fd0d8208bc3fd416d82de0edc031816d0dae1cf41fc87fd84b21c0a1fcc6a50d821b9c11787fc850b0ef43a082cf050a0fe242cc3430fb31f6440d4855845e22321fcc2cf07f20f4c17782c705e221643a484b312920c241db873d10aa079c3fd822f0e060a1c36b48598e6a12e440685db0b3e0edc39e86e710ab1b0412a8702903f0a1c259407b80f608721dec68907821d020d1c47f12910646167806305a2068c14283bd03211ff609a85a50a4a1c0c08b86d71026011c32343bd84961c0a0d1c74105a20b1c3a287fd03461a940c7840b0e060f4c4018749077a12e439a43bd877a1a244018749022e1b5c40685e10a760914360880b845e220a401c2ef05e222523fec06305a2068c0c847fb8272200c37347f585e20bbc25687488fe303dc06347d38e9a028432647d182ba222a3d9c04702f21ecc064471b8a6e1e043c485db102d1bfe0508343091e17842ed853b0af22152315c78f0c7d130620984c08c171a4c44b86ca8beb0f841cc45eb84e217d22f4c77d0f3a1ff410445d981420c4a159c09f0565170604886648b6707440e48306885310a420b837906e2043418345af85f623c22d5c4bb0a4f0aac29345a7868618aa2ccc48b12a107e61f781350fa507de0fb81f88b270fbc471458d8f0a1e7449a45558f0a21522a7c3ef027e13c623988790f461252272c4e509e202e2297c137024e130a202c1470ce90eae1bd846702ba0e3c38d83aa87f310141fc88ba85cf1504173414b829616ca157c303055d149e09a85548667122419944f9845e13e2184c48b090e122408342e785ce0c22186c2330ff50a6e14d830c87c712ec1f145038466231220dc1e5083513ae3ff897c855f112c2814297852e0aba199c2d306651356174892485ef0b8c17b44cb896e240a183c2e7060d130625b895a894308d437f402182de008223ec5f70bb1108e25b881e87ab0724494438f845e21621c0c47111ad0d3623e87d0823307c408c4005800a1702024c1db00910c56016834c853f232c475428587fa22ca083c6ed020d09ee01a829e823b04740b542218a42081a101c5310a721e6428a838105f60afa0e9c5a1092906ce050819585560c5208bc27f03f60892024c149009100de2758195098200dc08b81b3076a1a420d9c68b0142104c231893f022e06cc34a846d0d0617dc34382fb042612ec1a185eb12361f1c1eb83e907ce0d6c1ae86790a1a153c0e988df04b6195a0e9c58d0b1e164c3cc87850f3a144c18987e7086e113c484827a836717e417d84bb076a1a4414f868b0142074c0ea810104be195c1a281b306f10756246824b0041074e17d84bb066a06cc1bc810901bd06ce209846305f612ec2c685990b1e164c3cc85e309b21e142898319062610dc180844b089e070c0cb87c7074e09ac1ac82bb052a251c190418187c2203208bc68f127e0bec25d868b11ba1efc062c0df0d2900de4a582210982)) (q (ReplayFast.packedGroup 6 0x13a2284c0950cc913b6182887289cf057404344dd814a1e1a08fc57b0892047a264c3c7060d130615586aa877b113422483bc875b21d41d644b5869217a2253c37b11ed12263cf86e485e303fc178822a88d322e4190445d87761c22223c37b055624441ca444387761d6a0dcc77d0f0a1f5208ec1b90239108e155859d0f0a224c41743fb876e1c321e4c13f0d510646015819086db0d942594329841a0c0629c87a11069037e1f5804f03410186430849080230fec06f83c90022192418082010c9601841e083bf0ca219341b6865308fe097c194436d897a0db21e4c3b501be193432483b911320f2415585a50b4614ec3d084230ca6192422289410c95108e06f84470a11004e24483630959004631d84670c9d002600480110026158a200c34310ed0ffe23f84ae87f7037c31f43f7888a1dda13dc3b904f50f26221850486031954231864e85ff0fec1cf42f182ce019210bc1bf0449078638d820683671c341fb840083470d0c25e81a2822706cc34a40df81be080408981e10ebe1c1c3ac84670db601841df80c1096901860de847f00c1078608983b9076a075634687570f1e1d2a0d9c7650f1e1d4a089c201042e0754089823503660304340806112b906ce06f8217022608d40ea87730d2e2134178411383aa085c10084450882111c18083c905fe01841e083bf02260284404885b068614e43b287a10365044e3a6874f0ea21d4c1f084bd12ee253c335813f04b61a9a030c287037a116c245848712ce089c112831f096606fc030816b071204740f0811b08762294089807712f10bfe22e82ff08550f2638782ff0e090c0606f87730eaa0bfe05083431011075610b80df088a211c0ea82ff07820efc0608301094e14e43d0825f065210ac0d9842286530a1c3f084b1063e0d8c3ed8389059a0f241ab87ec864b16141b0430183aa0bfc06083bf088a1c2438284c1094d0bfe0ea80df108e085c17f8301037a2572180c2ff03aa037c423821704be06f4215830101420d1440441bd850e12c418f8227045607f40de816a85ff1234223893f0d021c140508809008e0cd41a2886b0cc204041b782530041075606f82170e2207540b783c1077e0bc43b8876707ca209a0eac0df0eaa02842238697046a011c404886b066a04041b781d485e3037c2228697077e1db43b3875510361f740d94217888a111c1dc83b7076a085c1948235058e0c94050887306860bfa10bc0df07720ed41ff8847042e257449f82870fc212c41d88299863e08aa10bc48d07720ed41db83a1088a129c29c85150f42085c17881b30d15085e06f82c70e3e0a642ab84690426085c384878f0e090c963a6875307c2110c3a6813907260c942d243ff8d2e0ffc3b344c18f5e06ca25ac445088e1d2c482874b03661d5a253c44710b60824103874d013204fc33582670d4d0ffe3c7875484430ffc26e4217888e011c11080a110b61e3c29c85370eca1b7441284d30192085c12e840b02ed08863a9874d027208840e6897e88bb1dac23386e288571b64233874e88471d84207c4670db9102e442879b0cf10fe62c5836080c3018442543cf80c21de2038c06100e10026030800880230184008401380c2004a145c0610515075e03081d680cb018403243bd8f1a081a1b6c44508820d0c12843018cba119c338429786a6219a0b2c117015d047e3c4839081bf118c06f87590e9e0a5c3488201088a111c08f8165006e241206fc3b901be0a5c22284410d1a1a5425c868b0142117206fc3b9052e1a3418082970d1612ec17d868105e21efc06f41a38346217a194c44508861a2c34a868f0b9a06cc155840e86030edc34942f187720ed434742eb904a20c214bc23508ca118c17582f106021b7c3a787590976185414b89168613097c3b5430186021d2c178830105d608d425d83b50e9a0c243a983250b4a0b844bf4325827208d4223853b040d0c26220844711e90c061da83010f1e1d5a180c0a1046a111c1808208852f011c11a83430b4e0a5a180c2eb0976028417884450a7220943d0885f0bb20cd4050823502de0bfc415810103a90bfe3c7876485e3118c3858705076a1e3c38442eb88c60baa14bc297015e0bbe05883ce85db1ebc10542eb85d61d3c3b483bb0f1e1d82175c3b5076e0b1e163876285c3110c1f2860485a301fc06b84ed01710b3e41c8394858f1e3c3a84221888e08840bd4297888a02842bb85d882cb0efc3b081b30e9d047e1e0876880c30184381406390361f3c217406182ca018c3a282c700c20ee439e83bf0e6a1ce417d825d0d4a047c44e86c082cb018c3a2874908fe1fd2096c2ff1031047e03182590e89041e047809d099103f617d834308da12f407e4081897a0f8442c4063858e018c040407d868621c2031c2c705da018408f870300c61b0403e810708e601841f084910bb6167c40d873080fb01841bd83e100fa1844170846d096e20342318413084613042ea88fb027e1e642f1807512120db40cb80f90ef502061dc873c80c70b3c39c806107c20b1c38182450dda11cc1dc873d00c61d2425b841311f60bec39a40638e06095435282cf0e72059403082eb00c609ac36b811f03da119c1bd847300c20f8430882e10922253c2ea85db025a1e5c2a484550b3e086c11f823d072202041948189052d0b3e1df82c682cb0b1c1768061059e) (q (ReplayFast.packedGroup 6 0x1c2c272837b0ccd008600b870f0d7215a41c5808b0e1a03ac06e8021005a06cc201835304a60edc28140eb8cc21ae4045870d0c7e128c084823a80430084075849a802f005c382423b8e1a0f043408139008e0f7a00bc08b0e1a005c094c69f06860f041dd870909ca0fbc39640178e1a0eec38480170d720f043158680805b00b438840178686005c045870d0c121c0437e80a90c7e198408483bb0e120c941e081f5076e1a04126870b0dca08441bd82ab08e6142c33388f3082e04a41f683db01aa08ea192c63f0e1a0b641e083c50d010b661e588e50d0107260e881c90f85093e127866081eb04241a7809b0e021bf42ab858f06f21eac2b6857f0af2143c2ed841701d20da40cb849301ea0b64237850d064915b604d834f0632155c084858f069e0de417d82ab0ad3117438645578f0a1e7445344a584ea08fc07a84a481e70fbc079454b83ce1e9a281c6e50d3e1c2c38486b903ce13ac29b8789128a1c343f683d30dce0baa251c3c1127d00860088021108d09ce34f85c30f2106c6139823d0362128a280c10906920fbc23984950bc2143c29685670f2613be0c281c5033904960e6812489db0fbc40b44e58e121a7c09a8680899b16841cc44c983fe227a0a4c3e10e99014e0a48052895702643c3444987c225da21ac7e70f461e7a214c3ef068304fc392433782821332187c2ad0989086e1a08337061e086a1c0c823091d0bde1f082ab07020e44224844f09fe200417b400f83ea1ee4114828f02d6003c003811b015623a20afc7570f1e1a32021c13f106d00f6021803d02bd109e09f81310eae0efc34643d1826212820ddc3d103760e22189c3030625049609a8172823304940ab811880a7014c0d34417868a038a208c0ef0fe1063e1e8818e86971acc060867885270d2c149419788e2065a10dc36f072907c60f88187100d058600580030b2d057e10c821b02c2057c3ba4085801e0212204c47901a20d74402823e87e702641efc843041d0ce619c83f307be15c21d6c33d0606214a1cbc13f072d00b60088020804f00b401382c0872f0fbc48e438589f2173c42a42f787c209441a582f685f3109c17c4019804e006217cc411085101a617482f8803301a400c436f853a23421b5c0110ba107ae0f5838486d312e441d41f783ea07da04ac09503d608221aac031017a019217bc2ab125e0e44048809f11a10b460f2885a855f011c0bc429b805a009c01583ad02f108ee069878283d30f8415584910bb615e42cf892e82a30aac1f088fd0be905160a281510029065e19e84928317104c265402980521392079c2ab072e123a063c2fb0f7d006600c84da810b02142c38728804318fc3838705018e008438784b900f902e61df870880431c1c06387050c7e028401082d100421c1c06387050c7e028407980b9018e062c34083bf12f61c220c5c6e503ce1c1431f80a103d21984084804710d103ce38380c70c7e1c140508253017319840848345037212ec2c7883c80ff1024433402181e61c34175807f091a1c1c06387050c7e028430487010316198412986e503ce09c41398275041614e4412823b09a213bc05c833500420dbc41540218c7e0084080882a8173028427680b8831702841a2854b09ee20c2079c707018e1c1431f80f3068a198440885370f12062c34083bf0e1220dc1f2895e831718fc3828707097603cc1a28661066a1234129802102021282079c707097601fc06387050c7e02842a5858f0bce204429885390a921e8407980dd0aae170418c83130976182437e870100e609d417d82ad06f20434270829b0a0212fc0c582ae817302e430c407f8e0e031c31f8705014201fc0cb82d18e1a0bdc1a2866104a61b944578539104a0b4217bc70d014206e427b82d185d604c434f8267106219820cbc707018e01fc31f8705014212ec0cb8341066e0b4437288af0a6214e42f1882506d50b460cb8345052f094c33041e98262257a0cbc4bb0142182437e8701037213dc2c785e705ee15fc29d885b089a07a440284a306ba065c20b8681026e15a2079c8490cc1035e1aa8296818f18fc10080370fae24fa03fc7050c7e1c1c05086fd0e02035c25d88110a6214e42a485e3104a1e8419382d106de0d141b480c70cc2094c372847903ce201c11f84ab078e03cc03f843485a318fc386870705d6204429c87a101420c6415683130896114c19388250a6215243cb86fd0e0208ec41f84a1008e198408280c90a06094c168823f0dc9035e31f87070e0a204429885390a92178c2b6870d01ae0bae1e0868081af209405086090dfa08ec06b83450682198412986e508f2079c40384a5094606c426440d78142209411d87a1064e182438083130b82114c22584a509460d74175866104a61b9411f880701ae06c428084e08adb1c1c31f80a1102214e42ca85310bc61e8417b83450cc20d04193882506d6155e12986e486d7182437e8479094a155c1b5856c85ef0c9c30486fd0e020c4c22584a509460d7420b841105ee0de4086829a832f065c1dc870a8aaf128c2ab84a48aef1474102456984761fba2abc35d09a915560dc858e8a971df42aa450783d613b2263c4c7040d0e1604a88290a950bfe1c282fe886b035c2838434872f176c2cf8579072e0c42276c09509d9152e04a88d48a33144c21b42f985ee10642b485b905f2) (ReplayFast.packedGroup 6 0xefc2b1833d04ff0f841f285ad04ba0b52012c22d002b003400580030b2e015c02e805b0f92000c006800b0aa616d407f80250466160c1b383bb002a011c13f858103ca106c09882d504b621ac084856e84ff000c006800b0aa60d9c023803d01fe05741dd801500ae017402d87c90b0616d4119825505aa07340bc8523104a20fc13f4367801a002c001805700ba016c3e4858301fe08cc2da85630f1e0f1413f8580867b0f0431441b7874206da0ddc3a103750cce1d085e4801f0e84007408587420212188c3a1085506f61d081bc823b0e8408e42cb87420cca00dc7eb00350a0e1d0828282970e840a5400587420012151c3b1003505a60b4801a84a30ebc00d422d8772006a0b5c3a102d505fe1d0838882c3107400d411f87420a8a040c3b7003500f61da801a80670aac25e834304a200c608f8310805f0034001800b0b0600c42fc83b90be208b431480310bf20efc310800d0016000c2b982ab006600bc00d837b007a206c1ca83e502461f2c16a403d81fe0034001800b02c20174166822d07120ae437481ed0036119c31480310bf20efc3108573055616d417d80c10c1a184c2cd85a30f2e14543d082c3128600f42b7826b04be12bc316846b0101058601885f9001a000c00585b5045a18a431884bb0772006c2b9816108260034001800b0b6a08b431482fb006217e41df86210f7e018c2b783e104be18b2018c00d0006002c2c185f1045a18a40068003001600c431085b50ae61ef43c7817f0c5900c607f8233006208b431482cd00ba0034001800b0b6a15cc1da82fb00360e2415c86e903da0b2c40e826b07fe12bc259862d08d60d6425e83431136169c1f4860104aa0b52165c0ff02ba08cc1168629001a000c00585430a8a134c41282af107e07342b7825b05a90ae614083fa806308b431482cd0596017415c833d0c4a016c1b38030867b17c431880ff00ba016c02b800d0006002c11985730b6a12ec3db86150c0e09242b7427f84ae15ba116c00d0006002c2da8969078217e40b0857304fe03fc119800d0006002c1e2878f0ade095c300418d8f4e1e2c4a24035867a0c4a018c035006600c40c641f7808e204a07fc603001a000c005896901fe07dc300800d045a058411a85f9078218a401b861c845b08b42f843fd84be15ba116c603006200cc1fe81f70c0208b4006800b000615cc115826b0452117c23c8011006a22bc29885e308d10ff600680030016160c00680030016180c1fe80ff8ac20a1c07f43fd801a002c001857303ee18042da84bb0c520f041dd85f90c421e3c2f8427f877618820fbc603000607dc4b3422d8c06017402d80570066003400180310016181c0fd822d04fe160a1fdc48b095d0a162398284879b0d3c0dc401b80361d621c0c47f0f610c563d3813f07ca2282184c5df0b460e0200dc64f06121da400d876b097a0c5436483cd00fa1d3a193c56b0f0614bc4618521071d006e3a783150d92193c05083cd0e16092c37a88af0a721e8419385370f12145441283090ed20bec00d86911062242a00dc3150d92028439d87210c460efc3b082ab0afa24bc161801b025e22f21fac3430fcd0cde19b856a875b11c41d643f387d224c21e6c64f06121da418a86c9006e08d43b680c10d210e3e0f3820686130c54364838f07821a4409c83f30dea079c1848671079a081c29c88250dd6193a1e6c3150d920f041e686908653029419443098e160c243a7834307e61bd4239838f0e16164c12d86ac87e71c2c124870b0ce2092c123876b0d5a0e3c1f78349062a1b241e086910272218c26787a9079b08d432743cb83ce09021d9c04707e500ee0e6803a8757016402f8114871f0eec3b043539226250a19cc3450fc90c9609a8500862b1d643a7870b048a095c12c82550dea19c43b586ad062a0f043b480c30c9d0c56239831484eb09d420443158d220d1418a8769097a16ba18ac3bb0b261d82175c3e912ed0b6e249833909210b3e3ce859d026a13b2159c10907e50a5e18a815d0051094e1a484bd1265074e0e984a6843b11e411f880701a2034c35e41d387de074a016c22f005902de10e821901ee02da126c487079a12ba03fc07f0d3d07861f881a105b60e62030c1e1077a1144030423b83a205e210dc47907e906ce49e848882530dec15582cf1025005e38683c107f61c2c340870d0c121c041dd8709043618fc3828707002e1b4c47281290366139200bc705055618fc1bd801711d2048c11d83950e1e168c3ff87a11285086e38683bb04361c2211dc705068618fc1bd82ab072a111c2d1844b0f42250c33082610b261a7a10dc7050d0218ac35c407f87fa01fa0d9c70d07761c243c783c50d7209843304129808e204c28e80eb856616743c284230766024410d409f813e190a054c207041e079c04c82970dc9005e00b808b0e1a1c1c054870507820edc31f84a305b21ae404280eb015502a6386845d0e0a02a4383801701161c3431f81b307820edc3408085078a02ac1308129116106ce386863f0e0a1ae43c782ea815302a435c863f0e0e022c38683c10d021c141e2866101d7098413281290e1d02a604587d70da61c34340802d076e1c2a016c38f0a6e1e24269813906f60eac40982bb0729005e00b870680431f7c10640178116005c3878569004202a4330870507161c341e083b704c6))))) (q (q (q (ReplayFast.packedGroup 6 0x5ee17d84bb0a310116410853709a614e441281e7002214c42a085490f2e0eec27380450ce619441748148808b079c00881cd040a104c14d817b0c6618ec022803f044a09ac10e427f890a02bc0f380050246005c2e180870c7d05f613f817c868309fc1b3428b84fe0a2a019c27f00650b6e13f82da832309fc0c841c984fe0722192c27f0649087613f821c81d709fc075433984fe1e0a014c27f0051006613f8018866f09fc1b7432784fe1dea101c27f04050c5613f83e2862709fc26d413b84fe04ea186c27f11b50b9613f87c285c709fc28642d584fe15c2162c27f09d10ad613f84e080ab09fc02a42a584fe15aa150c27f09a109ce13f877484cb09fc3c9411b823605aa0c1c1ed04e20574119879482430e6c0024087814208d443f820c800b0efc0028087015b0a843824087800a0eec1df8847010e1a04349825f0cae022631a80650291021e002845709320eec1cf82a5090a02bc04380890e1a24f431f86610952099c28e82728113097c12e86330cb219cc11a84a9026207342bb4087854a079c05280870afe14ec104820d036608d4098896e810f029418c834502910196052820109760bec1a280370aaa0ce2002c3bf090a02bc4238483090211ac22c845b08ae001404384070cc61ae433d825f073e00f415a83bb04ba1b2c34c81cd0d6a19ec0ae81ed0c7202b44b282af00ca146a043c259090a02bc42386810da6005c31f803d11ca05742738543008e134c0bc82630b850016043803d0906120422b88e9093209641328005073e219c15a80aa810f211c36186b90cf6097c1dd803d0cb61b2c12e84130d32073436284bb06be18e2032c5490f2e10841388087016208fc11e8153019e060c090808900c90afe335885b0c650a86324868b07761d4412f866b10da25fc0ebc23503ad071e20a81c7086d09fe15f82a10e5e09fc3a182e505c60b143438149068616242c8855f0582011c32242bf82921104150827f0e861cbc1a189230b110a86397827f0e860b9417182d50e6e0aac15f855d02921e141a184bd07ee1cfc150808085ab09fc3a183bb05aa0522162c72f058a08b213fc27f0d7e09643804309846a0eca17bc3e106110a5e172829684e708d413941b188f206c217ac47909490ba611a86ea80870f94021421b88ca086a168c23105a1060625b818084ff0ba4343827f007a1cdc322878f0e5d0ba6116827f84fe080432282350d0e0f04060873f0e8e00dc0a442d5897a1cfa13fc72f04fe1a1c00882c585420efc39b42a185d20b94171837b055617b213fc2e505c6004432280470582156c2b287990a7609fc228885a84ff0b9417483a683ab0bd41a38378831710444a6417d866e0b120afc8a30a5e029c263414982920c34378414982be07543ad82a102fa09fc476874b03161b140af82f70c9622bc3c085db0a721e8405081d50eb60a8423981490d1a1ccc38c861b069e1f341f383d7085a011c04f83130a0e0c9a150c15f05ee1d2c0c586c503ce11cc29a82d483ab0754150424d90c6093217bc1490d1a062c36282350c950b5613f819311de1c1a0a4c64b05aa057c24683c101821d6c49c875f0e96057c39987190c36052417b42d5877e1d5c0c586c5061a1bc416a866d02be1d2c1a780a505560c643d7879e861b1c1c123827e85ab09fc12d870684ff09fc150c18b0d8900361a7800c84ff1aa40ea84270eb6192c13f8757077e1a3411a81cd040a14743be830c84ff057c3ad83e90c960b5413f834105420c5213fc42702be0fa4325859f0bb624ac3af827f061b20443a542d58eb604fc0af83e90c96123429b871b09a61e2449c8341045a09fc16a41d58c960eec1e081d485ab2454346424d899e08320c5c64b05aa1d5c01e82d50eae110c3a5815f0e0e095c336834f048a02bc23982550d520c340b787190e6610941f481cd092a17542f087970a9214941b386db03ea062c3af8287049a003a1bac23309cd0d9e11981ed0e2e23e219ec47304ed0c3634682d505ef0efc3ab42d58e0e0954354874b0e0e057c1228257015e19b423982c9869e164a126c31f063a12cc12681b702fe0a5412b83aa82bf1c1c3ae815f0da90a2e0f8821c82bf1d74325874b0e0e097c336825d0d520a2c05087570e0e057c116837b0556092c05781e704ba0f2401042b7845e2052150c235045a1a32145c099077e1a3411a813101b6011c29b84d302f60734221427f8c9608d4060868c83af04c40e6887f01b5052617b85a1030100ce0ae804703ca08d4008803310d214c429b810d0f32134c1868909055d000e00183ce80e3000c03840ff80060a82032c00305910176001828a80b7000c0eb405780060192019c22f0f0d00be0a48750804b0d742ac8374802b02644874013883e0a24259400d90ba1252005c343097a0aac1f086f70065000e00a800d0016000c2c185b5067a0bec1df8563004a017402d80570026104c25d87c904fe018a009c00d0016000c00a8583077e158c19e827f001a000c00585610026005402b805d00b61f242cb85830b6a0cf417d83bf0ac60094031881b097a168c2d687a112860ff2009c00d0006002c00a83bf0ac6015c02e805b0f920aac06085830b6a0cf417d802506f603fc233802f081a004c15c82b7015e121c0f684af04d60b5440d86a30b360e943fb42d5801a002c00180150b06) (ReplayFast.packedGroup 6 0x12cc3668359097a19fa0e9c7e1042e116c18f88cc83530eec36381a90c720c4c0a441a98d8618e419186b901020eec363814907820d0c33d81df052a06a402c805f12a2045423580dd03a60a7a0efc05b087a0db20d4c67b052a06a403886b50cb606f422d81de864718e436186b9050e1ad41dd80810d8e05241e081a88253011c09443138d9a0f0433d86c30d720974007813501020c460fc83098b461e844a188b685db091c00740f3897211b41a1813501e5077e02383c50212026c4a189650afe233426c81de8353084c33d896503520f1447542e184b6003a03ac14900ea1ffc33a866f046f002c33540758cde196c0f380750cea08b411b8677018209740c6800e85bf0f940c0423780ea19d40a4822d0cb60bec44e818184ba003a03ac65b046e1234134807507c2079c0c087810bb61dfc15fc4bd0291060633b80c1057d01d60c983e103ce00442f9816f030212dc2ea85dd0a92178c28982f500e601d4209822c858325ac384428b85160de214dc35b08ed0a2e191837684230b141fc41ef860a0c0c19c41d9839e203a0e8c25f0e0905a61df8680829b04fc1cc40c386921f9203dc1ef00f501d6218842f00ea0c9a059c153115205a2007c0c30d5e0b7c00786990c6e1a9c06186af07761aac26081d8801f053433c80c30d5e18dc35380810d5202cc358834307761aac02381d10d3607d410885db05160374084809b12860da42bf86b309b2077c007428b91961a7a0e8c6370d3e08043548233078a0a7a0a6c1d10187030c35586a901661ac400586a68187030c1df867881871a7c05986b10d5218dc0a686a711960914061869c829b18dc05986b10d5212f434c823500fa1a9a059c69f01660b02088c345013624b2059c25f0c6e044433c80b308161aa405686588223053434d80b30d5218dc0b783c104be092c35786590d3a0bec084809903ce0a2c359834b108e0e041048359022214e424d8595066a0dca0a6c14d053507461e086ae829b02cc35586a90c6e1a9c05ac9430afe14ec16840b3877e0b04170825f0cb219e434d81e50c6e026400882330d521a842fd803d07760574357804705d214f427a84fb016a02cc3cb84d310aa204c0a682af03560742170c67904be196400286a90c6e0eec01e86af04b21a6411a81bd0d66246435342df878219e2160c2590d310a6e12f8658852f0e2c1e14217850e12c4259845b090e085c0bf4111822219e411686ab07a618dc34f824b04be1a7432c81e701320a2c1a582090a6e1e2440d86a685170f04357814900ca1a9a088c6ab07a60a2c08884c10d4d044629b878902210a2e14580af04961a7a145c79b06de0e3a00ec1810baa17842ed852d0b3e007213fc04d009607b4145424f827e008211dc10909fa0da210ec5390a6e1e843c4892e81ab035406882e48433079c42041f986f614120ebc34f0aad074629782a08397072c122824e8397241c372406187de01820d9c4bd10f506a61198135094e20e40fb41a582d2045a0c1c34301421bfc22682ed10b9053e11a807c80c304fc030414d808208ea0a1c81b0459048e090875080db1c1412b866b02461a9c03687510c9209643a983e912ee0522036c7050402000a00ec5e30a9211b425b83e5026a073447888ff03f20b841ee884503c20e642658451089e01b4039801d05ea1354189821d01a60cfc24f832c81a7034c06a8338826708b4345412384aa1c12090c0130e0903b60ae804703ee0abc2fe8133038a072c13940138026020206bc22b03fa05aa056c1090611004e00983c10d15004e3248003046a004c335824904be096c37787530d4e208429b83bb0f1210a43a640138c92011c001823507761d340a481390565000e00187550d8602041e083bb0d161d341bd80130dde11e412a82590d4e1d4c47f84b9029102360ae81ed046607dc3e282188027091436140038c92052404083c10d160eec3a6808d0d4e004c0018047026a0dec05686d90622057411988130a361e5c3cc83a9115a10340f682b90ddd02b6009814901020f0434583bb0e9a023435381bd00071c54235848b08fe1bbc3a984a703a6166c2d283490f2e1524292866b068201c436c80031149004e04686a707761d341e0868b01021c5420f8013051225442cc83ff08b61bbc3a984a7063e166c2d288cd0c921e5c2a4852506821b62046c3bb0e9a0f04345808103ba096c33582550d8604e4046810106121922046c8a5052a1b6413583848113034c04680e280f302640eb4045907e18fa002c3bf008a06d401e8847000a011403c863f002e05342e18485015e048c0c1814b0da501e612c8045808a02b43614045808a022434086b9000a053c42381430b0601e400b8485015e079c240848310ce0484091839d01ae069413382df0cc20bcc05281b3127a18fc29c8537008e021c25088250a2a134c06481770352074407682970581035e240801701ae052433080650c7d022612e8045908e011435c86990cf6097c32d83bb007a1b2c0e6863908261b1425d835e808b011413f8680808b00f41dd8847090a02bc002812308d6116c12f8089008a18dc32881e705350d9e25d86d0808b02840f38235041614dc2698539104a011c0bb815302ae01141b340898cae0eec044869286df08d431b43678cb2029431b883102910a6e31981cd0826029410681490a6e)) (q (ReplayFast.packedGroup 6 0x116c46640f3891a03cc12386ca83bf12f424684b90ee203cc365801702e2069407a81df0ec6182c11d84f8848f03d4163865084770d0c3b185370f1214e43d0882f0556224a0efc4bd0ca212f407a848d09721dc407986cb002e05c439180a1007a00ce486844f006503d60d28692811701ec0a480170c7e1c140ef808b0e1e198425e80f48253234c41e4053846604a2007c053001d064e0c984e4831f064c0c740498092003a10dc1930b85076e133800e834f069c00741c9832609a20a2c1db001d022e130800e80d31d443b7814901e61dc400b808b0dc2095c3398277097221bc2ea879708ca069434987230c4e01a41ba8650811707240d28245015e022c474814501760a0c01e408b868612e444885df0b2a17542f18549042611b40d286930116214c2298445060a0bd40d882570ce619440f7c4b9008e030c11d82fd005107263b184b908da069434987230c4e04ea079c7510ede05241a1870d067a03cc3b182550b26003a079c1a50d261d440a480f30dc200f40ae84670e46095c12282550ce602bc00781ed0ca208cc41f809b008e042e27d853d09a603b2079c33d068607d44668255001e164c3b1803d063e085a020c041116901a61a281ed0baa177c2a485e3069a165407981b105ea086c1e3841900d216e41bc810b058907060e0817e834b1c343288263029207243b7838b034a1b2c0b882570ce608b44a1857b0f12206c43e807a8393069412c86ca834b0efc3b181c9015e05c412d80a10556092c3b7834f063215fc2bd853b0f120b4412386e1001e10a40d241c982e2096c05087230c4e072400783bf0ec60aac0f7825d0edd07be239834f063215fc2bc853b0bb607bc43c41c984b605c405081c90ede0d3c2a78263877e1d8a0e4c17104b602840e4822d04c61d8a12dc171014219cc12480af02e20efc116825b0ec6003c131c37b055606b20f7c1ef071a1f32103c651077e1a4c11a86930e1a081c3b781c90ca1081e0528651079a13dc41f814883df15e42ed8575025e0504008847303ce1f3422a83db07da07ba0e4c25d001e052408483bf07a21a4a0dbc475119d05ee27982d4800307940008127040d01ee12a800e800307941038787026e01ec0004111829205ec31f80810ca206dc32a84bb12e200f432686350c9204440a441b788fe0e0414387e105460a620bdc17b0c7e25c41dd81c90c9a052432481b70b461e8412f863304b220d431c424f88fe06f20bdc971049e1934002817b0c7d06fe0df816a82f7194431a814904b2092c12e825f0c7218f400786330262073443681bd10f2195429b841302f5093e4b8829683bf098c00741dd839a1a120e4c8990391074e1f2860e8393096431c41b7877607e432641ad83ce093a0d4c439035a10ba0b8c0130ea105b61f4847a82af0efc32683c10016194208ac347118d03ce0f68271100d03ae1c18157123d01ce03986cb01021b1431c80730d960f0433d81150d8e0dec02c86cf08c61ae42ff86c301d616a427b80f3001e05b420683a904b6196c41f894302e215ec3c481f881e718e403986cb078219ec08a86c700b21b3c35c80f3026a0c44366416d822a1b1c03986cb0d860aac1e0867b0c72011c2ff80590d9e1ae4075855d05860bcc0ee843f07a6100c40d86cd0b3e11b425c840081d71e140758943026a0a7a08ac07307761b2a039c14900e618e2088c527030101ce35c81150cb606dc36180730cf6002c08840c187d20b82039c0590d9e030423c86c3006e12ec17d86bb0bfe011c0e9834300161b1c01e846308261f1c03982c3054e0ab40b6858f0b7a238449083d5035105b625d834305f6118c20987c706b60d743c2879d0b82123c1eb81c90672055c0b64073868611e425d855b0aba157c2f1879d0b2201cc464848f11c206a20e9c1150f7506de12f86cc8183030405741a987ae0c1a0b6c34308da011c25d81790a3a148c28f879d0b2a16fc464848f05f20d9a060c6b90182045636180590d9e00dc25d82fb0c2a1efc33d8111877e1b1a06bc343091d0306124865a80b318e402c814880bf035c46640598d7206a4365805900be1b1c1df867b039a0a7c0d486cb00be1b1c35c8059077e19ec0e6800f04ba1b3425e82fb0186163c3ce86c30b92258202fc1a90d96016402f822d0cf6073400780470d86002c08886cd04ce196a02fc6c30d7206a4365800b00be0c2436640598d7206a436582fb00b219ec1df822d01821b1c1bd81b7022a1b3423f82df0d8610cc155881b081a1a8c2cd81d3095e0ae41d283a30f2e1ad4135816d0d6d06de35c83bf0d8e08b40d486cb0b7a1674361805f8016206c16f86cc80b3017c02c86c7008e06a436586b9022a1b343618111116d04561f081b280bf0164363804703521b2c17d896c80b300f40d486cb00b217142ca85bd0f3a16ec3cb86b905f61b0c02f86cd097a0d0c1b88359022a12c42358492822b05bc135828705021ad44b285b10d6d017e12e800f08fe171c29285bb0a921e5c0b786bb04961adc1a081bd0d6901660d486cb02de1ae417d86c303be10343688433097a0f4c36687ed08fe097c19a865b021200f41658357059a05fc0db805900be0a2408a84b1114a0d644b28373120220fa0efc03d0d720ae435b86c302de06a436582fb03a61ad44b281ed02ba0abc28d85230f2e165440e826b07fe) (q (ReplayFast.packedGroup 6 0x1be170801e800317542f087970a760002006c6550e22003400f814900de0242006c711001a1d9c1df869700ea01bc0a440758ee601d40c0406f8006017c36780f300f9003602f86cf014201bc29c85370f021e242ed87a100be1b3c050800d0ee60b7405e400d80061dc41f0800c817b1a5c38880030ee20b7c0a1406f80be1b3c3c3801280b3043403780cc80ab074400f40138e2205240098655000603d417d80550ee612f402f86cf0c5e1d541a180a10aae0eb42c785bd01861fe44708371003e041406083610352016204ac0c30042163a046c249003d015632a805f0d9e14cc00f8099105a02343b3801300be1a5c116800301ea1b3c10c8054811b004c1df869680ab0234388401380aa0524009800301e620b43b9409184be1dca009c05f0d9e19543aa80a10e22000c3b881cd00be1b3c11a813110fe004a046c24b0df5021e0f3847302d901563888055003e017c36780030ee2195411a82e10eaa07344444081839a0fa40d9407785f60fca02ac0550ee61c440c0865500eb000c3b8805f00f21b3a02ac055069e1d5202ac07700061dc41eb83e707d2017c367872b0c5e1c4417680af03ce11cc3f385d50bc201d42a4853b0a1e21e409b812701a60f2c11f80e301ce06bc077806b04fa01542a8407780be1b3c24b85e10a7601d43888077046a195203bc43501b60bb4057407580be1b3c052875480e30d3c052824c80cf073409880de80bf19540a4871100ba000c3b8808b04b20bac3b9405d84ae007a02dc0af02720e3a02cc2c50b15014e04a81970526249c0af82a4803f19ac00180530cea007c33986570cc209640c08073039a04c412580af03ce021c3194053800619cc15f80030ce6007c32b805300e6022c1f481cd029206cc2de879d0efe072a029c01f0cae18cc11a8003029203cc03e866a80670cac0b9401f8cc205241df80030ce601d432f801f049619d200fc3bf0cde000c11b867280370f8443084fe8027083c3cf813105da1bea001c1490026109400b83bb0c9a05c432085ef0006006c23684b9078204ec31a4013884a005c00980810006007c00d8149097211b41a1803300e6022c1f787d880670d0c25c80a1105e15e42ed8890803f02040a4801b0006109400b84630066084c1dd801f02e2016c039824500b202bc1ae8053068612e41fa85db0af217042ef85950baa178c2a4846d013625640f784530361016e25c814e80b305240018425002e0eec0b88343003612e423687c10212014e12b866e8067007c00d8003029212e42128017077605c436e834300661784448401b8292000c212801702e20d0c00d83bb0ece19541e086970f1e01cc04583ef026a1cb404d82570ced000e0018148806719341198425002e13642a3883f06ea00ca001c00304f2000c1e08071084a005c1dd864d0582060412c8073006b04c405640038242000c01a83c10d2900d621280170006014c01a8425002e0604050808106f6109400b813f07820aac0fc81ad0b4602bc3d082491286195a029c003078218d2001c425002e000c329825f0102060431981350c9207e42d187a104b220d40394003884a005c02980730006096406c4003884a005c029807301ba000c12c840480a7109400b878f002500d612c8072806725cc337401b884a006c00b402d822218ea010c0990969007e1dd805c8037052400f847f004201641dd802d002600cc00d402d8ca6008402c801304ae101200fc02100b2096404083bb0782006c0a4801f037a004c01986e2804300841dd801a80430f041c582010102004c1bd803508fe016c016802100a500d6040801307820e2c00f81bd005b19f43c7863a803f084c009801b003e0164029808106f60086016896501420794212878f055617dc34181eb0f0e008429c821d110a1e841ed83ed006a05f2016c635113208bc01681f9014a1694319853b04920e3c057405380b2004c02986350ca6020412f8633014a00b2029c0590426004c4b280a1022602040c0813f03f21e2c42b401f8026020412b801e8067022c19e83430b25007e045825900a6007c31980330ca5014e12c808b0d2a195c019c33d0591007e045813500a5006e38e864d003e0f04347801b00b2022c1228081015e095c337804700661b74207823302ba07b400981490136042c41f403384ae1ee445f81f50102069c20f816b023614aa00dc3c10d1e007c019876500360604442805f0dba1f4c0f2864d046a07dc28e877d0415017e127801a80671f4c00983c10d1e193438e849d084a02040a4803300bd007e00f805d87821a3a00fc081050e1b7414080af03da09ac3268233103a14fc3be801f00b21f4c3cf401f850e1b7414080af03da09ac3268233103a1514412854309a60574207805d00ce187c38e808b008e023415780ed019217f4065801f038a0524009809109860414150407187761a3a02fc201002e12341dd81df0782085c02dc081050e016c466822b00be116c3f9405b817a016c45281a7083e10ec1aa807100ee04720d3c31f103d047614381bd08b6122c11281c9023a046c0d3405f850e017a10bc6970ece020432a8139046a011c159867705c209241f786fb03ce1fea0efc3c107761b7400b81710cfa04e41a1808103f2111c2d1844b0f42164c41a897481e712e425e8017034a1dc40ef86e101e600f410b831f037a) (ReplayFast.packedGroup 6 0xd3c164844b001900a60498082804b04ec02481430172090a006c3ef055600c42c94009813600243b2800d02920d24012870900060484326810912ee20f443e858f0f3a1f9c17686f2801b02ec014809b029200343268037024100360a480250136012c00680090eca02ec3638709029e000c090887d0e9a1f4c17d83430b1a01542c780c2813700a405d80ab0d8d01560048765052a02340e186f308e62142025c6dd01761b1c065802981761b1c00487650c9a0524012807d0e99009600480f30ec90036037870880131c243a68149030200a41168003001201d412584990de6012c36e802500fe02d4006833280970d14025403982be05f2014c68f01761b1c3268235030222140018763039a081402a888e80130024240849b00ea0b4c04d40098e9a002401c824b0de601d40a4802580061d8c05d8025006e1932012c0030ec612ec1a2847901761b1c0f380a50022082428381b90a6213dc2c785e70a9204b401280290c9900e600486dd01761b1c03a80a5108e02d403f849b06b20cd40a480030ec600e40dc858f0c9a042417d8372807302ec363803901571a3c11a864c8073000c116817f001b0c7c3ed4009801a002403a824b0de600e4423849b03020cd40a4804b81761b1c0f380a50e3a187c05884dd0a6214e429b8549104a135c3d0864d0212005408085cb082e0134025844f01da085405582390256137a01cc18104961bcc138847901761b1c03a81e7014a0b5c38e861f0162137429885390a92201c11f827f03e2062406980d5027a00e418740b18176032c363400d81761b1c03a8149017a1b74006818104961bcc3a680b1019708c432640b181761b1c138871d0c3e137429885390a92135c326827f0201003603a80bb0d8e1d3405280bd0dba120c001849b06620cbc0d3818d001a08b4135895306d602c41288320817b120c05e807f065e126a05ec14900ea02ec363874d00061d8c032864c817702ec3b2870900ba000c045887d0292193400189770ec502ee12c87088173063c11240b5829e05f2055c26d061a1be413240858f020212054c5e10bb614ec042c59f0f6901fe0a7818c80bf04fc1944057881a104c024c13b028605f2022c1090251001e0038704801f03cc03e40078292001c35c800f127e001c00786810d72000c02280cd02620124102863e8093003c34080070d72011409880490a3a1df4054863e808b001c35c8049001e1a0405e80a5068a06e427b804480930524387800f000e1ae407983430c7e24fc438400f801e0efc38482ab000e1ae400b863f062e028402483e5027e087442b4049800e1ae41df8709002e0524005870f001e02d405e400f8da618fc00386b90142003c1df8709002e0124387846d096e07a2024c0070d72028400783bf0e12005c1168149034a0bec25d87bf0179003e1df8709000e1ae400b80030292002c3878847045a01fc0b0831f0fc60124113822b099205f417881fb02ce160c0dd83330dca08640074049800e1ae41df8709002e0524005870f045a01fc18f87e302c2050c0b986e500ae017c10c821f03fe01242c1407f800e1ae442380170006063400681a7028605cc19982cd05a61b9424d80dd043202f202fc3bf0e12001c35c80170006211c116827b0432008c0b8817300ae017c3f1808502da0c6c03f84610936047c05e809b859a0372042c00d06420c2c0dd8333001e03fa02fc02302e205cc02b80bb04460c7418f804908c2069c1c385828047089c18f818c800f008c003863f0116005c38483e5045a064c02f83530291017e00b80b90e11008e01e80078292065402f863f0116000c0b4809b02de05e4003870f019603cc1a185570b79001e0a588e9010a07d400180050ffe02ac003802305fe069c18f87b9045205cc0b541a7801a07040c64179808e033436982d902ba05e4291851f104a16fc41f87ff0195026e0b4863f01361ffc0a4801705f6022c38780f306860fca0b4c169032b022c00b870907ca206c2d285a30a761e840d38149032a20cc005845309d61c3a0d3c63f0136005c05cc149001622c202fc05f011602e40d2c01707ca206c2cf85bf12421c1a02fc6810292022c00180cd002e104c31f805f09760d7c45840dd81ba0d5a055c0dd01550036256800c831b12c4006417d895e00320b9c28f001905c6148800c82db0d8c006416186ca00320afc2810019053e143800c828b05840064143851a003209dc48b001900061178000826f079c0c64127846212aa080c345020103ae23180ea822b12f408a40db846a036a007c145001d03ce00180f28243000c0d240018022000208ec0030c4d046e00186508227000c39140e981c603a402680d2821704c40e687d08203026c08480e880ab0264050805481b7026406d40ed8896114c074823d0096061c0c2827281cf0a8417284c3031207cc455402983ce004400a81b10051007e001825f040e007a06fc6c30f0e1b6206ac23d047e061406a40d98d9a1eb434a40cb81961c3a066c21b0e19032e040870c8193000c07a40c3820220f2060c149000606d434a80f3011603d41f482fb0d02095c00f85d70c6902f60ed801e80c7104c0314091845a1a5203ac25f003d014e29885d500a5017e0e684bb08da0fa406b84130bba144c36840138bba144c490400d8026017c367800d04621952006c00d0ea9)))) (q (q (ReplayFast.packedGroup 6 0x52007c07312ca003a00dc0f3097600d200bc1311229002600f8008800b0014004400d807a0022005c3bf0013002400b87148013005c003800d1302003400b808b00e600440048149005a04e4091800b0976000c30b8007003a11b41a48369005e0bdc00d88630baa0934227837d06fe0bb40518093015e00a419b82e701a6138a00bc00d011601cc00e80a50012052401880170272001c176802b015d00c600680090062022c039878f001200c4006808b00e6015400e4031805a0522014c3ed005100b60058009002e11b425c802d0192030434185f70d1618d41f0807301ae00dc05080110baa17842ee818311b2068c2f184d90a26050409782b106060c140c58059067211f40db81ab033100b600b80c9045a0bec00483e1001612e4236841311f5005e00580c90976002400b87530ca6031c00ec00d0061005e041800d8012001c01c801700e6003403640178016001c0168017001200e425b846d039a04d41f2839700760a7440688f1059e176c28e859f029a010c15e86170db205d400e815302c900ee11780608073052401c803b001500e600b802d0012002c25d8073007204d41f282fb0b56074c3a986d90b7e021401b81108073002c01c80730077005c25d802d0012149c0364039805a08bc00580170976002409a83e505f6074c04285be805b0524016806d0016005c25d802d01820bec1168009002e0f94031800a805b002c004801700e600e423684b7027e253c016813280730524039803900e6002c00b800901620bec44e822d0d16010c3ee88348073002400b800b05f62274048402d827e054200bc017029100a61a882a9099a125200bc029002e044c08e811b000603d4016803904ee002400584b90fd2178429683ef026a159c2ed859f0a1e17542f1854906920424422827501120c9404b84bf09de0ad201cc017007200a2016c02900ba005a014c0730006091a00cc0750069002e005808b00e600b400c80290292002401d8139015900ee22480c8805b00b400480290016001c039811b00de012c324402d8052052400c83490012002c2f7811b01e60f8424b85dd0bbe0bec2898595025a0dc40d4884f06f203c41934029803200a4012c0250ea500ae18088788053001c00581808033001c037800b805a002c0e6800907ca052400c84bd126e00aa00cc02b003201b40148025828e194a005c01900761234034800900760fbc08d811d022600b409a800b000e05240a28025015e11cc01583490212125443185d50bc2176c2a4850f0a5a167c0448567108a1814192844f012e026c26181850542034411f80e501f2013c196833680770064003803984b200d6001876e805b0064005822d018100ae00c805d000d00a605c8018804b04ec01c4019829200240398025003200a402f83e5039a00ac11a865301e624da015c3e5027e02a412980350ca500a60128073005208d4117802c8053211c0398019004a002409f80110016052402483e5039a02141de852900ce159c0d0819d009a0104057805b03ce061c0c481850a6214dc2a084d30f1204941c9802b089e00ec03880d30322058c07b8517005212fa024c03502350106125800680770f9409f880b0a6e1e241c9844f09a604940ac83dd039a055429881e5010a14a40d0804d00ce159c2a683bd00e2034c135826f031a039c1ac833b065900660038049001205240058073004a02c402f83e5039a015c0e683e502de04fc0088653046a152c04285310a6e14a43cb84d30f1221140d0819d03c20364092803b0082061400c80511182088202fc0bd0011015e079847305f62142012c00900e604fc0a48057010e017c064869507ca0d2412986350bc2042404c853b0a1e13c4093820d01c602bc33e81e3019e0092043c057001201cc09f80070292017c2fb80c90d2a0f94079808d015e02ec04385b70bb6177c2cf85950c6a023c05f809d07260bec0ea828b066d017e005822c80af0024039813f0016052400180f507ca02c4116863506a61a2a005c0090292001c02b805f0006002c0b783c2801703d402e800b015601b2005c653001601b202fc00704b2015e0038149001201cc02b805f016602f44a285a50b3e14ec2ed80db04a6194a059c0bd07ca251415b85a50b3e14942ed85bf016608d409b8125015e054c09d8039022e103437180f303b902ce0598652817b000c328876f046a03cc030405f80ae01cc00381490012211c058805f128a0adc2d2853b01b600b202fc00300e60dec3288113023a036c08480990a6214e429b84d70f120f7430283d307e2092c24d80af066a04640744057801201cc003814900ae03241f289450b3e176c02f869504a602ce05d804880af0024039813f0022001c0a4805f017a03244a2859b0b4a167c3cc853b0bb6094c32980990432083c05780fb022e015c05940bd80e603241f289450b3e176c04680af0176086432980a10ea502ee079877e80bf01cc0038149001202c400180f500be04441258099043202ba02fc9450b4a14ec02f886d0c92255406f40b984b2001a02fc13f068a017c2298446816301d400340ab86f6250c155857f0af6143c3c481f90722066c080409b833e038412040838302001a006c00d00b901c61f28135010a0ef42a68529047a019c0c480d480ab046c025c13907c201c2024c08d015d00c60378006801b) (q (ReplayFast.packedGroup 4 0x11cc31a868b05f60d0c4ab889b038e1fe404f8509025603c423e4001801a0d0c0ae81e50022014c0008507032e0a4c493817b005500660a4800301920064391862700e603cc037808d015e046c0068473026208d4023838f0a621e0408c85db0051004e0a4800d00e6006c20984bb05f6004c00e80270ca6002c08886350c760734098815d045e00cc1b340278026006c039802700ca01e4005868a804f00dc25d82fb003a01d43938753004e1df40468073115e02ba00ec00d082611b400e4013801a006c17d84bb082601cc0088181005a19042f786530c9211b4009834301fa055c3e383d70c6a0d741ad85b305c60a941b385110b7616f42e287850f3a165428483690ff200c4297810f007e0ab4053806b098900b600d8181005a1d4c0a3806e805b00dc03982fb097600b200dc0730006048c0648651046a002400d807d0069004e006846d022a0f9c0094031801a12ec20987990bc603ac14d8338805f08ac0fe81be805b0254037402b801a05743cb80b6805300a408382da804f12ec2ae858f0b7a179c006846308260a6c17d8921004e10dc0e383eb07b2073c18a82e5060e03bc3d24029801a04c410783df0a6e1e04086810509a6176c0bb82db02b60b1200fc0f505d2194200ec3e911f5005604c8349004210d427b80af05de) (ReplayFast.packedGroup 3 0x80a000c00d00e6004407983490026002c436800f002e00042f7864905f6075c1d6858f0b7a04b43fc837107aa040c1084001801600440798073000221b40078017046a005200bc6350d16237c0eb858e801f03cc00180c9003e194427b823500410006039801101e6002c4368017001e006432085ef0c9218ec1178000803301cc0798349046a0112007c635001e1a2a00bc0030ca2003c09140118292004400b80750ca5005e00c801100de006c0398235002e14743be808d00de01cc41080ae8037002c062401181e601cc03780190016023405782850bba144c040800d07d20a142ee851303b2177c2ca85db0af2))) (q (ReplayFast.packedGroup 2 0x2d4011831f005d00260068001002201cc436800f00120054329863b03020794117810a802b00040078009002201cc11a82e900f213dc0c0877d0dc613743a9400980e6048c0048034801f0034008807310da002c06486350bee1a0c33e868b12ca04240f2834509ba14e4283887310d61e8418183190576) (q (ReplayFast.packedGroup 1 0x1432940038002017400580c100f603cc1a48077000209640018068800b051c0364001829200240008011001a0014012400d801a004c0a7800b00fe) (ReplayFast.packedGroup 0 0x70292000412c805d0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478474 : (runProg 6 (evenMask 217) (s2478474,get4 s2478474 0) p2478474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h36 h58 h60 h92 h94 h100 h107 h122 h123 h124 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u116 := (R (R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u44 := (R u108 Z2223 108)
  have u106 := (R u124 (R u108 (R u107 Z2252 107) 108) 124)
  have u112 := (R u124 (R u108 (R u107 Z2255 107) 108) 124)
  have u76 := (R u124 (R u108 (R u107 Z2259 107) 108) 124)
  have u52 := (R u116 Z2647 116)
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1288,Z2793,Z3904⟩,⟨(R u1 Z402 1),Z1583,(R u121 Z3136 121),(R Z3984 u32 32)⟩,⟨Z758,Z2064,Z3443,(R Z4068 u32 32)⟩,⟨(R Z1017 u92 92),(R u57 Z2499 57),Z3733,(R Z1017 u92 92)⟩⟩,⟨⟨Z61,Z1381,Z2855,Z3928⟩,⟨Z456,(R u101 (R u65 Z1703 65) 101),Z3232,Z4003⟩,⟨Z859,(R (R u107 Z2222 107) u123 123),Z3512,Z4093⟩,⟨(R Z1102 u30 30),Z2594,Z3780,(R Z1102 u30 30)⟩⟩,⟨⟨Z158,(R Z1472 u30 30),(R u57 Z2919 57),(R Z3946 u76 76)⟩,⟨Z560,(R (R (R u36 Z1843 36) u44 44) u52 52),Z3321,Z4024⟩,⟨Z884,Z2340,Z3575,Z4125⟩,⟨(R u71 Z1175 71),(R u124 (R u116 Z2691 116) 124),Z3829,(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z331 71),(R u94 Z1543 94),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z3965 u32 32)⟩,⟨Z657,Z1958,Z3384,Z4046⟩,⟨Z935,(R Z2408 u43 43),Z3656,Z4153⟩,⟨Z1228,Z2764,Z3879,Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1311 u30 30) u58 58),Z2799,(R Z3909 u32 32)⟩,⟨Z436,Z1588,(R u121 Z3143 121),Z3989⟩,⟨Z771,(R Z2086 u43 43),Z3452,(R Z4073 u32 32)⟩,⟨Z1032,Z2537,Z3756,Z1032⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1391 u92 92) u123 123),Z2862,Z3932⟩,⟨Z483,(R u36 Z1724 36),Z3236,(R Z4010 u112 112)⟩,⟨Z868,(R u37 Z2294 37),Z3530,Z4100⟩,⟨(R u7 Z1135 7),(R Z2616 u52 52),Z3786,(R u7 Z1135 7)⟩⟩,⟨⟨Z179,(R u94 Z1529 94),(R u57 Z2923 57),(R (R Z3951 u76 76) u106 106)⟩,⟨(R Z570 u44 44),(R u101 Z1890 101),Z3327,Z4029⟩,⟨Z902,Z2345,Z3589,Z4131⟩,⟨Z1189,(R u101 Z2729 101),Z3833,Z1189⟩⟩,⟨⟨(R u7 Z335 7),(R u94 Z1551 94),(R (R Z3024 u43 43) u60 60),Z3970⟩,⟨(R Z678 u30 30),(R u37 (R u7 Z1974 7) 37),Z3390,Z4052⟩,⟨Z952,Z2438,Z3663,Z4158⟩,⟨(R u57 Z1244 57),Z2768,Z3883,(R u57 Z1244 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1338 u92 92) u122 122),Z2808,Z3918⟩,⟨Z444,Z1598,(R (R Z3180 u30 30) u58 58),Z3994⟩,⟨Z787,(R (R Z2138 u44 44) u58 58),Z3470,(R Z4078 u32 32)⟩,⟨(R Z1073 u69 69),(R (R Z2562 u52 52) u58 58),Z3760,(R Z1073 u69 69)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1397,(R Z2881 u52 52),Z3938⟩,⟨Z493,Z1729,(R (R Z3260 u123 123) u128 128),Z4015⟩,⟨Z875,(R u101 Z2307 101),Z3563,(R Z4115 u106 106)⟩,⟨(R u7 Z1145 7),(R u116 Z2627 116),Z3816,(R u7 Z1145 7)⟩⟩,⟨⟨(R Z269 u5 5),(R u94 Z1533 94),(R u57 Z2927 57),(R Z3956 u76 76)⟩,⟨Z602,(R u101 Z1896 101),Z3334,Z4034⟩,⟨Z910,Z2349,Z3611,(R Z4136 u106 106)⟩,⟨Z1201,(R u101 Z2742 101),Z3866,Z1201⟩⟩,⟨⟨(R u7 Z341 7),Z1566,(R u57 Z3111 57),Z3975⟩,⟨(R u7 Z714 7),(R u101 (R u71 Z2000 71) 101),Z3427,(R Z4058 u112 112)⟩,⟨Z972,(R Z2456 u44 44),Z3670,Z4164⟩,⟨(R u57 Z1253 57),Z2772,(R Z3896 u76 76),(R u57 Z1253 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1363,Z2829,(R Z3922 u106 106)⟩,⟨Z452,(R u37 (R u1 Z1672 1) 37),(R u94 Z3193 94),Z3999⟩,⟨Z833,(R (R Z2143 u44 44) u58 58),Z3501,(R Z4089 u112 112)⟩,⟨Z1080,(R (R Z2567 u52 52) u58 58),Z3764,Z1080⟩⟩,⟨⟨(R u36 Z154 36),Z1461,(R Z2885 u52 52),(R Z3942 u76 76)⟩,⟨(R Z519 u43 43),(R Z1814 u100 100),Z3267,(R Z4019 u32 32)⟩,⟨Z879,Z2332,Z3569,Z4121⟩,⟨(R u71 Z1167 71),(R u124 (R u116 Z2682 116) 124),Z3825,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z321 71),(R u94 Z1539 94),(R u121 Z2940 121),Z3961⟩,⟨(R Z625 u5 5),(R u37 Z1909 37),Z3339,(R Z4041 u106 106)⟩,⟨Z922,Z2382,Z3651,(R Z4148 u112 112)⟩,⟨Z1219,Z2757,Z3875,Z1219⟩⟩,⟨⟨Z387,Z1572,(R u57 Z3118 57),Z3980⟩,⟨(R u7 Z725 7),Z2026,Z3434,Z4063⟩,⟨(R Z995 u52 52),(R Z2461 u44 44),Z3710,(R Z995 u52 52)⟩,⟨(R u121 Z1271 121),Z2783,Z3900,(R u121 Z1271 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1302,Z2794,Z3906⟩,⟨Z410,Z1584,(R u121 Z3137 121),Z3985⟩,⟨Z762,(R u57 Z2070 57),Z3445,(R Z4069 u32 32)⟩,⟨Z1023,(R u57 Z2503 57),Z3739,Z1023⟩⟩,⟨⟨(R u65 Z70 65),Z1384,Z2856,Z3929⟩,⟨Z457,(R u101 (R u65 Z1704 65) 101),Z3233,Z4004⟩,⟨Z864,(R u37 Z2278 37),Z3514,Z4095⟩,⟨(R u94 Z1111 94),Z2611,Z3782,(R u94 Z1111 94)⟩⟩,⟨⟨(R u36 Z159 36),Z1499,(R u57 Z2920 57),(R Z3947 u76 76)⟩,⟨Z563,(R (R (R u36 Z1844 36) u44 44) u52 52),Z3322,(R Z4025 u106 106)⟩,⟨Z897,Z2341,Z3577,Z4128⟩,⟨Z1182,(R u116 (R Z2696 u100 100) 116),Z3830,Z1182⟩⟩,⟨⟨(R u71 Z332 71),(R u94 Z1544 94),(R u57 Z3010 57),Z3966⟩,⟨(R Z675 u30 30),(R u37 (R u7 Z1962 7) 37),Z3385,Z4048⟩,⟨Z943,(R u107 Z2420 107),Z3658,Z4154⟩,⟨Z1235,Z2765,Z3880,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1312 u58 58),Z2804,(R Z3910 u32 32)⟩,⟨Z440,Z1589,(R u121 Z3144 121),(R Z3990 u106 106)⟩,⟨Z773,(R u121 (R u107 Z2106 107) 121),Z3454,(R Z4074 u32 32)⟩,⟨Z1041,Z2541,Z3757,Z1041⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1392 u92 92) u123 123),Z2868,Z3935⟩,⟨(R (R Z488 u76 76) u106 106),(R u36 Z1726 36),Z3237,Z4011⟩,⟨Z869,(R u37 Z2296 37),Z3531,Z4101⟩,⟨(R u7 Z1137 7),(R Z2618 u52 52),Z3787,(R u7 Z1137 7)⟩⟩,⟨⟨Z261,(R u94 Z1530 94),(R u57 Z2924 57),(R (R Z3953 u76 76) u112 112)⟩,⟨(R Z571 u44 44),(R u101 Z1891 101),Z3328,Z4030⟩,⟨Z905,Z2346,Z3591,(R (R Z4133 u106 106) u112 112)⟩,⟨Z1194,(R u101 Z2732 101),Z3854,Z1194⟩⟩,⟨⟨(R u7 Z336 7),Z1553,Z3105,(R Z3971 u106 106)⟩,⟨(R u94 Z697 94),(R u101 (R u71 Z1988 71) 101),Z3401,Z4054⟩,⟨Z966,Z2439,Z3665,Z4160⟩,⟨(R u57 Z1245 57),Z2769,Z3884,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1341,Z2811,Z3919⟩,⟨Z446,Z1603,(R (R Z3181 u30 30) u58 58),Z3995⟩,⟨Z798,(R (R Z2140 u44 44) u58 58),Z3477,Z4082⟩,⟨Z1076,(R (R Z2563 u52 52) u58 58),Z3761,Z1076⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1402,(R Z2882 u52 52),(R Z3939 u76 76)⟩,⟨Z496,Z1732,(R (R Z3262 u123 123) u128 128),Z4016⟩,⟨Z876,(R u101 Z2310 101),Z3564,(R Z4118 u112 112)⟩,⟨(R u7 Z1146 7),(R Z2646 u123 123),Z3820,(R u7 Z1146 7)⟩⟩,⟨⟨Z285,(R u94 Z1536 94),(R u57 Z2928 57),(R Z3958 u76 76)⟩,⟨Z605,(R u101 Z1901 101),Z3335,(R Z4035 u32 32)⟩,⟨Z917,Z2365,Z3613,(R Z4138 u106 106)⟩,⟨(R Z1203 u32 32),Z2753,Z3868,(R Z1203 u32 32)⟩⟩,⟨⟨(R u7 Z342 7),Z1568,(R u57 Z3112 57),Z3976⟩,⟨(R u7 Z716 7),Z2011,Z3430,Z4059⟩,⟨(R Z992 u52 52),(R Z2457 u44 44),Z3703,Z4167⟩,⟨(R u57 Z1254 57),Z2773,Z3897,(R u57 Z1254 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1364,Z2832,(R Z3925 u112 112)⟩,⟨Z453,(R u37 (R u1 Z1677 1) 37),(R (R Z3205 u122 122) u128 128),Z4000⟩,⟨(R u65 Z840 65),(R u108 (R u107 Z2197 107) 108),Z3508,(R Z4090 u112 112)⟩,⟨Z1095,(R u116 Z2580 116),Z3775,Z1095⟩⟩,⟨⟨Z155,(R Z1468 u30 30),(R u116 Z2886 116),(R Z3943 u76 76)⟩,⟨(R u107 Z535 107),(R u36 Z1822 36),Z3272,Z4020⟩,⟨Z880,Z2333,Z3570,Z4122⟩,⟨(R u71 Z1171 71),(R u124 (R u116 Z2684 116) 124),Z3826,(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z327 71),(R u94 Z1540 94),(R u121 Z2941 121),Z3962⟩,⟨(R Z647 u69 69),(R u37 Z1912 37),Z3372,(R Z4043 u112 112)⟩,⟨Z924,Z2385,Z3652,(R Z4149 u112 112)⟩,⟨Z1220,Z2758,Z3876,Z1220⟩⟩,⟨⟨(R u1 Z389 1),(R Z1574 u32 32),(R u57 Z3123 57),Z3981⟩,⟨(R u71 Z736 71),(R u36 Z2028 36),Z3436,Z4064⟩,⟨(R Z996 u52 52),(R u57 Z2490 57),Z3712,(R Z996 u52 52)⟩,⟨(R u121 Z1274 121),Z2784,Z3901,(R u121 Z1274 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1309 u30 30),Z2795,Z3907⟩,⟨(R u65 Z415 65),Z1585,(R u121 Z3138 121),Z3986⟩,⟨Z765,(R u57 Z2074 57),Z3446,(R (R Z4070 u32 32) u106 106)⟩,⟨Z1025,(R u121 Z2519 121),Z3752,Z1025⟩⟩,⟨⟨Z88,(R (R Z1389 u92 92) u123 123),Z2859,Z3930⟩,⟨Z459,Z1712,Z3234,Z4007⟩,⟨Z865,(R u37 Z2285 37),Z3515,Z4096⟩,⟨(R u94 Z1119 94),Z2613,Z3783,(R u94 Z1119 94)⟩⟩,⟨⟨(R u36 Z160 36),(R u94 Z1527 94),(R u57 Z2921 57),(R Z3949 u76 76)⟩,⟨(R Z568 u44 44),(R u37 (R Z1888 u5 5) 37),Z3323,(R Z4027 u112 112)⟩,⟨Z899,Z2342,Z3578,Z4129⟩,⟨Z1183,(R u37 Z2703 37),Z3831,Z1183⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u94 Z1545 94),(R u57 Z3012 57),Z3967⟩,⟨(R Z676 u30 30),(R u37 (R u7 Z1971 7) 37),Z3386,(R Z4050 u32 32)⟩,⟨Z945,(R u107 Z2427 107),Z3660,Z4156⟩,⟨(R u57 Z1239 57),Z2766,Z3881,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1313 u30 30) u58 58),Z2806,Z3913⟩,⟨Z441,Z1592,Z3158,(R Z3992 u112 112)⟩,⟨Z776,Z2126,Z3456,(R Z4075 u32 32)⟩,⟨(R Z1046 u5 5),Z2548,Z3758,(R Z1046 u5 5)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1393 u123 123),Z2874,Z3936⟩,⟨(R (R Z489 u76 76) u106 106),(R u36 Z1727 36),(R (R Z3258 u123 123) u128 128),Z4012⟩,⟨Z871,Z2299,Z3534,Z4102⟩,⟨(R u7 Z1139 7),(R Z2619 u52 52),Z3789,(R u7 Z1139 7)⟩⟩,⟨⟨Z264,(R u94 Z1531 94),(R u57 Z2925 57),(R Z3954 u76 76)⟩,⟨(R Z572 u44 44),(R u101 Z1892 101),Z3331,Z4032⟩,⟨Z908,Z2347,Z3593,(R Z4134 u106 106)⟩,⟨Z1195,(R u101 Z2738 101),Z3855,Z1195⟩⟩,⟨⟨(R u7 Z338 7),Z1564,(R u57 Z3106 57),(R Z3973 u112 112)⟩,⟨(R u7 Z710 7),(R u101 (R u71 Z1997 71) 101),Z3424,Z4055⟩,⟨Z968,Z2444,Z3666,Z4161⟩,⟨(R u57 Z1248 57),Z2770,Z3885,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1358,Z2813,Z3920⟩,⟨Z450,(R (R Z1657 u92 92) u128 128),(R (R Z3183 u30 30) u58 58),Z3997⟩,⟨(R (R Z806 u76 76) u112 112),(R (R Z2141 u44 44) u58 58),Z3483,(R Z4085 u106 106)⟩,⟨Z1077,(R (R Z2565 u52 52) u58 58),Z3762,Z1077⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1408,Z2883,(R Z3940 u76 76)⟩,⟨Z499,Z1757,(R Z3263 u123 123),Z4017⟩,⟨Z877,Z2329,Z3566,(R Z4119 u112 112)⟩,⟨(R u71 Z1161 71),(R u124 (R u116 Z2675 116) 124),Z3822,(R u71 Z1161 71)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u94 Z1537 94),(R (R u57 Z2929 57) u58 58),(R Z3959 u76 76)⟩,⟨Z609,(R u101 (R Z1904 u69 69) 101),Z3336,Z4037⟩,⟨Z919,Z2375,Z3620,(R Z4139 u106 106)⟩,⟨Z1213,Z2754,Z3873,Z1213⟩⟩,⟨⟨(R u7 Z344 7),Z1569,(R u57 Z3116 57),Z3978⟩,⟨(R u7 Z720 7),(R u36 Z2022 36),Z3432,Z4060⟩,⟨(R Z993 u52 52),(R Z2458 u44 44),Z3707,(R Z993 u52 52)⟩,⟨(R u121 Z1265 121),Z2776,Z3898,(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1365,Z2837,(R Z3926 u112 112)⟩,⟨Z454,(R u37 (R u1 Z1678 1) 37),Z3211,Z4001⟩,⟨(R u65 Z849 65),(R u108 (R u107 Z2200 107) 108),Z3509,Z4091⟩,⟨(R Z1098 u30 30),(R u116 Z2583 116),Z3776,(R Z1098 u30 30)⟩⟩,⟨⟨(R u36 Z156 36),(R Z1469 u30 30),(R u116 Z2892 116),(R Z3944 u76 76)⟩,⟨(R u107 Z538 107),(R u36 Z1831 36),Z3278,Z4021⟩,⟨Z881,Z2335,Z3572,Z4123⟩,⟨(R u71 Z1172 71),(R u116 Z2686 116),Z3827,(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z328 71),(R u94 Z1541 94),(R u121 Z2942 121),Z3963⟩,⟨Z652,(R u37 Z1915 37),Z3375,Z4044⟩,⟨Z926,Z2392,Z3653,(R Z4151 u112 112)⟩,⟨Z1223,Z2760,Z3877,Z1223⟩⟩,⟨⟨(R u1 Z392 1),(R Z1578 u32 32),(R u57 Z3124 57),Z3982⟩,⟨(R u71 Z740 71),(R u36 Z2029 36),Z3437,(R Z4065 u32 32)⟩,⟨(R u116 Z1000 116),(R u57 Z2493 57),Z3713,(R u116 Z1000 116)⟩,⟨(R u121 Z1276 121),Z2788,Z3902,(R u121 Z1276 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z1310 u30 30) u58 58),Z2796,Z3908⟩,⟨(R u65 Z424 65),Z1586,(R u121 Z3142 121),Z3988⟩,⟨Z769,(R u57 Z2083 57),Z3449,(R (R Z4072 u32 32) u112 112)⟩,⟨Z1028,(R u121 Z2532 121),Z3754,Z1028⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1390 u92 92) u123 123),Z2861,Z3931⟩,⟨Z460,(R u36 Z1723 36),Z3235,(R Z4008 u106 106)⟩,⟨Z866,(R u37 Z2291 37),Z3519,Z4099⟩,⟨Z1125,(R Z2615 u52 52),Z3784,Z1125⟩⟩,⟨⟨(R u36 Z161 36),(R u94 Z1528 94),(R u57 Z2922 57),(R Z3950 u76 76)⟩,⟨(R Z569 u44 44),(R u101 Z1889 101),Z3324,Z4028⟩,⟨Z901,Z2343,Z3579,Z4130⟩,⟨Z1186,(R u37 Z2716 37),Z3832,Z1186⟩⟩,⟨⟨Z334,(R u94 Z1546 94),(R u57 Z3014 57),Z3969⟩,⟨(R Z677 u30 30),(R u37 (R u7 Z1973 7) 37),Z3388,Z4051⟩,⟨Z948,(R Z2432 u112 112),Z3661,Z4157⟩,⟨(R u57 Z1242 57),Z2767,Z3882,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1314 u30 30) u58 58),Z2807,Z3914⟩,⟨Z443,Z1597,(R Z3179 u58 58),Z3993⟩,⟨(R Z779 u32 32),Z2135,Z3458,(R Z4077 u32 32)⟩,⟨(R Z1072 u69 69),Z2560,Z3759,(R Z1072 u69 69)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1396,(R Z2880 u52 52),Z3937⟩,⟨(R (R Z492 u76 76) u106 106),(R u36 Z1728 36),(R (R Z3259 u123 123) u128 128),Z4013⟩,⟨Z873,(R u101 Z2304 101),Z3545,(R Z4114 u106 106)⟩,⟨(R u7 Z1143 7),(R u116 Z2626 116),Z3791,(R u7 Z1143 7)⟩⟩,⟨⟨Z267,(R u94 Z1532 94),(R u57 Z2926 57),(R Z3955 u76 76)⟩,⟨Z599,(R u101 Z1895 101),Z3333,Z4033⟩,⟨Z909,Z2348,Z3608,(R Z4135 u106 106)⟩,⟨Z1198,(R u101 Z2740 101),Z3861,Z1198⟩⟩,⟨⟨(R u7 Z340 7),Z1565,(R u57 Z3110 57),Z3974⟩,⟨(R u7 Z713 7),(R u101 (R u71 Z1999 71) 101),Z3425,(R Z4056 u106 106)⟩,⟨Z970,Z2451,Z3668,Z4163⟩,⟨(R u57 Z1251 57),Z2771,(R Z3895 u76 76),(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨Z35,Z1361,Z2815,(R Z3921 u106 106)⟩,⟨Z451,(R u37 (R u1 Z1666 1) 37),(R (R Z3184 u30 30) u58 58),Z3998⟩,⟨(R u1 Z814 1),(R Z2142 u58 58),Z3500,(R Z4086 u106 106)⟩,⟨Z1079,(R Z2566 u58 58),Z3763,Z1079⟩⟩,⟨⟨Z141,Z1447,(R Z2884 u52 52),(R Z3941 u76 76)⟩,⟨(R Z515 u43 43),(R Z1791 u43 43),Z3266,Z4018⟩,⟨Z878,Z2330,Z3568,Z4120⟩,⟨(R u71 Z1165 71),(R u124 (R u116 Z2678 116) 124),Z3823,(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z319 71),(R u94 Z1538 94),(R u121 Z2939 121),Z3960⟩,⟨(R Z621 u5 5),Z1905,Z3337,Z4040⟩,⟨Z921,(R (R Z2377 u106 106) u112 112),Z3647,(R Z4147 u112 112)⟩,⟨Z1217,Z2755,Z3874,Z1217⟩⟩,⟨⟨(R u71 Z362 71),Z1571,(R u57 Z3117 57),Z3979⟩,⟨(R u7 Z722 7),Z2025,Z3433,Z4061⟩,⟨(R Z994 u52 52),(R Z2460 u44 44),Z3708,(R Z994 u52 52)⟩,⟨(R u121 Z1270 121),Z2781,Z3899,(R u121 Z1270 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1378,Z2841,Z3927⟩,⟨Z455,(R u101 (R u65 Z1698 65) 101),Z3231,(R Z4002 u32 32)⟩,⟨(R u65 Z853 65),(R u108 (R u107 Z2203 107) 108),Z3510,Z4092⟩,⟨(R Z1101 u30 30),(R Z2592 u122 122),Z3778,(R Z1101 u30 30)⟩⟩,⟨⟨(R u36 Z157 36),(R Z1470 u30 30),(R Z2909 u128 128),(R (R Z3945 u32 32) u76 76)⟩,⟨Z558,(R (R (R u36 Z1839 36) u44 44) u52 52),Z3319,Z4023⟩,⟨Z882,Z2339,Z3574,Z4124⟩,⟨(R u71 Z1174 71),(R u124 (R u116 Z2688 116) 124),Z3828,(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z330 71),(R u94 Z1542 94),(R u121 Z2944 121),Z3964⟩,⟨Z654,Z1957,Z3382,Z4045⟩,⟨Z932,(R Z2404 u43 43),Z3654,(R Z4152 u112 112)⟩,⟨Z1225,Z2762,Z3878,Z1225⟩⟩,⟨⟨(R u1 Z398 1),Z1580,(R u121 Z3132 121),Z3983⟩,⟨(R u71 Z749 71),Z2031,Z3439,(R Z4066 u32 32)⟩,⟨(R u116 Z1003 116),(R u57 Z2497 57),Z3715,(R u116 Z1003 116)⟩,⟨(R u121 Z1277 121),Z2790,Z3903,(R u121 Z1277 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
