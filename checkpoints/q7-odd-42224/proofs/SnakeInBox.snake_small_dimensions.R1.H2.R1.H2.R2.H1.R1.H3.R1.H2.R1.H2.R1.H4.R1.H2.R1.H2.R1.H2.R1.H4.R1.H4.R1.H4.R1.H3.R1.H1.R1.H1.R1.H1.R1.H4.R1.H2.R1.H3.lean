import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2486831 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195197) (lf 155653) (lf 155653)) (node (lf 6644097059) (lf 131955623329876) (lf 6644097059) (lf 6644097059)) (lf 1630279) (lf 486445941139456036)) (node (node (lf 647185) (lf 12886007872) (lf 647185) (lf 647185)) (lf 129204227498147) (lf 663631) (lf 1941739)) (node (node (lf 99516339626117) (lf 12081004588) (lf 99516339626117) (lf 99516339626117)) (lf 12953460881) (lf 123709622509781) (lf 62129856946225)) (node (node (lf 720662262378037388) (lf 139650460008506) (lf 720662262378037388) (lf 720662262378037388)) (lf 69823350956063) (lf 123709890863261) (lf 141304358904001))) (node (node (node (lf 1409359877) (lf 3342663) (lf 1409359877) (lf 1409359877)) (node (lf 125906229436579) (lf 136355548954736) (lf 125906229436579) (lf 125906229436579)) (lf 360328107062231048) (lf 4353927054535982596166)) (node (node (lf 1140957193) (lf 15436144742) (lf 1140957193) (lf 1140957193)) (lf 97318390292621) (lf 62128917192721) (lf 68726792429645)) (node (node (lf 118209782145171) (lf 138550008840236) (lf 118209782145171) (lf 118209782145171)) (lf 279253416822489110) (lf 9150593986187843240088) (lf 9445818463007429755056)) (node (node (lf 10805829783) (lf 13423370312) (lf 10805829783) (lf 10805829783)) (lf 140200686117039) (lf 69825364451359) (lf 3162371))) (node (node (node (lf 7231862348606289805445) (lf 3244381) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10847144907794593103878) (lf 745551) (lf 66527500755017)) (node (node (lf 1812111379) (lf 13087473688) (lf 1812111379) (lf 1812111379)) (lf 7449468967) (lf 5704933395) (lf 139104396091565)) (node (node (lf 10805780629) (lf 16644472952) (lf 10805780629) (lf 10805780629)) (lf 16711688373) (lf 14967070875) (lf 7986798647)) (node (node (lf 35736342732825) (lf 16644595832) (lf 35736342732825) (lf 35736342732825)) (lf 1153027620231053472) (lf 53332689952801) (lf 3244303))) (node (node (node (lf 110511187370117) (lf 3252619) (lf 110511187370117) (lf 110511187370117)) (lf 1908903) (lf 6241787981) (lf 132506789388489)) (node (node (lf 46730922074117) (lf 102265050841116) (lf 46730922074117) (lf 46730922074117)) (lf 62125695672337) (lf 120960776315028) (lf 69826572574767)) (node (node (lf 120409073868947) (lf 138550679928886) (lf 120409073868947) (lf 120409073868947)) (lf 8389091373) (lf 51132995575837) (lf 17249050861)) (node (node (lf 88521223381137) (lf 15034081376) (lf 88521223381137) (lf 88521223381137)) (lf 46734412128261) (lf 8302034753247350751392) (lf 3178785)))) (node (node (node (node (lf 9518817198302440767492) (lf 3277119) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11476983971) (lf 125358687682646) (lf 11476983971) (lf 11476983971)) (lf 98531217821735768159698950) (lf 130307766132933)) (node (node (lf 9961593105864873607174) (lf 13422878792) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1053937981860438178) (lf 1712335) (lf 62129722712165)) (node (node (lf 7822122132367603810436) (lf 11543273516) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3959873587) (lf 123709622509769) (lf 508967238281003088)) (node (node (lf 990879889489035404) (lf 12885549120) (lf 990879889489035404) (lf 990879889489035404)) (lf 69823216705583) (lf 139103053717661) (lf 141304224686305))) (node (node (node (lf 4630683653) (lf 3260747) (lf 4630683653) (lf 4630683653)) (node (lf 12148056197) (lf 139654620758136) (lf 12148056197) (lf 12148056197)) (lf 119310502125765) (lf 130857454854342)) (node (node (lf 3288604689) (lf 16644104312) (lf 3288604689) (lf 3288604689)) (lf 130303739125901) (lf 123709085556937) (lf 110016382146554406048989228)) (node (node (lf 7896026202252887867526) (lf 12886376512) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 531458844581478422) (lf 1794139) (lf 811091)) (node (node (lf 14966579355) (lf 14227767363) (lf 14966579355) (lf 14966579355)) (lf 140200551866527) (lf 123710025195735) (lf 3227907))) (node (node (node (lf 319495) (lf 3244383) (lf 319495) (lf 319495)) (lf 15503515811) (lf 1695949) (lf 66528037642313)) (node (node (lf 3422740499) (lf 116558433779736) (lf 3422740499) (lf 3422740499)) (lf 16040468655) (lf 1744981) (lf 130307497500845)) (node (node (lf 50031738724379) (lf 105565330604086) (lf 50031738724379) (lf 50031738724379)) (lf 1581209) (lf 68725987057755) (lf 2089213)) (node (node (lf 35736342700049) (lf 17047249022) (lf 35736342700049) (lf 35736342700049)) (lf 680003) (lf 53332622835744) (lf 3178773))) (node (node (node (lf 1155085) (lf 10201653272) (lf 1155085) (lf 1155085)) (lf 1450121) (lf 14027432133) (lf 136905372803273)) (node (node (lf 86321931657363) (lf 109961632350236) (lf 86321931657363) (lf 86321931657363)) (lf 11879702701) (lf 1761367) (lf 110620845065368920025317422)) (node (node (lf 18143888236565) (lf 13087752250) (lf 18143888236565) (lf 18143888236565)) (lf 8389140509) (lf 105181121531399715726917660) (lf 2089087)) (node (node (lf 123708011454621) (lf 16107044943) (lf 123708011454621) (lf 123708011454621)) (lf 97926681115943859833552900) (lf 9445746396616225063072) (lf 3309861)))) (node (node (node (node (lf 1597573) (lf 3227973) (lf 1597573) (lf 1597573)) (node (lf 55528357404677) (lf 136354475212896) (lf 55528357404677) (lf 55528357404677)) (lf 8486466157489704943750) (lf 127558718357668)) (node (node (lf 1695889) (lf 14227767303) (lf 1695889) (lf 1695889)) (lf 3288703019) (lf 1712209) (lf 59930565189677)) (node (node (lf 47830433718291) (lf 13892943916) (lf 47830433718291) (lf 47830433718291)) (lf 3959840787) (lf 119311441666201) (lf 141303419363537)) (node (node (lf 6375612447) (lf 123158187999296) (lf 6375612447) (lf 6375612447)) (lf 96111964126363120197550110) (lf 1826911) (lf 141303956250817))) (node (node (node (lf 11074084997) (lf 3211601) (lf 11074084997) (lf 11074084997)) (lf 125906229502117) (lf 8560262142083443769540) (lf 1071984270166769830)) (node (node (lf 10805715085) (lf 17046757502) (lf 10805715085) (lf 10805715085)) (lf 1062946280693907596) (lf 132506252353737) (lf 132507057873069)) (node (node (lf 13745439023113) (lf 1474639) (lf 13745439023113) (lf 13745439023113)) (lf 12953510069) (lf 6376087635) (lf 8523817079)) (node (node (lf 8191210140627843104918) (lf 15033172035) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1581121) (lf 123710025162911) (lf 3293443))) (node (node (node (lf 1368199) (lf 3342687) (lf 1368199) (lf 1368199)) (lf 127005875298467) (lf 1794255) (lf 15638257893)) (node (node (lf 10403094675) (lf 126454038577176) (lf 10403094675) (lf 10403094675)) (lf 16040452263) (lf 51132995510293) (lf 9298240007368015970476)) (node (node (lf 10404369013426501148690) (lf 13893025846) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1531963) (lf 68725718605853) (lf 2089195)) (node (node (lf 87045020344130017658339344) (lf 125357748158536) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1613893) (lf 123710025212065) (lf 3326229))) (node (node (node (lf 112711552868493) (lf 11543830572) (lf 112711552868493) (lf 112711552868493)) (lf 1400875) (lf 14832738501) (lf 1925227)) (node (node (lf 117108525670547) (lf 117658213859356) (lf 117108525670547) (lf 117108525670547)) (lf 16174686383) (lf 531472590289027094) (lf 140203907735783)) (node (node (lf 6241361941) (lf 116560715481146) (lf 6241361941) (lf 6241361941)) (lf 1423205655862673436) (lf 123709890977949) (lf 69826907979838)) (node (node (lf 8265006124671624741008) (lf 16912449615) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 125908377215173) (lf 7181492323) (lf 3260711)))) (node (node (node (node (lf 1597587) (lf 3211591) (lf 1597587) (lf 1597587)) (node (lf 12148056227) (lf 138553766936676) (lf 12148056227) (lf 12148056227)) (lf 44535120453641) (lf 61029942616135)) (node (node (lf 1695903) (lf 15033171975) (lf 1695903) (lf 1695903)) (lf 3020201997) (lf 53331750395921) (lf 62129722662957)) (node (node (lf 47832447049751) (lf 125355869110316) (lf 47832447049751) (lf 47832447049751)) (lf 34638307680295) (lf 136903762026697) (lf 9445818464107210014896)) (node (node (lf 6375596055) (lf 136352327729216) (lf 6375596055) (lf 6375596055)) (lf 140200686117051) (lf 69825498701911) (lf 9482770506747171700928))) (node (node (node (lf 13221601413) (lf 3277139) (lf 13221601413) (lf 13221601413)) (lf 30239724199971) (lf 8560262142083443753096) (lf 66527500755045)) (node (node (lf 14027071633) (lf 100065759117336) (lf 14027071633) (lf 14027071633)) (lf 3288719399) (lf 8265082710607389065360) (lf 139104396091621)) (node (node (lf 13745371906056) (lf 15033860192) (lf 13745371906056) (lf 13745371906056)) (lf 1499289) (lf 14967087323) (lf 8523800679)) (node (node (lf 35736342749209) (lf 15435874371) (lf 35736342749209) (lf 35736342749209)) (lf 35738289045536) (lf 9371954918371161129118) (lf 3211529))) (node (node (node (lf 40133852274697) (lf 3244399) (lf 40133852274697) (lf 40133852274697)) (lf 11208532105) (lf 1925339) (lf 136904835915977)) (node (node (lf 46730922074131) (lf 139648178307096) (lf 46730922074131) (lf 46730922074131)) (lf 62125695688749) (lf 50583239688212) (lf 62129856929895)) (node (node (lf 102814874558611) (lf 125356540198966) (lf 102814874558611) (lf 102814874558611)) (lf 4362559533) (lf 68725987057741) (lf 1794235)) (node (node (lf 106113677910173) (lf 14227767375) (lf 106113677910173) (lf 106113677910173)) (lf 55531042054213) (lf 123709890961617) (lf 3195163))) (node (node (node (lf 918820095555379332) (lf 12214919222) (lf 918820095555379332) (lf 918820095555379332)) (lf 10994736874783114616866) (lf 14832738445) (lf 7449960547)) (node (node (lf 117108525703317) (lf 131951865233436) (lf 117108525703317) (lf 117108525703317)) (lf 16174686381) (lf 999917878962077846) (lf 9372026984762365821102)) (node (node (lf 86322065875085) (lf 126456320278586) (lf 86322065875085) (lf 86322065875085)) (lf 35738356211759) (lf 123709890928845) (lf 141304359002353)) (node (node (lf 3422855203) (lf 117661971955796) (lf 3422855203) (lf 3422855203)) (lf 125908377182341) (lf 1876069) (lf 3326251))))) (node (node (node (node (node (lf 286725) (lf 3244349) (lf 286725) (lf 286725)) (node (lf 6644129827) (lf 136353669906516) (lf 6644129827) (lf 6644129827)) (lf 56630687899719) (lf 468429893160960036)) (node (node (lf 385055) (lf 1597447) (lf 385055) (lf 385055)) (lf 129205167038635) (lf 647239) (lf 15906726059)) (node (node (lf 117108525670533) (lf 100067101294636) (lf 117108525670533) (lf 117108525670533)) (lf 16174817457) (lf 119311441764553) (lf 62129856913457)) (node (node (lf 990879889489084564) (lf 12885450816) (lf 990879889489084564) (lf 990879889489084564)) (lf 34638576148527) (lf 139103322218653) (lf 141304358772929))) (node (node (node (lf 2483101701) (lf 3162443) (lf 2483101701) (lf 2483101701)) (node (lf 12148121765) (lf 138554572243056) (lf 12148121765) (lf 12148121765)) (lf 468414498119122952) (lf 4353927054535982596134)) (node (node (lf 2214731785) (lf 16107044871) (lf 2214731785) (lf 2214731785)) (lf 130304007577771) (lf 101553310987325458780586000) (lf 68726792429613)) (node (node (lf 118209782210711) (lf 139649520484396) (lf 118209782210711) (lf 118209782210711)) (lf 531458844581576742) (lf 9150562459341049888920) (lf 974947)) (node (node (lf 12819112095) (lf 1695811) (lf 12819112095) (lf 12819112095)) (lf 140200686117023) (lf 69825364418591) (lf 3187075))) (node (node (node (lf 1105927) (lf 3277149) (lf 1105927) (lf 1105927)) (lf 10847144912193109417990) (lf 876623) (lf 66528037642341)) (node (node (lf 3422724115) (lf 109961363914776) (lf 3422724115) (lf 3422724115)) (lf 7449600047) (lf 6107619411) (lf 132507057627309)) (node (node (lf 14563877013) (lf 16912908412) (lf 14563877013) (lf 14563877013)) (lf 1482905) (lf 1794203) (lf 7986667575)) (node (node (lf 53328528777241) (lf 16912449603) (lf 53328528777241) (lf 53328528777241)) (lf 1597507) (lf 53332555735073) (lf 3260687))) (node (node (node (lf 13490069641) (lf 3187075) (lf 13490069641) (lf 13490069641)) (lf 1450149) (lf 7315529805) (lf 16175145189)) (node (node (lf 46731190509573) (lf 105563585773596) (lf 46731190509573) (lf 46731190509573)) (lf 62126769446929) (lf 118761551593620) (lf 69826438324327)) (node (node (lf 981871590655615122) (lf 139650191573046) (lf 981871590655615122) (lf 981871590655615122)) (lf 8389091357) (lf 68725718556701) (lf 17249050845)) (node (node (lf 123705863938201) (lf 15301640271) (lf 123705863938201) (lf 123705863938201)) (lf 55531042021381) (lf 9445746397716005191840) (lf 3178789)))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 1106053) (lf 1106053)) (node (lf 93469629776035) (lf 136353804124246) (lf 93469629776035) (lf 93469629776035)) (lf 127008023060679) (lf 129757943210180)) (node (node (lf 1187975) (lf 1695751) (lf 1187975) (lf 1187975)) (lf 1053944579064430763) (lf 1695943) (lf 68727060930667)) (node (node (lf 7822230218758660702340) (lf 13087637548) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 3691405347) (lf 136904298930391) (lf 508967238281003056)) (node (node (lf 1302559) (lf 13893107776) (lf 1302559) (lf 1302559)) (lf 69823216705567) (lf 139103053652125) (lf 141304224686273))) (node (node (node (lf 4630814725) (lf 3293515) (lf 4630814725) (lf 4630814725)) (node (lf 15369412773) (lf 139654889193596) (lf 15369412773) (lf 15369412773)) (lf 110514274869385) (lf 130857454854310)) (node (node (lf 5436088337) (lf 16912449543) (lf 5436088337) (lf 5436088337)) (lf 792728653582860428) (lf 132505178579145) (lf 110016824881924623630434348)) (node (node (lf 7896026205551489900678) (lf 1474627) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 4353710854812276670486) (lf 6376104027) (lf 811059)) (node (node (lf 12819095703) (lf 14228676692) (lf 12819095703) (lf 12819095703)) (lf 9371810785588751548590) (lf 140202833862875) (lf 3252619))) (node (node (node (lf 581639) (lf 3277151) (lf 581639) (lf 581639)) (lf 12282355879) (lf 1679555) (lf 132506789404901)) (node (node (lf 5570224147) (lf 117657945423896) (lf 5570224147) (lf 5570224147)) (lf 11745452199) (lf 51132995625029) (lf 139104127393965)) (node (node (lf 10404224882845128286226) (lf 12214362166) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 2040001) (lf 53332555816989) (lf 2072811)) (node (node (lf 53328528744465) (lf 13422420040) (lf 53328528744465) (lf 53328528744465)) (lf 811075) (lf 53332488618016) (lf 3195157))) (node (node (node (lf 95117487743109) (lf 10469212167) (lf 95117487743109) (lf 95117487743109)) (lf 1908913) (lf 14832771277) (lf 16712081641)) (node (node (lf 99516071190675) (lf 10469629980) (lf 99516071190675) (lf 99516071190675)) (lf 106114751783085) (lf 47834326425623) (lf 110621361578709332567638062)) (node (node (lf 2214830107) (lf 109963645616186) (lf 2214830107) (lf 2214830107)) (lf 8388976669) (lf 105181121517887267174711324) (lf 69826438225983)) (node (node (lf 123705863905425) (lf 16107823216) (lf 123705863905425) (lf 123705863905425)) (lf 117111747322053) (lf 6913040483) (lf 3326245)))) (node (node (node (node (lf 1204359) (lf 3260741) (lf 1204359) (lf 1204359)) (node (lf 1315075282931302404) (lf 138553498501216) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 1646665) (lf 129757741613220)) (node (node (lf 1302663) (lf 14228185172) (lf 1302663) (lf 1302663)) (lf 3020251173) (lf 53331750395977) (lf 68726792478765)) (node (node (lf 30238650343447) (lf 116559775957036) (lf 30238650343447) (lf 30238650343447)) (lf 12148056213) (lf 123709622493385) (lf 141303419347177)) (node (node (lf 2080595991) (lf 125357211287616) (lf 2080595991) (lf 2080595991)) (lf 96114251527134608856825886) (lf 53332690034775) (lf 141303956119745))) (node (node (node (lf 13221568645) (lf 3244369) (lf 13221568645) (lf 13221568645)) (lf 125905692565637) (lf 8560226109437932765320) (lf 130857387475110)) (node (node (lf 14026940557) (lf 85772107743256) (lf 14026940557) (lf 14026940557)) (lf 1062944631225090188) (lf 123709085524113) (lf 139104127639781)) (node (node (lf 18143619768329) (lf 1695924) (lf 18143619768329) (lf 18143619768329)) (lf 1499317) (lf 6376087579) (lf 8121147495)) (node (node (lf 1318945) (lf 15033983072) (lf 1318945) (lf 1318945)) (lf 4362592305) (lf 140202833862815) (lf 3326211))) (node (node (node (lf 1630343) (lf 3342691) (lf 1630343) (lf 1630343)) (lf 127005875364007) (lf 1925327) (lf 136905372803303)) (node (node (lf 10403111059) (lf 131951596797976) (lf 10403111059) (lf 10403111059)) (lf 8781505959783715651750) (lf 50583239802948) (lf 9298226494919463764140)) (node (node (lf 87421711769747) (lf 116560447045686) (lf 87421711769747) (lf 87421711769747)) (lf 279255615845777434) (lf 53332555767885) (lf 2089179)) (node (node (lf 87046200935750735069642768) (lf 131954818023496) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 46734412161093) (lf 141302345490641) (lf 3211543))) (node (node (node (lf 95118293049477) (lf 1474567) (lf 95118293049477) (lf 95118293049477)) (lf 32438613270563) (lf 15906480325) (lf 7449976939)) (node (node (lf 117110136283283) (lf 123155772080156) (lf 117110136283283) (lf 117110136283283)) (lf 132504104607919) (lf 531476438915268630) (lf 132507192058031)) (node (node (lf 3394345040695296950284) (lf 117660227125306) (lf 3394345040695296950284) (lf 3394345040695296950284)) (lf 1564735) (lf 139103053766869) (lf 69826371108926)) (node (node (lf 1335331) (lf 16913129596) (lf 1335331) (lf 1335331)) (lf 117111478853765) (lf 6913024035) (lf 3309863)))) (node (node (node (node (lf 1597603) (lf 3227975) (lf 1597603) (lf 1597603)) (node (lf 15369281699) (lf 139653278580836) (lf 15369281699) (lf 15369281699)) (lf 44535120437257) (lf 61029808365639)) (node (node (lf 1695919) (lf 15033491552) (lf 1695919) (lf 1695919)) (lf 7315234853) (lf 62128917192777) (lf 68727060930637)) (node (node (lf 84023517438318590189256710) (lf 126455380754476) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 34638307680279) (lf 119311307448473) (lf 8892402629997261095088)) (node (node (lf 6375858207) (lf 138551351017536) (lf 6375858207) (lf 6375858207)) (lf 106115691372719) (lf 53332690001951) (lf 9482770506747171569856))) (node (node (node (lf 11074183301) (lf 3342675) (lf 11074183301) (lf 11074183301)) (lf 56628540137507) (lf 647245) (lf 57731273498697)) (node (node (lf 7674638256168252833928) (lf 102264782405656) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4228259887) (lf 8855378520966094717072) (lf 132507057823949)) (node (node (lf 17593863946248) (lf 15302295652) (lf 17593863946248) (lf 17593863946248)) (lf 2039991) (lf 1810651) (lf 8523800663)) (node (node (lf 53328528793625) (lf 15436636262) (lf 53328528793625) (lf 53328528793625)) (lf 12953575601) (lf 1843297) (lf 3326217))) (node (node (node (lf 9740205138888510980100) (lf 3285391) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1450151) (lf 1053962173398220994) (lf 16712016103)) (node (node (lf 46731190509587) (lf 94568469331996) (lf 46731190509587) (lf 46731190509587)) (lf 62126769446959) (lf 121510599237781) (lf 69826572574827)) (node (node (lf 120409073885339) (lf 126456051843126) (lf 120409073885339) (lf 120409073885339)) (lf 4362559517) (lf 53332555702301) (lf 2072701)) (node (node (lf 123705863954589) (lf 14228774996) (lf 123705863954589) (lf 123705863954589)) (lf 46734143692805) (lf 141302345474265) (lf 3244315))) (node (node (node (lf 918828891648401540) (lf 12482723847) (lf 918828891648401540) (lf 918828891648401540)) (lf 96218878664867) (lf 15906480269) (lf 7449960491)) (node (node (lf 99516071190661) (lf 136349911810076) (lf 99516071190661) (lf 99516071190661)) (lf 106114751766673) (lf 122060287959190) (lf 9372022478413690945710)) (node (node (lf 121506572230805) (lf 131953878499386) (lf 121506572230805) (lf 121506572230805)) (lf 35738356211743) (lf 139103322218709) (lf 141304359002337)) (node (node (lf 6644080675) (lf 123159530176596) (lf 6644080675) (lf 6644080675)) (lf 7822338331541218279556) (lf 59930162520133) (lf 3178801))))) (node (node (node (node (node (lf 548869) (lf 3277117) (lf 548869) (lf 548869)) (node (lf 3615787041520735256611) (lf 138552693194836) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 98530627489893313900199942) (lf 486444291670442020)) (node (node (lf 647199) (lf 1105987) (lf 647199) (lf 647199)) (lf 102816082649251) (lf 778319) (lf 16040943787)) (node (node (lf 117110136348821) (lf 102266124582956) (lf 117110136348821) (lf 117110136348821)) (lf 16174686353) (lf 136903762043093) (lf 62129856716849)) (node (node (lf 990879889489084556) (lf 13087801408) (lf 990879889489084556) (lf 990879889489084556)) (lf 34638576148511) (lf 139103053717709) (lf 141304224751857))) (node (node (node (lf 4630585349) (lf 3195211) (lf 4630585349) (lf 4630585349)) (node (lf 11611185285) (lf 139654083887216) (lf 11611185285) (lf 11611185285)) (lf 468418346611163144) (lf 4353900032388126785574)) (node (node (lf 3288473609) (lf 16107233392) (lf 3288473609) (lf 3288473609)) (lf 95119232770189) (lf 101553901283135817486237712) (lf 59930162339885)) (node (node (lf 6715326495144419672198) (lf 12215287862) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 531458844581576726) (lf 9150593986187843141784) (lf 974931)) (node (node (lf 14966595743) (lf 1597519) (lf 14966595743) (lf 14966595743)) (lf 105015911309487) (lf 105784551419033653416149022) (lf 3195139))) (node (node (node (lf 73735) (lf 3162463) (lf 73735) (lf 73735)) (lf 11745419427) (lf 876635) (lf 62129454227529)) (node (node (lf 5570207763) (lf 10201194520) (lf 5570207763) (lf 5570207763)) (lf 11879702699) (lf 5839151123) (lf 139104127590605)) (node (node (lf 14563942553) (lf 17047126142) (lf 14563942553) (lf 14563942553)) (lf 2039989) (lf 1810525) (lf 2039929)) (node (node (lf 53328528777233) (lf 16913031292) (lf 53328528777233) (lf 53328528777233)) (lf 565315) (lf 53332622934096) (lf 3293455))) (node (node (node (lf 13490135177) (lf 3219847) (lf 13490135177) (lf 13490135177)) (lf 1351817) (lf 6241755205) (lf 16712016101)) (node (node (lf 10182728842672787832836) (lf 10469531676) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 11215908654132681342992) (lf 120960574849172) (lf 69826438324271)) (node (node (lf 981886983952621714) (lf 105565599039546) (lf 981886983952621714) (lf 981886983952621714)) (lf 4362444829) (lf 68725718491165) (lf 141304224653533)) (node (node (lf 106113677893777) (lf 15302516836) (lf 106113677893777) (lf 106113677893777)) (lf 97926090784102505085681668) (lf 9445746397716005126304) (lf 3227941)))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 138552827412566) (lf 1351717) (lf 1351717)) (lf 7896134315035445444742) (lf 129757943210148)) (node (node (lf 1302673) (lf 1105999) (lf 1302673) (lf 1302673)) (lf 1053944579064422562) (lf 1827023) (lf 62129722712109)) (node (node (lf 1237015) (lf 109962706092076) (lf 1237015) (lf 1237015)) (lf 3691405331) (lf 123709622509721) (lf 508967238012370992)) (node (node (lf 2214846487) (lf 116561118134336) (lf 2214846487) (lf 2214846487)) (lf 69823216672815) (lf 9298167940976811344076) (lf 141304224555201))) (node (node (node (lf 9463472261) (lf 3342667) (lf 9463472261) (lf 9463472261)) (lf 15369281669) (lf 128107668906183) (lf 1071984270166769830)) (node (node (lf 5436219409) (lf 16912539772) (lf 5436219409) (lf 5436219409)) (lf 1062946280693907620) (lf 132506252353741) (lf 132507057873125)) (node (node (lf 1253401) (lf 1597620) (lf 1253401) (lf 1253401)) (lf 105015642742935) (lf 6241869907) (lf 679987)) (node (node (lf 14966579351) (lf 14362001475) (lf 14966579351) (lf 14966579351)) (lf 9371810785588751548574) (lf 123710025195679) (lf 3260675))) (node (node (node (lf 1122439) (lf 3293535) (lf 1122439) (lf 1122439)) (lf 15503581351) (lf 1794253) (lf 136904835916005)) (node (node (lf 3025491222364862709779) (lf 123155503644696) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 16040452267) (lf 51132995624981) (lf 9298240007368016167116)) (node (node (lf 10404368998033204142098) (lf 13087719478) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 2039961) (lf 68725718605909) (lf 2072795)) (node (node (lf 53330676293657) (lf 13893173320) (lf 53330676293657) (lf 53330676293657)) (lf 1614019) (lf 123710025212121) (lf 3227925))) (node (node (node (lf 95118293082253) (lf 10470088732) (lf 95118293082253) (lf 95118293082253)) (lf 1908873) (lf 15906513101) (lf 16175145161)) (node (node (lf 117108257235091) (lf 13892812828) (lf 117108257235091) (lf 117108257235091)) (lf 132503030849709) (lf 531476438915366982) (lf 132507192090855)) (node (node (lf 2214830101) (lf 12482895930) (lf 2214830101) (lf 2214830101)) (lf 1423172670513840156) (lf 123709890978005) (lf 69826908110942)) (node (node (lf 123708011454617) (lf 16643981391) (lf 123708011454617) (lf 123708011454617)) (lf 125907840344261) (lf 7181475939) (lf 3211559)))) (node (node (node (node (lf 1335431) (lf 3342661) (lf 1335431) (lf 1335431)) (node (lf 10773348923200854310916) (lf 139653010145376) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 44535120453701) (lf 1062977070777794724)) (node (node (lf 1433735) (lf 14362001415) (lf 1433735) (lf 1433735)) (lf 3288703013) (lf 62127843418185) (lf 68727060930661)) (node (node (lf 47830836387863) (lf 117659287601196) (lf 47830836387863) (lf 47830836387863)) (lf 12148048020) (lf 136904298930389) (lf 141303419314353)) (node (node (lf 6375596059) (lf 126456722931776) (lf 6375596059) (lf 6375596059)) (lf 106115691405487) (lf 69825498701915) (lf 141303419248833))) (node (node (node (lf 10000375941) (lf 3342673) (lf 10000375941) (lf 10000375941)) (lf 125906229436549) (lf 8560262138234951729288) (lf 1908841)) (node (node (lf 11879456905) (lf 94568200896536) (lf 11879456905) (lf 11879456905)) (lf 1062946280693858444) (lf 132505178546321) (lf 130307900350637)) (node (node (lf 18143619751945) (lf 14228553812) (lf 18143619751945) (lf 18143619751945)) (lf 12282405017) (lf 6107586587) (lf 8121147479)) (node (node (lf 18144022470681) (lf 15301640259) (lf 18144022470681) (lf 18144022470681)) (lf 4362592289) (lf 140202699612375) (lf 3350935))) (node (node (node (lf 1122313) (lf 3309933) (lf 1122313) (lf 1122313)) (lf 8486322024707295297670) (lf 1794243) (lf 132506789404873)) (node (node (lf 84672462880915) (lf 136349643374616) (lf 84672462880915) (lf 84672462880915)) (lf 1450033) (lf 50583239802900) (lf 9298240007367613317292)) (node (node (lf 102815008792731) (lf 117659958689846) (lf 102815008792731) (lf 102815008792731)) (lf 12819325099) (lf 68725987057749) (lf 2089147)) (node (node (lf 87046201075363972919820304) (lf 138551887888456) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 55530505183301) (lf 123710025113761) (lf 3227927))) (node (node (node (lf 112711552835717) (lf 1474695) (lf 112711552835717) (lf 112711552835717)) (lf 58826892337187) (lf 13758931085) (lf 7315742819)) (node (node (lf 86321931657349) (lf 125354795368476) (lf 86321931657349) (lf 86321931657349)) (lf 12953460909) (lf 122610110881991) (lf 140203907735727)) (node (node (lf 88521223397525) (lf 123157785346106) (lf 88521223397525) (lf 88521223397525)) (lf 35738356244535) (lf 121510733455517) (lf 17114587327)) (node (node (lf 2617548835) (lf 17046683727) (lf 2617548835) (lf 2617548835)) (lf 125907571875973) (lf 7181459491) (lf 3326247)))) (node (node (node (node (lf 873787397950718084) (lf 3260743) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413499043) (lf 136354877866086) (lf 99517413499043) (lf 99517413499043)) (lf 57729796874249) (lf 61029808365607)) (node (node (lf 927837191354318982) (lf 15301640199) (lf 927837191354318982) (lf 927837191354318982)) (lf 7315234829) (lf 53331750363153) (lf 68727060930605)) (node (node (lf 84023517546408279781031942) (lf 131952938975276) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 30239992635415) (lf 136904298930377) (lf 9445818464107209818288)) (node (node (lf 3468267126628559306774) (lf 139650862661696) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 106115691372703) (lf 69825498701855) (lf 9482770506746634698944))) (node (node (node (lf 13221666949) (lf 3178845) (lf 13221666949) (lf 13221666949)) (lf 56628540203047) (lf 745549) (lf 66528037642343)) (node (node (lf 1204243) (lf 105563317338136) (lf 1204243) (lf 1204243)) (lf 7449485359) (lf 5839167571) (lf 132507057823917)) (node (node (lf 17593863929864) (lf 15436513382) (lf 17593863929864) (lf 17593863929864)) (lf 1581237) (lf 14832853147) (lf 8523800631)) (node (node (lf 53330676293663) (lf 16107724912) (lf 53330676293663) (lf 53330676293663)) (lf 12953575585) (lf 53332690051153) (lf 3162383))) (node (node (node (lf 84122371432581) (lf 3309935) (lf 84122371432581) (lf 84122371432581)) (lf 11879637129) (lf 1679437) (lf 15638257865)) (node (node (lf 15944596496389) (lf 12080873500) (lf 15944596496389) (lf 15944596496389)) (lf 35737416605713) (lf 119311307415701) (lf 69826572574823)) (node (node (lf 102815008776339) (lf 131953610063926) (lf 102815008776339) (lf 102815008776339)) (lf 8389140539) (lf 68725987057693) (lf 8389501021)) (node (node (lf 123705863954585) (lf 14362001487) (lf 123705863954585) (lf 123705863954585)) (lf 55530236715013) (lf 141302345441441) (lf 3277083))) (node (node (node (lf 253969) (lf 12483354682) (lf 253969) (lf 253969)) (lf 102816082665643) (lf 8707854109071898083468) (lf 495455339820105770)) (node (node (lf 117108257235077) (lf 138548935098396) (lf 117108257235077) (lf 117108257235077)) (lf 132504104607917) (lf 118761685827734) (lf 1974385)) (node (node (lf 88521223348365) (lf 136351925076026) (lf 88521223348365) (lf 88521223348365)) (lf 69823350956087) (lf 123709890928797) (lf 141304358969569)) (node (node (lf 2886000675) (lf 125358553464916) (lf 2886000675) (lf 2886000675)) (lf 8412634141899923931268) (lf 59930162274341) (lf 3309873))))) (node (node (node (node (node (lf 286739) (lf 3326269) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 139652204838996) (lf 11476967587) (lf 11476967587)) (lf 98531217785703672605851654) (lf 486445941139210276)) (node (node (lf 647215) (lf 1597575) (lf 647215) (lf 647215)) (lf 129205167022243) (lf 909391) (lf 1941613)) (node (node (lf 117110136283269) (lf 105564659515436) (lf 117110136283269) (lf 117110136283269)) (lf 132504104607889) (lf 119311441764505) (lf 62129722499121)) (node (node (lf 990878240020267148) (lf 109964048269376) (lf 990878240020267148) (lf 990878240020267148)) (lf 69823216705591) (lf 121510330736797) (lf 141304224751841))) (node (node (node (lf 2483200005) (lf 3244363) (lf 2483200005) (lf 2483200005)) (node (lf 15369347237) (lf 138555109113976) (lf 15369347237) (lf 15369347237)) (lf 468418346611146760) (lf 131407143297191)) (node (node (lf 5435957257) (lf 16643981319) (lf 5435957257) (lf 5435957257)) (lf 130303739125925) (lf 101553901350691461298487312) (lf 68726792233005)) (node (node (lf 7895918115861830975622) (lf 12483723322) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 531454995955236886) (lf 9150593986187708924056) (lf 974899)) (node (node (lf 10671579287) (lf 1695939) (lf 10671579287) (lf 10671579287)) (lf 105015911309471) (lf 105785658223678075989245982) (lf 3219847))) (node (node (node (lf 188423) (lf 3211615) (lf 188423) (lf 188423)) (lf 12282290339) (lf 12175328519692063703106) (lf 66527500738633)) (node (node (lf 1812127763) (lf 13892780056) (lf 1812127763) (lf 1812127763)) (lf 12819243183) (lf 102157552558725185994768402) (lf 139104127590573)) (node (node (lf 1269787) (lf 102266795671606) (lf 1269787) (lf 1269787)) (lf 16711590041) (lf 53332555817045) (lf 140754200363224)) (node (node (lf 53330676293661) (lf 17046683715) (lf 53330676293661) (lf 53330676293661)) (lf 581699) (lf 53332622934048) (lf 3326223))) (node (node (node (lf 7379382255801213173892) (lf 10200743943) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1908901) (lf 7315628109) (lf 15638241481)) (node (node (lf 10182981046450943836164) (lf 13087506460) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 11216124826914795126800) (lf 990910679573102740) (lf 69826438291503)) (node (node (lf 1286173) (lf 12482797626) (lf 1286173) (lf 1286173)) (lf 8389140525) (lf 105180088500219139439820828) (lf 140754468831452)) (node (node (lf 123705863938193) (lf 15436734566) (lf 123705863938193) (lf 123705863938193)) (lf 97926681079912863791333380) (lf 9445746397715736690848) (lf 3260709)))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 1335429) (lf 1335429)) (node (lf 55528357404707) (lf 139652339056726) (lf 55528357404707) (lf 55528357404707)) (lf 8486430125394151096454) (lf 1062977070777794724)) (node (node (lf 1433745) (lf 1695879) (lf 1433745) (lf 1433745)) (lf 1417261) (lf 1958095) (lf 68726792478821)) (node (node (lf 30238247673875) (lf 11543371820) (lf 30238247673875) (lf 30238247673875)) (lf 3959840803) (lf 136903762043081) (lf 508966138500743216)) (node (node (lf 4228128799) (lf 117660629778496) (lf 4228128799) (lf 4228128799)) (lf 69823216672799) (lf 8265136760400524181660) (lf 141303956250849))) (node (node (node (lf 10000343173) (lf 3178833) (lf 10000343173) (lf 10000343173)) (lf 99517413499013) (lf 119310502109321) (lf 127558852591782)) (node (node (lf 2951695242168969035784) (lf 17046683655) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 8707655931444491223180) (lf 132505178579089) (lf 139104396091627)) (node (node (lf 18143619768341) (lf 13423247432) (lf 18143619768341) (lf 18143619768341)) (lf 104465886920854) (lf 6241869851) (lf 64877763379250)) (node (node (lf 14966841503) (lf 14362894422) (lf 14966841503) (lf 14966841503)) (lf 9371810785588483047582) (lf 140202833862871) (lf 3285391))) (node (node (node (lf 1237127) (lf 3318163) (lf 1237127) (lf 1237127)) (lf 15503646887) (lf 1925325) (lf 128108608659657)) (node (node (lf 10134659219) (lf 125354526933016) (lf 10134659219) (lf 10134659219)) (lf 12819226791) (lf 46734814781461) (lf 9298240007368016167084)) (node (node (lf 10404369013426501156891) (lf 12214460470) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1116998272919437464) (lf 51133398294557) (lf 2072763)) (node (node (lf 53330676293649) (lf 117661166649416) (lf 53330676293649) (lf 53330676293649)) (lf 1630403) (lf 123710025212113) (lf 3277077))) (node (node (node (lf 112710479126669) (lf 11543085063) (lf 112710479126669) (lf 112710479126669)) (lf 1044931881714614408) (lf 14027432077) (lf 16712016073)) (node (node (lf 99516339626131) (lf 116558702215196) (lf 99516339626131) (lf 99516339626131)) (lf 12953460911) (lf 531476438915366934) (lf 140203907735787)) (node (node (lf 6241394717) (lf 13893058618) (lf 6241394717) (lf 6241394717)) (lf 1423205656265441308) (lf 139103322218715) (lf 69826908110910)) (node (node (lf 123708011454609) (lf 16644694136) (lf 123708011454609) (lf 123708011454609)) (lf 112713432342661) (lf 6778806307) (lf 3227943)))) (node (node (node (node (lf 1335443) (lf 3162439) (lf 1335443) (lf 1335443)) (node (lf 11611185315) (lf 131956697071716) (lf 11611185315) (lf 11611185315)) (lf 40136939708425) (lf 1892455)) (node (node (lf 1433759) (lf 14362402902) (lf 1433759) (lf 1433759)) (lf 7315267629) (lf 62128917192781) (lf 62129722662989)) (node (node (lf 47832447000599) (lf 123156845821996) (lf 47832447000599) (lf 47832447000599)) (lf 1499191) (lf 123709622493337) (lf 9445818464107210014928)) (node (node (lf 4228112407) (lf 131954281152576) (lf 4228112407) (lf 4228112407)) (lf 106115691405471) (lf 53332690034719) (lf 9482770506747171700960))) (node (node (node (lf 11074117765) (lf 3227987) (lf 11074117765) (lf 11074117765)) (lf 1368103) (lf 8560262142083443769480) (lf 62129454243941)) (node (node (lf 11879587985) (lf 12080840728) (lf 11879587985) (lf 11879587985)) (lf 1433647) (lf 132506252353681) (lf 139104127639725)) (node (node (lf 17593863946260) (lf 14362771542) (lf 17593863946260) (lf 17593863946260)) (lf 1581239) (lf 423388948615282714) (lf 8121147447)) (node (node (lf 53328528793629) (lf 15302418532) (lf 53328528793629) (lf 53328528793629)) (lf 4362477601) (lf 122610245099679) (lf 3178761))) (node (node (node (lf 40133852209157) (lf 3211631) (lf 40133852209157) (lf 40133852209157)) (lf 1368229) (lf 1925315) (lf 16175145191)) (node (node (lf 1220629) (lf 138548666662936) (lf 1220629) (lf 1220629)) (lf 35737416622125) (lf 46734747664404) (lf 1957999)) (node (node (lf 120407194837147) (lf 123157516910646) (lf 120407194837147) (lf 120407194837147)) (lf 104466155389082) (lf 53332555767837) (lf 1925307)) (node (node (lf 88521357631641) (lf 139651399532616) (lf 88521357631641) (lf 88521357631641)) (lf 42336097181701) (lf 141302345490593) (lf 3277079))) (node (node (node (lf 112711552966797) (lf 12214255623) (lf 112711552966797) (lf 112711552966797)) (lf 58827831877675) (lf 15906611405) (lf 7315742763)) (node (node (lf 99516339658901) (lf 126454307012636) (lf 99516339658901) (lf 99516339658901)) (lf 11879686289) (lf 122060287959238) (lf 140203773452463)) (node (node (lf 88521223397517) (lf 125356808634426) (lf 88521223397517) (lf 88521223397517)) (lf 69823350956091) (lf 139103053766813) (lf 1153061708313116862)) (node (node (lf 2885984291) (lf 17047347326) (lf 2885984291) (lf 2885984291)) (lf 125908377247941) (lf 106993846205060452603936802) (lf 3309867)))) (node (node (node (node (lf 1089541) (lf 3293511) (lf 1089541) (lf 1089541)) (node (lf 125905692565667) (lf 138553901154406) (lf 125905692565667) (lf 125905692565667)) (lf 468418346611163204) (lf 61029808136231)) (node (node (lf 1187857) (lf 15301927012) (lf 1187857) (lf 1187857)) (lf 3984712917445207425036) (lf 62127843385361) (lf 62129722466349)) (node (node (lf 118207768879251) (lf 136350985551916) (lf 118207768879251) (lf 118207768879251)) (lf 34638307581975) (lf 123709622395033) (lf 9445818464106941382832)) (node (node (lf 10805829787) (lf 13422362691) (lf 10805829787) (lf 10805829787)) (lf 140200686117047) (lf 69825364451415) (lf 9482770504547611443392))) (node (node (node (lf 13221798021) (lf 3195229) (lf 13221798021) (lf 13221798021)) (lf 10846928735012479320070) (lf 876621) (lf 62129454243913)) (node (node (lf 1543675923) (lf 10201096216) (lf 1543675923) (lf 1543675923)) (lf 4228243495) (lf 6107603027) (lf 139104396091597)) (node (node (lf 88520954929301) (lf 16107602032) (lf 88520954929301) (lf 88520954929301)) (lf 12953493657) (lf 1827035) (lf 7986798679)) (node (node (lf 18143888220177) (lf 16643981379) (lf 18143888220177) (lf 18143888220177)) (lf 17248559265) (lf 53332690051105) (lf 3211535))) (node (node (node (lf 10268778629) (lf 3342703) (lf 10268778629) (lf 10268778629)) (lf 1368201) (lf 5436448837) (lf 136905372803301)) (node (node (lf 46731190542357) (lf 100066027552796) (lf 46731190542357) (lf 46731190542357)) (lf 62126769446957) (lf 120960776315076) (lf 62129856897071)) (node (node (lf 120409073901723) (lf 136351656640566) (lf 120409073901723) (lf 120409073901723)) (lf 3959791645) (lf 68725718556749) (lf 8389492828)) (node (node (lf 123708011454623) (lf 14362992726) (lf 123708011454623) (lf 123708011454623)) (lf 55531042086981) (lf 9445746397716005191888) (lf 3326235))) (node (node (node (lf 385041) (lf 12885426183) (lf 385041) (lf 385041)) (lf 102815948431523) (lf 1695823) (lf 16040960235)) (node (node (lf 117110136316053) (lf 139648446742556) (lf 117110136316053) (lf 117110136316053)) (lf 132503030833297) (lf 122060220711062) (lf 62129856946257)) (node (node (lf 121506572181645) (lf 138550948364346) (lf 121506572181645) (lf 121506572181645)) (lf 69823350956079) (lf 139103322218701) (lf 141304358904033)) (node (node (lf 3422871587) (lf 126458065109076) (lf 3422871587) (lf 3422871587)) (lf 8412670172895966150788) (lf 486445941139456068) (lf 3326257))))))
set_option maxRecDepth 524288 in
private def p2486831 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b2c1af8922938f1d241628a07139227dc4e38ac89437100c4ebc5eb0c41271e2398a9e8cb319643a344cb80ee0aca1f7c089105e218c3de42c58e922ce45a08749139227dc5648b390996275c1f782c5143512a608f80d487df1b141158b24858b1d2459c8b450e922d4c4ce874f13020b141ad88fe858b1d3c3a4898116a626741ba84a905aa0fbc1068b39139227dc56488b10e960c5412d80ef020200741dc820b138e1b2c16244a987de08343a48b53133a27244fb8ac90e9e260425488ff06b2248c457c6cb163d12a63a48b53133a1d3c1ad8980858b0b1414543ef8e922d4c4ce874f130212a432183ee89531d245a9899d0e9e260425483ef944a22bc3a484cb13ae19b44e489f7159212ac35f8b3909921d3c3a5822315660be41a183150ec62c7c156871b07de0b340848017051912a63a48b53133a2ce44e489f715921d3c4c084a90d0e1a644918223062a0ccc4b1837506b623fc4e38b2089531d245a9899d167227244fb8ac90e9e260430085ef06b2248c365822306860c5446c80d70666258c1ba84a896a70cf459c4b5188da11ac3b34b4f897a1352265c74916721e9c3a489c913ee2b242658a1b0d8a2ce43a7898104561834309847504d60ad44574b4d84620c525a5c4750c252d26325860c89972ce43a484cb0c8e2d061a28a2889971d242658b4114512d1e24d85ca89972ce43a4874f1302132c1118923067a0d644ce4b458666258a265c3d916721d243a78981067a0ccc1a1899d12c62364184873706ea0c8c18a8749139227dc564874f1302035c59784d709b207d439484cb0d0e12a61ad88ff09522c825a1c73712c5209e413844696830d1459c4b3f897a134a59ec5450ecd2cee2f585fe96731d244a24b378b7e04da59ac3d90c8a181a599c1cd026d2cc61ec8b2f9532180a596c55716570f6426c4b29844e1832593c3d109b12c96333860c96470c0c3904b1b8d961d9a51cc6c50c190fbe1f7803508f928561fb8612938f1d3c4c089c901ae22c41898105020203dc0778a0711b200740f984a90f4f0cf44ce44a993921d2c4fb8a390ece2b243ad81b3039a06e40e48a150f121e1c5128a2916362c8c3098a1b0f4e135c1ec89d7095211f403b88af86b2248a3d3ca1502ce11744fb88b1138e22bc4fa84bd0982283c59283d907c6275c00484a90a121e9423e85e10f4e01bc2d887bf013a0adc0444b25897e1ca426c85ff0ad21a24414c8430f5f111c3d7882896470f4423a84d7030a1cb40a3835306b209c41598922963718d43218b1a96430ee41ac82d512462c7e03b82b4963b0fac28184de9637183450d4b0f8ca22c3a58cc40b0c9e18ba58bc04700920c9a563cac708e22b2229ec0d10a7a058a404c7c310b6202258ac3f10c9e1842589c22d07f21842588c5a909ed2c3e10d860c961b0bc404e40fd81fa138a585c06107e610d2584c24f0c552c1e336872090470fac26f42f3860e0bcc04e47a38f46208c22344cb8e5e132c2ff4b058bd61802581c2e3160312843874aff882219742064ac78ece1abc35f8ac695fb029405183b895f719cc33c85fe8a8306a42a085b895f312f42774af78846029c20f4af58e4e1dc2579c73d070e0c92578c3f10c152bbe36e870895db102c27f4aeb82b20352574c35915c92b9e1be83b895cb1d3c45d4ae3904a111a570c22b06292b7e205862e95bb0d644bf4adb94260d9c48b4ad98b12138256bc74f0eaa28aa163c395058d2b562cc877095a70d6c568c369124e1d3c4a14acf85d20272566c6690e8d2b2e2aa84d895931d2c563c74d08b52b1647e874911fd2b0e2aa85ca95832a3445b4abf84fe0ab255ec21d06292aee1188ab98d8e183255bc74f11ad2ad635c860c95670be4360872095630d1445b481d90b62072557c34310e92ab654e89369557102c27e4aa987e21842553c24504dd2a962f586390c050e5e00e83cd079e10d203cc2ab055a11ec03c42c7872e02720d1c2c703460272551c489091610da177c2ef0139163e3a6858e95430fc43094a9f8ece1d2c5264a9d897a135a54dc35b124d1f6643287d895331ca426b4a97952e0bd417c8996952f241c181891c952b089c333826e9527155c26c4a918686249a4d5c9ab00392a3e2588436951b0d341a189409517224c4ed809c951325a443e801c950f29fc542c34315012a0e181871895030d244944a7f917a29f619e88b694f70c0c38f47f190b61fc253cc64d0e8d29de1c3877094eb022422387bf10ca2092539c57d09c129c62bd84e094df155c0e385c694db19443154a6b834e034c0924a698b32171a533c221046a0072532c5910ed9298e2c0857108b5298607684e094bf12f42b184d494bb015409d47b78112016c3de88630f6d296e082831494b301b415a47c790421ed604487b50f8d295e2ae85c684ab082412a4a5585fa0f02529c6bd04621832528c2b50562081c1464a4f801202243d288650f7d1eae00487a98f561ea2526c5730b0a116a525c0d70629292600484470f5221844134a4780121ed43d94a4585f21c62521c08905ce29063de88630ff528fe0f381db013928f61ec84d288af115c00e4a3b822e13c251cc5770b16116a36fc23d0dbe188a08cc1190b360dec51bc4ef0e5a0c9251ac4970ab6172a519c95b0c7a2572518c3f109bd28be4ac864312b928b64be8359123d) (q (ReplayFast.packedGroup 6 0x293e0088a4e974b27bc5d48ba48fef02243e187f70fba09e40a68352978716542ce8a749783072c09e4bbf8982043c0664bbd9222247435f8ba780222e9a5ddc01910c12ee626084d4976f24cc3b386af0d7e1d345dac01b003200444414bb380360064008888692171d343b386cb0d6e262c5d4801b12152ec608080ef11512d5e4b78b56975f14cc0a685a50fbe21425d6c50f0e8d2d5e5d48b569757125c53a4ba98ece1d2c3a686cb00212e9e00c801b109d2e963b3874b0e9a1b2c5274ba3803600644604b578ece1d2c3a686cb15e7006c00c8a8895c7006c00c88629343006c4d047db8fb60532527c01b003222a24e4c3db09b11f1e24187c70811271616f870e938326ec46d835911c126f6308860d08e60fea4ddc35b06ca2412329c7850ca61d1a4dbc73d064526ce3da8850935f0f0c4058a4e93571d5c00d49a588ea139217dc47708e61392175c2eb05f626924d3c5ef0e5d2696163809d02aa0d5a4d0c01910e126161e684e4929b09f413f8845013908563d087ab0fc6209c3508214925b262c1418011131609fc141890b8032221a404c74310110076452801c9137226c4d048e7915a2612460c869118122a6454894c912721e449648879102242a441c87511cd21c644989aa90db225c441486591422192431c86d10c5218644f886090b722c442d484f90e2213a426c889109920fe2458af288b7223c22d480b911a20fa021c04310150f3e02983ce878722141e1425580a20952208c48b08211036245840c881f122c2074845911e2112204c4830811101e2418406880b120c2024409878e1022203c3c7080d10161e3840488b7221c22d401b8036116a008c01108b5006600c845a803b26f400e49a1936600724c2c9c500392306460801c929b270400e492d929a0072485c9850039239e496801c910726bc00e486593760072431c8e7003921864db801c90b7272400e484f92160072426c9a1003921164d3801c907f269400e480b9106007222ac45500390f3e1e7801c87870f0c00e444b889600721e6c3cd0039201e40588068fff202c3ff47f990161fe23fac80b0fe91fae40587ea8fbf202c3ef47d190161f423ddc80b0f75111e42784468113213c0444009909e002241dc84f1099207e427881e8f5b216c3d6481390b6204a3f3c85b0fcd131e43084c68fdf21843f747e590c21f923eac8610fa91f3643087cc9037218440d483990ca2b8a3d2c8650f4920de432883e901f2194407480190ca20023e5c8650f951ef643187bc9057218c422481790c6205a263c837098d1f1641d84c68f8320e426344479056111a044c7c501111ef63de80888f631f0404440098f6200223d6c7ad00112c2e0238b5682331d0c08c4825890e20922f8c3cb0be12b1e1e68ac68f6f01143db46df8e821b7a307c6510c1d25a64b78968960b146c5854aff8c722c12579c3cf15fd299e1848af2847f012411f424180920902121c0490485131e1e484c68dd7121c37544a5890212921f3c3c507cd1ba624386e88b4f12142d345a5890a16921f4c3c507d10f961e283e480b7011402d440980961022203c04b080d101602584048947120425144a78902129a08ec0470239046e023811a87f70f341fd4067809a019a25dc489097512e624484b8824f013c0934125809e0492095c04f0255095616582548b7312342dc43fd879a0ff237cc48f0df110461e78410881b0f3c20646fb891e1bea207c3cf081d04a602781288d0b0b34342453d8e92299a0bdc17b0a791506246854094d7013c5354ba1881618a2404c4bd022e13ba3e1c7c301110e464048390973f093416947a58f4a0022567c6870345214e1ec84228f670a0415641a38aaa1d7a05bc0b703451ea617b8ace85db0bfc176809c8bef00242fb87b31016214a1d6c14d00121ea43ed43ab875a025c1d54825888e1ba4412886510ad2e762c884f6973711dc23c82b09733143427d487d92de21f25cbc46b08ee1c725cac6bd0c292e4e2d1859f14e92e4626784d2971f2e3c04441d1811207445c7c7bd10c61f825c6c6bd0c1d0e4e1c98809901202223e1c85b0f852d0e3988b429717083415a4b89889211442c64b8792ea26042cc8972970b1b0c38e43ff879a0ffa531c373078125a64b48a6311c12e0e32a86f10e3d2e0603180ba96ff015421b44cf8e52133c3014b7d844e1842307c2270c1d299636b871e873b1b5c3b7439b8dae2992180c39d07360272177c30105dd2dee08681b096f3198c5bbc6ad0c192dd624784890e3d2dce25e84f096e3126c3874b6f8cc2182a43ec87d01392db60868b6b8b2213ea342c68505112da6116860c96cf085c13f82aa96cb09fc1054b6382b2060a2c9c4c30b2613b23d0c8630f420022408c86110212d8608b813896bf1bc4314482d905a111a5aec67f0e3d2d6e2818ad896b3140c27045f3893a10922f8c5f10be629225abc113021e293a59dc3d916752d5624d842696a70f443438612968b045c3a183249673100c3124b2185f60bac04e4a4185ca29040444ac98386172a54fc3691339299e1628a071672041447f874f13020cf41ad899c949b271c3b0874913ee1d2c4e482c5140e293456488b107ee184c272894501e6299a512c65b0e8d1efe3df8088938f1d244a289f70e9627241628a07149a2b243a78981138e139408288ff153e) (ReplayFast.packedGroup 6 0x34a6694897b1a5a34aa699c1d9013934b6668897d0c8625dc31e89791a5a18d41b483671976238448282310c1a0ccc1a18315128e22ec61d8d3304920a8c1054d299a4e25941b3890506d2238465d8d2d0c6a33444be82f906660d0c4a388bb1a5225dc31c89791a67088c698824904de0c5402a80d7027204f40868117039a25cc4ba8509155534c61118c3b062934be28184f69a5b18d4668897d12d6191c324897712f634a4695cd2712c92ca635e8b289a530d9c65d8a531209349e19e89269a4b0294053870e9a47192c5af4d21814e028c2e44c9b92de326a68fc66d0e3d347603184329a3715146854d198e82045c20184f10e5a0c9a68bc72d09e10b2e28282cb09fa33d40d684e10a7216e268ac741022e100c5b94d138f1e32aa688c1391a1f036407087a4959b151427045198a322b32686c37f070229d2685c3d109c9342637086db14e9341e24d863f15dd34161128073056a0aac341828c9a07070c52b4d018cb618c267fc403084933f631b87390dba275a50dc73b0dba286a664c69512ed19a63348cc899f70f442ff4cf98666249a67bc345197533d627e84f7035a033c0924cf38e0a1dba66dcbdb19b6182a678c49b0b9133be25e84ec99db08dc12789470e7a0df457a832299d70dfc16d83b8980b1a246024ce98e521882673c57309c12eae2508baa99cb045c5a2872d09dd338e32f860b08d23386390871705921bea66fc6691759337620084f299b700fc1fd4cd98d321c2a66bc5190cb133562cc85c4999725bc6658cd38d5e1afc3a68af2999b25bc3b385770b163332596c0df165933461a28926999f25bc3b3874d0e9615fc5794ccd8e962bca5abcccb16ae1adc65f4ccb8ece1d2c65f4cc98a3a1d1a663c7871955331636f8b0a997f25bc2b98cbe9987070c09b4ac78d722b1c3054cc192de1d343a58cc115e615fc3b34cc192de1acc3628af2997f16145794cbd970e171a55ac663156932ee1ae89268597141427b4209859608241444b0d860a2c3265cc4051036209a65bc1a1024932d626f84e1007a0ff2659c4e308e21382658c4c3098a2922143c28704152e16185830d0f490bfe17f84af170932be07f8314995b1cec2cc876c9957142c3a34ca98bfe1ca42694ca791be04044494ca582422aaa651c0ef0629328625081cb1585327e33c872e993b0e1c56a4385870a0e0c3d84c9b8d761ab45794c998dae1db264bc977163225aa64ac06d031106360c681990b8d324e18982b4934f04040778870861f0c3c4d3431186223246260872e991f08c43094c8d857a2092645c5ed0bfd3226184811318ad321e4138c858bde1eaa641c86b11ca29d2640c839187a302c53a4c7f822604da63ec0d718b931ee1848c7498f30d744944c77870e1dba63ac38706a51aa63548c73888e2152638c0a9027931be25f84d298db1b943b74c6b8376044c09d48298db61dba2b3c8290acd31a647980ef0202226a633c55f18cb1a6c3af4c63890212142e24c6187920f142694b17962e21da62fc481090e1c2262ec6870eba2c9c3094c5b97d2307453a489d93c626d444e8a7498732bf461c4c5980e6010223ec07708f9315e1c2832498132fec604869710710fbe385870f05820fbc2514c5593e6006c008801911cd314e2c8877098a31b5c5d049a193b626825d1c74d0e96231c0088ba2989f1d2c3a68bb2977731345dd4c4b8d821b2c6254c4d8d721b14625c9eb0036004400c801c9777285c4f286bf003600445dd4c49927e1ae449d4c298d8230a257cc73515f1311e48e86b9123131163a5874d1769242e48589069887240436586b71769310639b8924987f30f458587bf0b3a06ec0ce4c3d871e0e343df4c3b81de04045444c39839204f25d1c8c70e961d345d14bcf8e1e2f3c25087be986f087458f801a986b03bc08088c098670af43b74c0f981e0c244a54c318a8e171a617c047008a04ea616c481090e1c32615c46108be1362614c6c7142d309e18789a707cd309624084850b9115a63d788430ad1308e60a87bd0f8620f442585a5097a2a7426a84650ad130863d287ec829312fc0a4854f182a14da60fcc150b4930761e483c509ad306e42385a49833063c1c58136982f06e40cc8136982b12fc29584d4982712fc2a385950a6d031e29980c6871706641c543ad8f7a1efc40687a50982135426b846507cd063e0c781910ee107565c781d4818f031c1d64c11890e12143b64c0f87920f2c3974c0d8b3a0e2a5e7c70f0e16125c5e743898712302e370876e98132fec30383df1071301e36b862a980b1a5c4134c0386ee1dc2600c37717952ffe36e87390ed9042e068810a97fb1724382877297f71a242f6860097f3043409b4bf7897e151c26a4bf58e1a17043b94bf38db61a24385438b87161dc25b7c3ed16dd2fc64f787670d5e1afc3a68a4e97df1cec5054bed80aa04f24d0c01113412ece4c58bb297d712f45ee4ae380222b8a5f4c047008a04e25f3c37f07021ec25f2c4a50f4620ba5f1c6c50d662ed25f0c37715a92ed64998bb497bf254400d80110032224a5eec0df0aae13525edc64d0c192f66314862f05a21be25ebc3d90c052f565238bd38a8e154c4164bd1893a124c5e14bcf8db620e25e6c401083d2b5639d8ad497971ce436e876e97931ec440d8406978f17ac3124af380222bca5e2c6c10ecd))) (q (q (ReplayFast.packedGroup 6 0x45c4634dcf88a2114c22481a30aba372e6e589da9b9b1144229844906d2372e4998a5b15c537264f98dc51b81371e32b86d49b8b0d744b74dc38b1615dc00d4dc1931636fe19e89329b7b0d2c6dcc345125136d61a289329b630d144a149ab8a3a142c20647a985da1b0c15843298652005413f8db113562d9c05b82170f520acc0aa8db8935709fc6d88db506ad0ca63ac89aa86430ca439383209b771cec49b4db988ee061251dc4bd147536de395872306452e7667e8bff08022e72164c2c90df12fd65fa83b896cb09245b24db582aa1ea600a87a916cd28561068600843f087c3648a149b6736cc1dc4dab8d6a36aa6d9c1cd116d36c63ac8077135536be36586b7003536b610e8a5a9b571b2400d4da9927e2f2c49e4da78d2a181a6d2c3eb0b0e137a6d1c3f30206138a6d0c183030e02c403d49b7870e26da6cfc66707f52ee606c8bb89b3b16543b686ff0b890e561ca83569b3709ec155446d8e3e11b438c4c9382f2324a6ccc6471b2f0f646944d9582b606126c9c3030781364635787669b1f01cc15a4d8d8ee20b0c3b64d8b811221726c4c27d0555361e19e892496c703ac0f18b6292ab0df41bb89470e9e25843ab875917be25542a285550aba254c46f83eb09ca0414492495592aa16640e685c6991f0d144af4b1d820a13924aac37d06ee251c3a789610eae1d645ef876912aa2c746c3895907da1d7c1b386871206323c4924d8786fa0ddc4a387570eb22f7c3a789610ed2255458e81cd08ba253c43b894b07020dfc3af868f0b8e172c2ca8bc31072029c3e9813b027a02fc08e4b1d8a8a155458e895292ab283c1be89549b0b1aec3568c549aa31eec4104b8f971e074a5b2c21716c9353e2708d511a9d360e27b8cf5035a353c0068124980f08dc6034d578d861ac462a4d0982b6061a616c73d18590fbe02483ee99c71aec6714cb9878e32e259dc0d9167532063aa87510ea62bca36ac48b091e18b2367c6cf089e1b521d6cc1d075930b66088c8087df30b41f74c23890a308a682c3c51aad2f462428bd099d3121c6844bab89022eaa51bc743146d33963a18ce4972712145c949af808626ba5e1c485178532f639f8ce89973121465c4b298c962ca2658c00f1a09320e1e48cb0989b23ac6414a1b8c6e286a5dfc3611a4d1c46361871096770c345df47b38d6a1eca551c63b1675069e0d38aa28cd31e3c3344b6f8d762dba3e3c04b0f8d2ef66238bbc9577195455d4c4b8d7232f24d3c105134d30d607b8c34988f1adc62546b38d663132614cc29188d36063c58bc4974f24445d34af392de2bca527c9ef149d34d63ab8d34907f014c41f441180a61042207c053081d25f6668897c8f67087c3d94d7993ee00446bc4d7f87e2138a661c117198535f617c871a8c7f126c31f841e9af70da45154d7993ee006c00c885a9ad335a449b4ce999d213c26bbc24f1ad932e62cc8595197135d634c82d90e1535ce1f88d718cce182a6b7c10301e2220a6b6c6510c5d336e3148bd9089e19fc66d440d80a610326b5c4e501e223726b4c6dd1959359e124862a978f18ec5e34d6586d2218a6b1c3671251358609084fe9abf0d9c4804bd78c7617ac5eb4d5d893a073c2e54d5b893a17226acc159030d2ce631d85eb1671355e1ea83dd149135562a084fe9aa7100c3104d518b0e15d40084d4f89c6138423883fc9a9b0d9c427412792860d8448040d381a6049a1cdc40b17420e6c27b4d4b8e720dfc373876e9a930864114885a9a8f11cc1ff4d45870e2f2a6a1c4e109be03cc1e64d418e7a30f43df859d0ee1069e2248489091634f42184127834e049a216c62b085a18ca69fc0f90a36139a538c50114e134f601983fe9a7724a469cc36912852b8e4768ae29a6f1cc41be87708c63197420586309a6b1d3c3ac8c549a67122c24684fe969711ec5a54d2b8d621eca694c4d70e5217fa676c72b0c01152e2a585950b8d334e24d85c4990f17b46434ccf82da05c42e54ccd8a9616542e24b5796ae241215cc2bd0572188a665c789156532f6325860a992f192c5294b87856a0aac358828c961307946994abb8dda2e822c7c6ed0c5511ae668897d08d61ccc39a87370e6225e44b989471302163c4bd86f10c6a2c222c7c24f192d11ae31a8cd112fa34a44bf8d2b157625dc32186470c7225ec4b78cd312f225ac4bd896f08d61d9c3bc874d0e96260457984ab0b1e2e1c493833304ae251c315837d07392e1e67c8927128e0c541be8c3b0ede0924603471185f22c7a2c7c9c105f2249c38d86d7066634d2235c97b0b1e11ac23c858b13820be415a87111565163e4bd8b8719963334667858e970f25e44b5897b12de1e243bc8975130232f44b88d371a7223842bb8af30dda2e844b98b8719da13b4200862c9a732f744938cbf868622ea65ec78912ea1de42a28cbf0b121bb44708ba1038e32f2388c97b0ef21e242a2871112e216244e08223124d1c464c0897512f225ac4bd8d3709a60f441ef871112e62e1c2e385c509da073c2528407102e20ba388c40b174218bc388825984b210ca69bc4bd12e6102c5d0862f0dae093c69ac76f06fa251a55dcd2b1a5225fc69a897b124e33444be863d12f219244b5863504562aec3088b1513820f444b8831501ae30ec54e8249163225ca69ac9271a5b08ac55a4c9799a225f43248643192d) (ReplayFast.packedGroup 6 0x1fa60168c36802300b40084019805a00623f0c02d17511e460168b2085d700b4175401b805a006a180c02d060102de01680b685db00b417642f3805a0bca163c02d058d0276016809c806700b451f402f844a09bc019802f09cd1de626f803d09c11b563a58bd88bb7140c518448f8e961d34527448b974a12262bf856f0e96293a229c65f1a250a2e61489210d7a288a12fc7d50239081e50288fd0b0e15d462a407f8b1215cc2c28ae2805b097c03f89ef005a1ce439e89e70516254203fc25f0e6e01fa016c02d040e27ca12fc9331b7e262c199895104be25bc1ba8309064a043469989df168a231a224c0250f6d097e01684491a69026e01f83fc81332fe427c402d805a24ca048c695034500b6016825e801300243f48212805b122401686fd08a611243ad86cd07620d741b3836912de24cc48888ed0446223c04c809119460c54080894d013605e4159448986ba25bc1d8888f013202441b3836912662444476822b169a03bc080894d108a026c0bc820b04b60aaa228c40309d90a2e127865b0da908260808073030d069e3e780e680f31664537402d93d601e42478489005a069c4c587910cd61c5a0d3c07913d619ac03c89eb091e122401687170f0a27cc4db871a80f3069c4f9848f091200b44f580790e3608241458303131508264f58079005a12242478d7c834f01e401689eb0912123c38d87170f16262c3a7896f06b22dd203fc20912a101e66e0807f13e601e4244802d091e27ac3c4871d05aa114422984490e9227dc24581a6891b160c3b3448b88a2114c244848d08920ddc1dc81b306b617942c18ae288ff0d6c0d3407980fe27cc6e0820900f2081e3a489f680f327ac4a8820700f22782153c223062901e6245848d0e9e2b544b789df00f2299a103c48d091e0dcc1be89f70ef21dda0e9c3b50ee1069e3a78af280ff24cc6e089eb0bb62784199895103a60d9c48881a700fd074e246848f06e60df44fb877f0eed069e2298451089237044f789eb06d22b8c6238b4d13ca1d740d3820d0eba2d344f289eb1b9a276c32b866d054e279a03fc45308a211246e089ef0bb60ccc4a8836915c6311c5a689e50ebe074c350807e83a7176c4f08dc113de27ac103802d0912123c23f877103a511fe29886630cda088c4f289cd1b9a28f44ed407f93c20a3c4f58207005a268c23f8489091e01fc041807d0fc20ee416a871d0efe27dc3b786730f461fec17347e18372231a03fc9e113d6081c0168489091e323403f81d393ee1dfc17c871c80ff0ee44d1847f0ee21dbc33987a30f5e1f8442585a5111601fc16081d3022e0c82445c3b91346222c23f8a750392231e1a188c6991b27ac4f082070c6a00b44d1888b08fe122424782d50e3a1dfc4fb87710ede19cc15e8c8d14ea1ebc05680a5109616943368cff1399311e6e080ef02023714422821d005a27ac44780990122253417c82ac840f1cc4103877f13ed176e2ed8dc09713073c3da45db93d626dc2dd875b076200b422880990122114c22486630cda27944e6836706ba0da44888af315c6088c6e682b513b62e2403985551656176c06b815903060d0c0f84b7585f224424dbc2f905151c4e1128d8e806b089401a82b48bb7223c04c8091108a253410b82ac89d70c244db432d89d61892103c48b091a123c39887330e6e1cd44fb89e712a2277c3bb8d33065a18ca0d3c63508a2114c2248aff13ce195430389cd07a20da40b1875f12662b8c4ed85451639058e1ec860680f3043427f402d8bb627ac1038451188e355c0b186bd13ca371c4f3868715fe08340168dc113d60be424784891b9e1c7a016c1a713d6081c17c820d0556058c2288c471aae024422984490e2609bc016807912660cf44c5835d15e6026c144c1790629058e4f5828913d6081c2288c471aae069c49987130d7a0be40b1896f06ba097e19e898a82c7088c228809901220aac12f8079001a058c19e809a84bf088c4f286870916122452d807313b6351c19e809b02b22114124825f13ce10cc153caa31399026e04d809906ae1d54151c333075d0a2e1b389108513098412d8b74840f244410389f31b7e0a8a103c74f12de36fc1034209866624ca103c3591315069e228809b08a6069c623874f0515069e4f5809b08a611244f981a712220a24369820704120a8e1b3898a84130824331830316e90826343879513c2114422984490ebe0dac2aa8dca834f08244f58dc913e61a1c13f82a7054637545ba81a70f2a27840d189db1ba224ca0d3c2a316ea27cc15482a71b9209fc4c58dcd0d7a069a2edcdb513dd069e4ed89e50d0e2a8c4e681a71266276c4f9868708a2114c2248dd70bba176c6e9875f0ac62b8a6ebc9db13e61a1c0d189e09bab27cc4f586bd13ca0a9c10486871b7e373c4c54dd1862a03cc08388449b9f27ac33689cd154637344ed43bf861a043c193420993d6279c10489e5077e195c12786d48413114c35e864b04121b521dfc95113e6279c4f58dc90d0e114c22485f90da609fc15382a30552195c24784890e3e1d544fb86d5046e114422984490ebe15146e7837d13161e544f081a30aba276c57183bf030a06240ac81031089373e3af854508a2114c2248dcf13c21e544c5836912662b8c6e985dd1ba20c826e9c1850312056408088449ba304342458489091a178427c81e313be)) (q (ReplayFast.packedGroup 6 0x449440418c8e2bea000c343069a0ce46f983390002376470589251282250c1be836911ba03e4498892b10e60d9c65d8d5f1bda0ca4441801f00be089403980fd008224ec1e883f3125e191c69b85951c0e1dbc395830b061a2a4457d82150bfd382e2838df3924a382c4a04dd9869a00046f983431bb2237470cc74f153537ce00085070672383c6f983431c122502614c34311b9000603e834d00020ce45428e1f1c1e38647078dfd068630a270fc3691c3b0d0c4a14c29825a250c4a088dd10e624ac2aa8b6b19761cb418688450652134c4418de507a2017c614893a9c2323f41b388da9bfb0d0c6af49c58c8a1a6424d89c480030d340008a8493af18e44eb4b918c8e2e426bcc1f5048100061a1800096d70df40238e091af100067088001128238245b583091c352dae49b837d064a04345b58d369af31ff45e98d789bd30b9c3b74d79864635e41924de58e5a0c2c26a84d307c637a2699c74f12f92f4e2ce8d3285cf0ee42e582bd05cd29be2a987731c2e2f4c4128b891bf91ff60e783b9015a172a000c00100fb0d0c49a4001950a2a347088e19068638441be8e17008e01f4147800111ba071c2ab8a6f07721ff42e540018a2224bc49584e91c220df470b807d025a378449d83d91bca000470dc74f124d000632383d906fa385c02384eb181a34dc3b781f505822bec0008bd117a6109c57e87b49bc31b1c1138de11c2901f6708807d1c331eb46f9c343126d1eb61be8ad480fb38442888a8d0f5a13a41be812d1be60d0c70b804712562404497893b07b23794107821100fa130405f84d69be70d0c1be832515ea16543958e17008e2404497893b1522191c1ec8d8f853617fa548c92f1276191c6f947ad8f5a0d0c6c747ad89d204b454887ad1c32151470a874d06862f8a70cc37d1c2e011c630818d1c3235e4191872d06160c3426984d5005201f270cc1cf1aba0ee416e890c9af3385c70c84d51af237ea70cce17017e046c6bcc7d70f860b043b747ad845635e43d64a9194ce1d3c54847ad845608b410d8927108a220a03ec7ad0f4a1f5c08d808300fa350270bc487090a1dca70ac60d0ece198c3cf4e1387b237963238de49c230ce4707c343124936261748d889c1b16646694537898614da705c9371c13166469b449997561ba4412885f09321ed2703c32516db2db43b84e0592420d7448249f788c627da701c3f50c2938061ec841e9bff33a43b74dfd97fa0ee26fdc4bd0982046a6fccbab0b9533ce6f08bb68ca724f4329893e8cbf1e1432f47fd8b3a30cc173c0ad011233cc3fe82e6957f087455f4c738b2a2a941ef876f1796372c3718c731bef073c6fac2dd077137ce395830b061a33b43b786030ce634126a7c22f062900060238d5d00021efc1928b850e5a353a6edc7d3023501860308dda98e72bfc55283df13ef31cc355484581d237b22b9c57313ed197e32f8844971306f45c44047808e01241904df193de13926f7c03907f937965528de49bdb047c5754deb98ce33a26f4c7ad0f9e03926f0c58b188900066ae818d0f7e1ec46f087d50002046a6e9c4670c0d2e3e0558b8e815302a46e94de797a2107a3e6c4d3104e009c26087cd01c937961ec86071722180c23385470bda17bc6db88270ede0b043f782409bc71b5c11b862c9bc331843d28b8509820c9405f84d49bbf24641ec890c9bbb0df41bb89469aab355406a4ddb87ea30a61198c28886b01941f886670869376607c8ad89bab19b46ea4dd78e9e35f26eac4b5086d36d60aa8db49ba702b42e44c318b2a30c26e8c6c10569371e2cc8dc69b9f35a449f4dcd8f4a1fb411f41e186d223ba0ebc1d703c1372e3b78d4b0dc62f0a6e4c2370c49371e2aa8dc09b8b1af46e1c2ed056937063b883b50b8d36fe1e383c9135a16642764dbb995a186c3974db583ae06026d7c0a3171d36ae023804b09e5369635f8bb49b1f24046adc36511b903d607a8882838b07146ad481f903e1fca6c1c59919dd2f262418bc89abf357c4a14d7d924e35e61ac890097230f645c88b2a9a9f0f6c2694d33837a171a3e4ccbb12851e863d087c899b73634412876c8c9b193466d425384a60e941974541824203542a08d6097df15d42c38bb4806300c401f843294532fbc5144d139b76251201ec03d0c212fe6008801b17f133fe3a88753003532361e8871b0922107a62cc6b50c2503f61fc80fc988f0fe41198612948b195c5224c37923e1b0c3588a4e985303d462c4ab9844e2ae25fcc019118107860f0809c97b3004400c801b10c12ea6128862e974b196c337840e907f18cc41f862a96eb195c378862c96bf197456f4b0d8aee162c52749f78b0a27da4e9cb0d142e191c4e94b2188ca107a586c6490c862742103c4c900fe081a058c183030e068405881f09613140c6d24ac78b0a15cc6bc4a3f8022006400d886c93ef0064008801b113527ce25285c493df0fe41fb89eb88b6279e00c801b079927961fb86c90c29278606b813893bf043409d49db8caa2d7a4e6c01b109926de3e384229347013c02984fc931727ec2c188ee92df1bc431549519b0613f2499c8510b4d24462e5852b0b4d1d8e162853d0ec61384503402d805a370a194c02d06511ea601687a891db00b46a742ef805a0bba463c02d1b5d223e0168daa911700b45844845805a2b1a3fdc02d1619) (ReplayFast.packedGroup 6 0x4ec07080d9099a16f4199837112c20c24275872f040217c433c8c870bed0f8645f886711ae22d42aa835d06d2068c45d88b30d0e0ca43b8876f0ffa37c45e98c350dae38bc5a688d3119e291435083e084bf30c42e58e3f0d421a3c053882704be04ea71fc55518622e6c53a8e3d8d1e1d7a5cdc6a10ebd2e5e45b894310e624c44a081cd0aaa068c6af83670d0e172c2488c7318a224fc17c87210cda198c4978b91127520ee41d87f285cf2e6c23c8b97059a294203cc2e700f238ee1ad80b0936726cc2d2407985ce01e471ac35901631d3c4ba407985ce02c444c80790eb6245c71a895706fa1d3c4ba8c8914ce13ac3b787710582088c71c81c9025e308a71cc899062a035c09e8e3795fa308a71ac33300f1384e0778e1299bf385c66f4e1584e20d4a709c10100390b9e03c834505cd382617183b8887f30bc70b813d09b230ac1e2843e85cf0b9c03c8e078e9e37a61998ddc9bcb18843968243040934ce3a789048843108421386410811232e199895e887f106c70a88ca85cf0b9c21f88fb06b634ca537c2bd14850b9e21f80b1039a30bc1dc82e714de34b41b282df11f129be61885570aa623945fe88f889f313e42f687710c0216743238e0889f3154c5e18a6e887f02c421f879f039a30bc1dc8c311bca15142a9874f0ece1d343a584f905be0d644bd44f98d0e2ef45fe83cb1212381c27c4de5839a0ee469682df1bc30d646aac74f12f534b60e68cf397a6385c6f44bed81ae2fb4137443f80f20b9c21f8de1123d10fe1118711091d0b9e03c82e71a5a154c05881cd185e385c1dc843f1bca37dc1ac829705ae1dc42ce876f1aaa33cc5e14d558cf23554704c60509a20f8c3db813c9bcb07341dc82d51c2e30bc37e87710ede167436b82bd14862bf409e80d70dfa1d343a58315177a088c133890d174e12ac38d45bd900620143ea87ab0f5e047418585f50e5d10fe05881cd077201e41738d2d0a8e154c61786fd0002104c293843f1bee0d6414b82d70ee216f4679c3cb09f116f63b7859d1c2e29d433c8d5507b2191c2ff44f9878a18144da443f839a0ee470b8c2f0ee22b543b785910b3a16f415e8a4315fa04f409d84d1021a109c2108647080213e450442e7816233cc0e68c2f0dfa0a463fe81cd0772171c2cc85cb17a630c470b8bb918c2232c21f845f1856134c070872d0e521dbc15e82e70f6212643db82910faa1eac09d820504760472679c0b1039a30bc67981cd1c2e31cc6f0c3591a6533ce2e584911aba2f4c70b86fd17220ee416a8cdf06b21dbc36b8cf31aab1d3c4bb4cf38d72198c38d4cdf9866290a639cbd31bd12b7e1ac897c91971294418882f107231b43de407995be01e432fc37d092f0cec4924079927202c456f8079092e151c2a9893f039a24ac4398bfc892f24fc0e68c3117a6172c24b84a1125621cc6ff40798f0a197c465893b11ba01e449b8cdf165a24ba56fc93901620734618892b10e62b7c49f849717aa2ff2628c38106fa073467585c70b962ee45a3859909422f9c3ea811d027604dc01087b697fb0ee41718bfc95bf24e405881cd0dfa2b7c46e80df17eb155c549813d004a1eea56fc9390162073456f8bd5125e19b437e8941127224c449588730eb60ee45fa893b189624f456a893718a21dba625cc3115fe31cc14b85c90ee619cc4fb4adf95be2f561bb8e1a95bf24e44a081cd126224ac43983b915be2fd449d83d90c8e180c59785ef0bda038406c8bd497eb37846eb4adf85aa1bf44a089390b962e44248893b1892198c535c39d0e35232e3c28cf28163000445b834501610f866e588d0875b1afc3b340b180022fd446988b7119a23540588a6b10ce22fc46283ad0aae34b445988cf186a0f8446883330cae092445c8e091c26232c56f88c2875b035c43388bf118a1d6c3fe84d5075a1cb425e88cf0ee21dbc4658b9118e61b5c46188d10c6208dc1278323117102c600088b7016229ae1be83d3866622e2058c001119a22dc43388bf118a0f4c2a28557116634b446783e111a202c418a821904522302058c001119a22fc46283331172382470988cb1186102c6aa8a6b01610f863ad8c730ee10f4e43388bf116e38d471988cf0432088c11488b511820d9405e8333117237945b543ad81ae1dc426c83d117a6219c45f88c50bf2312c4688dcb1a960f4c61583e10b960eb40e381f3186a22ca018c0370062061c0c484b5033e07c25facbf500022ac25fac6fd0002233443388bf0f3e2b945fa85450aa6151c3b38ba31c2a1b2c6fb88b495cb0ddc5724bf590ce22fc3fe8bf517ee135426c84bd0ede2f2c70a88cb0dae23441e988c30cba2e825fac8d50ffa2f4c43388bf01ae38d44678643099e2fec26983df0ee216545e18ce917e938d645b822b1c670c5445b4e3199d21c224f9c7b5178620d44f94e2f8d3633a2716c2bf0c4538ae36b871a8f7713642e5813d014e30ac20d84a500b61eec41a4e158ede38543b84e299a4204ea713c36911e5389602a826e97eb0b6c5fa4e238d6e0a0c1564d958aee3652710c3df09b1125e2a984970b952ff61dc8dff0b3a2ff270ac59d19d1382e37182409c0f089c3638e149be716543b84dd388ca374a6f8c5951b8137b63ac87571be100060008343128937665b98819080d000600080fc9523085c124826e81fb0d0c49c40018686)))) (q (q (q (ReplayFast.packedGroup 6 0xca445f4ae786fa0d344658940935708144d58a8d86861f224d5c07906d20d9c1a188dd1202078c19480f517aa1fc62b88581083b1d5c5da4205840a0da445988b706ce22d4111832908391e3e54688d48cd30df432c865b86720ccc45b46599c1e22e2329c76f0ee21b84611453586d214d447c464d808a36ba29ac36706ba24745b5897a88a7157c5cd434d80f2196c1a685350dfa0d142298ab5127a194c4d582571ad914d61a6865b00f21da42648453068a1e1c32c893d08261932229c34d0cb619941a2893d128633dc6af822716fa2f6c23986b50cbd0d3630b865b0cca17e403c876909922b9c37e878f08a610441a2834d18922ad43f88b6919b20fec28e82650a690d3603c8ae7068a0d343344ab18d921ad45da450b86762ac21a6c6170cb6199403c84c90826103c1a6850b16220d144a183671202089c30689bd0d921ad4008434d99560d32558c37d068a249232dcab11a02196a32cc787068a24bc49e851d0cb1196e03c834d068a24f432d833b198e249449b81170e9e299c6684d0180f22ac41a68ae71a020d14334c669125d340603c8ae70cd6331c655c33b068a249468a893695cf0cec30b8345124a0df46d44ab195ce2ac403c833b068a24f4492837d069a19ac3c78cab0cd224dc206811706421dbc11b86d71a012ac6573833b068a249403c878f068a0d343358cab0cd224dc68a892e869b0d345584d2d87b2191469485ff01b203846434ae7868a24fc1a2893b128634b419d8ae69b6f17fc64585ef1b6e20e46e2c7ed048131ce36d8ce91072044c3f68c7306492b9e492837d1b8a24f432d893110e624ac34a876f0ee21b5c36d86e118ce1d7c2a68839103215dc57382e30e061c145c98937081238045d0892e9b971d6403b8bb48aef06e42bb4dc787b22cd421385ff1a52015c2f780d9001137164928dc186fa2f2a696c34d116d33ce1b48920939b006400889cc99c7270458d8ce18e961d345714b1b8afe2c6a66fc74f1bb929e636087670afe2e8a326c64d14f133662278ce280bb017405d4c7386420c2c1204c519ab201dc4ab437191fa03bc1b84b6b86522daa625c04710ed30d61e283cb0bfd301e13e803297fb09f45f8c033030919364d5864c97ab0ca40c4818300e605644414b9790a216925b5ce13062a08bc00e89b11667356403b8a8f8eb2255a4d8c5710b02255e3ab8018917f237c6518ca70629226651084898f1212245f8481d85be33623f8c6630d72182a07ac0e901e91f3610c88e68a6b19b454741518a6a13040a8411d84460864114884e80f3047403c87cd0fab38d450947cd86ce01e608e87690762132449c8001119a26c444c891704461f343ea8a1300f20ccc71d89570e9e25d453384eb19121dbc3b8810f03ea0b040048e39004e072461147d5823a1f541ae89748fab047449c891706d2389c111832918d20c523e6c37d0666255a354c345127115de0e487be883313ac603876e85670884306411d8ed20ec4000811d056622dc439892b08320734354857701b203846798009099a07e40fd872e88330acc20c8bd512850ace159811d0bef083418a42b3823a17dc15981cd185e035c2bbc6a9183a15da354c1cd052a0ee22bbc1cd18620ee409e8afd19e6154c5fe87710b3a337a159c11d041a1da41d880011c660ec43b480010bee0d1446a841911ae047415988b3117e219c10680d717ee0ccc45c85770aa61d3c45d87710b7e2ff41ac88d3116a1c445d1457789aa1cb45b542b387621da40008867038e155c1b28cf2805b05fc2bb802d118e0a04159467586b622ca1b8c37111f917de6f4841906fa1d3c21f44198bee1da41d8800108320ec43b480010bee22dc49888730aaa1d6c08e820d06ee249c1b48d5f11ba314433a893e8cef00e41fd46758eae1c4432fc759176917de2aa85f7039a30bc32f836719e5090e12183148cbf0474106836706d20df46f485fd862a0ccc48188df0652328c65345f78aaa1d6c08e87690762000445f88c507c222d43af836906ba22cc45d83291be230d45a688cf0bfa1a3c35087cd09b1107661a83148487247c12188fa823b1da41d884c900f204741a2841c8be31664404441d8cbe1072119c2331b8916f635e8720883b250c0008419916e15540e68367126221cc63943d3824213ea148c367144d097e1ae897c84870ca45d8420586ba22ea08ec00100f21e6c5cb829106fa04741b3843e823b0df41e981cd185e13e42aa81cd06fe0e041be81a3182237046e38c61177231443b5811d0aaa097a08ec1cd0b96118c2488c3117723184343837f07020df435486710cea19dc20c80a71aba04f409d80d701c204743e987d7101e343c3f8881d07ce1014269872d040a090c30b86210c6a338448e8b4d142d10665dc8c61039a0dfc1c0837d17ce1ef43df87d50fde20bc08e84a502762ccc20d841d0832343c6f284d289f30df421fc33312c10dc608088e685230dc41f081cd06ca0d9c61788fd138627c45138df7077230c416a82df05ae0a5c51182910aa610fc50c8c4b09f110fe4e181cd0456198c18a80d701de040409e88e700aa09bc3b88dcb0492287a148c1cd18620a445e985cb087e2e4406b8ae114310f861b388d686e30f840e68c2f06e215546794371839a30bc4e189f11a5a155c2a985470ede2b543b883b917fa167466f80a5027a) (ReplayFast.packedGroup 6 0x1d8449a4a71822e1f5c6f18320947b0ca44d34a2f8cda332a4e8c66715511f363e68ac092b700fc1e6448d8d8212324abc7570eb227bc26f48d58eb2006a44cca71198e2e9467a48778eae1d645fc483f81e2040c46047cd868a0d0c46a47058d7e2e8a381c5870e0315d44ab4535820e03cc460448b8c8218e44e8438b84521f32171c04b009218920cac899025f256c575819505c624ac4988873124e21dc3988079179616ec49e83890ede1dc445f835b0dae14d41c581b9025e15dc3da8a671a1e2144492824f14da24ec18784bd145d0e2e171838b032a2bac4ad88770e62249c1ad853501c21dbc36b8bcb127a21cc49583b905be1c0438287031afa2dac49d8dc7125e20fc492848b09d624dc11b8630907f093c318883e92b72bac0ca8377124d230e127832e90ef06544a08761869a1cf424b419595d637a41998c4b032a1cc41718aeb071621dc6f4853501ae0ccc4d980e1117e01e43b082db05be256c46149b3981e259a4adc0d71c2e0c540708731041a088c11589051232299c32184cf061e2c2a461c2df06660a9c48148a7828e38523b0c0d71bd20ccc1dc81b3025e1d841ac8a671206237c1118ca3157a160c449c18900e6224a3b0ce1712ce1d844a3487795d6065439882e303820d6c617896d0666377443b89468ec30c945c28c0b0aed14d61718be905c61cc445f80790b760e2c3ad8534889304dc09c8d291b2e0724224448b808e045c5a287d706420c2c5c286e11b890b265e5895a832b0e2c37e876906660d144af873d00f2230c0ca88fb114e0b7c48f848b0ec2088c18a8b5f0e961d345d882c90fd1229e171838b06660d144af873d00f228f4461819511f61d3c4be84e90b760df44f688a707121dbc3b886d715be247c5af86b70d96293c29488bf077206e44d94b5f84460c543a5874d17622d7c6b3419595d60652461c345143a2bac4614b7d84461d2c363874d0c1a2d7e13587e895d71d3c1c542438486247a51ec333068a257c171838b1416045c3a78a6712f9230e600897c8faf1cf43b7464d8066325201ec315007a26f21c5c6fd04ae1cf4398838b0c9919a634a8a3d0abe34b21c5c6fd04ae1cc439e8333191d0d1e0908aea85c719a417187310e7a0d1c1c58940868f0b8c398873d0c9a0d1c334c2e30e621cf445c833b11a9193624b894087170cd44af42e38dfa19a45be807907160b8c1a1892709d6299c3b8876f1b5208dc08685910dae2e6441f438b8cb6383c171c6fd04ae2df41a688c311aa22d4171863d0c8623445b588ce85c72df445d865b11720c2433480790b762e6c2758a670712300411b838b11a21f5c171864d0771230e1478359197e35f2433cc2911651f5e462886701121f0c3f987d7179637ec12082010e5d1936462886716be193438686d70c5618cc32e8401084a230a5cdcb7d15370d6c65f8a9a832b0d6c4be4193832a064c57a8324971f24f4318892e8bf717ec3974b7d8dfa1d3c12b4b6b8ca22ae25b4c64702c51d8e3a4876293e7318c4f94499890e12625afc481171d29e63c48a7893ef12044fb4b398796321a119c00b04652c7e39d8d829623012c5e44ae780c6375251bc73f167128ce3288b7c81eb03dc07a45738af615ca3b1c763138d0a2e2fc828a93571b046ab48538d723612329c4751bdd14d63b88c170ca5095e12b8535144627c44e188ab128613e445f833312c221dc4d580e110a6045c5a28a37170a168c3b786e10f7d214e45589c313e20d34513894309f221dc4d580e1117e01e42dd8853022604bc67587bf16161f0c5c2884b0646080469b872f145f12fc2d248539156270c4f88bcb10ee26ac0708321064a08dc1858b8510a61fb416d824093a72e141924877917e01e42dd81c101be21dc675811702261f0c42589b5983e1dc24d5c8bf00f216ec32981b918fd214e1a68a27077206e445f80790ee2283450f85bb16be27543b78649143e22ac36b86e114da1f1c6118a19026a214a43bc1c101be04da29ac2571286095c07dc34311ad03ae07d80eb11cd095e12b893f04ae14d403c45a1855a2c7c13e828308b600ca265c6510c19095e4d5825706ce132c60887710ede319c36b86db0dc222fc51780d901c2168449588731b522e4c49b8877046e093c492832106460c2c585487790e624ac3188a6d13a624bc49d83d90d2a2cd42ff85ef001116864d584cb04ae0d9c19988770456088c48c86430b4121de12b89ab0ee2319c3b786db0dc222fc6088a4b145d1686608877118ce1dbc36d86e1117e28bc07080d9179621dc0238a33136a31cc2a685a10ebe1efc3808b85077204bc1924a33808e1b8434a8c350ebe15346394877929621dc4ac86950ebe15342688c870bfd28be60b8c1518b522fe0e48e088997097c1b3834d123e25041b482438446090a12bc37704ae33e46ee425795ce0d9c1b4837d06e6095c31e86430c92132c492893d127624bc1278d7716320cbc2008937021a2dca265c333146628bc4818b65045622fa12bc9ab06ce0da41be83730ed20d341d8879900f22c4446e8901124a0ca43ab8759176a160403b83b3076a132c12b822511063564067832e89971d5c3ac8bb500ee160443a84cb127a093c197810d026e035c5ea8d890065132e2c086dd17fe1c34385859109221a1c2f28c0709952c461b3836906fa0ccc48188df0446)) (q (ReplayFast.packedGroup 6 0x1cc403c89b1051e047417c82b502fe0c52117c28f00621cc412b83f505161504152815b02aa0564117811d0e220be41568a590506116c4a642a586520a3c018873100f20824152876f0dae19dc08e8a4b0c9919de0778b328c9b218417c8195109a191c2d0c3d91b2e1d7426c42a586520dcc1be8759054a03bc1998ca68a830ca41b8848d02aa056411788e6891b061c03b8d34854b0d5c0c38183054a0a842d0447d84fa19344a6422f801601cc1178dc287eb2b4c018873100f204bc1fa87c91afa0a3c24643f58e9e00c4398807904ae357c46e83f50d621b0c32f43f5865221d417c87570eb22ed42c0847d0e2201dc01f82b1110609f40ac803307e91236246893e87eb26c46e58184851700c439884c90cee095c14587c91abe34e42a0822711ba0ca43308b9507ea0fb45478882851700c4398867704ae04bc39281c106d20d9406f813d0516248402a866304560be464b826f055a0ccc12a472580621cc412b87250cc6294c382472580621cc412b87250eca1de63318a528ecb0d9c46d866304562ddc18a80ef0202213c15986bb0eb22e9a392c0310e62095c26488fd0cc608ac18a81010e4a26f23b0c2c118451c965b78d348e0b3814380c36715b919de018873100f204bc33b870106b63552380c12f00621cc403c8677127e23e46f0822b123a0c545be8e128cef1ae43c4874f0ece33042c1835b19c515066af86630d7a089c17c82b5172a146623a86768a1f38ac3b6416d87da2fe203ec16d00fa2322247c36914090656258866d0e3505b60b688cf068624ea0b6c12f0a1e19ac247816d032a1aa41a1848d8f1223742468900832b0a3c1a18dd682db123c0ca866b025e143c1b28a9b0d521e241a189010a822c6c2a2856f176a05b449784b1145d05b6018864707b205b416a84d309b2146426746a9868624fa247c66b0a1e387c546834311ba1fc4247466f8a9a31ba335c12f0a1e234c33587890cde22cc2c187050ecd19be287812f11a619ac3a78a79137519ae10288d68cb7088c388416d877205b40b784d88a3b004c00588c0832b065466f83770a3a0cd4493874f032915065e289008a3b2b940cac50f032a0df428e89611bba0df41b488df0ae216043ab8bde8a3b0ce4287819506ee22ec46b83691166160443b450f80621cc43b483b1000201e44644195832a22dc247cd5f051e1f244a18369091d125e60888391836336a247c90111ba078c19480f517a906561be848f06ce0da432d88b91bba0654481448f86fa235c19a8960832b237c0f180f716c60ca4449403185920cec01881950b0a123a244c323064a08f411d8b0a832b0b240ca80310a1e257c3e6837d092e284428e8a0b0a06122419d4497867600c40ca82c9092d14661068e228a1f0b241998940892f144c2bd84899046123a018c2c9140604bc510833b0062257c39e848900f100c61648941092e0b24501812f14420cec0ca87cd025a1da41d8850f11f6122403c87391452287432a8ca508162aec5d48b0d176200c2287c2c914061f3406f850f142201e42ab872509a9143e1648a03059204bc51084890675125e1648a03025e288419d81950f9a04b43b483b11282122403c85210e4a1ce450e865508162aec5d4850f092e23ea287c48917ba284224bcb0d17621504018c315006222a21a6c3f10cce08ac308433b85922504164825f944e0d9c5d2825e8597187c19042c9832a19bc1a68761175a125c16485db0eca35ca164c195069a1f34096876106761da424b866b0596102c20082c9068a24f449d8cfd127d125e3b48195069a143c3b0833b0f9a04b424b82cb13460d144a1836911ba0d9c5848da3120233dc1948b5f0e020f3a24bc7790ec10d360ca834d0d5214641a287cd092e0df449c851d126d1aa619d86a9069a1de61a2894314e633da28ec59919c9146628e857b0e961d34285c77909be0fac4f545058dba2072164c7850a310656164894105920654282897d0a16247c111835b14b623ea285c50515bd06560ca82c9140601e439e88ca832b0654282897d05920d6c51688fb0487088c52d419584860b240ca8a028a0b1d3c12142c984861d84164850506760d14285874f12fa24943a3c73d16d919ae282833b11310b261a2824305921d3c4be833b126e24e464e892485930d143b0850b04861f343c38515067628943a7897d059219ac3a342c985920c245a2893685930b244ae4c0786122d1224bc345092d0d363b4834506992fe635d861497df2f2c6a58a428f3b161c27242438f3a289c12f879d1282289c1b38242974b289c121c369048523b632984e4894f1ef441784a68f5b08dc190479d9b6223b43e68761174a1994096876907620cec3d6850505961d1c1a2840f0f3a2ca46af47ad86761aa63548345124a1eb449b4bdb8d76182a5e4c75913dd2e963b08cf7068a29ce1b48a731abd2e6608b8b9894e729cc46e44198e7a10621a6c9351a260d325afcb5f09c1012e1e884de808b012c022842496db2db453348ed91da36c25cdc65309cd2e6668b8b4491db1d841ae836912fa2e6428289a3068a357c46e83290eae2fbc5af88ec97330da41a289371abe237419d892506fa29cc56a893894e70ca443a851514e52dae3bc8d4294e715f45398b5f89be1de407883cc95d7130c2774ac18a56130c276447d895a1b0c23e4761868a) (ReplayFast.packedGroup 6 0xd43a7835b137625ec3c48b1b0e961d34579403580660da41b289f101be070409e8c2f07ea04bc27c83b915fa00c4398876f02121dc2019c0310e6201e40978035006623e4470835d11fa1e246714033806a0fd4018873100f204bc019804312f60d6448e808d01ae0a9a046c12f00621cc403c83f5006a00cc021897b06ee1dc43b788a30eb616ec60b8333016e2572021c5830f121d9c6c8874d0d7e2ef41ac8af2806700d41fa8705044600cc01a870500621cc412b804305f20ec403c85bb07ea25fc1bb87710ede1b5c0468147157a05e4155827106a60c2421f408d85f222b40ab8cb1170e239c0368153013900ce0188731006a010c4bf83770ede1b5c3b888ad0e0a095c1fa80790b760ec417c808d0066055e4bf87310ed210fc199830909d6299c64483ab168a08dc08782d304e22ebc1a9408d806a1c14018873104ae0fd4111871105f2010c4bf83770ee21dbc45580790b7602346958c550ae2060c06b8c170666258405bc4eb05820822046c371030201cc65188e6808700d438280310e62095c1fa828b00f20d744bb846b011a088c17c8043002a055c0bb80b682af088c38882f91a56006c0ab8abd01ae05e415a82ab0d0e09ec6cb887d12d612dc5c04129848a082a046c031006a0d74398870504ae0fd403c8043002a087417c8d2b12d20c54046817d016f366c019408d80621cc41fa8705043a095c38882f91a56006c18a80d70a520054145835d12ee114c4b3846b00f216ec09787690762061403683331bba251c1d587710ede164460b86d70316023408681b1013a09ec12282d2811b00c43988771182e304419284490e5a1d7426a404386ba00d43828d3107e900d63a780351c2200d4018873104ae0fd414580790b7604bc021815502b202344558a19115a24843fd80b701ae05d40bc833312c20df469b8c170252027415b8c23039237d2094c731182a16ec4e188ab013e12dc05d8c2300c6062c4ea86a51b3102de1c58314811b05640aa83f5051600c4398807909920d9c04680d7020205ec0ba8161109e12c400a87fb0cda0ccc481837d1a6e1dbc2c886d70bc206546a3815e811b0d9c0ac808d109e02dc1fa408d87ea01ae10c831480870fd4018873100f216ec02188ab115a023409480d706e201ac1b98771182e34d42c08185036600cc09e82b71c6d04a60c385811a69023614583f5006a057402180310e62095c03c808d01ae0dc40be82191a6a12b4037817f06e61dbc36b8128841330e4611418b8ede1b9c16086e50642045c24b417f87ea00c439880790b7622b44558357050a02740c5843f06fa34dc3b785910362043409b832103921d82046c28b07ea02340aec75708f61b4a046c0310e6201e418a88ad04ae34d42c084ad0306076c3fd833312c2099c1be8a6a808700d41fa828b00861a1c3af85450eae1b4c23d8185011a04040c3408d80621cc403c836707ea0234077884f002a01ac0198285059e0474105404387ea010c08080b784520c52021c367006a00c4398825707ea0a2c03c8043011a035c0778161109e00543ab806b06e61dbc36b8195016e06142b88581174d02360c385710b021d5c5d3404386ce00d4018873104ae0fd414580790ed20ec4096815d01ae03bc0be817f109e005402183730ee21dbc2c886d7011a12b423a85e102c20654336815f0ff60e9c481415f8a1224540af805516c1058648c8ddf121a1364323875d1b2d057e2848433122a10045cc412986aa082c130825b0e35023603d808f011a0a8a021c757002a0474018873100f21d641ab801b050a12b4037809d0bfa0ccc1be8d370b2217840d8810d02520c94284872d008505763988769062a0474009875902ba0dcc3b786d702be01ec2c084ad030602dc133871a82bf023c04681e7060a0ebc0c18195068e15146ef8b3f1229057610c83570d0a1d5c5d3826704c612b438d406b8eae00543ac835700360a142c08bf08087377c26b403580621cc412b804300d600d2084cc1714dd01d61be80718666237a035c6b10d86082201ac04311fa00c4398825707ea1324096822305f20ad4156827d050600d40358109002605740b0809d00e22b8a035c00b00d601d404e815f15c500d617c83f504460ab4141827d056a00c4398828b11ea01e4264812d006a04240098209095a01c404e831501ae033c11783730ede1b5c0ca871b11d218d42d0422f83160be4111886b11d60a3c01887310bfa0df469b876f0b221b5c0d8871b0366195c1dc813d11ee02945f742098eb22b8a01ac2f9044600d418a410982122af44314043851e00c4398825707ea0a2c03c8329045e1a1c35886c3091a1d7c2a2804302b605540ac801117b2116c176811d05120aac13e847d129a00cc06b84b70176018c6cc884c808700c4343875f0a8a1cc46088329051e0fd403c812f041219dc152804306e61dc43b782cb030a061c0d980d7077204f460b82bd014a290a165c0310e6201e41fa86870ebe151415283730ee216443b7828f0cee0474194820907860a2c43083cf008630440368759062a17f419980d7059606ac27f8a3f153a2d1408b83e3170a04dc19082c10aed0b2e22d86d706e60f3c096809d024a0b3c27f8633147e21945cc811705951236194837118aa15c40ad848c854b1d641ab845b05522ff2117c0310e62095c1fa822f0062))) (q (q (ReplayFast.packedGroup 6 0x134442888d009e0804450826f09fe195c2c88cf11149213600a851d149604f2419c44d0d0a0054005801306fa0dd4640885a8f0b08c462c452190ea005428e800b002620cc44d442d8d0a005428e87650016004c44d874509d21484264842d01ae330c3c28862885b0054005801311361a1439b851d0e8a1d942748525085a148240fc407103e09023cec1cb1c51116e57f802b0bfd10b6342811700a2217c22d88b1195a166424686d709de10b439681b90c3e0c9a22dc0150016004c3a487550ea622b4544845b06c60fac3ce88628ecb0054005801311361a1439b8053009e2abc28e8765109a13f444b885f10c2216c3b187550ea622b4544845b0ebe0c241b08cb310ea213c4388b4d097a2cfc2fd889e90c3014c02784fd112e217c34280950126022c2cc8c9d101221f454587591966116a42fc685002a002c00987510eae22c464e8a88909b1d9400a8aaf0a3a002c009889b10ea213444b8685062e014c67a484d81ae1a1400a800b0026330c5a789a710c520ce0e6881c90572eac0e585ca904700cc40ec33d11011fde44087f1867a21d23ddc0090c011d9600a8aaf0a3a002c009889b1346225c3b280d70a8a1a1400a800b002613844388555101222b42cc82c48f0f1a5438447658a8a1a1404a809301160054005801319861d944318a8b09c21e164d388748ecb202408b8b368ec3044c0dd81368e4b08ac44f468590f20ccc43a455b80360a320dbc49b199a38342cc855b0b9207140db8ce90ed910d628d8434837306e449e46778a0e13820dcc6770d0a1d3c50f4037889a06e40ad80371b411a1619e89950d0a0d9c48d4685867a265415383690d0a23da33bc33d132a25e41ad8979067a23dc33b833d132a088c1ac891a8e0f15243af44998dd2217c2ca859d093220942ac85cb03961ed237fc76b0db6171c2e4854909311ace343875e836b044c0da8136883733a46ba43e78aae1cdc06f813d026e2a4c5fb85c70d66106c0538113004a117c1f3880d10561ef43d185a7071a31b2359c55715911a1608280f713fe00cc46846778cee0d0c4684677932a00cc52d89fe872b0e540c2466b8d5a1aec008465b8d2a19142ff464d8c0e346c3af43ff9b722662145c6671c05065e39a85ed0bd60a2a09fc03908ea0ffa08fc11f09f9046e1938323032e046a067c13f019e32da31fc3f307d6279a319c45b0036004400c83cd09bd18761c38b6c8bfb158c3af45bd80b2072c09d44f589ea10322d0c0e1139115de3ab8bc88a8320444194497865222d2246c59909e511f633588c888f7296c4594395911609f41ca446b8c8e261a213c65712dd0fd63b3874d118d0f5e0798314878f198c2de40c3826e04ec01080e7018a030c39743af8e0a266c483837186c225921a3c05707ae109a167c4650bfd0a8e2438d8b0dd5097e3aa8704848b0c241ba8b4482bf1d240af41b98aea34220cac6b50c19062e336822707e22e520bcc25f128105d64f78bda82cf093c5ba40b7878e0f144cf863f137100ce01980b7128a00cc05b816713020d740ca4167816e00cc0b388ff06d22b5a0b3c03315ae00cc05b8367124605d41948167059e0a9a0bac32902ea023442d414794a201b404e40b780660b1415187550ea61d443e48705037225fc62a818b06b623f403b88ab138627c414780b712c21cdc18482230e220c54511837103e60c8c11b820b04e20d4c0a38245036607340bc8184848b02dc45f835b07720b6c12241b98eaa1c143e487510ea60a8c1ae8c8106660d7423583ef00ee259c43d80b7128e088c388831512f6035c61d83af117e068c3af854507ea06cc0dc83b7030a0d1c4bb888f1926112613582b287eb07cc1ae846b016e22fc4b6896707de04dc1dc813d05aa0b6c3f48b0b111e008c0128b2f12ed0fbe1b4835d11c1091639b8c8901121fcc3d887bf06120c9408783230482091436c861d0e5e12fc3fb424590361cdc192810f06462d1468787ab048204f4122863d004a101454c8620868f1c3c39b8d991a5230ac1a343af98fa3322167c0b701ae31a40e682cf07710d5614a82970c010d1e1f783e309460c8c5c28830859f15542e584d90ebe04f401287070f750b2e1c5836702390a96009800b002a353445642a380660b140afc15f068a097a145cb39104e044440d840716e50a2625a8b06848b1cdc100813c845f154c71042198d662eec3578a1684131d0c5cc420180b2015c2444175936219da05bc175006602dc0cac2c5145505d601982c5016e05d44a1418b862e10fa0bac17506ea10fa0bfc11715f105ee25f84d482f3160450941758e921d544bf40b7806602dc4a280b702c31d6c0afc7550f91057606f8a5e82af2e14021872e80f3277403c40b7816e057c1ae815702c21bf405b897502ba07342aa81a30dfe172a0abc33306ba02dc4b68967128e0de40ab83b506d22384046822319460c5454480d703e604dc09e810d022e25cc2d784fb0a1225ac02c80571615058605b816106ba25ea0b0c0b706ba1d6c64083690e0a196c470415f80660d744c0415d816e25ec05b815704460ecc235870b0d2a25dc63e831482af1d6c3824153839a3092084c73519dd02de019836906ce1d5449188ff0652023442d8223194502360808d4e80f326b444a8a7480871c8c1008326806b2ce4301403380621cc403c812f0066) (ReplayFast.packedGroup 6 0x16ec29341f18b7607c22c6c5bb0b1914962dd85248bcf16ec3cf44b98b7612e22dcc5bb0b7102c62f380b08bc3178405845e58bca02c22f1c5e30161177e2ef80b08bd317a405841eb83d602c20f7c1ef0161076e0ed80b083bb077405841df83be02c22d4c5a9016115c62b880b08adf15bc058456d8ada02c20f6c1ed0161140628080b08bbb1774058450d8a1a02c2284c5090161147e28f80b08bb3176405844b7896e02c22eac5d5016112ce25980b0896312c405845d18ba202c22e7c5cf016116c62d880b08baf175c05845d38ba602c22d9c5b3016116b62d680b08b5716ac05845af8b5e02c2256c4ad016115e62bc80b08b031604058457f8afe02c23bfc77f016115f62be80b083c7078c05841e783ce02c22c1c583016117362e680b08f2b1e5405845178a2e02c22bdc57b01611e263c480b08ef71dec05847938f2602c23c1c7830161145628a80b083d307a4058477d8efa02c23c6c78d0161144e28980b0911b121424387490eda27d2445c01b00320044405450b8e961d3428548898816024a442c227037121f63a2834b10f9220660889f490fb2624018815f13e921e627687d58e521ae624184870c4115ce24985590b9510661c3841887371dac2e342f7820e353a174c2f705d20272058c0b10ae6264207ec40b19e902c605880fd119902c61cd80b1044624e2058c0b1006627ec52d89388163389c05844278492109a2a0c45f07ca1504251439b927202c43ad8adb067a2642175c3090e5d0a86207839a82ab1d4c4f7400b85d61e4415081550015047e205811e86f31ae432a40b181fa15cc4c88939119a00cc4fd8379122e088c0588dad1946023444d43798ae61f544c842db85b60de41dc4877885a05ea43ac5030c4d21b614b86068163284c05888f30ae60d6c4c84573867a24e2285c5730a1521ae216878b06061abc23a871890d313ac5338241021e3082432c125035606841e0429b85360a5438546cf822e299a2f9c0ff0ced0a1602c85f282530a140944395851e1b3a005c00b072918fe005863e83af002c0eb48638016256a0a3c00b028d21860058b6a90b7002c4c247a980161ea2427c00b1a851fee00587fa8f23002c3c843cd80160f3222ac00b08a90e5e005839688af002c22b42eb80160baa225c00b08950c06005830085db002c17642f380160bca163c00b058d0276005809c85df002c1774633867a24fa26dc24902f511fe6c38948813316740c785c6803b000419e88868003220c00583b100fe230426587690002112c1e6845508ae18cc438807d025e17e400e82190f12184c3b3874f0462160c4e0407f813201fc473409990c2220a03fc07f0e92216a03fc865110602642a2807e8133002c01988710896115422b8985134e11fc431407f801600cc4388457079e15cc03f81cd0b8e29a41b2859110da213c15380d709b60262432c88311ce2186019887106d2218c1b3811d14b518ce2dd85170ae618ca42fc66d096a3472426c42d049e024a30bc6950ebd132e39880308373132c0dc4427884e06e205bc617016d059e0b381b8883310640dc483394e206e2411c8c3037120766b381b88fef2a440dc425384a606e23f8ca6d03711d9652281b88e4b276c0dc46fb946606e236ac6d503711bde57681b88de7185c6d446f196ca06e21cdc39b037118c631881b88ddb325c0dc4685965206e232ecba10371195e55d81b88b1f163c0dc4655969206e2328ccd70371193e69181b88c972e7c0dc460f8c1e06e2317cb83037118b658781b88c572c540dc4629963206e2313caab0371093612681b88a43189c0dc4249849206e2128c2510371102e20581b88a3b1bcc0dc44bb8dee06e223ac6ed0371093e12781b8885b195c0dc44118ca206e2207c65d03710a9632781b884ab19540dc42018c2e09520bdc62d0371025631581b8812718bc0dc408b8c5206e203dc6f10371014e30b84108043185c37d40158c2e103a009c64b0371002e010800b116200c43fb400b8042005400580130fe2057c443405185ea0f02027c54d02f5008643a804f011602540498051103a1a140108897048a21f4005874f115a00540098d65002a269c15382a48043022c04a809300a22a2c01085011345014600a801300160cf44438033009f0d0c434404d88de12ea010caaf0126022c04a8685009a0c2443e80150016004c010875510b50086049808b012a1a140268875061a0c2c396842d112e1cdc00a851d0eca002c009889b009e36343b8838f06361e744d7805301c2008406e80291516218c2818a5b1112014410089b680a70254049808b0272015c012888909ae140c545404f885a225c029804f1065013643a80150016004c28e804d104621c2026c8750a42013419e87250126022c0f8842d112e1d9428180150a3a002c009889b00a6013c42684ff0b2216e43a488ad1a06218c082818909ca11d4329823100f52136029804f0a8a171c419c59109fd1c9600a804d085a225c28e80150016004c44d809300a6013c27f85910b721d244568d0314b6218a100c20d154a1c92026c0150016004c049808b067a221c0f88833009a113404a8093011600540058013023a0b2c111836506b201ec4318d9510f901463238724809b0054009800b110e1a1428e87370a420ee416a842d112e1d94281888911362134342805300a2)) (q (ReplayFast.packedGroup 6 0x35144a44143803a1b140aa8a4d0e9e25c455a833d03722804600898c82831cc43a2803308fa0cd40a180f7028237744e08771056a164438a85e70bc10076526874d0e96006400d8011003900ee3a6874b007600442c284e483632ecc00c801b002200020aac74b0e9a27bc0aa860b0c22065e1158be282ab1d2c3a689ef149a099c30986c50032006c0088001110e0cf45f141538e560c7431240878a860592016c08701ee02140778101110e0ca44b2821d03e622f406b84c9068a26640aa8687044213a419981971292264c39b81b10d2a266c01683f50e9226741c48387191213ac0a98892836303bc0808887066625241948965043a2a5c4cb8d2b0fd2324c15a82ad02fa01b413d809d0ea616dc4ce83ab036204345334221810e263c0aa868701ee021c04280ef0202221c1a289990652259406b84c9066625240cb899306121cd425e85fb09ad065e10e825d0566184c2268d9e82ab03dc04388bd010a03bc0808887068a2664194896503e6260c06b81551336065c4c983331292068c0278221133a1d4c12ec88f04ba0acc13587b284bb223c22487e8832f0d144cc825d065225940f9898310fe190c12f834513320974321899b065225940f98249032e1cdc178c3331291065e03c898310fe013c6948d9708a60f8c4c3840f1112263c0cb83110f750976194896513360d144cc821d03e6260c54b89971a561c445d9852904ba267419989490346088212ec77913260ca44b28345133207cc4c1887f084e097412fc5eb0e662bfc69483110056002212ec6350c72294c4c9422180f21cc418483870ebe157c64484eb168a225444982c1183e212442387ef1c1620e20aac0f7010e22f404280ef0202221c1a289990652259410e81f301ae00b41fa833312920c2439b8c890e92267444a8893070e13ac1608b4502a62a5c4578c4e82a71bf45e585e7048220ec60f408781ee021407b8033020203bc46083291176132423e88d90e920d7446b4085916a00cc4834079912e01e2040c40b0a1210c203cc931131201e444c89d880f321f403c8737010d01e604089e300f2097c4f44079926202044f18079010a191c4e58c6300f222344f885450aba23ac082833d09c2054c4c44085810a0f4404089e3111a27c403c8485090e120c24088ad0eda107c2e289f5139615142ae872511d610a408284e0810b02144984087929e0ccc498408192620204042c88d13e201e424284810b8a15142ae8b1d11d5020660889f50ea2055203cc07904ba27d43bf89e91262088422184410876021c0428081090e120412f889d113e1c2434387d504562a844e5425f911a27c424384810d2a190c384425d80f2231c110c88d13da1e4c3be833a80f321f412f89e3111a27c403c86350c6e191c31c89e9139612c411084750e3e0c0c17c898906ce243a110c25d0962144c110864f0e3e1fec17885ad09ea18fc21c464f84ba12c428982210a3a13d421c853f0c7d13d6289822100c610ac04e8651034a222c2bc85e884bb12c4289822115ce10c421b83eb04ba147423a809d0b5a222a12ec71f04ba05ea0b3c4b10a2616a420586570c7e10c203cc22100f222043c389e9044201e412f89e3090a120c4ee864f0a2e144c27a88c502ce272a327c22100f21ae432789ca8d731e1c4f4822100f2097c4f184b1182227d42d986b90ff618ba3c3c88d13e2097c3c389e284bf088412f89e90c6e24c443e80791196272c452888110f22772440c5af11010cee4c4833b13e9232e49887d58456121c2418481083e2d4c384425f84be21f2328c53909bd01e622184410876021c04280810e621cd403c89f484bf198c498822b16ee22341108333067a253c4c48737182227d42d5825f13de1e7a28ac22b16ed0886110851510fa194446387d4915b18e435cc5eb0d711f564fa87510ea6222a328c4ad0af2177a327c4830902304420f88ad13e9145611084850906145428085170a2627b44ee88c51396103439a864f13c6059e32884f31822045c4fa8167129d194632388788c9f1f5439a864f1101088644689f113d2088432889dd0c6e121c24087090d0e1a744878879110922b61e888ca8ca3278c44689f113d21a5462f8637913e278c32186450c6e27b432889ca913f24c4456863d113d22b649888a51396192444f48a5845618aa405c2a515e108864f4887d1262140422184410876021c042808109ee22b44528015119a22742ed83f10af215b4271888b020e03cc40582210d02184a466c88d13e21e1e24384810f0d22964f4887d115a140420589cb118e27d446583d11149232e26f85790ada1d4444548c7890a121c461c7310ed922c62058d2e915b18f4324840b139502e62f180b90bbd22962418481083d228e2bf876690f31cfc242848310f1228625887208fab190439f84850faa1cea03cc5af00f12236446874913e9223645087311119228649889ed00620d044c4489f868a27b244dc2491111226601983431189054e28d851302a6231243ec87d13d9225e19e89308e83177c2f481a503de0274179851d0e3d0f9e0e183e689131d0424440378aea00da024c0491b9905d6226817483271cf40c9473b8e7e1142246c73b0919047e288811e912b1cf463b48938e7a29da285c5130a151e7e3318b8c84af132c12b47978af6262a2ddc5bb0f2d1e6e2dd879a8a4f) (ReplayFast.packedGroup 6 0xa9449d8ad5071a0e3c1be85990e6e32b421a85450aba15242ac88dd087602a4252848d0d2a190c31b448d92560e3449f848d1049129639b859915aa0c6c2768639065a0c7c30f84f2891b0e1c49386d7063619c4371825502f60c9c08b88b71a7e1d6431f443b8b3210ec2248ce90ace20bc41086e3094a101c2e4848d022e074221ace3d0ebe0dbc34a86a113e5042656a838d071e166439b84bd0aaa0c6c58f8dbb02120dbc58842a58bf2104c0db8943099210d415286e915e21ace2a286b2886b2b542cc84e90e6e014c45084348dd306dc4a1862b054a0fc458986fb04362404441836b1ad50dbe44685c6836f2b540db889c82f708dc18f8cdd02f506de2cc81170e6e13cc2008ad506360c9c11b889f09de32b436b817b071a0e3c6d5879d011221743f985ad10022c4439484e91b7e1d6c1c3837d048207d437481b706dd1ba631a86e90ce61804208842d142d227e56a85990e6e227c450c117063613cc193861f19590c6e396831b09dd0cb6196832689db166439488a109d90cb6196872e9143186c656489f95aa22761be8a8691332a0445b4897867a0d0c45e4435926a22dc497843512750de61bc8dfd11ad223605585c4815316640544141826e050409c484b8906212a445c7951505218625683fa8f4f0c7468884408a43148438d464b8a3a192a114c22912891d8e38682970e11005e006801701e62184272851307f908a619987a7112e22341d887630eb62d043a2879b1116281c2be835d0452260244bc76306d223fa3b1c763141e0d0c46c833d133a258c56b824513011d8e515801d1116281c51588970a021d8a44bca2b112e2b5c4c0489792c622344458a07067a26741a188d9068a07342f3837506b60ee447f835905aa04142c48b5b1246139432982231ba1223619e888c911f08ac554488d933a223c44689810e9e28ac114c88b140e2a7c47f810514b60a9c1148d4902b21e4a447c99d112e223c153892306ce1d3c51548979116281c08288ff06b626046bd8757158d223e4c0888d86ba271c515488b8686236401987a69103190c34a8d2890fb19b4258843890f3191c1ec85ff1b2e181c64587290bde009c06d84d3148e153c2b0847090e3158c26c458f885a093c2c7483d89a6136425f84c101c6133c1078734907719046a9483982aa24d2416c5910922177a0f3c1e70139209e30584690e2d1f563a789708913027c244434184220f7430141e186c225c20aac155122607844b8833d131a0d9c3ea41e1867a26340aa83591225055644889a903c225c41a08687068a280c41c8a050ece1d2c3a6854502aa271c4d089fd0e62162c2bf88ef104e280434483431192070c60683891b3a37e2413c839140a0d0434387670e961d344d081e110791ade17c8b0686831adc4138a07006226341a08a02904f209c0f089710e920d7450246b783c225c435b8a05067a20b235bc74502aa1d2c3a689fd13422d4435b86350c862acc50046b78d6e271c3b3874b0e9a26842bf858b11de11e43a2815513fa15140f08971112226a41a188c91076280441ec2f905cd20ee39881c3181a0e242e5854b175618dc5fd82d517151ade41c8a050d961adc3a689a09073209c0f087ba905b0d744c641e183c2209e19e898c83c31f541118315147a0782265c4cb0ee11fa6176871c83bf077c0f7809c8fab1d3c50247c38ad6121441e47bf8cda1c623dec4b1086d1eee1ae89708f6f19b445047b5867a24d2046c329134e1d64628808d10e1091e123820a8f6315bc2bf81b08f5f15b45184167881634bc12a81668f4707bc18383c08f2736844d2818689330f94164c81108510a0614086b7055909763d5833a83ab1b5c04541418146075200eca4d003a05543a282c9045605020aac15504ba0074115892884bb00743a7822b04b901e603c849887cf01e41f3478780f230123bec07917c915a603c85688e6b01e452444a780f2129a01ac0790069122603c84888e4b01e4686471580f236da334c0790cd11c4603c8a428de701e459c46d580f22e221c8c0790721074603c81d08d8b01e452046b980f23412332c0791a81194603c8c82872701e41c9464f80f2331231bc079179d0e1603c838483ab01e40ea45fb80f230fa2dbc07917cd16b603c8c3c8acf01e453a44f580f2159a243c0791811111e03c8446890b01e43d1448380f21eba240c079107111c603c882c889301e43da444380f21f0a220c0790f7d022603c8088887701e43de442980f2209a19dc0790f61085603c8214863b01e4585425f80f21eda12ec2271af9065e25685e882ab05540cb422187da35c20cbc197003a1d343a580190036218c133860a82ab08844a08a4d003a08b410d844b0e9e249c12e8155082109763a78927032e087452687490c160f4423883ed0ece24bc3c5893f0c92126c20f84010daa1bcc6e78bff070e16446b08924844308ac00e421d8f1a228a0cbc01d0e9a065a00eca4d003a00c43a6874b02820cf44cc8bb30cca28e20a0c9290696250200ec01d0e9a2f8c3068411003a1d345f18a4d0c1a1d3c493814102ab198c379838702870cdc4924141803a24a455a8155003a29343a6874b0e9e05044d0897114021b1460081b8828304bc49f401d862a0cf4526801d0d8a183430984710ece050c2348b4b02aa1d243a7814112ca2ad40dc8333132e))))) (q (q (q (ReplayFast.packedGroup 6 0x1dac1be85c70b9214b420a872f178e07fc2f844518e66191c2f58597063e171c2e4852d082a1cbc0ff8bc6873721642db86ea86f7357424e81198a561722065c9c50e66191c47583c507aa0d9c1ec85eb05c623dc06584810906215c18c88430dd60ee42b588ec819723ac1ec80490e66191c1ea836711ee0f742f582e30d221b8c57f820f0532032c3f6884706320ee418f84410b4e046218fc19b06f6172420a85f0863306f40e7844081971b8c1e282e3106e1e942b58d5d06320ed40de86d5067621443f785a70196171218cc5c70772066c2248932819710542f88b8513a6032c64f4119893a3484057404986ce1ccc32389c50bd60b8c47583c507b20f5420186210b2628dc160839b0d222bfc10783dd11ee01242cd8119106e1e942b584c51aba327c186845082330b043f68441047e35740e7856b0772210418c88f30f55012620187330e7613cc26287a50092046418f8df708810e6e240848308e2215c42186d50dd615ac1cd8ad491ef0a5c14a8afe91e7131464f44518e66100c31082c105c617c402487f3098a02240ccc4f103321142476cd5d0e4923ae2f586471b1e180a46dc54709a5234626984c1097e1cd2161c2c31c590afe15f823e919b17ac1718bc70c420b045e186eb0546215c2cb848091971a94348864707b2318441e461d8a021872430c4bf0a9e134a0f3c1db03cd1f4e258886082371f4c08d48c7867a24ba462c2e1160122d63a5874d0c7e1392457c21b13a122b61998928914736f44cc833d12811a7e3c588388d1b1b7420288210d1a2bbc38580ad08920e3c5e5468d8d1a1a7c65c876c914327e40058952913f24940058936913b1d3c00e8976905f127c38748258bba06223dfc0590d890036006890082cb06ec1c781648f5f070c5a347058aba2b22006c00d105d02161f9810709c500de37e8a970f7d0036042882512261c140068905006e357a3c9c50109c11c1646d808519e51c0e28987ae8c131c440cec1c707722bf40568ccf0279059608981930b3a067208ec3e50052009409e40859a6600361a8870506b6236c0428589120200343a58609069a2432006c793116a0d4400687031229003648081050b122d6c48684e5023a194c22784590312061c1fe819f001a0592042c3b112261e4c042407d806601f244dc51314612266285801d11d9225e3c68766911b1c2415e86c48847191c39b800b17860e342ca876f08520b04373881b077e0c8c204830b0f561ae402b842290df38f43af86a108e1217602b8059063920fe3f7833a8c3f05c40b78136898f1ae432d411d823a34ca04dc4e505f6026c18a411d8c1224043a48923067a1e4c45a811d1206131c39b891912021c0c48a84130c3a140427588950582224c6448647121221bc483835b11b6041427283d10ca601040c4818717a2067c0f8841f013e187c3e34703823a240c08b8a670e92248a304c6090e06139446d810512011c0e3818907003a33ca304c60913dd20be19e89068c131d4c49186090aee2412304c11d12061e4c45a841306120e1c53388930c1204342c8891509fe005420884188c1304745a2890283ab1a1c30481d50e1120964128900806b036401a4825867a0d0c04246798e1619e438447d785e6298a3dec4b10a3e02c23cec30d19211e4e1a189008e070cf448046ff8eda1dbc1c785a48dd31e543db4679815a1b12338c5eb0dba33f42ff84150e1118be28084de8c331dfc31745f18c421894160823e8a6f119c2ff4037806e296a276c40f113504761998900806f041401b8757174e161c272803f0f26056408e44c7923e0d2c483803102be248a252c0cb022e131a21cc4390a06014a24bc36112f910d63368434891b23e41ad897a838b145c0e2857b10c6139a23dc3d1154910ee3fa8470886b019428f87bc83d724fc331893a83bb07ac0ee809c858b00cc26482c5003a01f2196c70316650c6e2f285e30962148a152c513096217a2061c0c311b907463ca8d928187074447e8c291166045c53388e101860df401982090fae0c84477861f06ce236c15382f701e61bc403f41d1985222cc08b8a670e9e23820e2c5170af629820dbc4b10e2d05561a4899a821322ec4598497107d002e2cc8ad506fa002c08487370eda055444b417b88f623220b5c81b085105562cc81170f3a13cc2cc831b071a0e3c58884ed0c32187c1964109821206dc56a838d071e0df439b80a90b3236ac2748dbf02d61db2084c33d15aa32b420981b706fa13a43b4874510fe260c4cd879b11c60d0c45e85250be205540e281051599030e19e88e281530cf44cd400b836e2b541c6838f070e0df41b984e90ed21d1449588731286249c4948109125e030c2dd8dcf127e192470685450aba15242ac88dd195a1bfc67481b301520f0431b800b0d3a2402061c1b7128624ac4398109125e1cdc6568ad5071e0e340b581c50aaa15642a4837d0b3205ec2e4849d0b5a159c3e58679150a22dc08b80c282f706dc4a1892b10e604244978737195a2b541c7838d02d607142ac85490b320df40bd81cb113105ee36b831b10e624ac1c6838f06fa07442b381170dc60c9c216817a838b2b541c6838f06fa166439b875f0b8e0dbc2e2867303a2124c08b8aeb0acd05ae2cc855d14ae07143af85c502d619cc24985370acd04264958873036e250c2098109126a) (q (ReplayFast.packedGroup 6 0x223e15386f10a69219e39883888a6b03fc079810700fe14d242ac83711de057c47d86350c86192447a888f11d120de0cc88e30066219a1cbc20d1b4d047e207806509da047c1cb46ab8d16068a223c6ab088e21520afc7450696238c0af803111fd0a3e319874b0e9a271c41b833d03620be414749018e3e11b404f84b88b1b14042b68cb4895f12bc2c648f3868a0a8a476c8d7006628121c2c7ab070912d625a8a64918303143e044c1803623020c6c309031a315a06dc4c101b61352309c231087a184a45cc94912a600cc45c4119823227f2475c3e301c22cba460c0190022194603f88c0823319444c9402d86c600b4471400d82320032416c82d00190b9e558800c851f0b9c006408d811a0032093c28f024d0de614783788fd31fa400646b78d6e0032140c28100192366623800c85ef0bdc00647798ef20032174c2e900192216442800c8df71bec006460f8c1e00323fbc7f700191bc6378800c8ddb1bb400647658eca0032028c05100190f1e1e3800c87eb0fd400643af851e0eba0a3c147001906560ca800c8f3f1e7c006418b83160032389c713001908ce119800c91a70a3c6be406180c20032467c28f1abd232e4f2800c91932ae400646858d0a00323d4c7a900190ca6194800c90b32d34006402f805e003242bc9ab0019212e649800c8f671ecc006421f843e0032421cb870019210652a800c906b24b400647e18fc200323c8c791001920866c0800c901f2d9c00642ed85da00323ebcabd00191b4e54a800c80db01b400642a98552003213dc27b00190a0e141800c8da30a3c36846b58d6a0032365c28f0da501ce039800c84ff09fc00642f585ea0032364ca5100190abe157800c85630ac4006407780ee0032363c6c900191b0e365800c855b0ab400642b5856a0032358c6b100191b06361800c8c671b04006443d8d8e0032112c2250019085e10b800c85f30be4006422384460032121c43d1446090c47c86330fad10f63a7843c8fff082420088328faf0da44cb46a9957e003221ec93f067a10f2246c0df169d10f64cb848d048718cc35488d3132e00cc49f8a01020a090c21e8a22854f0a9c00642438e9e265c4bd8841132e24fc35488d30066090c500443d854e0d9c006427d84fa0032155c2ab001905a608f840b00ca103c2768b05072d052e19c8948818312fc2ca843d0e621db43708c13013215ac5fb88db19a60dbc2e3833b101e1f64014816901821eac613814a8d1b1cc436e876c838b1e542c885b10fae1dc208cc0ff157a071418a40c9822e1a342e581191092211c2ac8555094a0322346c9110b911286251844910690b962f586dd0e7a33f436f81d3080a1a34410881b0ffe1e1c384870b09420b9241ec64707b220f44658c8a905f0cb445e43e1905e271c1f08a7e905f1dec3c688d907c222f2413c5a90bc52096170882e8ceb1aec41342ff85fe003223ec2550cb908c6118800c865b0cb446b8ae908fa003433a88bb06b622dc12188b28ceb2adc196c47d06ce04261ae8369001a22ec08488b3116e0ca417b832d11810f861f0800d0cea235c23e835d06d222ec08488b3116e0ca42be82f71666216a1f0c3e10ceb1d3c5d188bb0cea1b2c42046758e9e22ec420874f117611f445b8ba30cea15ec3b3810500ee209456c484186b2003241bcbc500191e163c2800c8d7b1af4006482d84fe098410547f58e1e0af438446eb8e66275a0eec4b103b91b5619c89248d5f045c6878dd88cb3006c0088019079d194601988ce8c43294c0064227844e00322f8c69d0e1516de3248b7083bb077405845a79276191c497459b8a8a1d7a072cb4f167e00a407243e98a92367438340a38ab23192012c49b0902159c40c840915ee1094052802501460fa456180aa8b2f013c4258c1e8b2714045ce456b9b1a0dbc220452d972a0032253c0e101b21bca228c0d90abe1bca1f4c69516e10e6e01988b685fb0bf400643418d5e369218fc75f0e121db42a2882c863307dc10942a38e8a0d2c49480310546251216bcd6f11b90a8e3a2815e847f0dbc6c689f2810312c412a808083330cf446e40ab878a0b241f4404980b21094055813a808317ac0de85eb0c8e180c201864715ee28dc20186470e6617ac31082c1041e012402086990bfd010620185eb0e66191c17186210bfe107c02086a50ca20664253411588061cec27984c3022a159a0e7c50109ed06f63238340819717ac323873305c60cec3f7844910a2159c3488aff041e08fc51b86230dc6169a064cc9f090101261b287330c8e23ac1e883d90092032c16b85eb05860ee40e6808307ba0f141718367037a0ce432c823d06420c8c0648b851bb506f646b88c9116e22cc2c48b1c819723ac1ea83d9078a17ac323873305c6032c3108415082e06f43f683190b9604641b3856b1086120c3488aff041e23dc14c83b9015e0c7c22041bd8e66191c47585eb0196188420a83d5078a0b8c15187ef0fea0e6c2388119037a073c19d41198232172a1cdc5eb07350a8e39986470bd60b8c47583c507aa032c31084150c460f74151872f06f612041cdc6910cfa0a4c57f437b8a6214b42e242a383fe2e1411f41d38b2a1db2065c9c50e66191c2f582e3019611141bd81bd039e0a8c2ca81d286f723ac4e2837b11ee0ee21bdc7330c8e0dec22285eb05c60e6c3f784510546) (ReplayFast.packedGroup 6 0x30da10cc5f9043105b6330816c8467169c282422d845a0a2a03ec07d00010136059804c83cf00044c641d79336062609582428303079c02041758b5608a2091c1230b6213ea0b0c6c70d6a130207ac8f3137d03963bd8228817b113c0ba405d80ba0004162894280bb0174398806182c208a202ec001006632ec1b48367008222dc19480f5017a220c03980611b6a039402e87070d0e146a072c5551c7a068c49d868b0466090a05ec8b710e601042aa88450eaa02f449b82290f9602642cc856a80c30004229893b06d2010401988b719760d9c19480f500e601846da892f046615cc12183b70d3616da02ec3690082000401988b719760d9c19480f510e6155463084710fa2091c05e888300e6039415b805d03ae0622072c7fd08922f4c0a3405d99760d9c1b4804106520004019855518c211c43e880bd110622dc07a875b056e01741408242817b22dc02080bd108a039449b405d83ae01cc6da8181013a0bb40ad84af00b90a060978146848f000401988b7065203d443983b50eb21d5c2e585c7176a066c03b8db5048e0dfc0a3424788922eac04f8243013a09f43d4424584020aba046c22704fe091a000c08d140a00040bec7490451051e3aa8228811b0004114835d0eaa25c2000c08d06ce0002046c3b100021d6c01887450ed220e43cc86fd0f3602343dd40898eb225c2000ca050faa24d4247803106b20d6c02083b1126a1d1441c8377140a1cc43b488910666088c4a98ca3003a27f400082430bce2f2c644824509d6300c1c488bf0892022442887f30b4a0904298830e80031da41a883b106660eac111803105f218cc15682b50e2634dc00085910fae0a0413d8a67109605f45bd8146811b24d412188390efe08a4046848f86860cb2046c243126a04b404680410256123a046c08d0ae216043ab84c08c8b1dfc11446278a060954458840b0c4e164408685c9027612445bf425b8962096c38d8c99045116be2d782288a370ba438941698a3605a2060c547018114462af86a70ebd07163988795096e07bc3d181c506e617943b785450dae1d7c34385108a871914004860717f61ae225ac18900810eee1b982c7077612d43b740b18a1216a40584439887210ca29fc6b511b1137609085430a7e035426e83d2843308644298a228cab283400589608afb15f41b480408aeb15d4020462f870e1d1a30cc27d03be01422b7c8ed1335144625b83070e390eb62b684e084ef037c49a427384e609dc39a412b8e9a0eb2067c1a1019e1e4c09543ad8e9208a428887890e9606c43d883ac8a231d2c288453d8bda1a443004511867a144410e8bb48a230cf41a0450585462502112c2e9044a0aaa1fac8cf12510fbe4a48953025e25721bac03113310416082804085870c242d288470fb212040a6867b18e90a3e24e842284c3140c6bf425b8962186210dc90b0afe313a0f1c1e3008107a6161819b0cf107562a2855d09ce03e607c80408333349412f413984be04e20c8c56f104d057e10d8aa6823f144408f40ff8afa0102065c1e90081030e3a7828e80eb1e540ef884080830664020407187a22f340ea404181fe23fc0af88fb07ea0984399877107ea03fc47f83750dce01d412d81b311c6195447a807102be23ec1b388fd0c72141447c8789106e1e5c47782a511d223942c881910bc6140428b88f11166030c020859f03920f54065437580ea096c0d988e30caa23d407f88ff00e2057c47d836711fa0fd431c850511f21e2441b879711de0a9447482610bd61ccc3b9883b0b2223c428085e284b7238c12d83b904c303fc47f88e306fa237c03883331ab5096e32a88f500e2057c47d88f707e901d60af88fb00e2195447a83f511ee238c07f88ff185222cc0e688dd00ea0ee207fc07111c60d9c3a488fc80e3096c47e865511ea01c434a88f90d0e237441b88ef11c60d74470822305f20c54354853480e3238c12d88fd06ba2384038875511fd01c641b88ef11ba057c47d825b11fa195447a83f50bd618e42ff83d101fe1d7c2a2862f00e223c212dc8e307ea1d6c562825b0c6623e43a78c0111c1096e3ad80ff106e2b143cb88e307ea1d3c3b388e10f12300447c40ff82be23ec47188dd106e23bc1fa873304b623f413080d701fe22cc0e6813d103a237c3b0874f11c2338429e83751a96117444a8df30dc62bf46264261854e237212dc8dd054e237419988e307de237c3ac88e307de20dc47788dd0a6a09fc189875b02be0fd43ab875515c604a410588ff0f360084130825b1b8211b447c46558caa1de421e88fd0d8e1ad457188e306ba1d64470477990aa1954471883711de0fd448188ff11ba08c429a860d105a2384600877911f120b6118882c9207215432a88e3106e23bc46e8535043e33fa42ac8dd0caa216240ec33311b91956471801d1205118656084f508c22c821fac3f511b9109e35e865487eb238c0af88fb07ea2154199842d084e237c5a188ff06fa0e7440e485590aa20dc47788e30a6a0a9a42ac85511c5240e1b388fc87eb238c1fa885586b223841b3874f11f901c6061807087eb238c0af88fb11f220dc47783430666215445988df0e6e223c470835d06ea0c241228c8911fa22fc19288f1021a21d447489030a6a1d2c10383f50e9214f42f3861c9207240c24d81cd05b62d1c3e385451a16107a481c7970f25))) (q (q (ReplayFast.packedGroup 6 0x556124828681f700c450c807d0c72191c05ac9d5016a041401884f90e620d0c21f88d7054e1c0418a82cb02b203540868325064207fc57a876f0b2222c450682c1103e082205ac35b06ca223c4bf40b1838203ea054c0a91285004609586fd002202d4359821910ae02c44cd807d06ca03fa058c0b1025602d435986fd0432091c42b86870a8a1f6407f812502560d944cd40b580221a1c2a2812b0ada15c43e580b50f2a1e6205ac6870a8a1d7c05a80110ada15c43e585390256266c0aa81ed0f79055634385450ebe02d42b8856d048e1a1c2a2812b0fb21af41b28154816b15b400886870a8a04ac05a87b10ebe049619e8942816b1d7c50240b18f061a1c2a2875f02561eec4a14013865a00060198000802304ac32280130022169c09285390ada15c40ee87a30c8a00442d38013024a14e40ee85710ada1eec2588929016a02c441c8545126e123445b412580221eec33f84771769004629d80130962191400881250e3e06ac18382f30f1216cc11441ab8d62004c09584b10c8a1bbc2d9822907520eba092c66d002502d60ef83a10ba1004609580b50026191423b86cb0cda006c00c8011079a1964258871f08620bf428f86be816b004c258864508ee1ab4330866b0cb2006c00c871f079a10c421985cd0a3e02d411487890d7d004e322847709161ab424b853b024a28fc0f08012824b006432c85af09ee13fc286822903561afc1cf812483c3122c35684770a7627340958c5503c2125c35e8645097a1cec1b383610b222ecc3ea8c9a83c3122c09586fd03c208642b68a0483c311dc24586ad0d7a07844d0836b01fd004e009847c83c3122c24b86bd0c8a14e42b6822903ce0e640f0449782561eec4a187bb09161ab435e84770f022ed2245c477092e091c23b87d10c6a122c3f4c07b08f91f463e884770ad614c44e647d18fa219143f483d910711fa63438545195220e23ecc9d51432281432383d919511f4607f856d08ee1f44358885706d22ed419e8bb28fab0e6411447d1825611dc34086ca88f316bc0e7424791e614ec23b8a4f048e04ac3ab84788eff23cc2c583748ba31e542e8877f03bd1eee19e83430f751f2e03e83650d791eee33f84770d0e151409586bf0ada1d7c2b747b1905e00cc3cc47a986c625923d1c36911d91e6e03e87998ebe266a3cbc22b0d96088a3c4c3a3074202723c1c66d09621e5453d478186d615c23bfc5a704511afe2608bb2892f15ac2988bd888fb15ac2988659011511e624b8a268683047c0be41af8a0606b20d2c4311a7a10da08fc74d035e047c1a0878b0e96069400c41af86821e2c3a581a50035047e1a0878b023e1d2c00881a589561afc23c411f86821e2c4798457079e0f34454844b0efe11f428e884d10be0c0c08f809d10ca13fc0d781a507811dfe3bf812a8e7f21d439f88b08eff28fc005884d17bd0d063c58341067a1dee5db85851889162e19e850486831d34435833d068111e62168b22868300741a040b3816612e21a0c50510e624ac49a8bb5125e24ec1a0845d88ba1e2c3b3854508f2162c5c8883d041a0bf415a4355839a0d541dc4779844e232c0ca865e841700c43a283b1025a0d3c1058777124d082e1bb820a8eef1bc4128c74f119d082e018873104a20d44199835d12861dbc1ad86d7012a099c135874b188a082c1ac827b0d8601dc3644353806600041ad810506b21f5a063c353018e1dc23bac27f041519a64c983d91b72266434a8647130621fc33785ff0e5219a454288bc8ee70dac08247698a0216bc27d475580da010237bc591021a1bda0dbc255036d1d4e28b80f90ea303fc270474981f219da3a3c6870d3a089c30647438aea1382055c0f901fe139a014c0ab0ace015c0148bc0835b21d445880fd035a339c2dc473f835a16e2393c159110d1c5611b83be89671514485406380c612cc03680ba8e2701dc15a46ff820203bc44346f98802102c51d898e8deb242c2c58c4e8173178c05c81db01391bbe3fd8d1e8dd31ac43f442a58dae01ec2f5832882eb12c4152866d0bbe06940ba87fb16ba18fa0c2cc350e2901060c28040830f061c0204183830601020edc1db0081160e2c180408b03160402045718ae201020ecc1d9008101b6036804080e701cc020410382060102080c101008107960f280408b13162402040e981d20102078c0f1008103be077804081ef03dc020406f80de010203bc0770081161e2c380408b17162c020415b82b601020bbc177008105660ac80408bcf1da42f345bb8ed216ea357c7690f351a9e3b487988b731da42dc40218ed2008231dc7690df108a63bb82288b6716cc114461d8f0608a21d4c3a904510e8e1d1822887430e8411445b58b6a08a225dc4bb04510e661cc8228873f0e7c11445ab8eea08a22d3c6f50451165e377822880f701ec11445738f0208a22b5c753045114c63a88228822b36ac08a451b8c76233228acc1d0b2d12fe04c856a895f1d0c357425b84aa096a213cc6111a10de61bc842682832fa40a044998e7a1872247c73d0dfd116e2f5845a878f0e34619431b91e60c6a1d5c04713a50ca639f883a861f19245aa4305878a12620eec51f03b90bb625f88da82a71c9c0a94193871e064a162cd3700610a2e18186e8807f198c28a403b807e00ea144c2f9078d0a06182828880871cac021424791e6) (ReplayFast.packedGroup 6 0x12c4273859702ea1c5a00bc0f708e20a441cf8943092e03fc0828793094e090c3228a0d054a0c541c5826304ce11b400b44a7820a1a643218315041a342c303449782960e7c4a18471091b12141adc35b028e25fa1cfc14b08e20d9c1b4848500c104261cf88d702960d9c0a5839f11ae0424238439f8686250c228814a852305f41cf814b0a0a0d14148439f88e2052c282839f09170da4242c105054d11c60be847088f708ec39a447188e2052a146c4b1051a1eda238c47103ce00cc19a847786ba051c45d44719c3a11461a180608897051c1d743a98d461d7a0a5c17d0296266c1b8c14706e10c6e1ec86470d4619bc5b48d99195217fc10884508437190c12140b183c602c210ac3431251052e08d80e59336039410d411b82360d8c1d4411b925200b6111802d01c7041418a40db8ac60f6406d88bd01be136206dc3ff0c8e158c1ec8b3f130621fc096814b0e6e0c6c26984d910c2036c34786a10e5a038c2678215090207d408d44338ac60ff630b80f687c3190c34a8881094e17fa1dbc07b0ec90c6e1ec8647195219bc2af831a805b079c494822300590ea60a38964805b051c18a802d12c90e7e1a2817d144d0e562b5853109810d6628983ad098218fc2bc84e686ab15ac35f42ff8dd20bfc35f43538d821afa19ac3e111ad0c860a3892682030404328431b87b2191c6cc86070bfe322c01385ef090a1f8c109431382b2220a07bc0f7127509562b98255060f11b43f442a98d0e0a2a146c6b30bbd02c607f851701f202c2112c67f0cb9024e36187128083056c3aa8041058e0aa41ab408b8816103c049808b049a19fc31d400f801e0a3411242fb8b061d9a07bc0f7067a264a16fc5e50d661c7216ac5490b2a08fa0dfc58700ee12d2001c003000e039a0c7c141031e04da0b9c4491bd62144247404f86c6013a0a8c63d0dba17c2050cbeb07cd013e2b180df0ebe1a2c34d81b5009e13546168471037e1f7c09e8151014205ca08cc737022e0c9a07bc11906ce0ec411182d501ee0c5216ac36902332864002817c81ef03dc0828118859f24bc2828641080632f408b81428597249445b811709e509ee282873106e61dc42c885e30bca140428b84b7126e22dc18082c7124a1b3c4934247926a151449f81890636250c2b180ca815714141238bcb0486250c3998873125609ec497864108062b543b787710dae1b8c37382cb127617ac15c8af707a20f6449a851701560da454042cb8cc60d2449483670f3e0be435e8c8c848f2b5409582468573168c2cf8b9308921a84167886e84f713a40298ad5086a091e5e58242847f026411f421989221704287420b8386171a0ffc011072906c62da85248357101437541459432275470e8144833b250c31e8e1d0c9227543218a19114a0cf42b74145824a15bc315822b1285025e07f8501019600ee5cd84b4800b00144a1800500fa051401d80970c6500ee095803b126e2f8470d403b825638642c487490076025e3a788d280771d3c4938c4506ee01dc2c483b10e9e0cb40e683b905aa086415882b5011e025c13d803b03e2112c02080d109690516018807d0e8a0ec449f8e190e9e249c6008145001a179c0ce8753020603c4196820b110505163a7892706b21b0c62240b1835602aa04dc37306fa208c492400d8ece1d343a5858503610016058800503fe00343a7807d0b120ec404d814512d62b5412389cf0be620ba04dc1050b12026c0cec5890ece138444c85dd0969051603e81050b120ec40ce8247105e13942708653028a12d2123c1cd025a01f4082858900621d141d883b906b20b542728653096a061c0cf81f1011e086417d863307fa179c3f042198e961b220f0cafb089211c45e88de70b961f1c30d8536833b01f4082858900621d141d889770c8e067419681cd07720b5427283d10ca612d40c3819f03e2023c0e387d704462d5c42185e6838f0a54436419d866a17cc4a3800b12e500360ff8005016208641b2800d0dfa04ac0e380310e620d6c1dc887b06662a6c4a3819d02ca0f1c388400d80621d1403e83b1001a179c1ad8b56801b090c03e800d065a07041ad8ceb12d6259c19981e1128d08663a780b083ff381c0584005866602c41238219082601f4018873103fe17ac31c82e306860cb40e682df07720d5415c80050b12041445a4005854e00c41a1832d033a0d6c0e687311be6035c09e830702ca0b2c12f8829146a00142b343078e9e251a16fc34312aa0cb20ffc219006201f44ac800b1412140c042834300fa0cb40ff889c85bb16240828b58859707341dc83650c11091e10c807d0666091a0d6c50302d206b2123c3b1048e0a1e1a1882e848f25540e6840f07720b5412380d70a6a0c4c09e82491c49091e15383650b1222d210cc50b00f907fe1ad83530b12213a0f6c1050ea103ee281862708f6138a058c07d016203ec21f837d077206cc1a188d7039a070408280ff09ca06ae32984b481f70ecc05880fb143201f41db89d500621cc44e18343087e235c1e381ab03c30a9c0eec0d70a6a04f409b81f310b906ae14a82dd052e181c3008ced07ba02d62f7831d064902c650c807d068610fc1be80b1077202d412182df054e04141ad897f1b82223a05ac2d5082606ac05a40b191ae02c40e681050a261d420d5c03111ee0a9c29a810506b625fc354875910ad)) (q (ReplayFast.packedGroup 6 0x6ac0d88035066611fa01ac01701ee0594005898f10fe260c0968731006a079c082858905ba13944c383d10ca6191c0c384b5033e06cc0f8809f0e9e25941c38893112a13ac6f982c103c100d607b80c7085a00d4106820f04220c5400b800b131e03dc0b2887f1306035c37f8bf7045e13b44c384191b321a440a74035818e005c07b800b131e21fc12e89870c8e2e441ec817b11d62cc42a3803484bb091c114c8930dee299a063c0c70bee03dc00b863902f617ac43f89830e6214f44758247070e0c442758df308f5031e07b80170c7205ec2f5816510fe260c39880d70dfe2fdc0f982290422031c123c74f12c9053e24187350fba053c59d40c786120e1c1888a6704e6031a114c0170e6203dc29e88eb0f3a1cd20d8c1b114fa05f419f81b1802e0a1c0be41ab802e05f4018833d07fd05f60d5836b02f906ae0d88505002e05f407b86a3127e06ac3af8361124e0d9c49480cb03a224fc3ca85450e620dcc13d82c70ee207142c88246836305f46b1833701ee05f43518505002e06c445b873106c2249c3af85590a92068c49a892b10e624940058165126e08a4140811b125e0c1c1078211052a0a6414982f3015e17b433e86e507060972057c1cb00b212740574383877e043c12085bd107d0bce00b873101ee336c1798734860f005c39880f70c0214f430385ef19b61ae4179c423021e16f2140c0f70d46005c3af85590a921cc41b081a30bd60e6422d85ff041e0a4c12a848309020c1439a87dd077e043c0a7823d0b7a17ea12ac6e30cf908a600b8925001624dc07b8639023608ca0d8c17d03570d246b1417d802e0014494893f12861e2c07b850502560d0431c877b126a05ec439817d041e08440d881ab028506c6108820f07b22a8c3438691167a109a0bdc5530d4a05ea0d5c0170e620014494893f128604ac3c5877b126a24ac43981ab088a16542a3823e8357005c4a1812b00161cc407b800512520d043c5877b126a17ac49588730f3a1e9439a88190dc606aa0bec303002e03dc1a0863902561e2c57f8bd70a7a1a1c352892f167a19b4390871909221b5c2e28cb90dd5046e3ac873e82031294214401782360cf400b817d01930d8c190401781ee005c08d83a902fa125c19b81b107620c8449285051882190c34a892b10e60c24644875f020208a42db849b0fea1c2406485bd0d8908a643985050c861a544928c4119121d7c0808091126a028c1848707125624bc114825508e20c9409b813b0706009c0cc42558c8617ac36f845b0bfe19e436c83048203072c2e1810084531a54321870704ca0c1c5fd81cb0fea159a0d8c93f05fa15cc282892b066e31044928147124e0c240d886870eba1a3c35083b7045224bc12a8aa5041a0ad40368789094e0f042d3847684ab0f7424483c10366172c2e3849d082a146a114c2fd0ae60a0435b878909220f040d985ca83630a8c09682fd066e051c49385051882249464483090ae621cc0d187070ebe24d42a2855904aa104c32384c1041a133c0d981d903ca0ef4179809d0bd60adc2d385ff0e5e129c11483d109aa1b0435880d7176a06c427344d5827a04dc02c8117021e110c3e044cf85fa15cc02883730f1201b43aa88a7055513063238aff0c02181c216807b0bda17bc35c871501290956282892f04aa17ac31c8aff08b617fc39783e5102a204c3f58213000e08ec08c87c082ef05dc1ab44a78e3a1c6425c82670e250bce21682f2892f046c225c349116d05f6225817c891b33b43008723162e1bca0bec17d128512261b984890f1111de0ec809c84ab01ec17e825485930b2411b8b8e88e3043408b8875126d11b6093892688a30d6435188c50e0e14f41328307014612040dd87f508810a6e351870905360c1e3af85c304c90bce03d857303b20bcc183444b867a046a1d4c11b067a05f41d0c943073f0d8419043998d462bfa105c0df0aae070c5f5820b026e1bdc4c7411b82fa046a1c5c5f715fd0c7634c8643118a1cdc4c1887f130e1be41c58139863a04e21c5c40f1aea1b5c26d86ff0629097e12f87a6827304e468787b90882016c63541398ec204e208dc44b02350d662aa83a8823705f408d42c98c860f6424d82ed061e107c02c84090f8e206c3c387f482f70f7c654411b82f6046c1648943006612340f342c9823605ec01981e706d21214148c1470f9105ee0bd8290854b088c65742919c3a235a0bdc11b002e0a44264836908a222dc111817a85231f3423b834300b9046e08d899a8203223438740ef81de040203fc0f1020601fa132c7070ebe181c30085590bda098e164811c8437056c5da401782fa005a085c755021612d2043c21b01ed005e0438125002d07be093897e81a30bd40ba4087810e005c068814704c5034630e817505ea02e60a38bbe810f021c00b839904c5021e00b8399177e16ac00b878903de0e8c17783a1073218740368087096e14c42f280110d91021e00b861d07320e8c3c483a10b5601b40f782ef01ee090c34a80b904ca17643aa84b501a2021a132c06d0bca02ec2c08265056a0aac34186cc8173166c05c426386c6349a0cbc361124d05d606583c0829715e40cb40cf8a0216bc3b480cf0bc5042630e839900a1005e0be814b092e0d9424b8471029604241cf8943052204b407b80ff020a129c1218645002e275428983590cda) (ReplayFast.packedGroup 6 0x2fc24f87ed0b5a09041954119823204d619e80cc823304e40668119099224bc09a81a50762005c02d8035018e1bf4043873101ee144c1b58361116e032c07f8927066e24942388133031e035c273818307a20fac1f9815b02b2369c5da8883041a055209ac05b006a005c06386fd010e03dc34c8873125622dc3af84510536152414a86e10c6e0cdc0b28924823303dc01a80c7002e1cc437e808700b604e409a80cd07621a641b5836110e624ac45b89350ebe15342af83e107c613440998337124a04640c7820f052a044c5f9814e826b1a6409a41398692033209ac1a31269033602d8035018e1bf404380f70d32033409a83670ebe15141b58929020a139418a83d1072d04d602d8035002e079c03e8668819b04d402d803501ee1a6409c80cd03b60d9c4c3875f0a2615141b581b683b7005c417813500b600d406380f70d32079c03e836b10fe261c3af84530a9a04cc1f084d103b60ccc0bdc82f0e6222e40c7811702f6263a0edc01700b6031c07b803511ee054209ccd6300b504d602d8035018e1bf404380f70d32068c6b181e7026a16dc1b5875f020a151427283d1038d04d602d80c701ee00d46b18699002e068c0f3836706d6261c082875f0a8a2d64199898f00162522066c05b0686358a02dc13500b60ccc00b80050272016c4cd8343066a03340f381ab929205f41234133806a005c06386fd010e04cc07b417d8d9e12644c74163806a005c06386fd010e03dc34c8670819b031c07b80350dfa021c066869900b6058c6cc820d149504e602d83430666005c41780051336031c01a86fd01ee1a640668d07010e126c38486db0fea231443f89831292002c0b287c7083e1d3c1ea89651786224a066c13500b6005c00282f1002e00144cd8987019a04e428581e6827303dc0638035002e1cc437e808702fa033419a8005130e21fc4c186990272103c37c81ab131e05fc08b88330b461dac5b9838d0e160b8458841ab802e031c398817a82fb0d0c02d40cd80b60cf4066805b002e001417840cd819a04d619e805a82671b846ba40cd802e031c005831700b6001401a86fd010e03dc4cd898310fe261c4c78343105e0b940d681e703c2082c106820f04220c7202dc017000a24a40a1805b1286005c0028929019a21cc4958133126a1d3c4938349066a1264367893682671e342098035002e031c37e80870e6203dc34c83d919521514694887901ae032c25a8183009a17942c881a90ee20bbc53140cd828600d400b86fd018e021c24d80f70d321cc438486db0fea2314683892b10e6002c1a488b702ca1f1c220833b083e10941ea83dd1786159c5c285c90b8a0dec297813502661cbc0668c848183137c2348cb480b724bc060805b02fa24d20d2c017018e03dc01a86fd010e1a6436e85eb15fe1c2c0d5870882fb142c4a1405b802e001449481430992005c0028929125e250c4958873018200d406386fd010e1cc407b869915020cd409c840f0232083c108817d126e045c2578b7316c2101c6928d5100b505f601a8017018e1bf404380f70d321424205865d02fa1b5c10e87090922069208cc873125604e40638035002e03dc49786fd010e1cc434c8ced0c0217bc0bd8937168a046408b838d103e2dca0bdc509054104e60638035002e03dc37e80870e621a6436e85eb15fe116c36f870b0e1217fc10782e108be128c327825f10620e3c1d540c18182050c0ed40c1925e005c063800b062e001401a86fd010e03dc060893510e624ac4a1893705ca06b2060c017018e00d437e808701ee1a640bd8c35118a21cc06081e1041e084454288b702ca106c09c41e1818e03dc01a86990dfa021c00b8c35018223140bd8bfb090e30b4041866483b7005c002892883631cf42d68770835717fc10882e10a81067e3b786d70cb905f632e822511120b4431d40c78efe005a01ac243018e23cc0cf801706ea00d40d58367130e0dac07b819f0d46191c0be81e7020a0c54106864c835723cc00b8375006a06c40cf80f7006621fc18d8986806b067c1b580350356079c28981ed02f906de08284e08357067c07b86a30bfa05f419981b1006600d40ed8509131e12f40db85dd002e067c3ad80f70d4613240d581f10cda21fc4c188f306ea104c398812d02fa22e40f0879b022e167c2d1855f0df213c44198407071a1dac40c8141090212bc2f682750cf907c609685450f61076e0be8035033e1d6c07b86a3036206ac0ed41e18066132400b88f306ea04b445c817f131e0204276813f0dfe12d20edc66d006623cc00b8375099212c4398812d06661e6c45c85450df20694218843708e609a438d825b0a3a16440c085e0836f06ac0d88017006a00cc25888f306ea05f40ed81b70bd217942848591131e05fc17841b7835606c4019819f0eb600d40ff85810ae206dc23a8bb283b712c40c081db0a3a1bba0d5c1b1002e03dc019887f130623cc1ba819f0e621a8c0be85eb15fe1d7c149820f042215342af82550e6a1e74178419f806a05f400b8005067a075a01ac243006a0dac0be833d002e00144cd803506be091a07dc5f701f5061e06f81c317e900d60be833d030e00d40f381ab002e05f408280f70d460ccc3af854509ca0d9c1e8847f00160c544c7820d16b211ac3034187806a0d6407b40c7867a05f201ac17d067a05f400b80051336)))) (q (q (q (ReplayFast.packedGroup 6 0x144c25880170e6200d417c812b125215f40668d3901860dcc3ab809f0802189411b832f005e04841e782170ee9030e00b8731006a1dbc3b886d70b2217840c0824b0231027e2898d2f086216a431f4003802e01d441780bf11e60dd401a82430256027c08f8003069e039c44781110909000e00b882f01ee132401a85eb0186122c001411f802e20bc01a8501023e048c07381ed111e0442091c11f085a140400b873112522494162837d0b221dbc27d86d7021a1eb404a411f8a0200544a840e7806a088c00b80e70de2045617b83d7110d030e3988987131e25242018329022e030a088c36901cf25240be8964817731e4493409f802e01d44798375017e00d412182f9025602ec04f8133006a0ccc21682f90a02093c00b8731006a24a41ae89270de215f401781231105027e00b882f0992027c1998003926e03dc31c80170e6217ac1718929125624bc6a5840306521b8c69c84610ebe1a84073876b0b3e0ae424181c915fa012457b87cf027a044400186b881cf005c07b85eb06521b8c20187310c72352c3b8873b022a0ed426284c300b22bdc241813d07ba069a04fc09f002e1cc400a850109ee16442d487710666039c00b882f006a24a469c87570d7e01dc0df880f00fd039e00b80c1924e0ddc494409f81ee18e400b87310bd60b8c00a85dd0bae13dc073811f06660dcc1d383a5126e1dbc3b8809d03021b9c371809f06d2260c15c40bb802e01d44798375017e090c060858f017604a4099c40d109904a6280814b0d7e15b441340bb848602fc03a88f3002e0dd4060824f066604ac49480bb081a21dc28e8d39030104661d2811881771404060824f006a0ccc21680170e620be40958929019a02ec3bb857d005e0f3c091c12107a6026c62940c1802e20bc01a82f90992005409480c1066603dc31c80170e6217ac171812b126e24a4495892f1a96100c19486d70dc634e4230875f0d0e1a8438e8491084a016415c81148183005c01a85010296048c27b85910b52230c35f86d70dd2173c0604129802e1cc400a803505f204ac05d80e7023e0dcc1d383a50ede027436b84b70eb20bfa08fc0e7066624dc07b85eb006a24a44978a37065208dc36b8d390302046613e82d281cf0ccc066c7c91251031629a8886817700d400b8501024613dc2c885d50b52230c36b871d0dd20d4a03ac3490b16090c3ca803505f2005c05f80750a261e0c14686d70b22230a03ac243067a22dc19b833d124a005c398892f00ea005405d8937022e100c16780c389e61dac10440bb8a02254203ac795006a0be400b842d017624dc20686cf1066249c1b980750c32192a05dc42d002e140424c80bb124e163420e40bf8486005c00281d70256049205dc7950af212b43a04037848600d401b82fd0126155404b80170e6203dc3a2807d017e02ec20983d91722149c0d1820d0d0e1a3c35082b5055a02646308b2b09a60bb459f8271018a009c4378481067a1f7c3f5880710e622dc49b8213097e2cb40f98591029a0db403984fb18f6220c09089248177005c03e8097012600dc05f80bb066e361a05dc8c70aaa005c07b8a7d0ebe061c0b2868f1772030c19e80f70aaa318400b875f0d1e114c0058731006a21cc49b82d5045202ec43740c381ee1554630801708a61cc401a85eb0c720b8c16a823f10de32e43ef87f9100e1bac312814d06da1b9c11d827918f502fe1a480378126155404b8017048603dc3a2807d006a260c5428929006e104c1ec85270666036c59f894905da263c437862f0177201c1b64037802e01f4542882f0e8a1d6c357887f1306261c1788555002e1cc407b80350ebe02ec22986870d1e072c16a8481006e16b41ce40bb8aaa00d43af85cb0d0e124435b40938486024c502869f03cd024e04b801700fa090c05d8a850126049400b873101ee191c01a863310421e2c08f8545018617ac1718c6108ba311205dc243150a024c09280170e6200d407b863310421e2c08f8545018617ac31c8873116e24bc01b86b70dae1244375862319aa172c20281cb0376206c19b833b047a2492049c035152e005c4cd8929105e088c0c38093189d025e00b807d114501be04e827d06ad016e1668020806b04d408c80cd002e016c01a80c70dfa021c07b8699017e13243af887312560cdc4928139116e055404b89370a0201ba04bc017006a03dc34c86fd018e021c02d81190e621d7c0aa813306d603341d88117031e025c05d8729098a06f430080e7041e1e8205dc017018e1cc407b80350dfa021c34c84f109de1dac3858709082a071a04bc01700b600d4063873101ee20a43b88b450a561cac185830d098d01be02d8017018e1cc407b803506d6033434c86fd010e04643af887312560cdc49280bf027222dc0aa80cb0266151420983b100de24dc08b818f01ae00ea037c05b002e031c39880f7006a0dac06686990dfa021c08c875f10e624ac0b18361124e0cdc49280bf027222dc0aa80cb0266104c1d8809701ae03c467a8103031e0f3c086824909f616442d485b111861dc417786d706e602540ba875704da099c2e98bb50252027403780ba82ab15242ac88c50936059471840bf8232033400b805b006a031c37e80870e6203dc34c875f02c621cc4958935166a3664633813307b2153419b820f04220a5432d8c8b124a1cd4387872b0902) (ReplayFast.packedGroup 6 0x2ea004c04d007603dc01a852b0ad20f7c6e98d290bfe038406c85ef10e60022026c333002e0cf401d8035000601f41a1882f01ee01340eb8453152e088c4c188b901621d7c34382ad056a09c403b80bb12ca01d42b888348177224c042853318f502c619e8003007600d400b807d068622e441780f7009a075c2298a970486088c4c185450a9a02144b280750d821ac404fc7590d7d01d635482ad0dfe09f40c08074810b1cc4042404d802e0cf401d8035000601f41a1882f10fe1cc407b8643013e19a434a8453130e1d7c2a683e100e613441b68389066601340bd409f802e00d41a1882f01ee1bf4111800300fa266c19983ef0e9e25941c384eb112a301c5e5809f046e1b5c4c78631130e292c595409f802e03dc321800300fa260c01d8731070e13ac4498c0719122f2c1c488290a5616942b488491ba61fbc6bc40858d9e32245338893112a043c161407381ee30d401a8017100620143f284830bda2fec64586db0cfa00ac18c403b80e6000c49a833d007501ce01d833d007601cc04284330486158c04f82a90ebd027e2b180f7116e24bc06f8b2a810b020401d814301ee02c4039833501be13641f186430076027c4a18b4f082606d449b8509010a15fc62240858f1a00d444b8085188602ec0c840b18102027c0398335128600ec0a180f70c86037c00b803b0a8a225c3438d2907c61e345f48413000601f401a81b500a602ec02883730162103c3ff40bb8366077c09e82b7033102c606f8017183a15842a7873106e620a424088471369027e04f8073066a037c07b84d907b224ba04fc54500e60cd406f803b01ee24bc6cc80858d0e225c4a140818312250a039c349007700ec00b800300fa085201dc017000601f44948003002e20bc03e803b03ae266c37e833307de091c00181e701be005c07b81b50c8601f44c1873107120524367838709d6224c5e585a51092211c3f78d79090d014e01a801701ee17ac36e86df0cf100ee01a8017000601f4417822303ce158c3ad80f70f620d8c343869512ca090c54b80db056a0ab40ae8987027e09f4141898f096219b404080210e3500be061892880230b1c420400380060044289803b0692014c04f80f70d2a005c01a82a512521b543af83691b82151407c81e30de200ba01dc017007601cc018c03107fd01ce01d80110a26000c0398085013f02540f680ba812b0da43d440858e8a005c37e875b0d4e03dc34a86430e62144c01a875f0a8a0c7c36b86dd081e1bc4042809f049e0252042c085109d027e494892501860df40cf4073802e00ec00880050a16266a01dc58b066e00ec04f80110006005c1d8833d116e249c439892514ce0134238403b806a0cdc00180f7013e1a541d880110a261d7c19e8545116e21cc492804d08e21bc430f80cb05ae00be25a84e7030601cc0ac83cc8023004401d834300a600bc4944053802e0014542403b8692004600184c9006a005c07b803b000a0cb434a875f06d20d742a28485124e004449786f100fe02c449280b503021e4c02940b5830612d40ac80730ca102c607b8017000a1a5401886430e6230d41b4875f06fa0b1445f876f105214ac37084f5092a0f541a3865b0e5602d201dc03b066a005c04f899b12520ccc0d5409f806a0cf404f40ab81e2040c473409f92861e342bd874d18861d9a01dc8a30076005c0018333067a20bc43f804d01cd01d625a818300e61c9a029c27d04a60e940698356809b03dc00b87310c861a5401a85eb0dba2f2c0f48bfe8077000c07b86950ebe151401a88b7125224bc4398011007614040268927066e1bc4492805301960b5c25a818300e60c4a026c937116e005c36781428077000c0088873125e24a407b86950ebe151401a804d124e0cdc378892500a6032c16b803a80a703dc34a8643002e30d43af803502de05c42b28551026e04f40da810f00b2015c2a1848d19d230b437981f70cf90136439892f125203dc00b86950ebe15141b180cb009a17842c888930285013600b873101ee0d8c43386950c861d7c2a286fd006a1244026870f096a035c60c86c500b231c2008c92f01ee005c50d8593126d000e00180110486145c032887d07e600d417c866d01ee02fc479801700ea0dd4398843508020f4410a834300a61fdc1e680ed07d60d744938757075a2ed2029c5eb0c722a941068dc904dd004600180bf005e0042025c6d5126e0df4055402f86d202c2008c00300ea0852001c0bf002e23cc03a8375006a090c17c882f0006104c25885130cda00bc00880530096027c061c82f126e24941be87fe809713240254053806a005c4c789490d9e259402986f11252088c08a4053931e252408b8513006a014c21b892900aa278415340118cda144c2588413006a0be426481670022012e025809f86d207b2025c01701ee18e42f58731124a0b141be876f0dae1b8c38d86870ebe17fc22d852b08ca0c12008c0f702ce18e42f58513006a0be44948223010a07b41b1896507ae221c35486870022012c2ff402f8486000c33685130962005c03a882f11e60dd401a82f9017e04ac18b802f01860ccc49b892b013e0d74493857d0de234e403f84e0818701d4456409f802e1cc407b85eb0c72014c21883d1154a17fc343868f0d421c6c36b876f0c461db40fa859f08760afa017c33301ee059c31c85eb0cda)) (q (ReplayFast.packedGroup 6 0xc5c025802700ea03dc34a8243005e18e42f580450d1e1a1c00b874500061abc0038731006a0cb40e682e31a961d742e385cb09222f4419986b7125d00be0038317005e012e19986d4805f001c1998003008a005c19681cd01ee1cc4617802700ea1a5412186a10d1e1a1c3a286af006a1d9403986d70ede074c392809b004704342de4007806e009c0f38035002e001c3ad8005005d001e03c80f7000e18e42f58017004e01d4001803703ce01f4011882f0686012c283875f19f60752011c00700f201f40138075002e1cc401b81e7006a1d7c242892510e60df401186e30edd01f607b8027006e079c4948105071501e600b802700f220bc03a80f70d421a3c0038003008a0d0c492887306fa132c6a58bc30eba1ff203cc0f7004e01d43478695000e18e42f5801700061cc401b81e7006a04b417180451a961214492837d004605946d987fd0e210116013803703ce00d4017c4851251001e0138017008a001c4178017004e01d4001873101ee00dc0f38343125224941be800b126e141c0b482330ebe15242ac81d5058a0f442df876f030a0af41dc4007808a009c03a8745002e000c3578731006e079c01a812d0ebe15242ac8007039a30bc242892506fa05946d9876f078e1b5c01788bf1bfd00be617812d006e079c0018035002e090c17c842d005e189c4808710800f009c43f80071291011601380750e8a005c00186af01ee1a1c34a8243008a20bc0138745002e000c3578731006a1d941a186d7125224941be876e80eb005c002899a808b1a1c01380f70d1e1a8403a80f70c8e005c0018731006a0be421687650e421b5c248876f195a230c0e980450852206c204828508461c944a440758d0e01ce00b8731006e009c0f38003006a1d9436b8cad0eda1644242802a804f009c03980f4803300641e14073866e03dc01380750c7230d401380170e621a1c4d9802700ea00d417a80f7006e26a41e28aa5041a0ab413f807280eb005c3988037135200d44d986f100e724ac02382a680af34940484027866e009c2c54047820a0b5a013c0370f6a015c00b873101ee01f40018027008e02ec039807510ce303434b86891b3a20ac2b3405780ae01d6013807d008e0ec405d8073067a005c07b864300061cc401a8c0d10ce19e436d86dd124a002c44985910b2a00ac31b87bf012101ce3a78d2680af009c00b873101ee000c023875b006e119c344874f0f8637cc00b8d27070e361a023c75b000600d404982430b122082015c937116224ba013c3370b16027409280bb1b0e005c00180f700fa1cc41d88037005617ac01380230ebe01d4350838714ce0bac6f98100804f03dc31c85eb002e1cc401a868f0dc6095457f845b0c4622540fe821306da1f9c4024023800615642a480f70bd6005c0058731006e120c21484811022206c05f80b10e5e0c2c18687ab00460f7402b80271549008e07b8639002e000c0058037080a04740a98aa5004604ea015c3b100fa011c00b800301ee1cc401a80790a8a15242ac80730056191c00386870d1e336c2df809701ae041409b8471125d025e6938757012e06fc0c1833d043502c625288c1026d001e07b802b0c8e011c00180790a9201cc2ac8017001600dc01a836d10062014400880710221f9424185ed000e02fc08e80b10c0902fe0018017039616fc0d84007802e1cc407b8037006a0f943028213000e07e43e2872e8057011c00180790a9201cc2ac875d005502c60118027804e04f2015c017000605940058731006a0db44018805100200ac40d848308120a1422185ad18d901ce00b800302ca1cc401b8309112a299c039867b193e043c63d84a50fb500ae01b80f71006201440884830bda322c300802b07c901e607b8e3d00ea01ce00b8003112a13ac44982c100f1011e00b800301ee05940058731006e00d4321869507fa0fa4051807306da0e1c1c48893179620a402381850b7e0094131409d806e1ed204bc1d903ca1e44163809d04fa05dc15840918006126c07b8425061e10241ea816a80fb0cf42254075802e000c398803501ee1d7c71e836d0d4220144008075090500de00184c9006e01f4049408182b212a203ec017099201f404088ad066e02060488017010203dc00186430dfa1d1401b84c900fa00d404b898310fe266c1f785e700161bd4596898705ca082a04bc0b1012d02ee19e887281630cf44954097812e0cf400b80810e6203dc0018c0d01222494005889509d624dc36b86dd0591025e19e8e1b006e0492048c017099201f453f8017099201f454240818992025a03ac595097d00de264800301ee024401b404d8a1203f2004c735029e064c59d4003802e000c03e88a30006002449a8003001200ee19e81e6802307141634009802e000c03e8009009a24a2004c337002e002401d80cb006a013439880f7000601f403a824308fe0bf43ca83c112560d241b988b708a61dbc3b886d70b221e0c16f892f096e0f64008866f010a249a03ac075009a112a03ac0f700121a543af855f0a9a013407b86950c86005c61a803b000601f401a892500e602141b64009809a020419b8349009a0cd400480350076250c2c180cb1286225c0208c428013005c07b8643009a00ec39880351366249c1c489430f1a0bec068868706e62f2c4148771001232a41ef83e3124a13ac023886903fa) (ReplayFast.packedGroup 6 0x236046800280e301c4001415596f2000a0a9c2610005053630980028297057c0014149844e000a0a1c43d000504fe3078002827b2214001413b8f0a000a09cc6fb000504de1738002826b22bc001413386f2000a096c675000504a63818002807f00fc0014125800a07aa091c2210005047e2088002823b1fc4001411b8372000a08cc62d000504563768002822300141f3410f8c52000a084cded00050406116800281fb15dc00140fb8512000a07bc195000503d63cf800281db062c00140e7869a000a01ec03d00050376159800281b7232400140d99ae6000a069c8530005033e3d98002818f087c00140c39ae2000a05fcaa90005007600e80028177317400140b58a5a000a059cb25000502c6369800281531ab400140a78d6a000a04fc6110005027611a800281371aec00140978d8e000a04ac3f70005024e1fc80028123182c00140878c1a000a03ec615000501e6310800280eb1af400140738cc6000a02cc22b0005015e1f6800280ab0fc4001404b8cce000a005c0071286012c19c800a80a706a42dc400b92520d9c494835d0015012e19b8007800e014c02a8343105e012c45e4055867a014e00388b706920fd4001892908221de43e440278ad614c45da4007800e250c09280268097000c208822b0c220fdc1ca4027804e266c017c3650089009e001899b12c21bb41188045144618ac0e089d505b6077442c4007800e009c017804506d604b400182310822232c0ca8354808b041401a402f800e009c01780378ee600d65708002805f000c118862b0dda090c242802b02220bdc1eb888f0de2221a015c369038615745a38986804f04b4494835d07ea002e4938003110a1d640b040078b16009c003802b067a2494005854506c6249c30f8117005e24da015c55d0017000c20887470ebd001e0138d87000e002c05c800d8c3a04b407f80cf0196361c19e861d0212014449b892706e6301a005c0b900060cf401583f10df5001e1d8800700160d8419e800301fe003439b8927082200bc2068937022e20cc1c6818f01ae37b2017c0030a02255a006c89b0005002e06580ff00160cf40018937110a1b3c1738041124d002e07f85010f2612640f682d70de2249a003c00b001a1a743af833d10e624dc003892f0c920552006c00d067a00ae001892f110a1bec324849b00e10036001880b0c56001c36386b50019009e0018243002e104405e8361067a249c011c33d0eae197a00bc685000500363cb8936800f000c39f85750bb500162fc8003818e0014001892b000a000c19e8982800b005c00383690009000e5428003115a0cdc001c037000624d401b803a800703dc00b8003004e20bc4a48165004600d4494887f0e8a088c017863900561bf402985e70d0e0032015c0f70c7217ac49480350446005c00189490016263c4cb8a97005618cc57f845b0bfe0ab41388201008a261c1ea825501ee17ac00180070386005c2a5800b0e6200dc01a842909061f94058821303f21cba022c035044603dc0018007038619b45f680fa805f005c00189490016263c4178745000e00d40d78987005e1bf43d785e7096500be0018035132e2a5c319842d056a00bc23780b2805f00d431980170e361b5c017402b802e1d6c0158673005f2254123402b8006001c0e180170a9600d422389f708ce172a013ca7d067a000c00381c3002e30bc011892502ca009c01582430dba225470d402b8f161dea013c017000624940058937000e070c2a58341035a021c121892f093628d4013870919d21b6c02b40278006005c00580f70d12024402c8c2c804702a4001801701ee001c01b855d0046079c43f882f1292070c00585cb0ebe263c23180950d1e00ac6818027051e261a011c0370f6a001c001855d01ee008c3af868f0d42361c53e802b81ee18e400b87310bd6000c17180070aba0ff40e185cb14ae152c147886f0fd610a44088003000e070c07b85eb006e00d400b8cb90efa047431280a70c0607d409e80dd0425009e001811b002d008e00380030aba005c07b8a7d0386008c2e5875f09261a3c6178d03051e361a011c0070006157400b81c31a0629a42c8833d0055001e00b80270062001c01b81e7006a12144954007804e005c00380230eb600144564023800e012c02a802700ea005c0038045065a000c0e6802f0ebe15242ac80f70c72116c2f585ff00e6104c00a8d071a961cc4171803703ce00d4242802300f2230c2e486e3093a1c9203cc413002a03dc00b80030b2216643b589370dd613fc20b89de8047005c1968003006a2b546d984cb126e16442ce84ff00461c42039c0f7002e000c01b8305023a1b8c40686eb195a205c2024055800e0154025c3170095015601780f7004e01d400b8003000e011419681cd185e1d7c2ac85490a8a0d7401b81e7006a0ccc127892700e61bc403f80b500f201f41c0837f01360ecc08681a116e216f409d82e90486159c02a842d0bda2854137407d8006005c19681cd185e01d43af85590a921cc46d984cb0ede0af42ce86d700fa24fc5818dfe80fb000c01a86fd10ee1c44200828480f3005c19680f70006073401b803504ca24bc106840f00f2026c08681a102760ba47124079802e000c56a84cb0b2200aa039c087006a1d5c07b8647002e000c01387450d5e01cc360809e808b009c456402f800e))) (q (q (ReplayFast.packedGroup 6 0x14144958873116e24d40888924802f00241b58016807b1514085400986960cf40044033800a1a7431e8056804b351400240098a0a250c19b8005004a00cc49a800910e6104c492803d048618f434e8197028e015e5e586dd02a2319c384838d071e0b84250403d851602a404d80f3176900ce07f8033026a011a004c005009621cc06583b100120cdc0318149048624945e586dd0c7a0e341c786790d0e02ca012c349067a0cdc01e8025177e07ba012c941007a00944a182f5000a15543998c610292012c4928873116e249c1848bb903461a1c156807d04020f440588b3f159610bc215893701c213f427b810d0b220c9c192836f04760e1201ec02512861d643ab8bb5159e048a012c33d004a24d201dc1490096025c02b4025867a0cdc09a8025015600cc103868101b100962828017026a00941cf403380aa1392012c89f008e054a00bc04b029202fa002c017068a001200bc2a30009003e2b1800781761d7a002c00706660012003c0050672001c0078337000b0074002801702f2266200bc33d0a0a001600e8004801703bc37f4005800a0d0c005800500660cf4012811f00b2027c2398017007614c4368403b804a047c02c809f08e603dc1aa4033800a00ec0038a0500b20cf44cd80330266095a01dc005007a001c01286870bfa00ea01ec0050016001c19e803d068622e201ec00703ce009402c811f013e11cc343803d022a0d0c07b8257105e1afc3d889830a52157c034c0850eb2259201ec059023e001c01e800703ce016408f873108260d9c1a18315130621fc41786ff013213b44c74017885a005a026c07501690016026894301920012028c36912510136002894306d6047c0038369125224d42b1800b00861d7c3438102808721cc49589250692002445b804f048501062b88581176900263ca84b105fa01d4390400580120014040401780f61914096847c801f079c1cd8928800b0d2400480050742002c0a3861d00d6060400382f50292014408183a30f12025c053806d0556003c2ad85710215002600483f5000e079c00b825712510026004811f124a106449340098692002c002804106a2032c08f8007188224d4492892b10e6250c49788b7009a090c324869d0ebe151400484e910121ffc29185910ed6178424887628013192434e88250ebe153428880cb0762002402180690106044c0c7406999d205cc1c6876e8087151406b80e109a2133404584b50e5e080c2fa804300d207ec240811302620a7c40c8107015a1082004c72d0616022c26b83db00122e14044408b81c2343c0048089908e1b6c247404d823e07441b982c70ffe071449b40418082040a002c04d000a02061488928800b002c026806b0302104c0028147177e018e30e82f501a2018c3c4404d8016013400381e7023e24a41fa8033065a095c0a4807500ca12c421a82f90a4209ba026c00b009a0204492404d809a2492040c9270762047c620834910e624ac0038935082622dc04c8229126d0136026800b18820204065811f0112022c49b8c41023e21cc49583b10826112c04cc4bd022e05fc3ff8b730b460e342038141103203840ab84ae811307443ca83ba809b002c209808901020014005828b04861a7406583490ebe151408081190186220c1e881590306035c0268aac811304f4020c1370ae20102005c0890016001c19e878f00022662044c505001700740058089023e01641a1800703ce15bc567808681130cf4005c01d0015015e02b807c8017002c044808081231a740d1406b897601aa044c3a112862b3c09e400b803a002a040c0071269002e003800b03ce026407e808912c219544cd8257085a01e406980dd0122021c1d7836501d6020443140898132001c04481e681fb002c04c800703ce02242b74099800e006602e892880170064005800711421954044c5550ebe1a1c012400b8032026404489610016034e21680d308321d644bf400b8486022c0ce89d509360164005408981321a1c00c8007034620e42dd842d00f2026c05483610112268204cc019004b016408d4019913e0064343800700dd00661a48025003203f44a183510e62001c1b589350aaa14440d18c6101320a5c349869d053a22dc4928873048610b4082892f015e16841818071820e16540388c30820f12042b3814f0b5a0c2c11c8322820b10b4205810f0cae2ed402b84ab04b2058200cc0fd000e04f43438097014e00640d189a0804b249449380250b2a224a081c00702920bd406a813e804b249c4a18007126a1554439892b124a13a439884eb00de1064114818d112a18d4216892f058219cc49f80a3004903f600380fd0d0e01be49a81a3128501060ad804103ca0764163806e81fb04f4079c75908d902d605a80d58a320ad2035c24d0239006604b80a718a9001e479801d0032001c199892a80a701ac0908d6100a60352078c09302061392035c4550aea03c426e84e480330064035801d1385002e08f800a813b0d94071406b803a001a00cc0f3137e252c1e4873707960bac4b3875712561d6407e813906d60414272806b062a161c04e801881e71d6c003407380e6090a038c2190b89002e08d8071013d001e00383330015031608380f30189000e3a38002800b00140a24029800a00a2050c0050141058e3bc800282c305b400140bd817a000a0afc53f0005) (ReplayFast.packedGroup 6 0x16001824300ea01cc0a482f901ea003400783cd0fa603ec38d86450026001401d80cf0035001600180050a320fec157844f00b5004e00180050002113422c83fb004201940a5400f800200140a4805f00720914137400d8012000c00c400b800600240f34003800e002c000800301f23864008400b8002000c07c8d390021000e00e80110002000c28b894306d21d42001c007001a00041a18002800f0d0c00040038002001c008800500060d741b48927001635a40a3400b8002141c33b87430b0e1072003c0f900120142001c01106ce014a000c009000600bc001800700020812001c00b000e0da4001801d06b5002e0228007003a250c0018060800f002400380130015001e00480070006039400488bd002a079c00580df0022088c0074015800a00246dc8999002200744cd801f0c7a002c00388bd0006005c00a898708f2263c1788009000a100c6dc89990e6621fc08b8d1904120124279823d03360d8c1c94017801200ec02a812902762eca005c0090006004400e899b06e20024001801d005a266a003c009003e002c0f380070122010a003c0090016052449480070286036c0a6804b04d60352003c0090016079c4948149000e266a005c009117a007c00b8009002600240a48929003a266c005802b026a0bdc443401f8012265c0018073002200fc00f809b06a9007e02c8086802f0114008400b80120f5c49440038006002c1b280090006002c009c36b0085002e0048003105e002c0e080170486004c1b48009000200744e18035018a04d44ea8ceb03ba10fa009c0050006002c6008ad08017002400b8997000620bc008800b03ce00bc004887f1306013c178400b8012265c0048333129200944b282a7018a031c3ab88d480070024417800b00b2000c07180008007002400580170486000c417804503ce00bc004800500621ce443f86dd01220544014876f06c2230c02682e10b460e4468a80328017001400b8243000600446008251124d000e0028009003e004c4948031002e090c39c86dd003a15bc3b7863d1186066c43f833307de00941c689650cf20a9c3438003001609ac354401f890a0014004882f002e24fc00f80ff179600446e080c1124a023403f8108803f0014004801d002e24fc36e8cad126e00446e080cd124a058c025801e802f002400b80130dfa008c0eb882f03ce009c1b5856301be2c9c07a40278012009c37e807300f200fc02c80170026008c0eb81e7105e144401b86bf013603740058314806f0024294803113060ccc03489488047002400b8023005f00742b740238012005c0f3802700b2001e2aa8006802f005c0138059013a008a00bc009002e04ac4cd8027006e008a00bc027007a00bc00480310e8a00743578016807b002401e8043803a266a01ec027001200c43a2875b0d5e00dc00b4027801a1d6c01188cf0021008e37e8042803f1d5c02380c711a9005e00286fd00e601d407d80f502920be4076809502aa1c6425c808f004100460048928800f0c5406b800680130cf428283490012003600e894280130cdc00880c9000a249445b8009125e24ac01180110c3a032c1908361061203440068789091224d4036801f007a1682008c34900220cdc00280090e6624bc45b892508060824165876b059d00460118027126e00441a48005004600744a18009002a22dc34680170b22073c49a4027926e0044439801d1286009c014c0050d3a05445e5868d0ebe0b64170819b0a5611245cb4027800a0bd40a486dd001224bc320887307622f2c346819b066e24941c3838d124e19e434382ad056a0a0c03b865e8023090c0958943004e0dac181812b12861e541b08927002205d2013c005048604ac0398009002a01d407a888b07a21b5c0138349128622dc4618591039e24d413b8870804f1e5407d84b700e60d2406883010051008e00e89430692015c004892f0936008c45b8705073e008c0318097004d018e17a8149056a01dc0134057803a014c01180b91285014e121804380ea01cc0a480868053010c014404d800a0aec5e54023803a14141a48337000a008c004804d016e001439c86dd03a621cc4a18925116e319c65086ab02ca30b2014c00904860c0c014404d800a1ce401184c9001224ac43989430486249449788b700de155403581650b421a1c03983030052144409382970d260a740578070808f001400a8047009a161c2ba8bb502be014c22b404d808e001400a80f100a6216a011c337003a008c49a40298292090c039804c8047001439c800907621414495887312862494497864100461b7424d8bcb07d2028c683870d071e0e34345869d0d8a02941a4830f005222da011c349000a24fc1818125116e008c382836b092201d40a4871b055a055402d4023927e04940218361124e02f40114043800a0c0c004807501ea052415a8093055a01b4100806704dd002600e833d12860cf40044017800a158c5e5868d0ebe066c345869b01be057428a4009802e03240044017802e015c004804b06d624d419b804280af0d2c1a4833d1286002402b8063126a22dc2ae8277169e24da035c935125621cc45b80a11249018e025800900ae0cdc45b800500aa070c3828937124a124408b8a5d0871015e02b8a2711ae250c4e188ab09d20024198896101ce04445024057867a0cdc00484e9002e)) (q (ReplayFast.packedGroup 1 0x24000800d04850006001801100ba001400480010f9234ec0ac875703c603a40208182800b000c0048243001a00241fa800506720002006c0190255) (ReplayFast.packedGroup 0 0x70a0a001c00e800b0012250c0088001025e31e419040018006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2486831 : (runProg 6 (evenMask 217) (s2486831,get4 s2486831 0) p2486831).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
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
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h30 h44 h58 h64 h84 h92 h122 h125 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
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
  have good : Claims4 f s2486831 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3599,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z827 1),Z4136,(R u1 Z827 1),(R u1 Z827 1)⟩,Z1765,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u7 Z306 7),Z3910,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1056,(R u37 (R u7 Z1962 7) 37),(R u125 (R u101 Z2734 101) 125)⟩,⟨⟨Z483,(R Z3999 u26 26),Z483,Z483⟩,(R u84 Z1225 84),Z2250,Z2863⟩,⟨⟨(R Z699 u94 94),Z4064,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1563,Z2370,Z3299⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3651,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z899,Z4162,Z899,Z899⟩,(R (R Z1840 u44 44) u164 164),(R Z2615 u179 179)⟩,⟨⟨(R u7 Z335 7),Z3930,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1105,Z2031,Z2770⟩,⟨⟨Z535,Z4015,Z535,Z535⟩,(R (R Z1362 u28 28) u155 155),Z2272,Z2911⟩,⟨⟨(R u71 Z736 71),Z4080,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1588,Z2398,Z3317⟩⟩,⟨⟨⟨Z87,Z3745,Z87,Z87⟩,(R Z940 u20 20),(R u37 Z1879 37),Z2655⟩,⟨⟨(R u1 Z392 1),Z3947,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1148 7),(R u57 Z2074 57),Z2794⟩,⟨⟨(R u92 Z584 92),(R Z4031 u26 26),(R u92 Z584 92),(R u92 Z584 92)⟩,(R u92 Z1433 92),(R u101 Z2317 101),(R u57 Z3014 57)⟩,⟨⟨Z770,Z4098,Z770,Z770⟩,(R Z1656 u94 94),Z2444,Z3385⟩⟩,⟨⟨⟨Z182,Z3854,Z182,Z182⟩,(R u92 (R u84 Z1005 84) 92),(R u37 Z1907 37),Z2685⟩,⟨⟨Z455,Z3964,Z455,Z455⟩,Z1198,(R (R Z2166 u105 105) u122 122),Z2815⟩,⟨⟨Z644,Z4048,Z644,Z644⟩,(R u30 Z1509 30),Z2347,(R u125 Z3186 125)⟩,⟨⟨Z795,Z4119,Z795,Z795⟩,Z1730,Z2483,Z3469⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3610,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z849 65),Z4141,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1791,Z2579⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3916,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1072 u69 69),(R u101 (R u71 Z1988 71) 101),Z2754⟩,⟨⟨Z488,Z4003,Z488,Z488⟩,(R u57 Z1248 57),Z2254,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R Z704 u94 94),Z4068,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1568,Z2374,Z3304⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3666,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z904 84),Z4166,(R u84 Z904 84),(R u84 Z904 84)⟩,Z1846,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u7 Z342 7),Z3934,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1112,Z2048,Z2776⟩,⟨⟨Z543,(R Z4019 u26 26),Z543,Z543⟩,(R (R Z1366 u28 28) u155 155),Z2276,(R u57 Z2926 57)⟩,⟨⟨(R u71 Z746 71),Z4085,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1595,Z2409,Z3321⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3753,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 Z947 84),(R u101 Z1889 101),Z2664⟩,⟨⟨(R u1 Z401 1),Z3951,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u71 Z1165 71),Z2117,Z2798⟩,⟨⟨Z609,Z4035,Z609,Z609⟩,(R u92 (R u84 Z1437 84) 92),Z2332,(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨Z775,Z4102,Z775,Z775⟩,(R u37 (R u1 Z1677 1) 37),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3412⟩⟩,⟨⟨⟨Z247,Z3896,Z247,Z247⟩,(R u92 (R u84 Z1013 84) 92),(R u101 Z1932 101),Z2690⟩,⟨⟨Z467,Z3968,Z467,Z467⟩,(R u84 Z1209 84),Z2170,Z2829⟩,⟨⟨Z653,Z4052,Z653,Z653⟩,(R u30 Z1516 30),Z2353,Z3211⟩,⟨⟨Z800,Z4124,Z800,Z800⟩,Z1737,Z2487,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3635,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z883,Z4150,Z883,Z883⟩,Z1817,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u71 Z322 71),Z3921,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u30 Z1078 30),Z2011,Z2760⟩,⟨⟨Z497,Z4007,Z497,Z497⟩,(R u57 Z1254 57),Z2258,Z2893⟩,⟨⟨(R u7 Z714 7),Z4072,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1574,Z2382,Z3308⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3690,(R u65 Z64 65),(R u65 Z64 65)⟩,Z908,Z1865,(R Z2645 u123 123)⟩,⟨⟨(R u71 Z362 71),Z3938,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1126 u94 94),Z2054,Z2783⟩,⟨⟨Z548,(R Z4023 u26 26),Z548,Z548⟩,(R u92 Z1421 92),(R u37 Z2287 37),(R u57 Z3000 57)⟩,⟨⟨Z754,Z4089,Z754,Z754⟩,Z1606,Z2415,Z3325⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3757,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z958,(R u101 Z1895 101),(R u84 Z2677 84)⟩,⟨⟨(R u65 Z418 65),Z3955,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1174 71),Z2135,Z2803⟩,⟨⟨(R Z625 u5 5),Z4040,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1447,Z2339,(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨Z779,Z4108,Z779,Z779⟩,Z1712,Z2465,Z3420⟩⟩,⟨⟨⟨Z289,Z3902,Z289,Z289⟩,Z1023,(R u101 Z1936 101),Z2700⟩,⟨⟨Z473,Z3972,Z473,Z473⟩,(R u84 Z1215 84),(R (R Z2194 u44 44) u171 171),Z2837⟩,⟨⟨(R u30 Z671 30),Z4056,(R u30 Z671 30),(R u30 Z671 30)⟩,(R u30 (R Z1525 u26 26) 30),Z2359,(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨⟨Z809,Z4128,Z809,Z809⟩,Z1752,(R u57 Z2499 57),Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3644,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z892 84),Z4156,(R u84 Z892 84),(R u84 Z892 84)⟩,Z1825,Z2600⟩,⟨⟨(R u71 Z331 71),Z3925,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u30 Z1093 30),Z2026,Z2766⟩,⟨⟨Z512,Z4011,Z512,Z512⟩,Z1352,Z2263,Z2907⟩,⟨⟨(R u7 Z723 7),Z4076,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1583,Z2388,Z3312⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3703,(R u65 Z68 65),(R u65 Z68 65)⟩,Z928,Z1870,Z2649⟩,⟨⟨(R u71 Z369 71),Z3943,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1135 7),Z2059,Z2790⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R Z4027 u26 26),(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R u92 (R u84 Z1428 84) 92),(R u101 Z2304 101),(R u57 Z3010 57)⟩,⟨⟨Z764,Z4093,Z764,Z764⟩,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2432,Z3352⟩⟩,⟨⟨⟨Z159,Z3821,Z159,Z159⟩,(R u84 Z999 84),(R u101 Z1901 101),Z2681⟩,⟨⟨Z444,Z3959,Z444,Z444⟩,Z1186,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2807⟩,⟨⟨Z631,Z4044,Z631,Z631⟩,(R u30 Z1502 30),Z2343,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z787,Z4114,Z787,Z787⟩,Z1726,Z2472,Z3443⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3906,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1046 u5 5),(R u101 Z1940 101),(R u37 Z2712 37)⟩,⟨⟨Z479,Z3976,Z479,Z479⟩,(R u84 Z1221 84),(R Z2218 u105 105),Z2856⟩,⟨⟨Z683,Z4060,Z683,Z683⟩,Z1558,Z2366,Z3292⟩,⟨⟨(R u1 Z819 1),Z4132,(R u1 Z819 1),(R u1 Z819 1)⟩,Z1758,Z2541,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3601,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z830 1),Z4137,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1773,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u7 Z314 7),Z3912,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1058,(R u37 (R u7 Z1971 7) 37),(R u101 Z2736 101)⟩,⟨⟨Z484,Z4000,Z484,Z484⟩,(R u84 Z1226 84),Z2251,Z2866⟩,⟨⟨(R Z701 u94 94),Z4065,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1564,Z2371,Z3300⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3661,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z901 84),Z4163,(R u84 Z901 84),(R u84 Z901 84)⟩,(R (R Z1842 u44 44) u164 164),(R Z2616 u179 179)⟩,⟨⟨(R u7 Z339 7),Z3931,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1106,Z2033,Z2771⟩,⟨⟨Z538,Z4016,Z538,Z538⟩,(R (R Z1363 u28 28) u155 155),Z2273,(R u57 Z2920 57)⟩,⟨⟨(R u71 Z739 71),Z4082,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1589,Z2401,Z3318⟩⟩,⟨⟨⟨Z88,Z3746,Z88,Z88⟩,(R Z942 u20 20),(R u37 Z1880 37),Z2658⟩,⟨⟨(R u1 Z395 1),Z3948,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u7 Z1149 7),(R u57 Z2076 57),Z2795⟩,⟨⟨(R u92 Z588 92),(R Z4032 u26 26),(R u92 Z588 92),(R u92 Z588 92)⟩,(R u92 (R u84 Z1434 84) 92),(R u125 (R u101 Z2322 101) 125),(R u57 Z3015 57)⟩,⟨⟨Z771,Z4099,Z771,Z771⟩,Z1659,Z2450,Z3386⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3866,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u92 (R u84 Z1007 84) 92),(R u37 Z1908 37),(R u84 Z2686 84)⟩,⟨⟨Z458,Z3965,Z458,Z458⟩,Z1202,(R (R Z2167 u105 105) u122 122),Z2817⟩,⟨⟨(R Z647 u69 69),Z4049,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u30 Z1510 30),Z2348,(R u125 Z3187 125)⟩,⟨⟨Z797,Z4120,Z797,Z797⟩,Z1732,Z2484,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z859 u89 89) u113 113),Z4144,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,Z1799,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u71 Z319 71),Z3918,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1073 u69 69),(R u101 (R u71 Z1997 71) 101),Z2755⟩,⟨⟨Z490,Z4004,Z490,Z490⟩,(R u57 Z1250 57),Z2255,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z705,Z4069,Z705,Z705⟩,Z1569,Z2375,Z3305⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3668,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z905 84),Z4167,(R u84 Z905 84),(R u84 Z905 84)⟩,Z1848,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u7 Z343 7),Z3935,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1123 u94 94),Z2049,Z2777⟩,⟨⟨Z544,(R Z4020 u26 26),Z544,Z544⟩,(R Z1367 u155 155),(R u37 Z2278 37),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z748 71),Z4086,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1601,Z2411,Z3322⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3754,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u84 Z948 84),(R u101 Z1890 101),Z2674⟩,⟨⟨(R u1 Z402 1),Z3952,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u71 Z1167 71),Z2122,Z2799⟩,⟨⟨(R Z620 u5 5),Z4036,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u92 (R u84 Z1438 84) 92),Z2333,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z776,Z4103,Z776,Z776⟩,(R u37 (R u1 Z1678 1) 37),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3413⟩⟩,⟨⟨⟨Z285,Z3897,Z285,Z285⟩,(R u92 (R u84 Z1014 84) 92),(R u101 Z1933 101),(R u84 Z2691 84)⟩,⟨⟨Z469,Z3969,Z469,Z469⟩,Z1210,Z2185,Z2830⟩,⟨⟨(R u30 Z655 30),Z4053,(R u30 Z655 30),(R u30 Z655 30)⟩,(R u30 Z1520 30),Z2354,Z3231⟩,⟨⟨Z802,Z4125,Z802,Z802⟩,Z1749,(R u57 Z2490 57),Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3637,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z885 u20 20) u26 26),Z4151,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,Z1818,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u71 Z327 71),Z3922,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u30 Z1081 30),Z2022,Z2762⟩,⟨⟨Z499,Z4008,Z499,Z499⟩,(R u92 Z1328 92),Z2260,Z2896⟩,⟨⟨(R u7 Z716 7),Z4073,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1577,Z2383,Z3309⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3691,(R u65 Z65 65),(R u65 Z65 65)⟩,Z909,Z1867,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 Z364 71),Z3939,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1127 u94 94),Z2055,Z2784⟩,⟨⟨Z551,(R Z4024 u26 26),Z551,Z551⟩,(R u92 (R u84 Z1422 84) 92),(R u37 Z2291 37),(R u57 Z3001 57)⟩,⟨⟨Z758,Z4090,Z758,Z758⟩,(R u30 Z1608 30),Z2418,Z3327⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3774,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z961,(R u101 Z1896 101),Z2678⟩,⟨⟨(R u65 Z424 65),Z3956,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1177,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2804⟩,⟨⟨Z626,Z4041,Z626,Z626⟩,(R (R Z1473 u61 61) u157 157),Z2340,(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨Z780,Z4110,Z780,Z780⟩,Z1723,Z2469,Z3424⟩⟩,⟨⟨⟨Z290,(R Z3903 u26 26),Z290,Z290⟩,Z1028,(R u101 Z1937 101),(R u37 Z2703 37)⟩,⟨⟨Z476,Z3973,Z476,Z476⟩,Z1217,(R (R Z2195 u44 44) u171 171),Z2839⟩,⟨⟨(R Z674 u142 142),Z4057,(R Z674 u142 142),(R Z674 u142 142)⟩,Z1553,Z2361,(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨⟨Z811,Z4129,Z811,Z811⟩,Z1753,(R u57 Z2503 57),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3645,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z894 84),Z4157,(R u84 Z894 84),(R u84 Z894 84)⟩,Z1831,Z2606⟩,⟨⟨(R u71 Z332 71),Z3926,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u30 Z1094 30),Z2028,Z2767⟩,⟨⟨Z515,Z4012,Z515,Z515⟩,Z1353,Z2264,Z2908⟩,⟨⟨(R u7 Z725 7),Z4077,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1584,Z2389,Z3313⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3706,(R u65 Z69 65),(R u65 Z69 65)⟩,Z932,(R u37 Z1873 37),Z2650⟩,⟨⟨Z386,Z3944,Z386,Z386⟩,(R u7 Z1137 7),Z2060,Z2791⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z4028 u26 26),(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R u92 (R u84 Z1429 84) 92),(R u125 (R u101 Z2310 101) 125),(R u57 Z3011 57)⟩,⟨⟨Z765,Z4094,Z765,Z765⟩,(R u92 Z1637 92),Z2435,Z3359⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3823,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u92 (R u84 Z1001 84) 92),(R u101 (R Z1904 u69 69) 101),(R u84 Z2682 84)⟩,⟨⟨Z447,Z3961,Z447,Z447⟩,Z1191,Z2156,Z2808⟩,⟨⟨Z635,Z4045,Z635,Z635⟩,(R u30 Z1503 30),Z2344,Z3158⟩,⟨⟨Z788,Z4115,Z788,Z788⟩,Z1727,Z2473,Z3445⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3907,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1050,(R u101 Z1941 101),(R u37 Z2716 37)⟩,⟨⟨Z480,Z3977,Z480,Z480⟩,Z1222,(R (R Z2219 u105 105) u123 123),Z2858⟩,⟨⟨Z685,Z4061,Z685,Z685⟩,Z1559,Z2367,Z3293⟩,⟨⟨(R u1 Z821 1),Z4133,(R u1 Z821 1),(R u1 Z821 1)⟩,Z1760,Z2547,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3602,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z833 u145 145),Z4138,(R Z833 u145 145),(R Z833 u145 145)⟩,Z1787,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u7 Z315 7),Z3913,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1060,(R u37 (R u7 Z1973 7) 37),(R u101 Z2742 101)⟩,⟨⟨Z485,Z4001,Z485,Z485⟩,(R u84 Z1227 84),Z2252,Z2869⟩,⟨⟨(R Z702 u94 94),Z4066,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1565,Z2372,Z3301⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3663,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z902 84),Z4164,(R u84 Z902 84),(R u84 Z902 84)⟩,(R (R Z1843 u44 44) u164 164),(R Z2618 u179 179)⟩,⟨⟨(R u7 Z340 7),Z3932,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1108,Z2034,Z2772⟩,⟨⟨Z540,(R Z4017 u26 26),Z540,Z540⟩,(R (R Z1364 u28 28) u155 155),Z2274,(R u57 Z2921 57)⟩,⟨⟨(R u71 Z740 71),Z4083,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1590,Z2404,Z3319⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3750,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u84 Z944 84),(R u37 Z1885 37),Z2659⟩,⟨⟨(R u1 Z396 1),Z3949,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u71 Z1158 71),(R u57 Z2080 57),Z2796⟩,⟨⟨(R u92 Z591 92),(R Z4033 u26 26),(R u92 Z591 92),(R u92 Z591 92)⟩,(R u92 (R u84 Z1435 84) 92),Z2329,Z3052⟩,⟨⟨Z773,Z4100,Z773,Z773⟩,(R u37 (R u1 Z1666 1) 37),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3388⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3868,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u92 (R u84 Z1010 84) 92),(R u37 Z1910 37),(R u84 Z2688 84)⟩,⟨⟨(R Z461 u26 26),Z3966,(R Z461 u26 26),(R Z461 u26 26)⟩,(R Z1203 u20 20),(R (R Z2168 u105 105) u122 122),Z2821⟩,⟨⟨(R Z651 u69 69),Z4050,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u30 Z1514 30),Z2349,Z3198⟩,⟨⟨Z798,Z4121,Z798,Z798⟩,Z1734,Z2485,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z864,Z4145,Z864,Z864⟩,Z1813,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u71 Z320 71),Z3919,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1075 u69 69),(R u101 (R u71 Z1999 71) 101),Z2757⟩,⟨⟨Z493,Z4005,Z493,Z493⟩,(R u57 Z1251 57),Z2256,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u7 Z710 7),Z4070,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1571,Z2376,Z3306⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3670,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u84 Z906 84),Z1852,(R Z2643 u113 113)⟩,⟨⟨(R u7 Z344 7),Z3936,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1124 u94 94),Z2051,Z2780⟩,⟨⟨Z546,(R Z4021 u26 26),Z546,Z546⟩,Z1384,(R u37 Z2281 37),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z749 71),Z4087,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1602,Z2412,Z3323⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3755,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z950 84),(R u101 Z1891 101),Z2675⟩,⟨⟨(R Z410 u137 137),Z3953,(R Z410 u137 137),(R Z410 u137 137)⟩,(R u71 Z1171 71),Z2124,Z2800⟩,⟨⟨(R Z621 u5 5),Z4037,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u92 (R u84 Z1440 84) 92),Z2335,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z777,Z4104,Z777,Z777⟩,(R u101 (R u65 Z1692 65) 101),Z2462,Z3415⟩⟩,⟨⟨⟨Z287,Z3898,Z287,Z287⟩,(R u92 (R u84 Z1016 84) 92),(R u101 Z1934 101),(R u84 Z2692 84)⟩,⟨⟨Z470,Z3970,Z470,Z470⟩,Z1212,(R (R Z2191 u44 44) u171 171),Z2833⟩,⟨⟨(R u30 Z664 30),Z4054,(R u30 Z664 30),(R u30 Z664 30)⟩,(R u30 (R Z1521 u26 26) 30),Z2356,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨⟨Z803,Z4126,Z803,Z803⟩,Z1750,(R u57 Z2493 57),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3641,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z887 u20 20),Z4152,(R Z887 u20 20),(R Z887 u20 20)⟩,Z1819,(R Z2593 u122 122)⟩,⟨⟨(R u71 Z328 71),Z3923,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u30 Z1087 30),Z2023,Z2764⟩,⟨⟨Z500,Z4009,Z500,Z500⟩,(R (R (R Z1339 u89 89) u94 94) u122 122),Z2261,Z2903⟩,⟨⟨(R u7 Z720 7),Z4074,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1581,Z2385,Z3310⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3696,(R u65 Z66 65),(R u65 Z66 65)⟩,Z910,Z1868,Z2647⟩,⟨⟨(R u71 Z366 71),Z3941,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1128 u94 94),Z2056,Z2786⟩,⟨⟨Z557,(R Z4025 u26 26),Z557,Z557⟩,(R u92 Z1423 92),(R u37 Z2294 37),(R u57 Z3002 57)⟩,⟨⟨Z759,Z4091,Z759,Z759⟩,(R u30 Z1609 30),Z2420,Z3328⟩⟩,⟨⟨⟨Z141,Z3816,Z141,Z141⟩,Z969,(R u101 Z1898 101),Z2679⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3957,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1182,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2805⟩,⟨⟨Z628,Z4042,Z628,Z628⟩,(R u125 Z1488 125),Z2341,(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨Z782,Z4112,Z782,Z782⟩,Z1724,Z2470,Z3425⟩⟩,⟨⟨⟨Z292,(R Z3904 u26 26),Z292,Z292⟩,Z1030,(R u101 Z1938 101),(R u37 Z2706 37)⟩,⟨⟨Z477,Z3974,Z477,Z477⟩,(R u84 Z1219 84),Z2201,Z2841⟩,⟨⟨Z679,Z4058,Z679,Z679⟩,Z1554,Z2362,(R u125 Z3253 125)⟩,⟨⟨(R u1 Z814 1),Z4130,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1754,(R u57 Z2506 57),Z3506⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3647,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z895,Z4159,Z895,Z895⟩,Z1837,Z2607⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3927,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u30 Z1096 30),Z2029,Z2768⟩,⟨⟨Z519,Z4013,Z519,Z519⟩,Z1355,Z2266,Z2909⟩,⟨⟨(R Z728 u143 143),Z4078,(R Z728 u143 143),(R Z728 u143 143)⟩,Z1585,Z2392,Z3314⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3742,(R u65 Z70 65),(R u65 Z70 65)⟩,Z935,(R u37 Z1875 37),Z2652⟩,⟨⟨Z387,Z3945,Z387,Z387⟩,(R u7 Z1139 7),(R u57 Z2067 57),Z2792⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R Z4029 u26 26),(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R u92 (R u84 Z1431 84) 92),(R u101 Z2311 101),(R u57 Z3012 57)⟩,⟨⟨Z768,Z4096,Z768,Z768⟩,(R u92 Z1638 92),Z2437,Z3382⟩⟩,⟨⟨⟨Z178,Z3824,Z178,Z178⟩,(R u84 Z1002 84),Z1905,(R u84 Z2683 84)⟩,⟨⟨Z451,(R Z3962 u26 26),Z451,Z451⟩,Z1196,Z2158,Z2811⟩,⟨⟨Z637,Z4046,Z637,Z637⟩,(R u30 Z1504 30),Z2345,(R u30 Z3178 30)⟩,⟨⟨Z791,Z4116,Z791,Z791⟩,Z1728,Z2480,Z3446⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3908,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1051,Z1957,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z481,Z3978,Z481,Z481⟩,Z1223,(R (R Z2220 u105 105) u123 123),Z2859⟩,⟨⟨Z689,Z4062,Z689,Z689⟩,Z1560,Z2368,Z3296⟩,⟨⟨(R u1 Z823 1),Z4134,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1761,Z2560,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3604,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),Z4139,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1788,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u7 Z316 7),Z3914,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1067,(R u37 (R u7 Z1974 7) 37),Z2753⟩,⟨⟨Z486,Z4002,Z486,Z486⟩,Z1228,Z2253,Z2875⟩,⟨⟨(R Z703 u94 94),Z4067,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1566,Z2373,Z3302⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3665,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z903 84),Z4165,(R u84 Z903 84),(R u84 Z903 84)⟩,(R (R Z1844 u44 44) u164 164),Z2639⟩,⟨⟨(R u7 Z341 7),Z3933,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1109,Z2035,Z2773⟩,⟨⟨Z541,(R Z4018 u26 26),Z541,Z541⟩,(R (R Z1365 u28 28) u155 155),Z2275,(R u57 Z2922 57)⟩,⟨⟨(R u71 Z742 71),Z4084,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1591,Z2408,Z3320⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3752,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 Z945 84),(R u37 (R Z1888 u5 5) 37),Z2661⟩,⟨⟨(R u1 Z398 1),Z3950,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1163 71),Z2086,Z2797⟩,⟨⟨Z599,Z4034,Z599,Z599⟩,(R u92 Z1436 92),Z2330,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z774,Z4101,Z774,Z774⟩,(R u37 (R u1 Z1672 1) 37),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3390⟩⟩,⟨⟨⟨Z189,Z3895,Z189,Z189⟩,(R u92 (R u84 Z1011 84) 92),(R u37 Z1913 37),(R u84 Z2689 84)⟩,⟨⟨(R Z465 u26 26),Z3967,(R Z465 u26 26),(R Z465 u26 26)⟩,(R Z1205 u20 20),(R Z2169 u122 122),Z2824⟩,⟨⟨Z652,Z4051,Z652,Z652⟩,(R u30 Z1515 30),Z2351,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨Z799,Z4123,Z799,Z799⟩,Z1735,Z2486,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z871,Z4146,Z871,Z871⟩,Z1814,(R Z2590 u113 113)⟩,⟨⟨(R u71 Z321 71),Z3920,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1076,(R u101 (R u71 Z2000 71) 101),Z2758⟩,⟨⟨Z496,Z4006,Z496,Z496⟩,(R u57 Z1253 57),Z2257,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u7 Z713 7),Z4071,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1572,Z2377,Z3307⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3689,(R u65 Z63 65),(R u65 Z63 65)⟩,Z907,Z1859,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z360 u136 136),Z3937,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1125,Z2053,Z2781⟩,⟨⟨Z547,(R Z4022 u26 26),Z547,Z547⟩,(R (R Z1393 u89 89) u123 123),(R u37 Z2285 37),(R (R (R (R u57 Z2929 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u71 Z751 71),Z4088,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1604,Z2414,Z3324⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3756,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z952 84),(R u101 Z1892 101),Z2676⟩,⟨⟨(R u65 Z415 65),Z3954,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1172 71),Z2126,Z2801⟩,⟨⟨(R Z623 u5 5),Z4039,(R Z623 u5 5),(R Z623 u5 5)⟩,(R u92 Z1443 92),Z2336,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z778,Z4106,Z778,Z778⟩,(R u101 (R u65 Z1698 65) 101),Z2463,Z3417⟩⟩,⟨⟨⟨Z288,Z3901,Z288,Z288⟩,(R u84 Z1019 84),(R u101 Z1935 101),(R u84 Z2693 84)⟩,⟨⟨Z472,Z3971,Z472,Z472⟩,(R u84 Z1213 84),(R (R Z2193 u44 44) u171 171),Z2834⟩,⟨⟨(R u30 Z668 30),Z4055,(R u30 Z668 30),(R u30 Z668 30)⟩,(R u30 (R Z1523 u26 26) 30),Z2358,(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨⟨Z804,Z4127,Z804,Z804⟩,Z1751,(R u57 Z2497 57),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3642,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z891 84),Z4154,(R u84 Z891 84),(R u84 Z891 84)⟩,Z1822,Z2594⟩,⟨⟨(R u71 Z330 71),Z3924,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u30 Z1091 30),Z2025,Z2765⟩,⟨⟨Z503,Z4010,Z503,Z503⟩,Z1341,Z2262,Z2906⟩,⟨⟨(R u7 Z722 7),Z4075,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1582,Z2386,Z3311⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3701,(R u65 Z67 65),(R u65 Z67 65)⟩,Z917,Z1869,Z2648⟩,⟨⟨(R u71 Z368 71),(R Z3942 u26 26),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1129,Z2057,Z2788⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R Z4026 u26 26),(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R u92 (R u84 Z1425 84) 92),(R (R Z2299 u61 61) u173 173),(R u57 Z3003 57)⟩,⟨⟨Z762,Z4092,Z762,Z762⟩,(R u30 Z1620 30),Z2421,Z3351⟩⟩,⟨⟨⟨Z156,Z3820,Z156,Z156⟩,(R u92 (R u84 Z998 84) 92),(R u101 Z1899 101),(R u84 Z2680 84)⟩,⟨⟨Z440,Z3958,Z440,Z440⟩,Z1184,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2806⟩,⟨⟨Z629,Z4043,Z629,Z629⟩,(R (R Z1494 u89 89) u94 94),Z2342,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z785,Z4113,Z785,Z785⟩,Z1725,Z2471,Z3427⟩⟩,⟨⟨⟨Z293,Z3905,Z293,Z293⟩,Z1032,(R u101 Z1939 101),(R u37 Z2710 37)⟩,⟨⟨Z478,Z3975,Z478,Z478⟩,(R u84 Z1220 84),(R (R Z2217 u105 105) u123 123),Z2850⟩,⟨⟨Z680,Z4059,Z680,Z680⟩,Z1557,Z2365,(R Z3262 u123 123)⟩,⟨⟨(R u1 Z817 1),Z4131,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1755,Z2511,Z3524⟩⟩⟩,⟨⟨⟨⟨Z35,Z3649,Z35,Z35⟩,⟨Z897,Z4160,Z897,Z897⟩,(R (R Z1839 u44 44) u164 164),Z2613⟩,⟨⟨Z334,Z3928,Z334,Z334⟩,(R Z1099 u150 150),Z2030,Z2769⟩,⟨⟨Z523,Z4014,Z523,Z523⟩,Z1358,Z2267,Z2910⟩,⟨⟨(R u71 Z733 71),Z4079,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1586,Z2394,Z3315⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3743,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z938 u20 20),(R u37 Z1876 37),Z2653⟩,⟨⟨(R u1 Z389 1),Z3946,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1146 7),(R u57 Z2070 57),Z2793⟩,⟨⟨Z573,(R Z4030 u26 26),Z573,Z573⟩,(R u92 Z1432 92),(R u125 (R u101 Z2316 101) 125),(R u57 Z3013 57)⟩,⟨⟨Z769,Z4097,Z769,Z769⟩,(R u92 Z1651 92),Z2439,Z3384⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3825,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u92 (R u84 Z1004 84) 92),(R u37 Z1906 37),Z2684⟩,⟨⟨Z453,Z3963,Z453,Z453⟩,Z1197,(R (R Z2164 u105 105) u122 122),Z2813⟩,⟨⟨Z641,Z4047,Z641,Z641⟩,(R u30 Z1508 30),Z2346,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨⟨Z794,Z4117,Z794,Z794⟩,Z1729,Z2482,Z3449⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3909,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1054,Z1958,(R u101 Z2729 101)⟩,⟨⟨Z482,Z3979,Z482,Z482⟩,Z1224,(R (R Z2222 u105 105) u123 123),Z2862⟩,⟨⟨Z696,Z4063,Z696,Z696⟩,Z1562,Z2369,Z3298⟩,⟨⟨(R u1 Z825 1),Z4135,(R u1 Z825 1),(R u1 Z825 1)⟩,Z1763,(R (R Z2562 u58 58) u178 178),Z3551⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2486831 ok2486831)
