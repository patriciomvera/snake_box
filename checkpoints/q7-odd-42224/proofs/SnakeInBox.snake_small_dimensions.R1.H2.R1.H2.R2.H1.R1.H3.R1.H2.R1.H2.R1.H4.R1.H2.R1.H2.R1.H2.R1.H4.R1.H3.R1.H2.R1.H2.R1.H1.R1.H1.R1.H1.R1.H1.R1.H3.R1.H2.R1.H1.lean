import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s1134919 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 58827831877675) (lf 139103053652125) (lf 138549740404776)) (node (lf 1543675923) (lf 1482805) (lf 15772442795) (lf 1543675923)) (node (lf 828750302635278472) (lf 105015911309487) (lf 8121024600) (lf 828750302635278472)) (node (lf 15235063971) (lf 48933972254741) (lf 3211543) (lf 15235063971))) (node (node (lf 13221798021) (lf 130303739076749) (lf 436900847076114464) (lf 136351522422836)) (node (lf 29139004465157) (lf 30239992635415) (lf 139104127590605) (lf 29139004465157)) (node (lf 121508719763613) (lf 954875284611965060) (lf 16980599003) (lf 121508719763613)) (node (lf 55528894275589) (lf 135254830006422) (lf 3195211) (lf 55528894275589))) (node (node (lf 900803498022609028) (lf 401455) (lf 59930162274341) (lf 138551887888456)) (node (lf 99516339626117) (lf 136901614280857) (lf 59380607877168) (lf 99516339626117)) (node (lf 12819095707) (lf 1794253) (lf 1153060609606779068) (lf 12819095707)) (node (lf 125905692565637) (lf 16846151899) (lf 85772107743256) (lf 125905692565637))) (node (node (lf 1302673) (lf 3557187619) (lf 57731139051561) (lf 1302673)) (node (lf 10671562903) (lf 9224218816401005428890) (lf 2056419) (lf 10671562903)) (node (lf 123705863938201) (lf 1712209) (lf 3260675) (lf 123705863938201)) (node (lf 57727112224777) (lf 68725718556701) (lf 116558702215196) (lf 57727112224777)))) (node (node (node (lf 10872832132) (lf 129205167038635) (lf 6510338139) (lf 109962706092076)) (node (lf 10403111059) (lf 29140413874196) (lf 8389501035) (lf 10403111059)) (node (lf 32437539397651) (lf 1613893) (lf 136905708339384) (lf 32437539397651)) (node (lf 8338730055520019054755) (lf 396363501956268052) (lf 3244315) (lf 8338730055520019054755))) (node (node (lf 40133852209157) (lf 8707709974640019669132) (lf 141302345490593) (lf 123157516910646)) (node (lf 86321931657363) (lf 64874877337622) (lf 1067481769849749676) (lf 86321931657363)) (node (lf 8117414155484147122316) (lf 1638599) (lf 2072701) (lf 8117414155484147122316)) (node (lf 125905424130211) (lf 48933972287513) (lf 3178833) (lf 125905424130211))) (node (node (lf 24740957921293) (lf 401453) (lf 486445941139210276) (lf 136353669906516)) (node (lf 6641530511650192507012) (lf 1116994424628641944) (lf 974899) (lf 6641530511650192507012)) (node (lf 14966841503) (lf 5436448837) (lf 8188248174) (lf 14966841503)) (node (lf 1368103) (lf 53332555817045) (lf 109961363914776) (lf 1368103))) (node (node (lf 1187857) (lf 3691405331) (lf 66527500509225) (lf 1187857)) (node (lf 819742003801809042) (lf 139100906021045) (lf 1728691) (lf 819742003801809042)) (node (lf 1008894837821505688) (lf 6510223377) (lf 3326211) (lf 1008894837821505688)) (node (lf 468400752277356552) (lf 139103053766869) (lf 136349911810076) (lf 468400752277356552)))) (node (node (node (lf 2483200005) (lf 1053937981860438178) (lf 15101321375) (lf 1409068)) (node (lf 46730922074131) (lf 101716973625493) (lf 7315693613) (lf 46730922074131)) (node (lf 120409073885339) (lf 11953940561512800755716) (lf 8389615723) (lf 120409073885339)) (node (lf 55528894275619) (lf 120960574963860) (lf 3260711) (lf 55528894275619))) (node (node (lf 9740205143287027277828) (lf 495422350444281894) (lf 1153045214430625952) (lf 138550679928886)) (node (lf 117108525670547) (lf 101717107974313) (lf 7449960495) (lf 117108525670547)) (node (lf 2080595991) (lf 3837319128084159971336) (lf 8389492828) (lf 2080595991)) (node (lf 99517413531813) (lf 66526963769369) (lf 3277149) (lf 99517413531813))) (node (node (lf 95118293082253) (lf 401425) (lf 1044961022799544484) (lf 138553498501216)) (node (lf 1237015) (lf 67074169126938) (lf 811091) (lf 1237015)) (node (lf 6509830173) (lf 7315628109) (lf 141304224751841) (lf 6509830173)) (node (lf 1324083581899038754) (lf 68725718605853) (lf 1245208) (lf 1324083581899038754))) (node (node (lf 5435957257) (lf 12550840499) (lf 136904835670185) (lf 5435957257)) (node (lf 396334361072549908) (lf 103915996946589) (lf 8121147447) (lf 396334361072549908)) (node (lf 1335331) (lf 1745107) (lf 3178765) (lf 1335331)) (node (lf 8560118005452542083208) (lf 139103322218709) (lf 100066832859176) (lf 8560118005452542083208)))) (node (node (node (lf 11074117765) (lf 3984712917445207425036) (lf 53332690051153) (lf 116560312827956)) (node (lf 46731190542357) (lf 828761849185206420) (lf 68726792429613) (lf 46731190542357)) (node (lf 414348759850450956) (lf 125907571875973) (lf 1007707) (lf 414348759850450956)) (node (lf 29139809902597) (lf 135254830104774) (lf 3309867) (lf 29139809902597))) (node (node (lf 110511187370117) (lf 12819226791) (lf 15772459235) (lf 138550948364346)) (node (lf 117108525703317) (lf 136901614297257) (lf 7449944145) (lf 117108525703317)) (node (lf 10805829783) (lf 128106595147913) (lf 141304224653501) (lf 10805829783)) (node (lf 125906229469349) (lf 6376087579) (lf 3285391) (lf 125906229469349))) (node (node (lf 918828891648401540) (lf 97318457376912) (lf 8121032805) (lf 2031736)) (node (lf 1252017190694215698) (lf 7010609527555859234970) (lf 2056439) (lf 1252017190694215698)) (node (lf 6509830161) (lf 15906480325) (lf 3187075) (lf 6509830161)) (node (lf 100067236446375) (lf 53332555702301) (lf 94568469331996) (lf 100067236446375))) (node (node (lf 11879456909) (lf 12282388643) (lf 7449960547) (lf 11879456909)) (node (lf 101715094462613) (lf 851282596235411612) (lf 2023607) (lf 101715094462613)) (node (lf 6644129827) (lf 1728659) (lf 3211535) (lf 6644129827)) (node (lf 25841543503907) (lf 139103322218653) (lf 123156577386536) (lf 25841543503907))))) (node (node (node (node (lf 1204357) (lf 10994736874783114616866) (lf 9298167940976811344076) (lf 98967589650476)) (node (lf 1812127763) (lf 29140413874196) (lf 9224444023324234498218) (lf 1812127763)) (node (lf 828750302635262088) (lf 105015911309471) (lf 141303956185273) (lf 828750302635262088)) (node (lf 11476983971) (lf 51132995510293) (lf 3293463) (lf 11476983971))) (node (node (lf 7231862348606289805445) (lf 6936768500368374268044) (lf 436900846807679008) (lf 138550545711156)) (node (lf 46732801187861) (lf 30239925518358) (lf 139104127590573) (lf 46732801187861)) (node (lf 6936696433977169445004) (lf 1026932878649892996) (lf 16980598971) (lf 6936696433977169445004)) (node (lf 88255274378863047984037892) (lf 53332287332425) (lf 3244363) (lf 88255274378863047984037892))) (node (node (lf 900812294115631236) (lf 3288703017) (lf 486445941139456068) (lf 123159530176596)) (node (lf 117108525670533) (lf 136901614182553) (lf 1007735) (lf 117108525670533)) (node (lf 14966579355) (lf 1925325) (lf 1139548160517701820) (lf 14966579355)) (node (lf 125906229436549) (lf 14967070875) (lf 92369177608216) (lf 125906229436549))) (node (node (lf 1433745) (lf 3557187603) (lf 8121032777) (lf 1433745)) (node (lf 12282175639) (lf 9224227823600260169882) (lf 2056403) (lf 12282175639)) (node (lf 123705863938193) (lf 6510223437) (lf 3285391) (lf 123705863938193)) (node (lf 216195324652584968) (lf 105180088500219139439820828) (lf 123155772080156) (lf 216195324652584968)))) (node (node (node (lf 1089541) (lf 102816082649251) (lf 6510338079) (lf 116559775957036)) (node (lf 7748434236364146507923) (lf 3557064724) (lf 68726792478821) (lf 7748434236364146507923)) (node (lf 10404368998033204142098) (lf 55530505183301) (lf 140754200363192) (lf 10404368998033204142098)) (node (lf 1351717) (lf 414377900465750036) (lf 3277083) (lf 1351717))) (node (node (lf 22541666230281) (lf 8707709976289488437388) (lf 141302345474257) (lf 125356540198966)) (node (lf 99516071190675) (lf 9076653869361651925158) (lf 909419) (lf 99516071190675)) (node (lf 8117414157133615890572) (lf 1646665) (lf 68727664902236) (lf 8117414157133615890572)) (node (lf 99517413499043) (lf 66526426865689) (lf 3211601) (lf 99517413499043))) (node (node (lf 24740957888517) (lf 3288670225) (lf 130307766132933) (lf 138552693194836)) (node (lf 7822122132367603810436) (lf 1531963) (lf 1007715) (lf 7822122132367603810436)) (node (lf 1318945) (lf 6241787981) (lf 8188248158) (lf 1318945)) (node (lf 30239321546787) (lf 68725987057755) (lf 116558433779736) (lf 30239321546787))) (node (node (lf 1140957193) (lf 3959840803) (lf 136904835899593) (lf 1140957193)) (node (lf 1253401) (lf 103916399599773) (lf 1126035161941164210) (lf 1253401)) (node (lf 1008894837821505680) (lf 12396644407632368042000) (lf 3350935) (lf 1008894837821505680)) (node (lf 128104447402121) (lf 121510733455517) (lf 138548935098396) (lf 128104447402121)))) (node (node (node (lf 4630814725) (lf 1053944579064422562) (lf 123160269373598) (lf 136350985551916)) (node (lf 29139004465171) (lf 103915996881045) (lf 8389501005) (lf 29139004465171)) (node (lf 120409073868947) (lf 117111747322053) (lf 8389615707) (lf 120409073868947)) (node (lf 29140078370853) (lf 117112082825364) (lf 3309863) (lf 29140078370853))) (node (node (lf 9740205152083120300036) (lf 11879702695) (lf 7181475939) (lf 109963645616186)) (node (lf 117110136283283) (lf 101717107974297) (lf 1958062) (lf 117110136283283)) (node (lf 6375596059) (lf 3837319128084159954952) (lf 141304224768221) (lf 6375596059)) (node (lf 95119098552453) (lf 66526426767385) (lf 3211615) (lf 95119098552453))) (node (node (lf 95118293049477) (lf 97318524526761) (lf 1062975421309026468) (lf 1867876)) (node (lf 17044108140563) (lf 67074169061402) (lf 811059) (lf 17044108140563)) (node (lf 2214797329) (lf 14027432133) (lf 17249042656) (lf 2214797329)) (node (lf 100616656707747) (lf 53332555767885) (lf 136349643374616) (lf 100616656707747))) (node (node (lf 2951695242168969035784) (lf 12148170915) (lf 1925227) (lf 2951695242168969035784)) (node (lf 396330512580509704) (lf 139100905971885) (lf 974903) (lf 396330512580509704)) (node (lf 2617548835) (lf 14698586323) (lf 3244301) (lf 2617548835)) (node (lf 8560118009301034123400) (lf 123709890928797) (lf 102265856147496) (lf 8560118009301034123400)))) (node (node (node (lf 13221601413) (lf 486415151055273996) (lf 53332690018385) (lf 123157382692916)) (node (lf 29138736029701) (lf 846776247694688404) (lf 139104127639781) (lf 29138736029701)) (node (lf 121506840682651) (lf 125908377247941) (lf 1007675) (lf 121506840682651)) (node (lf 55528894308389) (lf 122059885166742) (lf 3350935) (lf 55528894308389))) (node (node (lf 92919001391241) (lf 16040583343) (lf 15369789603) (lf 116561655005256)) (node (lf 99516071190661) (lf 136901614297241) (lf 60480388137008) (lf 99516071190661)) (node (lf 12819112095) (lf 128106595131529) (lf 141304224522429) (lf 12819112095)) (node (lf 125905424130181) (lf 8255135771) (lf 3252619) (lf 125905424130181))) (node (node (lf 253969) (lf 1466419) (lf 7047258185) (lf 2064508)) (node (lf 1252030385236402194) (lf 9224227824150620029098) (lf 2023651) (lf 1252030385236402194)) (node (lf 123705863954589) (lf 13758931085) (lf 3195139) (lf 123705863954589)) (node (lf 1384489) (lf 68725987057693) (lf 98966515908636) (lf 1384489))) (node (node (lf 10805715081) (lf 12282388627) (lf 7449960491) (lf 10805715081)) (node (lf 720660063086346376) (lf 1135011022429913260) (lf 2039929) (lf 720660063086346376)) (node (lf 3615787041520735256611) (lf 1744981) (lf 3260687) (lf 3615787041520735256611)) (node (lf 32438747504683) (lf 139103053717709) (lf 125355600674856) (lf 32438747504683))))) (node (node (node (node (lf 1335429) (lf 102816082665643) (lf 9298167940976811278492) (lf 100067101294636)) (node (lf 10134659219) (lf 3557179428) (lf 1941613) (lf 10134659219)) (node (lf 1269787) (lf 105015844126878) (lf 140754200477928) (lf 1269787)) (node (lf 15235080355) (lf 414379549934633028) (lf 3326231) (lf 15235080355))) (node (node (lf 1122313) (lf 8707655931444491223180) (lf 436899747296051232) (lf 109963377180726)) (node (lf 46732801122309) (lf 64874877435942) (lf 130307497500845) (lf 46732801122309)) (node (lf 8117414157133615939732) (lf 1026937276964839556) (lf 16846250171) (lf 8117414157133615939732)) (node (lf 95119098552483) (lf 66526963769429) (lf 3260747) (lf 95119098552483))) (node (node (lf 1155085) (lf 26941055115281) (lf 486445941139456036) (lf 125358553464916)) (node (lf 117110136348821) (lf 833265998702641304) (lf 974947) (lf 117110136348821)) (node (lf 12819095703) (lf 1925339) (lf 1153060608667254972) (lf 12819095703)) (node (lf 8412490009117514285188) (lf 9224371956933029675162) (lf 94568200896536) (lf 8412490009117514285188))) (node (node (lf 1433759) (lf 3959873587) (lf 8121032745) (lf 1433759)) (node (lf 12282159251) (lf 103916399665325) (lf 2056371) (lf 12282159251)) (node (lf 123705863905425) (lf 6510223433) (lf 3293443) (lf 123705863905425)) (node (lf 468400752277372964) (lf 123709890978005) (lf 125354795368476) (lf 468400752277372964)))) (node (node (node (lf 2483101701) (lf 129205167055019) (lf 1576312652513886238) (lf 123156845821996)) (node (lf 1220629) (lf 103916265447589) (lf 59930565189677) (lf 1220629)) (node (lf 102815008792731) (lf 55531042054213) (lf 2056315) (lf 102815008792731)) (node (lf 24741763391523) (lf 414379549934518292) (lf 3326235) (lf 24741763391523))) (node (node (lf 40133852274697) (lf 1433647) (lf 141302345474209) (lf 1490998)) (node (lf 117108257235091) (lf 9076653869361651925142) (lf 7449960495) (lf 117108257235091)) (node (lf 1302559) (lf 44535120437257) (lf 8389607532) (lf 1302559)) (node (lf 125905692565667) (lf 66526963769417) (lf 3342673) (lf 125905692565667))) (node (node (lf 9887797112474236461060) (lf 401449) (lf 1062977070778040516) (lf 125359358771296)) (node (lf 7822230218758660702340) (lf 32438948806682) (lf 1007699) (lf 7822230218758660702340)) (node (lf 6509830175) (lf 5436448781) (lf 8188182622) (lf 6509830175)) (node (lf 30239724216359) (lf 68725718605909) (lf 123155503644696) (lf 30239724216359))) (node (node (lf 5435957261) (lf 3959840787) (lf 136904835899561) (lf 5435957261)) (node (lf 13745439023113) (lf 139100906021037) (lf 2023543) (lf 13745439023113)) (node (lf 1008894837821472912) (lf 123159329734800) (lf 3178761) (lf 1008894837821472912)) (node (lf 8560118009301034123428) (lf 139103053766813) (lf 94569274638376) (lf 8560118009301034123428)))) (node (node (node (lf 10000343173) (lf 1417261) (lf 1843297) (lf 138550008840236)) (node (lf 46732801122323) (lf 846777897163571364) (lf 8389500973) (lf 46732801122323)) (node (lf 981871590655615122) (lf 125908377215173) (lf 8389615675) (lf 981871590655615122)) (node (lf 24741763391493) (lf 990909030104334484) (lf 3195179) (lf 24741763391493))) (node (node (lf 84122371432581) (lf 12819243183) (lf 6778806307) (lf 116560715481146)) (node (lf 86321931657349) (lf 136901614297269) (lf 7449976937) (lf 86321931657349)) (node (lf 6375596055) (lf 128106595147973) (lf 141304224768189) (lf 6375596055)) (node (lf 125905692598437) (lf 12691900403601361141784) (lf 3318163) (lf 125905692598437))) (node (node (lf 112710479093893) (lf 97318390276241) (lf 1062977070777794724) (lf 136354743648356)) (node (lf 30238247673875) (lf 549471593488007194) (lf 679987) (lf 30238247673875)) (node (lf 53328528744465) (lf 15906513101) (lf 17249009888) (lf 53328528744465)) (node (lf 100617059360931) (lf 68725987057749) (lf 138548666662936) (lf 100617059360931))) (node (node (lf 9731940489) (lf 12148170899) (lf 7449976939) (lf 9731940489)) (node (lf 396334361072549896) (lf 139100905971869) (lf 2040055) (lf 396334361072549896)) (node (lf 2885984291) (lf 14295916691) (lf 3326221) (lf 2885984291)) (node (lf 8560118009301034107016) (lf 139103322218701) (lf 109962437656616) (lf 8560118009301034107016)))) (node (node (node (lf 11074183301) (lf 95119232770189) (lf 436900847076180048) (lf 125356405981236)) (node (lf 46730922074117) (lf 846777897163456660) (lf 130307900350637) (lf 46730922074117)) (node (lf 121506572230805) (lf 125908377182341) (lf 8255266875) (lf 121506572230805)) (node (lf 55528088969221) (lf 135254830104726) (lf 3178821) (lf 55528088969221))) (node (node (lf 110511187435657) (lf 3288719401) (lf 15772442787) (lf 125357748158536)) (node (lf 117108257235077) (lf 101716973658265) (lf 60480387940400) (lf 117108257235077)) (node (lf 14966595743) (lf 1044949476249731208) (lf 1153060609606910172) (lf 14966595743)) (node (lf 99517413499013) (lf 14967087323) (lf 3187075) (lf 99517413499013))) (node (node (lf 385041) (lf 3691421747) (lf 7047258153) (lf 138555109113976)) (node (lf 100615582834835) (lf 9224227824150620029082) (lf 2023635) (lf 100615582834835)) (node (lf 123705863954585) (lf 15906611405) (lf 3227907) (lf 123705863954585)) (node (lf 22542605918217) (lf 68725718556749) (lf 100066027552796) (lf 22542605918217))) (node (node (lf 11879456905) (lf 12550824099) (lf 15906726115) (lf 11879456905)) (node (lf 828750302635278484) (lf 1135011022429913244) (lf 8121139304) (lf 828750302635278484)) (node (lf 11208532131) (lf 51132995624981) (lf 3326223) (lf 11208532131)) (node (lf 58827026571307) (lf 121510330736797) (lf 1376296) (lf 58827026571307))))) (node (node (node (node (lf 1335443) (lf 102815948431523) (lf 1826911) (lf 102266124582956)) (node (lf 10403094675) (lf 3557179412) (lf 7315742821) (lf 10403094675)) (node (lf 32437673631771) (lf 105015575691422) (lf 140754200477880) (lf 32437673631771)) (node (lf 15235113123) (lf 414379549934632980) (lf 3195163) (lf 15235113123))) (node (node (lf 22541666164741) (lf 8707709976289488486540) (lf 141302345490653) (lf 116560447045686)) (node (lf 83418980732527781374738436) (lf 64874877435926) (lf 139104127393965) (lf 83418980732527781374738436)) (node (lf 8117414157133615939724) (lf 1630279) (lf 16846119099) (lf 8117414157133615939724)) (node (lf 99517145063587) (lf 53332287332377) (lf 3342667) (lf 99517145063587))) (node (node (lf 24740152582149) (lf 3288702993) (lf 468429893160960036) (lf 1736788)) (node (lf 117110136283269) (lf 1116994424628740264) (lf 974931) (lf 117110136283269)) (node (lf 14966579351) (lf 15705260236) (lf 8255299679) (lf 14966579351)) (node (lf 8412526037914533249156) (lf 1810525) (lf 102264782405656) (lf 8412526037914533249156))) (node (node (lf 11678236816) (lf 3691405347) (lf 7047028777) (lf 11678236816)) (node (lf 12282224791) (lf 103916399665309) (lf 1859795) (lf 12282224791)) (node (lf 725166411895472272) (lf 5436416017) (lf 3318163) (lf 725166411895472272)) (node (lf 468400752277372936) (lf 139103322218715) (lf 1277980) (lf 468400752277372936)))) (node (node (node (lf 4630585349) (lf 129205167022243) (lf 15101321435) (lf 125355869110316)) (node (lf 29138736029715) (lf 103916265447573) (lf 8389501029) (lf 29138736029715)) (node (lf 102814874558611) (lf 55531042021381) (lf 1024123) (lf 102814874558611)) (node (lf 29139809902627) (lf 120960574963908) (lf 3178789) (lf 29139809902627))) (node (node (lf 40134926082057) (lf 7449468967) (lf 1153045214564942032) (lf 136351656640566)) (node (lf 99516339626131) (lf 9076626847213796245654) (lf 909359) (lf 99516339626131)) (node (lf 2214846487) (lf 3837319128084159971396) (lf 8389607516) (lf 2214846487)) (node (lf 125906229436579) (lf 53332287234073) (lf 3211609) (lf 125906229436579))) (node (node (lf 9887797121271134789636) (lf 3288670225) (lf 1062977070778040484) (lf 1835104)) (node (lf 7822230220957683957892) (lf 67074169126954) (lf 1007667) (lf 7822230220957683957892)) (node (lf 2214830105) (lf 6241755205) (lf 7919747166) (lf 2214830105)) (node (lf 30239724199971) (lf 51133398294557) (lf 125354526933016) (lf 30239724199971))) (node (node (lf 3288473609) (lf 12282405043) (lf 128108474212521) (lf 3288473609)) (node (lf 48929945346057) (lf 139100906021021) (lf 991351) (lf 48929945346057)) (node (lf 1008894837687255184) (lf 5704933395) (lf 3326217) (lf 1008894837687255184)) (node (lf 8560081976655523119240) (lf 123709890928845) (lf 98967321215016) (lf 8560081976655523119240)))) (node (node (node (lf 13221568645) (lf 486415151055323172) (lf 53332690051161) (lf 109963242962996)) (node (lf 29139004497941) (lf 846777897163571348) (lf 68726792429645) (lf 29139004497941)) (node (lf 1286173) (lf 117111478853765) (lf 1007723) (lf 1286173)) (node (lf 55528357437477) (lf 120960574849172) (lf 3260715) (lf 55528357437477))) (node (node (lf 92919001325701) (lf 12819226795) (lf 1594332548917125154) (lf 1523770)) (node (lf 99516339658901) (lf 101717107875993) (lf 7449976913) (lf 99516339658901)) (node (lf 10805829787) (lf 110514274869385) (lf 141304224653533) (lf 10805829787)) (node (lf 99517145063557) (lf 6376104027) (lf 3342691) (lf 99517145063557))) (node (node (lf 112711552966797) (lf 97318457409680) (lf 1908841) (lf 138553766936676)) (node (lf 30238650343447) (lf 138001528610971) (lf 549504032302579762) (lf 30238650343447)) (node (lf 6509830169) (lf 14832738501) (lf 3162371) (lf 6509830169)) (node (lf 95668787273890) (lf 53332555767837) (lf 92369446043676) (lf 95668787273890))) (node (node (lf 10805715085) (lf 12550856883) (lf 7315742763) (lf 10805715085)) (node (lf 396334361072533512) (lf 139100905906333) (lf 16712130743) (lf 396334361072533512)) (node (lf 2886000675) (lf 1794259) (lf 3162383) (lf 2886000675)) (node (lf 1400875) (lf 123709890863261) (lf 116559507521576) (lf 1400875)))) (node (node (node (lf 13221666949) (lf 130303739125925) (lf 436900847076180000) (lf 1474612)) (node (lf 46732801155093) (lf 1499191) (lf 139104127639725) (lf 46732801155093)) (node (lf 103914654638229) (lf 1026937276964864197) (lf 16980599019) (lf 103914654638229)) (node (lf 55528894341157) (lf 135254024700054) (lf 3162443) (lf 55528894341157))) (node (node (lf 110512261243017) (lf 3288719401) (lf 128658163130530) (lf 1638472)) (node (lf 117110136316053) (lf 136901614280873) (lf 60480119504944) (lf 117110136316053)) (node (lf 10671579287) (lf 181426532859980) (lf 1153060609606910140) (lf 10671579287)) (node (lf 125906229502117) (lf 14832853147) (lf 3219847) (lf 125906229502117))) (node (node (lf 148437157003280) (lf 3959857203) (lf 66527500738601) (lf 148437157003280)) (node (lf 10268893331) (lf 9224227824150619963546) (lf 2023603) (lf 10268893331)) (node (lf 88521223381137) (lf 15906480269) (lf 3252619) (lf 88521223381137)) (node (lf 57727112241189) (lf 51132995575837) (lf 109961632350236) (lf 57727112241189))) (node (node (lf 11879587985) (lf 12550824083) (lf 15906726059) (lf 11879587985)) (node (lf 828746454143238280) (lf 1135011022027194524) (lf 8121139288) (lf 828746454143238280)) (node (lf 11476967587) (lf 46734814781461) (lf 3178773) (lf 11476967587)) (node (lf 32438613270563) (lf 139103053717661) (lf 136350717116456) (lf 32438613270563))))))
set_option maxRecDepth 524288 in
private def p1134919 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xea41d385f50bf213d42a885050e0e10c422b85fb06c2124412484c0806718442e8863704860ea431f80330cb103be28d854a8067196c1d386e309ea03bc01985050aa2193a019c45708d607a40cb8652805300a42f3832b02f617b42f985c30c0217fc1328099029e03c407b80d709ea07f412381fb006607fc0e78764848f012c006800f02320f5c2fc85510a0a1c1c22b870d0bf507f6123804900e204641eb85f90aa2141438384570ed617ea0bdc5d10c2202640a780f101ee00ac013817b04ce072c3b4417b81aa090c04c832b0cd6157c2ab81cd0b3a1da426a838707120f7c1e783110b46065c0fe848d042d00a62f3817b0bda17cc2fa85c304ca02640a780f101ee00a401681fb03fe1ba20fdc0d5013209942b4866b03f60b3416783bb099a14741c383df067d05ee2e88099029e03c407b8027005e00ac30486330ece099433581cb031a07fc15284c502f51dae24884c08ed313cc152476784ca07340fd8765854a130c167476389c60e423acc2070eb20d1a1e2c52707891b76194839a8b7f10e427545bd84c2098c2af44978a4e125c16e45b9821a0c0c16c45b584fa0b822d0c4e30725166e2eb819b0bc9163e12e82a6892f044c00441a38aae157c2c785a3092e068a2c6c2eb0db915a62cd85688b0b166c2c645778b3616122bac59b0ae915be2cd856e800316d400045618b7215822b2c5bf0b41156e2df855a80bf16f42bb805e8003159400045618ac200022b4c56900011c5623387148ec313cc37946dd84ee1b7238ec3ef0e391d7e27a839c82cb127c0b246b784e61ada371c2650dc519fe27b867e885f09cc21742df85be017a1e1c001078616023aec26304c206642af455b8ab60002352c08d024916de03f86a4886f000421b85690b3616da3adc20705b51d6629282da8abb042c000855d0b111d5e27c80e705591d56071839a8af711942cf43858b86066c2e7437f86fe0e121d0c0a3050d0386070841107370e6c26e83a085bf16e42bd42d985be139416c44d18336183a1bfc4d106fe111a3a9c0df07391d4607180fc8e9f118c31f474d833e064c2fd44698c7e11a42fe474b81c604023a4c08d050d1d1e23284fc8e8b132414347438a1e14ba3a0c0d107391cfe068840707391cf60d2820704451cee08781248e73143c2a545578b7a155c000473788e200fc19e4735873e0e84399c3770825169e15f829c867f169c19f4731857e1422397c27105ca0a6a396c5530a0d19fe15a867e8e5712142a1472987e60e5a351c2af055a08e43514727872613a414d4725853213a41c94723899a0e1a390c25d050919ae06b80d50cd51c7e247852c8af315e402f471d89c610c41a9838e8e37015c11445a980be16a42de85768e330d94199471786ca10922d1c5a3067d1c56126802f03d11c4e071839e8e230c3422d84488e1f0e9c0ab80f08e1b111c26883888e170e8c186838c8e13038c156470788d61412382c3a90e0700bc07b470181c60adc15645b1813e0e222d2c31b08a506560ca81e88ac716c419f85630b491bfe02b822a8dfb073415246ed89c61bb237dc2af01a203c20b2c2ed041208a20aec15d02c90cc6233836506611be607182ae8a030ecc28046f7888a132c29646f5899e13242a446f384ba0a92378c3f1072d15fe04f828a814f000405385570b7a15fa0ddc1bb063a1142207c40f06ee0e62377c0bd07251bb6189838e8b3f13bc27e45598ab2167c19f46eb84be0a121e1c5bf0ab505be1288369098105a60b4806102dd050e0a183c30825153e04f83a9050e13541c4454d8a9e130c2a646e98a360b3a373c4c9099e152a372c4ef09fd1b8e27982a68dc3133c29746dd8dba019c086830305b91b7610286dc8b43168419f46df8a1e14b236ec30105b51b6e0dc82988db307240c446d7874a13fa36ac4e307391b4e2aa85408da3081c17046cf81721b361ff86cb86e20e4209bc1370d770b74170813b0d751b2612980668d8f0bbc2a046c5858611c428546c3817203ea360c0af052d07d60f9817d03e91afe27b85088d7b09fc13e80088d7708dc03346b989e213f235bc2f303560a6a217c1ab0d65059e2178431027a059a35ac35906ae14f20d8c1b10d670bcc14a46b18aa21abe27a85048d5b13c434e44998a1e126429646ab8922112228ac5150a5d1aa618a84508d4f074c13c82ae8d4b08d4351c13b00cd1a860d382948b0709cc14a45678ace160a34fc4f50a111a4e273843b0d260e4a34ec45909f91a6e2c085878b7e161a34cc27501560a5a34bc0ad01fd16562c085bf0b291a562a8850a8d2702b400445978b1616e42cb45918b721642348c2b509ee141a347c2bf08da142a346c4f50a0d1a2e02f833f0af216fc2d0468987e60e42343c3f107211a161b8839e8d0709d405982968d030414168467f84de0ab233ec52309d519ee13a813f84e60022044c13f011203a233cc1af0386002233bc37309d519d61b883988afb02b41ba83908adb0f84297416582ca019a019c05f006615dc2de856c8ad7017c2b5857c8ce70144033467183260a12337c25f050d19b615d85068cd7000402f855b0b7e15e22afc0010abb157c2ae466984ba0a1a2ddc001067e15742dd85a282c70fc429e415b82c6056c0334667834e19960db800887b30d8c1ec84248cc70c541c7466188b2194a32fc1a70011) (q (ReplayFast.packedGroup 6 0xa1c3ae828a8f9f0dc433147cd873a0abc11c814906091f2e05f81bf0e490f6e1ed8742864310ec228844f09420c823abc3650845163e068858e81d30e7c1cc8147010a03a239ac25d0ce115c61cd839f0e6a13a40a4875680bf017c2b8804c8f930bd414b47c7895e15323e2c5170a321a2a3e1c0bd0726005c07f47c187d20e42377c3170ddd0f7e1b483de8b970f241e985ca8f7b0d943de47bf88d61aba303c2470c0d1ef61d184248f77066c3da47b986e20e3a3dbc19b0e411ed604b828a8f67028c14547b1863a007422a4703875e1c0a2cbc3d706ca0e8c2cb470382ae1c0a3d3c3e90f4d1ebe16085068f5b0fc42a885408f5713dc13782b5052e14ec2834107875e041a3d2c4a1068d1c9614c872504ea09cc3d247a981a2101c36e47a787f60d1a3d2c31d0011033e08080ff02be033a398c4710e611e8e27a86748eb709f43ad47a184fe043c16e479f89e6163a3cec38f07221e6e00f83228b4316841ab87628f33133c2a4479789f2038c342479584f209ec004479384ce09a42ad4791862a114427383928f1f143c38f478d84de0ad407a80f701a2023415786fd0392062c0f1478b85a2020c3c4c2cf05a211dc0858585067d1c1604c87048a1711ac285478788d617ca3c2c1bf038606bc3c0478389ea182a3c0c48d0bb104162f380c102091c362d985dc8be713dc2f946fd856a09bc14c459188f2135a1f0c3e10e8516261ea852e820b04142f34135880e1ce2097c12f026a107a23dc47b0b11158e13286fc895b099406b82a6847f08fc256430f8b221a2a0cec30f033a1c321f1c4ab0a910b562b183e2826304c4168417989ae05e416a452b87ba124c295477f84ea0022014c7750052170c2fb819587561b920c6c18d0abe009c0ca418d831a072c0f24033854a00cc153477d887600223bdc027033a07a225dc1e902e6079a256c4ad097516ee04885ba8b5316a41b54779893e0d1a3bbc5bd0b451dd62bd80288acb13042b283690af116ce0608008871b12b42d1434b8792107a164c29b053a09bc164434986960d241c6440d85e60bd42ec43c38946150a1c4c55b0b661032039c15500e50dbe1e180da869f146c09a854a849f017c2bc859d0ab60dbc1c38389069e0c42039c02b049e0da403947738a361dc6205854a8acb130425d83630ac91dbe28d8591895e1522014c0290bf908be28d84f304ca1b8c15286e905a2152c2a480d501ae08bc0bb83b9021607442c8858a8053196c0148658890f12ac24384ba80cb019403082588edb147c24d8542805300a4323476b812e19ba3b3c2f50a8100a62e886d5005113460c984d08ecb066c2bf4705829e1c1238cc19b05151bee17b824681cf039c1cf46d5813e1b0633786368d03064c145460983360a22014c60900521a0431646a58942126c1a34445832e1112079c26f03d2079c0c581c905320abc04680d101e51a06348861e8cd7055c0a785e28c1300a430440e781ce104c1cc4639874e02641eb83868c13182427b862c8c131744304862c8c6708e40eb46098aa2187c15a826f0c6618fc30585090c72062c30485e10532055c1d382f5011a1bec38780d1055a08e40eb8007000a032a31cc4570c3e09bc15a824d0aa207940e482af01a2193c387808d01320a5c31ac2f50bcd18ce2a882df0c9d182e23585088c13062c30d864d056a09bc0cb86b30c1917ce15a85088bc30ad413782948b97025405285ba8b8f0d94260459987920f4c19f4565895615922cbc15108491656230830d0e19162608582d48b0f00ac0aa80f6848b00bc23381e880930914024821a85070dbc1c3420389e61bf2014c0290cb107ee0608105815e0022014c029020a192c2ea863902a7027c337410584ba041431a851d0b8d041612e810502a6147430581930506025c04d81fa82a719c42e2410584ba085408282030a3a178404b82830332054a101c105042a097408b84f30a361b8c37986e905a2152c2a480d501ae07340e5847b0772042c2cb82028a3b027c143410584ba172c08283a10b81041612e82f70a360b4414381050d4900a6014865a83f71b8c06a81fa879f124438841fb83f6016c0844107805e119c38c40298052041c1e78636891b0024218c2750d810f3e17b84f30a361b8c06884f50a96101c1e786d50a850f3e27a849f094e0f3a1efc3630d150f3e1ce8377068d054e13284f30a361b8c08482a50dd2152406a805d039611ec000c0010b32080a083c029053e041a014c15300510b7e0ab82de82a7054c2e843838a960b4409a84090106042c34d80d882a718dc0a9861e85bf0e9c017846706ca1c1419983830849054e17a826509e6146c37182a50a96035406b81cd0c22146c08b824305a204141dc8127021601142c5858705be16cc015815300e60da420643bb8d020492198c14307390b36194839880530a7c014410989e6099437180330549041e3238659042a0b342e385c104ca13cc28d86e3054a0b441678549039a072c084810708f6080c2ca80d8859b18dc2f382cd0cb6053c132855106620e9c3274331813203dc0788027005600cc3b442cd89ea141c162865b05e6091e2a085450a3e1484253834683fb00bc1d783308067073401941fb84ca13cc28d86e905a2152c0ff81cf877215720bdc589021500ce0e5866a8053191c3168029006617b42e186010bfe) (ReplayFast.packedGroup 6 0x15441fc854080f308ec259407584fa148c17780cd00ee083c16d85b5021a10f402881a9000a121424d816d064a01d403c830700c614b41b6818b0306069423886af0e6e14dc09b41838e36187203cc2b90fc206940c1850880eb001402c807500f2018c18382b90fc207d40d2818388ae1fcc32685c70c7905b6066807704fa148c21e837109d5033602882ef0a4606a413e8809080215442a1848509420d7c1ac8355030613ac0c28181030e0b6c170810d02860e3c1668005000e11c439b80cd025605b42db8802830706a40c187e106e2194c0d2c6110c3e191c31f819f0e21060e0d482b90586140c1b8813784fa001400380cd025604a409b816d0286022403d839b067a0ca203bc05105de148c0d4827d000a001c1a3811107da0b842a180770306082c0c384a9034a19dc16180cc83530b9c0c441a5835211b40f64189857e1a82093c645013e173a028c2eb00a2081c09385b904aa0d7400286bd035a0b5c0c481ab0bc20aa20c4c80d091e17f2093c22705d6081c028818903b208cc2db82d9034a0954114810d024d0b660c485fc84671cf42fe41d983120bac103805105b20434252418983b60bac103805104fa167c0d5822300ca07640c484e108a5076611981d88b3f0bac00286bd040e01440d687db06ba0bac02880050d7a081c0d6848f8dee123c329422785d6001435e820700a20d1c3ac843d0a4a167c1138483046a12ca3adc4cf0549167e00286bd068e0bac02882070b6a043412a85fd06ba001435e8347090a0bac02882070b6a043412a8759087a06b413e859f0eb6062429681d90bc21f6c37b475b85d6014410380050d7a06b41ae848503161bde37b86528b3f001435e834705d6014410385b5021a09540d682d70553167c32c42a385521324151471b8e4218aa339c50f0a91114e22982da86bb001435e871b0ce6196a093c35d024d1c6e38d865a8e7f1e7c39f854a8e370bac291854305d6081c02882270a4608a413e82db046a060400286bd08020d1c25984828df313dc15d86f88b5716ac1b546f788ba1bda364c4650d71014600286bd05d6015c0288758823b081c00286bd05d61c6c3ac82d900ae043408e84a58bfa095639e82550d910476175871b0eb6138400286bd0eb2129408e84ef08bf117c329411d823a1962406c5fd0fb7187c0cd86528e370bac00286bd040e01440d6811d0cb21696329849d89de1a720d6c1ad093a08a22d0c24d0bdd14162a98504894b06b425285a4823b0dc408e445b901e116c2fd449d893a16822c6c63d0f6e1892028c207000a1af4175827d00ae01441a3843d0b6a14940a0858d060e14b411d8221090519ce25387788b4312941a3411d800a1af413e811d10160d1c21e852509ea13aa229c235060d0b5e2fe845d0ca5047610380050d7a0bac13e85a1023a06b421d852d05ae0c6c1a3849d0b6a08a40a0867285af10ec0d6838f08a60ff424e8346823b168410380050d7a0bac12b82d7071e0ff408e85b5068d0b5e10382eb04fa0014191835906ae0d6c38d8227030216dc11a812705ae050427584f7060d168610380050d7a0bac3ad87590a4616841fe808d017203141c7830906b20c6c38d818b034a1f6c30085d50e2a19023edc80d0bea17ec22d87da901b2034407c45d08ce18f2406c7db05161872405c31307fa0e3a061c31701860e4a404c53f06ba150203bc125025201dc02c48078dc20a1a368c271052d16f605085bc8d7b0bac08885270d7a1b42386c09f070d067604e819c850702441414155853a0a54139870c81eb055401580f4887310e435445b58a4a16d23a9c52702220b7239dc3790ea50e5605582e702c21cea04dc28b050a026c1ca4237828a0aac0c48237060920160cc818f0abd1ff63fe8390900701ec0f743c582220f12226c4e708990c3e279830e8f1b13dc3c64321800a0c823bac1db0ee9039e27c80e68eb309f43ac46bf85721afa089c52702251c4e27c8712826f018409b4801817606dc14c44db89b611ac354473384120b8224bc4df057e0a621f7c31507250f9624f853e844b071414d421387ca0fbc1a3421182921cca089c11304fe001c0018345092e084417041f189b6113a03ec2130449010603e804103e10e6627483988fff0d041de879c87970bac0878128872b122c1e54145855e0514155431d86ea199c2748298837706ec18e839508721ff61fe83eb068d14c61e3853084af0e4c1c88357064507b60f6807d04ad0e560dd80c309ce0e523fdc4950dbd0db61aa836c8b4f169c3bfc297034e06dc3bf46a184e61a82060c0c10fe91fe600480af0bc91fde291827105d20b723fac1b70b4d0c961ac83248fe7092430747f1872202cc0044211846e08423f7c47f04211dc627987710af1071e0018007038d01f60f6807d03e1160e1b883f10f3914b611b8239031114460d7858289171444245852c8a270d9420e43d187a2144a09cc103027203fa22fc45f09f91fb61f886ca8fd7024c14343d587aa1d0a3f4c3290fc91f9e074842707211f961b884f50f461a14074814707221f8e1de84128fc313d43e847df88da14223eec4dd0725144e289852e879714bc29683510796168a3edc48f089119b627b866c8fb30a2c142809b813616f23ebc6e10a391f560cd844889131224288852c8fa712bc345c4ab0d151f4623885088ebb))) (q (ReplayFast.packedGroup 6 0xa9a1c0c381088d172e31087350c2504a605a81288733137c1cc4461815211822e3c2710ab206922cec2c10b2905660518668829b05340ac43238a461b4a00dc01b0645118613f84608b2b09c40d2457785ce1b42230c0df072d0dfe230837e825f0f1c09780d889c304ec18344c9822215da201c2710cf90d7e251841080b304ac2a1835f00b10efe029812b0246008c1df840287430f54318439786f2138219dc25700420e4a19cc3390651037613782b7015a03740ea40ad807e00dc05f8299034e06e405641d5817e0a64400865e81bb02ac06e80fe807b00f40ea82b709ee0e820ecc3290f2d075632784f9007a0adc07181d5007e1a9c0ec82ab8b2a19620ecc0e306e21a5c26441d5807a0adc19485c6807b16e427b82bb0a0e00f42a94145837a06ac056c1d904ad00f62dc80ad007a06b427b82bb04de17cc05f87ab034a0a641cb839100420dd4004817d028a0aac18281d700c6040c19d8042807b16e405681ad007a07542f982bb01c6172c33f833903ae04020eac5b90652172a01ec2bb007902b62dc866d015a154a0c2c65707b61792067c4e30a4a1ff2056c5b903aa0aec07183710b3a1f0c05680cf030907562dc81d5057613dc39641d58b720aec01e81d50c6e0234337861e8b9713dc15d85c781c615c22dec051001116e61d286588b6b0f6c32d45958dae191a1d2c7470bf90b661728614855b0e94372421d843a098c3f541d589f2038c2b8807b01fe16d4194418589f2038c1b887950f9a0ab2067c27709f2038c1b882d90012061433e403d84ee13e407185710b2a0b641568329000e00140ea817d0606019c01e80cf0b6f0ba414a45b580721e5203dc4f901c603fc07e807b0d451676071859c8b3f066c375459d89f21a141b88329073a0e441c983bd066e104c09e80fa869710241a541d78276075c182459584ee0b6431982ac8823148c208458987b6192a2bbc3ed024910d60de8008814f0204053421d900a0874142443380a600221bfc30d03360dfa02ac05502550dfe223837f0b2a10cc21a85ca86ff0c341bf870a8ad7053420f4559815602ec00445578dce19c229ec6eb0c6d04c6098878a836f0a640db825686630ad4396427b89861622045c27b06f20394198808a8a5b0314366451d8166031c00444e1821e022a264c0e30f86002201ac0b5006a057c07d40d389de034a201c357080510a6279863088230bb429f41eb816a02a400441d780c605aa01ec03d00cd034e22981d70cb213b420880d301c60ae43f086bf0a0e0ca4389839b09d210a437c81eb0201104615c84ed01a60e8607185710a120d562388328864b1ee428f85210635075e32c851d0a5a138406984c909da038c32d85fd064a194c3c183290f2e1c4c1cd864709d210441d083550df20ab42f381930472075c3088051060914b628e855109c21a32069c0d30ba1147628e82810bfa1f6c1aa451d89c2034c27685d101c61e0c1948570859b0dc416644e181a60aec2e84463812a201222cc46308b218f216ec2ef05b913461b8880a898b1ee418dc31b068d12ce21d84ea89630fc43e744a5825a104a247c1930e29120e1f8812688ef1b640f3447382ae108a226c74d09a217b2225c44b0a790f9618a844d0cc50b3617b83ff0a86007c1c784a70645093e1f987ce81a713bc0698658803f0e3c00f8390824f0e3c1c886b50f35034e279812701a6093c31340d381a613b42fe83e505720b34145878f0cb50b3632781270c8e0e9c06985fd057213b41f284c70fc20b3431f4127824e114e279862c824f049c069837109da114c19585fd06520ae43d1868d077a109c07344538bfa18fc15c87d087cb17f432982b90fbd0f161bb83c486db1314248845d08890c4628f83e483c3020c085869b01b5034e18880d303c2049e264812683c3130c1e3852e824f1d2436540d38cb6049c06982310c9e15440f084530ca60db423981930bce184417b84a30a89114e22981e1811a027c0f0436d89920a22093c4c9024e0db423985eb07e614743254453899218221b6c3f908e6179a188c647049f027c3a2412781a6132432884730bc60ffc28e864281a7034c1d38647024e093c23985e707fe196a127c0d3075e0dc431f86630722023414084c90fb60a22093c0eb049e0db41e384c9050a0a1c0cd8126849f034c1d383af0c8e18fc11fc3710e860f1c331423189de1962069c0d308a60d5414087db0c8e07841b8808d0cc61c0c31f41e18d96191a093c08d0d96049a069c24d02ae027c1aa818f0332066c263848307a60f242d8870301e203dc2c3831103c207742ce85590aae034c12784b1046211dc11f4483898e1c32229c4c7078e1c3422944738992025c143445386aa063c0cc8157078e0db42648287011e109420f856906c6102432d8647067e11cc3d3436d898614ba1aac4c905090c96261871e85b309dc15742cd861a16c2145c5510a0d06b617a81ac84ab028c337423b89f209dc380412980a604a2119c5770b31089e2428218843b16f414541ad816e06b2107c5230a8507d61e3874283db06bc0e181d986ea00220d6c26f05660a5a0d4c4f90e1106961748296830706fc397415982b215aa0b6c21d024504de132876880f3100403bc3ed068d01d632d84f50a460bbc13e80750a86100403b843d041e120c03c82da80eb148c1778075019b) (q (ReplayFast.packedGroup 6 0x24e2358455089e0c643be4081862a1c9c0f68392807b02f434940118022193a011c3730f810046011800f002200f415e80bf06e20e4c1c8809306ae02040908405077a02aa040c29d0d061a84332403d807a003c00882c3099500f6008803d0c4604e4310403d80460dc401e8011001e03ac056825d0102197428783db0bd202e41c1838b0e7e1e7c31b803f09be136406883910d86057c090811b0d7502061b880df007e020427f812d0a1e02ea096c5e701720dc41c983150d5a195a06fc0df07b613fc1d6864081bf179c05c84ff075a0aac32040ad8c620dc41b040a1817e07541ba80a080230044011800f017e0dc41c883e9012602b4055c0ab01be09cc1cc80090dde0ca206fc2bd03a902b609e841281430a640dc81b681270af405f810301fa00dc05680df027d004630f8023001e0044161801785ba0dc427a87e10f461a143ef814708260d041f4879c802300441c0802301d61b3c09785e90de61e7c068837106f61c843348173011a024c05083910ab60fa42c085af01b20ed4096832b002d04be01186cf06e20e042f386f30e4219a40b9808d012602841c883e90f3e034400780eb0102156c01f85810dba129406c40118702008c07583710d9e13fc2f486f30f3e1c84334817300220234049855b0722160409740238046191a09cc50f0dca02ee29784170e71008e1cf81430512050c011839f07aa003c16184f50fbe0e840ac85eb0cae0a1417582108047008c0078143073e0f5405d402382860e840ac83d502860e7c00783a107460b0c27a87df0cae17ac0758285078611841ae81eb001200dc02981b3077e04e4011815f00ce0c7c12983590dfd0a161428614874300f41d043a38aa61b1205dc2c30176188a1cfc14307aa0e6e156865c8287050c32342dd86aa1a7a0a1c00f0746050c16187e10b2e18fa0a1c38102860b742f382f50c3d0b7610882ef0bcd084607583c283df1f842ef41438746003c16181430177062434c800901761fd20a1c381028605ae0ac861e8287187c1c080eb0786003c1d183810bce0b0c27a850906aa163c291839f073613a40a1821105b9020607581170de607243cf87210cd21ae40688081031600440b9808d08ae03ec2ad81ef0b0201fc06c812d02d50e8e1d18646878718dc1c1c51b04ba0e0c3cf43a3855a196219bc40b0ad50a160cf87208447062c39041c1857a1a842ac877f0539047615e81b9052903fe17784c8819f06d40f840ab857a02ac06f80ff007e1b72053c5dd00ca0bd4218866680cb177417a843102a9003e007864e804313d43658393062a0ca43d1839f028e1f8a00bc4130db9003e01080170b72003c300850f007a17c41b884f503821cfc2f740218b72005c144803d002e0084053800f06f603ac3cf8761039616d403240a78c620f6c2ee406584ba0a143348199014d008600780b90b721b2c1f583fd06e213d400b803d066e0e8c01086370a361cfa010c0b906e20e4c23082eb023a002402983470042033c1048229044611f403284eb0826111a1d1c25d0e7e143c3388614866f0f1c3a18630822b0b6c08a82e080c30d6425440178b72003c00b804389ea0dc405f82c10f5e1b2c1c9853b053a1a0c14b8021027d005e30f803d001e16e431684f506e21e7c33480d1011a0e7c1ce86cb07260ef42098061027a03ec00b8337008509f613e867c87170a9c3d4873886ff018c1834377811a19a21b0c3db0bba02e4155c1f5072106961b080070b8d052e3e987c50a9100d62a6854b0a321f4a007c5fd055600d41c0800f0b120f5c3a1865a801f191c00781590c3e05440ac83d70f7a054412684f50582142422b84070e76111c160863f0296194c24381a5083613042488611061f10bc21a86b2834b102c20483d9084a0da41ef830f039a1d6a007c64702b20f5c0a880eb049a15342a5841f084212ac25c84cd0a3614641d1836906c618dc30f82c104e20ba40d28295011a062c1c581e9001e0cfc2b7803086c3148c13882e90b8e0a540c0817f09d60b6c1708377022b050408a41c18582132a01ac5e70c8e00d40e0428989ea154c09141c187aa196a091c1230a0d059632d80778f1e194a01ac64705560e0403b803509ea101c223861f029b02dc16087c882971e0c091c2c10c3d00d603b8381006a03be31b851b0a9200e628d825d0ce21bac10184ab031e066437182d1059e00060418000806b097433882ab09ea11840e0846104ba19c416b86110ca6014400480ef0c7e00e405a824d0a460bbc2058409080e1e7c379844701a2073401a80fb0d76046c395856481df0e8c1bf407780ee03ba088c2f505ee180a03bc2ab00ee187c05b859c80ef044415540578a460bbc054827f021e1e841708209040a1384091812500ae01da094c27f021e1ccc1a3411188c20f0c08882890ca50446281814d00a2118431f80090a460bbc0a583c70a8604a4253849f02220d1a0a5c03900a602d4177841f083a052c1b08165025505363ab87c70a9a12ac289814d0b3107060e086108787140c0e0c0510012148c17781c10785140e2ab8610899713d43964381807a18b2144c19b08ba152c37384cb07020a2210fc52305de082410f80790a8503be077863682cb01e4081849f02ca10440108503067915de05b82c10aed070603c81c100a60592304c7990549111e12d84e90e82) (ReplayFast.packedGroup 6 0x3540e581dd01ee0194212837d0b2202b2032c56107be162c23d405d8176013431b851b011a0e9c2c3814707920f4c06f404d809a02ec1d3801d031609c414d808d0b0e01bc05d8035074e00740c58271053602342c3804d056a051c1eb85dd015e0172026c0bb074e00d415a83d5003a062c31880650c6e146c13284ad009a023414d806b06fa02b426b84790a9101ae27a8157083e101c223404d82ae0e9c1a5804c80cb0f5401a80bb056a18c40ab83a7069600740c5827105360234026c58700be0f4c026403580220f540488637013a01ac016801d0316196c01a85e1045e019201ac3d5013a004403580350cb501ae2ea85c3027e17040a883d700d50276048863707aa007405d8157074e00b404e80a7004e0d2c027c6350ee6146c2f58631009e0bc413286e3026e185416880d503be06340bd40a7812202ec04e8637005a00740c58295053a09d413981550b660e9c046858700220dec065800b021102761d383d5003a062c008837b0bc21bf40468587028e0f1c3ba811f02d102461ea801d031600441388091052a175403cc2e700f1024613885b680bf0e9c02f401d86f60f5400e4079805a17aa035c7e10f7a172202fc587028d007600e865a809b0e9c013804c809f092c11e805a804f0274013404d8066016c267826904ce15242af838c808f0de4072839c803b193c0a180bb003a00d60168634804b0bd4012802d87ae01e2012c2ad0bd1007602380bb028600b40ab83a7003a02641eb804c803b055c1d3801d0c6e146c3b9834b004a0a7c09c808d01e2078416882d309aa09b410083870466036a012c157074e0d2c28d85490ee61dbc08d84ab004a1a2c2c3822f0be20afc0534025874e055c08d8249013a02b4060842500be12dc10d401d809e023400e829f04e2148c0ab83a7049203dc01280350182161c03583c70362150c242816f0432115c0fb82e102820c1c11c82350bfa0afc0f9403582ae0e9c0468034803b013c0468523042a055c1d380f101a201740608587078e150c044801d0be101760ab83a7011a03c40a3805d01130624082405d8a460f1c2a180d10c5a007613884f7056a1784157801d02fa0714004849b0942044c1a3404f8272013c31683a702ae165415f82710536148c12480f10696034406b806f00ba03042c383c70bae150c1cb84850cf20b5c2b2406f82ae0e9c01ac0f101ae046c1a5852301720f1c2a184850069016e01981b3099e1dc2027c091013a165415f852302ae0e9c124804f00b60f1c1be8543090a01bc1b4816f097a108c25585470bfa00ac07a845d03c60a840e5843709ad01be02d83a702ae046c1a5816c80b70e9c0ab811b0696030419b85fd01da052a027c1390c5900b602380bb028600440378089009e146c02d83d702ae0e9c2a484ab005a02b61e483d307ae0274048837d0b32168c2af858504d6042c0bc404f8c6e0f5c0ab83a704a2013c016c0f70b0e00b405685fc809f0f1c291854304e20f4c1eb808d013a024409c813d053605642fe802b00e6078c02781cb0abe15ca044c0110176050c023806f07920f4c0f681d5078e18dc2918543090a0f5c0ab83a7011203c40de83c907a60f5c0db86050bba02be02881fa811309c427b82b502721784044801d0f0a02bc12680f101a20abc0e4817d03ca11743fc40af8bae17b405785bc83db004405d8143008e01bc1e483d3011a06f40eac51b01bd06f609c83c907a60f5c1e386370a4609c42a1829b090a05640b6c16d054e06de06b803482db133c06f41598c0a177435b8221037a0f2c004406f80de0e9c0ab80c186d21092056c2bf031207bc060848c811304f415f81890bc2056400e878080df055c0378637074e146c2a584090236037a037c157074e0224056816d00de03da0b6c089015a051e0ab80b9874e10941a581d4815b09c40468297057e0a6c04c852302ae0e9c20f8407049a17b42eb86b7037a02e40a380ac8113055c1d38337084a0da41d38425069609c429181d5011a026404e816d02720a5c14d87f705b60afc044817f036e07b40d980ed0af107b613885ed0bae06f41cb800883ab0e9c391834901bd05b61d3834b04e2023404c8139052e0a6c15f816d0236052a0b6c08d0a4608b418384e102820b840db80ed0bda05b42eb40ed839a078c07682a2836f181410f85dc83671e4c01941b18a4609c416d854303ee089a0afc5410a46181a0acc26f056206c2023c6d7008e17a41eb80bb00f30264038c157074e013639180f706960cdc212811b0a9201c43e94047828602ec2aa82ad00f2184c124811702ae0e9c1a5811b009a0f1c3b381290a8a143431b8485008e037a026c3a702ae046c1a58249066e10941b4814b01be14342668517050614fc1c3833f090a02742ba8569009a07e410c4079848e0c4403c40478436085c023806b040207fc2dd80f6828f0fb41e241438026187a045c4f9011504fe17a813d05ea06240fd413d857e169a09cc26f056a0a5a097c5cd0dae174a096c56f0b5904a629186c681bf152406f854a804f009c07b4121900e0a1c1e687768027191c32780bb074e027c14384cf09aa097413082630a9616c42bf870f0816004c1b7411b87a60d8c21240358fa6052c01a8241083212f206fc40b0fa502f615c87e0817700442e840b98802129c2a140ad82520022055c3c70645)))) (q (q (ReplayFast.packedGroup 6 0x116a00dc35b003500ee05380ad0ba20adc00580a306060c04033815d00761d2a056c00d0cb211942fe40a98c2618841598026814f003427e8658812b02541318286813f1a942a14055841608340f5800900aa0d1a035c65b0a1e027c026405380a21d4c16d87a1040a0824004815b068e014c035402d857a00b2051c23b0ba1027e36f8549096a13f204ec3ab09fd01c63a3804d801a1962025c43302550036006804b08da002c358809d00e2027c02686690c590136006804d009501c6006804b00e20afc30f40718cb6187c1f080710c22009624a8024813b196c006804b08da174416187fb0dbe1f7c3088485019d013615c804c80f31544347404b8ca6012c0b2800d001601e435884710c7d01e603c800b001a154434682c30ba101e6186854e8097059430f800b0aa2003415f868c806711c434a40258dbe196a001c523014e0094174853f0a8220241f38002801b00342fe40258a460bb42088079093e02742a0400d801600342a880330f7e012c01280490c6d0096006804b004a002c2a880a701330a043ed806f8f6a179a025c00d0016009416b80990c6e002c30f8653009602b428d824d0c5a099410186e905a204dc371877b090e05dc000404b801610540cb82430a3612442a484af0a96086c22281e909820d34269806f02660b42012c00d0016154401980250e0e11ac28584f70ba20b0430f862d04ba19c430884a3044607c2012c00d001600cc0548637004a01262cf8652804b1544195861f0ca6012c0518049004902a62a880a70132194c2f3819b0f65009630885d10f5e0b0426f802481470334272814d0ba1012e17a804b05e61842025c6530093179c20a8031832e090c22e84910092086c0f484c100960d34018812d06d502662a88523014e02642a0853f10120f9c05180a90ef2000e254847f0005028e10a84a908fe187c001c27105c204540018007010e089204cc2e90c3d00ce31f800b001a00cc051806d8aa201b436a80a706be1c1424785d880db1c543828193089a166c1fc82f702a6057a019c0a300160034019861f0c7e154403687050bce0fe4066876d0a8a14843d2406d85ea1c142f340338066185c126863d101e028c005800d0aa2105405786250ef601b431b851b04ca12b409b86e30a960b440e580d507720e22036c24d082a148c17480a70a8214fc2ef83c7090a053c04c84c1023201b41a681b30b5502be005800d015b15443484033901e028c006800b015600cc057861c80670034019800b0aa21c142f283f905ea04a4066863709c61434371854b01a2101c3af407987ea129c2a24033861a00bc1d4819d066600cc03c40ab805e0ea440780ad0c3a18ac27b82b5015502b640780af015a093401785510e0a17741fc82f5019a151428f8521068e07a425381970c0902be2a885a1005e1c142ed83f903d2065c3018111048d02b640782b509ee00bc1d480ab849a03ca051c00b001a154405580a30ba219b400585510c5a0974338861106be03ba051c551015a19b42c680ad101e154433680af04ba1edc338860f0e4219a4051859b07f21bea057c62b03360c3437586370faa0f3c24284110c0902b640785510b92173c1c286eb0c6e0c343ea83cf090a10442e240ab801a1744005855109ea048a054c6030596148c208815f1012127c04e40a787f204a204ec3e7068d00ce126845d0ef60ea4017830d066612dc1b386f5006501e622e830d06ce110c269803280bf0b3c0bb81d0801b196c2fe850f00be003403c82bb0c3e174404f86730afe12ac0cc852b024102461158229040a0962037c02b005e16a2006c50f056a18b42b6850f0f1e1b7c3298493092a184429783cd00de003431b406f8bce0144082818280bf196c2fe805f00de01e6287862d0c3e097433986df0956124c29783cd0e420a1c23185a280df143c2b6878f0ca601bc038c5e7037e0bc414e85110209017e2fe805f09ee196c287856d00ca187c04f87650ca6182c31f87150fae06641ee8489024101962f3806505e201be3fd861080cb178409c8105035e06ac32984990c21017e2fe865b00be002c2e8861f07c2179c0b080650ea101ae1fb812a80cb023405a80a900121a0430880510d81017e27d805f009e059202fc5d109f600d202ec4f50fbd013e32c87870c7d013627b87de806b00d4005865909ee0a2c32d403586560ca409a8754805b09bc27c80e300f61a9c2ac402785e600962178559052d007617482d88017002c327400d84ca04c4371400b80160dec0a1400b87aa009c01a839b004a0ab400e818b001a009c01a8011053609c412d82c9053a0ac40ab83a70cf618bc31b800b0a3600b425682a7054a0b441a5817301aa1572006c3d5004e00d41cd804d004a0032026c3a709fd0036027808d003a009c01a804d02ae0e9c2ff85e903f605c435082b10c5e01c41e483d301e203dc06a800d0abe168c28b83e2809f00b401a404d806a009c1ea839b004a007401380350022076c1d3818b059202342c3805f07920f4c02681d50c6d013600e8027006a00440c583d50736076c164808d0156017a01ac011025e009e01a82bf0bfa02ec1d38157006a0ad41ea801d009a009c1a5805d0c6e00b4027405d85d201e2026c0bb074e055c01a82b5003a062c02686370a3600b402e829b04b618b425686e30ac604dc2a480270696) (q (ReplayFast.packedGroup 6 0xbbc04485430f7209f421e8060811f00dc069800d0c8a17dc0cd80b0804b009432c407b803218da02fc0a10f6901760cb809e809f13d428240258cb600940268165001e03ac01fc7e9065200fa00cc76b003100fe27b83710d0a1e8c07380e5077a0f0400f80090f2a12ca012c165009a009423686bf001e03ac194837109ea1e8c3f386ae804b0094007804f007e18da00cc25f01a6143c16887390cde1b7c28a81330772023c00c403f84be034c287803f022e17f4375818f03320b4439c866f02660ee4047855c809f01340b2802500f60ca413b84f7007e0fcc02f804e807f17f401f85e6809f0dc420785bf098900960b280250c3e0afc02e4025809a009431b804f065218b437180d109ea1a12027c0250c3e17f40b282b50be6115c27b826f009a003c3fd8611037e013c06380b3001210ec05781c90c7e00bc12681e6804b01340b2800f004a187a05cc7fb0bd900962fe8271049a009431f8611005e119c0df8183018e02cc0048207087611da05bc27b0c5102d63ec8805011e1d72058c00b049a091431d40a9814e17ac1f9805106e20222053c0970cd10256007853d0f6a17ac1b88075012902260448390814b0c243dc40a1832206840cf8097050e1b7c24583d104c6068a04fc24303d1027600f87f0812b0fcc3448089803e01c6058800880ab13dc198404b86e21e8c3ff80e6807b0c5423786a9007a1e42007c00f0cb100fe28780d30dbe14bc1e8854906a211d410e85a2801f015401f800f0ba201c430f80d30022020c035804a8107187c32d807b804e18b2038c4f70576182c0ec404b8652012a035c3f10aa21c1c26e866280bf138c292852706360e3a02ac0550ca501661f88371024d015603b800f0ba200fc30f80d30022015416180330cb5014e19384070f4500ce2a883f10066014c1454055801e174401f861f00ee034c008805500b218042f8805f06ee01961f8855100461bc43b186b50ef2058a02fc44d0e4101663db862c80ab034c008866d0aa2196a029c4dd09b2049a025c55109ea1a343f680f90d0900fe01f804381a60034323403f801e00de0058618806b00d41b887ed09ea1ac41aa80e8806b13dc15c828b002d009e27a850f06e202d2007c00f004e1962018c45d032e1aaa013c2c10ba1003e00580350ba2003c324862f017e13cc0088415006e197402583f10bd215f41c884e9063a0a6401385ff0cf2184c32a824308ba015c01840378ba2002c0078649017e00d431784f30f1e1954392867906ea15f41c983c7062a1b841c5400f8ba200d4026800f006e114c0084037817e00dc2fe87df0372125a01bc5fd017e0c741c88037020610b43d786c509be028201bc03f006e095a007c5d1009a00d40ed805300aa003c021842880ab02fc02a865a80af12440cb844903d20cb426040558516137434340538ba2013405f80770e4a1f2c0e181af0c22002424a85310af9013e05c8298809b002c323404b818a0ffc17a839109d20a5a01ac26f0016174401a86468073060428e4035817e01ea00cc3510f11002e00581950032196400680d30c3d00660058195003100b61178636803300d432c802d0032002c27b82b5051600e408b82f5027202242fe40398cd60ad42fe864f0bce1f841d383d70e2e18fa016c57b005a00d6229804c805b00b4118800b013a1964016c26f0016006427b800d056a131c145864f05be18fc3c186530c720db42f38611081a10c4187401980d6034c30f801908a601aa00cc06b09de196403584c30cb615b4032400b8016034c30f800b08a6002c27786590016174415980350ba2002c27784f301a60064310862f056600b402540198016034c30f800b08a61744160800b003200e201ac4ed006a06b40d2403589da0a2c13781ad01c606a42f980a703ae00d2025c659007309bc27681a901c61be411c87af0be60c142a9813b01c200d619c8100805b196400cc5770bce130c2b6865a80170064005805f009d002e00c8071005a01ac006800b06f600d402785d10bce13f40b083f9012a187c3cf80d104ba115c1778721050e062c046812501fa03ec08782c7006e00fc22c8321001100d631785d30bd205841fc82ef006a00e4309825d05de148c3908287033e023432a80ff013d00e6177804a803315ec027801900e201ac006800b0c6e174c2f482650a3605841fc854900720bd405b83ba803301c4016800b00d60034027857b0ba617a40b083f905de00642e5804b80ae01440f5804a80330bbc1fc81610a4609c41ca80b700320b6c2a180ff0536014c02a817f0fdd0066177852304e202dc2a1812b0536049400c8221021a0dfc02c4071814a013c038805f8c6e099428d86e30ede017c1a785930ace0b4404180d880bf099428d805f026d00e600680390c410296035804d09fa013c0b5809588ca09c417485d10bfa0474330404f805a18b201dc4af039a182201ac5ff0ba60704310402d8ba200b401d804f012a18dc28d825f0cde1bac2a582cf05a202940ba8034809f01ac2f381ad0c3d00d609981ce805b174401d80350c6e00b412a861e806b0e9401d800d0c6e17fc12a85d100161054035800d0c420acc13780350152013c0188654817306fc0a240b581a61cfa029c2eb00a502be13c8236815b034c27f40a1857a0282053c4f90ae1028e23583e4808f13e402340678656) (ReplayFast.packedGroup 6 0x7e1d883b30c9e12c431f401d803a179c04b800b0c8e02b440383b3078e1f3c31f401d8016191c06984ff0766093c31f400189f6000200dc26f05621b6a00cc6e5000900561ba808b07e20272009c0d30d39003e1d885d0801b1274002c0010cb1000e18a846f037211440028790800300040078003001a004c27a87310c3e0054334808d012e1b342f340158002000c05e862c80270004001800d09ea02f43988082801b000c27a80010e62007a001c0030bf9001621d851c8007000400780eb001a013400287e50006004c16287830d3e0cd43dc83ff0132187a009c001001a01341b8800300261e0c3df87cf00420a4429b80b30125004e007800d009a0014327845306e213d400980150c6e146c014401585ae114c126862d0ca61dec01d805b00d200ac039816f00ba07a402284850c22062c04840058bfa01341b884f500020034001800508d61efc3e7802107f60fa429b85330f620d1c3ca85be800b003c00680010006013427a801301d6005400286370092187a002c37104ee19f400283ff09a2083c044847d00a212a2002c2770a46006421f8007000a061c06480230229006613b8345090204541708087011500560098003009a13d40008691056a178413781390d06031c0048371030213ac28f85210a661bb41a3400d8006004c000804d07e21eb4271851f0a420e3c18983468007196c00780eb001a000400a800309960b141b8801b0186007401285ef0bf6034c24c8739003217b4203863700a2011c00440258e860f1c365808d0ca61c6430f401b8036005400e80008037003c00a800d0a1e009400d85db0bc6166c04d4025830a193200ec5530f7d003600a801d001a03140fa86ca803b179c00dc3db0c9d003600a8055001a191a00ac001001e03ac00e802500360dc423587830f7e0c543e7824f058a0e4c213842b008e0cf400a80c8803700941bd801d005e17f4069801a804b007400fc043006d00760008013009a01dc23587830f9e020410982910871006e20a800f0dbe12243a18493004a0b541db87388027000400780eb0036007427a801f08e21cc4357800b0a6a14e429d801301461b2c3dc8371011a0c5c30f86c105de0324003827f010e0214275839d087e0d14240841302920b8a00fc001003a006c013800b0026007c00e8027005a18dc30f86530b3e17f2016c00f005a187a00fc01f0f7d009e27a801d05d218dc28d8027009a0dc422980298a96101c1ce80d10dc618b2013c01d05d2006c00780eb05ea05a417980010a5217cc348846b0a7600c4014401f8a7214ec051400d801a13cc05b401d803600042a987bf00020074238801b009d007601c801f003a187a00dc001004e15443df8027001e03ac01980350066009c007801b005a019431b402d85da0bbc226806e804f006c1408001006600fc013802d08e20bec17e81b507e61aa42738662805b00b4000803300360a0401f8027017a18c4007804b01520bfa025c31508e206ec394807500e100b60008033047e009e0138657003600cc01f8095033e185400080bd0c62076c00780a9014e00b2013c001006600fc05e81db001e006c03d87fb00960bac01380a70f6a02843154027804e1772025c0270c0900fe32d8033000208fc00d80398cb6003c03d80390bf6017c2eb82eb017100e63c786df0ff6124c307802505d61792019c0430035009624483d1016a168a00dc61f009a000401283f100d6006c17980318c22194c2fe80a50061009602680250c3d00be311878f0c3900960008025062a00bc14682930fba182a017c46b09b61e44147860a804b007400fc6370cb6146c38f8652803b0b9400b801d0f1e183a00bc7fb0cb5000632c8025001e03ac000804d006a005c15c87e880370afc03c803280030004012800f01d6013401f85510d620fc43dc83250895000e00580128003000400780250006002c2fb85f50bf20ebc0ab84f500ce0d9423984070cea1c5c19383c7014a0cba001c0eb0aa2006c2f780d3001a000c2fb401b89ea0a2c2a8808f056a17dc2f884f30019004e30c80d30025000e02c801a8003003c0128003007218dc000801f005e185c2cf863c805f012c366808d0e06186c2cf864c8003203c00f863f005e14b433580eb049a00041d781fd0f1a0c9c3f24001849a00bc0f4818b0c9a015c306800105e61784314403989ea00e400f8061015e012e335804b075e07f402987568097027c30d403989ea03ac00f83710806012c01c833a80970ba42f087e8803f203c05d802f00160934322864302ae0ebc1b2810703d21d5c25f830b0882102c204816f0fa5000e27a8025001e03ac2a8828b000618dc02582c5053e01b400dc3710fda160c1f88127003e0e3c1a1871d06b2006c1a98545023e03240b382f9000e071c031807f00f901b605880bb00da02aa025c4f50516154415a804b011f0dc43f6858307e20e3c14783590a89012e005880f0176189c322800184ca146c101824d005e015c37186e905a21dec25d84870001000e2a880eb0006012c04740bb801618ea001c5510005004e0098618816318642cf864480cb19bc375808d00ca1132057c6170c7a1eec2ef40598aa2148c02c406186e2148c1ff82cd00c1012e2918371015e1a3416283290095027e033824d013d02be2a88482813f00bc0f4819b0b36193404b870280c3))) (q (ReplayFast.packedGroup 3 0x1984001874e8013000432c80070d9218b2003c0010cb213bc004800b0c8e02cc1ba8007003613f41f78468800f002400586470166001c00a816480130134000865909de006406380bf0012008c15881a703a60094001869d0ca500962e8863f0082115c28040238002196400c80c7001213bc2fe80230b4a10ec27e84570d5211a2011c4ef0cf2117a00cc0010cb213bc13780190ba20acc14c80dd0cf2117c2fe4019801e193c00c87ed0cb50066000865900320ecc31f837107260c5403b400f8002196420a800f003100461b88022801f13bc3278011001d008e27d82a90cc61d3a010c74f08ca17f433081b50079) (q (ReplayFast.packedGroup 2 0x602680050006187c003800080130134002800f0c9e0fc400680110ca5001e069802109f90006001861f0002196400380130ca5001e0008659000e000c30f800f0c9e196c00e85d0800f0134001861f0002196406984fd09fe17440008659003e1982001c0010cb2001c31684f10016191c00485fd09fa) (ReplayFast.packedGroup 0 0x43088009002d)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1134919 : (runProg 6 (evenMask 217) (s1134919,get4 s1134919 0) p1134919).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h31 h32 h43 h51 h56 h58 h63 h107 h108 h115 h122 h160
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u160 := posOk (f:=f) (i:=160) ((endpointIff z 31 (by decide)).mpr h160)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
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
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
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
  have u3 := (R (R Z3929 u51 51) u115 115)
  have u67 := (R (R Z3930 u51 51) u115 115)
  have u33 := (R (R Z4093 u51 51) u115 115)
  have u97 := (R (R Z4094 u51 51) u115 115)
  have u39 := (R (R Z4122 u51 51) u115 115)
  have u103 := (R (R Z4123 u51 51) u115 115)
  have u136 := (R Z3395 u211 211)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3510 u209 209)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have good : Claims4 f s1134919 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1032,Z2375,Z3997⟩,⟨(R u1 Z389 1),Z1288,(R u101 Z2745 101),(R u1 Z389 1)⟩,⟨(R Z597 u108 108),Z1590,(R (R (R (R Z3078 u28 28) u58 58) u64 64) u188 188),(R Z597 u108 108)⟩,⟨(R u65 Z847 65),Z2132,Z3424,(R u65 Z847 65)⟩⟩,⟨⟨(R u65 Z71 65),Z1121,(R (R Z2459 u64 64) u176 176),Z4031⟩,⟨Z457,Z1355,Z2796,Z457⟩,⟨Z694,(R Z1760 u97 97),(R u121 Z3137 121),Z694⟩,⟨Z884,(R (R u107 Z2221 107) u108 108),Z3663,Z884⟩⟩,⟨⟨(R Z189 u67 67),(R u56 (R u32 Z1191 32) 56),Z2560,Z4112⟩,⟨Z483,Z1436,(R (R (R u56 Z2885 56) u64 64) u184 184),Z483⟩,⟨(R u71 Z745 71),(R u101 Z1891 101),(R Z3207 u122 122),(R u71 Z745 71)⟩,⟨Z909,(R u101 Z2316 101),Z3939,Z909⟩⟩,⟨⟨(R u71 Z320 71),(R u57 Z1244 57),Z2663,(R u71 Z320 71)⟩,⟨(R u107 Z526 107),Z1498,(R u121 Z2939 121),(R u107 Z526 107)⟩,⟨Z797,Z2011,Z3323,Z797⟩,⟨Z986,Z2348,Z3971,Z986⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1058,(R u63 Z2385 63),Z4005⟩,⟨(R u65 Z424 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u56 Z2755 56),(R u65 Z424 65)⟩,⟨Z605,Z1712,(R (R Z3102 u108 108) u122 122),Z605⟩,⟨Z859,(R (R Z2141 u58 58) u170 170),Z3445,Z859⟩⟩,⟨⟨Z156,Z1127,Z2471,Z4043⟩,⟨Z467,(R (R (R Z1366 u28 28) u31 31) u155 155),(R Z2802 u120 120),Z467⟩,⟨Z703,(R (R (R (R Z1814 u67 67) u97 97) u103 103) u115 115),Z3158,Z703⟩,⟨Z894,Z2238,Z3689,Z894⟩⟩,⟨⟨Z261,(R u56 (R u32 Z1197 32) 56),(R (R Z2567 u58 58) u178 178),Z4137⟩,⟨Z487,(R Z1445 u96 96),(R u57 Z2922 57),Z487⟩,⟨(R u71 Z751 71),(R u37 Z1906 37),(R (R (R u63 (R Z3233 u31 31) 63) u64 64) u191 191),(R u71 Z751 71)⟩,⟨Z917,Z2330,Z3948,Z917⟩⟩,⟨⟨Z334,(R u57 Z1251 57),Z2667,Z334⟩,⟨(R Z540 u67 67),Z1533,(R u121 Z2944 121),(R Z540 u67 67)⟩,⟨(R Z807 u96 96),(R u56 Z2031 56),Z3327,(R Z807 u96 96)⟩,⟨(R (R Z996 u28 28) u148 148),Z2361,Z3977,(R (R Z996 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1072 u69 69),(R u107 Z2415 107),(R (R Z4012 u51 51) u115 115)⟩,⟨Z444,Z1328,(R u56 Z2766 56),Z444⟩,⟨Z635,(R Z1735 u33 33),(R u57 Z3110 57),Z635⟩,⟨Z873,(R (R Z2166 u108 108) u122 122),Z3503,Z873⟩⟩,⟨⟨(R Z163 u3 3),(R (R Z1151 u31 31) u151 151),(R Z2487 u108 108),Z4048⟩,⟨Z473,Z1422,(R u63 Z2821 63),Z473⟩,⟨(R u7 Z716 7),(R Z1843 u164 164),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R u7 Z716 7)⟩,⟨Z901,Z2242,Z3746,Z901⟩⟩,⟨⟨Z287,(R u56 (R u32 Z1202 32) 56),(R Z2591 u122 122),Z4151⟩,⟨Z493,(R (R (R Z1470 u30 30) u31 31) u157 157),(R u57 Z2926 57),Z493⟩,⟨(R u32 Z774 32),(R u37 Z1913 37),Z3302,(R u32 Z774 32)⟩,⟨(R (R Z940 u3 3) u51 51),Z2339,(R (R Z3955 u51 51) u115 115),(R (R Z940 u3 3) u51 51)⟩⟩,⟨⟨(R u7 Z341 7),(R u121 Z1268 121),Z2693,(R u7 Z341 7)⟩,⟨(R (R Z569 u28 28) u140 140),Z1543,(R u57 Z3003 57),(R (R Z569 u28 28) u140 140)⟩,⟨Z811,(R u121 (R u107 Z2093 107) 121),Z3372,Z811⟩,⟨Z1020,Z2367,Z3982,Z1020⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z1099 u150 150),Z2437,Z4025⟩,⟨Z453,(R Z1338 u122 122),Z2771,Z453⟩,⟨(R (R Z678 u30 30) u142 142),Z1754,(R u63 (R u57 Z3117 57) 63),(R (R Z678 u30 30) u142 142)⟩,⟨Z878,(R (R u107 Z2217 107) u108 108),Z3524,Z878⟩⟩,⟨⟨Z182,(R u71 Z1172 71),(R u121 Z2519 121),Z4063⟩,⟨Z479,Z1429,(R u56 Z2865 56),Z479⟩,⟨(R u71 Z736 71),Z1854,Z3199,(R u71 Z736 71)⟩,⟨Z905,(R u37 Z2291 37),Z3823,Z905⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z1233 u96 96) u120 120),(R u56 Z2658 56),(R (R Z4159 u51 51) u115 115)⟩,⟨(R (R Z515 u3 3) u43 43),Z1494,(R u121 Z2935 121),(R (R Z515 u3 3) u43 43)⟩,⟨(R u32 Z778 32),(R u101 Z1937 101),Z3318,(R u32 Z778 32)⟩,⟨(R (R Z968 u67 67) u115 115),Z2344,Z3961,(R (R Z968 u67 67) u115 115)⟩⟩,⟨⟨(R u71 Z363 71),(R u121 Z1276 121),(R u37 Z2712 37),(R u71 Z363 71)⟩,⟨Z575,(R Z1547 u96 96),(R u121 (R u107 Z3041 107) 121),Z575⟩,⟨(R u1 Z830 1),(R u121 (R u107 Z2106 107) 121),Z3384,(R u1 Z830 1)⟩,⟨Z1024,Z2371,Z3992,Z1024⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1046 u5 5),Z2376,Z3999⟩,⟨(R u1 Z398 1),(R (R (R Z1309 u28 28) u30 30) u154 154),Z2748,(R u1 Z398 1)⟩,⟨(R Z598 u108 108),Z1591,Z3096,(R Z598 u108 108)⟩,⟨(R u65 Z849 65),Z2135,Z3428,(R u65 Z849 65)⟩⟩,⟨⟨Z87,Z1123,(R (R Z2460 u64 64) u176 176),Z4032⟩,⟨Z459,(R (R (R Z1362 u28 28) u31 31) u155 155),Z2797,Z459⟩,⟨Z699,(R Z1761 u97 97),(R u121 Z3138 121),Z699⟩,⟨Z887,Z2234,Z3665,Z887⟩⟩,⟨⟨(R Z190 u67 67),(R u32 Z1193 32),(R (R Z2562 u58 58) u178 178),Z4133⟩,⟨Z484,Z1440,(R u57 Z2919 57),Z484⟩,⟨(R u71 Z746 71),(R u101 Z1892 101),(R Z3209 u122 122),(R u71 Z746 71)⟩,⟨Z910,(R u101 Z2317 101),Z3940,Z910⟩⟩,⟨⟨(R u71 Z321 71),(R u57 Z1245 57),(R u56 Z2664 56),(R u71 Z321 71)⟩,⟨(R u107 Z529 107),Z1499,(R u121 Z2940 121),(R u107 Z529 107)⟩,⟨Z799,(R u56 Z2025 56),Z3324,Z799⟩,⟨(R (R Z991 u28 28) u148 148),Z2351,Z3973,(R (R Z991 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨Z35,Z1060,(R u63 Z2392 63),Z4008⟩,⟨Z436,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2758,Z436⟩,⟨(R Z621 u5 5),Z1724,(R (R Z3104 u108 108) u122 122),(R Z621 u5 5)⟩,⟨Z864,(R (R Z2142 u58 58) u170 170),Z3446,Z864⟩⟩,⟨⟨Z158,Z1128,Z2475,Z4044⟩,⟨Z469,Z1389,(R u63 (R u56 Z2808 56) 63),Z469⟩,⟨Z704,Z1818,(R (R (R Z3179 u58 58) u64 64) u190 190),Z704⟩,⟨Z895,Z2239,Z3690,Z895⟩⟩,⟨⟨Z264,(R u32 Z1199 32),Z2579,Z4138⟩,⟨Z488,Z1447,(R u57 Z2923 57),Z488⟩,⟨Z758,(R u37 Z1907 37),(R (R (R u63 (R Z3234 u31 31) 63) u64 64) u191 191),Z758⟩,⟨Z919,Z2332,Z3951,Z919⟩⟩,⟨⟨(R u7 Z335 7),(R u57 Z1253 57),Z2687,(R u7 Z335 7)⟩,⟨Z546,Z1534,(R (R u121 Z2945 121) u122 122),Z546⟩,⟨(R Z808 u96 96),(R Z2033 u39 39),Z3328,(R Z808 u96 96)⟩,⟨Z1006,Z2362,Z3978,Z1006⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1075 u69 69),(R (R Z2432 u103 103) u127 127),Z4014⟩,⟨Z446,Z1331,(R u56 Z2767 56),Z446⟩,⟨Z644,Z1749,(R u57 Z3111 57),Z644⟩,⟨Z875,(R (R Z2167 u108 108) u122 122),Z3505,Z875⟩⟩,⟨⟨(R Z164 u3 3),(R u71 Z1161 71),(R u57 Z2493 57),Z4053⟩,⟨Z476,Z1423,(R (R (R (R Z2857 u103 103) u115 115) u120 120) u127 127),Z476⟩,⟨(R u7 Z720 7),(R Z1844 u164 164),Z3187,(R u7 Z720 7)⟩,⟨Z902,Z2243,Z3752,Z902⟩⟩,⟨⟨Z290,Z1209,(R Z2592 u122 122),(R (R Z4153 u51 51) u115 115)⟩,⟨Z494,(R (R (R Z1471 u30 30) u31 31) u157 157),(R u57 Z2927 57),Z494⟩,⟨(R u32 Z775 32),(R u101 Z1932 101),(R (R (R Z3314 u96 96) u120 120) u127 127),(R u32 Z775 32)⟩,⟨Z945,Z2340,Z3957,Z945⟩⟩,⟨⟨(R Z360 u136 136),(R u121 Z1270 121),Z2700,(R Z360 u136 136)⟩,⟨(R (R Z570 u28 28) u140 140),Z1544,(R u63 (R u57 Z3012 57) 63),(R (R Z570 u28 28) u140 140)⟩,⟨(R u1 Z814 1),(R u121 Z2096 121),Z3375,(R u1 Z814 1)⟩,⟨Z1021,Z2368,Z3983,Z1021⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z1102 u30 30) u150 150),Z2440,Z4027⟩,⟨Z454,(R Z1339 u122 122),Z2784,Z454⟩,⟨Z682,Z1755,(R u63 (R u57 Z3118 57) 63),Z682⟩,⟨Z879,(R (R u107 Z2218 107) u108 108),Z3613,Z879⟩⟩,⟨⟨Z184,(R u71 Z1175 71),(R u121 Z2523 121),Z4105⟩,⟨Z480,Z1430,(R (R (R u56 Z2881 56) u64 64) u184 184),Z480⟩,⟨(R u71 Z739 71),Z1860,Z3200,(R u71 Z739 71)⟩,⟨Z906,(R u37 Z2296 37),Z3854,Z906⟩⟩,⟨⟨(R u7 Z304 7),Z1235,(R u56 Z2659 56),(R (R Z4160 u51 51) u115 115)⟩,⟨(R (R Z519 u3 3) u43 43),Z1495,(R u121 Z2936 121),(R (R Z519 u3 3) u43 43)⟩,⟨Z788,(R u101 Z1938 101),Z3319,Z788⟩,⟨Z970,Z2345,Z3962,Z970⟩⟩,⟨⟨(R u71 Z365 71),(R u121 Z1277 121),(R u37 Z2716 37),(R u71 Z365 71)⟩,⟨(R Z594 u108 108),(R Z1548 u96 96),Z3052,(R Z594 u108 108)⟩,⟨(R Z833 u145 145),Z2117,Z3386,(R Z833 u145 145)⟩,⟨Z1025,Z2372,Z3993,Z1025⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1051,Z2379,Z4000⟩,⟨(R u65 Z415 65),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2753,(R u65 Z415 65)⟩,⟨Z599,(R (R Z1603 u96 96) u127 127),(R (R Z3099 u108 108) u122 122),Z599⟩,⟨(R u65 Z853 65),(R (R Z2138 u58 58) u170 170),Z3430,(R u65 Z853 65)⟩⟩,⟨⟨Z141,Z1125,(R (R Z2461 u64 64) u176 176),Z4038⟩,⟨Z460,(R (R (R Z1363 u28 28) u31 31) u155 155),Z2798,Z460⟩,⟨Z701,(R Z1763 u97 97),(R u121 Z3149 121),Z701⟩,⟨Z891,Z2235,Z3666,Z891⟩⟩,⟨⟨Z247,Z1194,(R (R Z2563 u58 58) u178 178),Z4134⟩,⟨Z485,(R Z1441 u96 96),(R u57 Z2920 57),Z485⟩,⟨(R u71 Z748 71),(R u101 Z1901 101),(R Z3210 u122 122),(R u71 Z748 71)⟩,⟨Z913,Z2325,Z3941,Z913⟩⟩,⟨⟨(R u71 Z330 71),(R u57 Z1248 57),(R u56 Z2665 56),(R u71 Z330 71)⟩,⟨(R u107 Z535 107),Z1531,(R u121 Z2941 121),(R u107 Z535 107)⟩,⟨Z802,(R u56 Z2028 56),Z3325,Z802⟩,⟨(R (R Z992 u28 28) u148 148),Z2356,Z3974,(R (R Z992 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1064,(R (R Z2404 u39 39) u43 43),Z4010⟩,⟨Z440,Z1325,Z2760,Z440⟩,⟨Z628,Z1726,Z3105,Z628⟩,⟨Z865,(R (R Z2143 u58 58) u170 170),Z3449,Z865⟩⟩,⟨⟨Z159,Z1129,Z2477,(R (R Z4045 u51 51) u115 115)⟩,⟨Z470,Z1390,(R u56 Z2810 56),Z470⟩,⟨Z705,Z1831,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z705⟩,⟨Z897,Z2240,Z3696,Z897⟩⟩,⟨⟨(R Z269 u5 5),(R u56 (R u32 Z1200 32) 56),(R Z2588 u122 122),Z4147⟩,⟨Z490,(R (R (R Z1468 u30 30) u31 31) u157 157),(R u57 Z2924 57),Z490⟩,⟨(R u32 Z768 32),(R u37 Z1909 37),(R (R (R u63 (R Z3235 u31 31) 63) u64 64) u191 191),(R u32 Z768 32)⟩,⟨Z922,Z2335,Z3953,Z922⟩⟩,⟨⟨(R u7 Z338 7),(R u57 Z1254 57),Z2688,(R u7 Z338 7)⟩,⟨Z548,Z1535,Z2999,Z548⟩,⟨(R Z809 u96 96),(R (R Z2061 u103 103) u120 120),Z3351,(R Z809 u96 96)⟩,⟨Z1018,Z2365,Z3980,Z1018⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1076,Z2435,Z4015⟩,⟨Z450,(R Z1336 u122 122),(R u56 Z2768 56),Z450⟩,⟨(R Z647 u69 69),Z1752,(R u57 Z3112 57),(R Z647 u69 69)⟩,⟨Z876,(R Z2168 u122 122),Z3519,Z876⟩⟩,⟨⟨Z178,(R u71 Z1163 71),(R u57 Z2497 57),Z4056⟩,⟨Z477,Z1424,(R u56 Z2860 56),Z477⟩,⟨(R u7 Z723 7),Z1847,Z3188,(R u7 Z723 7)⟩,⟨Z903,(R Z2247 u43 43),Z3756,Z903⟩⟩,⟨⟨Z291,Z1220,(R Z2593 u122 122),Z4155⟩,⟨Z496,(R (R Z1473 u31 31) u157 157),(R u57 Z2928 57),Z496⟩,⟨Z776,(R u101 Z1934 101),(R (R (R Z3315 u96 96) u120 120) u127 127),Z776⟩,⟨Z954,Z2341,Z3958,Z954⟩⟩,⟨⟨(R u71 Z361 71),(R u121 Z1271 121),(R u37 Z2703 37),(R u71 Z361 71)⟩,⟨(R (R Z571 u28 28) u140 140),Z1545,(R u121 (R u107 Z3028 107) 121),(R (R Z571 u28 28) u140 140)⟩,⟨(R u1 Z817 1),(R u121 Z2100 121),Z3380,(R u1 Z817 1)⟩,⟨Z1022,Z2369,Z3987,Z1022⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1108,(R (R Z2456 u64 64) u176 176),Z4028⟩,⟨Z455,(R Z1340 u122 122),Z2786,Z455⟩,⟨Z685,Z1758,(R u57 Z3123 57),Z685⟩,⟨Z880,(R (R u107 Z2219 107) u108 108),Z3632,Z880⟩⟩,⟨⟨Z185,(R u32 Z1187 32),(R u121 Z2532 121),Z4108⟩,⟨Z481,Z1434,(R (R (R u56 Z2883 56) u64 64) u184 184),Z481⟩,⟨(R u71 Z740 71),(R Z1870 u108 108),(R Z3205 u122 122),(R u71 Z740 71)⟩,⟨Z907,(R u101 Z2304 101),Z3866,Z907⟩⟩,⟨⟨(R u7 Z305 7),(R u57 Z1239 57),(R u56 Z2660 56),Z4165⟩,⟨Z522,Z1496,(R u121 Z2937 121),Z522⟩,⟨Z791,(R u101 Z1939 101),Z3321,Z791⟩,⟨Z973,Z2346,Z3963,Z973⟩⟩,⟨⟨(R u71 Z366 71),(R u121 Z1279 121),(R u101 Z2732 101),(R u71 Z366 71)⟩,⟨(R Z595 u108 108),(R Z1549 u96 96),(R (R (R (R Z3074 u28 28) u58 58) u64 64) u188 188),(R Z595 u108 108)⟩,⟨(R u65 Z840 65),Z2124,Z3390,(R u65 Z840 65)⟩,⟨Z1027,Z2373,(R (R Z3994 u51 51) u115 115),Z1027⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1054,Z2382,Z4001⟩,⟨(R u65 Z418 65),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u56 Z2754 56),(R u65 Z418 65)⟩,⟨Z602,(R (R Z1604 u96 96) u127 127),(R (R Z3101 u108 108) u122 122),Z602⟩,⟨(R u65 Z856 65),(R (R Z2140 u58 58) u170 170),Z3443,(R u65 Z856 65)⟩⟩,⟨⟨Z155,Z1126,Z2464,Z4041⟩,⟨Z462,(R (R (R Z1364 u28 28) u31 31) u155 155),Z2799,Z462⟩,⟨Z702,Z1765,(R u121 Z3150 121),Z702⟩,⟨Z892,Z2236,Z3670,Z892⟩⟩,⟨⟨Z259,(R u32 Z1196 32),(R (R Z2565 u58 58) u178 178),(R (R Z4135 u51 51) u115 115)⟩,⟨Z486,(R Z1442 u96 96),(R u57 Z2921 57),Z486⟩,⟨(R u71 Z749 71),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u63 Z3225 63),(R u71 Z749 71)⟩,⟨Z914,Z2329,Z3944,Z914⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u57 Z1250 57),(R u56 Z2666 56),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u107 Z538 107),Z1532,(R u121 Z2942 121),(R u107 Z538 107)⟩,⟨(R Z805 u96 96),(R u56 Z2030 56),Z3326,(R Z805 u96 96)⟩,⟨(R (R Z995 u28 28) u148 148),Z2358,(R (R Z3975 u51 51) u115 115),(R (R Z995 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1067,(R u107 Z2409 107),Z4011⟩,⟨Z443,Z1326,(R u56 Z2764 56),Z443⟩,⟨Z631,Z1732,(R u63 (R u57 Z3106 57) 63),Z631⟩,⟨Z866,(R (R Z2164 u108 108) u122 122),Z3488,Z866⟩⟩,⟨⟨Z161,(R u7 Z1148 7),(R Z2482 u108 108),Z4047⟩,⟨Z472,Z1391,(R u63 (R u56 Z2815 56) 63),Z472⟩,⟨(R u7 Z710 7),(R Z1839 u164 164),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R u7 Z710 7)⟩,⟨Z899,Z2241,Z3726,Z899⟩⟩,⟨⟨(R Z272 u5 5),(R u56 Z1201 56),(R Z2589 u122 122),(R (R Z4148 u51 51) u115 115)⟩,⟨Z491,(R (R (R Z1469 u30 30) u31 31) u157 157),(R u57 Z2925 57),Z491⟩,⟨(R u32 Z770 32),(R u37 Z1910 37),(R (R (R u63 (R Z3236 u31 31) 63) u64 64) u191 191),(R u32 Z770 32)⟩,⟨Z928,Z2336,Z3954,Z928⟩⟩,⟨⟨(R u7 Z340 7),(R u121 Z1265 121),Z2689,(R u7 Z340 7)⟩,⟨Z555,Z1536,(R u63 (R u57 Z3000 57) 63),Z555⟩,⟨(R Z810 u96 96),(R u57 Z2074 57),Z3359,(R Z810 u96 96)⟩,⟨Z1019,Z2366,Z3981,Z1019⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z1098 u30 30) u150 150),Z2436,Z4022⟩,⟨Z452,(R Z1337 u122 122),Z2770,Z452⟩,⟨Z652,Z1753,(R u63 (R u57 Z3116 57) 63),Z652⟩,⟨Z877,(R (R Z2169 u108 108) u122 122),Z3522,Z877⟩⟩,⟨⟨Z181,(R u71 Z1169 71),(R (R Z2511 u33 33) u51 51),(R (R Z4060 u51 51) u115 115)⟩,⟨Z478,Z1428,(R u56 Z2862 56),Z478⟩,⟨(R u71 Z733 71),Z1848,Z3198,(R u71 Z733 71)⟩,⟨Z904,(R u37 Z2278 37),Z3774,Z904⟩⟩,⟨⟨Z293,(R (R Z1232 u96 96) u120 120),Z2647,Z4156⟩,⟨Z499,Z1489,(R (R (R u57 Z2929 57) u58 58) u185 185),Z499⟩,⟨(R u32 Z777 32),(R u101 Z1936 101),Z3317,(R u32 Z777 32)⟩,⟨(R (R Z966 u67 67) u115 115),Z2342,Z3960,(R (R Z966 u67 67) u115 115)⟩⟩,⟨⟨(R u71 Z362 71),(R u121 Z1274 121),(R u37 Z2710 37),(R u71 Z362 71)⟩,⟨(R (R Z572 u28 28) u140 140),Z1546,(R u121 Z3029 121),(R (R Z572 u28 28) u140 140)⟩,⟨(R u1 Z823 1),(R u121 (R u107 Z2102 107) 121),Z3382,(R u1 Z823 1)⟩,⟨Z1023,Z2370,Z3990,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1109,(R (R Z2458 u64 64) u176 176),(R (R Z4029 u51 51) u115 115)⟩,⟨Z456,Z1341,Z2788,Z456⟩,⟨Z690,(R Z1759 u97 97),(R u121 Z3136 121),Z690⟩,⟨Z882,(R (R u107 Z2220 107) u108 108),Z3661,Z882⟩⟩,⟨⟨Z187,(R u56 Z1189 56),(R (R Z2537 u97 97) u115 115),(R (R Z4109 u51 51) u115 115)⟩,⟨Z482,Z1435,(R (R (R u56 Z2884 56) u64 64) u184 184),Z482⟩,⟨(R u71 Z742 71),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R Z3206 u122 122),(R u71 Z742 71)⟩,⟨Z908,(R u101 Z2311 101),Z3868,Z908⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u57 Z1242 57),Z2662,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u107 Z523 107),Z1497,(R u121 Z2938 121),(R u107 Z523 107)⟩,⟨Z795,(R u101 Z1941 101),Z3322,Z795⟩,⟨Z974,Z2347,Z3968,Z974⟩⟩,⟨⟨(R u71 Z368 71),(R u121 Z1280 121),(R u101 Z2736 101),(R u71 Z368 71)⟩,⟨(R Z596 u108 108),(R Z1552 u96 96),(R (R (R (R Z3075 u28 28) u58 58) u64 64) u188 188),(R Z596 u108 108)⟩,⟨(R u65 Z843 65),Z2126,Z3412,(R u65 Z843 65)⟩,⟨Z1028,Z2374,Z3996,Z1028⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1134919 ok1134919)
