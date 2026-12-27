import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2271736 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 131953610063926) (lf 286727) (lf 286727)) (lf 97318121808009) (lf 14832738501) (lf 9445818464107210014896)) (node (node (lf 647215) (lf 126458199326806) (lf 647215) (lf 647215)) (lf 62125695688745) (lf 123159866572952) (lf 3162371)) (node (lf 1269787) (lf 105565532782744) (lf 876643) (lf 3211601)) (node (lf 2617548835) (lf 630853) (lf 15906726059) (lf 13423018056))) (node (node (node (lf 11074117765) (lf 13087801408) (lf 11074117765) (lf 11074117765)) (lf 102815948431523) (lf 1712209) (lf 8523817079)) (node (lf 2214731785) (lf 106114751783081) (lf 123709890977949) (lf 3326221)) (node (lf 121506572230797) (lf 35738222026797) (lf 4353927054535982596166) (lf 3342703)) (node (lf 3020234789) (lf 44535120453641) (lf 16175177901) (lf 13423050824))) (node (node (node (lf 1188989885118226438) (lf 14362894422) (lf 1188989885118226438) (lf 1188989885118226438)) (lf 97318390292621) (lf 132505178546321) (lf 2105581)) (node (lf 7674638256168252833928) (lf 450611) (lf 105784551419033653416149022) (lf 3277089)) (node (lf 6375858207) (lf 69823216705583) (lf 7047274537) (lf 12483354682)) (node (lf 56628540153895) (lf 8560226109437932765320) (lf 132507192090855) (lf 11274936360))) (node (node (node (lf 95117487743109) (lf 131954818023496) (lf 95117487743109) (lf 95117487743109)) (lf 4228243499) (lf 531476438915366934) (lf 140754603065566)) (node (lf 6715326495144419672198) (lf 531458844581576742) (lf 53332689952801) (lf 3277117)) (node (lf 106113677910169) (lf 106115221553312) (lf 66527500509225) (lf 15435874311)) (node (lf 8486285992611741450374) (lf 1794243) (lf 62129856716849) (lf 117659287601196)))) (node (node (node (node (lf 1204357) (lf 12482797626) (lf 1204357) (lf 1204357)) (lf 6789194545579406164104) (lf 14832738445) (lf 9445818463007429755056)) (node (node (lf 1433745) (lf 126458870415456) (lf 1433745) (lf 1433745)) (lf 62125695672361) (lf 8255168603) (lf 3252619)) (node (lf 102815008792731) (lf 67624059232299) (lf 7315677253) (lf 3277149)) (node (lf 3615787041520735256611) (lf 1630279) (lf 7584194667) (lf 15033630816))) (node (node (node (lf 1105927) (lf 117660629778496) (lf 1105927) (lf 1105927)) (lf 129205167055019) (lf 62128917192777) (lf 8523800679)) (node (lf 5436088337) (lf 97318390276241) (lf 15101304989) (lf 3260687)) (node (lf 990879889489084556) (lf 35738356244535) (lf 128108608413863) (lf 3277179)) (node (lf 95119098552483) (lf 468414498119122952) (lf 1957999) (lf 15033663584))) (node (node (node (lf 92919001325701) (lf 15436636262) (lf 92919001325701) (lf 92919001325701)) (lf 130304007577741) (lf 8855446076609906966672) (lf 2089087)) (node (lf 47832447049751) (lf 3691405347) (lf 123710025195679) (lf 3260711)) (node (lf 10671579287) (lf 96111964126363120197550110) (lf 66527500755017) (lf 1597447)) (node (lf 88858040197222780681601030) (lf 647245) (lf 140203907735727) (lf 126455112319016))) (node (node (node (lf 95118293049477) (lf 14362992726) (lf 95118293049477) (lf 95118293049477)) (lf 7449600047) (lf 122060287959238) (lf 17114710238)) (node (lf 101715094462601) (lf 101167352037526) (lf 436900847076114464) (lf 3350935)) (node (lf 106113677893785) (lf 1153027619828400288) (lf 132506789159081) (lf 983047)) (node (lf 26940786663461) (lf 1679437) (lf 508967238012370992) (lf 11543707692)))) (node (node (node (node (lf 1335431) (lf 13893058618) (lf 1335431) (lf 1335431)) (lf 8560118009301034107016) (lf 663631) (lf 974899)) (node (node (lf 1433759) (lf 131956831289446) (lf 1433759) (lf 1433759)) (lf 35737416572945) (lf 14832853147) (lf 3326211)) (node (lf 120409073885339) (lf 4501275802401721630746) (lf 59380608024644) (lf 3178861)) (node (lf 93469629776035) (lf 98531217821735768159698950) (lf 7584194605) (lf 17046896766))) (node (node (node (lf 581639) (lf 12885884992) (lf 581639) (lf 581639)) (lf 1053944579064422562) (lf 101553310987325458780586000) (lf 7986798647)) (node (lf 10805715085) (lf 132503030833297) (lf 53332690034775) (lf 3227927)) (node (lf 2214846491) (lf 35738356211759) (lf 1071984270166769830) (lf 1278087)) (node (lf 94569074278532) (lf 119311039013063) (lf 69826572574823) (lf 17046929534))) (node (node (node (lf 110512261177481) (lf 1597560) (lf 110512261177481) (lf 110512261177481)) (lf 1062944631225090188) (lf 761939) (lf 69826438225983)) (node (lf 100615582834835) (lf 499749) (lf 122610245099679) (lf 3260715)) (node (lf 1318945) (lf 35738356260897) (lf 7584161865) (lf 13422878792)) (node (lf 127004935774371) (lf 876635) (lf 8855513644349823500462) (lf 100067101294636))) (node (node (node (lf 918820095555379332) (lf 15436734566) (lf 918820095555379332) (lf 918820095555379332)) (lf 11745452199) (lf 999917878962077846) (lf 141304358904033)) (node (lf 119309428072601) (lf 101167352037526) (lf 123710025212113) (lf 3293511)) (node (lf 123708011454621) (lf 581699) (lf 131957033337000) (lf 1278104)) (node (lf 468396903785332744) (lf 6241755205) (lf 132507192107185) (lf 12214362166)))) (node (node (node (node (lf 873787397950718084) (lf 131953878499386) (lf 873787397950718084) (lf 873787397950718084)) (lf 10994736874783114616866) (lf 1712335) (lf 811091)) (node (node (lf 1187857) (lf 139654083887216) (lf 1187857) (lf 1187857)) (lf 91880723694654925561987088) (lf 6510321755) (lf 3227913)) (node (lf 981871590655615122) (lf 1532058) (lf 59380607778852) (lf 3211631)) (node (lf 2751766563) (lf 8486466157489704943750) (lf 16175177963) (lf 12483526714))) (node (node (node (lf 1630343) (lf 1695811) (lf 1630343) (lf 1630343)) (lf 59927477755949) (lf 114912724066449) (lf 8523833403)) (node (lf 14026940553) (lf 132504104607889) (lf 53332690001951) (lf 3244315)) (node (lf 2080595991) (lf 69823350956063) (lf 1908841) (lf 11543830572)) (node (lf 30239321546787) (lf 128107668906181) (lf 69826438291503) (lf 105564391079976))) (node (node (node (lf 1155085) (lf 13893173320) (lf 1155085) (lf 1155085)) (lf 3288719399) (lf 1761367) (lf 572024230268092478)) (node (lf 118209782161559) (lf 30239992635415) (lf 9371954918371161129118) (lf 3260721)) (node (lf 1297089471455674384) (lf 35738289143840) (lf 7047028777) (lf 14362001415)) (node (lf 100617059360931) (lf 1794253) (lf 1974385) (lf 13087637548))) (node (node (node (lf 647185) (lf 1695864) (lf 647185) (lf 647185)) (lf 1450033) (lf 119311441666201) (lf 17248952513)) (node (lf 972878685320454294) (lf 101717107875993) (lf 9445746397716005126304) (lf 3244363)) (node (lf 123708011454609) (lf 1630403) (lf 7449960547) (lf 12483493946)) (node (lf 128104984289447) (lf 14027432133) (lf 132507057856689) (lf 13893025846))))) (node (node (node (node (node (lf 548899) (lf 12214796342) (lf 548899) (lf 548899)) (lf 128105521160357) (lf 15906480325) (lf 8892402629997261095088)) (node (node (lf 9961593105864873607174) (lf 131955757547606) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62126769446959) (lf 1794139) (lf 3187075)) (node (lf 155035032076315) (lf 1531963) (lf 811043) (lf 3244369)) (node (lf 2885984291) (lf 112713432342661) (lf 16040943787) (lf 1245263))) (node (node (node (lf 13221601413) (lf 109964048269376) (lf 13221601413) (lf 13221601413)) (lf 129204227498147) (lf 62127843418185) (lf 8121147495)) (node (lf 3288473609) (lf 132503030849705) (lf 14832853149) (lf 3162383)) (node (lf 121506840682637) (lf 4094124077) (lf 4353927054535982596134) (lf 3252619)) (node (lf 3020234789) (lf 468418346611163204) (lf 132507057627309) (lf 1278031))) (node (node (node (lf 1188989886728839174) (lf 15033172035) (lf 1188989886728839174) (lf 1188989886728839174)) (lf 95119232770189) (lf 132506252353681) (lf 2105565)) (node (lf 10403111059) (lf 483379) (lf 105785658223678075989245982) (lf 3326241)) (node (lf 10805829787) (lf 69823216705567) (lf 66528037642343) (lf 12885426183)) (node (lf 30239724199971) (lf 8560262138234951729288) (lf 140203907735787) (lf 13892911144))) (node (node (node (lf 95118293082253) (lf 13422755912) (lf 95118293082253) (lf 95118293082253)) (lf 7449468971) (lf 531472590289027094) (lf 17181958382)) (node (lf 7896026205551422750854) (lf 531458844581576726) (lf 53332555735073) (lf 3309885)) (node (lf 123705863954585) (lf 140750441873584) (lf 132506789404873) (lf 15436144742)) (node (lf 8486322021408760414342) (lf 1925315) (lf 62129722499121) (lf 123156845821996)))) (node (node (node (node (lf 1335429) (lf 13087752250) (lf 1335429) (lf 1335429)) (lf 8560081976655523119240) (lf 15906480269) (lf 1007735)) (node (node (lf 1695889) (lf 131956428636256) (lf 1695889) (lf 1695889)) (lf 35737416605713) (lf 6376087579) (lf 3260675)) (node (lf 120407194837147) (lf 2287666513556575436826) (lf 7315677221) (lf 3244383)) (node (lf 11208532131) (lf 56630687899719) (lf 62129722712109) (lf 15436284006))) (node (node (node (lf 73735) (lf 123158187999296) (lf 73735) (lf 73735)) (lf 129205167022243) (lf 53331750363153) (lf 8523800663)) (node (lf 5436219409) (lf 132503030833321) (lf 14832738461) (lf 3293455)) (node (lf 120956816408716) (lf 35738356244527) (lf 131407143297191) (lf 1245191)) (node (lf 95119098552453) (lf 468418346611163144) (lf 62129856929895) (lf 15436316774))) (node (node (node (lf 110511187370117) (lf 16107044931) (lf 110511187370117) (lf 110511187370117)) (lf 792728653582860428) (lf 712787) (lf 69827243663455)) (node (lf 1252030385236402182) (lf 3959840803) (lf 140202833862871) (lf 3309863)) (node (lf 14966579355) (lf 96114251522628260181950494) (lf 66527500754985) (lf 1105987)) (node (lf 88859811084653856798556166) (lf 876621) (lf 140203773485287) (lf 131952670539816))) (node (node (node (lf 112710479093893) (lf 15033172047) (lf 112710479093893) (lf 112710479093893)) (lf 11879702699) (lf 999917878962077846) (lf 17249067249)) (node (lf 119307280507017) (lf 12349530278) (lf 53332622835744) (lf 3211591)) (node (lf 123705863938201) (lf 1153027619828400288) (lf 131957033582792) (lf 1106040)) (node (lf 216195324652584968) (lf 5436448837) (lf 508966138500743216) (lf 139649520484396)))) (node (node (node (node (lf 1335443) (lf 117660227125306) (lf 1335443) (lf 1335443)) (lf 1400875) (lf 647239) (lf 1007715)) (node (node (lf 1695903) (lf 15436021862) (lf 1695903) (lf 1695903)) (lf 62126769446953) (lf 14967070875) (lf 3350935)) (node (lf 102815008776339) (lf 4501284809600976371738) (lf 59380608024612) (lf 3195245)) (node (lf 1351717) (lf 127008023060679) (lf 62129722466349) (lf 11275567144))) (node (node (node (lf 1122439) (lf 139650862661696) (lf 1122439) (lf 1122439)) (lf 1417261) (lf 101553901283135817486237712) (lf 7986667575)) (node (lf 11879456909) (lf 106114751733905) (lf 69825498701915) (lf 3277079)) (node (lf 2214846487) (lf 35738356211743) (lf 127558852591782) (lf 11274616839)) (node (lf 94569275629700) (lf 128107132035271) (lf 62129856897071) (lf 94569274638376))) (node (node (node (lf 110512261243017) (lf 17046683715) (lf 110512261243017) (lf 110512261243017)) (lf 1062946280693858444) (lf 680005) (lf 572024230805094494)) (node (lf 118207768879251) (lf 4026941476) (lf 140202699612319) (lf 3309867)) (node (lf 53330676293663) (lf 35738356162593) (lf 7584161833) (lf 1695751)) (node (lf 100617059377319) (lf 12175328519692063703106) (lf 9372026984762365821102) (lf 102266124582956))) (node (node (node (lf 918828891648401540) (lf 16107044943) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040452267) (lf 122060220711062) (lf 141304358904001)) (node (lf 119309428007049) (lf 12282282134) (lf 9445746397716005191888) (lf 3342663)) (node (lf 106113677861009) (lf 680003) (lf 1925227) (lf 11275534376)) (node (lf 468400752277372936) (lf 7315497029) (lf 141303419363505) (lf 13087719478)))) (node (node (node (node (lf 9463472261) (lf 12483231802) (lf 9463472261) (lf 9463472261)) (lf 10994736881380318609451) (lf 1695943) (lf 811059)) (node (node (lf 1140957193) (lf 17046683768) (lf 1140957193) (lf 1140957193)) (lf 91882494582086001678942224) (lf 6510321741) (lf 3326217)) (node (lf 981886983952621714) (lf 12550750362) (lf 1892455) (lf 3244399)) (node (lf 3020202019) (lf 1646665) (lf 132507057873069) (lf 12886179904))) (node (node (node (lf 1122313) (lf 1597519) (lf 1122313) (lf 1122313)) (lf 2213825486369090469900) (lf 132506252353741) (lf 8255266875)) (node (lf 11879587985) (lf 7084346957107568115856) (lf 69825498701855) (lf 3178785)) (node (lf 4228112411) (lf 34638576148527) (lf 7584161895) (lf 12214255623)) (node (lf 56627600613411) (lf 128107668971721) (lf 110620845065368920025317422) (lf 11274838056))) (node (node (node (lf 147339658526733) (lf 117661166649416) (lf 147339658526733) (lf 147339658526733)) (lf 4228259887) (lf 47834326425623) (lf 572022031244836926)) (node (lf 100615985488019) (lf 34638307581975) (lf 1843297) (lf 3326257)) (node (lf 88521357631641) (lf 35738289045536) (lf 66528037642313) (lf 14362402902)) (node (lf 127005875298467) (lf 1925325) (lf 62129856946257) (lf 109962706092076))) (node (node (node (lf 253959) (lf 17046683727) (lf 253959) (lf 253959)) (lf 26941189365801) (lf 123709622395033) (lf 17248821441)) (node (lf 972878684850667656) (lf 106115288604825) (lf 9445746397715736690848) (lf 3260747)) (node (lf 8265006124671624773776) (lf 1613893) (lf 7449960491) (lf 12886147136)) (node (lf 101716168335497) (lf 14832771277) (lf 132507057660081) (lf 117659958689846))))) (node (node (node (node (node (lf 141841429446662) (lf 139650191573046) (lf 141841429446662) (lf 141841429446662)) (lf 128104984289417) (lf 13758931085) (lf 9445818464107209818288)) (node (node (lf 1187975) (lf 14362280022) (lf 1187975) (lf 1187975)) (lf 35737416605737) (lf 6376104027) (lf 3195139)) (node (lf 155037179559963) (lf 34638710399019) (lf 7181492323) (lf 3342673)) (node (lf 2886000675) (lf 112163609419970) (lf 130857723322538) (lf 1695896))) (node (node (node (lf 13221798021) (lf 12885549120) (lf 13221798021) (lf 13221798021)) (lf 129205167038635) (lf 62128917192781) (lf 8121147479)) (node (lf 5435957257) (lf 132504104607919) (lf 15101305037) (lf 3211535)) (node (lf 87971467575436) (lf 4362575917) (lf 4353900032388126785574) (lf 3187075)) (node (lf 335909) (lf 360328107062231048) (lf 15906480301) (lf 1695900))) (node (node (node (lf 84122371432581) (lf 15033983072) (lf 84122371432581) (lf 84122371432581)) (lf 130303739125901) (lf 8265082710607389065360) (lf 1941725)) (node (lf 10335994003) (lf 417827) (lf 123710025195735) (lf 3211559)) (node (lf 10805829783) (lf 69823216672815) (lf 62129454243913) (lf 12886007872)) (node (lf 56628540137507) (lf 8560262142083443769480) (lf 140203907735783) (lf 117659019165736))) (node (node (node (lf 112710479126669) (lf 139651399532616) (lf 112710479126669) (lf 112710479126669)) (lf 4228243495) (lf 531476438915268630) (lf 17181958366)) (node (lf 101715631349911) (lf 531454995955236886) (lf 53332622934096) (lf 3326269)) (node (lf 123708011454623) (lf 140750441873568) (lf 132506789404841) (lf 16107044871)) (node (lf 8486322024707362447494) (lf 1925339) (lf 508967238281003088) (lf 126455380754476)))) (node (node (node (node (lf 1597573) (lf 109963645616186) (lf 1597573) (lf 1597573)) (lf 8560118005452542083208) (lf 8707854109071898083468) (lf 974947)) (node (node (lf 1302663) (lf 15033368672) (lf 1302663) (lf 1302663)) (lf 62126769446957) (lf 4501428942933745877018) (lf 3285391)) (node (lf 102814874558611) (lf 4501284810151336230954) (lf 6644342821) (lf 3318163)) (node (lf 11476967587) (lf 98530627489893313900199942) (lf 7315742765) (lf 16107372656))) (node (node (node (lf 188423) (lf 126456722931776) (lf 188423) (lf 188423)) (lf 837765199746654370) (lf 62127843385361) (lf 8523800631)) (node (lf 2951695242168969035784) (lf 106114751766673) (lf 1008927827197264028) (lf 3326223)) (node (lf 120957017759884) (lf 35738356244511) (lf 130857454854342) (lf 1245319)) (node (lf 94569275629730) (lf 468418346611146760) (lf 69826572574827) (lf 16107405424))) (node (node (node (lf 92919001391241) (lf 16107724912) (lf 92919001391241) (lf 92919001391241)) (lf 1062946280693907620) (lf 745555) (lf 69827243663423)) (node (lf 1252047977422446598) (lf 499763) (lf 140202833862815) (lf 3326247)) (node (lf 14966579351) (lf 1581121) (lf 57731273269289) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 745551) (lf 140203773485231) (lf 11275272232))) (node (node (node (lf 112711552835717) (lf 15034081376) (lf 112711552835717) (lf 112711552835717)) (lf 11879702695) (lf 122060287959190) (lf 17249067233)) (node (lf 119309428007063) (lf 12349530262) (lf 53332488618016) (lf 3227975)) (node (lf 106113677893777) (lf 1597507) (lf 131957033582760) (lf 17046683655)) (node (lf 468400752277372964) (lf 6241787981) (lf 132507192107241) (lf 102266795671606)))) (node (node (node (node (lf 1597587) (lf 123157785346106) (lf 1597587) (lf 1597587)) (lf 32438613270563) (lf 778319) (lf 1007699)) (node (node (lf 1695919) (lf 139653412798566) (lf 1695919) (lf 1695919)) (lf 62125695639569) (lf 122060556427418) (lf 3178761)) (node (lf 120409073901723) (lf 12550750362) (lf 57181181870116) (lf 3244397)) (node (lf 24741763391523) (lf 7896134315035445444742) (lf 7315497005) (lf 11544002604))) (node (node (node (lf 1237127) (lf 13422362691) (lf 1237127) (lf 1237127)) (lf 26941055131685) (lf 123709085556937) (lf 8523833451)) (node (lf 14026940557) (lf 132504104607913) (lf 53332690034719) (lf 3326231)) (node (lf 4228128799) (lf 69823350956087) (lf 1071984270166769830) (lf 11275395112)) (node (lf 1368103) (lf 128107668906183) (lf 69826572574767) (lf 100066832859176))) (node (node (node (lf 6198790635083801870468) (lf 17047249022) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1433647) (lf 761925) (lf 572024230805094462)) (node (lf 100615985504407) (lf 1499191) (lf 140202699579551) (lf 3178801)) (node (lf 53330676293649) (lf 35738221944865) (lf 8121032777) (lf 1105999)) (node (lf 127005338443943) (lf 1695949) (lf 9372026984762097385646) (lf 105564659515436))) (node (node (node (lf 253969) (lf 16107823216) (lf 253969) (lf 253969)) (lf 16040452263) (lf 123709622509769) (lf 141304358772929)) (node (lf 828750302635278472) (lf 106115288719529) (lf 8302034753247350751392) (lf 3162443)) (node (lf 123705863905425) (lf 811075) (lf 7449976939) (lf 11543969836)) (node (lf 468400752277356552) (lf 7315628109) (lf 132507191877809) (lf 109963377180726)))) (node (node (node (node (lf 11074084997) (lf 139650460008506) (lf 11074084997) (lf 11074084997)) (lf 102816082665643) (lf 1827023) (lf 679987)) (node (lf 2214731789) (lf 97318524526761) (lf 1567305453124927564) (lf 3178765)) (node (lf 88521223397517) (lf 12550750362) (lf 61029808365639) (lf 3285391)) (node (lf 3020202019) (lf 44535120453701) (lf 15906726061) (lf 1278019))) (node (node (node (lf 40134926016521) (lf 1695939) (lf 40134926016521) (lf 40134926016521)) (lf 3984766962290204688420) (lf 132506252353737) (lf 8255135803)) (node (lf 14027071633) (lf 8855234388183685070992) (lf 69825364451415) (lf 3211553)) (node (lf 4228112407) (lf 34638576148511) (lf 8121032807) (lf 12214919222)) (node (lf 30239724216359) (lf 8560262142083443769540) (lf 110621361578709332567638062) (lf 13087604776))) (node (node (node (lf 147339658756109) (lf 123158724870216) (lf 147339658756109) (lf 147339658756109)) (lf 7449485359) (lf 52232641372183) (lf 4686022498755334094910)) (node (lf 118209782145171) (lf 65425170161703) (lf 53332690051153) (lf 3195197)) (node (lf 106113677910173) (lf 35738154827808) (lf 66528037642281) (lf 15033171975)) (node (lf 127005875364007) (lf 1794255) (lf 62129856946225) (lf 11543371820))) (node (node (node (lf 385055) (lf 17047347326) (lf 385055) (lf 385055)) (lf 35737416622125) (lf 123159866687688) (lf 141303419248833)) (node (lf 7969822190145161576584) (lf 105565532897448) (lf 9445746396616225063072) (lf 3342667)) (node (lf 8265006124671624741008) (lf 5167980613) (lf 4501501009324950700074) (lf 1245251)) (node (lf 128105521160359) (lf 15906513101) (lf 141303419314353) (lf 123157516910646))))) (node (node (node (node (node (lf 1106053) (lf 105565599039546) (lf 1106053) (lf 1106053)) (lf 128105521160329) (lf 15906611405) (lf 9445818464106941382832)) (node (node (lf 1302673) (lf 139652339056726) (lf 1302673) (lf 1302673)) (lf 26941055115281) (lf 8255152219) (lf 3227907)) (node (lf 87421711769747) (lf 67624193466427) (lf 6913024035) (lf 3195229)) (node (lf 6644097059) (lf 112163408068740) (lf 1941613) (lf 14362542166))) (node (node (node (lf 882795696314450053) (lf 13893107776) (lf 882795696314450053) (lf 882795696314450053)) (lf 102816082649251) (lf 53331750395921) (lf 8121147447)) (node (lf 3288604689) (lf 106114751766697) (lf 123709890863261) (lf 3244303)) (node (lf 120957017759898) (lf 1423172670715281452) (lf 4353927054535982366758) (lf 3219847)) (node (lf 368677) (lf 3837283095438648967176) (lf 1080994218401956012) (lf 14362574934))) (node (node (node (lf 92918464454789) (lf 15435874371) (lf 92918464454789) (lf 92918464454789)) (lf 97318390243469) (lf 8855378520966094717072) (lf 17181802716)) (node (lf 1237015) (lf 3959873587) (lf 140202833862875) (lf 3227943)) (node (lf 14966595743) (lf 69823216672799) (lf 62129454243881) (lf 548871)) (node (lf 56628540203047) (lf 8560262142083443753096) (lf 132507192058031) (lf 123156577386536))) (node (node (node (lf 112711552868493) (lf 14362001487) (lf 112711552868493) (lf 112711552868493)) (lf 7449468967) (lf 122610110881991) (lf 140754603065566)) (node (lf 119307817394327) (lf 531458844581478422) (lf 53332622934048) (lf 3277119)) (node (lf 88521223381137) (lf 140750441808032) (lf 128108608430249) (lf 16107233392)) (node (lf 1384489) (lf 1053962173398220994) (lf 508967238281003056) (lf 131952938975276)))) (node (node (node (node (lf 1204359) (lf 12482895930) (lf 1204359) (lf 1204359)) (lf 8560118009301034123400) (lf 1695823) (lf 974931)) (node (node (lf 1433735) (lf 139653010145376) (lf 1433735) (lf 1433735)) (lf 62125695672337) (lf 14967087323) (lf 3293443)) (node (lf 120407060603027) (lf 4501284810151336230938) (lf 7315431461) (lf 3342687)) (node (lf 11476983971) (lf 98531217785703672605851654) (lf 7584194637) (lf 1245304))) (node (node (node (lf 319495) (lf 131954281152576) (lf 319495) (lf 319495)) (lf 1053937981860438178) (lf 62128917192721) (lf 7986798679)) (node (lf 9731940489) (lf 132504104607917) (lf 1826911) (lf 3211543)) (node (lf 1302559) (lf 69823350956091) (lf 130857454854310) (lf 1277959)) (node (lf 92370051022980) (lf 128106595147973) (lf 62129856929839) (lf 1278072))) (node (node (node (lf 110511187435657) (lf 983107) (lf 110511187435657) (lf 110511187435657)) (lf 1062946280693907596) (lf 6107619411) (lf 69827243532351)) (node (lf 87421443301523) (lf 417829) (lf 140202699612375) (lf 3195179)) (node (lf 999887088878043286) (lf 35738356260913) (lf 8121098345) (lf 13422362631)) (node (lf 100616656707747) (lf 876623) (lf 140203773452463) (lf 139649252048936))) (node (node (node (lf 112711552966797) (lf 15435874383) (lf 112711552966797) (lf 112711552966797)) (lf 16040468655) (lf 118761685827734) (lf 17249067201)) (node (lf 119307817394313) (lf 101167352037526) (lf 123710025212121) (lf 3260743)) (node (lf 123705863938193) (lf 565315) (lf 128108541313192) (lf 17046757502)) (node (lf 3837138962656239321096) (lf 7315529805) (lf 132507192107217) (lf 105565330604086)))) (node (node (node (node (lf 1597603) (lf 126456320278586) (lf 1597603) (lf 1597603)) (lf 58827831877675) (lf 909391) (lf 1007667)) (node (node (lf 927837191354318982) (lf 16107110512) (lf 927837191354318982) (lf 927837191354318982)) (lf 62126769446929) (lf 1810525) (lf 3211529)) (node (lf 120409073868947) (lf 1532074) (lf 59380205125668) (lf 3342701)) (node (lf 2751766563) (lf 8486430125394151096454) (lf 13429734148749316948012) (lf 12215091254))) (node (node (node (lf 1368199) (lf 13423370312) (lf 1368199) (lf 1368199)) (lf 59927477723179) (lf 132505178579145) (lf 8523833435)) (node (lf 10805715081) (lf 132503030800529) (lf 69825498701911) (lf 3195163)) (node (lf 6375612447) (lf 69823350956079) (lf 130857387475110) (lf 11543085063)) (node (lf 25841275035683) (lf 128106595147913) (lf 69826438324327) (lf 102265856147496))) (node (node (node (lf 7379454313395251101828) (lf 13422420040) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3288719403) (lf 6174687300) (lf 572024230804963390)) (node (lf 118208171548823) (lf 34638307680279) (lf 8265145767599913156766) (lf 3244337)) (node (lf 1297071879269629968) (lf 35738289143856) (lf 8121032745) (lf 1695879)) (node (lf 127005875314855) (lf 1679555) (lf 9372022478413690945710) (lf 11543273516))) (node (node (node (lf 385041) (lf 983119) (lf 385041) (lf 385041)) (lf 1071953480082866342) (lf 123709622509721) (lf 17248952545)) (node (lf 972865490711134344) (lf 106115288719513) (lf 9445746397716005191840) (lf 3195211)) (node (lf 123708011454617) (lf 1614019) (lf 8255283307) (lf 12215058486)) (node (lf 128104447402149) (lf 7315496973) (lf 132507057856721) (lf 12214460470)))) (node (node (node (node (lf 13221568645) (lf 12885450816) (lf 13221568645) (lf 13221568645)) (lf 129204361732267) (lf 1958095) (lf 549504032302579762)) (node (lf 5435957261) (lf 106114751783085) (lf 15101305051) (lf 3244301)) (node (lf 121506840682651) (lf 4362575931) (lf 61029808136231) (lf 3309935)) (node (lf 303139) (lf 40136939708425) (lf 16175177933) (lf 1597596))) (node (node (node (lf 1188972292932182022) (lf 14362001475) (lf 1188972292932182022) (lf 1188972292932182022)) (lf 3984766962290204639244) (lf 123709085524113) (lf 13946306040904549089338)) (node (lf 14027202705) (lf 8855301943827497287824) (lf 69825364418591) (lf 3244321)) (node (lf 6375596055) (lf 69823216705591) (lf 7047274569) (lf 12482723847)) (node (lf 56628003282983) (lf 7969930299079227113608) (lf 110621361574202983892762670) (lf 109962437656616))) (node (node (node (lf 86321394720901) (lf 126457259802696) (lf 86321394720901) (lf 86321394720901)) (lf 3154468903) (lf 531476438915366982) (lf 141304358887647)) (node (lf 118209782210711) (lf 279253416822489110) (lf 53332690051105) (lf 3244349)) (node (lf 123705863954589) (lf 141300197695665) (lf 62129453998121) (lf 15033491552)) (node (lf 6715398561535624495238) (lf 1925327) (lf 62129856913457) (lf 13892943916))) (node (node (node (lf 647199) (lf 123159664394326) (lf 647199) (lf 647199)) (lf 35737416622121) (lf 123159866687640) (lf 1157564758318907584)) (node (lf 972878685320454280) (lf 101717040758936) (lf 843875) (lf 3178833)) (node (lf 1335331) (lf 598085) (lf 16040960235) (lf 1597592)) (node (lf 101716705222821) (lf 14027432077) (lf 9445818464107210014928) (lf 126456051843126))))))
set_option maxRecDepth 524288 in
private def p2271736 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x107c2eb41e3806e078a1cbc379072d27ce13989f2929710744a548d3806a234a536c5b114d713fc29149d187262742534c6b30d531aa40414959800a256435746e78cfa24721a4c6e70691299e1e088588d0b1a140024a65808e0822531c4af0cd129861bf83a294bf186c2894a5d81ba0bb252dc4c70cc9231611083168def013c46246d986f6115a343c105000a1a1c35c43d387a616ec37b87270e311b0636c871d0d81037e06f82ec94b300d452bc03705e5295623b846c94a700d401980f494a317243024a4f81b211aa526c097149700d401b82e88e8320443a04a4980a603fa523c225062d29160d28772948715fc3314a3994720d9a520c119063128fe51581f4947b0dfc51dca0708ad28e646689668d270f4c34986c2946328c40414a3789ca0e7422f4a358b5214da519c08302ae28c635187250d75081e10383be945f172c3314471872611c2516c0c7145700ec07b46e78dce020a354c71d0d5128a622e8524944f0fec2244a25885e0a542f449b18c4226c2511c193041528861608984943f124418c4a1d8c4a189c3fd4a1b902a207425b8812918b11044624a1980c604921c3c377070d285e01a80330e6224ac3964a158ac617143034a1382a20d9a508c2c1117d283e04b829f06cd28361c984689417112c22b4a0980d209460d58250940f18642298514922b0bb417580d51229281606c80f8940710041fd83bc94030b0446349ff93fe15842a487c893ff1efc2a5885e91f70acc47d49fd883e106430349fb8896118a4fcc4290bd51d063a0809693ef031c4fac4af08d927ce2c1822e93e306a40e88221032127be086812693db07542e3852e889f113c258845e93d3018c4f449eb9276250c4f4c16702591a0639286810009279e12c82e093cb075c4f1c053041d1a66391869893c3171429649df85ea23f24eec2a706c51bf637e83d293b706942a981f493b306d417949d785820b924eac42b0755274e13882f293a3014c1e149c9807627224e7c37f135d273621483ac939712bc23949c9836a07ca18ac1090629271e1c58524938b0ab414f8096938711741d549c1853205be0b780828d4b1a9404149bf871626f627f852093770a141ae49b98b4a26524dbc1d705d526d621484ec9367037417749b18c4e201237cc6f907a526be27f8510935b036423749ab86fe154428c49a9836a07b24c8c0c31321269e06c82ec934b03644d1c2f905d92686037812c933f09e41b0499d82d2191c205812c93370ad430449998ad218224cbc6230c4e22544b188048df7073c175432186420d5a346c3d30d1a1bea4cac06f04a5264e0de833b05c126460a4811a931f17a41d1898d8b520e2429b4989864626224c5c22504a1262616188c6919f058c467498781b20bba4c2c63103820b824c1c02d005e0b924c0c541038207b24bfc32511a906ce0e0854d03e106b60d6800b036525f6248811892f705cc159897985f60da21a5c08306961b9e354871d0dcd25de05d809692eb170c4b9c5990bfd25c62e0852c92df1314234496d81aa025a151c2a3012d25ae0eb853292d30e4c296496785720a9404b496581b211b237ac0bb04de025a341c6830dea0f4a4b1c0d9121d25862d884b70cb1257e161831f05a5257627f851292b70b840e381c511692566393868492af0a5c21785ea92ab0e642b3839492a70c64249866892a315fc2e98273062d253e05180a106b525362ba85790a21252e0a5849309b1252622584608cb70ea405283a28cb3196c3058658928f18e418649458c22185c32b494380c624ea4a0c16902d620aa49fc62d067e0b8a486c177121924f614e8208925711ec495493b9252233404b49398b62179249bc39308e524d637b83d29267159c41649318fda0c8c3e8492f89961992496c1a9041124ae0b580f68d271a4c37e4929843a0c5a493c4b70cad24960a18318924717243314921844e0c5a48fc4a902d6247621e847b09f9246e192831f0fa524663378364922f083c0c58210922b074c04b48f1855623c2489c5c50cc5244635986ef8e3a1bba487c39308dd243633d836a9217073c17749098cde198a483c4ff0a7a1452482c01912070ddc1bc83c292030b0417048ff84960934205807091fb074c17448fb8542025a47cc5910bd506c6108820f031606c247bc3c507860fe41c348f582ee03da479c4970c8d23c62d0860891df0e4c29948ed8d5e1ade39386b691d723ac15382ab105d23ae3ea82b50fcd23a610c86c50d9f1c9c36748e785f60a9c10448e5887a0f12471c2fb1061202e405874100312386336882a8da31c7436848df88f2221246ec2b50c0d1b2638e86c891b7052c08c48d9867e195a46bc08307a61a9439386f691ab0cd41ab48d38292030c07048d1896e139a467c175012d23360848318919718c4291861b05c9232637986ad81061a4c35648c783420b4a462c0630181230e0d382d291830adc026820e917f069416948bd80c6094a459c8b308e522ee3888596917313fc45bc1a30a2522d600280830d0a1c9c3524689800a1a1e34486869167031c17148b1870222be00283d30d0e1c8c37c416f8d461c9436a415f82de057c04b48ad8aca075c10748ab901a22a61bf845687c70f8c00c48a7838e16cc29148a5819212e419988a388c2187417148a18a9e14f4448489f8a9e200244ec28d06ad) (ReplayFast.packedGroup 6 0x6560ca81b903d92cf611e823b07ee016a59dc069004d2ce60fa818103e52cde19e82e295cb2b4c5728b358b1e1c1a599c7190b7d2cc62d48584963306944af4adb96321de40d286471312257c3ba877b0ee22b6c1b34b2f952e167c4174b2d8b421694595c875002e003400a8018965318944a44b2784f20d9a592c28905261f5258ccb190ef12c8e1a383450d492c7e0cc851296331e3c58f8b190ef619ec3c486210cf21e342ae8aeb15ce18e43c1872b0efa1dc40938101091a29145748ad30d0a1a2435286f9052a163c5564b21885e17a2556c5eb155a10bc3524b1f963218e41978771024e0404161831f061d2c761978293063e0d5a58cc7830e561df43c8866f0cda19ac3bd87890f1a0a4c58c831f12be2bd41ae8b1b832e1a140aa86a496330cb40a98b0a962f0cbc1904b1595da0b1c3f84b138932139a588c66f0cf6223a470c8e110652c3e58788990cee223a587c66d0cd6222a586c411082e17a2585c29306b52c26140826504d207b428785e6960f1bf43488b0585962102581c411082a13aa580c87b0cde209257fc42509361392384c68d0e12127257ec67b0cf2222a57dc44d0c3d2be613c81ec95ef0cb41ac4af584fe0cac1ab4af395e620cc335882e95e719bc33c8898891b113424c84b309192b3631c813f15992bc609a81370cad2bbe20b84150ca52bb61b983750c3d2ba61658ae895d718e425d8acc95d306642818a070c3d2ab62f585e7084a2ab2573c639068216d432a4ae595a614641c0870695bf1f0c56f4ae38b5214ba570c58f0df12b7e0068017002a1c9256ec32f156d2b6e124812c95b317c433147058e0a10ca56bc5b10c52194a56ac4eb0bc21962569c5890a02144a568c5e909c21962567c5ad0b12179a566c3430cad1c1635a8704959707b40da852e959319b44464ac7818e0bca54bc827152d2a0e0068a82958b0e242d4852c95870cdc19c868e958313fc2a085128dff10cc34186fe957f163c2f54abd8c720cbc4934abb8ff2005c00680150f792ae631c8926956f18e45554ab586fe1452559c6911563126424d86fc955f065c45a4aad8b5a1c1a493c62b124d2aae31485b10ca92aa63478aa78dda0e3a552c63103821504551c4ff0a492a160068a84954316843234a7d801a29f254fc5870c8d2a7602c812c953712cc25d88d695331f7c3f3859f150f00345434a97802e0054006879e952b04040934a938b2226aa548c0830e3e16ea547c42511ad2a362578a8b871211aa544c57b0da700143698218950f005400b872291db041447680cc86430a141904a85802e00544054a83802e00543944a81895e199253fc48b0d0d29f600b80150fb129ee31682e094f3172c2964a778aae1f1a53ac7c10f7622d2539c1b505ca031c07b81fb01f129c62e58584949b0db438688b4932f0aa414e8a4c92ab08840d481cf032124d617b8361138a03541764903854e0bec1b04855809e1104060485182220c62426c2c50d11212608b8318862b0a7c1568314908b140430f48418a06187a18ac315012d20f60d2879287c30b041714117822e0f8241dc21d04421c4c04b4837849e092c2cd8017001a06ba410c479120500663b380188fe71d7c410477f8e5a1dfa3ecc76b0fe51ef639e87d88f3f1d143de47498eb61e7a398c7630e911ca639887288e4f1dbc39347258e6a1c92391c7390e451c763a8871c8e9b106c4aa43e78eae0f9a386c7550e191ba601486e886f300e41bc436d8e960db21ccc41b07310e5620d8394872f106c1cb47138eae1c4a1c8c41307210e3e209838e871b104c1c6439186e20e421c7c371071d0e361b8838c87cf1d341f34017802e0f9a006c00d07cd005600a83e68033213400c4821908a00623bfc77f00311fce42880188fb31fcc00c47bd904200623cfc84100311d2642480188e531e7c00c472790aa0062392c7bd00311c8e3ec80188e3b20dc00c4713907a0062386c83b00311ba63a4801887c30f8400c437986f200621b6c36d00310f5e1eb801886ef0ddc00c46918dd21a42372c6e90dc91b6e37486da8d9b1ba436646c38dd21b0a35ac6e90d691a8637486a08d371ba434d40838e1a020a002c70d00091bc638686f08d171c7434546c78e461b1a358c7230d611bb639186ec8e0f1c9c49a46858e4e1a1236ec7270e251aae39387068d4f1c9c36e46a38e4a1a8a31fc7290c7d020e35580828d471a8c041468f8d4e020a002c68f00091a2e34580048d231a44002495b8c5e256a48ac2f91229229631988a487a7105c1e94951883e2542481c621132d23de48188f69173150445c499d89562672453c631114d1b9e0bb86e6931716744c549758cd625d2537c53d12b925561bc8954927f0b1c49f41cd805e07320e4c02f0391032e01680ca839700bc0e545bd882e16f2219c411086516ee20b85ba8b7f105c2df44c3882a130a260c415098101060158040808700ac021403f805600fa1c8c03107210e3e018838e871b00c41c64431882210c2066c02d019927b62b289ec944f106451346f5883e1bd202bc03300ad01560198054888f1064223444588321112224c4190891038e01a80e281c300d407041e5806e07920f0c03703c1174620f85d083bf00dc0ef44d9883a13621c2c3770709174e20f85d28bab107c2ea44d7883a135a1ccc37907310e561bc83948baf)) (q (ReplayFast.packedGroup 6 0x3286265847709ed28c65188158993f25144c24c9d858218c40e082e499370d3c4c04ae3836a2b8a2cdc2250b3617042c24c998222125264bc54f0bd12d4e1b88b5297130dc45c44849801e212264ac41b083e14c234ec4b70d392c1e1b78b0696a710545a94c1f9606307a584c553161131863158c60978b105c5e24a8f88222a3a5edc41517b5228e31988a297df00bc5f74bcd8c56194a526c6e914992a6e20a8a9a971310545c4414985ea0522118c00b04612f2631b8bcc96af1e8c5ab4a758e6629d24b1c47912c50a061408bc8937f14ec4df4c038b46300a532c2a914c9273e29f89ce992719cc491448d8c6e123254ccb2d1531301e2b18c06965b167459648e196222382648c67915412a1e3ef8a86950b20445424a7d90f229f23a6c0390e990e6601c8398872f00e41cb4c8f825a049c034810d0e4d32361ab835d0656322e0aa868e98f321f40068c78970711ec5c14b3f889a1a4459f435f86be09ac1748c89831e078259fc6f30dfa0e3459f4c878a8e321614981ec9907047c18c4c8189fe14fc55a4c7f8c7a187a63ec225063931ee2148545074531e643e8017002a1c9a63bc59d0c8d21260098009109129960d58a6498eb11cc1da846c91df075c2b388ee971312dc2598b8898e7159c297439580720e52638c0df012d31be25b8bb898db12ac3234c6b8b223122634c2b3008e0842551c53f1545319e06e847298cb10ac0aa84ec98c7043409549c78a7e13fc4e34c61896e249c30a845e8afb031c4fd42178b56085c2be4c5f8b22069c624446793c217141ca84670cc131760e982ea98a30aa402381ab04212d865b0846282930bb417581d318a20acc04b81490631316e31483370b72195262cc403070d315e2d4853098ab20a414687e0989f2d6c6274c53905a0a343f24c5198020d82627c5b10c56311a626c33f156d312e3168b230d4a12ec32b4c4989fe14ec2894a6d8c5229b22ebc57f0bad311e27f853b0a453116028821084af05541a9830d0306095c45a4c438a5e0ed429b401f803e0e1a620c31f06b12a0e3d28a82987f0a4c1ab49778c420cd432b48dd8cf223720a1c14312ed30f643c859f0b3229f229ac567072614d261dc41b083a11ca61cc41f083a1982368c54f0582284419386df0dc21a243688ad30372140c0c481ed04ae086a38bc5970e2a1c5c42686e5186f0c9c1694c3583ae0bba619c0d105dd2d662808b58986316c42914c2f85f60acc150809705e303541784c2d8cde1992486c2fb054e2432615c58711e530a62e18662984f173c3314c2585f2035407e4c2385f222b2610c0ff028a03ea60fc25b09da139c05581410d1d307612e82590a45306e2b289e09833075c60bc2f905d5305633589129827186c45f4c118cee23c2607c2d30c361452605c1a5181530360cf86889817069c14d4c09834a1462600c16d1801301e2e08968980b17042974bfb9022128c5fd4c0385562652600c15d012d10260938125081201ca5ffc54f10352ff605180a50bd525e60b4897897f712ac5424bd586ca0d8c5ea86f497f3029405084ea97ef042c24a4bf585820b4a5f9c2ab0c012fc60cf82d297df06f40dc88b497db05340704beb85ca1494063838908dd2fa6265846897cf0e2c4fd4be596fe0b925f1c2c106ae0b840f482d297c305441b04bdf85222f760aa835c97b712e425888d697b3031c1774b79895e2de25ebca5f05a52f560a282ec977705745dd4bd386fe20325e8c293179f154c0d281ec979b12f431585b10ca52f2e19b833911ad2f262a38bc78b6617a25e2c5b50b5a235a118c1ab00d2094c125858104612f0e4268ac2978315141c583aa977f14ec31485b1137929b629d8a6c937f18ac2d889be83b7076c1794bbd8b8a14da5ddc9c506c52ee621484ea976f13842f44bb59556184c290469d86b61964493815302aa16d42d6863711ae2ab454783f509c9016e351869d00b52eae31a8baa9767112c22f4bb1928a0b825d7c33705060d6a570c58915c12eb62d88aab0cb218d454d4bab8c6e235a5d4c0c708d52e9e31b8652951f10bc5474ac1834a2b025d2c38908c92e8e214855f0bd12e862c885e6973f12dc2724b9d8c2a2dd25bec38b16f92de65bc866097370ccc5ccc15306b12bb6576898305ca0b84345813d172f1acc0664b9584ea198a5c9c6eb07192e361388b8c9723043418c4b8f8c5a2e2a5c6c18f045d0a8e15b82a297170b0419a82e297130e345c3c6ed0df12e160d285149193148c29081bf11920e325c1c43d078d2e0630b865492db0bdc17582ed03ba25b25b5c58d16d52dfe164868496fb15345be861b13092df631881c10a492dee2e6866296f316a42904b77855e0d9a5bac62b096e194a562c62b08be2b143294b738a22186422b4b718af2187a5b7c2c7067e26125b6c33d06761a3a5b5c501116d2da6099813f09cd04c6196813106b12d9e36787190b752d96133825d03d904c6098830e96c714042884993858e264a5b0c6190a492d7e2e1866096bb07b45adc1b505d52d6637c85030d112d5e397879d11ad2d5613f833706ad2d4e37c86ed11ae12fc1c64b4f858e2d3a5a8c33f0ca92d3e19f8312969b113422b4b4b84f2179a5a4c5ad0ca92d1e208841509c92d161b9836f08ad2d0e09e813906252d064c1873a963f140c58f4adb95b61dca59fc5ab0a41) (ReplayFast.packedGroup 6 0x103c1a8848d155a161c32384971a1207f246acbe110da235443e866d18712356038829307ba0f7c1ea833511aa2c741ad8325150a05443ef8a83118a2e4425487131a0701a40964be197c233ae121887c97c301c414989db179e20e4207833506b6253c0a98bee94cf185456b497f8d32010243ac5030311180e0c781de8577031c2324243883a107c334407180e225fc43a8419083e180c2ff86790cd621f441382790576204418f8242857721e4038878512fe21d420c841f0c0617fc33c827908360aec46882ab0f8614b44388557034a241c0fa837b06fe00ec53349fd837e07ca468c827064a1f7a15dc875083e10644bf85ff0cd621f433c88270cee180c43682790ea6103c1ae815506ae0cd45618317057620e43a982ab0f861c164268ca905a50aee3fc809501160f7c15d822f0bfb0be437d4243865e0d5a038c07112fe21d433b83dd07be0f5454182218952191a0fec8d110d101c63c2887910da2f8468180710ff214e443a897f1072103c20c841f03fa181432382790556125c3e18c3910fa069419a8b8f14f607d41ad8b6901422fba0fec3d507ba0f7c4368be110f221d44fe8a831a0601c43fc82c1069a25fc2fe866b10fa0cd45c78d07018e2a145c888c50e2601a412981ab003a1f0c17e8985116603ec438856308f901c6684807107be0f741ea887513fa21b4675887d1a0e2a1416a8869044221d4675887d096e064c4fe853907ba02541ef83d5092e112c5948a8308be031c18b88c505e60bb412181b503fa07843e18563025a07c442c8151074213aa173c8390ea6103c1a882e7158508864368869096e064c43a89fd09ce05540a982210c3a185416983510cad0886272887513fa11841108a0a80e30f7c1ee83d510ea27f44368ceb10fa341c54282d512fe342443484b700e217f4323849709ce13945058b2902aa054c110c37f07021c14065407192fe0f74049808b07aa094c110807100122902110c97f049a0884129806917221c4a684cc3b01b21e12683c8390ea6103c1618aeb12be0c7c197863906ae095c1ac4d0390f22f8443a89fd1a061f7a682c0410d321a3a681c86d0a7220e43a9840f083a107c19281a705a6185c52f85950b1a19a443e884d0df212cc32b8d0195862f761458bdc99ff0c9467ec1a717e933ee4268bf10d1133e60aa86ac99df070416f4be192fe21d420c841f104e2f843e182b519dd33de0d5893099e71d5c049808b0e2620ec0d4824c97c32f843fc882712fe21d420d8419083e19e43028cf3036a07046734cbd858e32f267ac45b0a4933ce15787df04f214e4678c1a303d922ce20d841d11652f864138be10f0933be33c860499cb09640f84be18a7221d433c8875083225fc20f8605055e1f7c13c82f703422d724d4c4b717c2139a4bfc9a912fe21d467787df03463392677c3dd16593396672887899db06d429b4ce58a72161c67285870ac633b24fec62113f9339642c8ce386fe14624d4c87912fe21d44d486790b0e106420f8607055e1f7c0d18ced0836107c29649a990f225fc1ee8b2d104e155c2c387df03460a14537887113523252670c1a503e125fe1ee8b2d0f8621d4671887912fe19e43ef8ce50b0e19ac43e8621036a33840eb81a719db29bc4384ce190fa209c1ee83df07aa1fe419a82e1058e0c5c542497f8fbe21d420c841f12fe209c15a86070aca33824bfc87519c621e43ef858712fe27f6675887c92ff069c53788710aca075c4fe87f904f225fa53dc2c1066a29ea671c7df19c621d2670cce110e133ae3358c3899d3069c2894ce590ea0f741ef8b2d15322e346724ce78a6e21c2672cce30f86068c2c38ce510e229bc43c4ce58836107c29b4ce399c221c42b28c9499c321e42c38cdf834e29ba11ec285034208f266ec4ab0946005a66bccd710e1336e33d8171095213e266cc66f0ccd335e4628c5f0fbd33563378c3899a72314008800b012e04242044cd18f96155c44b42e7909a0b4a16fc2e70c220b7a667c5e70d0a2b4c5b28b32999b186c30682e093ef27dc32b4ccb968a1a12664c6810d292b46568835a998f12a40964cc592b2032a661c1a50f950ece1d9852f073133063e38293111520de2d2859d002d168e12785a3106d32fe2a08553112132f619f8a7a9977001c008871c996f1a1436281cc94732e24290413b947232dc09d8c90996f1fb43e881a7196d32e60888128995719e41b34c838b32191a498c06904a51c5e32b82690ca51ae6041871e845708a418b413b827605a43bb413b8cf204ec1158b77126108ae09d8c83094612ac55d8b91062e08ac3de413b89521ff425184ab157615cc33c84970fee1cec3f88c29100a1c5c3e881a705a6187416182c5109a115c34886b907021bf4259848d128a04ec08147179006128c65584ab157615cc39e87f9055e1c5c6008123043e093a38bc2af046619e42ec834d0e761fc41b5877705f61ed40d28c130aae0b4c28a851305860e0438b4cb792620b0c1694cab880e32aa65ac5a104a532ce10e824a9963160418b4caf82da017c0964c839472320c2d08930990728e433c873d0ff2191c63684a3157624c41578069049e087c6008b76947319e439e87f9195e191c6418a38995f167c2cc8cad90a22aea655c4a30b322aea654c1970d11329e25b845f17f20e3c0208ca58d361bca651c2f705d9))) (q (q (ReplayFast.packedGroup 6 0x27be25184ab14f9052617a8a4b029127ae4f586230c4a22024f5c8850c5e224a4e2c54f0aaa21824e1c1d3012d26fe146835c935f003400a80170e91265e00a800d002e1fca4b6c43309c9259e00a8017001a1cc24a1c47507262fa249dc5c50ac617fa49ac1b517a12456149835c921b005c38e48fb863e1eda467c82f0b322cba459c59f086e17fa44ec56313c121f6332866309aa172404b48798b122aca438cbd50cc521b644784a90f6121a60da82e890b31714297483b89ae199241cc1bb031120de0d381a50f65209e5f684689023307c1ac401b803633723fcc01b19a51f7e00d88fa8f87006c41b45a38036168a0a1c01b02851e9600d8c2e8293006c0a44785803631c23abc01b17751d4e00d8c008e27006c4b642a380360a8a006c01b0019005600d80148dcb006c4e246d18036265a18ac01b0629005e00d80168923006c49a441f8036283a20ec01b1229106e00d89ea8833006c4b3440f8036250a1f6c01b119d0f7e00d893a812f006c04b415f8036057a08dc125025a124408d43dd929611b205cc0b9017e083a185c0b700a9090e1c483a8820b19fc323408b89ce0fb42754071865e310200dc8790da2006c43c4057871631ea00dc057104e006c045886900e2090c43e83350ff226943c24071811621a408280711a121fe2038c07100ae209c1ab8283052e26fc5fa4105811621a400d841b08320b441668785020a0dec1bf885908f2014c1df410580e2153c00d841b083e241c28a88710c26140c29b81b503ae2bb43fc408b820a204402b882700e220e43a9840f0896022c3d2830b08ae125c1ea87df0a9e0f741688ad30a2a146430985030b0e0fd434886890c8e1be4558848510da195c336887c87bb125c00d835706b209e40a889ef025a01a43898cf313e2161c4d7887087ab0c9444e430b86f61e1400d80710836106420e841f0cd221f41bf885900a60f041df856708f621c44b0886c83fb055414b835a8117112c082881100ae209c00d807110721d4c20787850f4a2e44045832505a21f7c4628713009201a40d5802706f6115c24b812d02d621b42a78ad30a2a060e55885030d21022e08288110f4a107420f808b03f902560aa829706b9022e3c283d500ae209c04a808b07be0c5c0c1835d02a20c2c4368757095208bc096800b00e50c2e19c83350ea6103c25b81551652081656186b10195060e19a831706721e140388753081e0a3414b87df15861d5c358886d01962342082c057104e0c7c4af82c3020a0cbc67541058f4a106420e835706b20544082886d095213e4093866d020221f431c830e820b01c4141829710721d4c20781530d4a095c35b86850c7a04140c1830a81871b941934093836a2f6202bcbe100ae204466a887d0f0a024c18b8071003602541ef8c3b10d2030c64a8567107621641178903121a0544637886c818701c404a83df0186335c11740c39872006a049c01b00e20f7404a809307be0c64061811902d2240c18b822f1076335a077c6910de5015e3c287c30ff2015c5f083e1018e006c17d805700e2106c20f88b301de0d941b0866f040a21f42988ab710e103be038801b00a621642ad803b018e106c20e815102ee03bc436846b08522ee44e1886899b305a448148b380360bec45980f497c31f0c3fc81b519b22f844084cd98f0a006c1ef8317171a30e648188b382d222ca5f0c2c700ae0b823e1c071048621f400d82f50f8621c42d88be1036a311a5f0c01b05ea0baa3e1c9b70037006c3e14aad8716117a4f7c15107ba0f7c1ea849713de2a0a4dfc8390ea6103c1ac83e1120204cc45ac181116926a6034812a8da3107420f862103fb19a443e4057883a107c19f8cd910f9006e43c805700361fe403881fd083e20e43a9841b034a1b441448c5f179e33b443848d5832a17ac0fa8681085210bc34a804091670f7c1ee83d51505015e00d87f9058221e431381fd104e0f741ef8419083a0f5402b887d067e18e4459865710d212dc4368cdb1505015e0fe8cd5104d006e46a881105aa07f4413887903ce0f741ef8419083a0f5466a887d0c4218e43c282f71506336c0b4886d05862bac00d886900e221e42ae862116ea16b42d884b71072103c2258b290c3e032c02b82e78d6a2ac202bc621096e112c50589a9146e09e4653850d03e9006e20d83dd0126022c20e8c6701b20b9c08d80f508f2049400d8056933f0bdc0b4836091ab07f44138319034a1e1403888790aba0f7404982f719460bac06881b5023207b40b4899e91a312dc4a441fd91aa26fc0fe87f89077106c20f818f0a6d07f6121887d07be0f741ea832f150a07f43c28aad062e0d341ee83df07aa234454187578eae024c04584a902d62e44681883a955b090c43e81fd09b621e403882930aba106c20f835d155a028405481f30bd206d42d88ce6955b0ce419b8753081e28c24dfc8d50ff21e1420f841d0cd221f40fe807103ce176420d8b0b155a11dc23d886910b215c44df852d10e12ab60a883dd07be106420e83d509ea12a454142e78836107452741fd90f201c4149855d03fa21b441c8753081e107420f866910fa1a74684886883fb090c43e807110da0a4c41c8753081e07f41ae8155158632a417341fd87be0f741ea824310fa0cbc542831902020ce419b834d00e2176433f88790aba21b414988390ea6) (ReplayFast.packedGroup 6 0xd6412bc25705a521c60fc84d50ee61e2431287870e561df44108611182a1e34438854f012a0b4c0cf86810d2a00fc477878106fe273243cc3a3075a0e44652803e90e30c9418f87710eea1de44f88a471722296418c8bd50efd1356438882110f219bc61381f903ce189c30684d51876155c0d2879718e2144c3fa85870726191c5978a710c06300261dc2f715db292c57644d590e2208443c866f184e07e43138777145e199461d84d512ca296404b87710ea6019625580650259259600680171a3521c641088790cde07e43128a1d0f0e0bdc525887090f321e464289650ef611e4687882290f332144b2887908f207e43138cd71a1e1fd266bc1a5190a259443c84791042348460a8cd69a4321e464280d903f2155c14989d903d9321630888bf03f218943c38829143a0c9418f8d210f4d28fe25589e892cb07e441086270c4a21e451f8c8510521fbc2658964947f069430882d3190a07e42ab8a3f1a46208a51fc1f9190a20ac0d2855710f2189441486270fde0364410860d072611c4257889d105e3454289845509ce13940a885e3147d3216692887903f2079c3138611190a1cf417e81a50f2e0b4c4af8c71064a1fb43fa87d11a4f334c1ef4c8583f2036441089630aae069463882f3182a06d464288609a4b21e40fc86250c2228740d287a705a6257c1928d2190261f844628a4714b20c645c887490836044466dc4ab00191b6624b86d89363011449ac16701ed21e60fc86270eee079c180877b1042305417589350f1920860fc86250c4226c43c8888701b221e40fc86210f2218944438557034a336c1bf88209a3f1fac68ec8c5191d337637b83de90f330d43e74821904221920fcc1f90f1e21e44f588930c62119c4014a15888228523d2c1d70f4922a6031811a90f307e43c78879115233744018633110a198c33285cb099e29f44ce87ae99bb07e43b5878f10f222a417b88709263135404b48ad85721822454c1f90cde21e60fc878f113618b4401862b0aa32214233c0d91945103e0b98161012d07e620788ad10ee213c3b4876b0f1e200c3188633112622140fc893108f211dc431888d0aa2225c66e84668aa30dfc30685511a2a2fd443c88a89a0f035c04b4bf38aca2fca498c1f9115a200c3188893081e24c4489889699bb22b44018631112614e42b285630f9a218c0d28cdc926324c40fc88ad100618cc44286311126103c69087e9145e347c63dc7af13de191a564c9ef0f5d24c60fc88ad100618cc4428631112620c42078325063e1ebc3f4881b1262168468f88969263347432341f9915a200c31988850f1e1da44278877081e183c30681f908f211dc431888d06fe19ac44b85511a2a2fd422b88798a22067c43c41f9881e07e456442dd870629f20fcc83103f21fa41928d2083f3103c33588970c820b7445688030c66221431888930f1e1ebc63d846f08d2341c069865f0a6e07440fc81f712621f6263dc8ad100618cc442863111260e241c988630aa231ea691c37f1a29348630888c29a3f18342c385a50b3a29f426784690726218c2a8837f0a2134765e889ee85bb0b744318d0f0f990b7668e87cd115a200c418840f0cd6225c14982dc9a3b22b44018631112618cc44283930f1e11e4418840f064a0c7c3f4881b08d2197c18b8537043a180a68dc0150efd3466198828306ad345e0b380969a0f341c2964d158c1a0b4428a4bd1844a29c216ec35705ba2f42687c1a518e1157e149855f03da2b8c5d14d078cbe11a2456c40f1a0e1e3c45682f901b233ae675878f009a1ebc617c16701e9307e02980fa915b1e3c4f588ad03ae0be417781d705f20344689804d125a069c3f448ad8f1e27ac0eb82f90ed6307c68b80d501a203ac689892d0fd230bc6878897054622b2617c78f05f2075c07580e70ace30bc68a820e9a2f30d44f54c1f93d6075c3068d1710c60e5460f8ab49a2f1e3c4f581d71a260be42b38053041e02ec07f4d1581661ebc4f7812c9a1f218c2a885911a1d344e17c8cea9a23173c3a6492d94ca0aa449687d89a1f18342894d0d8b521d32685c29119191bde15881670ded29562658a549a1302fc3004d0790621f340d2878f0c220b4c3d78325063e33b43f4881b19e7291c4f74ced8ed60c9418f87e90836206a349c69302b133ae525841c99cf0e5c4d64cdd86fe336e306851499af31c44304cd5808a03fa669c04f1929095e0a98256998f013c04b4c9582ce03fa637c4d70cd12e8e1498ba2881f103c44d862d100522a630788a8881f103c44d878f0c5218ac17c8893110a075c4c34c3585f230d2207c8310f9a31bc3c78611081e22fa638c60d18e1103e3b58325063e1ebc3f4881b081e05ac6634c6f90621f343c78611192a31bc45f4c95913618ac3e6878f0c1a225c0d28553192a237c55a886298af06d41c48c56992b225c2a9888d0f1e226c315888501b218a4449846f07120e4c4318c7b88522982638c559156931be3b58325063e1ebc3f4881b0b420f7c1588063049e08944f789e89883169425581049877133c3324c398cda19823a6c5370e9a14ba617c5cb1885307e29c85510a62171444b4c018b9614da5f6c59d14f92fa63cd8be1863e1e625ecc00f000e1cc25eac3df022206ac15489b900192eee18f880a965f128c2558aba95db19bc4384a8d818e2a32507c8cd012d)) (q (ReplayFast.packedGroup 6 0x32a438d497f8f8e0c7c19287a9102a1f8c4628d4b1aba0f7c1cd80990dee222c660855d13b62f3c0da8c430b52179c2f4858f086310c44bf87029abb1ea418f8815064a1f8c4628d4b08fa03646338a3f8632291c0888a3f132d352e00780070fe52c26273808b09321c1a294c52908f20e6c2af851b05aa2c245f0c7b10f261e743d187a7096e3584594838f0dd61bcc35a8be109ce022c24c87070c6a20f45ba85570a0215d42894b098abe14a46a58d5d0eda214c43d876f0f9e2c241ae891506b20a4413f828511321fac37b83df103a257c1968aae961321ec429876d07360b540a981551aca1fac584881d12be2bd45574b098ede21ec3b682d506060f7c37b8557113206946098515187e2c241a54d6593120a140d088c706ae0b141a5868104ca1a5402081ea9abb157c5cc84790736146c16a8d5d0f8a12dc6b08b29071e244648880ca97330ce45cc4d5d88f2354c1cd851b16aa35746b2835d06b201c4148833910262aa46b04d659aa6054c0aa8aa91ac2219c41f88130d1e32a44af4d5d8abe2d5423c8d530736146c6b1835d06b20a4419c8aa91aba35846af4d6396aa354c1cd815302aa2aa46b08c411abd358625b8bb29abf20fc6af4aa988262aa26afc8670fc21a3c6a8c84d118d352e2af8529063e0c946a5876f0f9e20743f583df12521bdc2ab8899034a0a4c0f681b51886291c2e94d4b864a0c7c2af84790736146c16a8d4b0f6e1f143d984b708962ca422f838f0de61ad45f08d5c9a970c7c2af84790736146c16a8d51102620244078a1b1a95354616a851b0abe0e6c23c8d4d1aa2357623c8c41096e2ca427380c7092e0bcc01b841a98830c640888a471ab226bc2ec8c409ab716940824d59918a220c37b8d5787be003c00387489aa3354c1a88d551aa2104c63088669aab0dc4630883e9aa700b401889fb0eb135461a8815502a6354424d84df0cae19645d58557034a2d926a8c15502a60d542ab81a5073635440f680410d2e1a5466581b70d4535462ab81f49a9f12dc4938c611416139431a8637071e0fac5c34d4d864a1f843eb87dd096e352e2258b2908be35261c786eb0de61ad45f08d4789ce022c24c87070c6a249c19c80ca97c3054c065432197c21ec43ce872f0f460c843cc45298a52157c3d087930f3a1cbc3d18d389a8b1f8455e87d29a5326440934321858634a211ac3210f6e1ecc1618639065e257c186823506ad0c865aa8d450c720cbc038895f06422bac577865702aa065c39b84df1a793516404873f101e1f4c14289bb118e0d5c5e1c155178514a62af85291a871db4429887b0f9e350669c88649a7f055426f81971a7b332c35245298abe11f406c82ed03b614a212bcd3b1a620d5c1ac87c10f761ccc3db82c30c72095a294cd3d08fa03643d280f30a5203140808d3b1a621edc1618639065e0c3a69dc8fb063e155c404873f101e34dc40645299a7614a46988d2a8a5323ec48d855700d204b408d812509561914321808712960e14222847305e6009c2958529036a064c2ff81ed06aa0a4c03888189a7b11f406c87a501b2076c06c805f9722017c69dc71d0e4a0db4374870d1a73155c69bc37f034a060a02fc00718ce017c61c812d035a34d625184ab148e0032699c5a1049d34ae3db82c31a5534c62ab88bf0c360b0c40681a5156934be255806b80d604b20c1c515147a14040c14d2d82a6139a695c7c10f761ccc3db8d298c720cbc5ea455f9832157a692c1d70aca14ca691c71707a6194a690c07104ae0d5a687ca4b07bd157e3d78831113622342af88851a1e346e55e881a9a1f11f4446883111361f346878cf3864a33b467987e89a1f0e6c3b58d0f0fd234561ef8cf313d1343e44284b719420a14442844b096e1dac3b488770a36319c04c845f071e1bb456183569943031c4a4455f906211e43d787cd034a036468781ad1942218c3e6888d0ed6106c4f7859b112e15c42af4d0f9a1e32840ed8ca50fb1343e3b58c3918ce32864af881a9873059c61c4c6783ba283a61cc04500be24be096802709560e120eec1dd05e5208600d81268f4b03c417640dd81ba03144a58c668c2303741ee80c489ab007401283c083f307e426a89eb0c46189c3ff878b01b2328c0fc862309aa27ac3c586270ffe26940fc862309aa20b44f586270ffe1e2c06c86110f920694169895f064a205c18b87e5118a0bcc10e81e089ab07e431387a5104228743bb84d509961cf43368c390b9e0fb43cb84a919411e9626a87a5104219b44974a95952a0c3a52ac0d914a9329608680c490e30ea432d803e8f4b07e43128ca50f0d13560fc86270f4a208450e877709aa1ed439e88710fde19bc613897b126324c433248718f4a07e43138821143a13543da8c1510021ddc43887f50ffa07e42aa86250c4610a41bf8d15012a21e2438c4790726014c2b389d114f20f141fc8abb099e11a23d2c82109aa07e431288711a1e19bc17b8c271496103c1b487a508ce1f12687c8711a1e036426a882103f218943118c35182a1ee43e587c70a9e258c3df84291a3602541bf88789a370c9418f87930f661edc523831914b204441ef8a3f15bd343e652887099af064c4af4ca583f2189426a8c190f8921c641084d503f218943c3877310e21dec3378c1505ea1e344ee88ef0eea1e04642c59118e3069c4d54bd586ae) (ReplayFast.packedGroup 6 0x268c01a80d101aa14a423c80c7122e039c42a4d7f86320c5c0888227045226bc6978748922f25fc4404855962e354c48b8415096e21546bec8131a4318e419782c3063e348242ac4b7082a014c1cd82f918ba025c04c8855110616c42a18d7d15860bac37681b5071a149a6bec5b1096e0be45558ad11ace09e462a81b5041225540d58748922f0be448b8bcb98ba025a48bc099162e354c594886710aa220c2d88ad715fe196431a86371795215602985690546215448b821100421d224d1c9a301d9270e52589c305d1272e30a89ca9aeb195462d85b71535359e309864b0a452ad607689a508f9043e27f8ab481db043c418810f111a043c44d8d67021e11f446f8d1b0a5208d4076831705d632261388c889acf043c2948d6710360cbc31c8479072e03644e5c9cb0cad359e06c82349a8b1c5c27384e515e234d60548a329a17252c0934cdb86a2139a647cbf903e92c5e1b88373107e12dc22f48ab9756187a087c10f0f7214a4416854b115620a40abc82b106612dc16a8b2902ae1ee441681a508aa241a0abc4e709ca2da406580a90d621afc0ab48ab90561ee43a1881f104a11e469b882284af056c092410f8a52043c01a80d104ae223c3d487c71112152c3ae886b0be61bdc40a87e307be23144f48d350fe5095e12b87b1021e036412b80c712fe1e9a12bc10f01ce034429482d504ae1db443d87cf112a25843f588ab15eb2c6440e48ab918a323c52387270d3b128c66d4257821e0364063825712fe1f1212bc10f01b200d4063869d1aa614a416a847d0736095c6c0832f1026286c594425785aa0f7c4f484971156095c62048ab92fe22aa34ec52905aa11f41cd869d1aa608f234ecd7d1a8908f634e8339066e0c5c109823d065b25fc3f0410f8a52043c44787c70eba21ac2f9832d10291bde19282851ad206844dd8b55067207d42dcc0a114610cb62dc832d0fc517ce31c82c3063e01c457a813114620cbc0538356865b1f1c4478b17046a2052087c10f0f62043c2f982d50eda21ec3e78529112a25843f5885308fa1bdc6b3881d063e257c196832b1952342c3474d678ede0f7c18c8a4702ce018c088812d191712ac63c46f785aa1db443d89610fd61dbc42986f707be207418f895f15ea0d64654815319151bde1cd887b0eda026437b889905262c2c0a989db179e06fc68249618a960c9414289891ad206844dd81ed02a605540df834a8be7043c3e78529112a152c43d88530eda11e469b8864846b35bc6b3410f821e08d429485f28f871eac3d2c38b0f411196016803108c917ce16a85f3064216e64628d6687ef104c1b884b712c2249c32c86350c6e16e46bf83f68be71e9c25b8d531ac22ca420987ab1aea1e521fbc41306b6022c6ac827f07160f4a087c23507ee043c173c7b7157a1f12087c47d073614a416a8d7d1a8a360419783391436204c39f8b2904ae125c3d282f305da043c09689e9024e07640c5818f00de1d0408587c3150a191c2f9824c821f125c404880f01e204b4093806900de202c0878015019615cc1734d819aaa34fc25b8abd124e196440b880f0e7e18d431b85b10b722ca46ac8d7f82a605546bd4d3f8eb2219c44088130c72257c57580710cae316c69f4d7d962e205c4078a1b10261cfc6ba8b2887ef35bc1fb469d9aa6355458d892718c212dc31a863708261964594869d1ab2054c0aa8d7b16aa16e46a64d7b8d5235e635980ca9aef001c3924d75864a2e6406586b30d6234045cc865906b216e40aa86a89ae707841744d7185d209c418b4d5986b6022c27582910dfd331e0198cc6963735a43f0469d8526157434e4a19801e043450c8096915722042a588811ab20a4c2d88ad087ef14a46b3423d864a068414289bb118e08f411d81550c2e0fdc577805a90431c8c6978a8684af2d1c19c84b71652139c06581550d622b0a11ac2ed08f208d44108d6f0f6e0cbc12b4821846a14a46b388fb1a5508d658d82351ade0c8211acb1b01e214a423c83971ade08d423984af1296049c41084970c8a088c2c285a90cb2194c1978615115517ce33f85f30b0935be179818f062d2c6e294847913fe2c6c6b6c79d0e5e1e8c69b87a0963714a423c839701ba03c458d88cd08e6252c26c8d6b8946049a58dc0f11ada08d40348bbb10160db438686e91ad601c45aa8b99163508d648d82349adb046c179809103c135ae4af880a9ad30c9414283569acf0bcc18b827103c125fe25b8b289223031c5944529983214a22afc6af019514a62af8529105620cc3dc881f104a146c16a891112fe0e6c23c8829096e3584594838f0dd61bcc58486b50c6a249c09e80ca92ff14a43dc897f0abd357669c88229223157c41588330a360b544bf839b08f220a425b8d6116520e3c099891092ff20ac4118561103e1d0c4128d368a53157c294897e9a970a445614b3986ae029c518497f911e25fc3d487c716aa1d74435851b05aa2ce423e887f0736352c1ae835905220ce45618aa90d62032c4fd4d4b96aa1d74421886b0a36352c5188099052202741ab832f102a1d7c1ef83170fc6084c0d0823a96731f1c3ae884310d60b5422c847910ba2ce44dd80710fc6205451fc75f147e0f7a59cc56116aa352c5188291007a02a459c81f3075607341c886f18de21b2a6a5cb55067204dc5788c3f0cb2251431a82d30b76)))) (q (q (q (ReplayFast.packedGroup 6 0x17e6b487e48043008402f87c505ce12dc3dd87c100e21f2406e82d50f2635844a480c7119a077411e87bf071e331c37586f301ee1ad40a88d46847b12dc4a487330f761f040c5849b09320dfc2aa8b590a2a067c16886851732157a0c5c44b146e282a02fc0210e661eec3e08d210f6e037445d87928043008402f80711aa62c5c16a823d17322d545ef89170c720cbc577818a922f354c4078a1b10261aa46bc8948847b2c5c18f880f1436204c4a48d611a760e6c6a4405f8042037406c807100be07844878d3083c31d84423886f1a42205a02fc31f102e243c69d402180e2008402f845905aa02dc1cd8be080bf0084038823d00e211640f084b701ba244452b88c507be059c07b804f00bd08f625b846505aa35844a48413047a2e645aa80cb0d662f7c354423d9ac2104c22c8b17096e119469c8d4c83c3233406e8917018e07843f288c512522f641ef81671362286439841e181ba0c9407581e11ac627fa010c07100421eac3d38963016f1e842b08d6c804301c406e8021119a269c3ac8a4b016e03444dd89a707be08f464a42578212095a010c8bb11021d6401089bb8fc22c6c19280eb06720cdc0aa8d5e804323144dd803501a203941ef87491882008461c49bb9252231446689bb0e92003c50c816718cd26ee004800718ce08f449a48bb919a036411a846f03ba00e404b816701ee02bc1ee812480e301c4415888d0f8e1d7443588bb0be6205245dc7c70a961d7443587a90dee1c5651f87e2876f0a1c64743af96520c8606382ec816f03ec07c8d71016e025a11ec3df118a01143a44205815613aa0f0c285034203ac0fa81511455055e690881a80e301c44188157018e03644bf882882af01c43dc81d9100e18e44c488310f72146c06e8157105227d43a1881f104a2b5c3298d450b6e126c24c86830e22165c56041d98a3608d20c5c31f05862f52038c071096e112c0c580c708c1062e038851b03162af411a881a8123358420984b7165211941fb8339066e02440ec8bf91af507662a581ad834a07d20c5c071157a146c0c582350f6d062e16a8d61082612dc594846508b22c5c06e83f70a960ce4048818b01ee05441ae82d1019607b435781bb0d09062e01d89d903e5024619c8291040901c628d80910f8a219c3ac883f110a152c03880c703b21e9c0f0875905aa0e6c620823c80430c640888317031a1d24010812d0956003452381ac80e31f143d380710315078669f832f102501c60a8816701d601c43f08813118a355a0c5c7c501ba062c07b41d99a6e216a0c5c03b02f70bcc0da8ce081db0e0434188ba817712cc589409181b2146c0ec87af064202ec04882f31ade078205dc18b01b2037423783890c220ebc3c980ed0f5a0edc07b815102f603ac05d80b1196a1e521dbc51b01b203742378715072d062e28d80d901ba11bc1cb86110e2a062a1d7c54b0f25062e07b817b0112062c28d800b03c20bca0ecc0dd01b20ebc4dd81d90076274c4e187cd05e606d40d283b693a7037428d8ce703b2012c30880d9138635bc3ec49c381b20bcc0da852989fe14f429241eb850a06840f541d99386037428d8ce70c22036407b815b02ce11bc01c80970a520764482452988de00e404b85290f9a0bcc136827115f6274c3f44afb82a203aa294c46f0072025c179826d04e205444e988370a7a2efc29449d380d2092a4e1c0dd0a36339c30880d91386012c4d6818b86f2062c17947158096036406e846f0e2a331a4e1c51b19ce184406c80f702a2056c0b3846f0072025c38a8025078e10844fa84ea93770e244d643b792be26ec2a087b6875f037428d8ce7075e0edc4d649bb92be07c43db43af81ba146c673861101b203dc0ad816708de00e404b83af0e2b0de40ecc1d905e50ebe2378039012e0ebc1c481510a72146c2b685d90e2a009c08e8069106e01c4294881b13a60c6a294c51b0a520c944dd82351a551c562ec8193035a08cc294807107be206a294c4ff14de14842928907160616dc017836f0702165c38a8711109a1a0c31b8afa81db16c44ec852681d70c944dd40dd81d614a407680dd0732225423e89c30f6136362b48d8b98be22626c4c1a904122cee14e82a9012d270e02988fd01a20be44e186fb0e4d270e06a80530ede0be44e18b391132317c3f58c510356025c0e9820c9673035402982f90546084426a84410839270e2b483b91132317c3f581ab167523f617c8ab501ea056c4e140dd88f20e5c3d882f901b2242c3b780dd156a1c9c68b80911385215617c8bbb1236001c0248d17053a06ac1ddc1d3041103ae42a888d0a52222407688fd018e036406880e701d621fc23e844b165212fc3d4882b0eba21ac1dd88150c720cbc18f807118b62ce21ddc53d10560eec6c1c82b05aa360a6c3c6fb0fe536161ac8357014e09f45184d838eba210c0f38d83066e194432784ff0c3e148c16289a29b071d74435835906ae029c51884ff18390eee3af82f9064a1f8c4aa83df00c60aa43f980c10776314247ec9a50ebe0be423e805301ea23f43d48d81956a30ba4d1c6850d8a072242ac52910aa268c25784b71052036423c839708e5268e42a89a3018e03644148b29106121a622f861910d2149268bc049156a03d4617c15b012d2ad60268c2e91a3056c68b4855956a268c063885511a2237a42ac0ed156a) (ReplayFast.packedGroup 6 0x2bd648386c682f700840bd87b915ee1ed419a87330f761f0457a8d210f6d2bde3da8335073611e43e28611122d2bd601087b507c2031c3dc847d0f7e168e54888c506fe1f342aa87b912c21c94003806915ea27a4096812b02a2056c4a5811106b6025c2398279043a0e242d183a308521f2a57ac4970956128c51e8adf0326262a548c7b3106e0c945fa417b812205ec01087ef068a0d1c4188743104a08f41cd8479105212dc59482db126a112c2ab81a519c211544838ca6926b139c69a84e4812305ec010833510061fdc3f8873b066e0ce4515839b08f21fec25b80911ac224d45944a2b866a15e62bc880292c3034c652417b804205ec412881f0fde288411e839b08f220a46b0838f0dd61bb438d8960847b207c4128743104634e4418417b82f628ac23c802114ce237c40184b7120206d411e8c4281df03bc1c74a678736146c01089170ff6219c3ac883f14532f8c48081bd037228a2515ca2b14af218c3b4884f10ee28fe2ac8d369457155c010857905822f8c4808b41037a06e44fa883510ae28a60d288bb05220a4c1aa868517de02ec62584bb13ff18d46ac49f5834a0dfc51e851509361264309837515de2d622bcc73b0fe21fdc69c87f482f700840bd839b08f215e41fbc3f7122d15e62bc88808a9b200c3fd80910ffd05ee010847d08b227d40bd89ff11261534431417b82f61d84423886f1a6e217a50dcc6516d234f24fac8030e761fc43fb87f513fe34da4ecc3811416274e1fa8518938704446b549bb815228c24d8c1c10a96327c6778ccd1451256619a8985193e33bc164813f12b20332102c0a70409258625b8927128a196431a863705c21c1c0de8aff0b751b1e1bf8519147a14541fa84990c2614042818ccd0df2195413386c7039524d61c78aa90dd61bcc0aa86b51a8d24be5f782e0922f11646aa8d61124e104c1c786350c6e353c375849b0e0d2446034892e91fb25dc4a286590c6a2d0420b8a909177155c1ad81ed03ea054c0aa81bd1a0921a61bf87da8e2b187c32685228c2312dc3da87cd066a25dc30b82e11ac217ce28f865887ef12dc232892718c2251430a898507ee11822bcc57908f2237c3fd87c50b37152c19a817a8af31fd43df8863066a27fc0bd42e7866a0cbc3f641dd86fe241a0bdc1c1130a33bc6668525128a00b41b884bb019a2dfc35740dd8d2e0102010c17b18320084447889b0f6205ec17c876f10f61db406e82d5112a2694443844b03ba00ec02988650a920e2c22f89fb075612e4063842b019603e43598d8104aa1aa20eec02101ba05ec41987b1134a221c225889505f21dbc47e80ff1842031c0a8816708c6025c1c581d310ca07743f58d8d064a083c13c835c83bb074c3b783df053a207466b820882f70084419888f11361f3c43d88530eda037416a817b0af2221c0ee82e7073617cc01d8021113620cc44787b10fd6155c0d2895f03e220740da859b05e50776443887b10a61db416a82e7073607742f9c32501d62f7c0a98d6483bb1ec43b787eb0aae06944af881d03ba166e1cd844b0a361dbc43d8853018e2ca423184b1071e1bac5728cdd1131077607b81dd126a30ba2bcc88f12c6350a173c87b10a61db46a0417b8042226c3e7888f112a152c06e817b134e15e401d81a516b607c20bdc021113620cc3e7888f112a152c06e82e70af200ec074817a8af30b5444d87cf112a15e4432839910661db443d89610fd61ec43b781a512be241c40e837b078633742b645798eda21ec2a588531a6d14a60a98af685cf1f3c06c823515e90aee291861315ad008601080dd05760b9c2bc85290f5115e60eb82f900920bbc0688d868a531d7c17c8c2101fe059c5e542e785760b9c3d443a994ce1182173c0dd0042269415d887f1112223441582f9089614a425f82e7075214f46c143a98ebe0c7c19288151a4e1f8a173c0dd00420aec446844b10ba15241c58463018e0b9c01d837f075114a617c83dd129221740638c1e8577008417c82bb106226dc01080dd105a269441482f9096e0f74411805312220b9a1eec549071602ba173c2f901f50aee0108c190042037417387af11260be452589a50732221462788970576014c2b482ed167223da15dc2f9189e225c52588631a36320462e82ba85cf008417c80dd0a520f7406c89ad05de0e240da82e68a53008406e89a50a52157e25b82f9075d14a617c8a4b02ae31744668097009a32521eec7a70f5e12dc1d742e78a521eaa15dc193034e233415187e9012e168445e415790ce1d6441f8d7c815f0aec4344021804220ac3e3875d10d61ea42f988150e2a20ac44687c70eba21ac53b86f680e304f4230402180421ee403880af0f36201c4c487d515d60b0c31c882d0e86207c4128157105212dc225845f16ea351438b861f071216a424d84990af214dc2968d2311ae06d429c829503b72fe40f9415781ba036423684af01ba184406c88070c721d0c4128d45092e076c3cf806907ba04aa057c0210f360084418874500e220b406e8157105212dc59480c718ce059c59480c701ee013c0578823025a125c0c5415790621ee43a1881f104a258c6ae402180421ebc0108769109e21dc0ab80210f9a01c44498cf30ed2213c43b82e70abe1fa407581551aa22b0a2afc76b1a290b9e3b58d69187e1fa444b841b0b3627ba11ec5a90cb1)) (q (ReplayFast.packedGroup 6 0x1a2c34286b3019a01f403a8b69189618d4558418390621d0c40f88250aaa0dfc0c146ef8486017c377847d1266237c3d78d1b05bb014c4628b910fb206ac034898b13de26a408882dd004d24ce02f86ef08fa231c1218a7b036a0cd44d88d5507360b044c189331452245c452815512b524ce02987a702ae23145c88749035601a4013898b07720e0c10689af01e2270a377c8c70486017c22c84790dde24f40cf8b8b14f6031c3b4884f036a24cc34586b31736033249ec4790dde231c121805f171629ec06381b517ea24ce3b5831f0f5e206c4628b91127a1f62377c47908b2231c19a824300be2ce45c78a7b018e06d44d889330dde20d4690898e8ddf29ec5c783350466079c377837106de2d142aa82d106b2138c1d146ef866a26c42aa86ee92670cd44d88a7b036a2e3c063847908b2257c499898e9363105c20a8658931f1e8440688c5172232ec38e893d809206ac48880f1127a3602499c23303ce155449949778356082a499c6ef10430dbc1ba85148ddf0cd459c86ef00fa01d425d815316d225dc5dc835b0c6a0a6c36d8ab08ddf033435786b30d621a1437781c3038a0e44347894f13a9090e463805f048633fc412881f0e8620c4410847d10520e6c25b8d61129203240d38879068a24d424d849908aa2d644838517071e16345c34879896e240432c85b70a3e24ca2dbc4b7120219642db851f105920864188743103e209423c8823034e15541bf8ce30a2a28f42ca849916b11fe625b83350b6e29ec6b086590a3e224a2f9c33514f60d5c5fa81b504f2288a121c8c700be079c3ea87e90fae1cdc3ee833514f606d42f9845908f21fe43ed88690aaa26c40c9819f10421f9412185650fce10a44c7829710f1090e10685330076090a410cb8f018e29ec19a82c10a3613fc0e383971436272c30f8635156517ce23e87e1073612dc6b085f3122d1fe63ea87e90f2a231c3ee87370fae34843e980f101e629ec0da8b8f066a017c0f3845908f225843ed88690aaa26c40c9819f14561f943fc87e7085221e44a783ac8ff3270c4f685650416301415b87f9104128ae063851b038e0e5c50d8473092e342a4d8c55515e9231e01087ef0e7a1fdc3f8873b00be231c3cb87d11a421fb44628b910f7a06ac034898b165e04b44f4815b012e263614e8cb2918f1fbc3fb87f10e760c945cc8561066e069c16982c510ff1a145ee86a48ac30c945cc835706b209f4145868f0d4a158424d84df1756195a2b0cccb109a066c1694091864a231a02fc05f10d6210c3ae80210ffa1f1c415888d12b2222404882fd171e2634063887f121e15824acc335136225624fbc9f707c128a625b833512ee185c30a86350c6e0b84452845f0cb213ac133851f084f2a3c2dd83d30e42109c35642bb8b620aea4fac6590cae16d457f8baa91972b541ad4611889603322dbc9011ac2315c32c459b8b322a622bcc10d18fa005211ec1c10a96149c465817b87122ea202fc05f106200843dc87ef0e86207c412809102f60d1c1a28557047a24d4259864f07ed15360e08a6a87ef0b040d28a0708ae187c1c08b58847b20c42ab8743103e209424d84990317069422a8b590a2905ee41880210fde1d0c2ab817b095e12dc414854d105a062c4fa882282f71d0c40f88250cae251431a82e105c606f40dc817b01921a44558893482f7251417180c7193e20b4414890f047902de5c082e080bf017c3c9817b01221ebc19a8a21171e1eac06380b70736243c1fb87a681db13fc29e84b3120e0dfc1c085790caa2aac6ba85b701da0554145835a8af318d43258a388a9b13fc2a081c119de031c23583890a49078647b80250785062e1c98471018e078202fc17b066a008402f854d0f821eec39987cd0f8a12dc308891712ee18d431b890103161964133849b15620f4c5bf8bb88a9b017c0bd83350a9a22142bc859a931b0b0419a8b8f018e032407c892f02a20a441ad4579896e24046b085790cb1166e442833511262df41fb454d82f6017c2cd854c8b47099c170459b866a0e6c53383f70b36220202fc17b00420bf419a809100be1f043dd87331a421edc5c78961018e168c3df8a91118a28a439242df9ad21fa202fc17b0122017c0d28a5705be224c1c9895f103611a44a5831885bf0cd4510405f82f6116401082fd066a02442cd898d00be0e4c0f080c7121d078616f82e3036a185c51a865480bf0cd40f0805f171e258446280c70e6228a602580fa931b05ec2a6c5570a9a0cd459c89f48af306d44c6454d866a2ce441a8857145105ee01087970af2116455e87ed02f62e44515417b8042200c3da854d14ce05ea2bcc0210ff61e5c2bc82e712c228ae01082e70f6a1cf43fb87f10e76024417e8a2b034a2bdc3e888c50f7a012c6108cd315f724a404b4579804215e43fd40ed94de03b4483457980421ed439e87f70fe21cec04882fd1a4235a43f687d1118a05ec4b087bd009601a46108cd301fe025c0a8821d16160d6c40082791a6505ee2bc87b481232bec0bd879b02f602443c94b7f82a633e259cc02d005e0b7a58dc109024d05ee0bd8afb9056223401087fd0f8e0cd4421886b05820f842b0847910fe032453b81a5125e0a444a781f48ac320ac01087fd0eba2234421886b10ba15840d2837f19c61454309897714760fd42428b5895ef0c940758bc305a5) (ReplayFast.packedGroup 6 0x843c780210f120084395877d01da00843b880210f0634843bc8105148a069c0be410580421e0c690877905a60b14344810505ba1dcc0bec775031605f216ecd010ac104165cc8bdf16aa1c1434740ed80421dc408280ed063e008416e87788e2318d438342dd892e0c9401087750ee605f64628a4706322e44088877f12ca06ac4a540ed80421df4395893d01da0b5419a8a7b171e245c16e8b47119503b6010831f0ef200843bb8021020a1df4395832500421dd44948021119a1dcc0c582d1118a2d1c23687810dde05440be84e7013212dc07687871586194447786ed0d121e2c1c685030a7a1482377ca19025a01a43bf40ed896e03b43c388ef0f15062e46284ab094615e44b2877f0b3a0894504410580421dc401081050dde1ddc19a89b10efa1cac24d84990aae062a377c93d168e1df43bb833514f6245c5f7410580421bbc3c78021063e1de4010877d03ce0c0438881a50aae0e144d88104852318dc259865684870fc44e941058aae0694010872b092e0c9424d84991a6e090c2c38291020a0ce425d81530bb227fc32b471180420c943ba46ef80421e3c18f80210e221cac3bc8b47168a1bba388c6370966336c32b46ef80420c943ba81a50aae1bbc1c08a3a8ddf155c0d2893d0042079c180832504860a4652583df01320a4431a85750caa0e161a78b5c85231a0c46b871104fe0cdc5b28ad10b2d090e2ab81a516b2144a02fc03d17dd0086121805f1066223c010880510f6214c3b687b1070a2e6c5fa819308a20cc4194881d172217cc3f588c505221c9a363c0530706009a2f9c19b10fd11461ab83591202029c12c88b4870b20cc192831f0fd620744628b910e4e06ac148c0691316060c63c84ab1295090e01082fd00be1f3c44d8833111e201443d88530eda0e1444a824308a217cc4438d39052111465f18bdf173611422f9c88f0f620b0404887eb0ede21ec429876d063e20742ab8d3710ca334c48780d715f5090e02f8833111e226c010880510f6214c3b68243110e11f4452839b05222f8c5ef845197ea0cc45574291906620141c2887b10a61db42ab81a505220d3c0f682db037203bc4fd4291834a2294160892f052222ea1c2c833100a28840d28c9b1421090e02f888f113621ec429876d08f235020abc5b11769017e0ab882b00421ff402f8385102a0c7c12180530be6159c2b4888915ba222a1c2c15704861ea40ab882b00421ff402f838519fe1f8a1c2c053172223143f981ab00d2262c0138383132e0444251812a848700840ab87fd10560cd43ae886b00be0f8453d8243064a0c7c3d487e3102a2e4446287f3009206ac0348027070a100c2558c030209090e1ab835904b2029c0998a308307044425189a882af055c41888c705821d0c40f88250486017c0c1833f068e0d144038451096e112c6b089350d8e126c24c87d5034e2d6430f84550c6a241c28a86f90aaa2a9a228c157118e090c0c1833f100e0d141a3805f08a21f54363c8c50e8a1e6c5c8879f0d8e125c4d489e902122bea363c1ab00921e6c034802713161d0c4128935095e1b1c1c18a970222128c24a46c7835601240348027104623f41c28151180626d441744519052060c1a2834710620b043a28743103e209402f81e7034e1b1c22a849b093211444838b59105a187c28a8bab0aaa153c04c8823105e243c4f68d068d8f069c4148345068e0b043a18825126a12bc32886ef08da0b9441180c70d8d1bbe4148743103e069c23688230dde1a4434286f30d8a0e342db81ca8ddf0714506882c8d8f11ac2388389105a16de29e89bc88db155451e41838e86207c412805f03ce24041f08183096e358449380c90cb221e42db851f0c6a099c4118539126a2ac436686c70302072a0c1c3e1018e240441481830e86207c4128932830706040e28183105a243c41142dd866a12dc3778bb082af231c19a805f02ae1ebc236888507c203243fc87e900be12dc3b4884f10ee231c19a8a7b1ac2195c32c8ab90a3e18d431b82671036109c16e849709c91fe625b83350ff229ec6b086590a3e224c2b3856510c6321444b42dd85ba23145c887d9009206ac0348027070a252e6018d5a927b12ec69648fd809206ac48848cb926603340e18a6882af231c19a824300be008459c8b8f14f626c4063846d1aaa158437781570fc21e9c4628b910e9224f402481ab00d2125c07b898b02560544088835b001a09e44dc46ef866a26c459c84b714521bbc4528d610cb205541c5826713ea23f2236c8c7171e031c53d83351672090c02f81e708b227dc236846f19fe18e431a8637095e252c32c826712b624f424b88cb0f3a20244d488c517220de2465c65913622ac446586db16fe16c41ad82050535232e24d865913622ac41e98b7f1195256e18c87d2927b0cd44d88a7b171e2ce45a28b69019a24cc35981c30d52245e0aa835b015613b2377c335096e245c6b08659128a147c17042438486231c02f86ef104a1d0c49e847d1052014c25b8d6112921e6c43c80c9067e0d1449a8807092e23145c8879f035601a44d48027131604441c18a96927b20c43a1881f104a08cc160805f03ce116423c88230306064c2aa837f033e1e6c002868512661b2c1f0893f05ca0d145918807039610ac32d88c51722273c1d6851f0f3e161c05180690bd223ac12949338d22))) (q (q (ReplayFast.packedGroup 6 0xe1432849e5916a136c2ec803d07da1de431c87830e56275e5738657063e10b61ac8357014e27d21f6c78f0a9e176401e83ed085926ee2d884ff1556026c32c86350c6e0b4428981dd0b1e26ea1fbc1f907ed114616884508c1f112c307423d8c6208f24e8c55519c5016e015805a842f162c10b454d8c621532410c56710410ff61fd83fd0c8d17ce19285f28c1f183c59f417b8c5205ea4e5c1f913ed24be319892e884f105c21349c796062c224ddc03116a50aee20889ba82af18a415d409b8c52055a02dc09b00b526561ba8b58842f18ec10b494f800e345a305c60b1acd15362a0854c8c5718ac6b0490180223622410c47913a11f0e0fc89d687670ecc1ca45458c5e151237bc03115511bbe31789c687c307e41f046bf83f22402301c2710c050fb61ea83ec8ca300f445a842d0ca207cc35f80dd0f2612a44e540dd834a208406e46bf916a00f4216865103e60f543d987d701bb0a4c1ad89b1116a136c0d28bcf13b6253c35f8af10c2618dc28a8ae506fe0372328c7cd0f5e12a427a87e9064a30fa27ac76b083510b645a84db0e561e0c3b8877309520a4c1ad81510dee1dd449488c50ddd107613c82f90a7222844f289c4870b153c146c5530f99024e3c7855d0ee501ae0268208807b22d426d832f066a0cdc19c806b007a1ddc3f687f70e761e5c254816b02be1f4444f809282bf2e444628d030f79024e1928384807b01ac01e815f0a9e0cbc3bc8799116a05ac2548339066e0a341a782f90e7e202440789b7134e205c40985b10bd2024c216842115ae2034257847b09e90a36197877905f21cfc404880f136e269c40b89951025057e01e806b0a9e22d4515828d064a28ec1f682f91496089c20d83ed05f226dc0af87e5089613fc04982cd0c3d089e17c89b7149626943ca87ab0f4e2efc11387c287db1dc43ba8b9110a22314523877f12ca001c0d585a50ca20f7a146c339066e22d426d83ed05f2269452589b7083a0a3451d8a2908361f74146834d18aa314c3eb899494531e743d187ab0f4e26560498a28883b136c1f682f914962c341ae8a31013210721f6c7711722214446683ed0eea24a44628a470efe259400381ab0b4a025c328c2a913290fb63c18385851a0d744dd88f8807b01ac19788b5070a1de43cc84a902d60cbc3db855d0526276c5e781b507da00f4052880d0bd216c4328881705e6258c0638b2910250fb61978293179e06d40d2873f1012203c19c83370d4a2b942418d2905e50e1603588b507da0c9451d83850ee61e4c3d989cb972228d21c2c54f03e60d3c1a689cb147202641a781a513b62f3c05281b50bd219441c282f3018e00d406c80d501a2039459480971afe1e9a51cc8b5064a28ec1a78b0d06720cdc51c86a4947712a4252849f0f2a291c5414a39864a0d3c58681a5179e06d451c8a3b05e600d420d4a3b836a2c343eb8ae505e6031c06c87e1097a2ca251cc3190f3a2b9424182f301aa034408c49cb86020bac4dec1b5179d0fb603588b50a9e07cc19c833709b60fb426d89bd0f2612a418c810d13960a343d98a35918a1c94003841a93971e4c18c810d0f820d7451889bb013217ac2c887b307be23146bb49bd85262c341ae85b913b50fb61a687830ee21dcc180831914960bac084831704e2025c04c89bc83e700ac01787330526036e2ae81f280d70cd419788b50f1e206c401806b0f9a0be44db88930f5e036c62f87e8844f0be449483ec80d71e3c197881b10ee1da43b588b509b61ebc254831902d604340848111062e01ac04b809919da26f2035c22704521f640358a7c8c9f2e3c1ac89cb17e9130645a84db0b6219641ab8359026e0a5c1418a30875319640ab86170c6e0b8c22e84c0812716c4309864f0a46024c1d44a298a8616c42258339066e22d426d8a29052e2b0c42686890a0e187a514ca2906b9057e3ba89a50fc1036e462876b10a20c5c5c8821d044a1f640af8a7d00d2036a2efc6550bbe0d5a377cb1b0ddd28ae39589a51aa51afe2dc8159036e1a2435f4a29937617a24f7c8c513dd16e601585b8944704b403487d89437128464c417b82ae05ec1714a19893e2b7a486c015001a2432506c4a50b4a191a504c5a5157527fe24f8a8293eb04dc51849ef824e04b40868069003127560c281ca93a70dbc1ba8510939704cc22849bd85262d5461f835d067228c206dc4a70259031606d8107018923962b482a3188a025a07dc47b00a6239407d80d9073126a623b89ac931f0e64472494b81ae03f247ec04d01fd1b261468ba0839313fc1c5844b05aa187c4a58aa318b60b1435986c9039102be30988fd015d256e29f889292970b5405789fb097e032a49ec9e91a1d0fb623d83ed01f203fc06a8cc6926b161c53749338702115a47ec64b0a4123962b488e491df0dc41ba85208a8b112c556442d871616c42a28bc90bd2179c29083ef085a141446b48cb971a0f9452048c7834631aa45ec0530ad22e0a0f7c04103dd22ee65e8ae30ca922d6324834d01d910361c1840c874b0e941d68549072121fe2cf864690f3169454b47f98956128c54b40ed81da00843bd475f87be0ac445e47058076082a2b0c8c50ebe265c2bc856103560f8a2b0c8c50ebe265c2bc898b00d20f8a16ec59d044a09320c5c4a3197105be0b7829a82fb126c21284ec820b12ac251896481db) (ReplayFast.packedGroup 6 0x192e33b81a5106e16845238a0d1432191a25fc03d09ea12fc1928a3b0bbe19dc32845df8f5a1f9c0b589ee897f03ec25f803d09ea177c33b864b034e1a4e51d86508c970b4c607864b14bd194664186470b422a6442887948983069460984c10a26192e1bf858704421e822efc0fb097e00f422e837f09821f2c17c89a5136e220c05788908a6b00f419784f50ef21e343b88677044221442cf89650952320a27ac0fb0c4222d2260c1a51826145225fc53d0aae155442f8c190f7d1276275808b086512563f288c50af21cc222ec03d10c10fb646984948757141429043a78c5a22ea1bac1f901d90ce62b48c10866f00941bb4227866e0ce4113835c85bf11ec17c8053134a26dc4c740fb83f219241a6878f004200f444b867701f6224c16f87cd0aca0dd40d387e90b4223c45f9843b0b8229f424f864686eb1e3c0fc8649069a0dd401042df807a225c0fc8649069a1e3c01081a505bd03ee07d88030c921e3c0fc803d112e0d3401083a707550ed6063846e874f19dc19283a6875719dc5fa81a7074f1fa43d783858b42088207dc03d112e07e4324834d0f1e00841c2851b05f203ec1d3878f070a0be40f3851b10c60e5c4ad89ad015e22121d3c78f070a0be40f3851b03f219241a6802108f611dc431888512b602ba0e4c03f033e3322057c38b03f202bc0e443858f1e07e4324834d00421f340d28375807a225c16fc67712be206c3d7816b0442270c61e42bb948e21444b242278b7207d20bdc031005e14920afc6cd0e4104de4048639162903761b783750a9e145201ec1f9007901de66383be807b057c2ec803d00ee2ffc31c831f0bbd01de2ec803d116a136c0af89b101ba01dc03e828315ce2ebc2da8159101219542f386bd159e12fa06ec8b50bb200f40af89e5026e136c06e82c107c205ec1c28a7b036a26c459c82df063e202440b82bb052e089c09f80c90cae196440986130b52177429a8bd30a210aee45a85d9007a057c4f2813709b60b041f0817b05be0c7c40b838514f606d44d88b3906b6107415d85b90bd216a43a685370a6a0e241d5880c85bf26c459c835706b20a5c20e8a3082f716c455b809b0cb21174257881308ee05ea09bc5d9007a22d426d813702be1cec3fb87ed0c72275a0afc8b50bb200f416f854f0bb213d445a84a907da05ac0af803d01ba136c59c89b107aa0e9c14b828305820f8453d80c7036a0ed424e8b91118a192c1b68227027e032432b86590e92184c2d485b10bba1444398837f0a6a1c7224ec1b507c2127409f80c90cae19643f086130b5216c42ee87e50a6a21a4288449d8fae0f8416089b11672089a1dac7b3172223146818724874f176401e88b509b6057c27a83d513620d6c20e83a700ee16d40ac86550bce17a435e86c30c6a18dc1f786ab0dfa12745a243a78bb200f445a84db026e0374260815f083a26c459c83ed02d60d3415d85b90bd216a41f08a7b018e06d41da83a71722231432583790a6e1cc2325c16b009206ac4958910874f1f943a685370a6a0e243ed8869074d0ed63e482fd0a5e14dc2b883b501f113d645a85d9007a0b7c2a7815f116a176401e80dd14f60f8416084db09ea0a5c14181b50f261e7439787a3044e04fc06486570cb21e9c30985a90b6217743d585110a6a0dfc3d044f582be22d42ec803d01ba1e4c53d81b50f3a1e8c26d835b083a2b3c27a84db09821eac20e872f0f460aec2dc85e90b5214dc3a6838907261e841bf83a6844f020c35686a90d961c3c35982270c22072c0c08187019a276445544f580ee16d40ac86550bce1af425fc63716690ea615d85ea82bf22d42ec803d026e1e5c3bb816b09520f540af87d085bf13d43c740dd8bb200f41d480dd05be2c7440d42df916a176401e83a905be03762ae8b3901b910760998af10c2e0b8a16fc78f0f5e05ac25482df1722231451143a98bb204dc01e88030e7628a205bc5b5037a02da113c5b107522aaa09bc22713ca0e142ec803d069a19445f4831f0e7e203c4048bff026e0a5c141841d102e192c4098693097e12f435282d115c910764dd881a826f176401e835b044e194418f8809101e1cfc45a834d17d227941c284db0982205c32588130d2612fc25e813700ee16d40ac85e90bce195435e83ef0e2104de09b841c8d27075c68686588c97075c17c80d91366242c42a4137826e192c15d85e8883b075c17c86550b521072328c5d9007a22d426d822706ae0a5c141835902a227941c282f90ca212a4349863905862a52349c9b1116a136c1ac81510e7e10b451881331292204c23b8a048ca326c439789f50f3110764c3874c844f22d42ec803d13ca0e1427a82f907aa10742a78227052e0a0c4dd86510d2612a449e469398321eaa113c8b50bb227941c2803d09ea0f542a7835b05f2136c2608227095224f4328c2f9136e1f92260c9b10b622aac2f485e711de196431a863707de02a409b8692883b176401e83d5116a27941c284f505f2136c1ab841d1362130411384a9127a0d5c141829706b20be41a687e50e6e075c2168a3105de04cc06c8b2918a913062ec803d136216c455584c10cb200bc30544f58f5e12a427a83d50fd10e163288385116a136c2ec803d13ee0c7c47d873f1453157406e49f786ae30fc14187c10e661edc4fac42d0c72195a328c38510362c743e643858bb2)) (q (ReplayFast.packedGroup 6 0x211c3b08c0c946b205c4af819305861eac32787ff04f2069446187c90fca28c451a464f94c607e443788470ec2193a531ca631129299e3f2806900de214424a4a63973607e443788470ec21eac5fa819308a228ac19888170be61f944628b910e6201a44c586bd030612ac4b34a4b8d361c8205bc345016d236631c88d89483052c26b4a3b8f922244449855d05261eac51d895f03da205c0da88cd05e60c5c42880d9098231ba51dc1a50f9128e640b882d10de211c3b18761063e0b0c16987ab032628ac3ff82f9146228d4154829d012e1bec06a894f0e6128d617c806b0e6208c402483ba80d70be40e7806b1a2528c617c80d1156a344a515c31f03f20ca45cd8450843306e45b3821894530bd437d4a23931e04a250dc5d91141286623c83988b730d5c0f681f5026a09942dc464f866a193a502c5630b8218024ffc0d701ed25be0298567041910160fc846912de133c0104023804610141c349f783f20b0c31c861e81a7034c237494785ca0b8409e80cc86830d0419f8cbd128e19540c08a88840f081c1de487990f21f52355c54f0d55149e2d981bf0a4d27d631c8b5093df161c67b48798b3a21e24f3c1b519122cc429149e58c9a187a4ebc7110cca052c18c437586ea20ca4ddc3170982198a4d9c4410c0d0eae2d583aa935b0b0c0d389a986460b4a4ccc225062a093a4c7c753043a0c6a4c3c59114dd0d061a0830d04c619522eec5dd1301256e1ec83e50b4d12f607784bd115d03be22580ef08bd2566230845f01921bda25fc289097d24060e78900929315544698a3c927b068c3dc492b83aa344248fc35114650cf619e86b9827e0f822dec4170d7216f2231c37106e6118a48ec5a517d9246e06383e09223134c5fb490b83a60bca477c3250f29236e11285c30b09234e24d849908aa097245ec4c71435129e25384a107cd22ee09580b1024d09ce18b82730cd122c65968a990b321f9a455c0470356009a42ac25906ad1cfe21085e48e23248c04b470f8882266236ac7e318e22172366c05107811b0e08885a518f11b062a185228d7b19ac55046bb89260c62355c1a717ad1a4e209841507a5192e2ec866b0cca198c25784cf0b86139c54c88f28ba3205419487fc8b3710bc27645358bd213ac2d48a6289eb0c041d744c18b0609cc2e844bf8aa633c2216c41508390b7e43382de883b104c5d9886687a718945d943858926236a19cc5a90cd10cbe334895311b50b7e41f875911ad0a6e2c18b8c8437086c43a425d932a145210ac2cb042a251a113c007167633da0acc8c50fa102be057803d09ea0a6c12e8325067219dc18f815909522a8464186470fa6214454c415984ba13d401e80af044e0a6c16f832506720cbc33b831f0f2a1e642d082ab141a192c0ac81ab0b360e1c45e4339864a1eb43f3816b09520c7c4f78818865f0e143e5425d8672089c05782df09ea136c19780fb0c4200f459c89b106ae0d64053825d083a185c4f38a30870b19dc3d983850f250cbe19c822709ea136c59c89b101f618841ac841d1b090976053865515e209741974339844e02bc16f829b007a13d440087970ca205643fa42df853603ec310803d09ea136c2ab89b106722ce421684c105be195430b86130c6a18dc17081b9034a22c428a42df81f6188427a803d0aae0a6c26d8339085a130459c82df097e185c30986350c6e0b840de83d307022e12260c84b0f3a1f5c33b8384897f03ec310855709ea0a6c19c8b3905be00f416081a514f62d940dc8a07000a187c38f85010b7510b607d89b10aae18840d1828503da0d6c0fa81bd083a16e219cc0fb007a20043cb86770ca214d43fa42df81f618844ac837115490a6e01e84f50eee1e3433b877109522a8467f8774815f12fc11384f5015e13040ac829b064a166c21e86510f260ce43ca429b807a0b7c14d859a85bf03ec310835706b2029c4d884db034e09f41698617058a2514578842d14ea0b7c3a741598cee03ec01e855506fe05642ef85870c8e125c22b82d1140d177e16889d082b319dc26d85df070a1e7439781588c97283416e8647044227fa2efcc0f034e1cdc3eb8158898319dc07d834d1ad214d4260859b0ca22fa43ca85a11476191a2cdc6770f420e143ed44c181f635a42ab8677007a0a6c2604535834a155c22ec37f13a2161c50388f308ad0a6e21e847b0cee0d5c1ac827902a2247427d849f095e19642d4859b0c0902be11384f5007a12fc29a87cb015e3064448415986ae0d6460780a7033e069c34086bb0daa056403e829a815f13d401e87ad02d61f2c17c80af08f62922057c0fb0a7a146c01e87cb05f213d422e8397015e26a44414535963235a440c87ad0fce05ac25489ee897f03ec310803d044e13d426d872b0f061e3433b877109522a843ba8325034e36141ac82d30c2e2bc2197c29b0d820562173c00f000e1dfa113c33509ea00f411382e7100219dc3cb84a90442320c2cf8cac844f03ec01e832f09ea14d411388190cee1e642548aa10ca21f4c48d880d034e15541bf8c0e844f13d429a80fb007a12fc2ef867705be192c32887930aae089c19286928ca319dc48f422781f6188426d82d3181e185c1b78a5f15de161c11087930e5e089c4268d4a8bbf00f43d6884b0eca21cc0b584a9062e177c1098325034e0b4c1628689025a2b0c02c828b0475) (q (ReplayFast.packedGroup 6 0xf042248a2713410d060c882d505f909ee003800f00221ca413b82510fe61d2c3aa802904f61d6c23c875106820bec51f8734868309dc0b48a5284f709dc003800f00221ca40b48033006a09ec07a82fb035d09ee13d82330322189c128845908fa0e6c003800f00220d3413b87f30eaa00a41db87350aae28440d289d907aa1b7c19383410e4e124435f83f716d912461cd81910c4e00e43a58755005207040dc876301de1a4444e84b10ece2b4c37e43f783da028c0f843d583221d2c01486990d1206e40f681f1014601021dbc0370066239a13dc7390322001c00780110e5209dc0b4834d0fe600cc3a58755005200d407a82fb0e6a155c4c481a116d6276446983d51652139c1db80c914662fbc13d81ec87ab06443a58755005212dc258868d0c7e0fda1afc12d024e01bc08883e6868312dc46c427780220b9a12ec38f0de2072a128c01105ce00cc01a80f70022003c00387f3007200cc01a815104a2139c27684af084211ac3ad8a0b06f60efc1bf875084a305440c88011001e001c3f98627092e126c24c872902d21e7c0108455000e00e401987550052093c12e89490a7223dc3a8424f83220044003800f05a2069c0cf835917361c8c1988a4d0d7a02543b342478b860f9a0c8ca590e79011e0238976803b093c00e88890f16064441681770cf6091c3e4825109fa191c21085871126155c13b885f0dce224414fcb270bd5094600e829f1111093e3c5801d111211ec42f8893049e1f241288277053f12a43d542778c8e161c0d289d084a3007444481910cf620b2127c191105a0074444867b048f1e2c0c8882d05f60074444817706c9088e17d836484430bdc1b2415f82be16fa10fc6630cca087c4f98316843f004c0f2c385063106460c88893003a2224192878b015e225433688470ec2079444889bf11860b0416287ff07aa295409a868b1102199435984af01962ca20f2c01d111202bc44a866d0f56007444482210b0e1e2c00e88890ca2217c0f1c1a713a106460578895003a222433687e5032216742d28a5b12cd06460578895003a222433682210f55007600e8892829f18e41a0410785ee0d8413c86e501aa03d44e482e881db1244494840e803b193c44880ed0f92157400e878b0ec6069450880cf05a61ffc3f282c3102e24a4083840f0921041e07687c9003a193c0fc8a110ffe1e2c26d882d14760082076c01d0f1603b43278891112622843d580cf094612ac3f289670b3a041c51c8495044a299c128410799b21f92067c8c3034e164452f401d81da007425587aa803b03b43d584a312ce236c40b83230fca16743c58a1b02d2193c3b18cd9003a1ffc17b8c3b06ca267c372829f01aa17541af8584803b03b432788910f16224c50d87ab0946259c0fc88db102e0c8c3f2814f19b21f242ae859d02d20d3424b84db10de211c3b089930322021c0978449019e04944c881070ada28fc42f801d0e6205fc1118ccb0b0a093c35285a904f22c8200ec01d09aa286407b41079126193c448855d0b3a03b424b886f108e094c13c81a503da07d45f7842f014213b2067c107019d06462ce81f910de211c3b186e5049e0d9c10f866f012e225404c8aeb17de32f20a7c78b0f5633643e48169069a03b424b864f112207e443787630ec20484034806303221cc40f287ff03c6264c06786e5012e0d9c10f82770cde16a44fa8894819f04bc067814f095e139c272842f1465079666c82f7133e034414f8d72832333642ce8169044616140c887ff1876267c14f85d4832316a411181f905aa27d444a866f0b9a0d9c0f282470321236e07687ab11b6048418c48db94361eac46d87e50f16224c3278169152a2254327889110de1d8445081a70b22144c28c8381024a2654080848c952b19bc4dd48db8ec6167446d89989437193c448878b112603b426d81f9105a0084192831f0c921f943d58817094612ac533849512ce262c50d81ab152903b6076889291b7231446d4aa7809a344a54cc16905f6014c4c6c47901fd03b6327889111421eac4c681f909b61924076886f0ec61d843c58169024e04042468a99140e234c22b8381132a144c4fb8591102e106c3f24a99834e06943f28cd90f9126363c588950c9e1eac4c681690cde04b44ce864715321f94551c24906cd2a6611989ad0b4e32c440b498d8c9e2244450882d152a1e2c548898c952b1e2c44a864f1122136c43788470ec21f2451d8293034a28fc4ed8bcf0ffe2b4c46981b9037a332c34b8719008216fc5904a91864a29ee2c886aa931b1eac3b187e51472299c462812d18c6234439881ab1319277e3478a6911ad039e20780e713bd29d602982fb042129a66068ad294c7138c2f44a35981a1be2327c64f105a19e43d58a350f92298c40b82c3034a193c41682d306461f943c5816916ed298e531822b0f5621444b3859f18d9298e327882d0f561d8c50782b902da0d9a51aca350c9e20b415a878b14830bec1b14a358c9e19e441645d7888202242b486070bae1c3a46dc06917221cc208ec753131e087408e824e86230b0c188464f89b6193c0fc831f064a1eac40b87e50b4222d444a86bd094612ac46d89668c9f0d3426d81f90c9e1924076464f912a1e2c32787ff09b61eac51a82358cd60c643328851148203644d28234946b21bc3b08817146a0d740a98c8d12be) (ReplayFast.packedGroup 6 0x2963c48815111a157441581f90eba210c43587df0ffa0b045fa80a5064e1b7c353868903720b841fb8b22814b15740fc875d108621ac14486e703ea06543428697014a2fbc591804107c204fc32b86350c6e22bc2c984230bd5029614480a511f11f7e2ae82f701da1f8c3d5cb5b0dcf0a2467842018f8e1e2436e882b15fa238410086e715fa0a9c62f87e28dcf20ac17d87a912820d8236ac1f913e9080641582fb040206d40eb81d50ffa103c65e881506c20c643a981090f51080641582fb0f561ff410086e70daa0a9c3ef46d58fc6164436a47df85f60d840b487a8840320ac17d87a912821f7c06380f504020d823efc93f102a1f261b0831902121d4a3d5c2fb05d51b760fc88b5161e1e2444686430a9e1ea406787e3083605ba067c325019d17460eb8c168b2f0be40eb86e682df1e2440a8b1912be1f1c0b784510f5105be40a831f03f21d74421886b0ffa17440b74575929e158e06a809688a30be45188c5d1a261d7c04388a882430484228410f8f96158c661810f14221f2c0e0856309fe330c4c08ce1158214542a68239014615d41f980410d2e1b742cb478b83820b040fc82e5144204f44c08ce104b6028c682410786ca0d8c0b086e4800f001c08340ed800e03b2073c00701cd1e160038a0e8edf001c498411d800e04723b5c00714451d9e00389988ec7001c4eb4761800e263a3afc00711a10cde00383368e23001c388475b800e23923abc0070ebd106e003841a881f001c2074755800e21f23a9c0070fbd050e00381428ea3001c3c2474d800e1d5a3a5c0070ea50fee00383fa8547001c1514117800e045a372c0070dc90dde00383768e8b001c48243e3800e0f8a18ac00706290f5e00383d6883f001c20f46f5800e1bd220cc00708310f7e00383de812f001c04b426d84da077a0acc1590fd904ee3f78797027620023a0c4bb15e2139a39ec2890bcd1b362b484410d991ce6413846e8ccf17243334007800e1daa28dc51b1529175e28d85d6846b146c11a44c18a36130200eca0500391cd660d801c8e6324ac00e472d8a36279a389c51b13751bc6639801c8dcf25bc00e469990b200721d3c3a700391946611801c8c9f25c400e464b936e00722eacd250039173e28d89ea8b97250c00e45c797a200722e2ca150039170661a801c8adf28bc00e456d927600722b5c89d0039159e410801c8acb1d3400e447188e200722b1c51b197d14de49b801c8a6727c400e453192c60072297cc43003914b6613801c8a5725a400e44a7980e007224acc0500391246489801c88d7305400e43ff958a00721fdc71300390f9e565801c87ab29c400e43b794f200721ccc9ed00390e5e4b5801c8727278400e435f921e00720eac1d500390d06295801c83a3074400e42e78726007215fc5c7003909ee2e7801c84ef172c00e42518b8200720ebc1d70039093e2b2801c848f159c00e42038a3615ba0ffc5630039064629b801c823714c400e40f18a5e0072042c533003900e6296801c806f146c45040358b8a0072019c51b073100a628d856c8023146c2b5400f8a360e5a003c191010a0b04014803301e200d42538007001e0d7c4618738801f004404280f102d60b9a003c011000e003c1928723006e19b450688bd07cd00d60198035006f02bc3b74035810a00e401a80370eb6132c23584770e5900de01c8037180200740428a170ea21514257866d0cc903c60088007001e1ca2046c36706ca0a9c17f4033810a285c3a2872d01e21d6c3a880330e8a02142ef837f0b0e282c24b867b0c8d00ce3a28191010a00cc0088007006a003c3948171023500a60088007001e00a43a2808d0e5100a60088007001e202c0c886270e961d540148bbb0652257c0b7c45107c204860998358811b02140b881210cf60232090c191006600d408dc72d01ea0bec5088734811b05c40088007001e202c046832302361c8c2548aa30c8d03c6019803508ee23d2047c3ff088d02160c8827b0022001c00787f30f3e1ca43a58755005204840a880850e72023c198833305820c942f982d2811f0c941ac408584a209dc09080f102a206440088007001e1fcc3cf803700661d54014823303fe079c04283e10d7e0d6c12c82790412083c0c9853911a6091c48b8b6902dd021613b812102a206443138011000e003c3f9879f0042023c046808506520cc410187410ece0c6408f824f048f153c008800f000e1fcc0be827704a21d2c3aa802915a62524469875109da139c23c842f17b61d6a0ffc277024205440c886270022001c00787f30f3e0084047808d010a1cd40ff83290e82080c15f8011000e0c5c42881af044a26e41f3420384661af4335864b094620ea0ffc191007200dc5108b0b0ec62ef43b341218322189c0088007001e1fcc3cf874b0eaa00a416081210e720c941698b9b08a20cc42f9412183fe0044003800f0fe6023c0468085024204b403782030e82270c52383e68243023c0468085094612ac1f382030e82262c0908c7c84070644008800f000e1e7c3a58755005228ac4af41ff84ee00cc01a80f50322189c0088007001e1fcc3cf80210eaa00a40c9834103fe080c16082d317760c944e1872312921d441db86bd0b4219ac304860107f6091a1dbc27704a211e43ad8011000e003c3f98085007200cc3aa80290ece153c4698a0b06f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x205603c88ae80bf01e402f45f380f217ca02dc07900b5203e03c8baa8fff01e44ca47dd80f224ba3e0c07916fd0d2603c83488f5301e4519460f80f2183a3d1c07913811e2603c8c8c8ed701e4558470d80f22eb2383c07917dd1bf603c88c88df301e45b646ad80f22b0a354c07916451a9603c88d68d4701e4583469380f22b92341c0790d051a3603c868c8d1f01e4383461b80f21bf22e3c0790d5915ae03c86a889e701e4352408380f2020a216c0790d45105e03c86f8882701e4347434b80f20d2a208c43b09f9020633d8080879f02bc54b4235846a088216cc61b05b214921e6c43f077d0f26265847708d10c5615a836285bf059404b40798b8e01e2040c4a50c8d01fe21e860880f301e43c4885680f3104c41280af0826209443b83150f820f3c03c808100fe0f241e6869305be21ec1738417082215ac2168872883b132c5274415878a0f0c1fc800c88270d3420a8417082207e418a88770f82104c33c8b010cf621cc5a3855d092e1e8c32985e90c720a2440787dd172223141ef8caf0e19104e43b83150f821ffc439841d19221f74209876b0f4610644c488cd101d104e0ff843d082613cc27e814702f2181e04b8419057e181a209c415082611d43d4480b88f605dc27e441d83fe125c5a384a5087a127c2e5841c8fff21dc18a87c1079e0f341e4808100fe01e420b84110aba17942c38647092e2d1c2548b568c5318b40a740ef8c6603ba1eec62907b91ff631989588fef04d448f47f38f1225223f2c789147d02de31680b68fc700bc4d1423585ee08d23efc2f706c51e0e3178aac8a4f151c29346ab85f61aaa069c47901a519fe31688d88ccf0bd41b244db8ce6199a010c679004111f626d847c8903136c240447f89b611fa256c4db095913ee26d867e888b136c222444989b6112226cc4db09b1135e26d84d6814b13ec05244f989f2029227bc4f7014913ce27980a489fb13f4052417582ea02920bcc1790149058e0b180a482cb059405244c5898a0292250c4a10149127e24f80a482ef05dc052447788ee029223ac475014911ee23d80a48887110c052443f887e029221ec43d014913c627880a4899b133405244c989920292263c4c70149132e26580a4887710ec05244a5894a029221ac435014919c633880a482d705ac05244a989520292277c4ef014919f633e80a48cef19dc052466d8cda029233ac675014905c60b880a48cf719ec05245cb84a225ca010c66b0cee0082216c293192d107600b8015001a1c3218ac1f90f12215c18a878308f210b218ac78910ae07e443b85cb062a20943c180530b8e008420b84110fbe11ac439854f019e17943ee8587048e10543d18cf711ee0b9c20e47df882e104413c8c9708d621ca18ac8770f12215c2e38783048e105c208875d10e6153c58685e504f2164418a87dd03aa103c481475d8cf20ad452045cb8b8e1e2442b8247082a104c0fc85cb0fbe20943ae8aef0fee18540eb845f0f8e219a3efc7830cf605dc11147c785ce02122e5c877082a104c2e587a987a6219a2e5c78910ae21ec2e385ca8f1321dc20984110aaa29823b5cb030cf2284a2e3c87709fe07e429e85c68ebb0cd44d845c78826105c29043a78b3a171a1cfc33f074d0dd637b844e80430dd40fc8021015e1e420d9c90703660e7c552474d85520a7404b45c58e1e24d42e246e785f21b72090c2c103f22fd409082e28dbb034417646ab82e623f22b0c8cb062d11766498096862b0bec4f14241862a1b9412081090ed508d61b181610831034e17380d2840300d4330416f85060cc41ad410b85ea042a0a2c2510b09050e1278679056a16641288600814b050c3e380a5105608043d48145046a191c25184ab0ac205ba11ac7a903f220ac45a888f0f1222343f1845d0922069c192895f19fa205411a87fc88bb069c192888b0a9e16445eb41458f5207e4052882b116a223c4468201028a205422e87e30dba161c192859f0d56222a36ec6451962265c2d3811111761d8a22ec59d0b4a21444cb4145860626b40b787e28287080405287a9028620540f381f9105622d44468a77034a05142c3845d0b421f8c1928bd688bb079c3ae8843111633045378b1f199d05160f3888d14ee07e441588b5111e191c25184ab132e30a444580cf148e1f8a0a1cb1910550386070814506cd042e18b831906ca0d8c1358142814b08043c480a50f8e042c19ec75302c2088a085c9790f5102963c48201111a1d7443581e7014a222c0d2833d14ee042c1cd846b0f1630ec3fe433d83ce29dc44781a502161d74421886b0f520cf42c385990b3e2c7c28c8513132e0e042808483115d0cf60d28c6d0c8e128c4cb8a07067a20544d689f70fc613fc157801c867b31b432384a3132e1e241a68941073606943ae886b06ca08ac17b87850ffa0ae43c5801c8217117442e40a5834a17643c48201014a223c1a6833d102a26243f187a9187625044ce87fd0846265c251812713d2042c20f442386ce15bc13c8980867b0d343d48941133a270c4cb851b0add02963c4834d014a08044c4833d0fc61ff417b87a90e9a0d92100c88d0dba20ac4708afd0402157421189890fc60cf43fe87890f522504003433d931207e457386390eba210c65e89f5067e23640dc85ad067a1a9e16186d314fe0c4a211c6dd11c208044158afd034a) (ReplayFast.packedGroup 6 0x1dc21f3c0c30c350e7623d8a4885af0e743c9808307ce1eb401082d702ee0bec15a836a87cf0e743c98083007a1e6c1d0c1770cf6088a1cec2c10f3a020c1ce83f107c203241f387ad007a1b543cd87990fba0a541d043e787e21afc0dc8a21073a020c1fa82d70042079c0bb883d07ce0d9a1fac44b0e5e1e740418627092e129424f8457150615cc1bf838109790fc61ce81e701060cd419f879b0f3205dc33d836704f20e843d682af07fe1e541f883e784f2191c2f885f90aae15341f343f18e5e1e740418627092e129424f8a0b150615cc2ab854d062a0e040ca84bc874319ec2ae85e70b0e191c040849f15060c5c11283f0873b0b04313839d0a9607044c284ff0e290e760f382c10e5e1e740418627107a155c16b844b0cf60e741fa83a1048624ca1fac1b90a06279417043a18c4e0c5425e439d8c6a2dc218ac37f13a230ac50542d7815e1e6a0edc3d314160e74272409f87a61b0c37b40838a3a027c19f833501060b5c1d081db0f721edc3e586790f2626740b4836713860ae442b8ade83b712dc04f8335067e14740ed82d7068a192418a8807105e093c313846509f60fd440b845e87eb20bc0c981a711d61f542d082dd11e2191c1fe8a1f0ff212b218ac09f066a0cfc28e808305ae0e8417d83f50629117e361844b08ae28dc3fe43f58eba147c3d643a18ef61dcc3c68679056a0d9c2de877085af027c19a84b70c4e076c1a383450a3a0e84361842f0cce17ac1fa85e90c9a0b5c232844b0932116e3ff861e87e316443ca41db896e14740ed862708b22c5c1f843ff8cf220dc1578929081e0d9a1f8c62708ca15540cf80ee862b1edc403881905cb19e418a41db8a3a027c1a28347066a12dc22c8627162e11940ed8b750c26185431b863508be0b943618555071e1bac1f8868e85cb187440741db896e147429c8627013e193416b85a903b60b9425b85391766116c1ff43f187ea0fc428b46c38d86139a054c4e709ca02a43d440838aae020a0edc1b505b62e9408d40838c4e147404f8345068e0cd425b808303b60e8625b846508b22c5c1d086f70ffa113c5ce8bc50c3b1ea404543a1896e11943d48bb88107020c25b8627013e0e840edc76103b50e8625b846508b22c5c1a283471952104a041c627096e027c16b84650a3a0d141a383350c3a1aa421686950ece07c402084b708ca020c38f8459162e1a141d0845f0c2a18645ba81890af616ea1d0c4b708ca0e843d484ea8ecf027c25b876185b62ca230ec4b70cce323a16bc61d05ae118238ac2e519ea1c5228ec44b013e12dc3138b290c560b5c16d851d0a7a1c5228fc2fb0a3d1476309851d16e91a0e3db8779100e20643cc82b50cf225e228fc1690f91109e3c089790f41027e25b84590c4e2ce458b88a3124e19644a280c90c2a18dc31a85a905c2117c0da82670712147c08d84270a72139404f842d0ffa203c34a83f1075a017c01f409f896e189c49386371672116458b86590c6a228c064894505c2099c30a845f0a3e109c27281b50b520e2408d85390d062fe422a83ac813b027404f84ea8d8702a4272468380ea12dc22c8b17124e196433386150c6e18d422f8427071e139437586ed0d1e1c6c1fa85eb0b75076e25b81db0ccf12dc102465b85ea19ec33381650ea60d8a325c6830d2915e617a864a83331a243ff8199059206e40c442418702205208ec8c5023a0f6c1f285790e4e01a42ce8766823b21ec1208d1d0ec21b0c08e45d78582338451682e4826300842ec876d0bae196c44d81311066191c25487f3034a069c3e788eb110104c644d865b0bae214c3b68647092e21ec254837f0fe61f940cf84570f9e319430a844d10de04c440e465b8bae161c2d087eb034e274444d45d790ee1f3c3ef883310fa222c24b84a91136175c32d87ea90ef1f7c419886510fa15a444584a910ee226a3efc7df0f9e0ad444047df90fa22343f58c8309520f941ed89ad0fbe207415c8856911b0abc3ef88810f9d1f7e432887d0b32226c00e853d0eda06943c587910fbe2012445cc8310f9222621e816b08f613f243ec02110f62a843f581a710fa207416189a8910325e43c8487d90f6191c2cf885118f121ee2518c8a90ef1664437881d135a257c3f58193055609342c1860090df16641f283db1906125c2eb87eb055623142bc8cf70e4d196e58c8a471039175e3c888530eda069c1928a7b135a230c67f846d11322074162880510ca1a1446686970bae1f3c1428bdf0aae176e02081ac8baf21bc17c85d718ba025a27dc02109f516f61cc874a87470e2c27f837f0a8a27ec3778521139e196c1d1813f04ce25342ed85bc90e70ca41ac419d8b2a16340ce486f849e075c24a419d833a2052062c0d1156a031404b486b834e0c9460743f9878a0fe41e14847908e198a433c329024104c618f82c302621a1c3428311061e098427945d7856e175a1eec4b707b9217e1ca803890bb1334332485982ca05e404b4857990612b41158784908f16a42a64843887a0f1241dc17106cd12860b884a109f101fe2b4807e905b132c332405180a2082a415c71b0b7519f624984d88c0f19f40bc81650c0d209e2ce8a0880f301e451a412180f204823c5c0790f1516e603c85b8904b01e44ef44bd80f212f2410c07915c11fde03c87f68dff01e437f470980f21c2240bc07911a5)) (q (ReplayFast.packedGroup 6 0x3fa196c17706c90ba63ca877501422bb43f580e7133e05a43d9827906ca008433d87e7065a26f4174432d8fd2031c06c832c87e70fcc1f783ac85db15c442f427381561e8a09ac67309b6216427c40e58ce630a2050c2ed0faa1fa416a87d70e6e06942ab8b19080e2c940d68bcf01ca24541698c3f026a028442682650d5a0d2a072c2ed0faa1fa42038b25179e06d458c87d30eea23bc46680af0fd60bac179831710a2031c06c80e50fc22ca4257866904e6160c04b8065150d101e17687d516321f4c05787950fd61f9c18b8851004222c433186470b86006c4f943bb836a29ac0eb42ed8eea1ecc2e887d507761ecc03584ff0fd214f417c81f905d60bb40da80c7165212bc19c8522877702bc3f543b9848e074205dc4b30c6e02ec38b86c30e821ea2177c14d09b107a60f485e685bf20dc3c541798cea05e2118c64104a5073e26c846882f305e416f836882f305e428b41b1899213e207cc78f0f9a073c44b80f903ae093c1dc40f981f21f340e7889700d6116417c803305de218c02985690772074c0d880871a2506c62b482a30eb6025c11881b085df1f3403584ad0f9a0be403584590b9e0bbc0638be687730be44608d1283ef15a40fb429d8cd61992118c44109a9073e3e680f90fd2317c2e840f98f9a0ee40e787d9035603e417c8049053a08c21dcc7cd01f2034448582318ebe1eba07cc1cf05f203e40688cea839f0be455381ce81f30be43ec804903560a7407c87af00d2158c07f88ab0772314207cc7d900920be4689892d036a075c431806b071611642e782f91a26314429c804901f211f407e80c716c1073e00981cf125a344a108c4c7093e13e20bac699006a07fc1ca819081f303e40ba8d1281f3344c0fc806b05f208c423d8211080e14f407c838b096a06d41dd8b60896b03e417c82a90412064c0ee440785f2021c480806b03ae30cc532871d06fe282c24b89e90e51084617c821103ae30cc496421188f6218c17c8087120201ac10887d9095a30ca118c2f901fd08461548c5100c2030421f851c83ef014c23d8842804b1b34012875a80d72694073882900d60c9417c80e7105201ac18f881305da03542fe86e70e92344c3f08a470da201840d587a704a6214420d8407135d01ae2fe82f905d601ac0eb81f706f6069c483888483ef0be436e87e100d60be4553833706ee07dc10482f10e9907de3f08aa7046201ac17c829d03ae1e9c3af856301fe31441dc801081730c5c18c83850b9901ae17c80b90422220c25a87e100d614940fb81ab18661d22292c06b05f21b9c55387490f4e0a7403488ab0ac508c603582ab05f216843738aa70e921e9c14e8757046101ae0d4806a896b02e410888830ad2093c442885b072f069c0ee4211910a08443f0859119be039c10887e1105202e429c81d70aca16a436442118ba2176405c801100a60be4689808712021b9c3a48061115502e617c80b91a26021c026821112023144373874884230e5c68987e1009a021c42d82f9096a220c1518211032622140ee885a896b16444e74397872a0e5a05ccd130aea220c02980e710520be405c81d7041e0aa44428a7b0fc102e604c8053073620fc3ac803309fe14ec1e183c10b9e11ec21080bf017208440da81930a4614942d9838d0dd61bcc34985c70f8212d4275457585f2344c17586cd0066075a2b1c2f90ae9107623b841c8777031c07a40f981f228c43d040f985f203e44308aa70ac616f438e81cf041b0044106429d853a0eea2e6c4c10cd116f607c88610ac62a9c17c8011041a08440e985cd0e9a03542de45cd90c2317c3ed45638326173438e81ab0ac517360c981a90ac7261c3ed406b80d60adc68940f981ce208c2b180f88b7b0be44a787a08ac70be44d382ed10b6031c28fc02115022ca207cc0af10c9039e07382f918ba03e228ec4430021145e33d8368895b06d4377445191be218a1dbc6130a450ece029847b01f903e620782f90d56158c07c40e781ce0acc68940e781ce0be41b0428b851629b4441428b896e055c3d64229890620520b1c17502c6025a00cc78d0f5a08a43f384ad100211445c883df118a291c0b3801910a234bc5954229876602bc58787ad11321e341198cff135a200440c8851062e23341148b8d05e60bac06c80e509ae2cac0328273012d08a61d980af161e33fc40087ad135a206446683251186226418b87651096213438182c50d22069c3f985730516160c114876b10d619a404b8381095e02644b6419b864a257c294819b0d1209f43c443b38f1a02bc44c83b30f5a0edc3b28cff034e26b440087f31032218438988cd10a2199429884d6876f1f9c25688010a2e22c432384ab16560edc5238818876f0c0c1db4517895a20043f3885108a320641dbc95f08a2330a1d9c3b309521eb21d9c6470b0e22643c687ad02d604b420583b709ee13f426684cb098e02d404b88b1165617345ca81a7076629bc0c843b78f5a191c44c878d03f21d9423d847710c2271444183a3062a069c66187e711621cc44f48911012d029621f80a4851714e401b8cd1138a0edc13b81d705ce159213ec28b04fa104a256c76510960ffc40c87e70f5a23143c680af11322e4400c818300d212b40068d2f12521d7a256c3a7131606ac08743ff863e219a0e8c1d10f8d0fd63e38471036a031c3e143f185ae) (ReplayFast.packedGroup 6 0x4b4254845308461faa05bc0790faa02843e8809b018e035c05b82fb0f66267454381c1041a191c2548c9d05ce15bc0e7420d81421f442bf86630fd60cfc2cd41c18fd202843e882c10c4e0b8a05bc0790faa05a41b2409b80f21f5404d866f0fd5026e03c87d5095a1fa404d87b30aba02843e88391038220dc56983f501421f4405b87d70e6e12bc33f81d1036a1f1a0e8cbcf052a086a0e0c55d0b62070411e409b81361f4c1d2809b0fa618e41c880a1073e1f4204dc3910c9208342ec809b03a20b9c424835f05de11a20e8c20d03a20b9c050873883a3074417380790faa159c069805305f61c8c19b83f9078a31a4224409b81421f443f483b50a86026a1dac7e9041a079c22c839b00f202843e887d70e6e0d1c1a285430b620ed45df43918fd2083422c839b00f202843e887d70e6e14e41c881e7048e16c427f88a701362efc1a383b5871a09cc37685890b1e20845c4863715ad026e2d886271556185c04d82e3151a19621d2c0a1189a1f421c8c0a10fa21ecc1c88a2101421f4417383b507c10e4632485d901421f4419f87d3005208341738223863212d4234420d80f219ec3ea403b80f21f5401d87e70cf202843e88a110f6623ac2b2403b8fd202843e88a110f66145c16080790faa189c3eb87370bb2153c1698193033e1a4434287950eea1bcc34b86af02d20bec111867b01061f844a3851d036a1f6c4348429074a21c401d820d0721027e04f87e88a2f1fac28b87b300f21f543ca877502d20bec48c45658f2a25e43ba451d80f21f543ca8a990ee9145e0508a110fa1135e24984038296135a1a9c5d911d615a4300409f8a7a153c23587e680f31fa42b2809f0b0e01e401e854f12ae0d4c4e789f906fe10a4149828316c60eb42f285bf149600fa1a9c5b307d2159404f858700f21fa42a7895701421f443eb873706a60f4420185e70b9e16bc41244038fd201e42a7835315a61f5c39b819f0d0a01e414987b305060d4c3ed809f0b66100c2b285870fd2153c4ab877501421f4431387370dd613cc45287e1071a0eac2b343538fb6027c2d9840307d215942c380790fd2153c4ab80a10fa2145c3ba86270fae1cdc28e829305061ecc16083530aea13cc45283330ac61f84170876b0ace0714348457585821a3c4e3844d09321224665861f030e086a28ec5b307d2159404f858700f21fa42a78957007a145c05087d10c4e1f5c39b85e70582173c2d184f30b8e147439085750b7d168e19885a28b9f054c199835a8a3b099c160868f0932158c66585c70a3917365608b1f181216fc22a8ccb0e3116ce03c85d9013e256c2d98a868b7b112c2a789570c4e0e042de816f06620a0c2f385eb04ce138417082c901dd16f65ed87fc8b67027c28b859b99621f4a2b2c09f00f200f43f585d90cda256c2b28a43150d159604f8775094a102c3ca816b0259027e03c803d0fd6027c336864705bf12a43ca409f81421f4416082df00f21dd43f486270fae1cdc2a7809f114a054c19985630fc205f435f83e1093211e4063835f08de07141c483ab1029027e28b8079007a1fac3f480a10fa2189c2a784d90fae1cdc04f856509e615d40e286848aeb311c2d5821a813f145c03c803d0fd61fa405087d10a9e13643eb8737013e1afc198841314d2086a04fc079007a1fac3f4854f09b2027a2b6c5a91695136614b8155085e14d204fc09f0932126c05087d10fd201e42a782df0fae1cdc26c88250b5205bc1418a62813f145c3e9809f0c8e1e5416f8079007a1fac3ba852509b209dc13d865f0ebe326418c8a870212019404b409f81421f443f486270f2a0b0416f839b00f200f43f58737092e128c2558525150e158c2b6827709b2189c16085630d7e0cc42b586b3013d136605087d10fae06d438386f10f65027e31382c1128e027c25784d88adb02843e887e90c4e0b0424b85630f2a128c2558a870ae601e429285170fae1cdc2a1856509e6332c0e2821a8acb229c0e383311999158e5b4853b86660b8a10dc2c10f861afc09e84f308261b3c3428c0d043514960aa859a85bf0b7c3ed451d8e4207142df435386aa0d4c09042df8fd201e42ad803d0fd61cdc1bf82df0a22186422b84970c8e19b424d84990ffd138e254864685bf01e42c7858906fe1fa401e87eb0fae1cdc16f86470cda1fcc0cf869107e720543b58b4c85bf0dfc24b845708da1134606882080f31dd43f485170fa61f5c39b87e7015e1fac33582df0fb621a42aa879509c61f943f987b3033e1a1434b8871071214742c386470ec6125c25184ab0132115c543803f089a15cc1f980788a3b273c39a42df873602843e887e7015e1fac33585170fa61fa439b87950a3a191c3b184a309561104543856d12ea14f42b482df0f6514763ca85170fa62144458451781421f443eb873707fd138e254816b0c8e22c426382110bde198222fc4e309c2117c06644db8cf6191a26cc2770cd1135648d80f488a705a43f480a10fa21f6c04187e108f2114c07b423d82ae12bc11e44538fb6012c027816908121fa405087d101061f8423c864908a6288423884b5829619f2229c04b01421f4419f87d312c204243918921198d03f60b480a10fa21fa417d805301fa11e43f0808312321faa174c4530c3d09ce2f382730bc9028605082e905ee1dd2256c6790fcd11f623d8407809e))) (q (q (ReplayFast.packedGroup 6 0x161c32381cf8ee601cc2ab8679140e1dc44fb81050956128c0e7877881bf066c06f877a844f12dc31c8ad68337066c3bc82a30f1a153c067803b118a1dc44668b9105761dfc2d282270a9e0d343b98301148a0a4c5ae42a3815e1e4433580af0f22198c2d4866509220d340fc82b10a7a13fc3c08523036a0bcc175814d06020a8c38885690b8a064c028419b815e1e44039872b0efa0c7c3b8819b12be00ec60683bb0f1a19ac35e851b0cc50eee04a8529052b1e24141841280e701cc336867b0f2205e6057877a80e71e3c039878d0e561df40bc877707761dec297879109c6151423a87870ee205c43238587024e040425e81a705a200ec14a854709e912f62a781f915a6276453785130a0612f223ac4e30f0211d4039852f0f220eec3bd877102e213dc27e8647095e13141fe867f09ea169c658877889c714bc3c884e300e61e343c78c8500760b04395877d0b0e16942ce89ab0bbe25943b886290a8f21443bc452f8cca1e3c039878d0e561df425784c709961e1c2a3852f0075151e2a78591034e317c64285130a0603ba297c77109eb12a463b86470b4a25921ddc72b0efa02bc1ff87910ef233fc3b8803b095231dc32385a512ca131c64c41798f1e01cc3c6854f02f21dec05787910cca20b41dd84af09ea1e1a1ddc1f90cca198c41684af0b521e1c59483bb158d05e629787910a8e0bd462e81788a8f1e3c29787910a8e1e1c61684af121201cc3c687731652031c17981b504ea2f3c42c8b268a5f1e3c039878d0a9e196c3b98a450aca1e043b8864902e212a456d864712a22c9c2c385eb18922f3c21081b50a5e13f22b2c0730f1a26ac2c384e389c61dc22a3c4cb185901ce33b838b0f2202bc3bd8545192200ec3238587034e1e3c039843d13a21e02039c6770a8a191c3c7838b0f2202bc3bd8c910076069c2c38a6f0cee1514323859f0f1e0e2c3c880af0ef6324401d81a7190625942c389d10f0207fc30384f9099210640398770871719dc2a38565071625d42788b5e8acb19dc2b085870b3e16842cc803b12ca131c10084ff0f1e14f467445618cee191a2a3c6770a8a320c33b85450a8e19842f686468a8f19dc2a284c710fe25922a2c4a90ee10e2e24f8544856312441cb803b0b42198c2d4850507161e1c3aa82b10ee2018c12981931901151625289648a5719c426582008a4f07fc29545218d0a0c3a28ec5990b3e0f3a28dc5c30209145e19d81c30d7d141631185b682af151c2d88429085e109419e850502ae196432981bf0c26185431a880f0a421a3c0388b928a0b151c2d88429085e109425b84bb0dfa141454d8b890a4d13562c18316896b10f440544ad88f613da229c017001a00541bc442b8c622faa211c4a509522a0a1cfca8f0bc9085e282821682f319d40bc839f0cc90ede31183b680e312e403843f5885e081464b43b58e2e1b0c27943b38a0e06ec61843a58c5a0d1c354870717c90e86317838b16f21512157c2af00750e7e266875285cb1fbc4148833010620c2145c9f3045a09c407841498f5e05243d887710cde08c617d89ad03a7277401d414982920e843b84185960a1a220a4c1490f2e0cfc1f88639058e189c0f38c4d127e1afc33f8aeb15ce1b544d684b30b5a23b4189818511d227520a4c0e70ee1042e1a681e7007609cc15389ee81bf0bd417240b185ea2bb41cf4037821619e417a82eb036a2bb42bc81e701f200dc32d80b102920a2c1cf40b185ea0c6417581d302160524514875101be0acc52e8361023215840588117035608c21cfc0e70f210e4627f817b015e0e8a19ec4b3174d0cde632842b090a13aa187c15302aa13ca177c49908ad0b7e22b844d10290ae65fe803e853f34242224295858618e419f830e847b1fd407387be8457153c04f42158f22020c3c3420d8ada0d9a055c5b1071a1bcc376820d1272179c05584250b8e0d1c386420d8b16164c5c48ba7082d075614488f8839f08ac42b874b05720d9a0e0c63906460b040fc830f042a195c5758a7e81fb075410440a181f2200a04fc1a70a3101e631c839e80e719ec41d403b80f21f5404f80730fb61fa433d803b0e6e0b443f9409f80e61fa43ed803b0bbe161c323849705a211b2039c0730fc202843e887e9013e020c16f87e901421f4403987e101fa027c04180790faa19ec323858703821f9c3ba847b02ee13f4210829e83831fa403987e101421f4404f808300f21f5433d843d10161dd207ec7e900e61f8405087d1013e020c03c87d50cf614e42a785570a7a1f9c3d9843d056a181c1b3409f80f21f543f5866f0fd200ec3ca8775013e191c2c380fd12b611ac1688a6e81fb01e43ea866f0cc615fc4ce8a86813f01e43ea87e901421f4403987e10fd6027c3ca86270cde0b043ba816908960e6c01d87370956128c54382d101fa13fc3c5861f0f6625e402982fb11d600ec03c87d501421f442ec851b0fa60c1c26a40fd8cde15ba05bc4b101dd01ce03984790ee901ce039879481370cf45204073813601e43ea80a10fa201cc251864712b602dc42887750fa605a419f836715b21faa05bc0b7018e070205bc073013601e43ea84a30c8e256c3ba888901421f4416080fd06be26143d940738eea026c03c87d502d202dc03982fb01fa0eca039c0790faa05a405087d107361ecc41b899d01ee2a1c027804b00e6) (ReplayFast.packedGroup 6 0xd6412d807109e5036e2a58bdf07661a2434086850e061a5402080db04fe0c3c27983590282127213fc27f13f9036e149891501b606fc1874057806e1e6c09f87970f3a1cbc3d083a100421eb404a842900ae0ecc48a82810a41015e3d084290f5e15243b886230f3a1e4c03587a500ae2f0422783ab06fa192c01f43a18f4204fc3cb877107420f340358792879b1e7439787e48767065c16282d287431ebc3d08549027e00dc3cd80af0f62188c3ce872f08961e943c183a113f612e41d9413f8f5e00dc3cd80af0f621e5c3b886230f3a1cbc33684470f26152c1e687a1001e10743d3844b0f4a04fa1e6c0370f3602bc3d8866d10ba1dc423d882d0f4e00cc225847d0a0e025c663843f079a1b6427e45078cda2dec33284c708462a0c21a84fc88fb05440b1891512461eb2223c0370f3602bc3cb877105f2111c23d805318ba058c612847d012d111e3b8879700d6112c3d787b10cda188c3ce872f0f421e9429e813f8f060e844fd813f0767141c66242b38f5e15342d4854b0c460acc19a86690f610cf659487a684631a0434a848304222054210844706fa0eb404c803e806f00dc3d686790b5e00dc3d686790f5e14f43c9883d03ba1dc415882350f2d055e3c987990cf208c201bc7af0a7a188c3ce872f0b5619bc33d87b10b620cf401b879902921e4c0ab83b30d12208449c40378b5619bc3d885b1006e231c2a6879701da1dc201bc5ab0cde1ec43d7853d0cf629b40da85d9069a1e743978793006e1e5c04180ab07360dfc0ee89cf085200440c98591075a0a9c38245ab8b561e4c2d7c09b0ee116ae3d785ab0f2e06942d6c54d0bba29ba2d5c771118e041e17b810688c32f6c5d9846116d21bda29dc03115490326064853a8b4f07140dd87b48b4b1cac39d874301ce1cca2d0c0190f9516760fc853d09fe0d5c1ac8c1d014e302a163c2c716d22cda145cad30a3214542c788170a060b7a0e7c4ff074100ee0e7803a846708cc145411d823a00ea2cdc82700750e9e1d3803a820f041c01d45938e9a00ea023c047007514ce299803a81db03b401d408d811a00ea003c0070075087e119821e8b17247401d45838d7a00ea2bfcc7d007515d6550803a8adf33dc01d429b84660a6a2b2c75700750b7616e803a8307060c01d441b883600ea2a3c8c5007515161198b8c8a5f240c01d451b8dca00ea27acc91007513a64aa803a883f107c01d44e3846627ca26aca47007512ee4f4803a891b262c01d4481925200ea23ac8f100750f7e1ef803a881323fc01d406380c600ea030c06100750916122803a8493092401d4225844a00ea201c59d00750ed611985a680d301a401d42a7854e00ea15ec233057908be119822e845b08cc116406f80de00ea036c06d0075019e033803a8763169401d424d849a00ea129c25300750b662d0803a835706ac01d41a9835200ea154c2a900750aae155803a855b0ab401d42b3930a33bc0638a8b05b1070623b84f680331eb43c6889700320bec1a44019803220bc0b481c1054319ec1b241c1803220bc1808899112e039c400816910961d940418883076208cc1b0875305660a8406b894f0812042440c833f03810ec600c882f073f336401d40198032225a1a4c019105d087610e803a860319bc04d426784ce09a435f42bb82821ae2158c2c103f2260c0cd424b849600ea151c7ef00d61ee214cc42f0bd2029c2744103889a12cc31b86210ca616d42468741076a1b0c20986b70d122c140814185807a113425986370c42194c2da82910e821b0c1a4818508250a3e31a8b48842f16ac5474215889a184435a861a839f1b941b3419b834a1e2a0a6c319062e1304085c953080619a2055c4ff0b6218b45df88a7067a0e3405586f30dda1b6c41085e50bce10bc14c40e581be01cc072878d0eee0cfc324821507c2031c33f84af067e18e455589cb0a6e1202072c0df0eee0cfc31c80730c9208544e5867f095e01cc24080df0eee0cfc31c8649042a18b449f8655018e16a463a853708e62dbc1d888dd0ee5037e3c7809383361dec049857903361dec04980b101be1e34039854303361dec04980370ef20bd40fc872b0efa18e45738aeb0b62089c56b833d0f0e297437d877f01ca085c547839f0bd2164c1478a9a81cb1cac0858770812729140cd877b01be1e34049877301ca0c640e787910cde198c61685a909aa124c4b281ef007616940a6877083df0a245d041cf80e6037c3c6809301ca0c64080877305aa1df424686930d2e1b140e7803b118e07541448a930b2210bc2f38b1f0b6a07340f741cf81ca066c06f878d00e6024c3b9877d0e561f94119831902021234349830315a6073c114809907be1dc2114c697008213cc67289da839f12ec57f8105882e1a3442686e1186d03963bc80df0f1a07e4039809315a6066c3bd872b135a00ec3b88a07102e115c1c080e50f2230b425784e70cde198c0a8814d0afe041456d414d83361dec61680df0f1a024c0fc8647020a15bc5bd84ff0e5a1d2c1798367029a1b92072c4570c7202ec35140df8336037c52287730aae1cac3be80e50b0e16642cf85190a262c7c4b283810a0208a2072c0730ef60394395846b0f2207e43b985570cf21df43238497039e281c28185010176090422b40e58cf20a8c3c880e514de161c32381050ee10a8e27f867914de)) (q (ReplayFast.packedGroup 6 0x3c01b846b0f59011e00780370f5a1ebc1f8846b0f6100de3d780250ee2155c0d28ad300220c0c007879d0e5e01243d382d70f6200dc0238089062a2a040774089834a0b0428181b90d7e062413081d080db02dc40a40478f5e00943b882d70f62069416085570c4e1e7439780470cde205c3cd82930a4a158c3838bce809300940368049008d01b63d780250ee206942ab8a070022003c024806d0f420dfc4e88c2b08ad01b623b82e701a6019e0f2846880931ebc3b881a5058228442ab8627001e1cbc3f988170f420b9c23c835f08d2031c25787c305c6139c36181bd0fed011e33d866d0f3600f43d84037858202443cd866f043d0096012800f015e1ec423587af004a00441818cff001e02bc3d883a70582189c3ce872f0f5a153c01b87a701920124044866d09b2011c0da86bf01b60cc41ba4047804a004467f800f015e1ec41d387ad006e0224336831902161ebc012879300221dc467f800f015e1ec41d3804715060fa43d6854f011219b426c862700921e840298247006e1e9c22585330f3a1cbc13d806d0e52044c2c980970416019c21c819301822b4c0a8881702de1182036c1ab00da1b1a023c7af002200943d6854f015e1ec400780890cda13643c98627060633fc16080490f42091c1d380370f4e0324299879d0e5e120c06d81b5010a0e241e984af0cd209ec18c8115022e164c023809681b71afc19888250796086a044c0250ee21e4c3d78627002233fc02487a100a6003c12380af0f620e9c3d680370f4e153c3ce872f0112136406d8a830d76199206dc627058203242a783e907fa0ec4323840107820e241e9844f104a168c05cc283176e05ba044c47b0cca12bc2638bb315060e241fc40498022003c05787b1074e1eb401b87a70f5e153c3c987710f3a1cbc1cd837f1416012424b866d0c8e0c542c383b1033e1cc45b18a8302c608c201bc00f015e1ec43c98771069a1ebc3ce872f006e1e84024866d105901261bf854f09b210a43f981c9075900de123805308f20b9c20283f9150500963c987af001e1e74397879b0ee21d7404d83010f5a19ec3d880830f4e00942a787f305161e841bd8566804b003c3c980110326069c17d82a70a5e05cc207821d01fa012420440118f32003c3ce872f03f20b0c008879b17d21dc458c89ad12be1e4c0c9819f000a1b2c012879706520b8442a81ca804b075c17c8d13154e0aa410440118f3200443c981490f5a055c3b84011858626b40fc879d0e5e06941698771006e1a2401280890f6224fc3cb8107004219ec00887ac811319bc61d80890f2d00de3d7855715d2013431c879718761ec2012c7af03f20b0c0d28557140e02944d6879d0e5e00dc0128acd198900de3b887af0aae1ec401b8c3b13261e5a052c63b108900de3ce872f00ae00da044c00f0a5a1ebc39782e30df2199404c84af0ede0cf201bc79d0e5e1b4c5a1803680af184c31e82410a29013657481b9061221d201bc771001e1ec4337852d081e1ebc3ce872f0d121c6c20985bf0132107c23586650f5a12bc1fa84cc804b1ebc0fc8993034a155c1618a07135a1e74397863913ee0fc449f8ae90a021b4c3458b43172d00463d786210aba2bac57386390f3a1cbc0d280250d260042012c49903090046007872f0d8a13cc1fb8ae90399003e01b800f17d200dc3cd800f064a02bc3d880b900220c5c18c821d0982025c0a586688023015c01b879b001e1dc41818325055201340448099004a1e5c27f87af0a7a02e43d688a7058202bc3d886230f3a1cbc00887a101b62b4c48384550436071466584f30192158c3d3866d02c611dc26580a481b70b44007401189fe14f4453839b03ba273c00881930b12082c0da821a817300dc3cd80af0f621ebc02b800f064a008416c82ab0ec61c3c3d082d103b900963d7853d006e1e6c05787b10ee2015c00783250c461cbc4d282f900d6120427486e71a2600cc1d18729010e02e401287a080af003c01b879b0ee2015c3cb8be901b602bc19287b100420b643b181d90c8e0c6404380d112f9036e02b8797006e1e6c3b8800f17d21eb401e87b10e26076433680d90299015e3c98a210f5e15342d480370f36152c007879d0e5e0cd41a7833106660d443d880570f5a198c33680db042e14d206dc0370f360cd43d8800f0a9a16a4331866d00ae1eb41a887710932025427389b50f4e12bc3d08479056502562588b1280af19ac331400f806e1e6c05787b100ae0254335800f108e1e4a007c0db006e1e6c05787b1012a19ac02b800f17361e74397832906621e645fa85f303260b6415586470ec6094c16e8a1f00ce2a0a06dc0370f36015c3ce872f024102563d680370f36015c0078b9b1a321cbc04a84130f3a30345fa400f81b600dc3cd80af0f6219b402b82c11186003c12a82d9027d09563ce872f07fe1c4c3cc413f855601fa007c7af0a7a00dc3cd80af0f621dc4311872f0f42003c1d183c90f4d036e02b883d17e9015e01b879b015e1ec43cb87710f5e1e74397813f00ae0e6c06d879300d609fc34586850d66095403a80950196147c3d6427f858a2fc212ac0370f361dc43cb872f0f3a1ebc09f80570736036c3c9806b08b200cc225805305f2188c357827f02a2054c18780cb04aa2ca426f84e114160dec07a80d5012e1b343d6854305062f1a13fc72f06ba) (ReplayFast.packedGroup 6 0x1fc304843b0aaa243208cc53d01ad044e0d181dc81fb19dc07e40d781ae003c33b84a91905042e1c086a281fb10f40ff85ca80ff0ad403f40d781ae30f4071c08114f9035e06b86770216191a06bc0730b3e005c006801506ee0de416c8587034e27444ae890d087a07fc23d83bc80ef19dc06b807701c6161c2cf82d9022603f42638c3d034e01cc25a89d11219044e32280e3822601dc1c5817701ae19dc10884230cee01dc071838b026a12d42668419012e1814304803512f6080a089c077088619dc33284cd08b9042e24f842281c70a9452840778cee042c03b84a50822248c0b1838a80ef044c2b086770922035c08c810b12ca005400b800d06ee0de407e84cd09e219dc4918077121a132c07189ae823319dc08b4113822619dc08b8c3c82270b640d389350225045e263866482270b642cf80d70cee1764100852b098e233c00b800d002a0de41c981750e6a14e408b410b81ae176407e84cb098e044c2cf82d9119e30f400b800d002a25941bc847b121a1554085873502ea045e56f81b5050a33c2089c67701fa13bc323410b872e29f207ec6770cc9038e53e8549039d035e33b8c28819f11e4071403f8f761ccc2d087bf007e1f32062c5930356092a01ec7ef007a200205bc0fb1061027e00380af0e8602dc0d381f9013e031441180cf0c32035c3dc8557102e02ec22b80db87021ffa06bc82f09fe07fc3098007002220a417284b703ae03c42d48bcc819f001c05780b7013e0314411882f0e86207c0d381f901ae1ee406782d505820b9446180110a7a241c53788170702163411b80bb102a071443a401188f2014c2b484a705ce0044202841481af003c0578743103e069c0fc85570a262dac2c385950c8e125c3fc80bb102a0ecc11c81ed036a06ec0ff8494819f02bc3f787b90abe0a8a04fc00f015e20bc254888910460dfc2aa8a9f013d03161bf8555015e1d0c40f81a703f2077404f85150b1a16543ff86130a060b7c24286890ca61c5c41540b78042001c057882f001e05a444b85a10eca069c00380af105e19ec3f988611312206400c80b705ee2004041810f11060b9c23c8222816f1d940d385a1015e20bc33d87f310c2262440c80b7009e03144c68882818b020c4bf8321100102de00c8361057a09ac18b409b82d6003a02fc2a706d5001e44d8791019e02dc27d809b000e017c3e780211132031416081f910a61db40d28a110b5a2b4c0078817023a20744c9804d058e1a24068c71b082616fc51240b7800e033c06288530eda23841ff80b71039033e06280cf080603443238497069a15cc02f87cf034a026c00382c103f2214c3b6800f10da04c408e81690fe60b4c44c881d0516219415882c7009a264c1c080a900da12bc443853701ae00ea068c0c5019e001c429876d10660ffc26a881c819f003c062813110f622643238587076231e4241805f0f9e069404d88530eda2b4c58f82411811031600781311132017c3e781a10136001c3b685910e7a011c56985cc8137017c2ab87ce80bf017c00388530eda026c1ff881d19fe02de007886d02d6347a04dc05f1066238404d406588f2004202fc00710a61db40078065106613ec67f83ff103a017c2c3864709aa21ea02fc00703ce017c2d0854f00ca20cc3b68853007e219405180b715a60dec53785bd0ace221a05bc00710a61db42878957008e067c16081f9181a1a4434284130de61b141998563114a1afc3b5838d0756072a051c54f0516067c60686910146255c02382d11736104a051c5890b1e0fca01fc54f06fe1fcc4e6819f181a1a1434b803f02aa0cdc410895680cb003c0f3805f0b4201944328c85073d0196007800703ce017c2d0854f10a61db41cd839f034e362c2c8809f15a6144c1bd83810a06159c036888680bf04c400740078f22001c3e7880501ce20cc02f88530eda003c09885a100ca20744af831f011330341dd4065800e1f3c44d880501ce20cc00781310b42153c06782f90a8e233462e83df0b26031425d87270c8a15ba02fc0070f9e20140fc889b0f22039c17c806b1066003c098816b0b420e742a7886507221742003c791000e0224007805f063e20741ef885102ce019426a8c7880bf001c02f88530eda06942a9829306ba16e416987e517be054c1628685045102462dc835c80bf003c0988898800f003c402889b026222643c8805f106605a444d8131113215740034089801e226c098805f1131019e0b8800e80bf0a242c881a30aae29bc2f380498b22068c25f8b6516d62c7c0af81cc808f099c2f3825904b61afa01bc569136500963108ae68023091c02983b901a61d12007c0250f2e00dc3cd800f0f5a19e411a8770801f00443d780250f2e003c01b879b0af21e4c2ae877101da0bdc3d54037802200943cb800f0f5e1e743978771015e1ec423587ad0ba220f43c9854f0526033c5e78481036a0c6417980c701b2035406887a7012e0e1408c832f1652026433284830b5219b43498ba3097208a2012c00f006e01243d880af008e1e9c00880250f5e155c31383030f3a1cbc508877101120d141a380910f860e940dc86890dbe0c9c14381ad00be1e8417380d308f2019a048c1a505b6033467081ed0d66028c2b540898d7e0f840dc81bd0d121a2c36f871b0d660c9c0668b6b057616ec32e86130c6e22dc2ca88148093)))) (q (q (q (ReplayFast.packedGroup 6 0x120404b400388b20e6c029845111c629d43a981611295000600181a70001006e016802f0f861cea000c0030036055c000834d006200ac27386c302a6010439d8045063e303401f86d708260d24195859d08d501060fc84e702a61b0c1608b4100821afc1988c0d08250106168818119960c3c19888548057000400d80030062055c0fc834d092e160c1a4803f008a0b045a0802a807f07e418f82c316820222018c157001e0d341b887470efa2d143f883d305a2125c5cd858308360d2440483bb06521ac406683e08007006c00081f9001e0d344af8003008a0b045fa8b4101720b040fc802b09ce1b0c272856306a21afc1f0803119961abc18780cd038e076c07740318386071420986b108bd00ae0ab834d092e11542c180a30691000e19282d317ea0b143f8873b0d0a000c380807502a626fc04584eb0fe610ca00dc157000207e4007834d01be00ac030807b12be021c01f84970956128c27386c309ca0544035807100620d2445881410d3a2fec00d81af0ac900c601884290aba0a4c0f681f500821a5c34a8685036e10b2035c2f900d62ca40638aa701e901c63db84d515bd00fe00781f90056055c06f895f010e01841a685830692153c01887f300fa01c401f407d95a60a4c0f681ad17f2010411486950d3610b43b581b7199501ee00780010056055c06f81f9069a01ec03e8583018a0d2418f816f00620eec34481a50f7501f6000807b001e00ac0ab80df03f20d3424b84e500fa13540a0834915fe00c45a280eb0f6e23ec1dd816f0d1103ae2b98b45032e03ac16f4141804230a2075c57303f20fac40a844d059e06943db850d18fd01f625184ab034a2b7a03dc0df00e30be41d7806a80c300ac0ab80df05aa07e4007834d00f601f40a984e7011613ac24b84990b060d245dc8061019e021c062819f034a01ac2258bb300e21a143f187ff06b61bac2f086c1071d033e18f8528818b069401f406182a607e41a6802b02ae003c27384970b060d245dc849900ea037c4af80dd0a9e1a4c375869700c201ac01f82930bb501860a98bb909d6112c5d98071071e0d6c2f18c48807f106c3db402b82ae037c1a68325005600fc0a984e7137e0d24235853d034e205a015c1f9005600bc232806b03d61cca01fc32502ae037c16a8649001e00fc1b88b4507a6125c03587bb1ad203ac142898903422f7c1a5815104c22a7411d403f834e000e19282d3058a2134342869f04fa0d741ab8155061e098459e4001895e0d340ab81630002037c0fc80311522000a018c02d0062057c0f9400382d60004001800f02ae037c043806109c200fc166884d10220d7201fc16b02ae000406f800f0006018421284e10842153c0fc8525010e176425780cf018a0a0c1ad826904ca199433485e7188e2f3c2c38277007e17443db403f81be151c1ef88511722018c2e88adf0c8600fc2068724819f176400080df095e12e40a0806b06b22c2c01f87c511f6036423c81d908e103160fc882507a20312030c525001e021c25784ed02a6018419c8c96818b13cc3528685089a1224420406185060d5467d84128007003c0ab80df010e125c24c849b09be13742a7841b00061edc03584b90a6a0a0c14b882480070a4c29a400182ae05ac0fc800f069a00040018349152201141608b4100c202e63be8087968a202424b841a80c30aec2a780a300c2021c22a8524810f1a24209406184ce02e2022c00f0fe21fb43bb873b02b22e443de848100d2060c3c2875f04ae166c03080450f6a0bf43f280f519aa033c3fa4003895e0084332815680030b14001816b095e07e41a68649053a0d240438181030e031415d81c30a9e0b14001800103f2028c5698817140e0e04292861f09121a92062c89f0a2a2b4c50383810c3e1224346863e810f0d3400784af04fe0c9414e8349058a05fc0b581710fda227c3bb8b910902067c28187bd0ebe1e140c4851300d2060c69780870426161c00683d5018a321c3da4171864a05ac25786bf069e0cc433485a9000600042a7819f192e2b4c217821a82d712bc0fc831f0586257c0b5817116820eec6068b450fe2137c439417183f20c7c29482d501be05bc0b8806b08b2354c1dd86b10d12032c231417183e60eec3448b450f76137c48a416f833e257a0b5c0af000e0d340b1c29d0691057e4fd806a80c3021c2c980610356094a0abc0af000d053603b8348804f06ac0134139827223b20a5c3b118d905261128584827f0fac1f78518826b00ac01781f08263132c00341038932040a096c29f0bfd0476096800e82330c8c50840fd8cf20abc16c80e30902025c492836681c7110445640d78c06161205bc55910c5027e251800e80ff13140e0407780e601fc33b849f00ee13d40bb84b5013e11dc1ca800f0c8e02dc2c382fb024e124c25085f70bde00e445c89cf0f7d02de03b807f093e19dc323836b083217ec0d8409f8cee01fc24f807702ee13dc264841906cd0206428800e80ff01fc03bc077000e02dc2ec8081001e19dc25485748103027c039407f8cee035c29c8081187a038c15a807f0c12218c21d8a7d0a7e050a071c081187a035c3e685410ab2218c07e80e28103035c29e811901ae155c2aa87bf01fa2b7c2cf80808233035c08c8143023a167c00b800d002a0de42aa871d03ee01ca08ec11902860ad406b85390cee) (ReplayFast.packedGroup 6 0x8fc02c811c826f1f34418809b034a257c40d848100ea025c031812d835e0472094c37f0aaa1ffc288405180ea1204028811c824706bc0188647013601dc23d84fd07fa32c41da4121805a04841ae833106660ea2037c3b100dd04560888129048a0c6a079c28911a901fe031811c80f3127c0bb807e8077060c01d40398ae20e5403c8039008216a439f84f881c70abc12980e182460d9a06bc1af0c8d003e0b4811d01ea003c04f8990806b16a42a68034818306e440a40998632042404b408b86ca057428d8362811305b404b407582120c62028c063012d01260578051009220a40ff80770b3200842e5842100ab23cc5cf4051894e02bc024c25107b61d0c40f882300ee1664010812d049e1f943dc403782e2062a011c18501ae064200ec0490281005633c8009001b00d40c5400b8646206a004c00b003e01d400482e7071207fc03b85d9069a04ec0f7808303e1002e02a82d900ea003400582b507ca19e40ff8319022a0e6404b803700a20c5a005c00d0016045418c400b80aa0b6400683e50016151418b400b80ea106400f81ff0cf2005415f80f0801300341ec80750cf207fc0428039057e007c004802305f6077c0058387003a17d400a401d803a03cc1e0402380ea07fc01c82bf0012103c009c67906c9002600f807503fe00e4042800d0cf2004c15a800903f60d8a004c07700ea07fc33c800d07b200e402a85ef003a11fc04283e505b2151400f8013056a07e415f85a909060e6c2ec83c118b2008c00480e108e612bc24984d1063a025c04c80c102a204dc32984eb011618d437f405583da0032009c2bf07b219e40ff807703be0bfc009800b070e0224071864700aa123c1e183c108fe17d40708536811317c42f7836b06160f0200fc679046a037a00ec3bd003e0f1200ac36306ce103c17f400d80ea07fc33c818f001a002400e864f002a10dc2cf88b301c6191c0f582bf08020f0402a823503be021200ec18f00ea07fc33c8199068222cc22985990112038c00e815f04660aba0ccc18f001a01d40ff849503ba00520c7c0750cf207fc0cc818f092a076c00b418f83fe063c1a080891166005a0ccc07503fe00e403a81ff001619e412882bf002e10dc2cf80e30c8e07ac2008a030782015420780f306c9050e3e6881b0232200a006c07503fe050c0cc81e3092a077400641f180f2204a0f7c62b1109078e0ff867903c6110421b800d04a21664044815f0c0209c411682ae83c707fc03b86790b9600342cf838303d618242ff826d068208d423f83bc833301d433c84a703b600320a1c0750cf207fc1f1837906ee1f641eb81430a4e1f1c15f819903be1b3415a8065012e0384239814706cd066633c823512c9050e03a81ff00ee19e44d78083157608d42ea847f077a0f0c220805480eb066403a819d0286161c0f182d88287050c0f6c67903c906763e682b50cf229043c74075833201d40ce8679034a23cc51e41e5813e191a0cec58706fe30220ccc1430cf206643df82b5084d066604f878109ea05a44c48127022220320a1c67900ee17641a681e507b615cc0a182510b32022409682130a7206743a788350f7e07e447981a50f02281c05d8457046a0e0409d8199082d06760f280770286067442787690fca1f320cec6790c4201dc0f2859907b60944096853911e62d140448213028617641a6837f08da043c22b81930c2a18643a08511033a068c15782530c0a018c222419d8e6606740cf82d10d0e0524188868283d7093c4cd41e583ca077448641e580ee19e40ee8a7d002e005400686e906da1f9456f824f056a1fcc0c981a705b211d405ac253016a11120eec67903b7167c0e841d58cf207460d08646839f18e41898a7f0cad072603b882e831b11e40194051853608bc0c68050838f12bc06385368387113c29888288383135c00341b7821a1e7a0b9c1a102e506c6086857e81ff0b4c16288148097012c07f419b8e86066c3f741a9835206ac3cf406f80de094a0b9c09f152d04960b9818a801f049400741298252003a095c12b001d049e093800e835f12a4007415b82b6003a0aec15d001d018e031800e8247048c007406980d2003a0b6c16d001d059e0b3800e82d305a4007406f80de003a0d0c4ab001d0446088800e823f047c00741098212003a086c10d001d065e32485d2800f1994003418b8cc6001a0c3c4cd000d061613b80068307134c0034181899e001a0bac27b000d05ce2e4800682e3170c0034035806a001a0b7c673000d05ae335800682c719bc003404d859601320b0c6190c1d057e42b807682b3188432941578aba1cf20aac6230d81052e2ad89cc819318cc06441458aa607520a0c55303dd045e1b98214821f113417740eb85ee0cb2066c5910455031600c810e817300b41ac40b7805a30fa01bc2b7006d028e0168bf4811f0bdc17840898b320512043c25f13a901f600c8cd080f7006466140758aae02da038c0b5011d01ae458864680c32a443f7404584c62a22020c4c7000d00b6016803f80e600043c7402d801e0c7c192802d007e1354192831f001e00b401f816700c6062c02084a90956000453e4041864a0c7c007802d083600fe40d803f17f612ea016c157063e003c0168325103600fc000866d0296045c542403f8806000425480af0c8e00c63368006805b003c19283de8057)) (q (ReplayFast.packedGroup 6 0x75c61981a90b2d010e02184ff0ef6079c3a1881f1062053416080cf1046014c02e880700de2fd40cf8691008a112c052861f0ed618f41208a0a808b153c5fa819f0d221bcc606870b09fe229c1c68505075601143b582c70152130c245863d062101be27f88310a9e0b0440f8743010e01bc22580a50c3e015e168805680df20c42a784ff114e208c3bd881f0e8620a423c806f02a203dc06382e3060e1fdc30f842f014e2afc0b0408789fe0b040cf81c503120c14170406f82fa13fc0b080a50c3e18f440a405d8a8e01743cf806903561b1c2468a9702e6035202ec1b101a1010e0f38743103e20c43bd814d0196201c021854f0582033c5fa819f181a1a4400286f30d960e3c02e81cb010e011c19d830d0c7a208202ec68b0d661a4416087c305c2251c09e8611089e029440a88210ed601361c08b7280871dec065880703ce1d0c40f88310a9e053416080cf1046091c029804302a20134037820b04f2164c097805d1052112c052809504ce145c2f484e101dd02562a787a9085e325c2f585a90b7e163c08d87190712113c347406f83ce1d0c40f88310a9e1dec0a680cf1046064c0d58ad3140e019440b8829058e27640368b050a2e18f43d48a8f0d26029c5998c96809b05440f38743103e20c42a7877b029a0b040678823036a29cc3e182e108f204cc19d830710521ea4225842f014e029458285eb0b1e01b2021c1e70e86207c418854f0ef60534067882302fa010c026819303562b4c032881710520b1c276809500da145c54740438ef6079c3a1881f1062053416080cf1046014c13c8593025e056c02182e30f860cec183805d1052112c4fd8b0504b9017623c89fe808720c43bd814d02fa1d0c40f82c1019e208c06380f708f220a42258095014a01b430d85170d421a6c2e38a8f00ba010c056404d83ce05340be824700a60b042ec874300de082c0da87c305c2031c183804d1052112c04a845a809b11e417383c5009a03da067c54f06fe1fcc087814b033e303434088210d2a0ae2065c0d1006b100c01a40bd819e00b4606829480b70044414402380b6008c3dc80b7800200c202dc0230f9901461d88130809b02f42244023804600c400080310046013402d8051112e02dc01b8c7a816f032c61e405b805a068c14285530b2235a41ae8145028208fc0a9842504d2016c0d6404d8062008c000804d01b202dc06f40d980a2225c16c80d8816f00c400080b701b2190c08640cb8102032a086c02b01950366323809f034229f426a80cb9632206a05bc0010ed2213c1498553034a00b42c3858b090602dc1ae85e704d21a4c187405182d6225a026c001005a28444014035830a0522011c031009a24f43bd8989100e008c18c8035118e076457980d9038100d616a88310aae00744178af30019008e418855716d61d0c3f987ef03360b04503881708ae0e0401a85870b22008c57981730c8d00d6418855716d6208c40f8743163e03cc01a404d80621dec026805101f2201a028c743034a20c42ab81f90586281c052881f0ef6014440b84570a12187c02b88bf061221d40dd87f3070218f420b86ed071e186c35a82d5104614c441480cb13f503e626a80d182e600aa065cb690195014641885570e8606943f9882303f2207c5378b1f0a32144c1c084550a02332c40a86eb071e070a026c8310aae1d0c0d287f30ef6066c02680d0806b01b44178829006a149a026c8310aae1d0c0d287ef102e281c22b8381058228440fc881f0b0e142430f8577004605cc0158807009a015a015c02b00a1008e3f78823103e1d0c01181850b0a20a4109806d037221d2068c8310aae1d0c0d287ef102e281c22b8381058228443f9819b104607e440f8b1f0a26332c00286890a021abc371806d128e0c9c41481b5037a0b1c3e380d103fe20ba06ac111025500ae0b3802a819312c4410407582ea062a018c07500622c44064818a80eb00c403a82fb00e501d6018807505ee01ca03ac2ff00622c440c5803100ee05dc03a8b1106ce09bc15e80b3025901d60188b1106ce01d428d407d8a9e01f2064c36506c6059437a409181aa328a03fc06706cd01c60c2818a80b3041c401403180b201dc00c807100622a44091407180b2048c0f380f9100633fc018c05900e600c404d81af008301fc689403181220164091812100ee006450e80730062006c08680c900e211ec018809b035e191c27b80410b3501c603b8031013606bc08e864700e2166c02084f88193153c06481af153e274a086c01b00e61fec41f83ff013606bc409811d024e151c034810d0e9104de0e28814824300c40d7864708060ec453e8041000d0326225854f005a0b045fa8d190192303420982970242143c410850b1416121c30f4075830e001a015c0750055048e3bd805900ee006409b8831034e048a09bc77b00ee00c40d7809b0c8e04dc43c414d9062189431382a28263100c56f4091806204c4003405980e60164048814d0f7201dc54885a0829b01dc048805903460d2454881238b2229ec4e883231046048c4034091813602440188077035e191c20183b115be04de02084f709f211ec038811c80470b9c011409180b204dc2ab802d034a05341498090826f026c01881af0c8e161c43c8041034a13dc4e8847b104501663e6883100ee04dc04d81af112e00b414281a30b22) (ReplayFast.packedGroup 6 0x3600e800d0029008e05d845708f20e0406085d6803b00340008557015e20bc3a18049004205cc32385870a3a22dc604848301b5003600080af0046069c000890706f626240f380af003a00c40b4813b05ee004c014881908ce0c5c18c888306c204241ee826b012e218466380bf001900c60d38001120e0dbc3108ac10b2a161c2ab84ff02f62dac057882f0042191c24b80bb01fe205411b82cd1071004601880110b420004004802c8063168403b80270022000405780238046037c09d402d82f20002008c5a100ee009c01685a10002002400080af0f7200442e887ee80231d0c0d38001010620a400887f3104500b62d08001015e00b4009813b00ee008e00080af0045004e0b482f70025008e0d380010c4214f4483836f09fe05ec537858d0b2a0b0467e8455046e02ec0118814805b0004057800100ee00843dc881f0e86069c53785870b2a16344838c8106f6208c2b48053001a10840168055054500b600086210a7a13fc1608a0708aa187c27280bb026e182a015c04f07f5009e00080fb106200ac44b8031063200b401340319312206a016c109083100ae00080fb106206742d040278cf20d9c18c811f022230f4323401d834a155c0d982b0802f00dc3c7400794be144c3068b410ffd00060168017000200740f38007004e024c17f402782c60d8c013851a800f007401580330002058c00b810702d200c42ab800102c6005c00d81a501ba205c01a809f034201c455d818b000e0d9c2d484af04f2146c14c8bcf025e1c1a01ac1630c8e04741248366806700040158015003a155c0b1801700621d9403d8817140e115c1c08033013e06840388b2a80671d9403586470906161c3ff8512805700040b18017020e07e40b4801d0aae0d3401884ff008600fc0bd81a5120e11540c5800706ce16a4257851b02aa0a64273812f037e1ea200ec001002e00c40158033002a01f43b980b1003a068404f816300e2259200ec77702c6191c20183b10b0e00542d0872b12ca011c0378781003a1e1c2258007095e00ec3fe8151013a10bc5fc8205015900ce018802b0002005c3b980b102c600cc24b8035095e139c0a8808c806b058c003403382c614f427f80350bb2191c2c383b10806273c288800706f60a9c1b189650f0200ec0c0816d006611fc2248206806b0a9c04385a0805700040b18017005607e402c8035013e06840388ade80b300040158163002e041c01887330f7614f402185a1019e00d424b818b09fe1ed42d088a70e661eec1a685a90982055428283170b4e1edc66582c70d121bac13980a901920e3201ac163005605a4323803500a1010e000816902c6005c1578366805b00040b180430f1e0004016801700b201c4564405982d2191c2c580358076001a016c78f002e000401a8058803b06041f68094802f016c0168001002a01f40d381f90062005c3be806d0f1a164400e8a5f130603ca036c1a7005a000400a807d0b42164401885130a060334569816314f626b42ef83810f021dcc06f872b0ef2091c3bb806d03160c5c3c3829b0f8d005e000805b005a005403e8163034e00c40b4802b0112005c2c8801d05aa006c06e80f2802f00040168163002a01f404489891032062c18b807100ea0d9c27182bd0102005c05981a1023902262d08591041a062a02dc00102c600b400a807100ea2b2432383b5081626b440d809902da0472013c15d004d010e021878e806f0bec3e6402d80b6022462f81e7005a037c01b878c811300040168c5f0b421dcc15a808782de04941b38007028e022202dc78f005b317c02d802d0002058c0b48087044200fa043c00103ce058c11a8037822600da016c03100b60004016802b0f7e1ccc0d387f280b7010c0168a570061010e000802b0f9900b662f800102d200b401f82f7004d00fe0628800805b0004016803f02d205bc02d82f70085016e1cd803780020d3409d81a702de14f45378587056207440f2803715bd00fe44b803f0f99010e1b48091083100fe0b78235100600d62a685a9031500b6000802b82d20bec013c16306c9008e0e28188801b0f1c0c683c080030004015877a8003000401581a70046207c3a1802700620034417807d0b222a4c411805318be03345698513048e0dec1c085030ace20a403687ef05f2075c107856d01e10036000802b004e05ac006816b034e29bc2c38042805702dc013c02303ce02844188cff0001006602d88228003008c0188027005600640b582d90c8e068404f8001006e29f2015c02b004e008c0f380b7014100ae0138035007e008c01380310002021c5648769109e00ac0164087806200044278769014600b640d8329010e07140168d190d0a0c3c05c40a38a8e028c0d883e2814701a40d5848c806b009c0188001006902560c0853680df0dfc0878b73093604a201ac027007e009c018803500de206a043c3290d7d01be3b4884f065207f405e80a2806b00d4564802a804f008c013801905b22bcc021c647006e05ca013c0311062207c3a1802303ce1dec02187ef0546112c067882300a6011407c88071062079c0a6854f09fe0b0c30f863d014a207c3a1802700af0b4c0cf8c0d102a208424d804c804f0b0c41881e7029a13fc30f80a505f2207c3a1830900ae05fc0cf8189120e06d41bd8c330f3e01a4013405d82ce056c04b404585f2))) (q (q (ReplayFast.packedGroup 6 0xc00680130f761df40b4852e80270b3c1688001000a1884005854f0206303402b88210a0218d41748b62801f000400286210016153c0d2801b01ba2b4c081828b001a0e0431c8ae91029003600580050002153c06e810315a602bc001828b07020412002c00b000a1da442787e5000a1e3c00080af106200344018013112e154c00180ed10360b0c31c82f703f206944318a070c3e13fc015800f00c60fea006c78f000202bc41881690006003444b82af195500361608005034a0b4c160800b000a154c0fc81a50ed2213c00080af0516281c1c0800d0c6e0052006c001015e002c001861f0a061ffc34484b30dbe19fc193400b8016000c0398001015e20c40bb800d0cf606bc06b81150b1500360058073000202bc41881770032000c00080af001620c440d800d03ce01cc0bb80770cf606bc06b858b080601e45b78023000215c41768395002d00660188802801b002c0018073000202bc4188177006e00343e640118006000465e86d504322d3a005c073013600740088001015e07240d780030016201c16181a500021d0c40f85570c4200940168b1f00522b4c09386d302020064017402d8006002c4038001004a18e43a1881f0aae18842c481a5005a2ba4503812713ee040427f802f8586069400086390aae000c34486850da61b1418981cd06860fdc209402388f613dc2498126803b019c001867b035e136c08e824900fd006649f833f159a073a008c0030032000405781af0f7200443f7807301360102008c001015e00640e481af0e86207c001801d0016201c49f802d00021884057801903920cfc1478acd0cfe2b9c31c854f0e86207c001801116e60e04011401180021884057801903920cfc147867f0582153c3a1881f0006121438480110485002e2a3800a805b16242c780010c42000c31c893f067e2b9c33f8acd0047045c58286a6803b000400c809b02f100660118067000600042ec854f005a19ec0d784db0b0e014408a8adb0f6e00740178019189a19fc01c84af095900b60338003005a01ca018c2f7054100be0bb87b5005b0bec00640198cf601e400c4017802e0212014c557000216c453781e914d900660288646801b19ec02f400b823a049c03481b6800f16840008005015e000c00387330f720b6433c8009055e1dcc00587bf04061fcc0ea8609032602d2005c0010f72000c33c81070f6a020c16087c508f200043da80830f8a18843dc80090a7a13fc00184f5092e19e416c87330f76068404f80bb15be10ac2b980e30b4e064c40a8381120d001e00285a1000202bc001800b000e0034014802c801b0dfc2d085a50032161c00680e702750036151802111e6282a003c00b0006000405788eb000a1684003800c805304ec17a80210115005600180010c6a18e41f340078006005417d8006802b000400188230fde0a8c16c802100a615a417c84b706a6194410785a90a7a06d41db81588017000c00080af11d600142d082d50036002c3f981930032161c00a8253000613d433c80e080331554037401585aa000400d87f303260b043108003103e0084323824d02e60894403801185a2053a005c00b001b00b400180010f0215a407280fd0ef1002e0008083015e002c00a8018801700040418003015e23ac3ae853d09fe000431080af0006208c41482d90042014c2b4847906a616a42828523071206d40f0820a800b00143c740078cf2074a002c7cd000202bc4188003054e00dc0b483608007002c003800d0006176403e8591034e00141448145027e276c5fe8430800b001c0028001015e01cc008823d104500460008073015e0044018801d000205e43dc82470002000c31082a30b2e11ec02981e1071215f42e04011801a000c03087b500e605dc17d839c800b00342ec800300fa069c2c880010c42144c281804713a60b044c18c5f097a001434586cb0d66072c4a340078022000c0068001118e0a242ec807d0b22055c2da8bcf163e274c0178007196d00460038001015e00342ec800300fa069c2c880010a26140c56989d3002216940818814800f00342c880030bb201f400089d300220b540d3801b0206001a001c00310c6002e642800c8007000c00581e7000203ec418867b01ae06bc3c7800d0bb2000407d88310cf603ac4058435076a160418b81428017000407d8831000619ec03387cd00161e3a00bc275032d002e41888e306c9000e3c7800d000203ec418800307360a3401887cd03f205a442787690016221425b801710060bdc0158028802f00040068289032a1a14375838f0c55002e00080fb106205a422c847901a615444018a010016005c02587d91242101c04c401785ce11e40d38017001a164428c837b077e10840a2401788f203a423740038f1e079c00080fb1062005c0188247000605a40298885000212dc0fc80288063317c0064029994203d2001c2e70f1e116400080fb1062237c001805303c1009e33f81c7127d008e03b85a0803b19ec075401189361654026400d804e0044006801d00ee1e3200ec001015e009c008800d039201dc0d7867b01ae161c33d8027034e274443080eb1016200421a83b51962046440c400d803a00343c6401d8002155c05781a7003a05a4006802302760bdc1758361036a2be2011c84b0eca155c000862116d6069c04188830fe6281c40b802310c1) (ReplayFast.packedGroup 3 0x1400580830c42003400380af0006284419386df0d62005c344400d801e0b540008005001602bc001800d0b4a004c40f87b902f20a8c067897f1046031c0298019100e089c022401985f235c402e80f48027003c00280930006003c00082f702d20d84156851b011e06d453683fa801b00142a781a501ba04d4009800c802f06e41648946801f0004002800b0a9e17640578003001e006c00b881f0f7205e401e80831052033c41180ab00a6091c23c82e700ca0784202802707f201a41e7848d100d005e00080050c42006c00b8639162a004e00580050a9e000408186390c42004c5698a0702160a2a00bc00f0036)) (q (ReplayFast.packedGroup 2 0x24007801f000218e40028621001600340038557015e01ec1618817140e02ec22b80a50215003e001800d003e1e34076881880130004005800d000e02bc09d800f0eca14ec004400f801a0004057813b000a002c00680070002020c310800f0c72264c36a833f127e2dbc1488139002215ec5a7400f8002) (q (ReplayFast.packedGroup 1 0x155c0d280210c8e205c50381730176115c2b98381102a186c07f801515d2030a004c00d000600244258b45092e13d2004c009001a003c00f8764801f) (ReplayFast.packedGroup 0 0x600040578009000a00341a482d90e86207c310800b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2271736 : (runProg 6 (evenMask 217) (s2271736,get4 s2271736 0) p2271736).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h10 h26 h28 h42 h44 h50 h64 h94 h95 h122 h126 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u9 := (R u42 (R u26 (R u10 Z450 10) 26) 42)
  have u12 := (R u42 (R u26 (R u10 Z456 10) 26) 42)
  have u14 := (R u42 (R u26 (R u10 Z459 10) 26) 42)
  have u2 := (R u42 (R u26 (R u10 Z460 10) 26) 42)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u62 := (R u126 Z3158 126)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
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
  have good : Claims4 f s2271736 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z4046,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1008,(R u101 Z1936 101),Z2907⟩,⟨⟨(R u7 Z316 7),Z4142,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1189,(R (R Z2275 u106 106) u124 124),Z3317⟩,⟨Z599,(R (R Z1446 u90 90) u124 124),(R u57 (R u50 Z2493 50) 57),Z3690⟩,⟨(R u1 Z814 1),(R u50 (R u42 Z1729 42) 50),(R u101 Z2736 101),(R Z3948 u12 12)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4066,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1054,Z2011,(R u57 Z3000 57)⟩,⟨(R u7 Z339 7),Z1213,Z2359,Z3380⟩,⟨Z687,Z1502,(R Z2615 u179 179),Z3825⟩,⟨(R u26 Z875 26),Z1825,(R u126 Z2794 126),(R Z3968 u14 14)⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u12 12),Z4088,(R (R Z163 u2 2) u12 12),(R (R Z163 u2 2) u12 12)⟩,Z1105,Z2056,(R u126 (R u122 Z3195 122) 126)⟩,⟨Z386,(R u57 (R u26 Z1239 26) 57),Z2404,Z3472⟩,⟨(R u7 Z725 7),Z1568,(R u50 Z2651 50),Z3908⟩,⟨Z926,Z1867,Z2833,Z3988⟩⟩,⟨⟨⟨Z285,Z4110,Z285,Z285⟩,(R u7 Z1143 7),(R (R Z2193 u44 44) u171 171),(R (R Z3258 u123 123) u125 125)⟩,⟨Z540,(R (R Z1363 u28 28) u155 155),Z2444,Z3602⟩,⟨Z790,(R (R Z1653 u94 94) u95 95),Z2667,Z3929⟩,⟨Z966,(R u101 Z1898 101),Z2869,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4051,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1017,(R u101 Z1940 101),Z2911⟩,⟨⟨(R u71 Z321 71),Z4148,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1195,(R u37 Z2290 37),Z3322⟩,⟨Z628,Z1456,(R u50 Z2547 50),Z3746⟩,⟨(R Z833 u145 145),Z1765,(R u50 Z2754 50),(R Z3953 u12 12)⟩⟩,⟨⟨⟨Z88,Z4071,Z88,Z88⟩,Z1064,Z2028,(R u57 Z3010 57)⟩,⟨(R u7 Z343 7),Z1220,(R u126 Z2371 126),Z3386⟩,⟨(R Z702 u94 94),Z1554,Z2630,Z3870⟩,⟨Z891,(R (R Z1842 u44 44) u164 164),Z2806,(R Z3973 u14 14)⟩⟩,⟨⟨⟨Z181,Z4094,Z181,Z181⟩,Z1118,Z2061,Z3211⟩,⟨Z512,(R u57 Z1250 57),Z2412,Z3503⟩,⟨(R u71 Z742 71),Z1574,Z2655,Z3912⟩,⟨Z938,(R u37 Z1873 37),Z2841,Z3994⟩⟩,⟨⟨⟨Z290,Z4117,Z290,Z290⟩,(R u7 Z1149 7),(R (R Z2217 u105 105) u123 123),(R (R (R Z3263 u95 95) u123 123) u125 125)⟩,⟨Z580,(R (R Z1388 u89 89) u95 95),(R (R Z2459 u64 64) u176 176),Z3613⟩,⟨Z796,(R Z1657 u95 95),Z2692,(R Z3933 u124 124)⟩,⟨Z971,Z1905,(R (R Z2884 u64 64) u184 184),(R Z4014 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4055,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1022,(R u37 (R u7 Z1962 7) 37),(R u57 Z2922 57)⟩,⟨⟨(R u71 Z330 71),Z4158,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1199,(R u101 Z2311 101),Z3327⟩,⟨Z635,(R Z1472 u157 157),(R (R (R u50 Z2562 50) u58 58) u178 178),Z3810⟩,⟨(R (R Z859 u89 89) u113 113),Z1791,(R u50 Z2766 50),(R Z3959 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4076 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1075 u69 69),Z2033,(R u57 Z3014 57)⟩,⟨(R u71 Z362 71),Z1224,Z2383,Z3425⟩,⟨(R u7 Z707 7),Z1558,(R Z2643 u113 113),(R Z3898 u14 14)⟩,⟨(R (R Z915 u90 90) u114 114),Z1849,Z2811,(R Z3979 u14 14)⟩⟩,⟨⟨⟨Z186,(R Z4098 u124 124),Z186,Z186⟩,(R Z1127 u94 94),(R u42 (R u10 Z2124 10) 42),Z3231⟩,⟨Z522,(R u26 (R u10 Z1305 10) 26),Z2421,Z3522⟩,⟨Z758,Z1609,(R u50 Z2659 50),Z3916⟩,⟨Z947,(R u37 Z1885 37),Z2855,Z4000⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4123,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1167 71),(R Z2221 u123 123),Z3298⟩,⟨Z591,(R (R Z1392 u95 95) u123 123),Z2463,Z3649⟩,⟨Z800,(R u37 (R u1 Z1672 1) 37),(R (R Z2699 u114 114) u124 124),(R (R Z3939 u12 12) u14 14)⟩,⟨(R (R Z994 u28 28) u148 148),(R u37 Z1910 37),Z2889,Z4036⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4061,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1046 u5 5),(R u101 (R u71 Z1988 71) 101),(R u57 Z2926 57)⟩,⟨⟨Z334,Z4164,Z334,Z334⟩,Z1203,(R u42 Z2330 42),Z3353⟩,⟨(R Z647 u69 69),(R (R (R (R Z1496 u89 89) u94 94) u95 95) u125 125),(R (R (R u50 Z2567 50) u58 58) u178 178),Z3820⟩,⟨(R u50 Z868 50),Z1817,(R u126 Z2781 126),(R Z3964 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4082,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1091,Z2050,(R u57 Z3118 57)⟩,⟨(R u71 Z367 71),Z1228,Z2389,Z3445⟩,⟨(R u7 Z716 7),Z1563,Z2647,Z3902⟩,⟨Z919,Z1858,Z2824,Z3984⟩⟩,⟨⟨⟨Z247,Z4104,Z247,Z247⟩,(R u7 Z1135 7),Z2170,(R (R Z3235 u64 64) u191 191)⟩,⟨Z529,Z1355,Z2432,Z3548⟩,⟨(R (R Z780 u12 12) u14 14),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u50 Z2663 50),Z3923⟩,⟨Z954,(R u101 Z1891 101),Z2859,Z4004⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4127 u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1182,Z2258,(R u126 Z3305 126)⟩,⟨(R Z595 u74 74),Z1428,Z2485,Z3665⟩,⟨Z804,(R u101 (R u65 Z1698 65) 101),(R u37 Z2712 37),(R Z3944 u12 12)⟩,⟨Z1003,(R u101 Z1932 101),Z2898,Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4047 u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1011,(R u101 Z1937 101),Z2908⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4143,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1191,Z2276,Z3318⟩,⟨(R (R (R Z620 u5 5) u9 9) u14 14),Z1447,(R u57 (R u50 Z2497 50) 57),Z3691⟩,⟨(R u1 Z817 1),Z1751,(R u101 Z2742 101),(R Z3949 u12 12)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4067,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1056,Z2023,(R u57 Z3001 57)⟩,⟨(R u7 Z340 7),Z1215,(R u126 Z2365 126),Z3382⟩,⟨Z693,(R u26 Z1505 26),(R Z2616 u179 179),Z3854⟩,⟨(R u50 Z877 50),(R (R Z1839 u44 44) u164 164),Z2795,(R Z3969 u14 14)⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u12 12),Z4089,(R (R Z165 u2 2) u12 12),(R (R Z165 u2 2) u12 12)⟩,Z1108,Z2057,(R u126 (R u122 Z3196 122) 126)⟩,⟨(R u65 Z424 65),(R u57 (R u26 Z1242 26) 57),Z2408,Z3475⟩,⟨(R u71 Z733 71),Z1569,Z2652,Z3909⟩,⟨Z928,Z1868,Z2834,Z3989⟩⟩,⟨⟨⟨Z287,(R Z4111 u124 124),Z287,Z287⟩,(R u7 Z1145 7),(R (R Z2194 u44 44) u171 171),(R (R (R Z3259 u95 95) u123 123) u125 125)⟩,⟨Z545,(R (R Z1364 u28 28) u155 155),Z2450,Z3603⟩,⟨Z791,(R (R Z1654 u94 94) u95 95),Z2679,Z3930⟩,⟨Z967,(R u101 Z1899 101),Z2875,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4052,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1019,(R u101 Z1941 101),(R u57 Z2919 57)⟩,⟨⟨(R u71 Z322 71),Z4149,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1196,(R u37 Z2291 37),Z3323⟩,⟨Z629,(R Z1468 u157 157),(R u50 Z2548 50),Z3753⟩,⟨(R u65 Z840 65),Z1773,Z2757,(R Z3955 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4072,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1067,Z2029,(R u57 Z3011 57)⟩,⟨(R u7 Z344 7),Z1221,(R u126 Z2375 126),Z3388⟩,⟨(R (R Z703 u74 74) u94 94),Z1555,Z2639,(R Z3895 u12 12)⟩,⟨Z902,(R (R Z1843 u44 44) u164 164),Z2807,(R Z3975 u14 14)⟩⟩,⟨⟨⟨Z182,Z4095,Z182,Z182⟩,(R Z1123 u94 94),(R u57 (R u42 Z2067 42) 57),Z3225⟩,⟨(R (R Z514 u9 9) u12 12),(R u57 Z1253 57),Z2414,Z3505⟩,⟨(R u71 Z746 71),Z1579,Z2656,Z3913⟩,⟨Z940,(R u37 Z1876 37),Z2843,Z3995⟩⟩,⟨⟨⟨Z291,Z4118,Z291,Z291⟩,(R u71 Z1158 71),(R Z2218 u105 105),(R u126 Z3292 126)⟩,⟨Z581,(R (R (R Z1389 u89 89) u95 95) u123 123),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3644⟩,⟨Z797,(R Z1658 u94 94),(R (R Z2694 u114 114) u124 124),(R Z3934 u124 124)⟩,⟨(R (R Z991 u28 28) u148 148),(R u37 Z1906 37),(R (R Z2885 u64 64) u184 184),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4057,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1023,(R u37 (R u7 Z1971 7) 37),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z331 71),(R Z4159 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1200,(R u101 Z2317 101),Z3328⟩,⟨Z637,(R Z1473 u157 157),(R (R (R u50 Z2563 50) u58 58) u178 178),Z3811⟩,⟨Z864,Z1799,Z2769,(R Z3960 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4078,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1076,Z2034,(R u57 Z3015 57)⟩,⟨(R u71 Z363 71),Z1225,Z2385,Z3427⟩,⟨(R u7 Z710 7),Z1559,(R (R Z2644 u113 113) u123 123),Z3899⟩,⟨(R (R Z916 u90 90) u114 114),Z1850,Z2813,Z3980⟩⟩,⟨⟨⟨Z187,Z4101,Z187,Z187⟩,(R Z1128 u94 94),(R u42 (R u10 Z2126 10) 42),(R (R Z3232 u64 64) u191 191)⟩,⟨Z523,(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),Z2424,Z3524⟩,⟨Z768,Z1614,(R u50 Z2660 50),Z3918⟩,⟨Z948,(R u37 (R Z1888 u5 5) 37),Z2856,Z4001⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4124,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1171 71),(R (R Z2222 u105 105) u123 123),Z3299⟩,⟨Z592,(R (R (R Z1393 u89 89) u95 95) u123 123),Z2482,Z3651⟩,⟨Z801,(R u37 (R u1 Z1677 1) 37),Z2700,(R Z3940 u12 12)⟩,⟨(R (R Z995 u28 28) u148 148),(R u37 Z1911 37),Z2894,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z4062 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1047 u5 5),(R u101 (R u71 Z1997 71) 101),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z335 7),(R Z4166 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1205,(R u42 Z2340 42),Z3359⟩,⟨(R Z651 u69 69),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2594,Z3821⟩,⟨(R u26 Z869 26),Z1818,Z2783,(R Z3965 u14 14)⟩⟩,⟨⟨⟨Z141,Z4083,Z141,Z141⟩,(R Z1097 u150 150),Z2051,(R u57 Z3123 57)⟩,⟨(R u71 Z368 71),Z1229,Z2392,Z3469⟩,⟨(R u7 Z719 7),Z1564,(R u50 Z2648 50),Z3905⟩,⟨Z921,Z1861,Z2829,Z3985⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u14 14),Z4106,(R (R (R Z269 u2 2) u5 5) u14 14),(R (R (R Z269 u2 2) u5 5) u14 14)⟩,(R u7 Z1137 7),Z2185,(R (R Z3236 u64 64) u191 191)⟩,⟨Z531,Z1358,Z2435,Z3551⟩,⟨Z785,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2664,Z3924⟩,⟨Z958,(R u101 Z1892 101),Z2862,Z4005⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4130,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1183,Z2267,(R u126 Z3306 126)⟩,⟨(R Z596 u74 74),Z1437,Z2486,Z3666⟩,⟨Z808,Z1712,(R u37 Z2716 37),(R Z3945 u12 12)⟩,⟨Z1004,(R u101 Z1933 101),Z2901,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9),Z4049,(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9),(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9)⟩,Z1015,(R u101 Z1938 101),Z2909⟩,⟨⟨(R u71 Z319 71),(R Z4144 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1193,(R u37 Z2278 37),Z3319⟩,⟨(R (R (R Z621 u5 5) u9 9) u14 14),Z1449,(R u57 Z2499 57),Z3696⟩,⟨(R u1 Z823 1),(R (R Z1759 u106 106) u114 114),(R (R Z2748 u113 113) u125 125),(R Z3950 u12 12)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4068,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1058,Z2025,(R u57 Z3002 57)⟩,⟨(R u7 Z341 7),Z1217,(R u126 Z2369 126),Z3384⟩,⟨(R (R Z699 u74 74) u94 94),(R u26 Z1511 26),(R Z2618 u179 179),Z3866⟩,⟨(R u50 (R u26 Z879 26) 50),(R (R Z1840 u44 44) u164 164),(R u126 Z2799 126),(R Z3970 u14 14)⟩⟩,⟨⟨⟨Z178,Z4090,Z178,Z178⟩,Z1112,Z2059,(R u126 (R u122 Z3201 122) 126)⟩,⟨(R (R (R Z436 u74 74) u89 89) u105 105),(R u57 (R u26 Z1244 26) 57),Z2409,Z3500⟩,⟨(R u71 Z736 71),Z1571,Z2653,Z3910⟩,⟨Z932,Z1869,Z2837,Z3991⟩⟩,⟨⟨⟨Z288,Z4113,Z288,Z288⟩,(R u7 Z1146 7),(R (R Z2195 u44 44) u171 171),(R (R (R Z3260 u95 95) u123 123) u125 125)⟩,⟨Z578,(R (R Z1365 u28 28) u155 155),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3604⟩,⟨Z794,(R (R Z1655 u94 94) u95 95),Z2680,Z3931⟩,⟨Z968,(R u101 Z1901 101),(R (R Z2880 u64 64) u184 184),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4053,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1020,Z1957,(R u57 Z2920 57)⟩,⟨⟨(R u71 Z327 71),(R Z4150 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1197,(R Z2299 u173 173),Z3324⟩,⟨Z631,(R Z1469 u157 157),(R u50 Z2551 50),Z3756⟩,⟨(R u65 Z843 65),Z1787,(R u50 Z2760 50),(R Z3956 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4074,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1070 u69 69),Z2030,(R u57 Z3012 57)⟩,⟨(R Z360 u136 136),Z1222,(R Z2377 u106 106),Z3390⟩,⟨(R (R Z704 u74 74) u94 94),Z1556,(R (R Z2641 u113 113) u123 123),(R Z3896 u12 12)⟩,⟨(R (R Z912 u90 90) u114 114),(R (R Z1844 u44 44) u164 164),Z2808,(R Z3976 u14 14)⟩⟩,⟨⟨⟨Z184,Z4096,Z184,Z184⟩,(R Z1124 u94 94),(R u57 (R u42 Z2070 42) 57),Z3226⟩,⟨(R (R Z515 u9 9) u12 12),(R u26 (R u10 Z1294 10) 26),Z2418,Z3506⟩,⟨(R u71 Z749 71),Z1606,Z2657,Z3914⟩,⟨Z943,(R u37 Z1879 37),Z2847,(R Z3996 u124 124)⟩⟩,⟨⟨⟨Z292,Z4119,Z292,Z292⟩,(R u71 Z1161 71),(R (R Z2219 u105 105) u123 123),(R u126 Z3293 126)⟩,⟨Z582,(R (R (R Z1390 u89 89) u95 95) u123 123),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3645⟩,⟨Z798,Z1659,(R (R Z2695 u114 114) u124 124),Z3937⟩,⟨(R (R Z992 u28 28) u148 148),(R u37 Z1907 37),Z2886,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4058,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1028,(R u37 (R u7 Z1973 7) 37),(R u57 Z2924 57)⟩,⟨⟨(R u71 Z332 71),Z4161,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1201,(R (R Z2325 u105 105) u125 125),Z3351⟩,⟨Z641,(R (R (R Z1494 u89 89) u94 94) u95 95),(R (R (R u50 Z2565 50) u58 58) u178 178),Z3813⟩,⟨Z865,Z1813,(R u50 Z2772 50),(R Z3961 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4079,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1077,Z2048,(R u57 Z3116 57)⟩,⟨(R u71 Z364 71),Z1226,Z2386,Z3430⟩,⟨(R u7 Z713 7),Z1560,(R Z2645 u123 123),Z3900⟩,⟨Z917,Z1852,Z2815,Z3982⟩⟩,⟨⟨⟨Z188,Z4102,Z188,Z188⟩,Z1129,(R u42 (R u10 Z2135 10) 42),(R (R Z3233 u64 64) u191 191)⟩,⟨Z525,Z1341,Z2427,Z3545⟩,⟨Z778,Z1620,(R u50 Z2661 50),Z3919⟩,⟨Z950,(R u101 Z1889 101),Z2857,Z4002⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4125,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1174 71),Z2254,Z3300⟩,⟨(R Z593 u74 74),Z1425,Z2483,Z3661⟩,⟨Z802,(R u37 (R u1 Z1678 1) 37),(R u37 Z2703 37),(R Z3941 u12 12)⟩,⟨(R (R Z996 u28 28) u148 148),(R u37 Z1913 37),Z2895,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4064,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1051,(R u101 (R u71 Z1999 71) 101),(R u57 Z2928 57)⟩,⟨(R u7 Z336 7),Z1209,(R (R Z2353 u14 14) u62 62),Z3372⟩,⟨Z680,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2606,Z3823⟩,⟨(R u50 Z871 50),Z1819,(R u126 Z2788 126),(R Z3966 u14 14)⟩⟩,⟨⟨⟨Z160,Z4084,Z160,Z160⟩,(R Z1098 u150 150),Z2054,(R u57 Z3124 57)⟩,⟨(R u71 Z369 71),Z1231,Z2394,Z3470⟩,⟨(R u7 Z722 7),Z1565,(R u50 Z2649 50),Z3906⟩,⟨Z922,Z1865,Z2830,Z3986⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u14 14),Z4107,(R (R (R Z272 u2 2) u5 5) u14 14),(R (R (R Z272 u2 2) u5 5) u14 14)⟩,(R u7 Z1139 7),Z2188,(R Z3237 u191 191)⟩,⟨Z535,Z1359,Z2437,Z3599⟩,⟨Z787,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2665,Z3925⟩,⟨Z961,(R u101 Z1895 101),Z2863,Z4006⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4131,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1184,(R (R Z2270 u106 106) u124 124),Z3310⟩,⟨Z597,(R (R Z1442 u90 90) u124 124),Z2487,Z3670⟩,⟨Z809,(R u42 Z1723 42),(R Z2722 u181 181),(R Z3946 u12 12)⟩,⟨Z1005,(R u101 Z1934 101),Z2903,Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4050,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1016,(R u101 Z1939 101),Z2910⟩,⟨⟨(R u71 Z320 71),Z4146,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1194,(R u37 Z2284 37),Z3321⟩,⟨Z626,Z1451,(R u57 Z2503 57),Z3743⟩,⟨(R u1 Z827 1),(R (R Z1763 u106 106) u114 114),Z2753,(R Z3952 u12 12)⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4069,(R Z87 u74 74),(R Z87 u74 74)⟩,Z1060,Z2026,(R u57 Z3003 57)⟩,⟨(R u7 Z342 7),Z1219,Z2370,Z3385⟩,⟨(R (R Z701 u74 74) u94 94),(R (R Z1524 u14 14) u62 62),(R Z2619 u179 179),Z3868⟩,⟨(R u50 (R u26 Z882 26) 50),(R Z1841 u164 164),(R Z2802 u114 114),(R Z3972 u14 14)⟩⟩,⟨⟨⟨Z179,Z4093,Z179,Z179⟩,Z1114,Z2060,(R u126 (R (R Z3208 u94 94) u125 125) 126)⟩,⟨Z493,(R u57 Z1248 57),Z2411,Z3501⟩,⟨(R u71 Z740 71),Z1572,Z2654,Z3911⟩,⟨Z935,Z1870,Z2839,Z3992⟩⟩,⟨⟨⟨Z289,Z4116,Z289,Z289⟩,(R u7 Z1148 7),Z2201,(R (R Z3262 u95 95) u123 123)⟩,⟨Z579,(R (R Z1366 u28 28) u155 155),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3610⟩,⟨Z795,(R (R Z1656 u94 94) u95 95),Z2683,Z3932⟩,⟨Z970,(R u101 (R Z1904 u69 69) 101),(R (R Z2881 u64 64) u184 184),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4054,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1021,Z1958,(R u57 Z2921 57)⟩,⟨⟨(R u71 Z328 71),Z4152,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1198,(R u101 Z2304 101),Z3325⟩,⟨Z632,(R Z1470 u157 157),(R u50 Z2560 50),Z3757⟩,⟨(R u65 Z849 65),Z1788,(R u50 Z2765 50),(R (R Z3957 u12 12) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4075,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1072 u69 69),Z2031,(R u57 Z3013 57)⟩,⟨(R u71 Z361 71),Z1223,Z2382,Z3424⟩,⟨Z705,Z1557,(R (R Z2642 u113 113) u123 123),(R Z3897 u14 14)⟩,⟨(R (R Z914 u90 90) u114 114),Z1847,Z2810,(R (R Z3977 u14 14) u124 124)⟩⟩,⟨⟨⟨Z185,(R Z4097 u124 124),Z185,Z185⟩,(R Z1126 u94 94),(R u57 Z2076 57),Z3227⟩,⟨Z520,(R u26 (R u10 Z1296 10) 26),Z2420,Z3519⟩,⟨(R Z754 u95 95),Z1608,(R u50 Z2658 50),Z3915⟩,⟨Z945,(R u37 Z1880 37),Z2850,Z3998⟩⟩,⟨⟨⟨Z293,Z4122,Z293,Z293⟩,(R u71 Z1165 71),(R (R Z2220 u105 105) u123 123),(R u126 Z3294 126)⟩,⟨Z590,(R (R Z1391 u89 89) u123 123),Z2462,Z3647⟩,⟨Z799,(R u37 (R u1 Z1666 1) 37),(R (R Z2697 u114 114) u124 124),Z3938⟩,⟨(R Z993 u148 148),(R u37 Z1908 37),Z2888,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4060,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1032,(R u37 (R u7 Z1974 7) 37),(R u57 Z2925 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4162 u124 124),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1202,Z2329,Z3352⟩,⟨Z644,(R (R (R (R Z1495 u89 89) u94 94) u95 95) u125 125),(R (R (R u50 Z2566 50) u58 58) u178 178),Z3817⟩,⟨(R u26 Z866 26),Z1814,(R Z2777 u62 62),(R Z3963 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4080,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1085,Z2049,(R u57 Z3117 57)⟩,⟨(R u71 Z365 71),Z1227,Z2388,Z3443⟩,⟨(R u7 Z714 7),Z1562,(R (R Z2646 u113 113) u123 123),Z3901⟩,⟨Z918,Z1854,Z2817,Z3983⟩⟩,⟨⟨⟨Z190,Z4103,Z190,Z190⟩,(R u7 Z1132 7),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R (R Z3234 u64 64) u191 191)⟩,⟨Z526,Z1353,Z2430,Z3547⟩,⟨(R (R Z779 u12 12) u14 14),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u50 Z2662 50),Z3920⟩,⟨Z952,(R u101 Z1890 101),Z2858,Z4003⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4126 u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1177 u95 95),Z2256,(R u126 Z3304 126)⟩,⟨(R Z594 u74 74),Z1426,Z2484,Z3663⟩,⟨Z803,(R u101 (R u65 Z1692 65) 101),(R u37 Z2708 37),(R Z3943 u12 12)⟩,⟨Z1000,(R u37 Z1915 37),Z2897,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4065,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1053,(R u101 (R u71 Z2000 71) 101),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u7 Z338 7),Z1210,(R u126 Z2358 126),Z3375⟩,⟨Z682,(R u26 Z1501 26),Z2613,Z3824⟩,⟨(R u50 (R u26 Z873 26) 50),Z1822,(R u126 Z2793 126),(R Z3967 u14 14)⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u12 12),Z4087,(R (R Z162 u2 2) u12 12),(R (R Z162 u2 2) u12 12)⟩,(R Z1102 u150 150),Z2055,(R Z3129 u62 62)⟩,⟨(R u71 Z370 71),Z1233,Z2401,Z3471⟩,⟨(R u7 Z723 7),Z1566,(R u50 Z2650 50),Z3907⟩,⟨Z924,Z1866,Z2832,Z3987⟩⟩,⟨⟨⟨Z284,Z4109,Z284,Z284⟩,(R u7 Z1141 7),(R (R Z2191 u44 44) u171 171),Z3245⟩,⟨Z538,(R (R Z1362 u28 28) u155 155),Z2439,Z3601⟩,⟨Z788,Z1650,Z2666,Z3926⟩,⟨Z964,(R u101 Z1896 101),Z2866,Z4007⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4140,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1187,(R (R Z2272 u106 106) u124 124),(R Z3315 u124 124)⟩,⟨(R Z598 u74 74),(R (R Z1444 u90 90) u124 124),(R u57 (R u50 Z2490 50) 57),Z3689⟩,⟨Z811,(R u50 (R u42 Z1726 42) 50),(R u101 Z2729 101),(R Z3947 u12 12)⟩,⟨Z1007,(R u101 Z1935 101),Z2906,Z4045⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2271736 ok2271736)
