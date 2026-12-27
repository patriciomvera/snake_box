import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2479550 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 105565196386356) (lf 155653) (lf 155653)) (lf 125905692598437) (lf 8560226109437932765320) (lf 9445818464107210014928)) (node (node (lf 112710479093893) (lf 13893173320) (lf 112710479093893) (lf 112710479093893)) (lf 95119232770189) (lf 414377900465750036) (lf 141303419248833)) (node (lf 810733704834072708) (lf 32988906012708) (lf 123710025162911) (lf 3293533)) (node (lf 2214846487) (lf 140200686117039) (lf 1925227) (lf 13087473688))) (node (node (node (lf 2483101701) (lf 13087719478) (lf 2483101701) (lf 2483101701)) (lf 88858040197222780681601030) (lf 1794255) (lf 1876149)) (node (node (lf 1695903) (lf 15436734566) (lf 1695903) (lf 1695903)) (lf 7449468967) (lf 794709) (lf 3211529)) (node (lf 118209782145171) (lf 855785096552431766) (lf 123709890896033) (lf 3219847)) (node (lf 35736342749213) (lf 106115691389105) (lf 139104127639725) (lf 105563585773596))) (node (node (node (lf 188423) (lf 13893107776) (lf 188423) (lf 188423)) (lf 8486322024707295297670) (lf 15906611405) (lf 8523833435)) (node (node (lf 11879587985) (lf 126458199326806) (lf 11879587985) (lf 11879587985)) (lf 35737416572945) (lf 68725718605909) (lf 3211553)) (node (lf 101715094446217) (lf 864792845495992472) (lf 61029942616103) (lf 1597447)) (node (lf 123705863954585) (lf 811075) (lf 62129856897071) (lf 100066832859176))) (node (node (node (lf 92919001325701) (lf 1597524) (lf 92919001325701) (lf 92919001325701)) (lf 8560118009301034123428) (lf 123709085556937) (lf 572022031244836926)) (node (node (lf 46731190542357) (lf 138554572243056) (lf 46731190542357) (lf 46731190542357)) (lf 132504104607917) (lf 139103322218653) (lf 3350935)) (node (lf 1286173) (lf 35738356211743) (lf 7047274537) (lf 1867911)) (node (lf 11208532131) (lf 98531217821735768159698950) (lf 8855513644349823500462) (lf 12215222326)))) (node (node (node (node (lf 1106053) (lf 12080242740) (lf 1106053) (lf 1106053)) (lf 99517413499013) (lf 647245) (lf 9445818464106941382832)) (node (node (lf 918828891648401540) (lf 15302459464) (lf 918828891648401540) (lf 918828891648401540)) (lf 130304007577741) (lf 14899929286) (lf 1157564758318907584)) (node (lf 30238650343447) (lf 101716973625493) (lf 9371954918371161129118) (lf 3318163)) (node (lf 6375596055) (lf 17114325175) (lf 15906726059) (lf 10201235480))) (node (node (node (lf 10000343173) (lf 12214501430) (lf 10000343173) (lf 10000343173)) (lf 127004935774371) (lf 1925339) (lf 974935)) (node (node (lf 2214731785) (lf 16913129596) (lf 2214731785) (lf 2214731785)) (lf 16040468655) (lf 794697) (lf 3162383)) (node (lf 7896026205551422750854) (lf 104465886920854) (lf 9445746397716005126304) (lf 10470088732)) (node (lf 35736342732817) (lf 106115288670369) (lf 139104396091597) (lf 10469629980))) (node (node (node (lf 1237127) (lf 15302393920) (lf 1237127) (lf 1237127)) (lf 468400752277372964) (lf 663631) (lf 68727664902236)) (node (node (lf 1204243) (lf 15302656096) (lf 1204243) (lf 1204243)) (lf 11215908654132681310224) (lf 53332555767837) (lf 3227941)) (node (lf 828746454143238280) (lf 12752076954) (lf 4353927054535982366758) (lf 13422878792)) (node (lf 123705863938201) (lf 11953868503918561476612) (lf 110621361574202983892762670) (lf 109962437656616))) (node (node (node (lf 110511187435657) (lf 15033983072) (lf 110511187435657) (lf 110511187435657)) (lf 8560118009301034107016) (lf 123709085524113) (lf 140754603065534)) (node (lf 46732801187861) (lf 132503030800529) (lf 1135028616763637916) (lf 3342663)) (node (lf 88521223397517) (lf 69823216672815) (lf 7047028777) (lf 16107233392)) (node (lf 1351717) (lf 8486466157489704943750) (lf 62129856946225) (lf 13423181896)))) (node (node (node (node (lf 1204359) (lf 123157382692916) (lf 1204359) (lf 1204359)) (lf 8412526037914533249156) (lf 745539) (lf 974899)) (node (node (lf 647215) (lf 688207) (lf 647215) (lf 647215)) (lf 8707655931444491223180) (lf 122060220711062) (lf 3195139)) (node (lf 84023517438318590189256710) (lf 531458844581576742) (lf 53332555735073) (lf 3309923)) (node (lf 12819112095) (lf 140200551833759) (lf 68727060930667) (lf 126454038577176))) (node (node (node (lf 11074117765) (lf 126456051843126) (lf 11074117765) (lf 11074117765)) (lf 100617059360931) (lf 7315529805) (lf 8523800631)) (node (node (lf 5436088337) (lf 15033172052) (lf 5436088337) (lf 5436088337)) (lf 12819226791) (lf 6376104027) (lf 3293455)) (node (lf 18143619751945) (lf 106115288719529) (lf 6913024035) (lf 1409159)) (node (lf 53330676293649) (lf 1153027620231119024) (lf 130307497500845) (lf 123155772080156))) (node (node (node (lf 22541129293829) (lf 139650862661696) (lf 22541129293829) (lf 22541129293829)) (lf 97318121824421) (lf 1712335) (lf 140754468831452)) (node (node (lf 10403094675) (lf 139653010145376) (lf 10403094675) (lf 10403094675)) (lf 132503030849709) (lf 68725718556701) (lf 3178801)) (node (lf 10671595675) (lf 1392794) (lf 130857454854310) (lf 1695879)) (node (lf 106113677861009) (lf 125907840311429) (lf 140203907735783) (lf 117659019165736))) (node (node (node (lf 7379382255801213173892) (lf 15436636262) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 129204227498147) (lf 8855378520966094717072) (lf 141304359002337)) (node (lf 99516071190675) (lf 3691421747) (lf 69825498701855) (lf 3260747)) (node (lf 121506572230797) (lf 11732696719070564040734) (lf 132506789404873) (lf 17046757502)) (node (lf 1315079680977813508) (lf 5436416009) (lf 508967238012370992) (lf 14362706006)))) (node (node (node (node (lf 1597603) (lf 138550545711156) (lf 1597603) (lf 1597603)) (lf 30239724216359) (lf 1695949) (lf 679987)) (node (node (lf 1433745) (lf 15033172047) (lf 1433745) (lf 1433745)) (lf 1433647) (lf 5839167513) (lf 3285391)) (node (lf 100615985504407) (lf 105015777091751) (lf 123710025212065) (lf 3211631)) (node (lf 12819095703) (lf 35738289143856) (lf 132507057873125) (lf 92369446043676))) (node (node (node (lf 13221798021) (lf 12885450816) (lf 13221798021) (lf 13221798021)) (lf 6715398561535624495238) (lf 15906513101) (lf 8523849851)) (node (node (lf 10805715085) (lf 16912449620) (lf 10805715085) (lf 10805715085)) (lf 1450033) (lf 14967070875) (lf 3211543)) (node (lf 101715094462613) (lf 106115288703129) (lf 130307497435301) (lf 12214919222)) (node (lf 88521357631641) (lf 1153027619828400288) (lf 62129856929895) (lf 138548935098396))) (node (node (node (lf 79791760533807327459983364) (lf 1695811) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 97318121808009) (lf 1712209) (lf 572024230805094494)) (node (node (lf 29138736029715) (lf 17047519358) (lf 29138736029715) (lf 29138736029715)) (lf 106114751766697) (lf 123709890977949) (lf 3244351)) (node (lf 10671579283) (lf 68723839311901) (lf 1908841) (lf 14362402902)) (node (lf 8264866511433774596240) (lf 1026932878448541828) (lf 131407411994799) (lf 131952670539816))) (node (node (node (lf 95117487743109) (lf 16913031292) (lf 95117487743109) (lf 95117487743109)) (lf 15771984035) (lf 5704933395) (lf 141304358772929)) (node (lf 99516071190661) (lf 3691405331) (lf 123710025195735) (lf 3211601)) (node (lf 990879889489084564) (lf 17114341567) (lf 128108474212521) (lf 98966247473176)) (node (lf 99517413499043) (lf 128107132035271) (lf 132507192107217) (lf 16107536496))))) (node (node (node (node (node (lf 286725) (lf 12080144436) (lf 286725) (lf 286725)) (lf 99517145063557) (lf 1044945627757707400) (lf 9445818464107210014896)) (node (node (lf 112711552835717) (lf 13422461000) (lf 112711552835717) (lf 112711552835717)) (lf 130303739125925) (lf 1761367) (lf 1157564759124345056)) (node (lf 810733705035423876) (lf 32988906012692) (lf 140202833862815) (lf 3211615)) (node (lf 4228128799) (lf 140200686117023) (lf 7449976939) (lf 109961363914776))) (node (node (node (lf 2483200005) (lf 109963377180726) (lf 2483200005) (lf 2483200005)) (lf 88859811120685952352403462) (lf 1925327) (lf 16913301684)) (node (node (lf 1695919) (lf 16107044943) (lf 1695919) (lf 1695919)) (lf 7449600047) (lf 6510256153) (lf 3227913)) (node (lf 118209782210711) (lf 104465954168998) (lf 1153045214564942032) (lf 10200743943)) (node (lf 35736342749209) (lf 141300197744825) (lf 139104396091621) (lf 10469531676))) (node (node (node (lf 319495) (lf 12885590080) (lf 319495) (lf 319495)) (lf 1384489) (lf 14832738445) (lf 2072701)) (node (node (lf 14027071633) (lf 131955757547606) (lf 14027071633) (lf 14027071633)) (lf 62126769446953) (lf 51133398294557) (lf 3244321)) (node (lf 6789122479188201341064) (lf 833265998702641304) (lf 4353927054535982596166) (lf 1105987)) (node (lf 123708011454623) (lf 1614019) (lf 69826572574767) (lf 105564391079976))) (node (node (node (lf 110511187370117) (lf 14362001475) (lf 110511187370117) (lf 110511187370117)) (lf 8560081976655523119240) (lf 132506252353741) (lf 141304358756543)) (node (node (lf 29138736029701) (lf 139654083887216) (lf 29138736029701) (lf 29138736029701)) (lf 132503030833297) (lf 139103053652125) (lf 3227973)) (node (lf 51129505521685) (lf 69823350956087) (lf 7584161865) (lf 15435874311)) (node (lf 11476967587) (lf 127008023060679) (lf 9372026984762365821102) (lf 12886310976)))) (node (node (node (node (lf 1204357) (lf 13893009460) (lf 1204357) (lf 1204357)) (lf 125906229502117) (lf 630851) (lf 9445818463007429755056)) (node (node (lf 385041) (lf 131954818023496) (lf 385041) (lf 385041)) (lf 130303739076749) (lf 122060220711062) (lf 1157563658807279808)) (node (lf 47832447000599) (lf 101167217803412) (lf 9371950412022486253726) (lf 3342687)) (node (lf 6375858207) (lf 17114325167) (lf 16040943787) (lf 117657945423896))) (node (node (node (lf 11074084997) (lf 117659958689846) (lf 11074084997) (lf 11074084997)) (lf 100617059377319) (lf 1053962173398220994) (lf 974903)) (node (node (lf 3288473609) (lf 17046683727) (lf 3288473609) (lf 3288473609)) (lf 11745452199) (lf 794649) (lf 3211535)) (node (lf 1253401) (lf 106115288719541) (lf 1153045214564843680) (lf 11274616839)) (node (lf 53330676293661) (lf 141300197695665) (lf 139104396091565) (lf 13892812828))) (node (node (node (lf 1368199) (lf 126456722931776) (lf 1368199) (lf 1368199)) (lf 468396903785332744) (lf 647239) (lf 68727664902204)) (node (node (lf 1543675923) (lf 126458870415456) (lf 1543675923) (lf 1543675923)) (lf 11216124826914795094032) (lf 68725987057741) (lf 3309861)) (node (lf 828750302635278472) (lf 1556650) (lf 4353927053985891008550) (lf 647175)) (node (lf 106113677893777) (lf 125907840344261) (lf 132507192090855) (lf 11274936360))) (node (node (node (lf 110512261177481) (lf 1867843) (lf 110512261177481) (lf 110512261177481)) (lf 96218878664867) (lf 132505178546321) (lf 140754602934462)) (node (lf 46732801122309) (lf 132504104607889) (lf 1135030266232406172) (lf 3162443)) (node (lf 121506840682651) (lf 69823216672799) (lf 132506789404901) (lf 16912449543)) (node (lf 29139809902627) (lf 1646665) (lf 62129856716849) (lf 1409103)))) (node (node (node (node (lf 1335431) (lf 15302295604) (lf 1335431) (lf 1335431)) (lf 8412526040113757855876) (lf 876611) (lf 1007715)) (node (node (lf 9961593105864873607174) (lf 1695828) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1062946280693907596) (lf 122060220711062) (lf 3227907)) (node (lf 87421443301523) (lf 531458844581576726) (lf 436900847076114464) (lf 3342691)) (node (lf 10671579287) (lf 9371810785588483047582) (lf 68727060930637) (lf 131951596797976))) (node (node (node (lf 13221601413) (lf 131953610063926) (lf 13221601413) (lf 13221601413)) (lf 127005338427555) (lf 7315628109) (lf 7986798647)) (node (node (lf 5436219409) (lf 1867860) (lf 5436219409) (lf 5436219409)) (lf 16040452263) (lf 6376087635) (lf 3326223)) (node (lf 2214797333) (lf 106115288719513) (lf 13060772241828601151522) (lf 12080021511)) (node (lf 87045020344130017658339344) (lf 1153027620231119008) (lf 139104127393965) (lf 15302098972))) (node (node (node (lf 40134925950981) (lf 13422362691) (lf 40134925950981) (lf 40134925950981)) (lf 92919941079177) (lf 1695943) (lf 2089087)) (node (node (lf 10403111059) (lf 15436906598) (lf 10403111059) (lf 10403111059)) (lf 106114751783081) (lf 68725718491165) (lf 3244337)) (node (lf 10537361555) (lf 12752076954) (lf 1071984270166769830) (lf 688135)) (node (lf 123705863905425) (lf 1026932878649893058) (lf 132507192058031) (lf 123156577386536))) (node (node (node (lf 7379454313395251101828) (lf 16107044931) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 15772000427) (lf 8855446076609906966672) (lf 141304359002305)) (node (lf 99516339626131) (lf 3557187619) (lf 69825364451415) (lf 3293515)) (node (lf 121506840682645) (lf 12953575607) (lf 128108608430249) (lf 85772107743256)) (node (lf 95119098552483) (lf 3837283095438648967176) (lf 508966138500743216) (lf 15033794656)))) (node (node (node (node (lf 873787397950718084) (lf 139650057355316) (lf 873787397950718084) (lf 873787397950718084)) (lf 56628540153895) (lf 1679555) (lf 549504032302579762)) (node (node (lf 1695889) (lf 15034081376) (lf 1695889) (lf 1695889)) (lf 3288719399) (lf 794711) (lf 3326211)) (node (lf 118208171548823) (lf 105015777091735) (lf 141302345490641) (lf 3285391)) (node (lf 14966841503) (lf 35738289143840) (lf 139104396091627) (lf 11544002588))) (node (node (node (lf 7231862348606289805445) (lf 13087801408) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8486285992611741450374) (lf 14832738501) (lf 8389615723)) (node (node (lf 14026940557) (lf 17046683732) (lf 14026940557) (lf 14026940557)) (lf 35737416622121) (lf 122060556427418) (lf 3227927)) (node (lf 88520954929289) (lf 101716973658265) (lf 15369543845) (lf 12885426183)) (node (lf 106113677910173) (lf 1597507) (lf 69826572574827) (lf 139648446742556))) (node (node (node (lf 84122371432581) (lf 1597519) (lf 84122371432581) (lf 84122371432581)) (lf 128105521160357) (lf 62128917192777) (lf 572024230805094462)) (node (node (lf 29139004465171) (lf 131956831289446) (lf 29139004465171) (lf 29139004465171)) (lf 97318390276241) (lf 139103053766813) (lf 3277119)) (node (lf 14698143899) (lf 68723570810909) (lf 7584161895) (lf 15033171975)) (node (lf 1335331) (lf 1630279) (lf 140203773485231) (lf 138549740404776))) (node (node (node (lf 95118293082253) (lf 17046683715) (lf 95118293082253) (lf 95118293082253)) (lf 97318390292645) (lf 6107586579) (lf 141304224686305)) (node (lf 99516339626117) (lf 1482805) (lf 140202833862875) (lf 3244369)) (node (lf 990879889489084556) (lf 106115691372719) (lf 132506789159081) (lf 100065759117336)) (node (lf 125905692565667) (lf 128106595147913) (lf 132507192107185) (lf 16912842876))))) (node (node (node (node (node (lf 286739) (lf 13087703092) (lf 286739) (lf 286739)) (lf 125906229469349) (lf 1044949476249747592) (lf 8892402629997261095088)) (node (node (lf 112711552966797) (lf 117661166649416) (lf 112711552966797) (lf 112711552966797)) (lf 130303739125901) (lf 52232641372183) (lf 1157564759124345024)) (node (lf 1237015) (lf 29140413874196) (lf 140202699612375) (lf 3244383)) (node (lf 6375612447) (lf 12819292335) (lf 7315742819) (lf 10201194520))) (node (node (node (lf 4630683653) (lf 12214460470) (lf 4630683653) (lf 4630683653)) (lf 96218610196643) (lf 1794243) (lf 1040503)) (node (node (lf 927837191354318982) (lf 16107823216) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702695) (lf 696393) (lf 3326217)) (node (lf 6715326495144419672198) (lf 104465954168982) (lf 1013431976714698912) (lf 10201653272)) (node (lf 53330676293663) (lf 141300197744817) (lf 132507057823949) (lf 13087506460))) (node (node (node (lf 581639) (lf 117660629778496) (lf 581639) (lf 581639)) (lf 26940786663461) (lf 8707854109071898083468) (lf 68727732019293)) (node (node (lf 14027202705) (lf 138552827412566) (lf 14027202705) (lf 14027202705)) (lf 62125695639569) (lf 68725718605853) (lf 3277089)) (node (lf 720660063086346376) (lf 864792845361676440) (lf 4353927054535982596134) (lf 1597575)) (node (lf 88521223381137) (lf 1630403) (lf 69826438291503) (lf 11274838056))) (node (node (node (lf 110512261111941) (lf 14362894422) (lf 110512261111941) (lf 110512261111941)) (lf 8560118005452542083208) (lf 132505178579089) (lf 140203773386943)) (node (node (lf 46732801155093) (lf 139654889193596) (lf 46732801155093) (lf 46732801155093)) (lf 106114751733905) (lf 1135030266232520908) (lf 3211591)) (node (lf 51131384602653) (lf 69823350956079) (lf 7584161833) (lf 15436144742)) (node (lf 11476983971) (lf 7896134315035445444742) (lf 9372022478413690945710) (lf 1409091)))) (node (node (node (node (lf 1335429) (lf 12080283700) (lf 1335429) (lf 1335429)) (lf 125905692565637) (lf 745551) (lf 1007735)) (node (node (lf 647185) (lf 138551887888456) (lf 647185) (lf 647185)) (lf 792728653582860428) (lf 14899929238) (lf 3162371)) (node (lf 47832446984211) (lf 1499191) (lf 1843297) (lf 3195235)) (node (lf 10805829787) (lf 17114325151) (lf 130857723322538) (lf 123155503644696))) (node (node (node (lf 13221568645) (lf 123157516910646) (lf 13221568645) (lf 13221568645)) (lf 127005338443943) (lf 1679437) (lf 8523800679)) (node (node (lf 5435957257) (lf 17047347326) (lf 5435957257) (lf 5435957257)) (lf 12819226795) (lf 598041) (lf 3244303)) (node (lf 13745439023113) (lf 101717107974313) (lf 1153045214430625952) (lf 11275395112)) (node (lf 35736342700049) (lf 141300197630113) (lf 132507057627309) (lf 10469670940))) (node (node (node (lf 1630343) (lf 131954281152576) (lf 1630343) (lf 1630343)) (lf 468400752277372936) (lf 778319) (lf 68727664771132)) (node (node (lf 5570207763) (lf 131956428636256) (lf 5570207763) (lf 5570207763)) (lf 97318524526761) (lf 68725987057693) (lf 3211559)) (node (lf 828750302635262088) (lf 1556634) (lf 131407143297191) (lf 1695751)) (node (lf 123705863938193) (lf 112713432342661) (lf 140203907735787) (lf 13892911144))) (node (node (node (lf 110512261243017) (lf 1867971) (lf 110512261243017) (lf 110512261243017)) (lf 11745468587) (lf 132506252353681) (lf 1153061708313116862)) (node (lf 83418980732527781374738436) (lf 7084346957107568115856) (lf 1826911) (lf 3195211)) (node (lf 86322065875085) (lf 11732417495893667069982) (lf 128108608659657) (lf 16912539772)) (node (lf 29139809902597) (lf 44535120453641) (lf 508967238281003088) (lf 1695916)))) (node (node (node (node (lf 1335443) (lf 126455917625396) (lf 1335443) (lf 1335443)) (lf 1368103) (lf 876635) (lf 1007667)) (node (node (lf 1187975) (lf 14362001487) (lf 1187975) (lf 1187975)) (lf 1062944631225090188) (lf 6510272597) (lf 3252619)) (node (lf 100615582834835) (lf 531454995955236886) (lf 123710025212113) (lf 3244397)) (node (lf 12819095707) (lf 1581121) (lf 1639371844329750604) (lf 138548666662936))) (node (node (node (lf 11074183301) (lf 138550679928886) (lf 11074183301) (lf 11074183301)) (lf 127005875298467) (lf 14027432133) (lf 7986667575)) (node (node (lf 2951695242168969035784) (lf 15435874388) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 16040583343) (lf 14967087323) (lf 3178773)) (node (lf 2214797321) (lf 101717107875993) (lf 15638241477) (lf 12080701492)) (node (lf 87046200935750735069642768) (lf 1153027620231053472) (lf 9298240007368016167116) (lf 126454307012636))) (node (node (node (lf 40134926016521) (lf 13423370312) (lf 40134926016521) (lf 40134926016521)) (lf 101716705222823) (lf 1827023) (lf 69827243663423)) (node (node (lf 84672462880915) (lf 16107995248) (lf 84672462880915) (lf 84672462880915)) (lf 132503030849705) (lf 105180088500219139439820828) (lf 3260721)) (node (lf 120407060603027) (lf 35738221977629) (lf 127558852591782) (lf 1106004)) (node (lf 123708011454617) (lf 918844288368394372) (lf 140203907735727) (lf 15302197288))) (node (node (node (lf 1207006483456303108) (lf 16107724912) (lf 1207006483456303108) (lf 1207006483456303108)) (lf 11745452195) (lf 5839167571) (lf 141304358904033)) (node (lf 86321931657349) (lf 3557187603) (lf 69825364418591) (lf 3342667)) (node (lf 121506572181645) (lf 12953575599) (lf 132506789388489) (lf 92369177608216)) (node (lf 99517145063587) (lf 114912455614661) (lf 132507192107241) (lf 1867948)))) (node (node (node (node (lf 1089541) (lf 105565330604086) (lf 1089541) (lf 1089541)) (lf 56628540137507) (lf 1794253) (lf 2072805)) (node (node (lf 1302663) (lf 1867855) (lf 1302663) (lf 1302663)) (lf 7449485359) (lf 712777) (lf 3350935)) (node (lf 118209782161559) (lf 101717107859607) (lf 141302345490593) (lf 3252619)) (node (lf 8191210140627843104918) (lf 35738289045536) (lf 132507057873069) (lf 98966515908636))) (node (node (node (lf 1105927) (lf 109964048269376) (lf 1105927) (lf 1105927)) (lf 8486322021408760414342) (lf 15906480325) (lf 8389615707)) (node (node (lf 10805715081) (lf 123159664394326) (lf 10805715081) (lf 10805715081)) (lf 62125695688745) (lf 1810525) (lf 3277079)) (node (lf 101715631349911) (lf 106115288604825) (lf 1062977070777794724) (lf 12886007872)) (node (lf 123705863954589) (lf 565315) (lf 62129856929839) (lf 11544100904))) (node (node (node (lf 92918464454789) (lf 1695939) (lf 92918464454789) (lf 92918464454789)) (lf 128105521160329) (lf 62127843385361) (lf 572024230804963390)) (node (node (lf 46732801122323) (lf 138553901154406) (lf 46732801122323) (lf 46732801122323)) (lf 132503030833321) (lf 139103322218701) (lf 3309887)) (node (lf 14698111123) (lf 1564735) (lf 62129454243881) (lf 15033491552)) (node (lf 2617548835) (lf 56630687899719) (lf 140203773452463) (lf 139649252048936))) (node (node (node (lf 112711552868493) (lf 17047249022) (lf 112711552868493) (lf 112711552868493)) (lf 97318390292621) (lf 51132995624981) (lf 141304224686273)) (node (lf 810733705035423890) (lf 29140480991253) (lf 123710025195679) (lf 3342673)) (node (lf 990878240020267148) (lf 106115691372703) (lf 1049465172316979368) (lf 105563317338136)) (node (lf 99517413531813) (lf 1044949476249747652) (lf 132507192074417) (lf 17047060606))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 109963242962996) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125905424130181) (lf 1044949476249731208) (lf 9445818464107209818288)) (node (node (lf 918820095555379332) (lf 123158724870216) (lf 918820095555379332) (lf 918820095555379332)) (lf 130304007577765) (lf 122609976533143) (lf 1157564759124213952)) (node (lf 30238247673875) (lf 32988905898004) (lf 8265145767599913156766) (lf 3277151)) (node (lf 4228112407) (lf 12819292319) (lf 16040960235) (lf 13892780056))) (node (node (node (lf 4630814725) (lf 13893025846) (lf 4630814725) (lf 4630814725)) (lf 100616656707747) (lf 1925315) (lf 974951)) (node (node (lf 1187857) (lf 16912449615) (lf 1187857) (lf 1187857)) (lf 12819243183) (lf 696345) (lf 3244301)) (node (lf 7895918115861830975622) (lf 101167352037526) (lf 1153045214564941984) (lf 10469212167)) (node (lf 35736342732825) (lf 141300197744801) (lf 132507057823917) (lf 109961632350236))) (node (node (node (lf 1122439) (lf 123158187999296) (lf 1122439) (lf 1122439)) (lf 26940786647049) (lf 1695823) (lf 68726792364093)) (node (node (lf 7674638256168252833928) (lf 139652339056726) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446929) (lf 68725987057749) (lf 3178789)) (node (lf 828750302635278484) (lf 12819194011) (lf 4353900032388126785574) (lf 13422362631)) (node (lf 106113677893785) (lf 11953832472922519257092) (lf 110620845065368920025317422) (lf 13087604776))) (node (node (node (lf 92919001391241) (lf 15033172035) (lf 92919001391241) (lf 92919001391241)) (lf 8560118009301034123400) (lf 132506252353737) (lf 140754603065566)) (node (lf 29139004465157) (lf 132504104607913) (lf 1135030266232520860) (lf 3227975)) (node (lf 88521223397525) (lf 69823350956063) (lf 62129453998121) (lf 16107044871)) (node (lf 93469629776035) (lf 8486430125394151096454) (lf 1974385) (lf 1597612)))) (node (node (node (node (lf 1597573) (lf 117659824472116) (lf 1597573) (lf 1597573)) (lf 8412526040113757855906) (lf 876623) (lf 974947)) (node (node (lf 647199) (lf 139651399532616) (lf 647199) (lf 647199)) (lf 1062946280693907620) (lf 14430027926) (lf 3187075)) (node (lf 47832447049751) (lf 279253416822489110) (lf 53332690051105) (lf 3228003)) (node (lf 10805829783) (lf 140200551833775) (lf 1941613) (lf 15302066200))) (node (node (node (lf 10000375941) (lf 15302311990) (lf 10000375941) (lf 10000375941)) (lf 127005875314855) (lf 6241787981) (lf 8523800663)) (node (node (lf 3288604689) (lf 14362001492) (lf 3288604689) (lf 3288604689)) (lf 16040452267) (lf 1794139) (lf 3260687)) (node (lf 2214797335) (lf 101717107974297) (lf 7181492323) (lf 1409031)) (node (lf 53330676293657) (lf 869299194036617376) (lf 139104127590573) (lf 117658213859356))) (node (node (node (lf 1122313) (lf 138551351017536) (lf 1122313) (lf 1122313)) (lf 468400752277356552) (lf 909391) (lf 68726725247036)) (node (node (lf 10134659219) (lf 138553498501216) (lf 10134659219) (lf 10134659219)) (lf 106114751783085) (lf 68725718556749) (lf 3227943)) (node (lf 87421711769747) (lf 12752076954) (lf 130857454854342) (lf 1105999)) (node (lf 123708011454621) (lf 125907571875973) (lf 132507192090799) (lf 11274977320))) (node (node (node (lf 6198790635083801870468) (lf 15435874371) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11611234467) (lf 8265082710607389065360) (lf 140203706269886)) (node (lf 86321931657363) (lf 8855301943827497287824) (lf 69825498701911) (lf 3244363)) (node (lf 121506572230805) (lf 11732696719620923834398) (lf 128108608659625) (lf 17046683655)) (node (lf 1315073083908046852) (lf 4899528713) (lf 508967238281003056) (lf 1409108)))) (node (node (node (node (lf 1597587) (lf 131953475846196) (lf 1597587) (lf 1597587)) (lf 30239321546787) (lf 12175328519692063703106) (lf 811059)) (node (node (lf 1302673) (lf 14362992726) (lf 1302673) (lf 1302673)) (lf 1062946280693858444) (lf 712789) (lf 3260675)) (node (lf 118207768879251) (lf 531458844581478422) (lf 141302345490653) (lf 3309933)) (node (lf 14966579355) (lf 35738356260913) (lf 1639378441399517260) (lf 139648178307096))) (node (node (node (lf 13221666949) (lf 139650191573046) (lf 13221666949) (lf 13221666949)) (lf 127005875364007) (lf 14832771277) (lf 974953)) (node (node (lf 9731940489) (lf 16107044948) (lf 9731940489) (lf 9731940489)) (lf 8781505959783715651750) (lf 14832853147) (lf 3227925)) (node (lf 144128933447761928) (lf 106115288703145) (lf 15906676933) (lf 12214255623)) (node (lf 87046201075363972919820312) (lf 9445602264933327044768) (lf 1957999) (lf 131951865233436))) (node (node (node (lf 40134926082057) (lf 647235) (lf 40134926082057) (lf 40134926082057)) (lf 97318121824393) (lf 1958095) (lf 69826438225983)) (node (node (lf 1220629) (lf 16913301628) (lf 1220629) (lf 1220629)) (lf 132504104607919) (lf 139103322218715) (lf 3211583)) (node (lf 14698127515) (lf 68723839311925) (lf 130857387475110) (lf 14362001415)) (node (lf 123708011454609) (lf 1026930679425286276) (lf 140203773485287) (lf 126455112319016))) (node (node (node (lf 86321394720901) (lf 16912449603) (lf 86321394720901) (lf 86321394720901)) (lf 15772016811) (lf 6107603027) (lf 141304358904001)) (node (lf 99516339658901) (lf 3691405347) (lf 105784551419033653416149022) (lf 3178833)) (node (lf 720662262378037388) (lf 12953575583) (lf 132506789388457) (lf 11543969816)) (node (lf 125905424130211) (lf 110514274869385) (lf 141303419363565) (lf 15436447846)))) (node (node (node (node (lf 1409359877) (lf 12214362166) (lf 1409359877) (lf 1409359877)) (lf 56628540203047) (lf 1925325) (lf 2072757)) (node (node (lf 1433735) (lf 1867983) (lf 1433735) (lf 1433735)) (lf 4228243495) (lf 712729) (lf 3178761)) (node (lf 100615985488019) (lf 105015642742935) (lf 141302345474257) (lf 3187075)) (node (lf 1318945) (lf 35738154827808) (lf 130307900350637) (lf 100066027552796))) (node (node (node (lf 73735) (lf 12885549120) (lf 73735) (lf 73735)) (lf 8486322024707362447494) (lf 13758931085) (lf 8523833451)) (node (node (lf 11879456905) (lf 15302574166) (lf 11879456905) (lf 11879456905)) (lf 62126769446959) (lf 68725987057755) (lf 3178785)) (node (lf 101715094462601) (lf 864792845495992488) (lf 1892455) (lf 548871)) (node (lf 106113677910169) (lf 581699) (lf 69826572574823) (lf 98967321215016))) (node (node (node (lf 110510650499205) (lf 688195) (lf 110510650499205) (lf 110510650499205)) (lf 6789194545579406164104) (lf 101553310987325458780586000) (lf 572024230268092478)) (node (node (lf 29139004497941) (lf 139653412798566) (lf 29139004497941) (lf 29139004497941)) (lf 106114751766673) (lf 123709890863261) (lf 3326271)) (node (lf 981871590655615122) (lf 35738356211759) (lf 7047274569) (lf 1867783)) (node (lf 6644080675) (lf 98530627489893313900199942) (lf 9372026984762366017742) (lf 12081004596))) (node (node (node (lf 95118293049477) (lf 13422420040) (lf 95118293049477) (lf 95118293049477)) (lf 130304007577771) (lf 6241820693) (lf 141304224555201)) (node (lf 810731505810817156) (lf 33538661720085) (lf 140202833862871) (lf 3277149)) (node (lf 990879889489035404) (lf 140200686117047) (lf 1080992018976014504) (lf 10201096216)) (node (lf 95119098552453) (lf 936859236700815496) (lf 132507057660081) (lf 100067638165556))))))
set_option maxRecDepth 524288 in
private def p2479550 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18ac4ff88ad10fa1dc43cb88c7106e15c453283e3023a176419989f1092201a411b89c294df182430584410b0e10aa536c1c703aa139a535c035020129a61ae85b70cb5299e0cc80a494cb0f8c53184e514ab12d424449ff8c4a27fa2ecc3e313ba298c2028a170856145423485d914aa1242531c43b086e0ff2530c3e30a9e124452fc5b712750dee1be837b0149294e33c84ff0a5611a45294a5d86ba246252dc7c712621e6252cc3c3078a0ff24b0c2e512c10e3e1c783910149295e08e814a94ab046c0524a53933619aa528c4970a56115427f85030eb20292527c067018d241620f8904949b115c22886089497106c21284e49493116c2f944eb845a17742a8446f814a175430186070aea10dc23744e789d610742734a478c721932522c2e7076d290e0828a4189da123251fc1f3147b09bc1464a3b84de079a51cc1e903e607fc485801b01ae054c0bc4a3780d6099a51ac9c5060528ce31c865c945f01ec5174a319382272c517c1c502fd28b638f868d000d1b8e38e86e294570d6c3274a29845e01b413346a38e3a1a8a513c5d10a9d259e1988966944b13343264a23866e0c2a510c35710a1287e37a84168daf037c1814371800e1a4439086d706e128761788314831b06340c8834c92d30c9c19282b112d1286e07a80ef003528660368402942f0f8c2a741098212041c4874a1582a20d22509c2df059e029247dc2c911f6024a508c5b70c0d1aae3558092941f18ac1884a0d845e0c8a505c1ab073d28260908326940f18ac41b46ef8dde105a502c11d091d280e08e832494030d7419149ff8c4e237a4fec11d066a0c924fdc08502fd27e609d825e8dff089c19146f18dfe1a6620b86990de127de10a854693eb021414b49f384e60a52494c1c1125127c608e832693df0f8c2b68554923318cc48c49ed8ade09824f5c04100860c524f4c19302bd279e072830684270dcc1a6420f841e003410949e581a212dc0af49e381260dc436dc6af0e361b6a35ac00701da1a3438f86b493c308340fd801a93bf046c24649d58b36180229bc7b10ab21eac3d285370c6e1ebc1f189d50f6e119c1fe89dd13be10ac2e5854e93bf0f2c3d949dd89f212224eac3e30ab21eac39485650f32155411687ad094e1dcc036840508d20294280848892f7046405246eb86c60e6229bc7b50a6e1ebc31bc4970f5914de2ad87b70f6615843cc86370f5a129c3b985590f62119c0368407079610143d587290c3a188429b87b90f3a25ec27684ff0a0213e424387bb0dd613a431c852d02961a0419a87a10f3e0d8c32e497b88ce1ca4246811b12f614ac292868113aa12f43d089db86ae19324bdc06d03a604f44bd46eb8a3a074c30582d585aa029216bc2eb05ae0292154c0c105520292347c68f0dd6105a4ecc11d12f9275e1a684b90cdd275633d86750f7218e43dd49d38c72192a4e8c0ab01520e724e7c19709721422330c28104da05fc0e281b90149197e330860d0cbd273630886150cb9272e03d89c09393175416a8608938f071c0e4884693570b644d549c58c2a19324e1c501014927064da80a5137f05441c3834c936b09b44da49ad84da26b24dec3e3092526ee0a980d4937309bc1a449b78dda105a4dac385069526ce0a8819c92030e2c48049b189fe19aa4d7c34d135b054405249ab83e6097a4d4c26f06a1269e0e4814492db0dd44b64989869a0d440c88988934b0b3405249a387120c924d0c38b0695267e27081c9133b119c296499b87020e0c052499984ce0784134499786e60c924cac22b0149264e1ab8794932309bc147498f86ae1fea4c6c2dd040209a24c5c35d0699262615680a4930f07dc132498586aa0c1a4c1c1fd05ba09a24c0c391064925fe117826492f7119c2028453014a0b541338269056625ea4bec3e3091d25ee23386050a72101a4bcc54d0cdd25de112826292eb089c193497386fe19a24b8c01b12df0f0c1e2840292db0ddc05249678456259a4b5c2a712d30644052496786f60c824b2c2d30456099a4b1c45108a610124b0c2d30149257e1bc834c92bb1014201843507b1256e2d382e112b3119c340860a92af0d64327495587c615524a9c95305b20b7442649538fc60b9c3fc4951840215e4131494f83fa1fd2430c86100352536233840492971d5444980a4929307540a549478f9222242bb888a928b187c45c4943832e057a4a0c093082e1aac39086ec927f15bc2a841258326034c092493d834e0e7a49dc4ed0cb124e61178554926f065425d493584361512499c5a705c60a5c05d860a9263137c26c842a925f127c442492d8c42201a495c4d10c9924a60e980a4924f05441a649258c66151430b83148d671ba434ec0930d3a1aca491c07b018d044e08980d492430794120491f85c20ed248ec2dd0fd1246e0e181d70149246610d8310922f07a418048f18c6623c248ac1af0735244e03d8296922306ac1cd490f800e024c34887210d551a5600386950d252436178830292170bc41824909800e105c34989078e3a1bba482c42909d1240e19e83b892030e3405248ff81d20c0a47ec093059623ee354871f0da123e61a3829291ef07340de80a491eb073c1da48f3884e006a478c21b0a8a185c18848ef843e17042a248eb91d623b624d84a9110923ae45e849d110d23a6457849b1161239e469855b11a9) (q (ReplayFast.packedGroup 6 0xffc25e896d00f6129c3cb87810c7224c4139851595760a4a12ec64304ba0ffe253878684bb13640e7851512da23d41d7851f155a0f0c1e28a5904ba0ffa28ac46900d62a72237c46f0c8629b44b185150fc21fe41788a9105e2190c53689b9057225243de856513561fd45258a9493570c54188824d020a0d7402789aa92931fb439882d305ca0cf403680a51292046c54a4a518cf22a624dcc64314da0bc44dc87bd0fea2a545258315062204141ae83b50a2e12324dcc33d00da252408283af06ba0c4a28ac64314da14544b1c62b150e281c39c882714a514564b182df13722b1432184bd08de29b416c8aab059e14545658ac08a2b19e452885150cd52b2e1788497159e2b445388ac70e520292563c7af0a1a14043cc85370f5e046c5634ac58742296c5624ac79596122a4dcc96305b226e4555c8270f9a0bc444f8aab092e225a555c45308aa122c0828315042a086c4f788a09373258c16782df1556190c536812b158e02944dc83c5092e219408d850109152b1e0b08745158d2aae3218a6d074a0e8452d896d08aa11442954a5b8092011c4a449639556258c3218a6d08de12f41d783b5067a19e428f851714b62b063cf8ac1106d296e24b8643158624141788acf15a218e4178850d097a19341ad853714b61ebc56687b295a329c43dd4acf94e21eda566cacb0916041409f8315080a086c2b687b495970f6c1f187b51593086c2df8548958f2a5c498816f04e60d3a4b1c64314da2aac47a851f075e0cf428b8497158e2ab422988270f9a225c178889f091604fc09c8962958f0f0c1e2886507fe04fc2454963934e258c082856d062a086c4504aad950224c2555c64314da0bec5558aad158a00440248009008e04040a24ac58c862b0c4b64ac186b6291a556c12b02c2137c26c8aad0e8a1d4439c8a970856035c0ba890b03d20a5c2c4828c955b0bec3218aab14da12f41bc896d115a209c31c82f11582192406b81750b1e2ab41824ac3883210842744ac186ba115422888270a560bc418983a3156704140a34aab94da11a403480c7153a01ec03c84b50a560e8c4a4814d019e04024cccab713322aca4d5c9ab0289292e10a821b13de1fda4d5c16f069926663218a2b14da266455589ab059e190c5478a4b09ce12843ae8a1b814a26e60a8834f04de09f450d8176935726ac515864314da266455589b8957f0af41628abd86de1b6e36d80928d5f1c6c3574ab1890a151a555c9990c86139c53682df00d201ec06383af086e139425b84b502ee04e42468aa493330d744cc8aab135712843ae49998c86139c5368a4b012a026416f806900f6031c21b84e5096e05dc07780f50036266406b84a1154a20b43e982f1121607a414688c9123207944f788ca93330cf40f9899913560a342b9892088df11bc5588ab69547139c5478aa302d606ec052826d069d2aee2c78648957307a44854a078c4a281a55bc4a1094e1e32558c46f15622aca55ac92705ad2ac62378ab1008e01a4555864314da0b844dc4ab188de2ac4559c4a10fe52ac6237864314da139c1708ab100921ce40a280d702ea242c0f482970b4e1d82558c64314da0b842738923155626e652584e7154603bc0b780f51372006a551ca9b15462abe22084e4955b07a414b4aab8c862a3c4b64aa985e22462552c4a1092e22f2551ca8f09ce2a6c272844302ee2a864d68292953712dc1a64a8f883210842724a878c5218ac415492388d6248a4adc2f10621124603d817688df190c340846708de2a3c1708a8712b62a6c0958a6d15461244295806909da2a8254dc2e10d0212f417d8343154a2aa40e78aab153628d2555c35b07621ca44b64aa985c21a041dc4aa78b5a181a552c1d707712a8e17084670d02190c0958a6d092214ac27684b5153a2a861da8a9f86ba28cc3b8896c94df29645374a9d818e110c03d84e892b70bec321857b12b6188a54dc0e901ca1dca1ecc3c307b12a3e23386810c861f9c39887ed092e129c3f8877714da14ac25a850105ae2a3a53bc35d076911be340846f0e621fb453b8a53152b125c3f8446f8d02190c5438a9505e21a0417086430a1a194c2378a9b06060d6c1bc88f50f652a6e34082e101ae03a40728a9714ee2a661bc83b4952f01240238729134e1c9254ac6810c862a1c39c8a7714a62a4e24b882a952329c43cd4a8f94de15d43fa4a8d950a1eea543c41908422a1c545c16109d12a2653887ae950f119c22a87ab039e14aa542c35b150703a44864a778a32075c48d899b0baa19b2237c2e10b4e15d43058a4d12b611ac273875d11a2266c23781bb076928ae53b881d05f60cfc5154a7d892e2112515ca2b01ca1df407487a101ae1f8c420883b14ea137c26c81c90856051c08282f10c5629f2540c273069528ae53a87e315022124220858f108220ec25e859f0856136451587a095032a043f14a7f86b60c0a53bc81d0c5629dc3f18a75150203a407287a10efa137c0368a7e95030bc4420883b0606242c1ad81e90f42137c26c842b04e60a540b8c17106a129fe17888411076035c07487a109b2269c215810514fb09cc1898a7b86ba0d2a53cc117091929de3f18841107612f42c784411092167c215864f06b61e8426c8a758942211a539c7a114e30d6c47f4a65840214f24cac4bd148d1766192832302322652248c6250c52) (ReplayFast.packedGroup 6 0x159446a4aed95da11a442a8af295e320845794a3d8bda17cc2dd82c51281270e4e18a3d075a05fa138c271051d2bb603d8a2f0282031a551c3a902e22bb4551811295db2bcc551c4a110d12a86276866e93c3131c32449af82a22a824b5c3110cb608542db82b68d8b07a4147826d135d0ea60b8866112da28bc077807b07521b1441089e1105d19863308af0924703044b546619546248c06086610e7a21044e0492392462bc255cc4c70c99248e41d866115722a0442081710e7a2a8c576817b02ae10ac0a9817f05f6248c07f803713820314222827f0695248e39e8aa302e220ec55c8aed12452ae655186610e7a21040b88643070e2b7c55c4aa395461b52573c12106490d26540858915ea0214140842b02ae0d222c4cae71386162257dc0e515f30d6c2688a3495ef01ec1d48af582fe05ec01a815301fd1a3600381ef0d1a1c7c363497992f20ca2551caa30cc22bc439e8841038a2702551caa315e12ae625088470e7a21041c48385070e1a1455c80a495471cf4420883b02e22bd4330873d108220ec0b88385070e029403d8a2f075203bc5514af582262bce4e1892295e31e84569c35b14e713445694661903a0bc453986610da916264d6817f02f60a340ab81530b1203fc215802915df10e40634ae7851e0a5c137807f0036246e0a9834c8dab129c3be4661903a1b543308aed12362b9a576c27d06952b9e39e883b02e2248e491817e95bf0b8c16880a49587041410a83149573129429684691079198639e88410cc207140dc8aa1814a29d6136834a924703bc07a801b0deb09bc1a5411382261bd449182810695248e550817a8deb01ec517829301de03d437a466185e21cf4420883b02e2248c51e81e90cc20c12491c73d107605c44914a3d822626b44e1c285069526b60bd89ad0519248e03d8a2f01ae03bc07a890b003607a451e4113852e01ec089466181ae19841a54113852e0a3c03f826d04de029400d815101de044a376c06912451b5636a881d02e20a9c39e884110761bb4052807b018228bc0bd80d702ae0d1c48581e9052a21242d8859f08551bb60c8819502f609f41a846d5903a1b5439e88410c861bb40e481c512021a1a376c81d0daa1cf4420817113861bb41ae881d0c5605c432188510d0a18e4252883d135613b432e49c38e7a21040b886430d0e1bb636289008b8f105c2e386ed0e421c624d5c4670a491b5636a891b8942271a36ac35d0c5605c453a84970a4e211427684ff14662142362c07b145e0ea41d6c0d715710ea60bd825d868e0a320b9c6d50e361b120b8c643097a09740b887e307521e6c273835b094e1ddc1d6825d02e205cc3f143ad8cf2291c3fe43a993720ea448d83ab075a084c0b78497028e04743f8491b935626e21d4c9b902e70dcc3218a6d06660eca0b8c25d02e205cc48d8ae70c86139c16782df06e62b0c1d489c307562b7c5748aea8753070c1d48ade95d7125c253878a95d3048c19249c38c86139c561891b059e0b7c5738373153613a421b8497094e14ac3c5872513852b9e48d82df059e190c56182fb14da0ccc3a28373014a2b9608c8ae386660c92570c4b50cd5110e22084430525246e48d8639135612f4253877315b70d6c326491b93560dcc3218ac309ce12f454d84e90882110c149826d155a246c1da86790f2e1eec0728ad586b628d2556c04900960ca24d5c64314da258e1998373075d1d1600880490012011c080814282e705c425e8ad50f4105c612e817302e21d141ff845308aa125c44b8931823a122a3a2c37312621d1455649319262258c19989aa92c7073c49882cf05be0dcc17d83b30a2e2b7c04e8adb12c52b7e0528add8092012c1904adb823206740b781469263073c1b983af06660ffc2538781155905c60b98841107624c4540884102e605c4153883b1262097425e8adb00f61cf441d827307120d444288153151e163c551829495b71cf4420825d070e029256cc06d029905c60b98841107624c40b88a8095af1734334417182e6097425e81710b1e2a3c1c48850951f18e43244171908220ec0b8417384ba29d40b98ad705be190c54789c082e729d412e817315af012c0248373065105ce53a817304b9286e07283028e27039451a41738c860dcc0b983af06662ada37ac26f00351a6e2d3853c84bb097450d84a50fd111de003869b0dc21bd438984170a6611dc30d4a9195222a62568c15f06992ad6072890c9437286c12e8a9d894a129c3c14a1b953a2ad4568864314da12f450d879f15ab0d6c569c0e91469286e41387391042286c4138821126205c42cf882e95a32ad454e825d094a0bc43218a6d15a229c43d34ad1894a21543a4888115a2286e16782df12da286a568c4a51102215449881710b3e2222567c37906952b3627a84f312812b2e10a821b158b155c4504171926209cc0b882929583167c46c4ab584ba2aae252883c954727844244a9d84ba28aa548c379156905ce0e581731545294e33b85d10c0526664cc80929457129425088868367024c0d989998d521c7c35f446f8b4e299212eca2b133211bc12e89b9894e1dda12ec25d1293129c3bd82f1094e29c43b9425d84ba25241ff89ab85f6258e16f82cf039e02944b68151069e09cc13e893102ee005c00780fe84bb09744a4c4a70e4909760e782fb04ba0d0c1dc83af0cf2))) (q (q (ReplayFast.packedGroup 6 0x5c007874095ff006400b800f0ea92bf627683db09152bde00b80190e1d2bd600c80170e3d218600c886095e31c1c27b46b388961acc1f04aed8bae153a563c19301a604a2562c07b05192afe131814104c12a9615f859112812a8e31c8a3307360e643268185096213dc057869d0e152a6613781f31523089c0f34a8d86e60ccc1d78a1302320c92537c2d9067a0eba532c2e10d020ed2530ca81002d296644d84ab0f0d28f651e889a949b03441a64a3d8936225a51cc347074a0a4a497ca39125e1e0a51cc49d095a1e2a50cc06908d6031a50ac157042527ce17982f50d29279631289ff046a1c6a4dbc151070e0d3a490c389069521f602e80c690f30b3c16f887592da285405248718c9e192c26284d30c761bba436c2f1062521a60ae842490cb224c1378273001e218600b873090bb169c2ce80190e392156136826f08560292043c033010d20ee149828d0b3a169c00c800f042120864208273001e21041378273002e1d52402c6771521006e3b4801a8fcf1d7441047c78eda20123c0c7250f011e9639c87e68eab1cf43e347418e6a1e92398c75510c11ca63ac87408e431d94390471f8e521c7a38ec7610e391c6e3b8871a8e231cb4388470f8e621c3a386c7490e191b8601e86e0878b01341e243bb8e860eea384c04b12410fa622983e887cb114c1f243e788a60f9a215c7510e110f8622583e087bf112c1ef43e1877e0f821efc3bf07bd006600c842a801f003c2154017802e10aa00dc87500352086434801a900b21e400d47818f02006a3f3c82100351f1e41d801a8f4b201400d474190ca006a390c87100351c7e3d2801a8e3b21b400d471b90fa006a388c7c700351c3e3f3801a8e1b215400d470990ba006a370c74100351096212801a878b0f1400d43bb8776006a20dc41b00350f0e1e1801a8dbf1b8436f46a58dc21a9220bc709082d024e38480928e031c2438040078e36001a358c71d0d611b3e38e86ce8d931c7436446bb8e3a1aea35bc71d0d6d1b9e38e86e68d5b1c8435646f38e4226da348c7210d211aa638f86a88a671c4429946b18e1e14ca356c70d0a65105e379841681271ac404946a98d52024a34bc6ad0125001e34b8006939f15b453049cb85862afa2ecc3350bb125be5268a6e8213010408445c7889e171a4aec96f12b923be31988ee935f15bc532499d83aa26724d6c5a113e526362bb898c92cb0cc44b242238086088a110c043044114ce1e08532878f0ef41e345c9889e172227bc44d09ed0f261de83c880b300fc02c43e1808a0f821efc04507bd117e224845e822301040884963871219ba154c45705510f561e183d480e7011c039406f808e01ba038c04700e111c6228847088e7114423941278092049a094c049025124861558920847f012c11f423b809608ea2f0c4570bc108e602582388483012c12048e9954a23a2284c4550a110f4e1e183d287af0f0c1eb45df88ae177a2f1c4570bc5142e22a850a8a0f115428343e9878a0fa21f2c3c507c9179622b85e487cf0f141f3416f82de27924a4c455139d049602481248db71834326469386fe19e41db46618cf214de27f852688ef0d6c11ec4d1148d044e089823d15a61eaa11ec661022608f423b8373076a129c55b87730cf20d6c2688a470f2d11de11e8113129108f63308963022619840b889af135a18e411e879f06b624aa1d6c3e3143108f624b84a1094a18e409582f114e21c9c3d187a90f4e1ec43d78537133a1edc11e83ad0f322b1c34980eb01ba11fc324864d0b26164417f84770f660da44e58215043627bc3da46938c720bc4538823d0f4a242c18181e90d2619242c78297051e09b413980a508d201f429284f908551a4e17887a90f461c9c31c84c1099e191c36d8369147a116451c85bb0b7e1a4a51cc659120f13b429246db85e218e432d89190b761a4e34989070db50eb6178833d075e0d744b683110626019c10a810504be0eb40a149cb862a0924125811101561af4357c6af012526be308862b14e21e7a4d6c661022612844d68a990cf21ec4542882c88ef0c4448c821708ed26b65468836933b1a044ce43498cee2a62089c11307fe0d224b5c2f505e607b434a45898cb617bc15e85888db713044b546938e1e1a4c18281ed03d6001c29984790c35162632c85ef03160b1436d836c86931624089866102e20bec1b98349002e003c07f89cb02fd216e05885f08b13044c1ff85888d231a440034589822619840b882fb10b60ebc1a189ad1042162457a81ff03e60a0400d8153069d26b617d81710cc2044c42d89ad002e003c07f817f02f201ec4d749c380ba097a4d6c2fb1472162242dcaf712d9044e0b8811308a21154292885a92d7133c20b485b8942226a362c35d06222464213c21515890ea62bb889e822719844b18112853316fc32d41138cc205c41d483b5075e0cf455186790d02044a11ec36b06260624519411385f60a640898427001e0064410885b0d8a242c06b817902a20294136828f0422129424b885510ca08f44be856d027e25ba11ec23d0bbe0ada42dc07b145e0eb414b4299894a2bb457884a50b1e281c32182f11386106c21383bb0e82216c43a887d0f8e21542da86390aca2a3c26084cf08fe242c0f489ad050a0d3c0a880a5053225ac1b58a3d08b2149452c84ed0ada19642df887095e7) (ReplayFast.packedGroup 6 0x3cc1a14c4d82ae05ea625c59b0ca1310e6218c498ffe18844174c4780fe0a5a622c65d05461962621cc3f072a31060b88828987f20d461ec61d105d09e648d834b04f21e9261dc26d051930e60ab834c986f0f4c01d4a67808e0ee41d982a7017e299a61ac8d906c620ba5d8c3571761132e265864e986707b40f58694933326640da4c31939a246251dc1f3147530be178863304360c52616c5d50c0530ae139859d0b961632614c15709752f1e16e8bc6984f114c22b85528b132c7c2c44ba9858e2ea2368c3970da116f622785bc97830d5450541038852040a553c043178118d631a8aa6959b1134566485d8b5a21724b4cc0712d12f7e2b78bde80e30cc40384bcd8b5a2f325e4c56d17912dee31e8b7a84e3167c13849c385b6270a200c57908012ff62bc8bfc8d67011435949e593ca281a5e7c571179d2ca607b8b28966f168459b4c258cfa2c1257bc7ed15ed021e21f808687d301341f443e7809a0f9a138c1fb04e1308e0bf817900fe054c38d4c1d915a003c60e4b2386ae2c8c4724c2183ca08ea60fc27306a130764568019002e1c6a141c079001600e4015827b05060d34063844502d6057a60dc22f12c92fbe1728bee98330dcc19149c383fe270a60bc22f12ab15cc4aa49658ade1552038c96504560b4c038802b04c10f9602683e480e302640388964982b0dec57480a4982708ac1c28322982304842494c0f82a605f20ccc32703320c8a606c7950ef20d5c3be4c0b8c721962604c3890cd1301e024804b064d301616d805d180707fc134440180ca0f3c2004c01845e0c9a093c0d3024d2ffe31683650b8a196a5fec06517f7081c1344bf98c720a625fbc3af056e2f2a5fac37307612fce22b84550ccd2fc6036826897df01ac13441278326049a56dc639099a2b6a5f6c235064d01ce039814a97d7051c014814a87b300b41ec4211801600541084be984c202fc1324be78852162c1a880d302bd2f9607480df0f112f8e1ad8355109d2f8631c8a2497bf081c0fb83c50aa92bd63d58af497bb0d5c5edc2c307310ac615682b103cd2f6610a825e97af16fc2a24bb7899a0d6c06f8a34898b13145db497f866a25fa5c1c3e317052f5619a811902952f4e4f98bd087c30fcc24e83e091ff0d5447f4bd181b60c0a5e5c1cb17952f3e2e58a16979b0b744fa4bcb837602925e4c9ef16fa285a5e3c5a7040226bc14b8ae1806610fc1ea40ab815602b42f94903838e240a154c37f07660ec45d782a8820712d457081030ccd289e2b58a26978b086c2a446d785e21b5a4c0c11913012a9617883008da30d7c1b086a90da22a9425f84cb17520b2a552c6a90da21934327863d154a0b2a5e1c2c7154b164c5524bc18432085c4874bbf886a0f525dec3630c62256a5dac2f1176a0e625ddc6310aaa08544ad4bb9897e2ede31e864c976b0c44122830097670b040d8839e97630c1c18080e313e52ebe0c78324975b07a41834bab86ca0d9c4a0463b8b2218ea5d4c2bf154a250431dc63b0c952e9e183896b06052e96014803504c92e8e14c86130a852e861ee8548973f0c8c1ae865e973b04142454b9b87ba150a5ccc45b0ace17c2081c3810bc103f607e800b02052e5e0fd820d11e52e561b081a50735001e18a8311000e061c35e81109727052c0a481c502012e4648d86f50f8d2e3e3188b8e85ab0ba416a4b8f85e20d8c1894b8d88ce101a5c5c6150cb525ee199837b06460c9411b897a97130cbc1934b8784f2079a5c2c2f705f21a42553c10b062d11961718465154d2e0e27f848897030d8c318865c8c5f18bc277865896ff0b841dc4b7d856608e25bdc4c10c992de63cf80fb0f492776312862913fe281c3b888ad111e231c23389ef07c608d42a7840513ba0ff42e5802d07860f2c00b4b6191322d825bbc88707c622f25bac2df1225173e2e7860696e70ecc1dc82df13350c26184829696e30a742e348db9116230c4f788da96df17343334b6d849208541914b6b85c2044a5b4c4c7148d2d9e15d836507312d9611a855096c7165420b871696c31d6c433894096bf0b045aec1ad073d2d6e0ef861a96b312b44414b578b76196a378c6f109a92d561bf832496a71ec407980fb0fcd2d4626785930c9104b6096824a93d727ac39b4b4f8fd61cbc3f28940969b2274435875f12812d2e1bf89b096930d741cd4b478c42206258cc32b07722c641d94b45835a1a5a5a1c07f00752d0631088d6967f093c0ee824c8447088c1264b3d810a111259dc1e9049d2ce64548019001e005c3e34861912621822d4c5a9166f16ac2d985af914a006400780170035168e2d185ab0b5d168e3fc85a30fe92cd616181af073d2cce31587fe96630b0c3f14b2f86d60da43554b2d85e60bd40f6869516212cae124802104992ca607980fb0f0116f634886950d5616f43774b27853a196a2d7c5af11a92c961ae82989647187446c4b218306061432e4b1f889e113432c4b1b8f9a2c6a58ec20906152c6e0078019002e1c4258cc37d05ad2c5e1ae83ae962b16fc316865890c3003c4304b1387720ecc1be8a1295ff210457f4af5801e2bd2588c36506ce1a5a580c80b16012c3e2c385e0961b209c00c800f002e1e92585c2b104752c2622c8528853318b414c4b0781760a42582c5ab0ca12c0e2c786508b531fb43fc85a915ef003c57b4b018032)) (q (ReplayFast.packedGroup 6 0xae46324a5983621a7251ec45312322284513889e9447086c1874875914a21d41d4c3a90f9926960ff8c46920f07f4511487590820adc452845108ae21d451e889a90eb210415b88a508a2115c43a89a5115121d62868b6114b222944208875104e108448380a10936225c5bc880b06722fcc0828117061e0d741d781c715a12fce229845509252de642087510842108c20c82f1112629c43f68af5038e044a5b0c875104e085410d88a108a6115c2ab4875908221d438bc7170f0d2a9e4058a3f8c42227a4d2c67d13491c5e2298455093e1c5a43ac2b7114a114422b8875147b1a044d249e5866626de08e899690eb114c22a8874934b241c30342b18c4a0ac2483c2e10fd921d64988a3c90bb115422b863912c622b238bc489112d177e06583148b030d7433745118ca60e4a19bc963104d0ade3f688a50b4e227a083c2f9020e0c52158cbf3115906660cc8c1301490a2e137828b028231a419b8c4f0faa05042de8c508283004c137828b056205044db851118f60ada288cadf0b5a0a4a15bc28b04de05044908287066e313c15b88d4885f067c1ce42b791b218e414c88d282830ac420f8013066e09bc1458c4f085e21e45678293051a110c2d681e903f2177c0a0896d0396318a0a0c26f0516004c43c828d03f2078415882930872110c006801517ee0adc43a8bcb018e05fc0a080fe885f0ac4009833704de0a2c627842f0dea1444491858103e6269414a81510e2d1606145833704de313c21787d48a2328fc3ea442f885e144437a442f885e0ac4143833704de0a2c6278293051a16b40f481f9109a314c40b4511885e0ac419b826f0516313c28882950b5a2352288c2b906ba0a1c19b826f0516313c0fc8c59109110be121826f051610bc0fc828d03ce0a9411f442f866e09bc1458c4f050e2124483881285630a1c009833704de0a2c62786f506a20d740a882b1052a0a4c0fc887915be10bc46a8c5f109110be137833706a2054414589a518cd0ac6628826f05160cdc00c859d189e235419b828b04de0d440a889a5189e0ac43ea431981ee0c2a158c5bd072a0cdc00c828b04de0d440a889a50dea0a1c3218c4f18c216745bc83950b1e09bc1a8815106ba190c0fc828d03ce217415880c1018a029c11f892106321a14185816f0586003400a89e5073a17cc2f7842f0a5213b451988d8885f16045078639151e19742e18b21085e14442588b60941f22ec18bc4a111a10c3e18b8611061d217614681e7054a0bba2decaa70c4614546348287001a0cdc137828b189e0054409882f03f20a3414a81e710ba0a9417780a711aa09bc0fc81e7042a0a542c7828d057222cc3af886b03b60d2c1ae8a0f0c22185417c8af3062e0e74595864916a217bc0c084c10b79283e137834b06ba07e40f38215141d2a9e28a8287066e09bc1458c4f18aa07a4424835718f62a9a62ac26f066e0a2c62782870c463144629c357154a20ba628c51518ed2cde0b88842954f0a3415c839894870d5c5b44623866e09bc11a81e703f20a2c1438643189e188a28ac51506e61bd228ac51504de0a2c0098337189e0a1c43c828d03f2290c0f483951026004c4858c528a2b09bc1458013066e313c1438879154e290c06b817f097a1452553cacf18b9290e0098bcb06ea1bd2483cc7b17b91c5e220817a8c1f185c30783108c83290c32e4287850e0cdc137828b189e235c46a8b3718aa07e414a428780260cdc137828b189e0a1c567892106960d741c68901134a029c46b87d5113a21ac42488b3105e3144161862b052a07a40fc881310da256c1ce8aa712150a1e19b826f0516313c6398c750bce004c19b826f0516313c15c8c7103d207e40f9828718f2159440988d7113a21ac46c862506960d7449182a705de0314320801909c605fc32880d70d120c1448389cc8c8316042c685b70cb617bc2f886410862105c38b859698fb1a4437c845e98f70d7437a4aa781d603740c08aa698f30cdc137828b189e31c40f987d498e30cdc137828b189e31c414a4c77866e09bc1458c4f109131d6009833704de0a2c627887918e70a4c638cc5111ad31be1ab8c6d8c562ed2635c35710390a2e14586f498d308a451d4c67989e1f52632c35d073126960098a3f05b62692631c17f01ae20bc485881298c30d7440988d717ba212262fcbdd1025317631c88d898b70d5c4e943f987f215441f44c4f83f6313c14a4c59856a204a62ac26f06960d440ca828b00260cdc56f8c551075315e3e982c31199313e2cf8c4e856b0d5c1cc428b84de004c19b808500f600644b6890106a206544e0839305620ad4145858c98ab09bc00981f3158a0d441588195014931462d985a1003120ee14985ad1075313e2d880189887205c14c881496f31f54469855d11a92996306864a93530d541cf839b060e0c041608b11106f039c4f9433782ae26a2184c375069d09e639c882704f2072c4b68279104e1ce40dd82d717961f84136834f02ae05a4627829284f3310c1ca8739104e1f841708c25106a201441b863918a229941d7882d18aa1ffc19b882913c2163c5bc830902fe021403f8278861305b41844b7982f20d3c1378b7898ab1ce4629c113105131463f082e118861ce4413896d00f605ec47c8157189f16b42ce8b0c84f3055c13c8b0c96f3058462787a516f203d41a14c4f81de) (ReplayFast.packedGroup 6 0x184445d8a710f761ff40e7811305be16224cdc97311ee266c518862b0cf225944d8837f105d28c647b89731336284e31288d89337266c33c862b0c5218745094a2186f226c2509c835169623124e0c00f002e0064394499b8c4a262630e88e492f7005c00780190fcd25ce253896a92db15a4444496b895622c213cc279106524a6007872091ef12b4253888311ee24a4253862712d22e0c45a49698c5222ba4b2c629117d25861f288c1144e230a487c90f1169252644f88b29253184425588b1108e039449188cf06ae0c0a491c61d1191244630e8848921f22bc45b83e3144d240e00c870c920315a42b2888a91ef189442888bb0c4a03943088b2306050aa61548972915b187444648a18ba2154244fc61d1171226e161839e8333163c532409b81360662145c09b0515050604d81408b7b026c2de46238136188a28ac09b0a29225e04d8a669127026c4b0483b813620ea43cc09b189d0a1e04d828690bb026c60a485981362f2a420c09b16e5209e04d897a85ab026c16a480b81362c62402c09b1625003e04d800e802f026c00b47ed813629823e6c09b14251eae04d88788033026c00c478781362a321bdc09b06f51d4604d8922871f026c1c7474d8136240238bc09b13351bde04d88048dbb026c54f45d98136176236dc09b15bd1b1604d89688d1f026c51842d781360b5a344c09b1251168e04d89888b13026c4e04581813625b2052c09b014913ce04d88f6899723741ab884a897f31ac41a44579292123222ac085051a110c01a817e88a7263c3f144518b6208341e8853c888f2f8c3dc83570f4110ae51088e480df02f403744278b461fec2d388e088431a2432843ff8c3a22ca19bc2c716b90ac605685f0836306c4163839e824b04941a640a3838e29ba04dc787013622b419b80a31081026e15883371082190c2f3845108aa194c04d86830e2e075451f880b112605c429243a985b2044a04dcaa711260ea431283371082026c15883ff0c2e0bc441383730646085411788a10ab62f5a1ffc89314e21eac38b83371082026c3f682d912050ea619b884101360cf41ff4337913e0ea41ab8336875318841d4409b81361f321d4c80b075222b4213836306ce0d9441388ad0856228462d88ad0562164c2c884210c720ac442c874d088e2c541cf864d09622f0a210c8ad072a21643a68447033e108444d81b1128212fc523442790160ea445686390562026c3e68299114210ac413863112b60854213889e8857026c3e68453045e259444f44278ade309a210c8ad0c860ac42f3845108aa1a144ca852887530ac422b845512c6209c1d482bf058e1084552890d0b02008c42c874d088e0e6c436895b01960604211c1dd121d108622b845512c618ac41344198b26132a1d4c58107310bbe2c9864e81372a9c04d882705e218ac22984570d8a0bba1b6c1eb1211026e04d8787056228fc405885d0c86179c228845508ae2104161835711262ae444d8399073e19341ae819f097a19bc34285288137026c10943378c42202a177c09b069902862c984d30c9d026e04d80a1154d028e22a845706f219ba050c0a10842057c064841908462bd4158878710b21d34223845508ae0d6c31d84c5014622b44b1882705e20c0461988710b261bba051c787148e1344449409b866e114c22b8a3f1016028c413809b06ba2aa4213895a813728fc40580a3104e1e1c15881530e2e090c177884101360cfc1618357073e22b4486819f1222035c0a342ef8fda28fc40581530e2e0bbc37a842a85df071c1ca878700fe03d40bf81711125028e51f880b02a6115422b8963115a026c1b9836c81371e1c15882430bce1d4405180a1013621041778c5b0b1e227c3f686db07510db622b845512c622b43c3885d061a0cdc15881530e2e190c2b285e710b21d342238395038e0ccc1d983af0d060ae42868325023a225c4b588a10b7e0a6458a85890be2062c27985930b22105c34786dd0dee0db4045829f1742117a4b5c2b10aca0c8c10a8235049a10ac02780f50299244622a845712c6209c563866f06ba2b2a19bc45508ae18943158337115922a60ea83b2914b0ccc0e383ae906f20dc183468781ba0c0a2cac07f01ea05fa15bcc330ddd08e60f28238856b25ac4f342b18b2a115c22882b7114a0ac43008605056a1a0433a88a9115a210415c868706ae2a9a343c45108aa291c1cf84bd033e149215ac7ed114a0ac415b845108ae1814300859511520ae417088410d0e2a9c15a858188aa115c2c04881822a0c9a43ac4e10ca121561aa891085630ac43c3c59511511b6e10681fb08550ea614783a9052d165630e889e875301fc42a42b190ea28fc4058357114a1b6c5b082b10b2a0ea418380eb11250ea60f683a88b2b0d5c56888ad18b610cc452850d10b21d343c3830313e61c5444084150b292206382863910b2111c4404787897a1084211845108aa106444980e901ca2bd43c381c90a49220637785831102196c32c836709ed2d8643a8a3f1016226c36d84c7112528f64f983008db70d5c36d8357114a115422b8a350c9a291c4e2885d115a0c044138581004621643a6895b10da28f40ee80cb0d192b2e229845508ae122c0828acb061d0ac631282b10cea22b2440c5590b0a160c44f85750ad622045cd88a095a30adc452845108aa115c33a86070cda)))) (q (q (q (ReplayFast.packedGroup 6 0x263c3ef487b8f7e0d5c3ed476f96d21f3a2e3cc450b8e1962330cc070b11184607780f50f8d183607780f50e5113ae07780f50e6110d608a89ba87eb0f4401d4077838a01da154c199137e029203bc05b00ee05fc01d84e307a5066611b838506510556090845701a9017e02f862702aa232c4ff88f70f22299c3158b991061055602f8a670c4e18ac41888f70f222794313805f11a6017c313860d116a187446e84cb1571017e31581550ede2a1c47b877b00be1f0421a83f482ab066411781550552047419a8326855323dc0cc822f02aa25543c184a50f1106660cc805f0ede18a447b877517321f420ccc62b0c2220bc315876f0c2223dc3bd805f0f82066439c856f09d6311c1bc8a6f0fc106663158611055212fc0cc46118ede19841178a610cc20554454811d0c2221ea454c2a911ee264c15488f712ca1e52330c1550552017c47b87750fb61f4c33089e50f85198602f835717961f3a0aac76f071223dc31481550f150aa6154862b187910d61f1806d0ae60eb45768405086a2c3428284888c230e243b742a98ede0e2430882a9023a017c43d85158c3a1f52154c6110ede0e240aac62900be1f4411783350ede21ec37f81150e522d644e187f080bf1454154805f0ede05541ca862b11ee2a1c3bd883503aa3104330451580be1dbc1bf88f70c52055433c8515066622a228ac67906fe26c43c54155855218ac4b089b7105a20d40aa805f072a1dbc315835b0f3e1f841bc8515038e246c3d280f500fe31040bf49b792c2017c3b7837f136e047457149b78c520aa446288bd136e183455c88ae936f2584314805f05521dbc1bf833315ba26dc462835b0f5e1fc40e3878692c323dc3b7805f0c561dec154879512c225963c6860d15721e224b0c37f072a0d6c3b98777042626d4556815110b21f34089878885531dbc02f862b0c2230f41bf833315ba0aa2308c8f70a6f18743c743f7801e00646134199905a20d40aacbcb1051017e3b7862b0c52017c4b28155108a2e6440e41558c561dbc02f853712ca05540cc8b8307eb208c252882883331dbc5cc81558c52231445f86290c1a18444578a710f5e0d5c43188950eae1dbc3138b6103d207b40f587f102aa258418180dd0d2a2dc20aaca870c520fdc0aa84d909be27020aaca8707ee15b40e48629033214f41e583cf138213ec29283f50aaa08d425d81550e510fde2b685d715da167c5b2853d079e0fdc1e2811501de269a29bc96500be1dbc3158671142613fc33385d70bba2de4024811d0d1214dc26b84dd1619284e31489698c3a22fa4b2ca13109218ac4b48c5312ca20b425f8c5c92cb314c4b489651426017c3b7811d18aa23245e588d698ab0d5c62a4c5392d22594509805f0c56314c4174c6186960d3413681510149314e630811d0ede184418180e918a61eca630cc6106aa1eca630c11d0ede314e32187f507120a1c556891b18a61c7262fc0f5147d316625e868e92cb2594509c9690c56284c4168c590c3a31765e5883498b3187425f4a1392d2284c02f89d91455315622384530eda0e245c88c538b122ba607a805b147f07140a24a138c5222f44ee861d179623124eec9dd108925a602f862b12d220a445889d9140f12a444149dd86ae121e30e88c480bf23dc3c788f704860bec1a2877d13ba121c47b862b0ef618a43c58a0700be12943c1405f8246048402483e30ada27bc51f8237046a1014052805f0f01281e47b876f0c56268c3bd49dd91ee1e22243c8f70c561dec314878b0ede1e344ee87930ba2289c24389a293bb23dc315877b0c521e2c3b782c30aca2f043b9838913462ab41918ae90242085411b823504920934052878103d2013c03b877715020d340ab800f0b620f444fa803b018a05bc222442b8c3a10aa3b7c76f0c4a23dc3cb8629118e2794503476f8ede284a3eec6ed0b111dbe312876f11c615ac3ee88d113ba314625288ba8fbb18743128c5111751dbe509876f06ba189447b87970c52231c503811d18a62bf43ee4c538c4a214430e842b17b51dbe31288f70f2e18a44638a07023a21ec3b787dc98a318942158bcb11c921ee19a822f06411dbe31288d90c4a2144455887b0ede1834308861d085623945b088bb060603746198b70989f10ec2724c4783a206fc0524b4381ea2d0a5b8c64d09822dc2613c0170f0130561af82bf073130060e280a497ef003c00b80190e392fce54d8c289797183455c4b59866a2d625ccc11d16f313fc24646ed85c607143764b738c0203143014b718c1a18ec5a886ee96c30d5c308830096bb08d42aa4b59980e0e3c2ec4987844e261a5a5c20700ee00ea591c06901492c660e2814c96270b0c5cc4afd866a300256fc06117d605243a8803504bd2b462c18b70959703bc3aa499393261df2563c5b309c61082339c4a716b10aa633982a8954f210c1ab88b8953f136c2718b0c951b041457e4a7f924e0292533c6270c522302530c37f06620c8a243c48712c5288651088d494630e241944a218ac622224cdc22b014925ce1e2848891ef23dc5188379133623dc4b98a311442039453086290cf226c43358a870f5e140c0e783b5155a1f343f84a2194ce0dfc5108a8694cf18a433c89b1115d288633c8a2094cb037c53f4a618c2229fa518c973133628c447b4a3f93de11a411b80a4946318945038771072a) (ReplayFast.packedGroup 6 0xefc27881110d721af45c281998d5e0b0459540318062066445d42458c4223620ccc031062d05261e7820d168502f65858846806300c419a80bd008e019c0a4822f0135052601880bd00da0f9c50282450c42232403688ec817b09140188335029202f40cc8573127225fc0fa82030789066619a8149135223240cc88ec817b27dc0188335048a052460380bd07d20aa44ae88c9117e27fc277833511aa239c2df8b9f042a26c62a286131629257615483350af626c44ae820304d102f619a811d191228144ba80bc93ff125445a49f787ce2814474414981e204540a449b1866a0b5417481190d8a2f52122c9b11022211c01888e913ee09143d849f786aa0cd445888e914560474036814b033e31ea4d8c6231362213c40089f717c21e824fbc031048a27da4d8c62311d200c412289b113fd27de24d8844935308bc2b78bdf12fd188e30e845689930f6c4fb4457894222ca201c0ef0e39091619a8c8901de091218dc3dd11050aa603683350af2261c2028403079e25c408a814b01861b12122c335023a3224502897501ea0f1211ec46b080900c60188847047a22c430f88cf048a2e0c3d84245865e03dc3f9830b041207e43f3811518a908f601888471022091446788b106ae08f43d887f30516320462c42458062204442387d30eba1d6c4338899158e1ec44df87f3136a0a2c2c48c81150e32420ccc32f023a32242478bed027b03c405ec0f9078900c658581e30062091405e832f01e203dc07c861f033204f447441998f6a22d426488dc827b04742478bed078902f6018813d033202f407a80ef055220343a0828b19150aa615484eb05161fba154c0ef148631cc14387fa827b190c01884a1101a04f43d684eb050e1fba018c03103c712843e7403180620cbc644849b02ab188445f403182aa00c20ccca0b06aa26a20aac961027b1284448875310be2b1a018c49b0062255405ecc750f5900c601881e3101d00c6122813d0c8600c44df8c89180e02f408a87f1191216246468b18827b04f463b88ae827b04740aa8bd303320aa409e8a43148e12f43f78623145e1cc44a5807f037205fa09ec1990eda1fec311813c8553066445483570c461db409ec7c700fe2ba4052807782a23172018c1e311821fc432186230552012408a813d063616243948a130c3a00c403b42a9936a188c4df84570e52004424881c50551115e00580090552323462f41e3937e04740f1848f0332013405281c5028a02dc22b8176848b09144238c930fa6325c408832f01ee1ec445884970eb6226429f88bd023a2e4c19288cf06ba18e41ac8bff1545325e3ad8867113214fc56387b1190205043f94c938fa6324c64acc831021324e3ae875b10ce226429f8ac70f621fcc0a08c59119e2a1c2c489b5137e32460e28491029a016c3f34c598eba0d5c62c8a46950f1d742c489b5137e0714517849109b6138c3f3897b00b6317c18d8a8094cf299c5434c8f908a125c4214245848a2c2e2508842848b323c12288e90a7e04742478c07064e0c9458583e704620e1c0528b230296071425088b9136e1eb2647c53f048a23a45c9c11d091e301c5858327064a0f9c00a800d04620e1c0528b230c3e2e4a62ac149028e011c0dc80bc988b126c62a40bd8292051c62280bd014932362c4828700b61ca2644c11d0292051c05e86c4848b1284122884297c3111c5f04bd3823a078a505c9b710310916197824512c31284406424589421f3c2508bd30a7e322406b8961048a1eb24b0c53f19122582122c1ab07360c1c2b083030c2a185c17a8b1f14160b041228547008a0efc6198b10991313ac0a087ee97a7322408e88e8935306ac1cd839f05822f8445388770ed626a458881ed17a62a1a644cc89094223a429f87ef136a08ec1ae8387091e0f9c5918145033e25841cd4c89894214fc64641e39912123c11d804d03c532364df87ef028226d44a581c5028a124402d8730991720644548b68947f18743fa420f85821a5a0f1c387070a02945918a3e80630d340ab834b03c61ca4018817f09c6003c540861d041d32261f38a04990f07742a34c8583e6097c16682db0149320e31088c8990303d407787e698ff018407a8c79028606e40524c7b87360d744fe4c7980ce07140a14c77901e290c4624c758f3a290c3dc4c0183723002639c61101ea290c3a044c986b21324523499b95ba266c1904c7181ee1a3a287c50f073531ae2d386db052d2c2e1938b0b0649319e1a5832318430aac6104c65945e0292631c39907360b044cc476f90f61dbc3ed4c5d837205da563c35514ce2a1c5b38ac6984f02a44cc423b984e08ea62ac4a1115d314e139858c988b0e141908c4185560d2a591c04716451246008815309220292613c32903ca0d2a5e8c7df06aa1e6a11dc32906960aac11d4bcb8c4221225ccc0f101f21d525c1c359047928ee19a822f0fbe28ec1938c07013604544e1874096f303d43a04a01866a08bc036857304ce0ae4500839896e324444274b618c3a213a563caad073e0e6c1608b10955b06840d48696950f30cc41b4a6785ea2f42530c923119d284e1a681571502284c4e085e7158d284e14588c30dda162400880090e5127fe40c879d136f13341ac8a46936312843d68adb117120de41b830092cb1874409496186aa1eb24aac61d0f6523de03f87309153)) (q (ReplayFast.packedGroup 6 0xd9c1ab86b90c72192c5e184c1148d1ae64cc877506ba0d5c31c87bd073e24ac523819f0f3212f41458a8118722c6c04286b902fd266625382c306ce0d941b183570c72143c286856513a62c7c2c88593073e24ac52383f90982093402180b1133217c405385bf04461b343798743103e1e8c2c487e493f72cb426f89fa85370a6c613cb4110310a6e14d8b09973a205a4ffc28b191516f662a865c8537129c14d89ff0f7d0a6e31c8c9b0ca60e54342850f05860a6c2b2892b184e196c32e839d0b6e13b40cf8b090b1e18843bc88150fbe1e742de8b7918ea136426f8c531601309e31c892b06ba18843bc88150fbe1e742de8a8103922de461c86eb993a31d21fcc03f184d0a6e1618639193624ac37588130c7224ac1618af3163e194c1ca86850a1e143414d865b0cba0e742db85c309da067c590875f11a626644e8824d042a155c2a8857f07c60fe42954b09951e17cc25e8b088537194c3c78c3506ba0cbc0f281e905351bae3758a47105e12f4409878f0f661fd41978c709937129c64d8b471936194c1ca8685193e188440b4c9f993e18843df4c9f8b7e18e4287855d05860a6458a892b0be20d7427684590c421de43ef879d1502072461c8529193b137c5804c9b894e326c3ea875f10d622740c4882e9937235c46a878f10260cbc31c853f164a319a638cc0718e132662d8859f1601325e07a871c948710f452183128d57068c3554141828218440e4814d00c231cc3e34903802e003c481403987ae06f400480390db627d215ac39b16ce0ad45a24c93868e05da648c73506b21e7414581c916f231d426c84df18ba2c043a0827300fe20ec0bb81510db532360c28998968b068c5a24223967e088a645c17902fe054c03f801a98f717a41cc4c77869e09b4279817a98eb0a2c0bf817900fe054c3a04c7382a631740bc4c6580ae0932596cc3916710ad615a8a1a804f009c4f949e796be286c59689e698bf01ec2d14c5d89b2137c54f4c598302083a62acb67073606146314c4f901e22544318757158e1ebc145860c823f047c0a780d4989b0fa44a64c318c721f840fe831912561e7a60bc14b04561a22330ca2f0cc12de60778b7895d318e432d41478d12051c0a68119164504f608e8c89140a25d409e494d8af6253256ec7b315d21fd2495c35912550c961df83c10a85080e19281fd03ea080c38743258f7a08240fc871083cb2f8456e830b01ee03e41928323069a0d2c08c81e5084a057a5f0c11506492f4e057829d11f91aae0d686aa9797187c5a0450f8ca60e542874bb5841a31aa5d1c5a70c152e7e60b8782973b188446a4b6d86160a2c5944b278c421e3a507c577102526de59388fc935b0abc2f2496b8c3e1de237ec29f0a891a9635286fc92471624171891291ff1684139828e8d0f136c626450f8062143c4b587888a1f00c455b442385ea1a1a210c49102fe01fc3c0439789562adc3c4429b86ba0e5c5b6420f804621b4065820e806300c4507420f87320e6c4ad80af0536108a0ccc39f14ce083a018c50f0842211c018882d033222c4467875b113204ac5c187b111fe204419d80f717161fca47fc36305e20d5c43689b7177910f62df8ba28843143c491850f084200c441682f11162211c21e88ff0f6110f6287803103321fcc0368191051632043f381ff00fe26b401d83cd12f6055c26d817c884300c4287882d05e222c442383630eb622640cc812b10da2ef44db83550f621fcc0c8828b19021f9c03081ff0c3a01fc01d83d3087a138c5e68420936f0e641cd8303053602bc0c0894581d22662287c199006225142508829108622e44db87ad0a1e0d5c4068b7d0fdd2e4e19d80f7061607f43f84b8b83fa0c2a5bec33b15d307f418c4a13861625fe07b897e928b066450984a11086126c3218945115e0d8c321880d171e215408287ad07261fbc143873109d6002403081ff00fe2ba40a2819f03720e7405282b918752d0e321828703221d0258ec44f089a197a160c2cd187506661608847006220b40cc88c90fa6233c47686211021248e30f881083330b04491418986c615840cc81888c8319044364b1986962c641a8450f8c720d8c523850f170126c61e7853c88f316fc4d8447588ea11e40884b19832a057a565c0f916392ac608d848a91db0d8c476419181de054c48d835104e609b40c8817702f2021426d8016953f054c60f8016950f1ce41a5834d04e609b40a88a9f18c9296610d85610a922494521c3db17390b061608b0a94572e2c188499183f22642509c0311417128441449ff8c421f52160c2c109421dbe31088b28c472cac02c44f184121c72160c8e90c461dbc31184f1058222cc4098a4311ad0b06095848305820d8c25084a9101a22d444183e30ada2eea0a4c063029113c6018882909e220d45218c4889e3187c01884f0872703bc1c949f7979620020d2c1a514b126ee3ce897f8c421eca4aec04100860c3a49cc15102f123b61ab8bb48d7303d407787108b8b03d45654393822e26ea0c8c191072513c63ff8829148630fa0f0c5550a9e07845be40b1816226620ccc21b0ac230c4511860f156106261b1821b123230c451188f105ee0be40c485c502221ae435e81990d2113be03f817f02ee00ec25b8c4e862f188446942c18ac20d8c10d8919144623c4307854705f22734020844f0b8a) (ReplayFast.packedGroup 6 0x26d43c081cd092113c61458c7309e11bae375863911ad1bae49588d68c83054c1a380ff006a2b1215ac4a7004d064648d8720828318940a040278c4a179c0a0898f0a1e138432081c9128a194c15a80270dd625ac1ca89650986041450e8a3f03220a2c30e89a70e3928763de81910516165438849658392187c4b249a780c203d44d34a018c3e204a4c7c5e702821bac4aa496b85861bac013850f0bce0ad40a08653072a0e740cf8537147e25542708191051618742ca871c92cb1e743ef84e1168603d463a495b83022c8430a8312928b179c0a080271879170e0748355121908662e1821914551bae375835501d2009c2f38141121a30f2375c5e70dd5009e2f3802691cf0e6c1cc80af191919062f385370281083e17f820e8507107414146338c662962210c28b08410eb62b983ac83330d540cc462d80be1902141c097050502c622480b088f318b423c443d8c5a10f2460c00915bd026e603809a90db0a2c61141e5865e07923bdc33b15b91d8e0048bb48e8b002463f47078026321202ec05d1695186602f8a1c8a2b0cbc5f044c380be21b2205c05f12b50e5e07b8b78863314341cb42ab86720c6211cc2ab04710a1e30a8302804f009c0a0850f0a6e102c321895509c20a1c30e84c30b1228bc0778c9689870044460440b947e050215fcb7918e9009e0a08027057e0d54205896b0c3e156c51d88148817159430f87be857f009c15a81410c3214dc1cc82b90c3a0cd42ac88e714522882013c1410a2a050415a840b09860cd40b08b1d07320e6c15c819f0cc20bec0748745060e0c0c0f486150532196c2db85eb0ef626d401387070ec60e1c11780a500ce097a013c0e906060bcc183839b03420e6415f82c70486024c34e8aad0d961ba40f780210c3a21ac469802714020f84444477b8fee08bc49f87f489870504261851586aa1982261c14107320b0c28a440b8816130c1aa896a89871e14391830d0a1e14341cc839b058e0afc0d08697098625aa205c7850efe1c8c563896a856b05041ae8363056a102c3cf891b0ef61f8437a8a8701ea1e92383c72313fa1c1a205c2b50282102c29b48c180121c72205c50f06ba102c27084dd09ae1e6c5408af488170d744aa891b147e1bd430e840b0e3918662b285148817002407a868e85eb0bd418142b582820ad4329861d18690ad637582b506aa0d7420589fd0e0e0a6c30c4707892e1d5a30cc35d056a0cd4506835501d20c0c30a8b1f05e6090c1b2836316221b3c11086190ab6125c460461981d20c0c30b849717ae2302205c0e906aa05041818615163e00fc14d840a807f00fc021872b0586104e2b2824c88170d9c1b28515158e102c20884130c3a2d3215ac35505361c8c3bf8785158e1dd41aa836706ca0d8c287850d1622130c2ad82b489871c8c3c286af0e0e1b3c3ba877f01d20c0c013861905e6125c240822109860ad427b8478886317bc2f8843108bd1bae0a086618c3e2592091c0490246029214dc2c7030b06a41cf4027906e009c1814141894e04f637588e10536143c1ca8795027a20640c2898f088e0a1c0a08835133218440e483930f8e01845c781050289050614386110eda0cd40a088dd045e198404d8c5d13861f1a0a0c53f0281061654c88a710ee1dac0c28835171e0e6c4868c59154906163b588a71532061446e8795066a08bc1cd8a01033e25141f28c1b11ad251608e8a0917da2fac3e341858a1e14342df865b0cbe0e641cd8615030a0b1c15f8945060504f614d86eb11c22a643ca813d106a2a8c2df855b087a196c32f861509da0c4c2428a43118904f614d86eb0f2a0cec09e8998954723743fd81fd067631a418580f901e21f1a54cc79506ba0d8c4f3c83513fa266624b88c48dd7129c3758999102e0d5c45187670536090c27a86eb0f260a6c4f389ff892e230a4f3c35d06c627f441949998dd62e7227ac6390cb6143c28684f507320a7455144f58c7228cc32d8399073613d45e946eb8dd60d5c4cc89e693f70b340524999894e0d8c1ae86eb06ae18e414d8999104a207c39b873912562d4431d8a470f3e1f842608bab014e31824ccc35706ce0d744cc8a47098218ec31c8b510a1e14342df855b064a2c7c58a86f30e06125c27b49398c421fd2375c4a705361bac4fd893893cf18e44f3865a93f7143c5c186390cb616dc4fd879d0fbe07241458b7918ea12f426c84df0c922c042c78c5293f72e0c19d862115b9279e63d864a92732c9c3bc442192721082375c29b06ba0d8c5c1850f13ce080e12189fb066a080c3ce87df039230e454c8a8116f21baa101c1e517c2080a4fdc7790ee61ddc19681fd16d9279e3bd87ff067630c24ccc497056a0cd44fe8323045e230215ac4a50f222e7c575429b85360ad447084a70ed6229c3ed8877158e1ee4287899917b6263c14382c3073a067c17d83950f2a184424b84a5118a22341c987c700c605340a2811d067d26663b588a710ee2b1c25386b986ba1ee43ca81c90ff60a1c540861113f50ad614d83570d721f643b388a310e6279c15a899893cf0a6c35c887311461d9c3ec835713ce266614d86b9114621cc3ec8767158e1edc287879303921e4c3db8357148e1fe425e828b13fe03d4077801a8d731ae45ee872b0f8a1f2c1ab8639148e2d44260839907362c845d446b9894e26643e587c50e56))) (q (q (ReplayFast.packedGroup 6 0x25360e98c47006104be1cd812f09852516066861a9287169430544f383fe13ca491cbe913f60982196c1f704c103ee1968b8a81e703ec079871a89e7029427982db148505f60be80b902f10b5616a82dd00220024009870e922f25a4462415582aa203a330c661184d241633a846709fe14aa476c697143a23f2467cb7b0c2614bc3268a870c950c8e1c4832290df162c15785e08e7f1ee426f88ce8dd713d447046b996f624222d6c497101d165625c894289e3188438e443f8b6e258a213c96313ae250a177c4cf05dd0f463108b4c86a71e74165cc750fbd0afe30e88d4844b08940f3426782fa317c0bc414786b21baa09ec87b115215dc2d3820105ba0a5c570869a80c700e430e803904ce018c45388770ed61f6c3108819158e018c3fd82b50072109c3b682670fb61dac4538625027a0624201850d0f72051c1658c55106a27342788819122e248a0a3c6b90805018e5c1814706a6018c0c4840306ba125c25287e90f4e2214540828b07260afc54d89650e190afe3f487a7110a0a2c0e483930b2a1c320a3c2670c4a04f40c480390806143439687990f7a07245238147097a0d741458a8118722c6c4d3843f07a20f0c077817e80c7100c312813d00c60afa1a9c6390b5a0d4c52344c185161f821a9c4cf098218e431282b5080614342de873f0cb62a644e942bf8c4a291c25e8a33073613b40cf89aa80c72e0c0318995031200e42018621057d018e5c182fb06c60d740c484030072189409e8267092e0d4c03189d3148e1304267886e91cf0a2c390486f86c60d7431c82b511ce21bc3f0879f05160e4c3d2486f8c4a2c7c08e89cf065208544768b63077e0f0443785610a8d23b62c18a410cb1239e3f887af189e07241458c730e510d4e1a987c08b5b189458f43538fa227642d642678c4a04f40c4803908060d4c3fd826708431294446426785ba01b4133817312a220d440c821517790d4e1a98420828f18e415a8b83028d108631c8b8304860ad4201850d028d099e19a857700c601b44a6898f130e013416a897104ce045460b435388060624312813d06c610841ae80390aee194c47387390fc2169c10082dd0d360d4c5c1879f179a0a5c03f83d486a70b742d3857708ce01b4302894d12a20acc2a68689048217941f48709002a0a2c214890506a626ac280815e91cf0d744fe896b092e1294442442186ba279a0c4c039031218741ebc3950c4230320c4c189070b187401c41898f0a1c8c201850d0f2a2b742108add0ee60ad43c9803908060d743bb87250516251426f89a7010a0f4456f841a828f18940a34173867615ec4c1403991660f5c20182b5007220bc46a88e70f6606243ea8173070a235a0b9c78f02e60d5c3bd88128313239c3d982b511aa100c0c483858cf60e120c4c6250ebe227401c882f10d6062446984030f1e239c3d981c9056a235446b88ed102603dc3fa828b185631cc38e807f02fe136426f8bf691cf00e44178b8311ae187c2e1881290eb20541f1880e82e7143431c862512ba2c74519865b02e60e62375c355103113d630f88168597257458e862516ce0e6c4ad8c6280730ad4201803911aa19ec27a8625080600e415a83d7059622743af86eb102603a41aa830307320e6c30a81a9034226da375c61f00710b2e15a88d50cf60b2c27ac7b3070b138458287f485972274435875f158e2802101c0e9130900e61eb84030a1a1bac3af889d11ae13d401c4173853a239a0a3c65b07320e6c14e80af16420b2c0b981b480731bac01c8625027a0f5c201850d10ea206440487330e6a1e7421088a915a23244145820309be317419a83970e820e140a3806103fe01fc61b487589e200e61eb84030a1a1c8c3c2879515ba00e427ac357084318e431282b50b7a13d201cc77915ba1dcc3ca86390c4a04f4201877705162ca401c8385070e0f3436d84f3014a108403d84bd02ee2aec47c43cd802200243c040398ee61ddc1458b29128a021426f89a7181e00e41e68a97083516a63f789bf136a1bd44a584eb145d0f5e4598653186a100c1ae83d70f1e187c15a875f10d6227446a88130b521ecc252888912d62b1c3ea45a98cf6138461c8875189616a2287c67b133d0f5e459840307ae0d8c287883506c60d745c1879f09b2137c3f08a811619143e287840307ae12f446b863909e2276c409450f88060f5c1ae878915ba1dcc26f89450eed100e312850e87af0d8c1ae862507ae1e3c3af886b113a22cc417813d12d61f542788813158e1ecc0e487f505162a0461c8bf7010a269c0bf83cd080513c619784f0930701b44c14adf82a631da56ecb830f290f5e1ae86250f1e235c459813d17061ecc3fa81c9150230e45fb8085134e05fc07a83d695a320641ac82be8b5b047411d42bf8fbe1e740e4828b057d00e63bb8773051625145948085134e16b401c817e95470cbc5014a998b062d8a543c4cf16c5142e04b850a94b3274c523843309622b42521c07b19262b1250ec357143928ee2c18a298a5e150a510c621101d28765d88c3301b22e9a4d3c4630b5a2cf24c7c1c117a925ae19a806d13fa283462640638aea018c1e78b8c92cb137c0074945950230e41fb44d389a61932278cb410c4225145c186250a1e1ecc07b81c9061613c43fa49458f2a301c312850f17061dcc3bb828b16520c2c10489bf0b12) (ReplayFast.packedGroup 6 0x224a443c35d137d179644388b1092e23a42f283ad0b8a27ec1e782290fcd099e19a8814841f0a2c6408a2f04ce1d340a8834b04da029201ec03d041d26b662088d293530dcc5fa83b3054a063c06080a484eb25c418881bf0f99089613a8224933b0054137828b163106362c080a5031a0eba004c00916d525f60048a4285cb002417240d1801203424bcc00915bd059e004816692e3002455d4965801229fa4aec00914b125360048a9892970024543493f801227da491c009129923ce00489648613002418448e780123002188c00906210ea600483a891bf002449142678012099a154c009055123760048c6a8fbb00243ee468f80121a3a469c009188d224e004889290bb002442e485980122162465c009172d210600488408e130024384480b8012202a402c009100921a600488688f9b00243e643c380120f0a212c009084922d600489709143002447947ab80121eaa20dc00908351e1e004878682270024089437b80120dea3a8c0090ea10e3e004838e8e9b00243a6471780121c5a37bc0090ded176600485d88db7002436d42d780120b5a344c0090d11168e00485a28b1300242c4458180121602052c009014921be0e78a5082d7002421b844100fe05440b587cd08aa0a5c47c826d05060292260c4c10f3d09e640e82790f3d1e063c084a70e61212e418834a8a7f14fc4d648318a7e21ba0c8c8a10321209e29f8b0e902b28340c847f7983606423ebc53f18cd1ed64d48190847714fc11d41e183c206423c8c93f03211dc64bc81908edb2d740c843ad875a06423b4cafd03211d9629f8c208ec330ac0c8475d937a06423acc53f18851d3e63481908e9327640c8474397be0642081c53f02051cf65e381908e732eec0c84735942e0642396cbc903211c965e781908e43289c0c84709904e06422f2cb770321178652981908bbb2d940c845d795da06422e9c9af032117464e781908b9727b40c845c593de06422dec97d032108ce1198190846f08dc0c8422d845a06422a6c54d032108a61148190846b08d40c843e387c606422bec5d3032115ce2ee81908ae3175c0c8456f8b960642117c22f032115b62b781908ad715cc0c845578a7e15f22aac56d0321154e2b881908aa314fc384423f8a7e08fa2a7c53f0bc1090629f824089e7155c0c843e98aa606421f3c55103210f362aa81908653153c0c843178ba2064204fc53f07d1027629f85e4812b14fc1f3404d8ad60642025c5990c01012617385770c15011e22e85f0807b06041cd40138c4200e2008c6770cd50026194876d007a18ac04f809d012a013402580470026002402480110e62125c25084a5094e1d643ae87490e4a122c27684ff0ee228cc1b1873d14b6075419c833d028a1cd43968101062e26743b0870f0ed227bc4ae8a40865318743b0432789fe24c201ec03d0e71018e2538062807b00f43b68049009628c43b8801300220024194837309e61d5201ec049009628c43b880130022002419483730eaa18941ae83270e861d3c01e86430c720f34095803117120cd42868735139a1cb456385bc879b004c1e68095013e0274253894a89e7004c004801109971cc41fcc4a707090c5e0b8894a8323234c45a88dd0b8a232c3c883f91096075418b88150eca05c43fb8787032220c454287b485cb0cf418883b305ca16020c8c5c511961e441fc884b03aa239c0c8817e85eb0bd41cf43f98fee1714465879114e60724473828b18e61c8403f817f09b2137c0078273069629cc2e288cb0f220724473828b18e61c8403f817f09be0e5418b881511a6132c45a812b00c6237c1fc883100ee1d941ae838b18da13cc3eb4a738f6a234c46e8317102a0e542658a7311692c761688c2c81a305fc06889f695bf1e1c4da8c4695bb0dcc1a5419185161d940c84ad180ce2d6212ec1c7067a2b620b6c1ff058103f6036833d04d1034607e816701a205440b680ff0f9a00d412e83b482cf059c1844abb87720ecc16f858091cf03bc07a88e694ff16044c18a7e94b30ecc52c83b895470dcc1a14a99867a0c42452c37311492a5e0308bfa865b089c196419180f601fc2c08190950f2164184826d02d20a4a3c8c791094e22d24edc35913b508661b48218805700ac0634a75897a163c5474a5986ee0b5a521c3b907660df444948d38c3a234a520c39311cd28ee06f8a2986b624324fbc30902f5271e30b8302925316642d2800e8b8b128445a43f985160e24540891b187224a217ac3990492093c0c1829f07f102f64fb80bd0b8a129c42140d981b20bd22e2c5c50ef91ae621186b88b8b14344e3884f166e17143f14a0188a6171614585c5051605fc0bc807f02a61d5209cc139091d26c62bc89b08d5f0af416286ae93f7045c24749e786fe2a8a188c3b9076207442c0407397d601ca088c3150622061c08849db982a02840c2836112d5061631d84c5014225045d48184939b1cf439a83570ed926fe10a840a936f0154162824c935719a4156858c934f065c1a6446b88d618224cfc6390c4a28cc32d839913a617a452c418983121e224c7c18307f12616325864d086628ec5b1498386ea29d22dcc5b9145125ae2628399073606845d4496584e61eac149430990b209b4184495d8b7e086c2ae895d08f22a342a4495d8b7e157410d89248e0f089c383495b8aee2e8a11ec5750479)) (q (ReplayFast.packedGroup 6 0x229c2f882b911ea29943d442c98ab6112c02f844f0a920db4455827f0a62185c10d87eb0f960e5444e8091011a113c22482d90c3a229c2f882c90da61b24287835b10de1ea2287c90d0602008c0f7444d8ab6113c225805f0a1e2094226833d0a711136287882503aa0db44558679089a0e0c1d94539978a1f2a226c27f0c2e11341ae89190f96224c1dc444d889a0eda287c1d506da22ac1998693130211363e687ea86db09fc309844d089e017c32c427f913a017c1b688a30ab609fa1b6c36d0f96113c225805f04fe152c2af821510fe14e428783268a7300c429c84ab0f0914e629c82dd0fd514e603689510fd5143e2bb806d08ce2e34202809f0bca22ac287883f05ce256429c80fc8a1f2244031835706aa229c28787a88bcb119c33a89c90d1224121b6c05f0ac209fa15bc56100be09fc15b83278f0a129c44842b7856e228c3f585610896017c227854904362094309844d0cb222ac1b680310806025443f849d064e2252201c6750b4e119c2ba860b163a1b6c34485030a550db62508890859b187445342b78ac2113c22482c30be109fe225844f0a8509d625388b8841f0d5c2118aa516f60bbc31d82b681732e9c61980eb147900c645884a70f1a298413a88d10fe600c425e84d1041e1ec2018c8c9116209fc42384a7059a02e43e98031119a159462b8a611132219c3ad862110220d5c51a842305de18ec5bd82f501d60db213fcc8304fd0d2619c8aca84ff204453088b104fe2b4c3d8427f84ea23443f983790dea246c3f3807f08061794136827f16ea02940a8895e84ff1fcc13a88d106f21bd448d87e700fe100c2f2826d04e613bc530864304fe0d2454d8aae8bcb1eac14644ef837621643e68c3a880709d446887f306f21bd448d87e7041a232213dc27b0f550d263f9807f02fe24fc014815102ae0294577897a84eb22c401888cd056a211c53086530fe6190c341827506921ec4641881102e2289c20181c70225100e05c87f3068628541b983b51502252c4bd85b111910d2653088b109a2291c1ad8c9484eb29844588031119a194c32186830fe60ad44238275156d04fe4b881bb10b21f341ba83b08063294416687b1027e00c4423840311a223243f9828b19021c841a483e507261f9c03f80770ec50d263f9828b0dda05243a688ea8063294416687b1038e0d24408805f0dee00c21a4c7b1038e1fcc170833906922dfa09fc13f19290d2632083ae827f02e43e9862714a20b343d88a610fe600c409f882d05e20d24423835715520c0c55288c906ba035c0f4828b12361f9c03f807711b90d263d887f305c2071c1a4413f8c4e04fa018ca51059a1ec445887f314c223440188403038e002209fc7f3027e00c40e38786827f1fcc1458c8101720e24347858904762a043eb8c39038a0b8c03d813f12f610dc06342cd859a325223ec66306990b3645880e915f229820ecc2db059a02920b6c8d3045627e44b340b9992a11f4423816d09de17941b9833101722ebc2ec81d8817311f442387f306620b641b983b1102a2a040b687b10132074405c878d01be1914468867716aa257c2a780d3084d1916530816d0f620d6c3f9847d108e0b644e9858f175a0a5a2f2c4ef08fa211c2f288d30fe611f44c188468bcb20b4530816d0bca1ec2277ca6108fa13ba2f2c35b0dae1e320b6c7f308fa211c0b0828b02da19142f288108c8b1fcc5a9890682db1fcc14588590612054c0b4816d0fcd179653084ef8fe6211c16c8a4082fb05f42d18178850f0a1c325447d9162320c408805f072a29643c6803114c20d5c2f288cd04861fcc44c88670c762dec17786ef0d92232410084ef0c8a134423e87b08c8b1d6c4338a610bca2334641881106ae108c44c863b16f60bbc37786bb00be0e5452c878d006228d44e280eb060224240ee8497117a04444f6447d8fe60a2c640805f14c20d5c25e86450d1e20b4178890d154a03ac23e8b5b03dd13be45887f314c2190c3278a17097a1ec41458c81145e1d3448d87e700c201fc27782c111cd17962f28c949227244c3a6891a8bcb29843f988c9040215dc34d8a590f1a0d5c16e889910ce1d6c2f283cf14b622c419a882d007a2a0c1ae87b1051623ae48d87e68bcb23ac3f988c90b4e080402f839514b21e3401882dd0bca002c53f8a870aa20a3a543c33514e529fe2d3857704021a6c16e8317177e18122f2c7f31192080447585770d36169c52c878d05ba29fc4c68335150e15442f24a87851e1fca53fc7f300c2019c3f3828b04de021c14848eb8fe62324100857700be0e5452c878d00620b741308a4304c601b409f8095091e23aa01ec2f100be2a94181803d062529ce08a89a294b715ec5f8429584e6167c14a4a59894e22c2384c1d10e11294e21d8437080d179645884a50bca294655b88b0948701340c8464194c20de43d8858103960ddc1ba8643051601ec3208a4302ee12441a384b70fce2b140ff820910761a0a521c7b1051629842c081cb072a2d4c4088a41822622c2320c7b10b0201ec14581cb02fe24fc5a98c810c81289e3d587cd04fa054449f4a1786b6134432741bf837e0b5a506c3e313f527de18b866693df234c0a549ed905a27661c489fc939f0c5c3348b730e9927362c0834c8df31be421849bf820a130a4dec33d074a224c4d7c119064123a61d7834d02a2) (ReplayFast.packedGroup 6 0xb4e16988d290b330cc3304697867a071c47446878c4222a2277c44903aa0eda22ac36300790d1e34b8af084ff0cc41178c1882eb118c1ea402986b61ff401487ba82d707b4071890a82cf27340ac80a481e70b7c03c829680530a2c014841f08522a7c38d807f158223ca014c0f3144e05ac0b38029183a055c49f807b139900a6145808502f6054c0a8871b006a1154014829704da10e406380a482d703cc145886d061205a40a984ef0e36083446c40f382d60c241a38441183a12d40798bf304fe05da079c16b06120e540ba80f2868f05ac1848395068e2dd42c08687069e09f40794347872a0d1c0b5834f050221620b5c15702d6307242cc27b12960e54079416b8516054c0b5871a8d0f0a2c14b807f12361c6a2a6c46703921472271c35d15510dd62a68604868f0a2c428858100f60dd442c83770f9a03cc1a3815302ae1c6c22a8c1c81e70a2c4288177127e03cc40d8687183a138c44c46878d0e22664728171117516162c2858311310a961528240916311245bf48ab94ae047404c86c4823f04540778c79023e0292453c3930e35228e07a80ef0e3522764598237148622ea028c2c500a2093a3dac769022a1ed244cc55f173522560e680a491231354430487f89c227da438c1c30a0200c2437c39109fa19aa433c41d085216d242bc21b0ac2042c49248478c4a28ca41fc6db0c0d20b60e181d7014920963b7880c9023119c202480988da00c23f9c1cf076917962bd85e48fd7137c33547e780d6098a3e9c1d9071a269c33747cb89d6171a3d8c05f0d022e9c4f984170e0614cc4a245c7851605e40bf815311ed10ce21985c68f57127c457478d82ae05f211bc565046e22da2e3c5830d390bb61ab850a846f15a444188b30ac2210c3a9885f0bce187431088b9101a2a9c11b85c70ea6217c4cf86f306c60bb43d645c7831224540d7839f17660d941b3878c846f090c459861d0c42203455388b90ad2220c2b0855910861d4c42f8625133e1bcc3d689d3148e10cc25e823703122d7c50e86d2846f119c30e88b90c72194c2f38205039208dc292450b8c422032176c8290fba1fba11bc58f09da210c42f865d0cb20d8c2db858310520f9c30285c70fba08dc257850b05d9198e1ab8a20840b0814245c11d0b8a0f8c24582370cc51ea60e986c48e4b047419981d5029608ce034837b140508162a984670e4a0f8c19385c50e5a10141e5823300322c8c52a81c10409142625c850887b3119c2a983e30b2e0c9c28e840514c60f622cbc44903ae070c2cb404b8ade012a107c6e30d010236046820e807b023401e478d811a23b23c2c08d13b50bd604682f48d73023435c46af811a1aba3adc08d13091d2e046898e830b02340c2454b811a152a38ac08d119d1c0e04689088d5702343554701811a2d1237bc08d11f9066604681988de7023456341a5811a0692378c08d18c506ce04681b28ddf023455646ed811a23ea36ec08d17511b4604686d08daf023455e46d3811a2c42363c08d165d1aa604689408d3b02345b14699811a1bc220bc08d082d1a5e04686988d270234379468b811a287a344c08d0d39024e04680928d0702343544681811a1bba33fc08d0d2d19ee04688708cf302344e54109811a042233ac08d13c51916231851c8c131fdc1178a0907c916e62b187c8881f0b24304440d83ae0dea204cbe50f5a286c3b943d18bf61912068c0d1123e09fe03d8580840b13ec29240dd840a253a048c08d0e0a1c0c37386f307be16e2047c46903ae00c2046c27f01ba2024207840d08120244047808d07a109fe13f889c8c8b13f4336432787c60ff213fc27f0c8a0c9a338c4df091119164488645092e2252322c8910aaa0f8c2e287350566191425086638a0202945918469080919161f188910eba046c0528b23080a1284234451f8a42030c28f464189be2dba304c4610ca11796233860a8b2f029416b857d0c11159e0ea851c8a970d644b54539874e26b2004c39500110ea61ca83a8884f0e24213452d8e2e1b7210cc631043105b619e816c8a57159c4db4529866225f204cc099124511be2bb846e8a1b143434144e58a1a1392293c50d0d1511ce28684728a13143428445078a1a141a273c50d09cd00c629580308a4b149401845238a5200c2290c5270061147e29180308a3b14b401841d383a600c20ebc1d7006106f60de80308383070401841c3838600c227cc4f90061136626c803089af135c01841d583aa00c228dc51f00611466290803088db11b4018446988d200c2233c4670061145e28c80308a03140401845038a3a00c227fc51b006113f6281803089f713f401844e189f600c226fc4ff0061137628b803088c7118c01844d589be00c2230c4dd0061113e2308030889b19d401841c9839200c20e6c1cd0061112e270803088931a0401844038cf600c21b6c67100610b3633c8030839f073c01842c98cfe00c215bc56f13a905961f183cc82c705940b1830281bb224406e84a10061037644e836d11560374451827f0fd6100c193427f90fe129444840dd8a1a09fc44e85310c26185c22784490ab60b2441f82b70bda03741ab82cc81bb215c207840d08121d2c1808303004607bc36386cb0d9228b4380871501ba036c26a864d0b2d0b262ad836d115609fc44e8617089e112433c844d0f0a0b24412837f0c3a))))) (q (q (q (ReplayFast.packedGroup 6 0x15c37982b516ce1b4c34180930d461adc5d386bf003e04c40da89f301da016400280cd162629242c185bf0caa14cc30d4057804e066c3f1889b01522f6c0c18b310aca0c343f2872f0cea0a7c1518249165607ac14e80d9166a015c34886f8853b066c3f18027166215945ed889b0152060c186872f0cea0a7c12481eb16561f9417480590d420a7434842e9804e1f8c598856517b6226c0548183061a1cbc33a82a307e217c214ec4230fdd089e151829d0731026e2a1854705420882013c02700bb26e43f740278f7a0cd43fa809b044e0fe4013805d0ffa29cc5ac870f05d22a5a02ec7f503361f8c3f780630c3a114a013c12b0fc61fe402e87fd004e1fba02ec7bd0136089c01784830fea0cb404f833514e62d64387840100b90fe63de87f50af2017204dc7bd0fea00bc04d8579093a1fa204dc7f50f7a0cd4440809b00ce2fa44c383d1840e1c3a196c3350ada08bc440809b0e862fa211ac2350aa6059218fc389047509462b58228838311343f5419b92721f7a09ec61d0ff5047e24b84a50eee1fc439287e88233157456440fb875e0ec4286882c81830cc41be837b112628da04cc57b06590176017849d04a100de409802f006e15e424e8806806f04f4005819b01f600dc04b880d056a2d6440d4037827a081c030800b01820cd440b8529131a066c08f8119038202640a1803700ba14f4226839107a104f609e811502320c7c40b8529023d0c7e18f812b07f104f618f812b027a0fe6013880c827b0c7c01784830ed2027c0608243102e14a4196880d027a018a196c06d10210c7e40d831f044e2a1c3a0431f866a0c8c40d419b866a2a5c1968740823f0cd416a81f5152e1d0207dc1d90fbd03064068495005d026619a874517a101764068063103500be06080fb005e067c04c805d169103ee060802f023a0cd40a5806d00ce27c4115822f01f60292061c0c1005e047419a89f1045608bc06186c5014a095c07dc19b012a24c2061c06703a6052a060c9fd005d02660b6802f066a04744ba80c30eaa02644fe80fb1181026604c8037006a018408e816d066a295c4248bfd0af226c43a880c1080e266c2ff843908e60702061c02f02da047419a8ae7023e01b452b86c50ea2030c424857904d214ec203411f805e0cd450480fb845e02545024099866a322202ec335023a25d40b6805d01322e6407d87e28133017408e816d066a200402f89fd1346304c1c380a500ce0c7a02ec11d066a04ac02e86210072268c122405d866a04744ba812b13fa268c6098387014a019c08f805d06ae026208fc16106aa2f4440d880d00720ad44c6881681330cd408e89fd070e304c0528067134625d402e805f0132050c08f87b90f5a0fe43dd411f866a04744ba811f01ea184426588a280bb1e741cb8c78805f22fc2e0816d108a0cd41c48a8716b2099c37f809f0e521884407805d0f5e00bc200cbfd018a100202ec5c1150e0cd41c486ff0e5218345ac805d0a6a30143f845c182da211446385c1101e22fc4ee83208b8317045c987ae8b8305b442288c702561704009880e8b8305b442288c706aa0c8603188ae805f0cd419086530e1a094412985c10e3600ba2e0c355060603a4457402f95a2218c3ab8627066a185c4f98b5907120c8c37f82150e5215141c48757066a16dc3378c09005e06ac377844d0b821dc2017c355073e0ae425481d309fe0534017887c8e37127438d8335003a1ca411383228e371c6c24e88c68e370cd408e88bb12ea128438d87a917d51d1660987448e1b09443868b5918a1047e19a89f10456047a386c62700ce045419a8a87063f02640a54251863e1fa40b6883d066a04ac4418a87111e00e415a888b04a2263218fc883063e223c4ec849711090c7e0b6883d063e222c15a8882863f179c1218947063d0c8608e89a2863f0cd448e87e904b21c3411381f304c109660308c0284a70cd42ad855f11162224128898d0fd109460338b59111e18840b6883d0486094409ec61d02790946031888283eb0cd4113832d05aa04641c3832082db05b40fa8259066a094c09d831e83eb24fc25088f704a20cd44a0889302da07540a688fb022a07d44528a6a91ef05b419a81d5029a00d447d81150e3a05b401a8115124509461b9816d0456234c12888f692830df44d748fb866a23ea49fc9790fdd248e100870e91f7259c4f7425382da0cd4129806706f60c82294ca0f102d095e036814a82db095c29482d302d90c7e033892284af23ec11588d3066a0c7c0a5806704ae248e1bd83ae863f23ec11588d3066a046418f8893075d23ee19a89bd04be019c1bd88fa921313b4608490580ce2f6247ec497116d23ee0b683ae91ef0cd41d748eb83a6070405247b5813e1ed23b8c8b70ee20afc0a088e3092e128426f88c28ee31dc44758833094e1e4c08e89fe8ee323ac41982bf0282238c253879313fe268c19a8389126208ec3b848f58e9a19aa1c7c4df11e60e3c3f548f383a611a401848ed8e9a1faa475c8b70b861edc253879311aa1fe4145861d0282238c1c5801b0292129444548e98dde0662468c61d11c10e2e077891b0e9a0e2c1c681c5092108a611481648a8308542ac85b70a820f9a467c1650eba0854466c1050c3123262368580917b25543dc489988ce1802436c7b7144e1fe23e5c7ef05161f2a05ec0bd0f41) (q (ReplayFast.packedGroup 6 0x15642ef878311b60f9c2be88d30c42201c01380091105177e10d82150bbe17fc306c4a7116517fe2b4856511b6129c44e45df84860c3409585df0686085410d85690aca0fa42ae862b0ab217fc31c860d11b60f9c2db865b06ba12ac08f460d842a086c2edc5590bb517fe2b485590bb615ee30e857a8be725b41f188be8bbf085410d85590c42176e4b68165117d17460e48a010516136426a8a9f0ea9170619c83af1306234a2b3c4670acd07ee0fd80268b0700640078017078915ee44685c511891506253878e8a7718e41b185410cb50fa62b485590a76222445f8af307c60c5c1f4455d918e23642e2888e8a77290c46d45358402009a299c41b084a139228dc51b08c21cfa28dcb3908962bd2283c1d5059a0eda274c8eb0061047608e833315c62d54455806906f513260e684690a4911ce540802688a7129c406443d8d36009a203c805004d0fe627684590a450f46253877887930b8401343938db620ea193c64306b222a43ce814905160e2c3a043138a6a19aa172c2a70cd10b662338553064d095e16c8026841f0ef410783c884430a8c37e419b853e08820bac1bd112904e6233817481cb232c013408f893622ba044c49b101d017622e85f2804f009c3f484a50fdd009e3f78a9501ca01743f182570fde28fc3fd84a70eee023c3fe802707c616f408d819b06b605c43cd8313067a04e4044408f80ba1f8c3f784a104ae023a013c05d0fc61284253877703aa009c3f0863905ca1e6c54287df067225741d98b250ff10b9631c805d0fc61284253877703aa066c0b885210a9a13b458a87f885a7253416982e4862701743f181c70772225c1d98893029a0d7423942578a66095a13bc5650b7e09da12ec55b0b7e18ac14c8615087a0c4c546865e84af01743f182cd08921ff43fc825704ba15543fa42f984720d2a12ec559004e1f842df825d04ef086c1fc425d8f7a15e43fa425784ba01743f182c90ff611243fc82cd0ffa09dc1ed80270fc204643de855b0b7e18e402e87e30c56150c32c87f50c2e13b43f784a70eee075453c82f907a2095a08cc62b02310be602e87e3004e1f84315833d02321ef213bc25d091201743f184490ff20b343fe82c90ff618e42768b1484bb066c02e87e305920b343fe87fb0c72009c3f0862b0e6a297c46740e5804e1f8449c87df121a28fc3fd80270fc224e43ef87ef150a1e6c2538777094a1fa402e81710fc6035c072808981121ef2072c9390fbe1fbc02e87e301ae03a4072879b04ba1dda047c4df0fd6023c38b422983aa05320cbc2770b1904ee25c81970a0d04c626f8095091101763fa805d0a66114c51f87fb004e1f843f2872f0fde129424b87e90fe204c409d87f902821ff41148af705f2137c0e4852508d21d3433785db014a046c4d94229947e1fec3f784970fe214cc09d81410ffa137c3fc8131094a1fa401387e10fca1cbc227852503920be209dc7ef092e1fc425287e90a66114c01387e10aea119c09d8af707961694203853d064e013c03681e90f7a1584525824a827728fc3f784970fe214cc1144131947e1fbc24b87f10a66114c09d84d515ee04c4114c2290ffa1a1c0314229889a1902098ca3f0ff61fbc24b87f102760e4c25287e90a661fe422984d515ee05043fe851b097a14ec27483cf0e1e009c3f0862b02621ef4343806d07a208a43268405170e156c30984c8826328fc3fd80270fc21f9439781308a7728fc3fd84a50fd2009c3f087e50e5e15e43de8131811a04c228dc51b08d223b2274c0270fc2101c193804f00da1ef4161821b082504ee51f87fb0fde125c3f884a50fd214cc22980270fc21f94397879b09d20d6403187fd0a76137c21b8575089a294c018813b091914ee3c287f888a714cc2298a3f0d0d114e22987f90fde12944dc8063092e1fa43fe87f1089a13843f5853591e61d32229c4af026214d41ca8a3f08a61fec01387e10fca1cbc3c284550f361ff426c84e1185114d61ca8a3f08a61fec01387e1172a30540d8863b08322d3a10fc8ef043e0d7c307452d8c46104a21cc4a700710f460fb83d08113009c3f087ef0c5614cc044844905920b343fc87fb0ffa159431c84970fe21fd45258619020a10e42e840898a66090c3f781c7004e1f84315851d0a9a148422c844f08d21fe42768565147e1fec29684970fe61fc415c84df02fe17c43fe80890b7e003439687f48a6712843f74529937e050a284c25f0997019c2c044738f7a03dc3ef87f5004e1f843f78497094a1fc43f48a4b081510e62df83f988f213b431943f1832e14221c7c37907650be63c2879a803f007c011824a84cb0be42ef40ed8bde03b42f64091812213da12bc57900da095c561826486e30b5c53b410b82161862174c2b904990a762768524838718ac2b08934827b196432d836b09ed04c631087de823f11241d981310761009e3f78027094e128408f413183860b5a060c22f0ad60302076c0b30dd903361ad809381420d6c2628a670c761a0202bc2d70769009e3fa813d0fc6066c01387ef094a1fa402b87770ff20d5c03187fd0942125c226838f0fe1015e25387ee804f066c0138a3f08a5009e0cd80270fc62cc42b28057049e07b45ed824d053e2cfc1868bdb1136060c3f2872f0fde018c211837080af1f8c0cd805f004e2f6c44d8183166215943f2872f0152) (ReplayFast.packedGroup 6 0xa400082e906ba02b43f5881a815b000431581c30c66184c49d40938052134c0008449059a205c13b881a80b300a4269800105d20d8c40d805789be18ca022c2f114ee2462003c2f1000e07ac180402980520bc404984d30002120c095821b0ac218ac18682e913d60d7419281c30c66184c29884ed09be1404003865911b2238c022885103aa112402b4045872a10aa014c0930256086c2b0862b00520ba41b081550a9100a6178809309a60004241812b04361584315830d004e27ac13b8325038618cc29884df000e2144014804505922392022c5e703aa011447288d709be29e42908031020610dc59c859f11961fac33387171062031458340458bce187446c87eb1082137c38b83810742199c01880bb1062209c149401f8296033c0a64001800204fc2b0821b003e093448b82bd058a092c174862b064a15244928045030e0434267401f827e134c049812b04361584315801f0a9207c42f883ed0a5a1a94218401f800204fc1618b710126134c0ea8001027e245c15c82e906ba086c2b083b5075e0b24166833911ca206408c8c2f090a11e2000c13f043615843158549015a00041f782e9043615843158925030e07c42a48045012604ac26982b1057a1a0c34f86890dd2091c15c81d506ba01641ef801f090a242c23c83b5075e0b3419c881a856307c42f785f10b260fb422f86a50a5907c616282b08003024c26980ad03aa158410d812b027e0ba43158549124a061c0aa8045038614c430b824b049a0ae416286af057a009c33f86bd0d920b84088800103e2044c45742e18c56158410d813f0a92011412682bd05d224940c382c50cfe0ae412580ad0386184c192835d09a6024c08684851866196424b850b1026236419c8506815b158410d8093025604fc174862b0a9224940c38155008a070c2988613064a134c4228ba1021a121432c80ad0cf20932056c6790bde17c45958593015a31f20aac04506be0b0c2f8824d015a0fb4170852c827f134c049821b0ac218ac186815517421adc09f88d505d20d74444884908ce30d42268925004e04141a6834b04da23ac274851d09fa05bc5918144827f188435b813f0d3a024c10d85610c56200440186a305d20d8c406881b03860c9c38a46b782aa04fc35b849710191ade269815511fa1ad40494155827e05522d7c6db004d04fe34e809f027e1d5c01388c310c6134c049812b043618ac55481c306ba14c40038357108a0754224891e800f0bc4180890d03da001a2d3c4670aea182a09fc13f05e2134c0498771109a075445b8a7102e2009c43681128a9b167c2d885ae827f169c09f854d1165169e269821b0ac218ac224844d185e070c2a48613090a196442886b7117504fe315856104362e8426980270b4e153444184670aea101409f860a8a9b009c315856115520d740e182f104362e84269809314e21adc2a681d5123d1ade1e083570e2915360b887a10a9a20f234ec69d0abb157446246b583aa0ce445880268d47203c5d088068d3b25a430e852f892e22ca269c62b0ac2086c2a483db124a04142478c4485d3158447842e18d4619fa09fc04f05d1041e3fa813f0f65024e049885701260b8410d85610c56041c4928325038615240208531095a0f7c372869102d6188422944cf90b219fa170c60d012504fe17088b2812714dc3ca8b270ef21c8c3bf86b7027e133c04986b7099e2c9c29b813f0f2a1de4391877f0386299c26286130a5e19ec269869c899f2c9c29b813f0f2a1de4391877f099e0bc410d8561185e0c0c06581c3003e14c438a86b4899f0bc410d8561185e0c0c06581c3003e18ec30985310d6a193426786b8827f1e543bc830d04860d0c10d856113260d6c0138773027e073c1668449155230bc3cb879306ba041423c83af09da26cc3e646b78a6e2c9c3bc82f10386184c35b878884cb007c13286b48d6f1e545388ab90ee6264c1ab86a185c2009a003c265000d09ce13980268d370f8c1e68735042a16dc515468786f60ec22d0c1890ef9030606088148b2f1684013425588ce154c2cb415b869a275c0ad88690a9e029403c876283270e2412a81d9069a064c518465f984a009a232c465004d19561eb878e8c83113426f89f68c47154c39a42098412009a248c91b071a12421b2c63917fe0d944cf45b38b66009a307cc5b17f2164c2c8836506ce061458a8a4709621a622efc933004d08960ad8225014916ae2d3802689d3119c274457b960a009a1f4c5ab004d080641f8026806f00dc3ff40fd8af2080407e42e182e22784513858f1296044a15bc35708a9064610d855907d20b84579896d0322236424d84670af6212422485df097a0adc46b849b08922a3c2c785ff8792182a15bc461056e135c5fb45df893611242b3878f093222ca2bdc2e10322236421cc439116506461708af30ab2086c10a819085c30fa42b282e111f9082e105802685c3086c10a82e1113a125c1f442e187d20b8424d844885c315ec2ac83e9004e0b842d3860b0936119a2bdc21b042a15641f4848307ca0f3228dc4d90a35157624b88b88a7712d401843e98ad2086c10a85db0af6085410d85690aca0fa42ae862b0a76086c2b28569042a236c2ef85ff108a1e2c51082f1004e183c45781c71511183e00488ae8bff086c2b482150b8a20f410d82150b8a08542b4821b0aca))) (q (q (ReplayFast.packedGroup 6 0x4220aec1dd0e0505660d886a8824f0d2c1a6815502ba056405283a903b201f414b4007800e1eb207ec25701f9001e00389ba824315ac0368251141a22d2003c9550f72076c2f381270f7605043d084a1000e129c0d28772800f04844aa87b903b612842f381270f7605040b887a1000e0754089863706e207f43d78501023614843ae8073875601ca093c127024106960ea81fe824f049c3d089550f720de425081d5059a044c33584fd06e102e62118b7b05de18ec05c8680824f04ac4aa87b903b61e8c393835708462dec177863b0d021a2c1898bdd0aca0b0c44d8c33024e092414f81a4862725543dc81db06ae1e8c2118b7b0c760bbc34087b30d921aec095805f000e1e64196879f05e22a9428782ff83ba125c08841db93761ecc09087b70b56001c02689550f72076c17f87a100c612843dd844d139d0bfe4aa87b903b616ac0038395079217843dd8b6903aa044a0edc6eb088d043e10d85611656093448c8b850d82288c253839d13a2060425081b4815708942f24007917a001c3d080ab13760d5c327864b0c2a11fc18140ab800e1e842538773092e1ebc05580630f76128426f8a79094a1e9c2c787a30e4e1ecc189844d0f6e156c2c98591021e108c5bd84170d021b2c09387990a6a00bc4d8879f0e3e0bc40ed850e824f0b0c61982f4821f18843ce40ab800e1e841ab89ba802311242b340079376001c4aa87b903fe0484003825712aa0754469894d02aa004456787ba80231ee43298b690dd61432003c007094e1dcc05184a103a9001e4aa87b900221e6437682fb0c4e1e7c062863704361edc00387730686128c08f40078f461c9c09586eb000d00463cc86ed0ac225543dc83950e4e1eec08780110f3e000410d8c2f155204640c386d706de1b6437186bb024204ac37584750f6e19e4295824d04922cac05582ff0c8e164c1e384808243129c3b9401195ba084c37a823b024e04842138595002220c2087c7bb0f321bb4211810f02562ad4250879f059a1fac093410f8f761e641ca87a30e4e1dcc37a879f05e2043c1808c330db11bd656e83330eca0c8a087c6270002086c6178aa90232001c087836e8ddb0d741b98aa90f3d1bae1ad86eb00121eb2375c59d11a51b9638480a28bc301342f046db88c6250a362c4a711751afe2398c390bf90c461ca82f104f1075e2c081d712b906fe0df831105d616020dfc3b3037e0c4235ec02f10551ade106873084eb09d43ca4127869a049c18f46af80361f62352c19b0a8917f600c85fc8d47150445943b187920ec22fec017001e1e02153c5fd0bea0a3a09fc2ad054e0432013c13f004d15362a6802682b7056c01341938326009a248c491004d03f607e80268ba3174401345c18b82009a1c9c393004d096612c80268d3f3264013469d8fa6009a1c5c38b004d171e2e3802681e703cc0134295852a009a34bca27004d034606880268d1f2b2c01343498692009a341c99d004d07660ec80268cbb244c013427b84f6009a31fc74f004d18ce58e80268ba71d8401340098012009a2d8c971004d167e39e80268b3b260c01345898e0e009a184c309004d15264ad802685830b04013452d91be009a237c46f004d142660f80268a0f2694013417382e6009a269c8ff004d133e3b180268293052401344cb91ba009a242ca9f004d11e63ee802688e31a3c013428b8516009a228c451004d09c6138802688bf1bd401342838506009a229c9c3004d110e43c802688572e4401343ef90ca009a1f6c821004d0ea63f68026871f29bc01343718f9a009a193ca39004d0c1622180268227044c01342e9945e009a171c9f5004d0b864da802685bf263401342dd8b12009a16dc951004d01e603c8026850b0a1401342818502009a135c26b004d0a26144802684fb09f401342d185c6009a167c2d1004d0afe1678026857b167c013407f80fe009a137c26f004d0a46148802685270a4c0134085810a009a041c083004d01f603e8026856316c4013428f851e009a14bc297004d0a8647c8026851b167401341f383e6009a0fcc1f9004d0836106802684ef0b6c013422585ba009a0fec2df004d07c60ea80a38f0e009a00dc1f10036028c40b401b8c8609dc3c9833b004e07f43108acb044a0c2c43380f1133a006a112c33b03fa2b2c18580f1003609bc4ce899106a20b6c11240a384ee1e4c3b8884d02da20cc05187b7150a22da13bc8d50c420afc47080a30f6e205c1ad88b709a21c4a136c991004d091e2e9802683e30afc470407b80f6009a0e1c965004d028e0518793094e22da051c0a306760cf407bc8170ee22132051c0a301ee205c3b8884d02da20cc17880d7060a07a40e1835d08160854284877112a5070e05180f7102e1dc434b884c814707c4426816d1066070c37581c7004e028c1ae84cb0a51070e0f8884d038e070c40b8027075222da0ffc3a9004d07c63b8881703872df401341b38062148421b847082ab09b4013413f81e2241a08cc2a10546102a086c28d004d040e0ff8026819f207401787c2818b16fc00040bb8c7e2d5a057c44909da14041b8865c815b114c3bc4093836602a4057824c80b3247c013405783aa0b3402c4029804e1f341da4001800213b402b80290c56070c309865904890006319800080af134c02b800080b30ce41c7402980520164400809309a6) (ReplayFast.packedGroup 6 0xb6420283cb079e01bc57f84f90a4903462e9884c8097041c2b28569038604c40258807102e11242d583c90b4d012e2ac82450ad215842b28107038604c4025801301a2234412281a702e2073e0898ad310d9069e0e78477000d03462ac82450ad215842b28107038604c40258449028a034444683c90b560024301857d1059034622484670b5617fa025c80d110622dc23384490096069c00380d1046b136444840d1901a069c003844904aa159c06841a7828a22e4224846704aa0d6c28e8145132a22e2098c1070262128444f415d89362312098c2450386041c2b285610ad2004c2ac863902620574119881682bb041c2b08569048a156411a880702ba069c24a8874834f18943b683290b6e125440781a7181613b4608820d0e81069e19485b70eda18e431289e10b1e14f460583cf12120f0a0aec243034e07840ae4235848a18e4009823388ee1a8400341a7893621d20aec243079a08e41e485ab051d04c61228243101a220c45b81a7026220a424d88af07c617140ae87388263177411a85b7026222ba0d3c2450486069c4148233116e2b6c00385d306e62184228891b083508ce1228adb0393285400341c38c42041a0d3c30d09361cb445741078aca15842b48013111223544248107089222cc1ec8497117d041e255810683231a6c0b2815d86ba0be2083c2450026212408388130f1e0ce42b288d50ad222243128561093622fc2f985db0466085441781bf091e14e4082811b061e0b5c58b4107848a057446b86390026212456d810682bb15840ae882f0322126c45f85f30c320414247415d8ac2159446a8013109219f42b488890ab2126c45f85f304260fc40b28493063a26a2009c245072a004c12d4057810a001a009c013048a015c2b28569072a08dc4568063094e06241ca81370c4211e4003861d028d04de5ce80f6824b12040034057848a15840928569072a190c11b8621094e0504031814703120d5c00385d3092a201c0e4828b0292015c1cb81c3059504c631c862e802709140098131187e0e5411b862100c60d5c3ff4131802604941228565072a064424d81310c4203dc0a28bbd103104ce0a2888c826309141b181250322004c31a81890c420d8c24d8191072a090c19f823700c60d5c1ac8007061e072414583971565004e09282450aca23544178c350322126c0a286350262004c409413198de235a092c245072a096c1228131024a04cc2b08363032215a42ac8137177a24b209bc6250d3504ce45f83210cc6121a098c245026222fc09988c50cc60c82099c96902630e54098861d050104c6122839504b609142b08569072a08dc03184a707ae1d2444683571259049612285610ad20e541218823105620bc396861d106a08dc03183590981038e40380e310460bc444186730f0629c425084cf000d038e339878313ca221424d81f081bf055c00340918256024405686210d45024624f84ad0956024412282e501be04c2048c55b0c4e18e414c85bf13a62c5452383250b2612c40c5809081bf12ac26f848907b612342ad8627094e210c3a9885f01c612f406f8303121a185c414843f0a85037e09580df0266001c1cd84c906ba0b7409240e38c7603643268a350c9e2714309863d01c6164c180815d0a8d008625384ab0d321a040d380df17620c0c09b802113e5100e2988c86878b13e429042e5894e1eaa070c0e101be2032153c4fb126d09ee26b8650828b100c0a284d70af5051630e814504f60a06122825b887221220a2c28105ca100c2cd861f0c3a194412d83c9078a0ed41dc82a7028a14da1f4ca93105105be28089de828b0f141da858106ee11b4303860b0ade162c5f3855706a201a40b78144854f04ac551425b85ce100c2cd8651078a0ee41da88c90c0e182c2c5825b054d0f1641685190b9d0b96201844b18950a862308bf685030a84230865e84f7100c1f4827b08c218742318645050223ac35142ab894e1f3a140c5d505ca181a13dc27b05020a8630e8bf68503100c27084d70a3e23d213dc4030b9a199c2cd85cd080613f410084fd0b36100c23689ab0149070e26c84d5002d03ee5ce88170ee211fa02bc3c50eaa1cc40e4805709460e5a02bc3c50eaa1cc420d88a10c860724251874106720aac02b86210d6a16740e1828104f616d407d807b054113c62c08058878b1cc41e284f10e810f161ab8063048a0f1424b86710e51133e0e484a3872a05c434b81128903058428d447f902e23840b888b688eb200459b884e87eb2a3c427410383b2040c086408181020fd2213c1550725105e02f8b328613040c16042b7856a0adc45c4281861205dc03d82810b020d3a119c9e704650f1e43f8244846708cc45543ad8392001a1d5cc15014206141b0854a825b07ac10b890b025a18621d4c3cf075907de0fb897685530a2c003426b8186120c03687b50551091612286c50f2d091612283a8846308c413581e68753236400383a918a2223a03bc07f00ee133a1d4c1491176125c14588a7118d091646c824513110c7e139858c848b091440d835b063e28d407488ba863f134445d4313839e001a132c449105a0162124c35d17f1075e22481d7023d076e344870a8363274c31c865b108e12c4219415b88e60b8422f834d063e056c06989e8834b1584313890d154a086c01e8c2f06be07ac0f6826516be)) (q (ReplayFast.packedGroup 6 0x209442f88b3012e00b441480ab003a0ac42168395154e18ec29a8013048a0e241918a31066a064c0828789034602440038be5004228d2055c53504de2a4200ec82507fe22e41ca8aa7010618ec3a9885f0ab6004c122802d1052025c1218627116602ac00380a1098a152c34086930d9e20dc061801d0006039c398819b06062a1c30a86170f12192c2a282210d5617a41cf40c38d92090c313885f0ea627cc0f7830303ba077c2048547018609ac18d40ab802609140168829071222cc04084eb0d7d00b61ff88b9104a0e545538097010622cc009824510be1d4c1868535005a04dc3c2890d007a001c06b835d0516246c398807f05820a540ba82350b8d00b629a8577089a16ac112846f015618cc36d83d5001a00b41208262812f209445987cf012e20a444f80cb810622cc42f875305da2aa45528c2f121a0d841af80cb186623a40d2409781061f3c41282fb0026091445983950712187445c8097017f0d143eb4097802609141c48083104a189c459885f0ea60e541768097026e070422688af15ae19ac2708861085a169405f8007098a299c33d86810b0a04d444140bf802609141c48395012e04dc2268ad70cd6138443084d50b51025e4128013048a22cc42f8753019a001c14584eb0101020e09488b30c3a22e41768621101a02fc31d8097000e020c009824510be05240c2878902ea024406c87cf027612f434c85c70b26035c143413b8a6a0a2c51a864f01ae163c24889b10e6104a64598097000e020c0098245029212ac3c440bf9166188440680830aaa004c1228395026e0c5c31185ab139e11340d7813b08f9025e1ca80bf026e020c459861d117218844068013048a217c3a98785019a20a409487cf012e127c3c440bf9166020c2aa8013048a179c2d5890f139e126c22640839166004c12283951106020c09b84a90359020e04188291166187445c8621101a0bb4009824510be1d4c0d8830701ae020400380cd017e2f92040c3890516020448d86b68363004c122808310520e24459861d11720bb4310880d0c76217c3a981b1060628d430a82f3097a192c2c98205019a07b43d88007012216a43c442058f9e025c0e1c4ad0f1106c60f4885f0ea6035c17e8081000e102406680bf812e1f3a040c389051630e423982dd1236218439882b1010202fc17140839166187445c8621101a0bb4009824510be1d4c552803d121a1e140f4835d01ae001c1458c39069a11cc0c2891b10c2054439880830562029404080bf052d06be4b183e70cde221c41441ad8e4219041f2414982920e2c1458730830b05544d04163871211ca04bc335045e2d64440809700ce114c2c48730802722cc009818510be252417686390532267a009c75310be25241768013104a058c3e78535030a18e41ae8363035a183c24f81290ce506b60958a25035e001c1cf86bf05720ac41714185835a1d4c42f894905da004c41281630f9e04ac31c8395026e061448a8a2506ba070a0d6c85f12920bb41b2418590be25241768185072a04dc3a9885f12920bb4009882502c61f3c22a81ad044a14d42d5812b06ba0d9c0d186f7127a001a0d6c395026e25241768013035a0e6c3a9885f12920bb4009882502c61f3c095835d0362070e00385ab0a6a08940d141b192920bb400980a70ea6217c41281630f9e194c0b0849f0ce604a423385770b5614d4112846f0c0a021c14882730a7d068e17186be830b18e431281b10c99058e1b28b5f143a1c04369839a802706240b18395030a04dc32980130f9e142c42f875308aa20a419a81c306ba068c40a41c3872a061409b865300261f3c3a9885f0ab2142c22a8829066a07d41cc82b9152e1cc408a81a30ed1058e42f875302c620a41b1803d1049058e0c48185129218e4312885f0ea60d9432684bd02c606c41ae83670b52001c41286f30f9e1bdc05385d882c7142c0c48949073e067c31c864d097a08144a4862507320e7c31c864d10be0d94325830d030a1d4c37984c502c61bbc3e784330c2e0bcc36786a5065906164a486390c86217c3a9882506ae192c15b83651052193425e81c307320e7c1b3819f030a08163e58006838725242c985910c72189442f875305860b1c2f487cf0cb22b3401741a385be01b41294135889a169c43785ae825f113412240918122183206cc357066e090c161856517b6226c01f8a1d0df61c04113829f18ca10c2048c41106ae024412182c30aca0e7c0d681a3026a093c1268bdb01b200fc619829f0cfd0246339849f06ae18f425784a702560e54325858f0f9e22bc2bc85350a7a0f2c2fe809102520f8c09783630bae09120dfc4df048904a63e788af10520f8c3fb40278c3e0cf40b6868f01ba009c38e81290c7d017e02f86250c5218ac4098245117e279c41741a78946001a0bcc3950c7208ca0a5c1a7116605e440982f1048a096c18182c901d2052a0d3c8b302f20db40d3814b800e052c32841a79506204a0bcc8130896001c54188b2829716cc2cb8bf709b6187c40982f10606035c3c6412982521a0c12b813190ce09b2094c26f0b3a08fc0f3411f82fe001a083c339037d03460bc800680d30cac224880b081a047a025c09708d201a4202814b003e0f8c0944013820e0914009804b108618844008b610c8611dc05e406f909a090c0a2846708ea034464783e3040a) (ReplayFast.packedGroup 6 0x4bc4b741df825e077c14682de833320b40cc828085bf0b7c2208bf685bf0b7423384410b3215d449485830032005c1e183fc85bb16ac44484a51165077e25a81de859b06fc0ef42818892145c166882c80d30a0403485fb0bee163c25e8a8f02c620b4547817d07690a060a2823f8b56235a034c23f00d20cec19782dc847f161c22081450bfa081c3b782750daa03762c784bd12ad01a606e8069050216ac0a285870882163c46b84bd0c9e0d641038bf681bb03742d586a281bb17ec2fa85b70b1e12f40a2823f056615f40b180dd151e0b6a11fc5fb0bea08fc16f80dd81ba098216fc6b505bb16ac2c784bd028a16dc16e81590faa000441742db8fb6000441a423f8d6a16ac2c784bd028a0b6c11f815905bb10e41fa42db91d617e42fb8441028a0374185897f0a762a2a16cc06705ab066c0cc80a4859b058c0d742cb82ea0702163c3c90c050b062a9846a856f21340a2884e855b01ec0bd42a787c60a7e0df84888533182c29181bd0b5d0a2e2a98898850f037c25d42558efa129c04b406f9616212412a884d05f6013404b806f155509f60bd827d069d0a0e2508096850316ac4244277892e14840df884484d70524239425590721cec488884f0172025a0cac273085214241a5819502bd094e0a481b0849b0524425814903dd09160a98754839b16dc0d7416182a61422063c307060203ac179870280d701ac234807b018d0196032834d06a20ab40e683ed00ae08740b0817a839b081c25d82a70a220202032c15102a6037c0ec86830eaa019403f8309014a073423480c6846f03d407787548327064c0e04235870e05440ce423388ca0292118c28d040105860e685a282030584080417782c2139a0afc16102bd001e0bb800682f705ec00341bd837a001a0e6c1cd000d089e2258006843b1354003420789b2001a0dcc1b9000d06ee0dd800680f701ec003407f80fe001a07ac0f5000d072e0e58006838b071400341c7838e001a077c0ef000d05460a88006829f053c003416982d2001a0a9c153000d08163298684813b194c04e41f58ca6178a0f7c66f0489077e3338244838319ac12241b18cd209120d7c66d048906b627e824483570b3412241a58ae209120d1c38d0489066e1c1824483330e041224193872209120c2c505048905fe2b9824482fb0de4122417586fe09120b1c5d50489056e2e6824482b30c5c12241578cca09120a4c389048904fe33b8244827b0bc4287413b8c6204f209ac5d1088d04a61e087148207280422340e78aaa122a06dc3c910d903660168bda819707ec11840c186620302061c57703e902fe112854880e305b403840b38b561532055c2071361018e0318012812f004c4214087828a13d2042c02d1549020e0ba8006810313841224039894e004a016c039005a010e00984a70a6d00b601c812b00860d540038039005a0074225402d86aa001c016803880ef0db41224043870a091201cc355000e0d5c14580430c22020401c8835010a01dc0438097010605f204bc28b02a605443e380a500fe055408140878516184403d806705d2071413b8177018e055c21b8b38810b0a2c308835d06c6262c596824502a202140c2834b0856239c052817f00b6021a03bc2fb10f60d5c03b88e1058602041aa800700860a2c30880970f1a2ce4042842f02fd025e1ab83550102020c00340778102010c1aa800706ae0bec03b8083803a120203bc28b0c221e34174817d167205440428427014900e6003828b0c2204ac21a87c7012e020c03b8038812f0a2c30884350f8e01fc12282dd08e224841c4805b165a021e21b8283087600ea040c355000e0d5c14582fb083e10a41398509090a05443e3807f02060e4c040883502c60914041c141129102061aa800705160d5c20f8429090a1f1c03f8273008614240a8810301020714308805b08e60d74186883505f60e5419f852881030d54003828b06ae107c21484850f8e010c284815100fe11cc09580a50e9a04fc122820d0071010e1ab82748083010402186190e6d00b614581850c3a1a8c1c5802d0e3a03d4174407d830a0912016c0a50e9a249a00ec4a100271dbc4598395101a004c09b861d005a20a400e80830ab6087c42f8753072a22e455384190c762ee45ca8158802701f4406802d105222cc00982450c3a22e406587cf010216ac112828b0cba141c3984081901a00b441488b901961f3c29a88b280fb1d4c42f8083003a00b4414880d000e06ac03e87cf06aa0bc44598395178221545ca890d154a0ae41af840903d202042ad855f026e1bdc44185ab08de029c036808705b602462a88290810300b4414801d101a001c1aa8aa5121a039c06d885517821d4c42f8083035601f431388b30d1a14c410e85450b6e227c1ae801d035600b44148013048a217c3a984cd0da202cc550851280fb2aa41b0835f033100b604188b3002609141ca802d0712056c31083890516020427580be805b004c122808311660e240168789150e17644fe8335005e027c37f8731093a1004441402d89560072010c789176e203200ec8b30026091404b802d10520e2400e8577089a2b5c437866b05aa138436d8860803b004c122802d10520e5404b8083116604dc055801d083e0084115854f1812258c34e84df0a0613f427f80a500fa031c527806b125d00861ff88b90ea6)))) (q (q (q (ReplayFast.packedGroup 6 0x2b940524229830a1d72113c4bd01f105be0ac862281f303e40b741b182fe06c2014c1ab035a145c014421f84ae08220abc46d0102055c2328231161908460d587c10eea074619981d503a1082618983b483f3068c0d841e583aa07020e9c313038107360d681cc83a30b7c1b881ad0595043e199810e838306ac0be83b503820dc201ec02d007907160e98808832706b40c9407d875a0c2403e81d9014a01ec2348a4e829b053414b41b98a6e1e520cfc2c305e9065615481530e81060603e8309014905be08f814d80fa0c2417e414b827e0b04171410786620dcc0988c13105901de19984ee804f0b3c2d781ad09d1004e0098813004e235c03b8ad3116503c618981ab01e103e60e281b9020d01de07c801d00ed050e0e581bb020f01f405240f9909201dc45980f9004e235c0098179102500ae03d811f000e037c0a984e5060a00ac137853281f322cc424802711ae004c4098171116605f42a0845f038e041c07c40f187720ecc0cd837080ef03c403b413184ae0cc41d74077916621241898077004e235c009881302e2044c1b883a5022f054413e407780ee03c601c878f01e20eb422f810701f2081c10e819e820f293407a871c81f3034408f8153030103c61ae839504b6004c409802d10d61d7c0a4803d105d01de4248313116621242d8802711ae004c4098077076a07f415f817280ef0e840894027804e212400e88b301f21f540138849087201dc0a280390f1e03c4417814904a60b84239854f04cd03c60788013102603a40138849005a243207cc0131026051446a8027109210e403b802d15e60b0c0a5882f0292094c23985b701f22c0c2f740f989ae0a82078c027109200740138849087201dc11386510b2e16cc5fb8081050d02de06f80b701a9009e01384570591035606f82ad02f61604142834e809f037c02780b78396273202fc1bf119d009e45981e5094e009c2cb85b317ee22cc3c784a109ae07541e2404f8b3a037c1568172804f1a8c16986a308ae22cc0098497117e05bc027802706e2065410884d2809f089c32840279166009c5fb84a1081d009e22b827a80272f2c22b860d0f1e009c45980f901e21c7405b80131092190c24b88bf02de1a0c1b88130804f035402780b70c1a1e3c0098849004e1f545798339061607a408381d511aa017c12782b907720ebc0d5835d0c722ba445985e909a2192206ac60d0f1e004c06a8848820f004c424860d0f1e075419c897f029a004c424860d0f1e075419c8107075e0d741dc81ab016e009c3ea8af312fe0c2c0f488d500be013c1b9882f018a2ba412585b7042a0f9c27983fb0afd041e05b860d0f1e004c42480270faa2bcc4bf82b9020e013c009884906722cec185410792fe035619c8228816f004c424860d0f1e1ad40fc81d10c72004c424860d0f1e0ce40838581074a0e9c24d88b3117e27842c7826d06921c7407881170286035405b832683f318343c780131092170400983c91091074600988490c1a1e3c09f833903a20b541d841d1867207444ae41e58a5e22fa034c52300d2181a0d1c5b7000205620cfc47317ed060603f871c82e727340a880a4821f101c0dd81cb06e21a1a02dc1cb014900ee47588090149004e1ca86a30026096c01d814903c900ee1ca86a300260cbc347825b03f205240cf4013821e23541ca825b0d462f2c03e801306b20c3c15483090b5e029403d81c5000e047c50c81530e3a082402d803b00560f4a009c013021e235435181810faa05cc252888883030e5412d8013021e01f441788d503020d741a58273094204bc0d180010b6e06bc0d6808105f506061ca825b1796004c087807d105e2354253875f07320e6c15d801d0346288c48c81810c2a24ac37841a3825e05642e983c703622fdc0d18232821f0e5412d86a3021e20bc19781490d1e117c0cfc5150e39043e5e5886b0ebe1e1415483950d46096c03e85e700262f2c321830f0ef61f541618309014a01ec08781c5062e047c1ce800106ba16dc0f781b10a4e1372087c39504b601f418480a517961a8c3bd87d50586179c579830f0026129c321886b0ebe067c18b821b021e087c20984a10e950c260d18308862f01ec08f800701be054c38e820900b600ec21d849709ca0f4c15388be861f25fc35141a5834a0c7a184c15106990bf603d80a485f708cc5fb42f986ba06c2179c31300b100c60ea844900610bb60d581d500ce0b541db8893038306b40e042e385aa0b8a175c1ad15610ba60df81c080f30ca416683e4805701e4220843700560a5a079c20d056203ca172c2eb027e0eda171c159027e06c216fc17503560eda152c07f01ea047a0b2c4a9111904860068ba5054a2a5a082c7db111a235c2bc82df0fb622342ae88d7045e20d410a85bd020a18645a3410b8ab615942b187db111a04843ca8165042a08bc41a8b411032042c46288cd0b7904862b1888d11ae15943ed88b90ab626641d4812082cb156c2ac8563111a0594462849f0f290b7e0b2855c851b01ec03f858108be1f1c0a989cc8503054c3e3423f80c600b4330406f80de1f0a034ca7500d1077e1ac8062833301a42c784bd028a2a3c11f40dd80720622034c145025e0b740ef8163050212d410384e900d2037413a4069825e077c16e8281096a0514034846708ea0664018428183be17ec2fa82dd08ce) (ReplayFast.packedGroup 6 0x1410b40518dce15a431c875310be1ac434a861b019211ec084820f0d52015413240258d4e1b0c33f81b700aa1174162805d016a164c03a4003843215a4178800300a607b4127890b00a20094316836b0d8e1acc34486ad07e61c2c30d85eb0cb212cc27b40bb8c7210542c885bb0176017409d836b03b504262c98a8f055212f4152873081071f3c414885f0626105c1a1878902d604b4084808282cb013422483c905c20ed4534860282bb0d5403ec065000e01f404b815d00c6059453e415d812e20043ff881907a2050431c83ad08ce174c5c084ed0a4a045e103821d160101f60328417000e01f408b88b902ca054624b891681bf0a3415280df023e03bc3e3826f0665045e1898395022e04660b88284822f20a405b8117040e087443083ef063e16dc53d8ae8822f02dc189829d022e046416440b785620af405b8860823307a40fd890b01ae0aea07cc44908ce0f24170860a814f029c0b94083875e0dc408b8151040e08741f7834e80fb203424b8165101d0196003806502ba01f4041816680f305640978078810705bc0418835109e0bc4016830301ae03e4103812506960692041c16f01c6020c20b8119005a0c3c09b8097094a05da023c63b0ac600f434983610e321b7435485c9008d046608c809682ef04ac04b8823107a1d1c429802385e20214211890d05de2dec31d80230d021ae435d82fe82df0cec184818103b201ec14b832f0102081c143416780fa019454e809682bb0194003807d02ba0eb404b830f0282213c400811988ea04620aec07d012e0194194800701ba09d41a0880108ea0cec08c81bd010608b42964119822607640a8817b15c20a24123407d800e019403e410986ba1604261865b014e0464084407d86260e5412b80d505620af405b832f02ba0d2a032c00700ca059c03e8099812e0a9c575406b8356095c10f806b05a9019600381670132018c23a8065075a18fc1504063805a018a032c0dd00c9026604b83291002129c0c4814106760b840368467013208941ba826282cf001c1f58313072a090c16c825705620af408280b7065e05760898860816f081c05b414f829e0672003c28303760b4c003835082ab0b3c17140078942001a06dc39502e2036c0898155016e02ca003c007140d013e16580ef0e61001e02787cf000e25840ae88b70ea6217c066849b115e0596154831c82bb0564026813f05c20b1a027ca0b0942013a071c17f064d013e4068417000e023c027801b05e2038c2c782b1057a21840c2815d1106158c22d85ed0b6e05f40f7415d86362b0c11440e38676091c06a825105ca1cc40be8126809f05bc187400785a60a0c0dd8006802f0c840c84007800e05740278007002e038c1a8415d8b1e0ac415e834b151e131c43040d58676095c11c8246802f1a0c18e833b04ae091c055828f059e0f0c1398016800f001c18c83510b1e18e44f089d30c9220341ad84bd038e0352003c007009f0224047817902b9001e18c842902ca013c5368177096e0aa4071828d000e03bc07a842482cb0c8439a83e3063616f4159811b03ea2c8c11e80a4809f10a40b381e106ae059402743578852059c0f08355901a0bde252880685b30cec12b82c8855f0bdc11ccae1052d0786190873506360acc0f0416595b605920f0c3210e6a0f8c18d81f503c208e41e4828e82cf10a4194833b04ae091c14b828f15c200cc39a8251055e10940fa833b024e059c16c83a317dd0d4625088b8864f08b4193434b85620af459c434997c601ba16fc2df00350d1648083450d5d038e25480e281bf037c0bd4345920216e2090c83314761e4a009c121002503ce07980128093012400941f783ee004a065c0cb002508361068012867714d400940fd81fa004a072c0e50025082e1058012848f091c00943378b4e004a059c0b300250cce221801283f707ec009432f8d3e004a061c0c300250cb6196801281cf039c0094295852a004a195c60900250ca62b68012864f1e4400943238fee004a190c55500250c7639680128637171400943178b96004a026c04d00250c3e2cf8012847b08f400940ab8156004a05fc0bf00250c2e2378012860b132c00942fd88a2004a138c27100250bee3a1801285ef10f400942bd857a004a17ac57500250b961e7801285630ac400942e38a7a004a170c5ab00250b7e2bb801285b3177c00942d38c3a004a167c3cb00250a4e2bc801283e7004c2b6853504ae0cf413482d9076d06ee310801282d309bc0f9828e82ab06ec0e583710b0202940aa816905250b2e15482ba842f1aec10b869485930b2414b4217842e0bdc08842c980f605ca160c313022e08220b9c59d02e5045e08b8370853b0d742c08a3308d20a7215dc11f01a201fc0a98730855b01fc3a042a1846e0912142c11304fb07f41b881510b0209f213fc46d09e109ee2db8200810f021c40c426d867a095c1c7835d0b022414205426783aa05b419987db0592101a067ca85092e033a132c45d07c10176162805c82eb0dcc0ba41338266222a12dc4c10f49091608f80d100fe0912126c3ad0205063e0a9898a82eb1674132415f855e0272069c17504ae265c13f8213075e063c12684b901a6057a0b4c169069d07e60be813f03f1092e02b8444829705641e4814a80b706ec02d42338f9e05b4414423182c60ccc0ba88d305ca)) (q (ReplayFast.packedGroup 6 0x47424183eb072a078c014803506b6258201ac0030c4e1584266864d138a184c50580030436246418a85470442061c1ef836f0dbe1ba2014cadb12c1008e11d8002803f06ec00f80078046001c01a88190006012c01180fd0fb601340d5810f05b616dc00181ab021e20d41898aa906ba00a406f404d8006008c07e87db0096013c4708313018a028c41a40358096008c18980a300960c4c1ca80351892046441440358006012c0278023006a0c4c1ca80010b6e011c026811903560c4c039817d00510136001804f008e06ac00085b7101a2aa41ae82c1005300a40d740478006031440b80db116d00d6189839501fa016c3df4023837609d402580230626013c01a81a7009e0e5445b80550006090c1a18047105100d640b80350006090c3ff8343008f03140784023809601340118313072a011c02dc1190f9d013e17a80f880470c4c1ca81190045013602580030f7e0a4c3998313072a03e4023806b04ae0cec35787ff17f216fc2ad835d06d20dac076858f015605a4093874080970c6400383190942071c051800301fa1f3c4068753072a012c41488b7155230bc00080c50546061c05386d68097000c07e81c702560e542f382e107920bd413c80210ea620343e78561155230bc10d80010546061c2db860503f2116404986570a260aa425e804e808f0a4c12b833b066209845f7822b06f6016c098402380461f3a012c33b05260ac40aa402380060a4c12b833b0b3a05cc15482410fcd000e16981bb00060c340118025012e0cb402e8047009a2f8c037801d009604dc569876b10ee1f6c08582c3073e06a40d080d914ce19d437d82a3094a10c2026c0971002007417b80e70b59011e02e800300460cb4012809702560c34026804700960eb409b80c9005a01e4085876b10ee1f6c161819f073e07b40f580d90846060c61986910d861b340da808b0152088a03cc32d00f200fc016807d01721294429407d894a1f2203cc02d065a039c03c803f016a02e203cc4970fa10136400801d075a09ac026405d8006008c196802500ba01c4031834880e320640ef880080bb008c012805d00c602f202ec09710020a0c0a083ad0ba6013608b8072804b008c37280028047009404b827507a22b4c0128097153a00940118099004a011e00e80bc804b09d40018023004a02b400f805d008e2b4c026405d818201342688be515a9007e250801e80570ba440740258006008c0e9805d004a07241358181042621840e581fd01e6054c07f802a80bb0724135818104262c040798194804b0e540a18118804703740128023012e213c23b88008047008c02bca9d0386220a011c0250632000c13a80c1004611dc19080f900bd008e31c8625101a1de42688a8f0b1e12640114025804a01460288096804b0c640018025153a014a01ac1c906e60c4c19784731602087401a405381ba20340e48373062602dc239886100fa00d602b827d023e05ec14b803502a603fa012c3190006037402e805303920dcc01240538626037408c81c906e611cc1978b01043a014a02ec80d00ab07241b980b708e6218403e8053859e113c1254047845e0ca4191807106620f9442e832b05f62fa2012c321069611cc59c82cf05fa0b8c1a681fb0501008e190880f10ea1cd43b685b70cb213b4608874100430b9410682e2803f008445c400385a6000a00bc01f0201001e10583391425000e0dd80070006008c00b802500a620d445c8a83008e2f8a029c04b06b601340298737103e1f0405c883280a70d6c541804d812e014c02f4025802e008c0018007009a20d445c80e30b860094427404d800e01345698828809b0d6c541809701c620b40d581f300a9005e0118003082e001c02e804d1172005c210407585c20aba00bc04d106a22e400b8150809b018c1ad806f00ca11240268477105201541e482e103aa09fc305406595a6017e42f87530f9e033445b405d80ba22e4210824307d6041202ec02300c6000c02e8097150a207202ec023000611dc12b833b065220a402a833d062e09a41168067031901565f28a288047000c00387ff10061ccc40c8023008e20043c281370097013402a8078808f06ac0be81b1004b20b40e04023901a008c17b880d0ffe105c00b85ac8047000c40c81df100220342688023151e163c06a402381fa0f42001c00700ca000c03a8025067e025c011842100ba04dc1a280970082011c04180970096129c01680d9011a226c60a8361077e0ef4429874b01620fca025caab012d011e04b87c30f8a1f043e4887b182a0bbc5bd804680470c840118275075a012c0c0402380aa04dc04b80230082017c041c81f097e02e202fc321012e017c04183ad017603260378475020502ee04680b5892e218a041caeb012d008e02a8137012e105c15587c30f8a1cac3e0887b00450096001802480fb081c10e812502e2218203ac003000e20341e883ad00e6081c10e832f034a2c02039c2a906a60a94077874080bb013403c405582b204bc170828a80a701340a58078804b001c0e9400380fa000c04b802500c62aaa028c4a70b41009617b80968007001c03e815d0006108418981a6800b140408d80730365000e0ae800706260e5403e8065082e20a445c87cf110618e42b48165116e020c24e812b0ad2086431c82f10ea6217c45780bb000618b41b5802500a2) (ReplayFast.packedGroup 6 0x4018812f0e221d5437083bb0f4a1d040d182f9007900d600080050062009403180710e8200ce1d6807f054a0a5408b402580560014000803108ea200415b881d150a0eb41224019800204dc17082df06760894185803100660f0c09c80bf0c0a04bc01a8037004a006201bc00315c20f54148841f02bd00d60018005083a10a41ea809d00da07da019c00500060cec03080330122098a018c4a10057000404b4009801204ca014c14710061ccc40c83ab000a00dc3df401f82560012003c0030c26088433a400583760004003809700720f440dc8ad30002001c0218039012e0f4432a8005094a000c313877f0e4606e42ad80b90c760bbc00b8b7b0d021b9c24b83de802f000c5bd86810d9e1b2421180c708061ae409e80eb138e026a002c001000e007401c80f700ae001409782e108ce005c17a8601040e08740ad83f68037060418481e900f60c1200bc12f05c20bd42338337053206b42d7400780020952002c051000306ec00f800500b600040d581d08003000c00f8005000e0254000829f000e0b4c009c88d093a2312004c49d053e23140a288c28003007c02d8005002600240be80410036000440f87c1019a005a000c5e700020d6c541805e8003000c0d5820906e206b40d785b7000200d200dc33d05da090c0ea81ab006207fc12b835b076e0d74119890d01ae14a2004c0130006001c0ea81ab012a00ac0cd82d506e20024419815708da00ec0344009800600ac1ae801b06b62aa400480288057000c00d835b000e06ac04a802b008a208c41983c9008e00ec0df849d105500ee419816307d20bac01d404785c206bc3038081035a11b42318b0d032e0292022c003000216dc0d78081037e06b40598045111612744614045840211b423180a5008a12740cb89c0808b065c481402b801204ac108802995061f3a00dc39504f205f400181ab05e608243578371039a0002004c1d503560cf400d80091489004e0d58007100e05f4174802880230b3440740098356001c16a846d05ba0122002c01f000a00240088003002616fc12182d30055004e04382d311c20f2422482d303aa004c0f888348027011400140118012001400f8003002603142df86430ac2090c3138011064a005c1ad804b093a017200bc1d503e20132008c013048607c40084013800618e42b08627000e005c009835b13a6131452380470ece222c4398a6708661d6c3828ae90cb20f740c584f6808f274c2c781d500060f24224862700b213c41ae846d14222ba2009c0030c72075431388170792004c02780768027000c17084490ffe016400984f0802f000c31c864303aa189c1ca8047002e22dc07d81ce802f000c1ca84490792005c104831114ba09e2023c003102e112417083c9021e08243ff858100270ddc02380008013002400386730371002600380130011005e22483c9009e0822004c003000e001400b801f00120314056805500a60d6c02e40538626069c029405580820334189804d834e20a2004c009015a007c0ba88c3009a0c4c02a82bf03fa0dc40918501046901561ca8313022622da027c2e108920d741be837b0cb6011e236827a802f19cc3bf4009815a0014121801f0686075c09080471065001600f800500aa07541698009002e01bc0038067093a1f2200bc0030f7e019440c400985a6013c00b87db0d5e005c0ea80090f9d015600380050027120c4974005803e0154009805b03aa00143e8806b0d7901be13387db106a01ae19d826c80bb000c31c85bf0c4e2ba458a84c50c76028402e400580060b4c0ea800504ce1f6c41a838f06ba0972002c5e703aa001c1ca80670f9e044c0fe800506e1019e001806584920e3a02ec18b068d004e00f86af028a01541ca83c900b6075400988c5022622ba009c00303aa1abc22481450c4e004c3ed863909e202bc0e2405b800e015a02ac003003e013c2f387bf05a6206431c80ad03aa1d641ae838e809f005c3df401382da004a025c007111a214c3a380cd0f9100d60e3839500b500c6001825706760cf40e3838f05aa019c03d825f0aa2043200fc4a1003d005e0038017003500a624e880e803309c400c401785ce005a00fc007140d005e19d801b05be01d2009c2df067a006c173800305c20cec147855104c100460148002800f0b4c0038013002d001e0dd8003002e004400f803511c216fc003802b83e20b6a003c16d000d005e13a8011837600ac0088013803e0792003c003003e07540038293067a004a008c02b003e075400380310021004e0368ad90026005a018c0fd0146000c2f3806500531efc06287fe8023000c014809f0096007c003801108ce0bd45318031096a2a2a025c9ff116d00a600f80070e4a012c0088467089200a2025c8b716122a14419402b837600aa014c871033200a2015c01f0096001c027805503562b4c3bc849902fa00aa02ac5e70f122034070835b121a017c414833101a5013e003804f006a2c2457d8792809f007c02788b68097012c0038a4706b602b2026c8b708ee2c22025c01f000e13443c4880d01c20d6c01a805f121a041c4144035803e013a014c2d7066d007e00f80290ab9007e0dd8029003e001c01a804b02da133452380890942017c118813f04a500d60038029006a0fa2025c35b011100d60448a85011d00a61a8801f0376000c313800701fa))) (q (q (ReplayFast.packedGroup 5 0x20042f382050002001401580030c7216fc2ad80cf075a044c15c8b1507f217c2004c2d30022003400e8009002a00040028137001604bc00c81150292008a008c0010006003400e8009026e005401380950042004c000802b0012003400e8015026e009c005812f003200440208ad3008a006a010c9fb0009006e3e087c5031e00f2008c01d0ffe00443df4019861604e405f401580020014031807102a605841d680ef022e0342006c001001211d4400884f00620134006802b0002001408a81370086000c0008005005620e409b86270c72274c5238ad316f60eb4219811315d219642d7835d09da053a006c0310012005401c802480130b4c000802b006e007400680d7026e00240318027008e0004015802d00c604dc569801b060d002600081370012006401b804b0e8200841aa40098002000c01b801d001a04dc0198063004e0254004802b000a00b406b890d15a603d412d4033800204dc0068035006e00743ff87bf007600cc0248740806f000400684751002213c0188037009b00040028be3049900de000802b026e00dc021c027155500de015800500022b4c01b8236807300ac0008005103a213c40080d7150a243407a8134806b0b7c002800305c20cec1128abf0aa20a3a006c2d3000200ac09b800d003200c401a803903f601240258043004f001409782e1004e0cda025c001000600c409b8049025e189c04387bf0ac200ac00181fb04de0aa412981e7028e16dc10a81290a890126000806300e20aa201cc001005600d409b803100720834010803306aa010e0218047894a04ca021c001005604dc56982e1029a0b440c0403380020014106806300e200ca01cc02b000a00d400680310f8e1d04031802d15a600e40f48301044e271201cc00100562b4c09b812f05c2064c2d7814c806b0014000802b026e0034018847510020adc01a8755026a032c4758037025e09da01bc02b148e13441544035800200ac0108aaa8033001416f822506160cd4061825907850036169802b003200c401a800d006e00e401d87ff106a2b4c12d403b800204dc09782e1034600ec0214039805600c401c87bf0f8221ec54182a88073000409b812f05c21f0c40e8039034600ee23382f50c0100de0188037047e077c1544037800200ac0018005067e200415b87c3103a2a1461783ad156500d6000803503d208343aa87a5010a1d0201ac001005600640188137006a00dc010803b008b010c2528822808700040018137025e01141ae8aa90023000409b81a3025e201c24e8010807700040158137004201f201cc001000604dc09788010f862074271804480430b8417a8020806f) (ReplayFast.packedGroup 4 0xb4011802f01b20d74010800b1189008601a802110c616dc0df81ee805f000400e80050012003c01187d1001706fc005400f8002001c0078037006620d400c802e801f0064007401f803e067a015c0c7005500de569802a800b0eb40024035817200aa017c02f0009000e11080028067170c015403196f600aa014c2ef0055009e101802a804b108c0154023856a00aa010c3250005006e53c80048033125c01540178c4e000a00ac01f0369004e2ad8002802303a4015400f80060014015801f000200243138007005a108c0178041001e1af4462886305e2021448682ef16f618ec34080eb0d761a540ee8110801f00ac0028001003a0eb419d8009056a06fc53c82a9001608741038973001b01fc14a800e8017001453c82a9054a25ca003c007000a000400e83ad00e6045c0b0800c800f000c015800b0f7e20643998803000200242ad8627056a051c3c2892b0142152c14d889b0342001a006c0e505520ab414a400b800a0004004801d048600a419d83ad00e60aa408b829502c20ab2000c2d3000200ac018800b0f86200439d8839001211d4427804d0171002e16980010012213c23a88010062013400580030056000400282430e7620e42ad862715a618ec17783ad002e044c1ed81d905d629f2005c0010062002442784750486)) (q (ReplayFast.packedGroup 2 0x27cc06c889b00061bba002c019001200040098017001e00fc003802d004a008c00e8005043a081c00582c301b2007c44d835d0306008443b88c5186606fc36181ef002a16dc42d400b804a1f6c3e287d1163600a4018863b037e00ac00d81e90552003445040058002007400280090026005c007803f000e) (ReplayFast.packedGroup 1 0xdd82d30002001c01680090026005c007803f000a004401b8027060621dc3ed81ed0c2e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479550 : (runProg 6 (evenMask 217) (s2479550,get4 s2479550 0) p2479550).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h22 h28 h44 h50 h58 h60 h64 h93 h94 h106 h122 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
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
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479550 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4019,(R u1 Z5 1),(R u1 Z5 1)⟩,Z903,Z1867,Z2906⟩,⟨⟨Z291,Z4104,Z291,Z291⟩,Z1108,(R (R Z2142 u58 58) u170 170),Z3310⟩,⟨(R Z491 u106 106),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2415,Z3747⟩,⟨(R u7 Z710 7),Z1588,Z2700,Z3947⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4037,(R u1 Z38 1),(R u1 Z38 1)⟩,Z938,(R u101 Z1895 101),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R u71 Z331 71),Z4123,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1148 7),(R u60 (R u44 Z2235 44) 60),Z3352⟩,⟨Z535,(R Z1388 u89 89),Z2476,Z3868⟩,⟨Z761,Z1637,Z2788,Z3965⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4069,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z969,(R u101 Z1939 101),(R u57 Z3117 57)⟩,⟨⟨(R u71 Z368 71),Z4142,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1199,Z2335,Z3470⟩,⟨Z586,(R Z1443 u124 124),Z2601,Z3912⟩,⟨Z791,(R u37 (R u1 Z1678 1) 37),Z2813,Z3982⟩⟩,⟨⟨⟨Z181,(R Z4086 u106 106),Z181,Z181⟩,Z1018,Z2048,(R (R Z3236 u64 64) u191 191)⟩,⟨⟨Z453,Z4163,Z453,Z453⟩,Z1223,Z2371,Z3613⟩,⟨Z652,Z1559,(R u60 Z2656 60),(R Z3928 u50 50)⟩,⟨(R u65 Z840 65),Z1791,Z2855,(R Z4000 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4023,(R u65 Z19 65),(R u65 Z19 65)⟩,Z907,(R u37 Z1873 37),Z2910⟩,⟨⟨(R Z296 u69 69),(R Z4108 u50 50),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1118,(R (R (R Z2217 u105 105) u108 108) u123 123),(R Z3315 u124 124)⟩,⟨Z499,Z1328,Z2432,Z3756⟩,⟨(R u7 Z723 7),(R u93 Z1592 93),(R u101 Z2736 101),(R Z3951 u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4041 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,Z947,(R u101 Z1901 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u7 Z339 7),Z4129,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1165 71),(R u60 (R u44 Z2240 44) 60),Z3382⟩,⟨Z545,(R (R Z1393 u89 89) u123 123),Z2485,Z3898⟩,⟨Z772,Z1649,Z2793,Z3969⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4073 u50 50),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z992 u28 28) u148 148),(R u37 (R u7 Z1962 7) 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨Z387,(R Z4147 u50 50),Z387,Z387⟩,(R Z1203 u22 22),Z2342,Z3491⟩,⟨(R Z596 u108 108),(R (R u93 (R Z1494 u89 89) 93) u94 94),(R Z2619 u179 179),Z3916⟩,⟨Z797,(R Z1737 u50 50),Z2832,Z3987⟩⟩,⟨⟨⟨Z185,Z4090,Z185,Z185⟩,Z1022,Z2055,(R (R Z3259 u123 123) u125 125)⟩,⟨Z459,Z1227,(R Z2380 u106 106),Z3651⟩,⟨Z680,Z1571,(R u60 Z2667 60),Z3932⟩,⟨Z864,Z1817,Z2863,(R Z4005 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4027,(R u65 Z25 65),(R u65 Z25 65)⟩,Z914,(R u37 Z1882 37),(R u57 Z2922 57)⟩,⟨⟨(R u7 Z316 7),(R Z4114 u106 106),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1125,(R (R Z2221 u108 108) u123 123),Z3319⟩,⟨Z515,(R (R Z1363 u28 28) u155 155),Z2450,Z3773⟩,⟨(R u71 Z739 71),Z1598,Z2755,Z3955⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4045,(R u65 Z67 65),(R u65 Z67 65)⟩,Z954,(R u37 Z1908 37),(R u57 Z3012 57)⟩,⟨⟨(R u7 Z343 7),(R Z4133 u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1172 71),(R u37 Z2278 37),Z3388⟩,⟨Z557,Z1425,(R u57 Z2503 57),(R Z3902 u22 22)⟩,⟨Z778,(R Z1654 u94 94),Z2798,Z3973⟩⟩,⟨⟨⟨Z153,Z4078,Z153,Z153⟩,Z997,(R u101 (R u71 Z1988 71) 101),(R (R Z3208 u94 94) u125 125)⟩,⟨⟨(R u65 Z418 65),Z4152,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1212,Z2348,Z3545⟩,⟨(R u93 Z628 93),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R Z2642 u113 113) u123 123),Z3920⟩,⟨Z801,Z1757,Z2837,Z3991⟩⟩,⟨⟨⟨Z189,Z4094,Z189,Z189⟩,Z1056,Z2060,Z3293⟩,⟨Z469,(R u57 Z1239 57),Z2392,Z3666⟩,⟨Z687,(R Z1579 u29 29),Z2679,Z3938⟩,⟨(R (R Z889 u22 22) u50 50),(R u44 Z1836 44),(R (R Z2884 u64 64) u184 184),(R Z4009 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4032,(R u65 Z33 65),(R u65 Z33 65)⟩,Z922,(R u101 Z1889 101),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z321 71),Z4118,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1129,(R u44 Z2227 44),Z3324⟩,⟨Z525,Z1372,Z2465,Z3820⟩,⟨(R u71 Z748 71),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2780,Z3960⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4065,(R u65 Z71 65),(R u65 Z71 65)⟩,Z964,(R u101 Z1934 101),(R u57 Z3106 57)⟩,⟨⟨(R u71 Z362 71),(R Z4138 u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1182,(R u101 Z2317 101),Z3424⟩,⟨Z575,Z1432,Z2586,Z3906⟩,⟨Z785,(R Z1658 u94 94),Z2807,Z3978⟩⟩,⟨⟨⟨Z163,Z4082,Z163,Z163⟩,Z1008,Z2011,(R (R Z3232 u64 64) u191 191)⟩,⟨⟨Z443,(R Z4157 u50 50),Z443,Z443⟩,Z1219,Z2359,Z3609⟩,⟨(R u93 Z637 93),Z1516,Z2647,Z3924⟩,⟨Z806,(R Z1763 u106 106),Z2845,Z3995⟩⟩,⟨⟨⟨Z285,Z4100,Z285,Z285⟩,(R u93 Z1067 93),(R u57 Z2074 57),Z3300⟩,⟨Z480,(R u57 Z1251 57),Z2409,Z3690⟩,⟨(R Z701 u94 94),(R u93 Z1583 93),Z2689,Z3942⟩,⟨Z895,Z1850,Z2888,(R Z4013 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4020,(R u1 Z6 1),(R u1 Z6 1)⟩,Z904,(R Z1868 u108 108),Z2907⟩,⟨⟨Z292,(R Z4105 u106 106),Z292,Z292⟩,Z1109,Z2170,(R Z3311 u124 124)⟩,⟨(R Z492 u106 106),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2418,Z3752⟩,⟨(R u7 Z713 7),Z1589,(R u37 Z2703 37),Z3948⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4038,(R u1 Z43 1),(R u1 Z43 1)⟩,Z943,(R u101 Z1896 101),(R (R u122 (R Z2998 u106 106) 122) u124 124)⟩,⟨⟨(R u71 Z332 71),Z4124,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1149 7),(R u44 Z2236 44),Z3353⟩,⟨Z538,(R (R Z1389 u89 89) u123 123),(R Z2482 u108 108),Z3895⟩,⟨Z764,Z1639,Z2790,Z3966⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4070 u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z970,(R u101 Z1940 101),Z3158⟩,⟨⟨(R u71 Z369 71),Z4143,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1200,Z2336,Z3471⟩,⟨Z593,(R Z1444 u124 124),(R Z2615 u179 179),Z3913⟩,⟨Z794,(R u101 (R u65 Z1692 65) 101),Z2815,Z3984⟩⟩,⟨⟨⟨Z182,Z4087,Z182,Z182⟩,Z1019,Z2051,Z3247⟩,⟨⟨Z454,Z4164,Z454,Z454⟩,Z1224,Z2375,Z3635⟩,⟨Z665,Z1560,(R u60 Z2664 60),Z3929⟩,⟨(R u65 Z843 65),Z1799,Z2856,(R Z4002 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4024,(R u65 Z21 65),(R u65 Z21 65)⟩,Z908,(R u37 Z1874 37),Z2911⟩,⟨⟨(R u7 Z305 7),Z4110,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1121,(R (R Z2218 u105 105) u108 108),(R Z3316 u124 124)⟩,⟨Z503,(R (R Z1335 u89 89) u94 94),Z2434,Z3757⟩,⟨(R u7 Z725 7),(R u93 Z1594 93),(R u101 Z2742 101),Z3952⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4042,(R u65 Z64 65),(R u65 Z64 65)⟩,Z948,(R u101 (R Z1904 u69 69) 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u7 Z340 7),Z4130,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1167 71),(R u60 (R u44 Z2242 44) 60),Z3384⟩,⟨Z546,Z1421,(R Z2486 u108 108),Z3899⟩,⟨Z774,Z1650,Z2794,Z3970⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4074,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z994 u28 28) u148 148),(R u37 (R u7 Z1971 7) 37),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨⟨(R u1 Z389 1),Z4148,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1205 u22 22),Z2343,Z3495⟩,⟨(R Z597 u108 108),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R Z2620 u179 179),Z3917⟩,⟨Z798,Z1750,Z2833,Z3988⟩⟩,⟨⟨⟨Z186,(R Z4091 u50 50),Z186,Z186⟩,Z1050,Z2056,(R (R Z3260 u123 123) u125 125)⟩,⟨Z460,Z1228,(R Z2381 u106 106),Z3661⟩,⟨Z682,Z1572,Z2674,Z3935⟩,⟨Z866,Z1818,Z2869,(R Z4006 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4028 u50 50),(R u65 Z26 65),(R u65 Z26 65)⟩,Z916,(R u37 Z1883 37),(R u57 Z2923 57)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4115 u106 106),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1126 u94 94),(R (R Z2222 u105 105) u123 123),Z3321⟩,⟨Z520,(R (R Z1364 u28 28) u155 155),(R (R Z2459 u64 64) u176 176),Z3774⟩,⟨(R u71 Z742 71),Z1604,Z2767,Z3956⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4046,(R u65 Z68 65),(R u65 Z68 65)⟩,Z956,(R u37 Z1913 37),(R u57 Z3014 57)⟩,⟨⟨(R u7 Z344 7),(R (R Z4134 u50 50) u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1174 71),(R u37 Z2287 37),Z3390⟩,⟨(R u44 Z559 44),Z1426,(R Z2511 u50 50),Z3903⟩,⟨Z779,(R Z1655 u94 94),Z2799,(R Z3974 u50 50)⟩⟩,⟨⟨⟨Z157,Z4079,Z157,Z157⟩,Z999,(R u101 (R u71 Z1997 71) 101),Z3211⟩,⟨⟨(R u65 Z424 65),(R Z4153 u50 50),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1213,Z2349,Z3547⟩,⟨(R u93 Z631 93),(R (R u93 (R Z1499 u89 89) 93) u125 125),(R Z2643 u113 113),(R Z3921 u106 106)⟩,⟨Z802,(R Z1759 u106 106),Z2839,Z3992⟩⟩,⟨⟨⟨Z190,Z4095,Z190,Z190⟩,(R u93 Z1058 93),Z2061,Z3294⟩,⟨Z472,(R u57 Z1244 57),Z2394,Z3668⟩,⟨Z691,(R u93 Z1580 93),Z2683,Z3939⟩,⟨Z891,(R Z1841 u164 164),(R (R Z2885 u64 64) u184 184),(R Z4010 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4033,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z926,(R u101 Z1890 101),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R u71 Z322 71),Z4119,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1135 7),(R u60 (R u44 Z2229 44) 60),Z3327⟩,⟨Z526,Z1373,Z2469,Z3823⟩,⟨(R u71 Z751 71),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2781,(R Z3961 u22 22)⟩⟩,⟨⟨⟨Z87,Z4066,Z87,Z87⟩,Z966,(R u101 Z1936 101),(R u57 Z3110 57)⟩,⟨⟨(R u71 Z364 71),(R Z4139 u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1187,(R (R Z2325 u105 105) u125 125),Z3425⟩,⟨Z577,Z1434,(R u122 Z2587 122),Z3909⟩,⟨Z787,Z1659,Z2808,Z3979⟩⟩,⟨⟨⟨Z178,Z4083,Z178,Z178⟩,Z1011,Z2028,(R (R Z3233 u64 64) u191 191)⟩,⟨⟨Z446,Z4158,Z446,Z446⟩,Z1220,Z2365,Z3610⟩,⟨(R u93 Z641 93),Z1519,(R u60 Z2652 60),Z3925⟩,⟨Z811,Z1765,Z2847,Z3997⟩⟩,⟨⟨⟨Z287,Z4101,Z287,Z287⟩,Z1103,(R u57 Z2083 57),Z3304⟩,⟨Z483,Z1288,Z2411,Z3691⟩,⟨(R Z702 u94 94),Z1584,Z2692,Z3943⟩,⟨Z897,Z1854,Z2889,(R Z4015 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4021,(R u1 Z15 1),(R u1 Z15 1)⟩,Z905,(R Z1869 u108 108),Z2908⟩,⟨⟨Z293,Z4106,Z293,Z293⟩,Z1112,Z2188,(R Z3312 u124 124)⟩,⟨Z493,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2420,Z3753⟩,⟨(R u7 Z714 7),(R u93 Z1590 93),(R u37 Z2706 37),Z3949⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4039,(R u1 Z44 1),(R u1 Z44 1)⟩,Z944,(R u101 Z1898 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4125,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1161 71),(R u60 (R u44 Z2237 44) 60),Z3359⟩,⟨Z540,(R (R Z1390 u89 89) u123 123),(R Z2483 u108 108),Z3896⟩,⟨Z768,Z1641,Z2791,Z3967⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4071,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z971,Z1957,Z3166⟩,⟨⟨(R u71 Z370 71),Z4145,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1201,Z2339,Z3472⟩,⟨(R Z594 u108 108),(R Z1446 u124 124),(R Z2616 u179 179),Z3914⟩,⟨Z795,(R u101 (R u65 Z1698 65) 101),Z2824,Z3985⟩⟩,⟨⟨⟨Z183,Z4088,Z183,Z183⟩,Z1020,Z2053,Z3257⟩,⟨⟨Z456,Z4167,Z456,Z456⟩,Z1225,(R Z2376 u106 106),Z3644⟩,⟨Z668,Z1562,(R u60 Z2665 60),Z3930⟩,⟨(R u65 Z849 65),Z1813,Z2858,(R Z4003 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4025 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,Z909,(R u37 Z1879 37),(R u57 Z2919 57)⟩,⟨⟨(R u7 Z306 7),Z4112,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1123 u94 94),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3317⟩,⟨Z509,Z1341,Z2435,Z3767⟩,⟨(R u71 Z733 71),(R u93 Z1595 93),(R (R Z2748 u113 113) u125 125),Z3953⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4043,(R u65 Z65 65),(R u65 Z65 65)⟩,Z950,Z1905,(R u57 Z3010 57)⟩,⟨⟨(R u7 Z341 7),Z4131,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1169 71),(R u60 (R u44 Z2243 44) 60),Z3385⟩,⟨Z548,Z1422,(R Z2487 u108 108),Z3900⟩,⟨Z775,Z1652,Z2795,(R Z3971 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4075,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z995 u28 28) u148 148),(R u37 (R u7 Z1973 7) 37),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨⟨(R u1 Z396 1),Z4149,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1209,Z2345,Z3500⟩,⟨(R Z598 u108 108),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z2639,Z3918⟩,⟨Z799,Z1751,Z2834,Z3989⟩⟩,⟨⟨⟨Z187,(R Z4092 u50 50),Z187,Z187⟩,(R u93 Z1051 93),Z2057,(R Z3262 u123 123)⟩,⟨Z462,Z1229,Z2382,Z3663⟩,⟨Z683,(R Z1574 u29 29),Z2676,Z3936⟩,⟨Z878,Z1825,(R (R Z2880 u64 64) u184 184),(R Z4007 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4029,(R u65 Z31 65),(R u65 Z31 65)⟩,Z917,(R u37 Z1885 37),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z319 71),Z4116,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1127 u94 94),(R u44 Z2224 44),Z3322⟩,⟨Z522,(R (R Z1365 u28 28) u155 155),Z2463,Z3813⟩,⟨(R u71 Z745 71),Z1606,(R (R Z2776 u22 22) u50 50),Z3958⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4048,(R u65 Z69 65),(R u65 Z69 65)⟩,Z958,(R u101 Z1932 101),(R u57 Z3015 57)⟩,⟨⟨(R Z360 u136 136),(R Z4135 u106 106),(R Z360 u136 136),(R Z360 u136 136)⟩,(R u71 Z1175 71),(R u101 Z2304 101),Z3412⟩,⟨(R u44 Z564 44),Z1428,(R u122 Z2581 122),Z3904⟩,⟨Z780,(R Z1656 u94 94),Z2800,Z3975⟩⟩,⟨⟨⟨Z160,Z4080,Z160,Z160⟩,Z1001,(R u101 (R u71 Z1999 71) 101),Z3226⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z4154 u50 50),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1215,Z2351,Z3548⟩,⟨Z632,Z1512,(R (R Z2644 u113 113) u123 123),(R Z3922 u106 106)⟩,⟨Z803,(R Z1760 u106 106),Z2841,(R Z3993 u50 50)⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u22 22),Z4096,(R (R Z272 u5 5) u22 22),(R (R Z272 u5 5) u22 22)⟩,(R u93 Z1060 93),(R u57 Z2067 57),Z3298⟩,⟨Z477,(R u57 Z1245 57),Z2401,Z3670⟩,⟨Z696,(R u93 Z1581 93),Z2685,Z3940⟩,⟨Z892,Z1845,Z2886,(R (R Z4011 u22 22) u50 50)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4035,Z35,Z35⟩,Z932,(R u101 Z1891 101),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R u71 Z327 71),(R Z4120 u50 50),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1139 7),(R u60 (R u44 Z2231 44) 60),Z3328⟩,⟨Z529,Z1375,Z2471,Z3854⟩,⟨Z754,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2783,Z3962⟩⟩,⟨⟨⟨Z88,Z4067,Z88,Z88⟩,Z967,(R u101 Z1937 101),(R u57 Z3111 57)⟩,⟨⟨(R u71 Z365 71),Z4140,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1189,Z2329,Z3427⟩,⟨Z578,Z1437,(R Z2590 u113 113),Z3910⟩,⟨Z788,(R u37 (R u1 Z1666 1) 37),Z2810,(R Z3980 u22 22)⟩⟩,⟨⟨⟨Z179,Z4084,Z179,Z179⟩,Z1016,Z2030,(R (R Z3234 u64 64) u191 191)⟩,⟨⟨Z450,Z4160,Z450,Z450⟩,Z1221,Z2369,Z3611⟩,⟨(R u93 Z644 93),Z1553,Z2654,Z3926⟩,⟨(R u1 Z814 1),Z1773,Z2850,Z3998⟩⟩,⟨⟨⟨Z289,Z4102,Z289,Z289⟩,Z1105,Z2124,Z3305⟩,⟨(R Z489 u106 106),Z1296,Z2412,Z3696⟩,⟨(R Z703 u94 94),Z1585,(R Z2697 u124 124),Z3945⟩,⟨Z901,(R Z1865 u108 108),Z2892,(R Z4016 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4022,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z906,(R Z1870 u108 108),Z2909⟩,⟨⟨(R Z295 u69 69),Z4107,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1115,Z2214,(R Z3313 u124 124)⟩,⟨Z496,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2430,Z3754⟩,⟨(R u7 Z722 7),(R u93 Z1591 93),(R u101 Z2729 101),Z3950⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4040,(R u1 Z45 1),(R u1 Z45 1)⟩,Z945,(R u101 Z1899 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z334,Z4128,Z334,Z334⟩,(R u71 Z1163 71),(R u60 (R u44 Z2239 44) 60),Z3375⟩,⟨Z541,(R (R Z1391 u89 89) u123 123),(R Z2484 u108 108),Z3897⟩,⟨Z770,Z1642,Z2792,Z3968⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4072,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z982,Z1958,Z3178⟩,⟨⟨Z386,Z4146,Z386,Z386⟩,Z1202,Z2341,Z3488⟩,⟨(R Z595 u108 108),(R u93 Z1487 93),(R Z2618 u179 179),Z3915⟩,⟨Z796,(R Z1735 u50 50),Z2829,Z3986⟩⟩,⟨⟨⟨Z184,Z4089,Z184,Z184⟩,Z1021,Z2054,(R (R Z3258 u123 123) u125 125)⟩,⟨Z457,Z1226,(R Z2378 u106 106),Z3645⟩,⟨Z679,Z1563,Z2666,Z3931⟩,⟨(R (R Z859 u89 89) u113 113),Z1814,Z2859,(R Z4004 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4026,(R u65 Z23 65),(R u65 Z23 65)⟩,Z912,(R u37 Z1880 37),(R u57 Z2920 57)⟩,⟨⟨(R u7 Z315 7),Z4113,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1124 u94 94),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3318⟩,⟨Z512,(R (R Z1362 u28 28) u155 155),Z2439,Z3769⟩,⟨(R u71 Z736 71),Z1597,Z2753,(R Z3954 u50 50)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4044 u50 50),(R u65 Z66 65),(R u65 Z66 65)⟩,Z952,(R u37 Z1907 37),(R u57 Z3011 57)⟩,⟨⟨(R u7 Z342 7),(R Z4132 u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1171 71),Z2276,Z3386⟩,⟨(R u44 Z553 44),Z1423,(R u57 Z2499 57),(R Z3901 u22 22)⟩,⟨Z777,(R Z1653 u94 94),Z2797,Z3972⟩⟩,⟨⟨⟨Z141,Z4077,Z141,Z141⟩,(R (R Z996 u28 28) u148 148),(R u37 (R u7 Z1974 7) 37),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨⟨(R u65 Z415 65),Z4151,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1210,Z2346,Z3501⟩,⟨Z626,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z2641 u113 113) u123 123),Z3919⟩,⟨Z800,Z1754,Z2836,(R Z3990 u106 106)⟩⟩,⟨⟨⟨Z188,Z4093,Z188,Z188⟩,(R u93 Z1054 93),Z2059,(R (R Z3263 u123 123) u125 125)⟩,⟨Z467,Z1233,Z2388,Z3665⟩,⟨Z685,(R Z1577 u29 29),Z2677,Z3937⟩,⟨(R (R Z887 u22 22) u50 50),(R u44 Z1827 44),(R (R Z2881 u64 64) u184 184),(R (R Z4008 u22 22) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4030,(R u65 Z32 65),(R u65 Z32 65)⟩,Z919,(R u37 (R Z1888 u5 5) 37),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z320 71),Z4117,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1128 u94 94),(R u60 (R u44 Z2226 44) 60),Z3323⟩,⟨Z523,(R (R Z1366 u28 28) u155 155),Z2464,Z3816⟩,⟨(R u71 Z746 71),Z1608,(R (R Z2778 u22 22) u50 50),Z3959⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4049,(R u65 Z70 65),(R u65 Z70 65)⟩,Z961,(R u101 Z1933 101),(R u60 (R u44 Z3060 44) 60)⟩,⟨⟨(R u71 Z361 71),(R Z4136 u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1177,(R u101 Z2311 101),Z3415⟩,⟨(R (R Z567 u28 28) u140 140),Z1431,(R u122 Z2584 122),Z3905⟩,⟨Z781,Z1657,Z2806,Z3976⟩⟩,⟨⟨⟨Z161,Z4081,Z161,Z161⟩,Z1002,(R u101 (R u71 Z2000 71) 101),Z3231⟩,⟨⟨Z440,(R Z4156 u50 50),Z440,Z440⟩,Z1217,Z2358,Z3608⟩,⟨(R u93 Z635 93),Z1513,(R (R Z2646 u113 113) u123 123),Z3923⟩,⟨Z804,(R Z1762 u106 106),Z2843,Z3994⟩⟩,⟨⟨⟨Z284,Z4099,Z284,Z284⟩,(R u93 Z1064 93),(R u57 Z2070 57),Z3299⟩,⟨Z478,(R u57 Z1250 57),Z2404,Z3689⟩,⟨(R Z699 u94 94),(R u93 Z1582 93),Z2686,(R Z3941 u22 22)⟩,⟨Z894,Z1848,Z2887,(R Z4012 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4036,(R u1 Z37 1),(R u1 Z37 1)⟩,Z935,(R u101 Z1892 101),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R u71 Z328 71),(R Z4121 u50 50),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1146 7),(R u60 (R u44 Z2233 44) 60),Z3351⟩,⟨Z531,Z1384,Z2475,Z3866⟩,⟨Z758,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2786,Z3963⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4068,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z968,(R u101 Z1938 101),(R u57 Z3116 57)⟩,⟨⟨(R u71 Z366 71),(R Z4141 u50 50),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1191,Z2332,Z3469⟩,⟨Z580,(R Z1442 u124 124),Z2594,Z3911⟩,⟨Z790,(R u37 (R u1 Z1672 1) 37),Z2811,Z3981⟩⟩,⟨⟨⟨Z180,(R Z4085 u106 106),Z180,Z180⟩,Z1017,Z2033,(R (R Z3235 u64 64) u191 191)⟩,⟨⟨Z452,Z4161,Z452,Z452⟩,Z1222,Z2370,Z3612⟩,⟨(R Z647 u69 69),Z1558,(R u60 Z2655 60),(R Z3927 u50 50)⟩,⟨(R u1 Z821 1),Z1787,Z2853,(R Z3999 u22 22)⟩⟩,⟨⟨⟨Z290,Z4103,Z290,Z290⟩,Z1106,(R u44 Z2130 44),Z3306⟩,⟨(R Z490 u106 106),Z1305,Z2414,Z3746⟩,⟨(R Z704 u94 94),Z1586,(R Z2699 u124 124),Z3946⟩,⟨Z902,(R Z1866 u108 108),Z2901,Z4017⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479550 ok2479550)
