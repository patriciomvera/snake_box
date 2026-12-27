import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2480542 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 117661971955796) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 792728653582860428) (lf 134154714497220) (lf 17114816731)) (node (lf 1433759) (lf 1098979476296319140) (lf 69825364451415) (lf 3162443)) (node (lf 990879889489084556) (lf 140200686117047) (lf 9076870067985174806694) (lf 98966515908636)) (node (lf 95119098552453) (lf 1044945627757707400) (lf 16040927409) (lf 12214460470))) (node (node (lf 4630683653) (lf 11745452199) (lf 794711) (lf 9445881521099734106302)) (node (lf 1204243) (lf 9076653869361651826838) (lf 53332690051105) (lf 3187075)) (node (lf 14966579351) (lf 1153027620231119024) (lf 128108608430249) (lf 98967321215016)) (node (lf 56628540153895) (lf 1925315) (lf 974899) (lf 15033172026))) (node (node (lf 1122313) (lf 11879702697) (lf 16846135515) (lf 3293443)) (node (lf 47832447000599) (lf 4501284809600976371738) (lf 7181475939) (lf 1105999)) (node (lf 123705863938193) (lf 55530236715013) (lf 9224444023324234498218) (lf 100067101294636)) (node (lf 8486322024707295297670) (lf 1712335) (lf 2056403) (lf 1597519))) (node (node (lf 95118293082253) (lf 3959873587) (lf 105180088500219139439820828) (lf 3277083)) (node (lf 828750302635278472) (lf 434205) (lf 9003074085041039229092) (lf 100065759117336)) (node (lf 1351717) (lf 1630279) (lf 69826438324271) (lf 12080144436)) (node (lf 8560118009301034107016) (lf 6107619411) (lf 8523800631) (lf 116561655005256)))) (node (node (node (node (lf 1597573) (lf 139652204838996) (lf 1597573) (lf 1597573)) (lf 1062944631225090188) (lf 52232641470487) (lf 69827243663455)) (node (lf 1187857) (lf 279253416822489110) (lf 140202833862875) (lf 3293515)) (node (lf 1302559) (lf 140200551833759) (lf 57731273498665) (lf 10469531676)) (node (lf 125905424130181) (lf 876621) (lf 17248919729) (lf 123157516910646))) (node (node (lf 13221568645) (lf 16040583343) (lf 794709) (lf 9408965512754617893054)) (node (lf 3025491222364862709779) (lf 101717107974297) (lf 123710025113761) (lf 10470088732)) (node (lf 53330676293649) (lf 1153027619828400288) (lf 15638012073) (lf 11274838056)) (node (lf 88859811084653856798556166) (lf 14027432133) (lf 811059) (lf 12885450816))) (node (node (lf 79791760533807327459983364) (lf 11879686313) (lf 14967070875) (lf 3211535)) (node (lf 100615985504407) (lf 532539) (lf 15504023779) (lf 14362001415)) (node (lf 123708011454617) (lf 117111747322053) (lf 7315693645) (lf 109962706092076)) (node (lf 468400752277372936) (lf 123709085556937) (lf 1728691) (lf 14362001475))) (node (node (lf 918828891648401540) (lf 3959840787) (lf 123709890928845) (lf 3309863)) (node (lf 828750302635278472) (lf 69823350956091) (lf 9003074085041038983332) (lf 13087473688)) (node (lf 55528357437477) (lf 7896134315035445444742) (lf 17114718443) (lf 13893009460)) (node (lf 129204361732267) (lf 14698586323) (lf 17114783975) (lf 139651399532616)))) (node (node (node (node (lf 1597587) (lf 139652339056726) (lf 1597587) (lf 1597587)) (lf 7449468971) (lf 1108007568553951382) (lf 572024230268092478)) (node (lf 10805715085) (lf 531458844581478422) (lf 140202833862815) (lf 3244381)) (node (lf 10805829787) (lf 4362592305) (lf 7047258153) (lf 13892812828)) (node (lf 125906229436549) (lf 12175328519692063703106) (lf 1153052362330144976) (lf 12885426234))) (node (node (lf 73735) (lf 35737416622121) (lf 696345) (lf 17248821441)) (node (lf 945853788618670227) (lf 106115288703145) (lf 1153045214564942032) (lf 12214255623)) (node (lf 123705863954589) (lf 811075) (lf 7181459499) (lf 13892911144)) (node (lf 100617059377319) (lf 15906480325) (lf 2007267) (lf 13893107776))) (node (node (lf 110512261111941) (lf 106114751733905) (lf 1810525) (lf 3326223)) (node (lf 118208171532435) (lf 483373) (lf 15504007331) (lf 15301640199)) (node (lf 2617548835) (lf 125907571875973) (lf 130307900350637) (lf 117659287601196)) (node (lf 128104447402149) (lf 14027432081) (lf 16443416757) (lf 15301640259))) (node (node (lf 647199) (lf 12282388643) (lf 1008927827197329612) (lf 3326251)) (node (lf 10404369013426501156891) (lf 69823350956079) (lf 4353927054535982596134) (lf 116558433779736)) (node (lf 88253503491431971867082756) (lf 40136939708425) (lf 140203773485287) (lf 125356405981236)) (node (lf 1417261) (lf 14698569875) (lf 16577781943) (lf 14362992726)))) (node (node (node (node (lf 1409359877) (lf 126459138850916) (lf 1409359877) (lf 1409359877)) (lf 11879702699) (lf 6510272597) (lf 140204578693311)) (node (lf 14026940553) (lf 7010591510958326464662) (lf 9371954918371161129118) (lf 3260783)) (node (lf 10671579287) (lf 141300197744817) (lf 128108608659657) (lf 125354795368476)) (node (lf 1368103) (lf 1925325) (lf 1153052362061512880) (lf 647226))) (node (node (lf 1122439) (lf 97318524526761) (lf 6376104027) (lf 3195139)) (node (lf 83418980732527781374738436) (lf 864792845495992488) (lf 1153045214564843680) (lf 12886007872)) (node (lf 88521223381137) (lf 1859779) (lf 15906726059) (lf 125355600674856)) (node (lf 127005875298467) (lf 1695823) (lf 2023651) (lf 125357211287616))) (node (node (lf 110512261243017) (lf 1466419) (lf 6510321741) (lf 3326231)) (node (lf 7896026205551422750854) (lf 532525) (lf 486445941139456036) (lf 85772107743256)) (node (lf 15235063971) (lf 125908377182341) (lf 130307497500845) (lf 139649520484396)) (node (lf 8560118009301034123428) (lf 15101206673) (lf 974935) (lf 17046683715))) (node (node (lf 1302673) (lf 29140413874196) (lf 1826911) (lf 3227973)) (node (lf 1286173) (lf 69823216705583) (lf 9076870068535266394278) (lf 126454038577176)) (node (lf 99517413499043) (lf 114912455598217) (lf 16040960209) (lf 105565330604086)) (node (lf 130304007577771) (lf 51132995510293) (lf 1007675) (lf 15302516836))))) (node (node (node (node (node (lf 1106053) (lf 123159530176596) (lf 1106053) (lf 1106053)) (lf 1062946280693907620) (lf 1098999269653364932) (lf 139654822969562)) (node (lf 1695903) (lf 134152566751396) (lf 69825364418591) (lf 3195211)) (node (lf 120957017759898) (lf 140200686117039) (lf 1908841) (lf 100066027552796)) (node (lf 125905692598437) (lf 1044949476249747592) (lf 16040730801) (lf 13893025846))) (node (node (lf 4630814725) (lf 12819226795) (lf 712777) (lf 9445881521099733975230)) (node (lf 1543675923) (lf 9076653868811560468630) (lf 436900847076114464) (lf 3219847)) (node (lf 14966841503) (lf 1153027620231119008) (lf 15638241481) (lf 100066832859176)) (node (lf 56628540137507) (lf 1925339) (lf 1007715) (lf 15301640250))) (node (node (lf 22541666164741) (lf 12953460911) (lf 14832853147) (lf 3326211)) (node (lf 84023517438318590189256710) (lf 4362559541) (lf 6778806307) (lf 1695879)) (node (lf 123708011454621) (lf 55531042021381) (lf 1941613) (lf 11543199788)) (node (lf 1384489) (lf 1695943) (lf 2056371) (lf 1695939))) (node (node (lf 95118293049477) (lf 3691405347) (lf 123709890978005) (lf 3277089)) (node (lf 87971199107208) (lf 368669) (lf 8707908163813707907236) (lf 10201022488)) (node (lf 24741763391523) (lf 56630687899719) (lf 69826438291503) (lf 13087703092)) (node (lf 10994736874783114616866) (lf 5839151123) (lf 7986798679) (lf 117661166649416)))) (node (node (node (node (lf 1204359) (lf 123159664394326) (lf 1204359) (lf 1204359)) (lf 1062946280693858444) (lf 52232641372183) (lf 572024230805094494)) (node (lf 3288473609) (lf 531458844581576742) (lf 123710025195679) (lf 3342667)) (node (lf 2080595991) (lf 1144019871287591070) (lf 7047274537) (lf 13087506460)) (node (lf 99517413499013) (lf 745551) (lf 15906513073) (lf 125356540198966))) (node (node (lf 11074117765) (lf 8781505959783715651750) (lf 6510256153) (lf 17249067233)) (node (lf 10403111059) (lf 106115288719529) (lf 141302345474257) (lf 11275395112)) (node (lf 87046200935750735069642768) (lf 565315) (lf 1049465172316979368) (lf 13087604776)) (node (lf 88859811120685952352403462) (lf 14832771277) (lf 549504032302579762) (lf 13087801408))) (node (node (lf 84122371432581) (lf 106114751766673) (lf 14698569883) (lf 3244303)) (node (lf 118208171548823) (lf 3959857197) (lf 15772459235) (lf 14362402902)) (node (lf 123708011454609) (lf 125907840344261) (lf 7315693613) (lf 11543371820)) (node (lf 468400752277356552) (lf 14027432137) (lf 9224480056518695862450) (lf 14362894422))) (node (node (lf 918828892453707908) (lf 12282405043) (lf 123709890928797) (lf 3326247)) (node (lf 101165808427144) (lf 35738356211759) (lf 1892455) (lf 109961363914776)) (node (lf 55528894308389) (lf 8486430125394151096454) (lf 17114718439) (lf 116560312827956)) (node (lf 129204227498147) (lf 14295916691) (lf 17114783959) (lf 14227767375)))) (node (node (node (node (lf 1597603) (lf 125359358771296) (lf 1597603) (lf 1597603)) (lf 4228243495) (lf 1108003719927611542) (lf 572022031244836926)) (node (lf 11879456909) (lf 105015777091751) (lf 140202699612375) (lf 3277151)) (node (lf 10805829783) (lf 35738289045536) (lf 57731139051561) (lf 116558702215196)) (node (lf 6641602578041397330052) (lf 1695949) (lf 1153052362330144944) (lf 548922))) (node (node (lf 188423) (lf 26941055115281) (lf 794697) (lf 141304291655872)) (node (lf 29138736029715) (lf 106115288703129) (lf 1013431976714698912) (lf 12214919222)) (node (lf 106113677910169) (lf 1614019) (lf 16040960235) (lf 116559507521576)) (node (lf 127005338443943) (lf 13758931085) (lf 2007251) (lf 116561118134336))) (node (node (lf 92919001391241) (lf 12953460905) (lf 6510321755) (lf 3178773)) (node (lf 118209782145171) (lf 483357) (lf 15772442787) (lf 15301927012)) (node (lf 3615787041520735256611) (lf 125908377247941) (lf 15906676941) (lf 123156845821996)) (node (lf 97318121824393) (lf 15101206729) (lf 2023543) (lf 15302418532))) (node (node (lf 647215) (lf 12282388627) (lf 1008927827197329564) (lf 3309873)) (node (lf 87421711769747) (lf 34638576148527) (lf 4353900032388126785574) (lf 117657945423896)) (node (lf 95119098552483) (lf 114912455614661) (lf 9372022478413690945710) (lf 126455917625396)) (node (lf 3288703013) (lf 1744981) (lf 16577650871) (lf 15033172047)))) (node (node (node (node (lf 2483101701) (lf 139653278580836) (lf 2483101701) (lf 2483101701)) (lf 11879702695) (lf 5839167561) (lf 140204310257855)) (node (lf 11879587985) (lf 9076653869361651925158) (lf 9371950412022486253726) (lf 3285391)) (node (lf 12819095707) (lf 141300197744801) (lf 128108608659625) (lf 126454307012636)) (node (lf 30239321546787) (lf 1794255) (lf 1153051262549885104) (lf 1695802))) (node (node (lf 1237127) (lf 106114751783085) (lf 6376087579) (lf 3227907)) (node (lf 1237015) (lf 833265998702641304) (lf 1153045214430625952) (lf 1597575)) (node (lf 106113677893785) (lf 1613893) (lf 16040943843) (lf 126455112319016)) (node (lf 127005875364007) (lf 647239) (lf 2023635) (lf 126456722931776))) (node (node (lf 6198790635083801870468) (lf 3691421747) (lf 6510321693) (lf 3162395)) (node (lf 1253401) (lf 532509) (lf 468429893160960036) (lf 92369177608216)) (node (lf 11476983971) (lf 7822338331541218279556) (lf 1067481769849749676) (lf 100067638165556)) (node (lf 8560081976655523119240) (lf 8265082710607389065360) (lf 974903) (lf 17047249022))) (node (node (lf 1433745) (lf 101167217918116) (lf 69825498701915) (lf 3211591)) (node (lf 121506840682651) (lf 69823216705567) (lf 8781695141208057757862) (lf 139648178307096)) (node (lf 125905692565667) (lf 1044949476249747652) (lf 16040960177) (lf 12214362166)) (node (lf 95119232770189) (lf 1098999269653364932) (lf 8523833435) (lf 15436734566))))) (node (node (node (node (node (lf 1204357) (lf 125358553464916) (lf 1204357) (lf 1204357)) (lf 8707655931444491223180) (lf 134155184283844) (lf 8188166236)) (node (lf 1695919) (lf 134152768102564) (lf 105784551419033653416149022) (lf 3244363)) (node (lf 120956816408716) (lf 140200686117023) (lf 7047274597) (lf 10469457948)) (node (lf 99517145063557) (lf 1044949476249731208) (lf 17248919785) (lf 116560447045686))) (node (node (lf 9463472261) (lf 12819226791) (lf 712729) (lf 9445881521099197104318)) (node (lf 1812127763) (lf 106115288719541) (lf 123710025212113) (lf 10201653272)) (node (lf 1318945) (lf 1153027620231053472) (lf 15638241449) (lf 11274764328)) (node (lf 56628540203047) (lf 1053962173398220994) (lf 1007667) (lf 15435874362))) (node (node (lf 40134926016521) (lf 106114751766697) (lf 14967070931) (lf 3350935)) (node (lf 100615582834835) (lf 4362559533) (lf 7181492323) (lf 14227767303)) (node (lf 106113677861009) (lf 97926090784102505085681668) (lf 7315742821) (lf 105564659515436)) (node (lf 468400752277372964) (lf 1827023) (lf 1859795) (lf 14227767363))) (node (node (lf 112711552966797) (lf 3691405331) (lf 123709890977949) (lf 3309861)) (node (lf 101165808427158) (lf 1564735) (lf 9003056068993060733092) (lf 105563317338136)) (node (lf 55528088969251) (lf 98530627489893313900199942) (lf 13503516619794991923246) (lf 109963242962996)) (node (lf 10994736881380318601250) (lf 102157552558725185994768402) (lf 7986798647) (lf 123158724870216)))) (node (node (node (node (lf 1335431) (lf 125358687682646) (lf 1335431) (lf 1335431)) (lf 4228259887) (lf 1108007568553951430) (lf 572024230805094462)) (node (lf 5435957257) (lf 531458844581576726) (lf 140202833862871) (lf 3227987)) (node (lf 4228112407) (lf 1144019320927797406) (lf 57731273269289) (lf 109961632350236)) (node (lf 125906229502117) (lf 876623) (lf 17248886961) (lf 126456051843126))) (node (node (lf 13221601413) (lf 1450033) (lf 696393) (lf 17249067201)) (node (lf 12013723795) (lf 106115288719513) (lf 123709890896033) (lf 11543830572)) (node (lf 88521357631641) (lf 581699) (lf 7315742763) (lf 109962437656616)) (node (lf 100616656707747) (lf 15906513101) (lf 2023669) (lf 109964048269376))) (node (node (lf 92919001325701) (lf 12953460909) (lf 16846119067) (lf 3260687)) (node (lf 118209782161559) (lf 483381) (lf 15369789603) (lf 15033171975)) (node (lf 7084274890716363292816) (lf 125908377215173) (lf 15906726117) (lf 13892943916)) (node (lf 97318121824421) (lf 15101206733) (lf 16443547861) (lf 15033172035))) (node (node (lf 385041) (lf 12148170915) (lf 123709890863261) (lf 3195179)) (node (lf 1269787) (lf 35738356211743) (lf 61029808365607) (lf 10201194520)) (node (lf 55528088969221) (lf 8486466157489704943750) (lf 16040911023) (lf 117659824472116)) (node (lf 128654538801323) (lf 14698602707) (lf 17114783927) (lf 14228774996)))) (node (node (node (node (lf 873787397950718084) (lf 126458870415456) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449468967) (lf 1108007568553853078) (lf 4686022498755334094910)) (node (lf 10805715081) (lf 105015777091735) (lf 140202699579551) (lf 3318163)) (node (lf 12819112095) (lf 106115691389105) (lf 7047028777) (lf 117658213859356)) (node (lf 8412490009117514285188) (lf 1679555) (lf 1071986469257216176) (lf 1597498))) (node (node (lf 319495) (lf 35737416572945) (lf 794649) (lf 3162371)) (node (lf 29139004497941) (lf 101716973658265) (lf 1153045214564941984) (lf 1105978)) (node (lf 123705863954585) (lf 1630403) (lf 15906726115) (lf 117659019165736)) (node (lf 127005875314855) (lf 15906611405) (lf 2007219) (lf 117660629778496))) (node (node (lf 110511187435657) (lf 11879653521) (lf 6241869909) (lf 3211543)) (node (lf 118209782210711) (lf 4362510381) (lf 1876069) (lf 15436144742)) (node (lf 11208532131) (lf 117111747289221) (lf 15906676909) (lf 125355869110316)) (node (lf 97318121808009) (lf 123709085524113) (lf 1040503) (lf 15435874371))) (node (node (lf 9961593105864873607174) (lf 819754100241744018) (lf 995415378645057692) (lf 3350935)) (node (lf 120407060603027) (lf 34638576148511) (lf 4353927054535982366758) (lf 123155503644696)) (node (lf 99517145063587) (lf 128106595147973) (lf 16040960233) (lf 139650057355316)) (node (lf 7315267629) (lf 5704933397) (lf 1040507) (lf 15034081376)))) (node (node (node (node (lf 4630585349) (lf 139653412798566) (lf 4630585349) (lf 4630585349)) (lf 12819243183) (lf 712789) (lf 140203773386943)) (node (lf 14027071633) (lf 9076653869361651925142) (lf 1843297) (lf 3309935)) (node (lf 14966579355) (lf 141300197695649) (lf 15638257865) (lf 139648446742556)) (node (lf 30239724216359) (lf 1925327) (lf 1007735) (lf 14227767354))) (node (node (lf 1368199) (lf 11879702701) (lf 14967087323) (lf 3252619)) (node (lf 30238247673875) (lf 864792845495894168) (lf 1859683) (lf 13422878792)) (node (lf 123705863938201) (lf 55530505183301) (lf 16040943787) (lf 139649252048936)) (node (lf 6715398561535624495238) (lf 778319) (lf 2023603) (lf 139650862661696))) (node (node (lf 7379382255801213173892) (lf 3959857203) (lf 6241820749) (lf 3195163)) (node (lf 1677910025) (lf 3557138461) (lf 486445941139210276) (lf 94568200896536)) (node (lf 15235113123) (lf 8412634141899923931268) (lf 1957999) (lf 12080070708)) (node (lf 8560118005452542083208) (lf 5839167571) (lf 8523800679) (lf 13422420040))) (node (node (lf 1302663) (lf 1098979476296319140) (lf 69825498701911) (lf 3227975)) (node (lf 121506572230797) (lf 106115691372719) (lf 9076843046387410583718) (lf 92369446043676)) (node (lf 125906229436579) (lf 936859236700815496) (lf 17248936169) (lf 13087719478)) (node (lf 97318390243469) (lf 120960574963908) (lf 8523833403) (lf 17046683727))))) (node (node (node (node (node (lf 1335429) (lf 126458065109076) (lf 1335429) (lf 1335429)) (lf 1062946280693907596) (lf 1761367) (lf 2089087)) (node (lf 927837191354318982) (lf 1499191) (lf 123710025195735) (lf 3260747)) (node (lf 120957017759884) (lf 140200551833775) (lf 57731273498697) (lf 105563585773596)) (node (lf 125906229469349) (lf 647245) (lf 15906709681) (lf 117659958689846))) (node (node (lf 11074084997) (lf 16040452263) (lf 6510256201) (lf 9445881518900173848766)) (node (lf 5570224147) (lf 101717107974313) (lf 123710025212065) (lf 10469212167)) (node (lf 53330676293663) (lf 9445602264933327044768) (lf 128108474212521) (lf 105564391079976)) (node (lf 88858040197222780681601030) (lf 6241755205) (lf 811091) (lf 17046683706))) (node (node (lf 40134926082057) (lf 97318390276241) (lf 16846151899) (lf 3227913)) (node (lf 118207768879251) (lf 4362559517) (lf 6913024035) (lf 14228185172)) (node (lf 123705863905425) (lf 97926681079912863791333380) (lf 59930565189677) (lf 13087637548)) (node (lf 468396903785332744) (lf 1958095) (lf 1859763) (lf 14228676692))) (node (node (lf 918820095555379332) (lf 3959840803) (lf 121510733455517) (lf 3211559)) (node (lf 101165338640520) (lf 35738356244535) (lf 9003074083391570215076) (lf 10201096216)) (node (lf 24741763391493) (lf 127008023060679) (lf 16040943847) (lf 12080242740)) (node (lf 96218878664867) (lf 14430150867) (lf 7986667575) (lf 125357748158536)))) (node (node (node (node (lf 1335443) (lf 126458199326806) (lf 1335443) (lf 1335443)) (lf 7449485359) (lf 999917328870719638) (lf 572024230804963390)) (node (lf 9731940489) (lf 531454995955236886) (lf 123710025162911) (lf 3178845)) (node (lf 6375596055) (lf 1581121) (lf 7047258185) (lf 10469629980)) (node (lf 125905692565637) (lf 876635) (lf 15638077617) (lf 139650191573046))) (node (node (lf 13221798021) (lf 26941189365801) (lf 5704851481) (lf 141304358772929)) (node (lf 14161240211) (lf 101717107875993) (lf 141302345474209) (lf 12080701492)) (node (lf 106113677910173) (lf 680003) (lf 7449960491) (lf 11274936360)) (node (lf 127004935774371) (lf 14832738501) (lf 2056437) (lf 12885549120))) (node (node (lf 110511187370117) (lf 11879686289) (lf 9224371956933029675162) (lf 3293455)) (node (lf 100615985488019) (lf 3959791645) (lf 15772475619) (lf 15033491552)) (node (lf 8265006124671624741008) (lf 117111478853765) (lf 15906726061) (lf 116559775957036)) (node (lf 92919941079177) (lf 123709085556881) (lf 16443547829) (lf 15033983072))) (node (node (lf 647185) (lf 12148170899) (lf 121510330736797) (lf 3309867)) (node (lf 10404368998033204142098) (lf 69823350956087) (lf 4353927054535982596166) (lf 13892780056)) (node (lf 55528894275589) (lf 1646665) (lf 17114718383) (lf 123157382692916)) (node (lf 128654538793122) (lf 14430134419) (lf 16577781975) (lf 14362001487)))) (node (node (node (node (lf 1089541) (lf 139653010145376) (lf 1089541) (lf 1089541)) (lf 7449600047) (lf 9076798001593970114710) (lf 140204578824415)) (node (lf 11879456905) (lf 105015642742935) (lf 8265145767599913156766) (lf 3211631)) (node (lf 14966595743) (lf 106115691389089) (lf 15638257893) (lf 123155772080156)) (node (lf 8412526037914533249156) (lf 1794253) (lf 1153052362329948336) (lf 13422362682))) (node (node (lf 581639) (lf 11215908654132681342992) (lf 598041) (lf 3187075)) (node (lf 46732801155093) (lf 106115288604825) (lf 9445746397716005126304) (lf 12885426183)) (node (lf 123708011454623) (lf 1728707) (lf 16846266603) (lf 123156577386536)) (node (lf 100617059360931) (lf 14832738445) (lf 2056439) (lf 123158187999296))) (node (node (lf 110512261177481) (lf 12953460881) (lf 6510321749) (lf 3277079)) (node (lf 6715326495144419672198) (lf 532533) (lf 486445941139456068) (lf 17046757502)) (node (lf 11476967587) (lf 125907840311429) (lf 15906480301) (lf 126455380754476)) (node (lf 6789194545579406164104) (lf 14027399313) (lf 974951) (lf 15436636262))) (node (node (lf 1187975) (lf 1482805) (lf 1008927826794610844) (lf 3178821)) (node (lf 119857371898002) (lf 69823216705591) (lf 9076870068535266394310) (lf 125354526933016)) (node (lf 125905424130211) (lf 110514274869385) (lf 17248936173) (lf 12214288438)) (node (lf 7315234853) (lf 51132995625029) (lf 1007723) (lf 15301640271)))) (node (node (node (lf 2483200005) (lf 16040468655) (lf 5839167513) (lf 9445881521099734106334)) (node (lf 7674638256168252833928) (lf 9076626847213796245654) (lf 6510338141) (lf 3252619)) (node (lf 12819095703) (lf 869299194036617376) (lf 15638257833) (lf 94569274638376)) (node (lf 56628003282983) (lf 1794243) (lf 974947) (lf 14362001466))) (node (node (lf 1630343) (lf 106114751783081) (lf 14832853203) (lf 3285391)) (node (lf 30238650343447) (lf 4228341811) (lf 6913040483) (lf 1695751)) (node (lf 106113677893777) (lf 55531042054213) (lf 15772442795) (lf 98967589650476)) (node (lf 8486285992611741450374) (lf 909391) (lf 2056419) (lf 13423370312))) (node (node (lf 7379454313395251101828) (lf 3557187603) (lf 6241820701) (lf 3244315)) (node (lf 88520954929289) (lf 434221) (lf 9003074085041039229124) (lf 98966247473176)) (node (lf 8338730055520019054755) (lf 8412670172895966150788) (lf 69826438324327) (lf 105565196386356)) (node (lf 8560118009301034123400) (lf 5704933395) (lf 8523800663) (lf 13893173320))) (node (node (lf 1433735) (lf 134152768102578) (lf 69825498701855) (lf 3342663)) (node (lf 87971467575436) (lf 106115691372703) (lf 9076870068535266164902) (lf 94568469331996)) (node (lf 99517413531813) (lf 8560226109437932765320) (lf 16040927441) (lf 109963377180726)) (node (lf 130303739076749) (lf 134155184283858) (lf 17114816747) (lf 17047347326))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x200a40fc34d07f5 0x1bca410c8010842 0x1f92411c421086a 0x1f8a412c80b0846) (w 0x209641284210866 0x68427885a90515 0xe861d08014904f 0x20a628f81b503bd)) (q (w 0x21a415c1430649 0xe92416c1410262 0x190a417c5ff0c02 0x1a12321c0010c8a) (w 0x41c8863b0d3e 0x20ce05d828c9063 0x431dc63d0c75 0x18e435186488c7b))) (q (q (w 0x65241ac00100ea 0x136241bc005001e 0x20ee25f883982d2 0x12da41ec2b10641) (w 0xb243cb483f87b2 0x81c0ab81ee9083 0x155427048438416 0x209e2f28826908b)) (q (w 0x211e2aa818d09c1 0xa2a424c3e7082d 0x52c043484b8342 0x934192484d826e) (w 0x21460ad81c0909f 0x1d22429c061013d 0xb343cb485585be 0x1d4322865090af)))) (q (q (q (w 0x1946030820a8c8b 0xa3a42cc4510c09 0x216e2f284f10b52 0x103242ec3eb07fd) (w 0x10943f1485f87ce 0x11b423283a490c3 0x21960d084f090c7 0x182a433c3e70821)) (q (w 0x9bc13f486988f2 0x21b61f3841290d7 0x1002437c46b07fd 0x1a8c34148718676) (w 0x21ce03a83910c92 0x172a43ac2f70c1d 0x94c2cc487789a6 0xad40c381dc90f3))) (q (q (w 0xad4393487b8a4e 0x14943f3487d8566 0x94c2c9487f8e5a 0x220e0a480e89103) (w 0x22163dc81491025 0x221e3ca86b50029 0x21a444c3eb0161 0xfea445c6c70fda)) (q (w 0x141426d488d8b8a 0x1f1c00a488f897e 0xad415b875e8f8f 0x19b6351866c9123) (w 0x224e12482530e89 0x197632a86a30cb9 0x100244ac5eb0821 0x52407148978b8a))))) (q (q (q (q (w 0xe041d4835e9133 0xfa41ff489b8706 0x227e136827c913b 0x21a450c17504f9) (w 0x6c40ef48a3847e 0xbf414c48a5847e 0x22a608a8086914f 0x16f415048ab843a)) (q (w 0x229e45382fd115b 0xd7c1bf48af8362 0xe4c3e183c10786 0x22c612d828a86ff) (w 0xcd41c048b38bb6 0x22de00a88b58666 0x22e618085ed0c41 0xa7a45dc25b04f1))) (q (q (w 0x139245ec1ad04e2 0x100245fc5cd069a 0x17bc20948c187d6 0x9240f048c386ce) (w 0xbbc30648c582fe 0x23260bc8282918f 0x104a465c4c909bd 0x772466c3e70bd6)) (q (w 0x60c0f048cf82ee 0x6c404348d18492 0x77c0aa81e091a7 0xc0c182808691ab) (w 0xb54161874291af 0x236e1e984ba91b3 0xffa46ec3c90975 0x11f430748df8b8a)))) (q (q (q (w 0x238e17b87bc91c3 0x239624685eb0c45 0xb02473c2df0e89 0xb643a945318a62) (w 0x23ae341839091d3 0x137a476c4cd09c1 0x8940ef48ef869a 0xa32478c23f063e)) (q (w 0x1eda479c5e105ee 0x183a47ac13b027a 0x184247bc5a10b4a 0x1262308c6130b3a) (w 0xda2309c11d0892 0x136247cc36d0a42 0xd9c20948fb897e 0x1a041c848fd819a))) (q (q (w 0x87c04346378c6e 0x90c043421f8136 0x16fc310468184ae 0x13c1a7838091ff) (w 0x153426584de9203 0x241612080869207 0x13da483c0c9010d 0x189a484c567099e)) (q (w 0x166434083050922 0x1392485c56b0bd2 0x24362e6818906b2 0x13241a6851909c9) (w 0x24461a983fa921f 0x2e431a86a10ca5 0x6240ee40b98002 0x68428681c68c6b)))))) (q (q (q (q (q (w 0x14240d081c48ca7 0xcc01a828e9227 0x9ec2da8284922b 0xa162f2884a84f7) (w 0x17bc1b3851909f9 0x33414f484b8992 0x246606680e4922f 0x13941d8802906b5)) (q (w 0x24340c481dd09c2 0x247608c80f69237 0xbce0ce82f30515 0x18fe1c8863f0d0d) (w 0x75a343c35309cd 0x146c270491f81be 0x248e07b81029243 0x2472492c13b020d))) (q (q (w 0x334209491d8156 0x24a625f84d6924f 0x1e3a342c6850721 0x34c14f492b8bb6) (w 0x24be28b84e0925b 0xa6a498c18d0505 0x31c0584933836a 0x24de08e80f6926b)) (q (w 0x16bc25d83a907f5 0x12fc27749398b82 0x192632480749277 0x21a49ec55d0b2d) (w 0x13ca49fc24b0476 0x179c146494186c6 0xcfc49449438182 0x25160b588ba9253)))) (q (q (q (w 0x20d605f80bd1069 0xff61fe85b30809 0xa04202c5c90801 0x171428049478ba2) (w 0x252e16487a69293 0x1724141494d8f7a 0x1e9a4a7c5d10802 0x254e3ba8951859a)) (q (w 0x22a24aac3770801 0x22a614f829d044a 0xff24abc2d70f79 0xf9c1ff495988d6) (w 0x257612d828e92b7 0xe424afc3e70801 0xac413d468b8d16 0x10541f6849892c3))) (q (q (w 0xaac45749638826 0x17a42b584f6915f 0x191e34f864692cb 0xa2a4b3c05903bd) (w 0x1a7c33c496985ca 0x18409c81068cf3 0x25b62fa860e92d7 0x13e24b7c05703bd)) (q (w 0x16b42d881b30ada 0x25ce166879092e3 0x21a417c795105d 0x94c19349758d6a) (w 0x25e605d841092ef 0x11ca028c0510c69 0x382239c477072e 0x148c26f44779066))))) (q (q (q (q (w 0xe541cf84708c6b 0x13a42d884e29067 0xf1c1e0859889c7 0x25ee166872489d3) (w 0x189631385b70c49 0x1892313c2511145 0x1a044bec8d70922 0x260646b862492ff)) (q (w 0x260e199833506f5 0x26024c2c5c10c3d 0x18bc48583d9094a 0xfc27f490b8ad6) (w 0x156c2c84981807a 0x242c1c983c1073a 0x15ac2f4862f1302 0x13241e18964930f))) (q (q (w 0x14744c089871216 0xa12485c5e90ad6 0x1fec312898185ca 0xf1c1e287830e62) (w 0xbfc17e8086930f 0xca408f88a29313 0x157443448a38646 0xebc1d5837a9317)) (q (w 0x10fc21e840c931b 0xd9c4c68471087f 0x47c043498f8bde 0xb942ae860c9323) (w 0x4ec0a484729327 0xed429983a4932b 0x24624cbc5990b36 0x1e3c4ca8919855a)))) (q (q (q (w 0x17642ed86fb1022 0x32446949998baa 0x25a2469c29d0536 0x31c20849698332) (w 0x26760b582789337 0xca24cfc1eb0a81 0x153c2cb49a1856e 0x12e24d2c5691347)) (q (w 0xf4c1e287110286 0x11d607c8474934f 0x269e1c9839b134e 0x1c7c3aa816b11f5) (w 0x140c29485230a86 0x1d343a389970b2e 0x26a412b897e9353 0x1d1c23288630ad2))) (q (q (w 0x25fe1e9874d0d5a 0x26a628e856b0b31 0x1e563ca88630e09 0x2694431c2cd05c2) (w 0x269c31883d3049a 0x1bfa4d5c63107e6 0x242c3ab897f05c2 0xc92485c6311356)) (q (w 0xfd42d5497f85ca 0x1d540b584bf1176 0x1474291871f0eae 0x123c34089970a52) (w 0x1b744ca84b9087a 0x96c20e84310ea2 0x1d343a085f50baa 0xfcc3ac87470d5a))))))) (q (q (q (q (q (q (w 0xfd648583d30c62 0x218a1afc33306bd 0x269c294859b0a9e 0xfcc31883d3049a) (w 0x260e4c1899690c7 0x265e172896d0f4d 0x12e423c82cd064a 0x18c406d89951332)) (q (w 0x165a4d3c24d07a6 0x18c419449ab8aae 0x1c124d7c24d135b 0x26ce17089b1859a) (w 0x9dc15d89af0286 0x242c1fa8863134e 0x18407f43f587e6 0x38408f80ab010e))) (q (q (w 0x23440c0837f002a 0x22c43a0437f8a52 0x18b4172899906fe 0xf419488f1063e) (w 0x77c0f088d50332 0x11cc1298529056e 0xdfe4ca80db1066 0x1e7a419c3d710a5)) (q (w 0x265c3d087a708fa 0x1ad446b48539332 0x176c3c3485390a6 0xe6c23848638bb2) (w 0xb3442948d18726 0x1074405485391a2 0xfcc42948f18852 0x242e12d828490a7)))) (q (q (q (w 0xb343bb87250f4a 0x263e28e898e932f 0xfcc1728853132e 0x2ec071485381b6) (w 0x1e9412d81a1051e 0x266416687770e4a 0x214c06d83250c5a 0x265412684731066)) (q (w 0xfcc478898f07e6 0xdfe1f983f506fe 0xdfc239c2cd0e85 0x205c17b87a086ff) (w 0x263c4cb84290f12 0x934192862d11e2 0x16442983f3132a 0x11cc1fa837f00aa))) (q (q (w 0x10a421886f486ff 0x214e2ea892a9067 0x24ae2b588ff12c9 0xdfe1fa837f1065) (w 0xdfa1fac40b09e5 0x19321bfc97305be 0xd9c20a464d8d36 0x16ec20a498f8bde)) (q (w 0x15c4310440f881e 0x1ec03c830c882b 0x265e16686b4932b 0x26662aa818309c5) (w 0x1f920a9c19b02a5 0x164a4d3c42d0852 0x1dda4d7c62d0ad6 0x26de2ed89b5859a))))) (q (q (q (q (w 0x215a4dcc2df08e5 0xca21bfc37f085a 0x155427149bb8576 0xeac1da8596937b) (w 0x3a402a8988937f 0x33447a82ad063e 0x10a44788833134e 0xdfc4b983f311a2)) (q (w 0x23464b98997049a 0x81a4d3c05901d5 0x1841ec85970a7a 0x1e544c486310a9e) (w 0xb3407c879b0d6a 0x14f4318882a8a7b 0x1ad63cd89748a7b 0x103a29ec24d0a79))) (q (q (w 0x14f44b94795819a 0xa8a1bfc37f11a2 0xec01e86d70bda 0x17cc06a829c8a7b) (w 0x107421886f291a3 0xdfe1bf89b292eb 0x11ca4e0c2ad0645 0x12ca1bfc2df06fe)) (q (w 0x1a8c34b49c387a6 0x1a0e1c885650d06 0x3bc000863b0cbd 0x93c11e80868c77) (w 0x197e0308106847b 0x13624e2c5f50c09 0x13340af49c78b52 0x22ae04d88aa9393)))) (q (q (q (w 0x10a44e5c2cd0f41 0x273e19f84dc939b 0x18c446d842d0f2d 0x25cc1bf89cd059a) (w 0x274622b8604939b 0x1e6a4e9c1a1038d 0x18e400049d5859a 0x275e060828e8c73)) (q (w 0x1d232fc65f1311 0xd9c27b464d8c9a 0x123425a49d98bde 0x13c24eec62f13b7) (w 0x18b419349df897e 0xf1430949e18602 0xdae19a836a8c27 0xda22b9c3c70ae5))) (q (q (w 0xcd41b64369866a 0x125e1e2849686db 0xd7224dc3c50935 0xf1424c435d8666) (w 0x208647888208933 0x6f20e0c03d0381 0xf40df41bd807a 0x21461108850837f)) (q (w 0x36206bc03b01ad 0xf041ed40d98076 0x17601c805c87b7 0x17a02dc03900b5) (w 0xccc1ad405f8072 0x23c62e8886a86b7 0x87a487c5cd121d 0x147c4b8421f878e)))))) (q (q (q (q (q (w 0x211e2e7884692e3 0xd92061c0330185 0xc40244365806e 0x12619583448063) (w 0x15921a2c3bd0909 0xcac1a34485877e 0xf9619783e4868f 0x69a0d4c0350351)) (q (w 0xd40d541a7806a 0x159602c887a8357 0x23ca43dc2ab1149 0xcd447c48a584c2) (w 0x23e628288fa91e7 0x20ea47dc4691271 0x22d444d483b8a12 0x1a0e1df86829137))) (q (q (w 0x20d245ac0091235 0x13a44c148358066 0x234e15788d289d3 0x2451c03b1145) (w 0x192c03a40018c82 0x1d632780748c83 0xf921c8c6890721 0x1a8432d43e58d1a)) (q (w 0x18e635186388c97 0x19f2327c6a311d5 0x1a7c1f2465b8d3e 0x19f634d869887cb) (w 0x1d2000c6950001 0x1a541c840758d2a 0x196633a86588723 0x19c2335c6750cd5)))) (q (q (q (w 0xce400a46718cea 0xcce19980148673 0x521cac3950029 0xcd400a4337866e) (w 0xe7e1cf8014866b 0x5233ac7c10029 0x1efc00a46898f86 0x1a563a380148d1b)) (q (w 0x5234cc72b0029 0x1f4c00a469b8fb6 0x1a8638580148d3f 0x52351c7d70029) (w 0x1d8c00a470b8f96 0x1d1e3d580148e57 0x523b1c77d0029 0x1f3c00a46e98dd2))) (q (q (w 0x4600883a4802b 0xe92004c0090749 0x1aec1d240138026 0xeec1968364874b) (w 0x1a26361868886cb 0xda21b5c3c306d5 0xf0c1b643698786 0x1aee01e885086db)) (q (w 0x19d219ac03f0669 0x1b0c1d246758d82 0x1b061e188f2874b 0x1a52346c6bd0d19) (w 0x1aac34c46958d5a 0x1a6e36b869a8d33 0x1a8234fc6d30d3d 0x1b5435146a18d52))))) (q (q (q (q (w 0x1aa6365870a8d47 0x1caa355c6c70f8d 0x1ae43a346bd8d5e 0x1b4e35987628d87) (w 0x52374c6a50dd1 0x240cb40158d9e 0x8042a785550026 0xccc201470b840e)) (q (w 0x1d1e00886aa8e57 0x13ee27d85b909fd 0x100a3b1c25b0519 0x10023bec5b50b92) (w 0x139a3d5c5af0b82 0x130c2d547bf8b9a 0xed41d884028f83 0x1f1e2e6881e8f87))) (q (q (w 0x1f2e02a83d7013d 0x1f3e2e684cb0b95 0x103c20885ef06d5 0x1f5e21986ea8fa7) (w 0x10dc3f247db886a 0x1bca3edc7db0dea 0x1baa40fc423086e 0x1fa240fc81f10c2)) (q (w 0x1fc2428c6fb086e 0x109437a48618842 0x1b82475c8231016 0x1aa2479c789086a) (w 0x1fd248dc6e9084a 0xadc18f486190c2 0x16c446f4939848a 0x16bc2e083fe91bf)))) (q (q (q (w 0x46405580d89307 0x17a42b884f68157 0x27962f0828a93c7 0x58e0cd8163038d) (w 0x279e0ce819b1069 0x1a823a3c0130e8d 0x221a4f4c0130022 0x10324f5c0130022)) (q (w 0x197406149ed8b8a 0x1a5232ec0a501de 0x9f24f7c0110026 0x12124f8c26d02f2) (w 0x84429780750d3a 0x1a762fe860d0582 0x4c00880090d85 0x4400486bc93e7))) (q (q (w 0x244f749f58026 0x27de02181c693df 0x21ca4a4c949082d 0x27aa4fcc47b08fe) (w 0x5642e549eb8012 0x142425f84f282b3 0x23824fdc5e50342 0xcec26d48e18bbe)) (q (w 0x27fe135827c93fb 0x280640681690ea1 0x6fa501c5fd11c1 0x443694a05844a) (w 0x281e3c180130012 0x23824fac76913e9 0x1362504c5fd05d2 0x27a2505c4bf0a12)))))))) (q (q (q (q (q (q (q (w 0x14043fd49e98012 0x27ce3d889f2941b 0x13e23a3c0090e8d 0x13640e284bd0332) (w 0xd2c28c84de941f 0xd2e1a586349423 0x1a0217dc2fb0c1d 0x4434c463585fe)) (q (w 0x9ea509c0090026 0x157427c4a158316 0x284e3988a12942f 0x28662fe847f05f5) (w 0x286e19783310b55 0x28761df83bd0c15 0xbea052c0a50c75 0x29217dc5fd021e))) (q (q (w 0x8b40e240a58876 0xbdc142869c943f 0xd1a34ec5fd143a 0x190c33b82670f82) (w 0x16aa133c68b0c6e 0xce42e543478a62 0x9ac15e4531866e 0x9fa31bc28304f6)) (q (w 0x13ca321c26b054a 0x9843bd4677898e 0x11c0e3477b9436 0x286e29782c08f83) (w 0x6e0e2801b0391 0x288613582a504f9 0x1d6a511c16509b1 0x276c4ba4a258bb6)))) (q (q (q (w 0x1fb43a349db9066 0xbd617a828c8e8f 0x10e021816d0395 0xa32513c4cd09cd) (w 0xc8a4f3c28b13ce 0x18d615283290c6a 0x1fdc3e886d110e5 0x288e2618a229453)) (q (w 0xc7a515c26f0da5 0x1f820fec27b03fa 0x26240fe4a2d886e 0x190a0fec061054a) (w 0x19cc11b4a2f8b9e 0x19ce17b82c0846f 0x1eca518c2f70c19 0x286c3064a338592))) (q (q (w 0x3b43c2826105ee 0x1fb4083810303fa 0x1c4c3a785d50d8e 0x1b40cd81e29437) (w 0xbdc34e828b0582 0x7f4076878504c2 0x1a2c33881070206 0x114c3a787131436)) (q (w 0x181416882d308b2 0x1fb43e286c50bf2 0x175450c87eb0d8e 0x1a7613082848ce3) (w 0x28cc31884351005 0xb343af46c58862 0xb343b54a198592 0x28d616486e49437))))) (q (q (q (q (w 0x20ca339c2610ce5 0x63413e4a378c62 0x28dc51a4a398b9e 0x28ee16686de946f) (w 0x1b163628a370de1 0x17c426881b909f1 0x1b8a51ec51d146f 0x29063ce8a3f8862)) (q (w 0x10c43ce46c58d8a 0x1a9c38488729487 0x1a14261863c948b 0x15a42ff861e948f) (w 0x98405f82f49493 0xbce13082f285eb 0x1a0a525c4c109ad 0x83c0e24a4d841e))) (q (q (w 0xf7c2d54a4f842a 0x28ca134c26907bf 0x3bc1a34a518862 0x1a4434783e50c96) (w 0x3be1c7838908c2 0xd14242867d0d25 0x183c30680ef0872 0x18446b88090ce2)) (q (w 0xa1405e819d020e 0xb944a1828d0516 0x176c13082f5064a 0x1d3c3898785049a) (w 0x181416882d30c6a 0x3be36387ed0bf2 0xd1633686970909 0x66c29681e30c1a)))) (q (q (q (w 0xa2c14282c11012 0x18407682e511ae 0x9340838103064a 0xb44169874f0e26) (w 0x1e142ed826105e6 0x1b1c3f685f90c6a 0x1b142188a5101de 0xd1e2ea887481df)) (q (w 0x262414d821b064d 0x1b84152826b0be6 0x123c1ea8087068e 0x12d437586fb08f2) (w 0x20cc4ba89db0976 0x1bc43778a35085a 0x17e436280ef0d4a 0xca432f82ba81df))) (q (q (w 0x1da4380824d064a 0xb44166873f0d5e 0xb4c36280ef1432 0xd1e260883881df) (w 0x1942077c0ef1481 0x132442343898496 0x205c46d87e8871f 0x1216166877088c3)) (q (w 0x9b40c681910d29 0x14b613f827b04de 0x6f2325c18d1379 0x152c41c4651844e) (w 0x19b612683288cbf 0x62c0bc886b110d 0xb643ae874304f6 0x1784307467185ae)))))) (q (q (q (q (q (w 0x1a3e2fa867d85de 0x225a348c1a10391 0xd3427286938b62 0xf444d546978b9a) (w 0x304148424f849e 0x98c132863887a3 0x9c413983328d8b 0x17cc066886c8d8f)) (q (w 0xf841f18830912f 0x9ac154829e91b7 0xd1e2a383469357 0xa6c14e81bb120d) (w 0x12d22a3c2ad1312 0x1a12483c4630912 0x24124edc3650cb6 0x19ec1b2490584aa))) (q (q (w 0xb243384a358c72 0x2906164875c8ce3 0x61c4b04a5185ae 0x29562e483fe94a7) (w 0x295e05d84790fa5 0xe8252cc4c909f9 0x1e5a52dc17b031e 0x944194441b8836)) (q (w 0xd6a52fc13f14bb 0x5ac5054a61805e 0x298e1a784009417 0x2996200802901cd) (w 0x137a533c0bb081d 0x48c4684a6194c2 0x103c20989630b92 0x29a61bb80e291a3)))) (q (q (q (w 0x1402535c93f0641 0x17a42b5862b11fe 0x29b62d1860491ff 0x82c100853903dd) (w 0x29c60c0806314df 0x1372539c33b0805 0x29b426b4a7582d6 0x4bc4c48a6a94ef)) (q (w 0x16ec2004a6b827e 0xbbc2f088b094f3 0x1924362828e9163 0x5b40b28235106a) (w 0xbb417581c70392 0x134411281bc94f7 0x15ac495896509fe 0x9b41378886844b))) (q (q (w 0x2ec1b0841289ff 0x29ca4b2c28f09e6 0x9242c94a7388a2 0x1a042c0897c94fb) (w 0x1244043458184ae 0x25f62cb862507b2 0x225a477c5cd11dd 0x294c3ae4a7f86ce)) (q (w 0x19444ec4a8185be 0x1a2541c4c91096 0xede08180ff076e 0x18b441788d70c41) (w 0x5fc13d482f8bd2 0x231e2fa88c6950b 0x13e2543c12f010d 0x2762544c567099e))))) (q (q (q (q (w 0x2a1a545c567099e 0x145c1c74a87827e 0x3ac08980e6871f 0xabc06480e8951b) (w 0x2a462b488b8951f 0x20ba2a3c5f10a8d 0x26a42b583ad07ae 0xa82417c62d135e)) (q (w 0x8fc4c480870192 0x291a128c2b704a2 0x2cc13c42a18982 0xa0a059c16b04be) (w 0xd3c4a7425f8ba2 0xe9413a8530948f 0x9d600980110012 0x9bc549c2b304fd))) (q (q (w 0x173c0be889e952b 0x17ac4c28416913f 0x26161e183c5078e 0x2a5e04180850619) (w 0xa6254cc2d30e39 0x1c444f44299915a 0x5dc19a84fc8e23 0x24b2456c4c90312)) (q (w 0x25c0ee492d84e6 0x3c0cb49e983b2 0x9c419a4a9b800a 0x2a7e014835e953b) (w 0xa7a0dfc007037d 0x188a550c2710372 0x782551c4890c02 0xf1430f4aa580ae)))) (q (q (q (w 0x9bc3614aa7878e 0xc0c2b786209553 0x228613688a09557 0x2ab60ba81850d35) (w 0x782557c3b10b35 0x158c3064ab18312 0x1cfa559c5dd05e2 0x77a55ac2cd05a2)) (q (w 0xa6a55bc1d9004e 0xa7a55cc1b1060e 0xd7255dc03b007a 0x2af620083ff075e) (w 0x2afe0ba8185066d 0xfac55f85c90501 0x187c09184969583 0xc0c5434ac38c42))) (q (q (w 0xf6a562c3290642 0x164c2cc83ad013a 0x2b262fa860a958f 0x2b2e14f811f0535) (w 0xcf619e83411061 0x20c628384bf1281 0x7724a0c5c90819 0xda24f4c9e900ba)) (q (w 0x146c52c4369807e 0x146293805094b3 0x276e23e847b13b5 0x2b360da85f114b1) (w 0x16e62dc85ad09c1 0x2b3e09184450931 0x1ffc00980110d35 0xd040b784da95a3))))))) (q (q (q (q (q (q (w 0x118c234801282df 0x2b4e173869c8683 0x17a56ac34d0801 0x2a3406c4ad7812a) (w 0x2b660c28280951b 0x2b463ff800915a1 0xdb21b5c03f06d5 0xfc360436d807e)) (q (w 0x27ae3cd89ea8d83 0x278a4f7c74d13dd 0x147454549e3899e 0x24b62f9892c9517) (w 0xd2a49ac3ef1269 0x1324508434b8aa6 0x2b6e13782829423 0x24ba296c5cf0a59))) (q (q (w 0x17cc493492f8992 0x2ae62f68ab8924f 0x24a2555c62d1555 0x146454145078a0e) (w 0x24ae2f4892a9253 0x22b2540c2d11501 0x14445a48ad8a36 0x22a655d88a880a3)) (q (w 0x236a387c70f1489 0x1c53848b5865e 0x16062c6858091b7 0xffa112c5e90449) (w 0xef44ed4a458ba2 0x27e61de89f893b7 0x20ba1e8c5e707a1 0xcac19e482f8a3a)))) (q (q (q (w 0x25f6315897c867b 0x13ea133c32b04cd 0x27aa538c3c3078e 0x23f2541c5ff0c02) (w 0xcb44ed48fd8be6 0x16b42de8a9293b7 0x2b7e1a6869295bb 0x2b862e6869309bd)) (q (w 0x20d250bc199142d 0x98c0b682350462 0xa1414886530392 0x8c60d085e5008e) (w 0x96c2f281a1051d 0x11c53d823095c7 0xa12118c1a10bca 0xab414e4a7b91ee))) (q (q (w 0x57c111830a95cb 0x197a0afcacb0536 0xfbc4cd4ae78a12 0x87404b89909337) (w 0x25e01c83290646 0xe8410ec26d04fd 0x9ec47885d1004e 0x20ac47949918072)) (q (w 0x2712415c741049a 0xc743c7810708a2 0x88c159882b0c5a 0x804537827b0a86) (w 0x9340c580630416 0xb4416687410eb6 0x216218ec0070eee 0x1534270482b8a86))))) (q (q (q (q (w 0x2bae168877695d3 0x1d02576c2b311e5 0x95c46b4aef95d6 0x1b4a578c3290646) (w 0x2bb413f4af3863a 0x26d43ad846b0ba2 0x9b41378af295db 0x2bb64da875b15da)) (q (w 0x1e2457684290f09 0x183c10b860a95e7 0x28ae1368a2a95eb 0x1a0257bc0630415) (w 0x18b45628af1025e 0x2bee1268aee95f3 0xacc57ec4310dc1 0x1e144da875b0652))) (q (q (w 0x2bcc0a1863115da 0x5f41414aed95f6 0x2bee166875a95e7 0x97a57fc54b13a1) (w 0x15045034b01831a 0x8a407a85b10b5e 0x28ac04386d304fe 0x46c0fd817903fe)) (q (w 0x40c13d806500c6 0x7ee3598783020e 0xffa0ffcaed0205 0x97c0bc86d3015e) (w 0x2bb40778a2b0ba2 0xacc18e81ff15de 0x7ea057c2b10e46 0x2bc57c831f132a)))) (q (q (q (w 0x93457686b30f06 0x2be3bb8afb15de 0x7ee2cc83ad0b25 0x2bc09d814311e5) (w 0x7fe1ac877c815f 0x9ea18ec5c31555 0xeb653684d902c2 0x2792479c9c704f1)) (q (w 0x156400949e585ee 0x2bbe0bc825e95db 0x1c2e10385570e15 0x2bb257cc2d70f6d) (w 0x17d44704aed8aa2 0x5ec2ac868695f7 0x16a42cf828a8d0f 0x2c161bf87b29607))) (q (q (w 0xa2614885a10511 0x1e6a148c2d70e41 0x9844f24b078592 0xb941e887f093cb) (w 0xf141e38625130a 0x18b439887830342 0x1e0c0d089e50ffe 0xacc15286ef01ae)) (q (w 0x2584398808304f6 0x1fd2041c2cd0ed2 0x250c50186ef0292 0x2a5c13082f7064a) (w 0x17a43c187f10ffe 0x14042c285f10bde 0x1ec404187fb14e2 0x56c0ae81f9160e)))))) (q (q (q (q (q (w 0x7bc0f6800f02ae 0x2141ce83c70f36 0x116c38840838786 0xe4c0a4813b0fea) (w 0x25220aec39b073a 0x17a455341ed8bde 0x1fc42f7884883f3 0x99405e828e9093)) (q (w 0x1c440a184b69293 0x18141718451130b 0xe741e083c50726 0x9f254bc5f50736) (w 0xa9c4ff4b09854e 0x2c2e16c874c93ff 0xe741c98a810ab5 0x2c2c3d84a818e9a))) (q (q (w 0x27aa540c7311502 0x25843d84b0b859a 0x1da40bf879b0592 0x27563988a8113aa) (w 0x1fc43f685f310bd 0x5fc153827a9503 0xe4c2fc89ea961b 0x27aa587c39b073a)) (q (w 0xe741c98b118592 0x2c2e58587689627 0x27aa58ac16b038d 0x1e544304b1793ca) (w 0x218603481068f2b 0xe4c58cc2d113d5 0x2c6e3a6839b073a 0x2c4c3d84b1d8aaa)))) (q (q (q (w 0x9342ad4b138736 0x23e43fc4b1f8b32 0xe4c1e38b1e9643 0x279258fc39d0782) (w 0x97c27f8b238342 0x288438880630f06 0x18142e8845b0402 0x2c840b0816b0ed2)) (q (w 0x1fb41cd839d0726 0x1fe43fa85f513a2 0x2bbe1368aee9643 0x1da42e88a21037a) (w 0x70c042816102d6 0xe4c58b8782810b 0x29c40cc839b073a 0x13dc25e84d8964b))) (q (q (w 0x29c40428b250be2 0x27443f68b210ff6 0x1ffc3fa855b0bea 0x2c7c2c4862d0c62) (w 0x2c743fc85111626 0xf0c1ce8393078e 0x16264ea80830a86 0x5743b480b30ddd)) (q (w 0x18c10081070316 0xcf438880a10d12 0x1304228845b08a6 0x288c26c84dd0c0a) (w 0x1fd44e887ed010a 0xee41cd839d0726 0x12c2042c7df0d7e 0xf041e2860508a2))))) (q (q (q (q (w 0x6e45878085161e 0x5ac5108768810b 0x12f42d884d902c2 0x14742f880850a02) (w 0x21628183c3078e 0x1da40b085d11441 0x1fb4059ca0b11f2 0x57658787f513a2)) (q (w 0xa9433681430e21 0x18143f6876908be 0x1fec0ae80b31416 0xe741c98b0f010a) (w 0x9843cd40858736 0x1ffa059c783130e 0x1fec0d080b3162e 0x5761cd839d0726))) (q (q (w 0x1fd21dcc7830386 0xe4c4e8845f130a 0xe6c1ce83c1078a 0xf14258445b88a2) (w 0x2ec42446bf8782 0x1e6c17b88a515f6 0x116c3f686bf0fea 0xf142fa860508a2)) (q (w 0x161404287830786 0x150c04189d50b0e 0x664280445b8b12 0x98435fc28b0b7e) (w 0x17a43cd82e5154e 0xee422d87ff0c4a 0x176c1e183c5078e 0xe4c2ad80850f06)))) (q (q (q (w 0x161c2c287f9073a 0x150c04189d50b12 0x2160f8855a8107 0x20e58e80831625) (w 0x1e521dcc5d10c85 0x2c6a22dc3c3078a 0x116c3188597049a 0x116e04183c1078e)) (q (w 0xf1421284311501 0x1ec422d86ef0786 0x1fc40f687fa88b7 0x280c14281990176) (w 0xf1c17b89e5114a 0x7b613083c3078a 0x17a455382e50d7d 0x1ffc31686250166))) (q (q (w 0xf141e3826103da 0x1e0c2ed81c30786 0x7b62a588f88167 0xe741c980b313d5) (w 0x2ce22d87b10736 0xe6c1ce8393162d 0x70c28b815c8b0b 0x1ffa0aec6310f06)) (q (w 0x244c3fd81f9152e 0x5743fc854b02d2 0x1d3411686310f06 0x684506415d849a) (w 0x16fc1e183c70332 0x98414541f98b6e 0x189454182e50787 0x5740fc85850ffe))))))))) (q (q (q (q (q (q (q (q (w 0x176c1e28393078e 0x18c42cb86310f06 0xf1c22d80b30fea 0x2ce3d880830782) (w 0x1a220aec17f12c1 0x23c44b088a1030a 0x2bda0fcc5d10562 0x7e458543c58302)) (q (w 0xe741c984270fda 0x7e639887b10736 0x1fd21c9c16112c1 0x1f7c2cb863103f2) (w 0x2cc398852904a6 0x20c1e083c70f62 0x7e60d082888167 0x1912059cb070165))) (q (q (w 0x27b428041298252 0xc432386408737 0x9ac154827e8063 0xa7e062829e873b) (w 0xf1c2ca824d1625 0x20e05980830782 0x2c6a059c5d104fd 0xaa414040838106)) (q (w 0x170420b43c184d6 0x109e135827e878f 0x56c0de445b8ba2 0x16161f5833682b7) (w 0x23ca2c4c17d0322 0x4ec18f45b782d6 0x191e2e789308c87 0x5c2344c0630209)))) (q (q (q (w 0x9ea000c0010cca 0xd341fe4171830a 0x1afe04a805a8ccb 0x5ac2d080b704f1) (w 0x111e22385ca816f 0x27a2377c34f06f5 0x146c26488ad00a2 0xb8416b87068e63)) (q (w 0x1da616b88e68e9b 0x3fc083844301ed 0x13242aa88ee8f07 0x1e6e041882c8f2b) (w 0x2132043c083010d 0x20c34047b18106 0x1f7e04189628d03 0x8f23f6c0831151))) (q (q (w 0x20c469423d8106 0x1fd604188a28fe3 0x22aa3fcc08311ad 0x20c4c447fb8106) (w 0x4e04180128fff 0x42416c083127d 0x20c00440118106 0x18d604186348013)) (q (w 0x24120fec08303f9 0x20c2a348498106 0x21360418a868a8f 0x1602451c08312f9) (w 0x20c46845818106 0x22ae0418a6a9153 0x9d2417c083105d 0x20c12842758106))))) (q (q (q (q (w 0xd06041834084a3 0x2b12456c08315e1 0x20c38548d18106 0x234e0418aec8e17) (w 0x25a313c0830c4d 0xf9c3e340838106 0x60c2648844812f 0x15ac14984fa908b)) (q (w 0x11441fe48d79256 0x23ce2b584f891cf 0x1392482c1550379 0x239a498c4c90306) (w 0xf414c493f8676 0xfc20949638076 0x16844ce497d8076 0x261e009868c930b))) (q (q (w 0xb5c4c4ca190f21 0x14742c8499d84ee 0xf5c27449d58ad6 0x13342e549e984ae) (w 0x280e2ea895093db 0x22e2505c5711171 0x1e7a506c62d0ad6 0x4c1994a6b859a)) (q (w 0xd4c1d28a718022 0x2834431435386b2 0x2a1e16687a49503 0x1e8a54bc4351395) (w 0xb343ce4aa7859a 0x240098014958b 0x4c3544aed8022 0x15c4578c0090022)))) (q (q (q (w 0x203c18088b91546 0x17642eb85d310c6 0x6ec04348b98c5e 0x2c1e23488dc95ef) (w 0x241c3e7846904e9 0x35c3d880ad13ba 0x239418083050606 0x22544be85cd0c5e)) (q (w 0x2bdc28040ad891a 0x124430b83cf06d2 0x16fc25a84bb11ba 0x2394540880e84eb) (w 0x22562ec85d70c5e 0x2b63c283e70159 0x267454b88951405 0x1ec441f8086912b))) (q (q (w 0xc0c43186b3091a 0x18bc44a8301060a 0x176c4ce8a971406 0x23762348800912b) (w 0x2b245cc5d91172 0xdfc45c88e50602 0x36c13b85d3112a 0x2a5c501862f061e)) (q (w 0x9d2056c5db133a 0x174c17087150286 0x218c4ce8a970c5e 0x17fc57885d7101e) (w 0x176450180ad0c02 0x9d41bf88dc84eb 0x17544318af10a7a 0x176454b899d061e)))))) (q (q (q (q (q (w 0x2b430085ff0b86 0x15ac54342759406 0x9d424686250bae 0x267454b8a030c5e) (w 0x12342b5862484eb 0x1e141bf84b6912b 0x21c3d888fb079e 0xc1418186b3140e)) (q (w 0x180413a86190602 0x18bc2ed80ad0bfe 0x2a5c4ce830f1406 0x167c4fe83fc815b) (w 0x202213ac51102d6 0x22e62ea83cf8862 0x11ac38e80b504f1 0x206c0b588b904ea))) (q (q (w 0x2b454b85d50b42 0x16862ff8a0a84eb 0x1f0c2c081bb1145 0x15ac49588ff0a7a) (w 0x2a042e185af0b82 0x1c540a18b0706d2 0x16845788985016a 0x1754431880f101a)) (q (w 0x175c31785d31546 0x260c47245818bb2 0x20022d0c62f0b02 0x22542ec880d016e) (w 0x9d431780ad0b42 0x175c5438a97133a 0x1ec441f87f8816f 0x176c43186b3091a)))) (q (q (q (w 0x18bc05b83010606 0x2de4ce8a9704ea 0x16062ec85811001 0x24008833510bd) (w 0x201a1a0c4690682 0x18942ff83410ad6 0x2a8c2c0848d11ca 0xdfc2eb862f0ba6)) (q (w 0x15c430f4581861e 0x123423183410bfe 0xc04431878d0f0a 0x175c2ed837f0b02) (w 0x2b413a862f016e 0x267418785d3152e 0x9cc54e40ad92f6 0x9d61f785ca816f))) (q (q (w 0x29621a0c35309c9 0x2da2c0c1b5016e 0x171c0da84fd156e 0xa6c2e18a0c8b43) (w 0x174c0da83010556 0x2bc38140ad815a 0x280c17080ad0f63 0x2a1a056c5db133a)) (q (w 0x2b6056883f8bae 0xb0e3d982c30f39 0x140244ac2d70f69 0x13e2451c571099e) (w 0x28b2360c5010d82 0x146c02848b98862 0x1ef42f0877880a3 0x239609c80ea91bb))))) (q (q (q (q (w 0x239247dc055010d 0x12c075405580aa 0x6b60d688ce8097 0x20a2467c1b909f9) (w 0x4c34f48e59092 0x21a47fc0090022 0x39407580cb00a6 0x24ae00886e8920f)) (q (w 0x261630084930c3d 0x21a4eec51f14f9 0x81a4fec1450266 0x63c3df4a0b83de) (w 0x17fc20a4a2d86b2 0x9460da8250882b 0x229a52cc3590801 0x229e15689fd0376))) (q (q (w 0x4a52cc5cd14b1 0x24aa53ec5ff0c02 0x1b8a495c0090026 0x2b60568a81859a) (w 0x170c4ce8a0d1405 0x174c53580cd15ca 0x267418080ad0bb2 0x1602056c9b71406)) (q (w 0x16d42e381b500a2 0x225c532833480a3 0x2b441f4581819a 0x20fe26888ce815b) (w 0x9ac268817502bd 0x2af20afc2a7036a 0x233e2e88281030a 0x182a4dbc1390fd9)))) (q (q (q (w 0x17a501caf50d06 0x1e408a80e1004e 0x1d74162873e941b 0x17c455042c591b2) (w 0x1d3416d870091b3 0x2a5e16b876e94cb 0x2e254eca511311 0x17d430640b98146)) (q (w 0x2a8e16487a09543 0x1c7255bc2db0e2d 0xb6c3504ae585b6 0x2bde2e8839c95eb) (w 0x2c1e0bc818b0029 0x2c2e0be81910d85 0x1b0619c82290d81 0x2c3e3c1811b01fd))) (q (q (w 0x1c3247dc03911f5 0x4b407f4b1386c6 0x155411e820a962f 0x281650289aa9637) (w 0x13c258ec0b30f65 0x382304c5a30c12 0x1caa09cc0530272 0x4b4043472b866e)) (q (w 0x2c7e026813901c2 0x2c860ba81850d51 0x2c960ba81850d55 0x6c40eb4b2784f6) (w 0x13458f82390302 0x6fc02f42398006 0x4b456780e30546 0x103c2e4808100f2))))))) (q (q (q (q (q (q (w 0x17cc1b589270fbe 0x2dc49341bf819a 0x55429847df8b92 0x2b3e1548a50924f) (w 0x2b3e56782a91311 0x1fb258fc5cd15a9 0x25607380e5012a 0x2da594c5f3019a)) (q (w 0x2ca4073804f809e 0x17cc06681bf1152 0x6fe21482c2816f 0x282453280b70ed9) (w 0x208205bc4eb0eba 0x6fc05b826b1652 0xb243ce40b7959e 0xd34291837a837f))) (q (q (w 0x299625f8ae68587 0x2dc567845b14a1 0x39c027836a816f 0x17cc06688a91652) (w 0x13c21087b4809f 0x2de05b8acf09d6 0x2dc22dcaa30f6d 0x9ac0598820816f)) (q (w 0x294413582a91652 0x2ca2573c989159f 0x2c72595c2a904d6 0x2b9c13582a90852) (w 0x26dc0724acf959e 0x62c0bc8015018a 0x9ac16c875304f6 0x2b9c2f88ab70552)))) (q (q (q (w 0x2dc56788150f6e 0x22a606688a8816f 0x39a4dbc3d70705 0xc2c4b14acf818a) (w 0x1fb258ec07d00fe 0x1b1c06280e9013a 0xe0c1c08351116e 0x1641578527035a)) (q (w 0x26de29489b6965b 0xe02597c03901cd 0x2cc602c834d0a4e 0x2a3a027c2af009d) (w 0x212412a80c90fda 0x22a44104255855e 0xdac05b82af0fdb 0x16b415784269043))) (q (q (w 0x2dc5738821084f 0x226c0c281e09043 0x9ac157852904aa 0x2c74027836d165a) (w 0x208405b82af15ce 0xd4401e8332809f 0x226c1578565035a 0x14a41578acf0702)) (q (w 0x16b42f9836d15b2 0x2b9c1358821009e 0x1002027c0b7055e 0xec0ba8abf0666) (w 0x1744073828115b2 0x2c7456588e4835b 0x6b402785f1036a 0x9ac05b82af159e))))) (q (q (q (q (w 0xdac3f6404f95ce 0x2dc157804f00b2 0x95605b8ae7084e 0x5d40c385851579) (w 0x13401c85d10502 0x57c360442780b2 0x26ac56580c5010e 0x17c459581b50fe2)) (q (w 0x134029842704aa 0x2dc157804f0072 0x6b2027cae704d6 0x9ac1578427159e) (w 0x57e0278956816f 0x9560278429102d 0x20222b2caad04f5 0x1dd212ac04f04aa))) (q (q (w 0x1e9a027c04f02be 0x2bdc027415f85a6 0xbc200404f84aa 0xba43bb4255957a) (w 0x8d400d458585de 0x195c362864d8c9a 0xcb423f80c30caa 0x23dc01983bf0ac6)) (q (w 0x209c58184f304ca 0x11fe0d0828503f2 0x1b062e78b0b0505 0x1a623f6c1910da5) (w 0x11fa3f8c19102fa 0x1d0a23fc50b05de 0x1e8a410c2c905b2 0xd0c26d489b8592)))) (q (q (q (w 0x239616487429153 0x2a3e3a282d10f21 0x18e2556c2f70f21 0x30c32a86570c9a) (w 0x98c132810f0ac6 0xa1453d81f9104e 0xfd2087c2ef0342 0x142c53d81f91606)) (q (w 0x55432843f58342 0x1e820aac4fd09ee 0xb5c3ad464d93ca 0x195623e868e8ca3) (w 0x1c9c32bc2c90e49 0x2afe016835c8d1f 0x1dda3f6c17d0fd9 0x1e7a3c3c7871412))) (q (q (w 0x2ab457d4acb8592 0xd41444acf8f6a 0x49c0944ad98066 0x4a61698790824f) (w 0x6844184ae78e0e 0x25062de894095f7 0xe6a585c2c90eed 0x23dc30684790aba)) (q (w 0xa2414681990b4a 0x85414542898bde 0x49411a8312842b 0x5f40c886a2824b) (w 0x16960c582828737 0x263c144c0bb0511 0xb6434a48f786ce 0x2cb616487a4963b)))))) (q (q (q (q (q (w 0x9642e489790519 0x2cce21481be92f3 0x13ca454c16d1151 0x2cd605d840f06c2) (w 0x1eea4bcc5bd12f1 0x1f4c46187911646 0x2cde35c83ef018e 0x277a59cc4290f65)) (q (w 0x2ccc59c4b3b8342 0x7e45818b349667 0x299a59ac1a10a16 0x142c27a885b06c2) (w 0x66c05c4a678342 0xbbc1fa847e8173 0x2cf613683a088ff 0x2cfe06d847f1659))) (q (q (w 0x6343238adb1679 0x17bc4be82d911ca 0x100452c8353167e 0xf9c2e883ff08ce) (w 0x230c1b3828892fb 0x184c58b84988513 0x62c031825f12f2 0xf9c2e883ff08ce)) (q (w 0x2cb41448abd11ca 0x36c23f82ef05b2 0x11fe4be83e70ba2 0x11fc4bec2c90e09) (w 0x11fe58582db14a2 0x2c5e1468a5712d9 0x195c599804f08fd 0x1e1c32a8aca88ff)))) (q (q (q (w 0x1eea23fc04f08fe 0x1ae458b890b0512 0x19561f38aad04b6 0xa0c3dd88f704a9) (w 0x2cdc4bc8b350d82 0x17441f3896d08f2 0x1de432a875f155a 0x1de45998acf0e4e)) (q (w 0x183a027c04f08fe 0x95413d447f94ae 0x142c1fa810e8cab 0x13c22d410f85de) (w 0xfd60c185b8809f 0xef61df83bd0c21 0x228443581710d85 0xad44358b2682e3))) (q (q (w 0x1e1e282893a8b73 0x1d1249dc2b51509 0x9ec3dc817f15fe 0x22443af81710b9e) (w 0x24ec5284979933a 0x5fc3a84a579042 0x2ab615a827b05b2 0x13c52b85f512f1)) (q (w 0x1dac49d874e92f3 0x25e43d982d705b2 0x61c4674979809e 0x6b41f588cf8502) (w 0x174456041ad884e 0xad42e88670884f 0x19c64bc804f14a2 0xad40b84ac19312))))) (q (q (q (q (w 0x19c456081718ba2 0xa02338c04f12f2 0x2a14474497984de 0x23a616b876f056a) (w 0x16ac45884ed0c19 0x13a276c25b05de 0x13e33887b711d2 0x13b43b1840912d9)) (q (w 0x1002204c5f505de 0xd344a784ed8b12 0xd34276890e8b13 0xad4435856489db) (w 0x22c60c8827a8ce3 0x298c34d4ac18d36 0x9fc2e4826d04aa 0x2532567c86b04f6))) (q (q (w 0x2a143ac404f809e 0x1bc258bc2b505b2 0x183a593c4351066 0x9fa2fdc5fb08f6) (w 0x1a5259ac26b054e 0xb243714b3784de 0x2cfe2a48604967b 0x10425a0c5450c09)) (q (w 0x166a5a1c3ef01a6 0x13c59e4b458aaa 0x10ae2158607061e 0x23b25a3c02d06b5) (w 0x285c30648ed82fa 0x10ac5514a1793ca 0x21ac2d6829c8857 0x1a62551c26b018a)))) (q (q (q (w 0x1a6638f818b02f2 0x5fc0ba81850d29 0x17c449946958d32 0x1c7e0c387f08d33) (w 0x1fc6196833109dd 0x4aa499ca850ea9 0x14c075406d80da 0x212455280868257)) (q (w 0x3cc0584a858a52 0x6c40ec40cf819e 0x2a162948849150a 0x135a552c0470391) (w 0x1a0a5a4c32b0662 0x244c34b4b8876 0x199c0d449878022 0x292c2618b030c9e))) (q (q (w 0x17cc48b41a989ae 0x199e22e8b3e8987 0x245e528893b11c9 0x28aa525c6c50519) (w 0x8840ad4a2b84d6 0x8861d98abe82b7 0x20fa55fc2b304f5 0x17a4451483f8be2)) (q (w 0x10562f484149147 0x23b24c2c5eb1309 0x127459348ed8b9e 0x2cfe2f98b42964f) (w 0x1a1a3b1c0ad0ec5 0x145c3ca4687899a 0x24c628d89308f2b 0x142422c5171089)))))))) (q (q (q (q (q (q (q (w 0x178c41840518b7a 0x20c602b89b68bc7 0x33a4dbc2a91545 0x18b445640cf84e6) (w 0x2576056895c915b 0x9422d0c5bd0b41 0x179c57d42518be2 0x2a8e2848b3a8bcf)) (q (w 0x24ca2cec59d0c11 0x70c0774609856a 0x16061f3858081df 0xa82499c11f1419) (w 0xad40d642a18662 0x10262ef8408835b 0x2b3a276c5cd09d9 0x174446745df8ba2))) (q (q (w 0x23de2f088f6919f 0x1a1a118c5130461 0x179455145138b9a 0x6b62e881ac8d0f) (w 0x299a506c50f139d 0x22843504a678bca 0x2a8e47d837c9143 0x2b3e00480130a61)) (q (w 0x2bee3c985fd0ef5 0x13ca59dc54909ad 0x392279c037006a 0x62c0bc8887018a) (w 0x1c143a1813d04f6 0xb6c21582c905b2 0x295c32b4b438baa 0x2d0e5a18b3c969b)))) (q (q (q (w 0xa025a7c2c9110d 0x13455e4b518322 0xbc1994b5380b2 0x24bc26f883f16ab) (w 0xff241fc4c90a2e 0x149c34b4b5786b2 0x2ba62658ae896b3 0xff25adc221020d)) (q (w 0x11fc4524b5d8442 0xfac55e447f8bfa 0x285e2f08a16957b 0x2c025afc55309bd) (w 0x9844a14b0184d6 0x2d8e2e28a4496c3 0x26402d80270d2d 0xe061a6838106f6))) (q (q (w 0x20d215ec17f0579 0xa2c14681a50346 0x1a5e1548b42834b 0xba43ce82e90dc6) (w 0x2312174ca510b0a 0x10ac378458580b2 0x1754303830f009e 0x1a5e34b8a508857)) (q (w 0x1ba600580030dd1 0x166234bc6971679 0xcb44fd48c58a52 0xc4a087c5d5021e) (w 0x2934341866300da 0xef424084830c7e 0x270c092864880db 0x22a42d584510d8a))))) (q (q (q (q (w 0x151426085610c0a 0x199c1ee848300da 0x25b423c85f50c1a 0x43c164842d0f2e) (w 0x175428883bd15b2 0x2cb447b879f093a 0x10b43cb896d08f2 0xef456c810f0592)) (q (w 0x10743e4406d8baa 0x1e5c03687d511ee 0x25b41648479085a 0x17541de8ad9021e) (w 0x1b621582db1616 0x1a5c0368b4d1679 0x1612036c89b05d2 0x6fa087c2b50a52))) (q (q (w 0x2984270406d80da 0xba61d98b46824b 0x81a1dec4791405 0x5844474207847a) (w 0x120e1538a8487bb 0x21ca2b0c5f51439 0xa0a2c2c7c90d92 0x1612324c5cf0322)) (q (w 0x4456745858fde 0xaf413f43a5874a 0xb9c3c442bd8506 0x5fc58446638f42) (w 0x148c2c8469784d6 0x15a41d246c98aa6 0x21ce1a184d68f93 0x22a640c85cf0ee5)))) (q (q (q (w 0x7e247bca6d09b1 0xb6c4be41f98182 0x210c030808692fb 0x280e24983529387) (w 0x2876237846715d9 0x236a530c35316bd 0x4440a7807b048e 0x91e47886948223)) (q (w 0xf9c46dc5d110dd 0xa261f3828894db 0x2a1613582a50535 0x2bb61f583e901ed) (w 0x18a2584c5d11669 0xa542ff85cb0a76 0x9ac2e888890022 0xb443d1453b8bda))) (q (q (w 0x23aa5a3c7551687 0x2d7e13580b30552 0x62c547c821151d 0xee45474b658772) (w 0x14c430c841696cf 0x3ec1f38889066a 0x53c1fe8b5f00ee 0xee42f6826b0ba2)) (q (w 0x2d9414a83090552 0x1ae207dcb6715de 0x5043cd86b50592 0xc2418383b901f6) (w 0x1fec505819481f7 0x41407b800b001e 0xe5c1cc846f0762 0x2d9407d822106ba)))))) (q (q (q (q (q (w 0x3ee18483071612 0x174457785a50669 0x18a423787c8852b 0x65407e82068c33) (w 0x21ac12f8b350a76 0x14d4007800b000a 0x17442ff85cb0a7e 0x442f683eb04d6)) (q (w 0x56229dc46f08ce 0x17444af415994fa 0xbe135825f005e 0x97a30cc4670c31) (w 0x1b0a314c26b16ca 0xee4314879b969e 0x18a45778a8e8c53 0x119c23584970a76))) (q (q (w 0x2c7436044978772 0x19240be87cf07d6 0xee41d284971602 0x9ac12f846f0bda) (w 0x27ca24bc4670ba2 0xee42ff8a830592 0x249a29dc46f08ce 0x3fc44482a30056)) (q (w 0x186408b811d0242 0x14ec24b807d0612 0x9ac12f85ed0ba2 0xee4017879a8613) (w 0x97c18483e702b2 0x174413585ed08de 0x14d429f8206805f 0x22242e5819501fa)))) (q (q (q (w 0x4406985ff0f9e 0xbc002800b019e 0x2cd418483e702b2 0x17b413585d104be) (w 0x248a017c46f08ce 0x14c403b807d029e 0xfa45478aef0b4a 0x9ac2e885c107d6)) (q (w 0xaa401785ed0772 0x3f40178a4481fb 0x3dc07d810281fb 0xfa4298807d0a7a) (w 0x174430385c107d6 0x21bc01785ed04d6 0x223c35140fb8ba2 0xa5401e88a30d3e))) (q (q (w 0xfac1f48531074a 0xd2419d886f1306 0x5840c580fb12b2 0x17445b38aef04be) (w 0x3f401785ed04d6 0x3ee0be8336805f 0xee40178b01151d 0x3ee0c880fa805f)) (q (w 0x1744135802f04fd 0x1d140b48726805f 0xec59740fd8f72 0x56654680e6829f) (w 0x81e2e882471441 0x156a14ac5251689 0x42184c3970746 0x23ca24bc5590aa2))))) (q (q (q (q (w 0x44431b45318bd2 0x18c344818b020e 0x14d61f38a448223 0x2d021ebc3d70b31) (w 0x2374027453b8bee 0x14fe13686c28a7b 0x23222acc115161d 0x1434552455b84da)) (q (w 0x18662fe8a308bef 0x1ee2314c2f708fd 0x192639387bb1076 0xcd2344c2d30e01) (w 0x149c598890d02ee 0xb5c357452796b2 0xd2453846c18d72 0x17241d2479b869e))) (q (q (w 0x1f3e13788ce8f93 0xa3c145810d0185 0x22d419e8b3a8187 0x16ac0b783e307c2) (w 0xcf61d583da82df 0x104a1f0c1450651 0x1a621f1c3ef018e 0x16aa2d0c51f0b42)) (q (w 0x976056825d0bfa 0xd7e01683b306bd 0x21da1d9c449126d 0xdd41f1833304da) (w 0x29f41f38a630802 0xf8c24986c30f36 0x298c35c85eb10be 0xf9c200834906ea)))) (q (q (q (w 0x14f446d8ae690ef 0x10041ba889710ee 0x1324490437587ce 0x1eb41f38ad490ef) (w 0x173421084330f6a 0x230c44787ba9147 0x1b0c56d80c702c2 0x100419d8a6315de)) (q (w 0x14f245ac5d107ce 0x14f61b388fd13c6 0x1eec45a80fd111d 0xdd419d879b0a7a) (w 0xf9c1ff840108ce 0x1b943da87ad0f72 0x10d421084331146 0x174424e81c30d72))) (q (q (w 0x13721bac99d0ebe 0x7c4547453d8a96 0x137453989c49147 0x14742b38592916b) (w 0xdd61ba8b389193 0x233e2a685530011 0x66c1a2c34503c5 0x1834297834491b7)) (q (w 0x17d44f2819b0582 0xd1617b85e104c2 0x23760c581790d45 0x3c0628a050539) (w 0x1eea479c2a904d6 0xb4c3d247bb965a 0x9ac1528b289243 0xee43dd49238f76))))))) (q (q (q (q (q (q (w 0xb3e16787a4924f 0x201a49bca4f0d05 0x1be449389598862 0xb443d249239246) (w 0x201a493c8dd0eae 0x203c3dd841d0772 0xbfc31349239246 0x2052502c3290646)) (q (w 0xe6c13d4a0b8c62 0x28c657f87569443 0x17e43d24a71849a 0x201c5058a710f4b) (w 0xe6a539c323063e 0x22a440c827b10d6 0x9ea1cdca7304ee 0xe6c493c8f1124e))) (q (q (w 0x256649389588737 0x237654a88dd04f5 0x4ec490c9210e35 0xe6e1cd89590df2) (w 0x20644548a951441 0xb3c38d481984ee 0xb3e46e87570276 0x9fc013825908ed)) (q (w 0x874351425984f6 0x248c3c685db04b2 0x2a541cd82e5059e 0x11ec49b421d8df2) (w 0x15242a2896d0c1a 0x17d42ed851113a2 0x1cec49d8a3084b3 0x1f5455f816104b2)))) (q (q (q (w 0x1e3437c881905ca 0x1744403839b1246 0x207212cc21d0bea 0xc6c36a8259115a) (w 0x220a12cca0b0736 0x47c2ac83b7004a 0x1a0412b88370236 0x13541cd86d5049a)) (q (w 0x4ec1948abf1032 0xb3e0e182590df2 0x75452f87f501c1 0x29c440a82cf0e76) (w 0x206409d8abf0652 0x9642e888070df2 0x10c4490821d0f4a 0x9660a189ac843b))) (q (q (w 0x87610e8927100d 0x10c44038a6d1241 0xacc37c8425101e 0x150c4e242cf843a) (w 0x23da23bc4510737 0x21d223dc54b02d2 0x10d440a45598bfa 0x87415986f9059e)) (q (w 0xb3e1378888843b 0x283210ec21d0f75 0x2a1c3b946a38a96 0x134558421d843a) (w 0x1dc03f86b48dab 0xbc57a46f980fa 0x1b0c18584311116 0xa8c55d86e9054a))))) (q (q (q (q (w 0xec0058a2b1356 0x1dc01e800d0006 0xa8e359807f00fa 0xa8c38dc2cd0d5d) (w 0xb4c35042a38df2 0x34001800b0e77 0xa9438d47578df2 0x1ab238dc6b30df2)) (q (w 0x1b3c12c824d05a2 0x1d5c2f986cb11c2 0xf438d829905ca 0x17b436b85fd0076) (w 0xf635982a30df2 0xb1c445886f0d41 0x1abc15486e90862 0x1dc50486cf132e))) (q (q (w 0x17cc36585bb0b5a 0x3400580030d86 0xf418589630dae 0x1be415185ed00fa) (w 0x1ae201ec6b300fe 0x1b5c4b682ef1132 0x1a942078479091a 0x10a421886cb0d9e)) (q (w 0xec00586ab083a 0xfc01c800d0006 0x226212cc03d0bb6 0xa8e36080390076) (w 0x53c15982db0d85 0xa8c071813d0d42 0x2c00680390076 0x156435a40398006)))) (q (q (q (w 0x103c2f584790dae 0x2c01c891b10da 0xfc00680030076 0x176c03f807d00ee) (w 0x256a01cc259007a 0x16b42f58499087a 0x1084365886d081e 0x2c12c8039002a)) (q (w 0xfc00680030076 0x1cec443400380fa 0x23e401184d68017 0x8e02389d2801b) (w 0xad413d817f1041 0x71404581c68073 0xc8c12282ba8077 0x14942cd403d864a))) (q (q (w 0x15342c8403f84a6 0x1f628b821c80ef 0xdaa03fc8290439 0x13ac2b9414f89d6) (w 0xa8e275836c84b3 0x872163c4c90439 0x15ac10e430b899e 0xdb627b821c86d7)) (q (w 0x872207c4fd0439 0x13ec10e44c989f2 0x13de280821c899f 0x1aea0e0c4eb0381) (w 0x147410e44f989d6 0x13f628c821c89f7 0x14aa280c5f10439 0x148410e451789d6)))))) (q (q (q (q (q (w 0x146e28d821c8a33 0x87228ec51f0439 0x17a410e451f8bde 0x6d60da821c8a43) (w 0x872268c4d10439 0x15c410e452b8ace 0x15ae2b6821c8acf 0x8721b3c3670439)) (q (w 0x6bc10e41b98372 0x6ce0d9821c835f 0x8720ddc1bb0439 0x212c10e456d9186) (w 0x15ce487821c8ae3 0x8722f4c9a90439 0x278c10e45ef92e2 0x1a96507821c8be3))) (q (q (w 0x872356ca370439 0x26bc10e46af947a 0x1ad6508821c8d67 0x8722a3c5470439) (w 0x2a2410e46b9925e 0x1b06545821c8d77 0x872365c9290439 0x276410e4225844a)) (q (w 0xe3e1c7821c8d9f 0x87236bc82f0439 0x1cc410e46e991fa 0x1c6e3ca821c8df3) (w 0x872398c98f0439 0x235c10e473b9262 0x1dce4ea821c8eaf 0x8723c6c8cb0439)))) (q (q (q (w 0x229c10e4415882a 0x1e96422821c8f2b 0x8723ddc9dd0439 0x94410e405180a2) (w 0x1f5646c821c84a3 0x8723faca7f0439 0x13b410e415582aa 0x201e566821c89db)) (q (w 0x87234cc6990439 0x242410e480f907e 0x206650b821c902b 0x872298c5310439) (w 0x13ac32445a18b42 0x207643b821c8c93 0x872144c2890439 0x13ac479421d9192))) (q (q (w 0x15bc181862489d7 0x157423c86149043 0x2ec27b86a9082e 0x229414289430332) (w 0xcdc19c833513ca 0xc2fe82f704c2 0x18563d88778882f 0x6f233bc3650ced)) (q (w 0xc04348298436 0x1a060018680810f 0x8f210fc003043d 0xc3fc423d8006) (w 0x1fee00187fa8ff3 0x1f4a3ffc0030ffd 0xc1ca47d38006 0xcde0018336872b))))) (q (q (q (q (w 0x22da1d0c0030741 0xc1cf482f8006 0xce60018338873f 0x20b2199c0030665) (w 0xc31a482d8006 0x7f600181fc8c6b 0x151a41fc0031091 0xc52d45478006)) (q (w 0x1b1e00186c6908b 0x22aa424c0031099 0xc36b484b8006 0x213600188ac8daf) (w 0x189a437c00311a1 0xc3ca46278006 0x21d600189068f2b 0x94243bc00313f9))) (q (q (w 0xc39542518006 0x220e0018b1a8e57 0x1622213c003084d 0xc27645898006) (w 0x203e001880e89db 0x11fa241c0030905 0xc567447f8006 0x226600189c29117)) (q (w 0x18a2453c00316a9 0xc3cd46298006 0x3ee00180fa8f37 0x2a4a001c0031409) (w 0x147c2e548a98ba2 0x7cc0e448ab87ce 0x22c01841f3838e 0x4344898b15041a)))) (q (q (q (w 0x96c056828f1216 0x26c04340318342 0x22e191821b0226 0x6e435689930535) (w 0x43606088a48137 0xa62089c0c9010d 0xc64313829b8192 0x95c3ff4319856e)) (q (w 0x22b615683230652 0x16862d080530ffd 0x22b419082fd10ed 0x230e43b80e8916f) (w 0x133a464c05301d1 0xdac30f48cb8a3a 0xaa41358b5091a3 0x23662f684ea91af))) (q (q (w 0x1a0246ec36707c5 0x23ce45b88e18266 0x23f6136826f0029 0x241e290836b0c41) (w 0xce2484c2b712cd 0x257c151490f899a 0x244e1a685cd1662 0x1e8247ac8f501c1)) (q (w 0x24123a9c75305a2 0x9843d0421b8436 0x1fe248dc2e5050a 0x24864268321028a) (w 0x2b0a095c1450255 0x248e2e083e707d2 0x287245fc523117d 0x4441e282010a72)))))))))) (q (q (q (q (q (q (w 0x174412f88fd00c6 0x1d4c1248a970ea6 0x36c2188803156e 0x5fc54b4111861e) (w 0xa7a088c7530222 0x198c1e1420184e6 0x1bd214fc7a10f12 0x1dba088c11111d2)) (q (w 0x4443db82cd02ba 0x81a088c7a10ea6 0xb4c3d0420783e2 0xf16122883c8787) (w 0x22ba03fc5a100fd 0x14e643b81b1123e 0x26dc062831b01c9 0x9ec0bc818b002a))) (q (q (w 0x16863db8753116e 0xacc331c62d1241 0x272c3b7483d849a 0x20ce419880291d3) (w 0x13c215813b1399 0xf0c38b8803102e 0xc92215c83301b6 0x2c8c3d0491b9236)) (q (w 0x168440b8789123f 0xc3c12682b3107a 0x1d4c4e5876f08b6 0x248641981110e6e) (w 0x13ec05d805f11e9 0x9842d88819051a 0x26542fa87a104fe 0x1e2442988fd05ca)))) (q (q (q (w 0x168450a831f102e 0x444159883d15ba 0x4ec3a9824d061e 0x25ac3fc45a18e2e) (w 0x10ac1bf862d064a 0x4ec2d0876f015a 0x200c3a9830f049a 0x248441983c30e2e)) (q (w 0xacc50a442b88b6 0x1df441587be8b43 0x205a401c5c706b2 0x1cdc38b886f123e) (w 0xb843a9824d0222 0x1e2408882770576 0x9fc0c588fc9057 0x10ac2e8875304f6))) (q (q (w 0xa0c1a788fc9067 0x21be21585d1129e 0x23d6088891f0e6d 0x23f41eec3dd0505) (w 0x1744200833b069e 0x10ac40988eb07ce 0x1dbc4158af891d7 0x84018482b91d6)) (q (w 0x5ac284888f1176 0x23ae2d68a788a13 0xdbc3f986cd0a11 0x142606d81110e6e) (w 0x21be447816110dd 0x1cdc491855d0d0d 0x20ca47ec42b0222 0x23f4027891f8566))))) (q (q (q (q (w 0x21bc19d88eb0802 0x20ac284876f0ba2 0x204c2eb842b0f12 0x93415688b68a13) (w 0xa02027c753009e 0x23a2415c8d9160e 0x10ac284845b0772 0x8b4563891a8a13)) (q (w 0x8c42fb855d0f6e 0x1b343c481a10d0e 0x1cdc40987f30f9a 0x8c628487e50222) (w 0x1bd411883b908b5 0x10ac28481110a2e 0x13c154882a8463 0x175c088875304d6))) (q (q (w 0x205a027c42b0ba2 0xa7c47a87b7107a 0x8c402787890342 0x175c08887370ea6) (w 0x194c1b889fa809f 0x13e02788e88463 0x148c1a6864b11d1 0x101c412842b0ea6)) (q (w 0x184c3e9429f809e 0x31c2de85eb1112 0x205a1b8c3e707c6 0x267c1a945098c9a) (w 0x1734513898514fa 0x280a289c51302f6 0x17ac289885f0ad2 0x5ec2aa85cd144e)))) (q (q (q (w 0xdc400a8509099a 0x1d4c44b878914b2 0xa7c40583e7009e 0x563ed814f0856) (w 0x54291834d15c1 0x13c21587530aaa 0x272c580876e802b 0x6843c4842b0ea6)) (q (w 0x44439b804f002a 0x13e118888e802b 0xee440b8b230f11 0x1e8416487b70c5a) (w 0x10ac00a81110e6e 0x206200ac9cb0ede 0xe3c474423185ee 0x268a14fc0150ea6))) (q (q (w 0x10ac3a98a1d067a 0x41457683fe867b 0x15ac19e83fd0442 0x10ac424813f025e) (w 0x1d4c126829f002a 0xe245768254820b 0x287419e811b0a9e 0xa7c215810701fe)) (q (w 0x1d4c082884f049a 0x88419e83fc8237 0xa7c215811b00c2 0xff208dc753049a) (w 0x46c2958a1d16b6 0x41414f80150856 0x4141e18716820b 0xdcc200410588b6)))))) (q (q (w 0x8963ab82248237 0xbdc14489431015 0x5440b87a104c2 0xee43c485db020a) (w 0x20cc15986f50856 0xa2622d89cb0ede 0x248c112811b0bd1 0x20cc144836b0a42)) (w 0x272c3b7845b049a 0x4443a9810509f6 0x82c0150856 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1338767792904755849467804898082820),(1,9445602261634724995232),(4,128657491853445),(5,89070912028804),(6,3984965150914137309189),(8,128657491853459),(9,128657491853475),(10,15033229408),(13,468400752277372933),(17,31435871668052554829561881),(23,1148535015250239645),(24,1159778963441849483020442328873608635834482692),(28,99517144965185),(29,468396903785332753),(30,633883637795493608715499864216),(31,9445795941159391469737),(33,3837377657284981891077),(36,11953868503918762827780),(37,828750302635237509),(39,3800484182882397790244),(40,8449437548707738624102),(42,905324690708570257),(45,756688309946753156),(46,900803498022609028),(47,900812294115631236),(54,1026937271796375576),(58,14942214005766452543494),(59,9445804951658792001744),(62,15638241382),(63,58337460022480482969264230),(65,9445602261633181343881),(66,1067481769849749549),(67,11678236816),(69,77378373754333815217905815),(74,9076626847213796139158),(75,1031445275377049801),(77,40878466845031459660372780120577851494),(82,1926992330709070757955680631570436),(85,117659959255191),(86,974901),(87,106115087179830),(89,117110337872050),(91,959367338091946137),(92,114345842532034600351768466014761019031556),(97,688330328327437770552456183826),(103,945856537733341331),(107,819742003801809042),(108,963870386419851410),(119,990908476992716841),(125,1031440325292630162),(126,8412580083309285474341),(130,140753864753248),(134,572004985391734809),(135,905323042515001497),(136,15033770080),(137,824254399589310608),(146,604186074354943536047022768328),(147,123616244075262640916799494),(148,12885426205),(149,869295894494912657),(156,6789163013784072274065),(167,13423403111),(169,29620711947609596695445539),(170,609136625364764877852272533606),(172,7896035225944951242888),(173,100067035119783),(174,106115020202153),(175,17046683677),(177,3837170490052855488520),(183,11145265872911853645257592385191572159207764672518),(184,7859177766045869088832),(210,19608202219155280939571775580621897732),(211,10846928735012546469922),(212,9866295829585907323077916081015823115552981106728),(213,10847144912193109418018),(214,7859213794843492163737),(215,92919941062758),(217,96218610196582),(218,100616656707686),(220,100616522457190),(221,100617059360870),(222,819750800968704162),(223,14227767361),(224,819750800901554279),(246,56631627194404),(249,468399103009931272),(252,3800421126440300650521),(253,1153052362061488304),(254,58337423119983486424031373),(255,1031445275242553477),(256,9076626847212990832787),(259,64382421166454404338262056),(266,4353931535042644164655),(269,819752450236145829),(270,9445795944457456451686),(271,131403519107230),(272,125357748953229),(280,609136625364445089288950341687),(283,14905257468874591666192),(284,455617249196601954610082660485),(286,11879686302),(291,7859141737248580796456),(295,1153052360249286801),(296,7121267468501817434214),(298,9003038045797384519845),(300,1144045712696524903),(302,572011034249224245),(303,117110136520868),(307,11145265872909527110849665386693454350641667293188),(308,4501537032622934810643),(314,75566940623001156840734867),(317,12349513892),(322,463904850171019305),(328,98967321321512),(330,9445764404414980137129),(332,855785096552431766),(333,7010591510957521100953),(336,250093812170447533423001124868),(337,14362927207),(350,73751559365971334055436440),(353,1031441426616492230),(354,12081004609),(355,15369789542),(359,959366236768223379),(372,116561655931021),(377,531457195314110505),(378,531457195313979417),(381,572022027821768727),(388,130307430506668),(389,15772442726),(396,77680605177708426292412569),(398,1148553157863170223),(409,108312768168068),(410,109412279795844),(411,116009349562500),(412,124805442584708),(416,604185469892033728732838142116),(418,314467599763850286837285593114),(419,481942341511651369),(421,1099004218328064201),(425,1053968221517553861),(429,954875284611965060),(430,1026932878649892996),(431,125358554259597),(434,179226167279687),(435,118210990497894),(436,14362935495),(437,17114718310),(438,9076870068534930620518),(442,864777446627999785),(447,121501739647029),(448,70126147105811485945036952),(455,125906229502054),(456,14942340130748496445506),(457,106115020169253),(458,112710814679172),(461,15905841244),(462,134152700993689),(463,120407396073604),(464,129203489095812),(466,75566940623005555088785586),(470,6789217030038277103708),(473,14966546578),(475,6346400623618463760516),(476,117110941868213),(478,4523291815260892398415288331763778),(480,1098978926540390553),(482,9445602264933125693609),(483,9261373532570748764310),(487,139652204838937),(488,391847256132993049),(491,9445804950007443751057),(493,1008921229187940496),(494,9002826357366263160900),(495,4501537032622934736915),(496,9445602261634255102097),(497,1108003719121936531),(498,14647120165776485146642),(506,9113754549483296104617),(510,14765695172),(514,134154714382515),(516,4685936913316963606581),(519,9076843043636752203878),(522,1153061708111528038),(523,40877046982260345371783521509178679321),(525,109957001945146),(531,959382731456159913),(533,15034122336),(543,1108007019066613958),(547,74357940935343790536409266),(557,15033958496),(560,77380624392205599041650760),(569,11543158828),(570,995415378645057565),(571,15906611327),(573,468429892758118441),(575,532377692877512937750139461687),(577,7416415375880193605790),(578,125356405981243),(587,1067479020399337619),(588,1144037465621479582),(589,1144036915530088606),(609,7932928714643804045465),(612,9076870068534930358374),(615,1071984267951915110),(616,15235047526),(625,1062977070777794724),(628,77379812740001846789742768),(629,74355690229874573739974759),(630,1031441426146566246),(633,531481937547378695),(635,9076870065234516426854),(636,100067035111527),(637,15638012006),(638,128108474212454),(639,99517815881786),(640,16577388646),(643,486445391383535689),(651,1049464070926041191),(652,128106594902118),(653,128108473950310),(654,15637749862),(655,16577650790),(656,17114783846),(659,69219342060636069860417682),(661,16040943718),(662,125906430894124),(664,1148545463496261734),(666,120960709206197),(668,477900472504160116484951253145),(669,7181475932),(670,468429891147505700),(671,7084364974253111541824),(675,7121267469050499432550),(684,572022030170808375),(685,134152566710435),(688,8523792463),(690,9371774751293033300094),(691,140203773485158),(693,16040452198),(694,968389382095683686),(696,1031442525658071142),(697,1031441426146426982),(704,604179726793211598816805068946),(706,529870376669163829950157144080),(708,1099004217455616181),(718,4686026994657910317094),(720,869294245495906437),(722,1098977826827509893),(731,3984965149811403989012),(732,9002965970608408698964),(751,9371972927269830566014),(753,463926292795432998),(755,3800484190580187258921),(756,9445881498006969516134),(759,134701919838310),(760,1148547113166618726),(763,3800358068347996520473),(765,572022030372397118),(772,8412530542063110619180),(776,69826371108926),(778,100059853537308),(780,572022031244550199),(786,1153061708313116862),(787,106114751733918),(788,64987511337587028533927991),(794,1153027619761332384),(795,9002875898615794270360),(796,14499438098204019703812),(797,1825580282690812405835944039596036),(798,14647012050793696116740),(799,14794766178158820032578),(800,14610172612439680614406),(801,7121298997547969519769),(802,15089787958356128956422),(803,125906229543085),(804,68915856024422285364953133),(805,1044961020786155693),(807,14499618272979467206722),(808,100067638255670),(810,73752887671172173986726069),(811,11274821672),(812,3350807),(813,3252551),(814,27204003916433218269806615),(815,468429893160771625),(817,1148524020201029785),(818,125908847075529),(819,67076987985997),(821,3350823),(822,1153027619828375712),(824,9372044967270675587198),(825,4686022466316049661978),(826,89070240825423),(827,807172572763133256171920867363),(828,3252549),(830,572024229194113079),(832,12953460894),(833,33551602663466231138893870),(834,14610298737421724516418),(835,495452590638030889),(836,98966515966004),(837,15053020595190753755202),(838,900808995714924616),(839,12886278184),(840,3837386668332997222408),(841,15235457220),(842,815242252061605928),(843,1098978926540464297),(844,7010591510958326489190),(845,1144003375592931454),(846,463904850439495721),(847,1026909785281298532),(848,729668911339962396),(849,454910296507916324),(850,40878588658308655252281199112474664996),(852,963859390498111574),(853,954852191243370580),(854,1071984266945257574),(855,1071967224515027046),(857,9408902454660233035878),(858,9003074083390160969830),(860,1099008066819752038),(861,1108014716520022118),(862,810737003167514676),(863,756693258285949060),(864,129207046316134),(865,864780198695960640),(866,14499438109751106387972),(867,108314177724548),(868,9445804948358646309065),(869,69218936178212807294337126),(871,8781695138458540515430),(873,819744202422255670),(874,70126146975193350909665413),(875,9408744807231656869946),(884,7933045818130055766118),(887,8560248631284561657989),(892,40878710345366445172223426327276044390),(901,65893098789592479042961548),(903,386269332112014665571836854288),(904,1053962173263609884),(909,1031441426146500710),(911,1031423831544315944),(917,9003002016997143888004),(920,999917328266346598),(925,9003042540048679772262),(931,1053962173800874068),(934,12886179893),(937,15033794656),(945,34088551882774),(948,12886310965),(953,9445881513400602271846),(957,819722210310119483),(958,120960574849203),(961,720662812335161484),(963,531485236082286662),(966,9003074085041038983270),(970,7121267459704650645606),(973,1053962173867958469),(978,1099004214770999398),(981,16846069956),(984,106115086336028),(989,9445804952204587901030),(991,8707894651364685938852),(992,3837251552646923583513),(993,1099008615502201037),(995,1031445275242807497),(996,75566940623005555088842956),(997,7416383839136856023180),(999,64383048427811054256726163),(1001,999917328870736022),(1002,828762947690086502),(1003,109961364119576),(1007,968374537212338308),(1014,8449428540408032542774),(1016,531485236149411907),(1018,7933059328928937877606),(1020,140200686117008),(1021,12819243169),(1023,106115691372688),(1025,8449568150896902185082),(1027,1031433178601300070),(1031,73753182891128349166551142),(1034,1108014716520284262),(1038,9003074083387744747622),(1039,14362935448),(1040,1153061707239137455),(1041,14362542177),(1043,4058752127206357917737),(1044,819752450236145826),(1046,106114751766686),(1047,8560194562796574277764),(1048,110514207531153),(1050,1582191373794443236556237485244420),(1051,1026915284316102803),(1052,3984965149814423920681),(1053,486445391383207977),(1054,1148524019999678617),(1055,11879653534),(1056,13422362689),(1057,8707917141872414662796),(1058,1058471818124632210),(1059,1044961022799421613),(1061,77378373727311667429384349),(1062,140200686059680),(1063,1153027620231028896),(1064,139651399745662),(1065,17047142519),(1066,109962706092085),(1067,13422362677),(1068,14832058476),(1069,4058752127205888016406),(1070,134155184283795),(1071,1108007568553976006),(1072,66498447125093785481117828),(1073,14362787959),(1074,35667370430758769427669033),(1075,1108007568553975958),(1076,1004372544080232558),(1077,134152768102547),(1078,1108003720128938134),(1080,134154714497093),(1081,3984965149814424248325),(1082,7932928709695397691545),(1083,106114550341785),(1084,9445804950007913652393),(1085,8560158545546373832840),(1086,833265447134036008),(1087,1049448671051579432),(1088,9445804952208547520681),(1089,1031419433430794380),(1090,8412440461270913384512),(1091,89070240825402),(1092,959364587500781715),(1093,619044377583661507287331520658),(1094,1099003118413848772),(1095,56631627382820),(1096,833258850064269364),(1097,97318120980524),(1098,117660629778485),(1099,968391031162069145),(1100,71335257226218820917772445),(1101,15301640257),(1102,134155184333013),(1103,125906430894243),(1104,604170356437450395884398346268),(1105,1572909),(1106,69822948237334),(1107,108312969625746),(1108,959372835650158745),(1109,75566866754954021261688934),(1110,1153027619761160345),(1111,869295345141883030),(1112,125906430894213),(1113,34088551882790),(1114,604179122219364580645621506084),(1116,14228717593),(1117,30240126828564),(1118,9076626847213192241302),(1119,1031448573777617060),(1120,134154714382483),(1121,7121271970451103596680),(1122,9445804936813304217769),(1123,572022031244599351),(1124,6789163015433339715729),(1125,1071965574308085862),(1126,1148536116775272598),(1127,130307497607301),(1128,9445881521099733975142),(1129,1067479020399337635),(1130,8560118009301034098824),(1131,9003042532902390931589),(1133,2251609940123301666887350513639463),(1134,9076766468696171503718),(1135,15235514581),(1136,106114751668377),(1137,9371810715761507786807),(1138,11543257132),(1139,14295793757),(1140,15033860192),(1141,16577634500),(1142,1062977070777671843),(1143,8707908163813708046537),(1144,117110337872019),(1145,9445602261634724929689),(1147,486445941139406884),(1148,59380540940324),(1149,905319193217540233),(1151,1053967671761666148),(1152,8560248627436069265541),(1153,1099007517265797316),(1154,819750800968704165),(1155,1153061709118160998),(1156,70125113998057619821215897),(1157,463904850171043881),(1158,8560320698775009304709),(1159,125909316288644),(1160,9003042553245503996109),(1161,8449568162991865798759),(1162,64874877435911),(1163,92919000735788),(1164,968380035038970009),(1166,14631002263),(1167,1008912431551029344),(1170,990898031430934668),(1173,1053962173263577112),(1174,968375087236694163),(1177,60453338465722317271195801),(1178,968371786755547283),(1180,7121298991500185829529),(1181,99517413531801),(1182,1153051260939010159),(1183,14294949957),(1184,122060220711091),(1185,391847256133091353),(1186,454893802491289620),(1187,959374485118951588),(1188,531454995149824019),(1189,17046683713),(1190,17047224446),(1192,17046683701),(1193,17047126142),(1194,9002970490153102532745),(1195,139650862661685),(1197,134155184300245),(1198,30240126844950),(1199,134154848739524),(1200,106115020169380),(1202,40878122108421431849858254753900150822),(1204,860279345967980594),(1206,69826907979838),(1207,70125113957525223174881425),(1209,12885426229),(1210,14362542165),(1211,9445602264933326987424),(1212,1098979476296204435),(1213,11274723368),(1214,1278017),(1215,1153027619291398207),(1216,860244157367992361),(1217,16846127317),(1218,1153061708313092311),(1219,1053962173263970376),(1220,12886376512),(1221,1076482915011870838),(1222,1044956623343788230),(1224,1058463022769938569),(1225,1076465322825826422),(1228,1044961020786090153),(1229,1108007568553484435),(1230,1572917),(1232,9445602257235738886297),(1234,9445881512850846253229),(1235,905324691513933977),(1240,10469416988),(1241,1278005),(1242,12214255669),(1243,855784546662293651),(1244,1409077),(1245,633883637500336694137533497496),(1246,1044961020786090148),(1247,1153052361323290800),(1248,9445602264933259804825),(1250,8523710556),(1251,486445941139071012),(1252,8449410519962276364451),(1253,15033172021),(1254,87966634999861),(1255,3984965149813551734820),(1256,67077457846357),(1259,4353823444802960932889),(1261,38387305919409498479984711),(1263,4353927054535982620710),(1264,9408708773487305949344),(1266,69822948237350),(1267,19607695129203419520865495694713159684),(1268,77379812740001846319915153),(1269,128657491853370),(1270,75566940623002805772632227),(1271,1053962173263740972),(1272,1098979476296278179),(1273,1053962173263904832),(1274,1053962173263806516),(1275,3837107435809445978117),(1276,2576128492272046993798200480104454),(1277,463926291654434857),(1279,1098978926540431524),(1280,8412679162495584509989),(1283,1053962173263822902),(1286,486444290798067748),(1289,1053962173263708200),(1290,101167217877125),(1292,12886376507),(1293,116560312827963),(1295,797194311400996900),(1297,486445941138989091),(1298,100067638698036),(1300,564532698138107373520033136656),(1301,99517815881782),(1302,8707894651364685750405),(1303,125907034890421),(1305,116561118134331),(1306,212947450041573385342862540804),(1308,1031425481885761709),(1309,98966247530520),(1311,10201243706),(1312,12080128052),(1313,14227554329),(1314,120960574963893),(1315,959377233696555141),(1316,1153061708850094302),(1317,973056536625236998775969464324),(1318,33551602663466231138893873),(1319,499956736397221924),(1320,1474625),(1321,125907034874025),(1322,134155184283827),(1323,11342651457),(1324,125908377288837),(1326,9445602261633785397393),(1328,604185469892033728732838142157),(1329,1098995421161267333),(1330,56631627194409),(1331,8191322703126977765417),(1332,7416487442269720486038),(1333,14362001461),(1335,6494037635399687618700),(1338,3984965149812410720297),(1339,486445941139406916),(1341,4685936917165052977193),(1344,10200981528),(1346,9076667383459068944550),(1351,1573036),(1352,9445881521098995540151),(1354,1098984424098439315),(1356,139648446742587),(1357,1026919682362613907),(1358,1573044),(1359,1026937276964839561),(1360,69826908110910),(1361,62871559102898838361587865),(1363,15301640245),(1364,7084364974254185283648),(1365,1148555360443310255),(1366,7896021707999243059265),(1367,9445777915215808602288),(1369,572024229798092847),(1370,12081004603),(1372,9408668240540568248489),(1374,9003038045796712996996),(1375,106115020128409),(1376,76775238983076559679799422),(1378,14227767349),(1380,69826908110942),(1381,14362001473),(1384,1144042962843959422),(1385,463906499706937385),(1387,900812295256481924),(1388,4161200135),(1390,135802639523993),(1391,125909316837577),(1392,1062977070777934020),(1393,463901001746030614),(1394,139648446742593),(1396,1099007517265797284),(1397,12214255661),(1399,117110136479907),(1400,1053962173935091798),(1401,1099004215307944099),(1403,117110270763161),(1405,100064081920067),(1406,100065759371318),(1407,549494686386659373),(1409,54429986775078),(1410,995412078766850101),(1412,117110270763177),(1413,12214345782),(1414,100617462063273),(1416,128657491853377),(1417,7379400247656378327068),(1419,9371761233896007516225),(1420,128657491853357),(1423,125908377288905),(1424,7896021708000048857174),(1425,572013781484757033),(1426,7822234731705210650708),(1427,14228324449),(1429,118209782390937),(1433,14228652129),(1435,6678527593585029709868),(1438,10201079832),(1439,122060220588179),(1441,15301640237),(1443,15302230116),(1444,59380608049219),(1445,274854729019137883487955435547),(1446,10268188712),(1447,89070240825409),(1449,73752887671172171906097289),(1451,125908847075461),(1454,1026941675615355021),(1456,391847256401567769),(1457,124809335447733)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480542,get4 s2480542 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480542 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x46e082862d08b5 0x414319891f11d1 0x147c20b42258236 0x18ec40582cf002e) (w 0x2ec05e80ed0876 0xd140cd82d31286 0x279417b88a50ab2 0x1b3413082f505e6)) (q (w 0x5439b81f10f9a 0x1bd408888170baa 0xee43c4855b044a 0x46c31989cb0ede) (w 0x1e843a9842b020a 0x542e888e8802b 0xefc27740158856 0x10a43f541058776))) (q (q (w 0x46e12989088223 0x1ff2112c2cd0f31 0x60c40e42898ac2 0xd9c207429f8b9a) (w 0x2433a42cf8a3e 0x5219ec0130022 0x18bc00a41438286 0xdc63188014868b)) (q (w 0x520a0c1410029 0x11ac00a413d827a 0xe26315801486e7 0x521e1c3c90029) (w 0x11a400a43c988da 0xf361e680148857 0x5221dc48d0029 0x122c00a445b8912)))) (q (q (q (w 0x11ae248801488d3 0x52236c48f0029 0x129c00a4489894a 0xf4e1e980148917) (w 0x521eac3d50029 0xf6400a448d8952 0x123e256801487b3 0x52248c4ab0029)) (q (w 0x118c00a41498292 0x1296257801488c7 0x52232c4650029 0x4dc00a4487890e) (w 0x4d609a8014826f 0x52098c1310029 0x51c00a414b8296 0x129e25d8014828f))) (q (q (w 0x52254c4b10029 0x12dc00a44ab896a 0x12be2598014895b 0x126200ac4b90029) (w 0x12741ed4499893a 0x11c624e847087b7 0x266224ec49d0c65 0x18b441044b18a4a)) (q (w 0x12d61e586c88967 0x1562001c2ab0005 0x178430c44b78bc2 0x4ae15b812a8973) (w 0x46a103c2a5040d 0xab4479411b8a52 0x1fe15b807e8977 0x2982284c2b70a71))))) (q (q (q (q (w 0x14340114513872e 0x14e618789cc8047 0x69223fc5e108fd 0x178420b41a58bca) (w 0x15660a484a6882f 0x21c340856b0b31 0x17c43cd84008bc3 0x1bb22f8c36707ce)) (q (w 0x9ac13e82a90862 0x186621d85848c27 0x12a2315c3d30b35 0x103204ec4ab013a) (w 0xb1c477462f86ce 0xf643fc463189fa 0xf3421584a88c67 0xcf452482888c77))) (q (q (w 0x161428f895b08c6 0x1cc038806f0846 0x18ec1c6838b070e 0x1f7411287670ba2) (w 0xdac4c2833c8c9b 0x17643fe85851492 0x1bc32685d30baa 0xe2c1c3807300e2)) (q (w 0xa22326c63b071a 0x1fec3f786250bb2 0xcf427486c10a56 0xf4c254801508c6) (w 0x193631d864d09f6 0x141425f85d70209 0x19363fb864d0ca7 0xcf2364c5d50ac1)))) (q (q (q (w 0x148c254890308c6 0x173431d83d3069a 0x118c522464d8c9a 0x108c3f746cd87d2) (w 0xcf452485eb0deb 0x18ec36487fd0d9a 0x19d2326c64d0fba 0x19343b3467582fa)) (q (w 0x18643fe464d844a 0x1c403785d50bb2 0xe341c5838700e6 0x1ff421d86f48bb3) (w 0x186632685d90ac2 0x1b3621e844507f5 0xcf4215888d0695 0xd3429189030d9a))) (q (q (w 0x18643ee46f58b9a 0x13a230cc64d0dea 0x129c09084630d02 0xf4c159814901ca) (w 0x41625f81048deb 0x1cbc3a581690d49 0x8b441f823d0a86 0x17a43b9852106d6)) (q (w 0x1ff4235810509f6 0x18643fb83d30ac2 0x3922f4c64d0bb2 0x108c3ee47178292) (w 0xa222f4c7ef0bd2 0x17642f487378876 0x1e6c1bd45e98c9a 0xf4c24383670d82)))))) (q (q (q (q (q (w 0x16640e984ce8e97 0x21c234833c83a7 0xd240e9856b0a56 0x1934418837b0706) (w 0x10ac25341d387a6 0x21c3668117067a 0x15e326805706ee 0xe143cd843d1139)) (q (w 0x1744326856b00ae 0xe1208bc1d307a6 0x90423480570f36 0x193408b8599107e) (w 0x15e0e983d30ba2 0x166441f846b0511 0x1f741e980570a56 0x144428785050e5e))) (q (q (w 0x18643fb85e90a06 0x1d9a02bc64d0bb2 0x1ff202bc057044a 0x15c08bc6c90712) (w 0xd3421987dc80af 0x257c2c241d380ae 0x1cc038806f0842 0x15c1c6838b070e)) (q (w 0x74e2e681d306ef 0xdda082c5050209 0xdde11287670ba2 0xd9c360843f0f35) (w 0xffc08285d98a3e 0x1fdc11287670ba2 0xddc21987dd03a6 0x15c210858507ce)))) (q (q (q (w 0x1cc03883870716 0x2d8a02bc38d00de 0xb4c3cc41d38bb2 0x1ff43c0802f0e1e) (w 0x2b42ea85db0ece 0x1cc038806f00ae 0xbe1c6838b070e 0x10a408b40578222)) (q (w 0xf52088c02f0fd6 0x21c47d83830852 0xbc3f587310196 0xf541c1411786ce) (w 0x15c236808711f6 0xb1c3678227022e 0x45e27e83670ae2 0x1fba1bbc18712f1))) (q (q (w 0x1fac08b8571883a 0x10c43f54117805e 0x45e08b86ed005e 0x19d22b0c5db0ac1) (w 0x10b43f545d98322 0x45e08b87dd005e 0x17a61b383d306f5 0x161230cc36706f5)) (q (w 0x1bc20e84290bd2 0xe2c1c3807300e2 0x13ec01787eb071a 0x166c236821e8bd3) (w 0xec425484a70b22 0x17a41c18a9f075e 0x1f741b384fb07a6 0x1074214842d0b0a))))) (q (q (q (q (w 0xe1c039807100de 0xbc3f5838d0716 0x1fda08bc1170222 0x1d9c2eb85d9020a) (w 0x45a082c117044a 0x173c309421f8ca6 0x1bc082821f1452 0xe2c1c3807300e2)) (q (w 0x1d9c01787eb071a 0x52037cb3f044a 0x52038c3d50296 0xcf406b83c3026e) (w 0x17042ff86010822 0x4442b087fd0c46 0x189a039c06f0f02 0x52407483270196))) (q (q (w 0x15bc04340cb80b2 0x1cc2e0841101a2 0x1ff42f586230c4a 0x1d9c15880cb0ac2) (w 0x1c40378781044a 0x68427a40738222 0xefc1dd80cb8a16 0xa22068c1170bae)) (q (w 0x34439780730ff2 0x45c2eb811100e2 0x1bb2039c06f0f02 0xbc3f58431169a) (w 0x1e0406580730f5e 0x175c1df83bb00de 0x10b43ee406f822e 0x1cdc01787eb00de)))) (q (q (q (w 0x1fac2b881170bae 0x4dc043402f805e 0xbe02b802e80df 0x1c0c02bc2d30eed) (w 0x11342e54073815e 0x111422340af8896 0xca417f882c8197 0x35e42580d18646)) (q (w 0x1ffa074c4bb1159 0x24b41b441058296 0x129a088c807036a 0xbc41a4117879a) (w 0x8960178640843f 0x1d2144c02f0d09 0xbc3224075805e 0xe1e017868a867b))) (q (q (w 0x18fa1c5c02f0c9d 0xbc1c8438d805e 0x99e01782668723 0x49a1d7c02f13cd) (w 0xbc1504127805e 0x6a601781a88543 0x5ba0d2c02f0349 0xbc018416f805e)) (q (w 0x10ac2318a06805f 0x10ec1c48a488063 0xec62e9885310c6 0x12602486790511) (w 0xeee28f83e70c5d 0x23421dfc2d10e49 0x95c19243c38a42 0x14ac03b44458296))))))) (q (q (q (q (q (q (w 0x9ac28085ca80ef 0x103427d874a888f 0x112e1f3851f06ce 0x223a226c8511022) (w 0x118c56844bb90e2 0xd3404b89030856 0xfa423187c6812f 0x173457483408ac3)) (q (w 0x52c09b85e08683 0x263454f457186e2 0x15c430c84a70706 0x16161e984fb06ce) (w 0x24622e9c2b301c9 0x109440045d98292 0x17a60df87b28bc3 0x184e2f5843b0c45))) (q (q (w 0x21a30cc5290c55 0x155c3a342238446 0x116c24689a50b2e 0x4dc043856f0966) (w 0xc92315c24d06e2 0x1ec1ed462f8286 0x18fe169871287b7 0x8cc10f46418276)) (q (w 0x17dc0b18167045e 0x8e0d080470046 0x58e1598641064d 0x520b3cac50ed5) (w 0x18fc3ce422f87b2 0x4dc0a580868467 0x191611e85968c7f 0x216a326c5d512d9)))) (q (q (q (w 0x193e0d0850b0182 0x1c4c51982a501ad 0x88a06bc2d30f3a 0xacc0774115822a) (w 0x452329c3290447 0x24610582030122 0x8cc0a1813b164d 0x45442c8652822b)) (q (w 0x1ccc126879d0bf2 0xdac2cb411582ba 0xb943fc828507b2 0xc94222862a8467) (w 0x454519462b849a 0x10ec20641158f3a 0x157430688088ca7 0x19b233ac5930d66))) (q (q (w 0x22e437882b30c82 0x150c126867509f6 0x1ecc3ce85f9022a 0x19063ce85db0592) (w 0x20f4315cb270c55 0x190417282f71012 0x19063ce82c90f66 0x202441e89810c55)) (q (w 0x1ccc1648b230f66 0x19043ce826102fe 0xac414287328ceb 0x4542a180910cda) (w 0x19d4320879d04c2 0x2c8c4044115849a 0xf140b187330c56 0x58e12686410f3a))))) (q (q (q (q (w 0x28cc0b182e50229 0x76208ac7850f3a 0xa9c0da851d0492 0x35c08a416382fe) (w 0x52c00140d78f3a 0x52c19441158ffe 0x18ae168879c854f 0x1d3a320c7ff0641)) (q (w 0x5206bc0d70c56 0x10ec03884b300de 0x11b400a406f87a6 0x12f427b4675826e) (w 0x116c1e146798332 0x1a2e09e80ea8d0b 0xea626f83a90b21 0x173c43588b10d55))) (q (q (w 0x1b0615986ab913e 0xdde2e782b506ed 0x31409c80cf010d 0x77412081c0819f) (w 0x1c02686d511ae 0x1e0c385cf056a 0x19c2026c5cf0ce1 0xe4c26e41398ba2)) (q (w 0xcfc0ae87590a96 0x2024026881b0a1e 0x2c5c3de404d8272 0x5743ac404d809a) (w 0x14a41e9838483bb 0xb8c0ee87bc8483 0x10a4345871d05b6 0xad402687e900b2)))) (q (q (q (w 0x19b2026c1391012 0x10c437d413986e2 0xb443d3404d809a 0xac4478856483bb) (w 0x1364a6804d1012 0x129a1c2c5d113fd 0x1a6a1c9c3d3027a 0x15964358a1513e2)) (q (w 0x54a0b6c16d13ed 0x18f4150816504c6 0x2f40cd863882a7 0x2f63628a4b0516) (w 0x66e44f886b1581 0x89410f865b0ced 0x9d210fc0c1017e 0xdc4440422584de))) (q (q (w 0x23c450a86a084eb 0x4561b881148c7b 0x94c08a83710641 0x8d434841158556) (w 0x17444f8863c8cb7 0xdc40a483268c7b 0x19de16384e08ce3 0x21f437282b10db5)) (q (w 0x8fe11f88768d17 0xc7a321c2b30c85 0xdd4383469184a6 0x1a4615b869086eb) (w 0x1bfa34dc3d30b21 0xdc4336870505a2 0x1c0421082b30292 0x25f438346c99366)))))) (q (q (q (q (q (w 0x1c12364c6c90d9b 0x1b2436c80c1114a 0x1b561e984a68d93 0x6be26881af059d) (w 0xf560a383d50029 0x21a376c3eb066d 0x194a09ac147026a 0x1fa329c3e70bd6)) (q (w 0x108c346407f84a2 0x1ffc18f42518d52 0x14240eb870f80a6 0x39218cc2af0632) (w 0x21dc157812b0226 0x1422089c3190362 0xe0898003047e 0x73c02987ff0531))) (q (q (w 0x230a089c003055e 0x2152095c2af115e 0x21520e7c0030302 0x8040e7868d02e6) (w 0x73e00181d1055e 0x73c2d685bb04a9 0x31409541cf8006 0x73e0e7876483a3)) (q (w 0x5de001817702ea 0x1a340c28189039d 0xc3f081d102ee 0x6260a480ea82ef) (w 0x108c0e7c2df0ea1 0xc0c0814f112e 0x108c3b6420180fe 0xc0c28201047f)))) (q (q (q (w 0x1fc0a7889702ee 0x1db40b981ce8403 0xc21186a91642 0x1fc0a7889702ee) (w 0x200203fc20103a2 0x1fc09580cd0846 0xa6a03fc52902ee 0xa5c18f417385fe)) (q (w 0x4ac064862703be 0x1fc43d8877055e 0x21dc157831e80ff 0x73409582970362) (w 0xc6c11540c98006 0x3a42be80eb10ee 0xabc0b9862703be 0x55e00181570192))) (q (q (w 0x1db438a82dd0ea1 0x9440c28181083a 0x31406480030236 0x4ec0ab807f0256) (w 0x4aa03fc2af01d6 0x1c3a03fc07f019a 0x754157811301be 0x33a001c00300fe)) (q (w 0xabc26183ef0362 0x2ab43da407f84e6 0xc44a40c98006 0x1b0a064c0c90eda) (w 0x1d343a2807f0472 0x33445e80030596 0x1e4452b82af0be6 0x1fe52b80030ebe))))) (q (q (q (q (w 0xc03f8b0d151d 0x14144ef407f8192 0x33e33583868193 0x256154826b0129) (w 0x13ec06fc36909ed 0x25ba089c53106d6 0xaac17f87ff0c4e 0x46608c844e8237)) (q (w 0xdc4095c63f064d 0x4ae1a2812a82af 0x15b442f81210931 0x147c1ff846706ce) (w 0x1b742ec875082e7 0xe244834177883a 0x13b415182c28303 0x14640d7418587a6))) (q (q (w 0x2acc2ce8610835f 0x67e2b1819f05e2 0x6e426884fb059d 0x73e55a87428363) (w 0x74631685ff1521 0x185c23586810b2d 0x18fc25641d58c5a 0x27b2100c62d0966)) (q (w 0xdcc36a422b84e2 0x46a11cc3710286 0x1d0a08dc1b50a32 0xee43a7425185a6) (w 0xa5e239873f151e 0xc8209bc1370d01 0x10a40bb408b8116 0x5de14b8a8f0862)))) (q (q (q (w 0xdc419181370641 0xa5e28a87c0826f 0x213214cc6810649 0xca214dc1490566) (w 0xf7a157c3710292 0x142c43242cb84ca 0x8b40e442cf8bb6 0xb76340897e8393)) (q (w 0x6600c801f038d 0xdac31d898513dd 0x17ac21d83891492 0x10ec2f5885f029e) (w 0x108c3a8843306de 0x1d1200fc42d0e9e 0x18a43a142f186e2 0xf9c0bb87410bb6))) (q (q (w 0x1d64211875106de 0x16d452a401f803e 0xf7e07d82828633 0x1a2227c26d166d) (w 0xe5c0344025804a 0xedc41b891d0f06 0x39408f805500b2 0x47e09d80eb004e)) (q (w 0x1d24216801f0e9d 0x14b455f811f076f 0x73a08fc73f0566 0x24c01244c38566) (w 0x40c07f831f08de 0x5dc3a0876305ca 0x24e4c8873e804b 0x27bc049891d0049)))))))) (q (q (q (q (q (q (q (w 0x2ec075846708de 0x2182012c13b01ca 0x1d241a7834900aa 0x9409d801f07fa) (w 0x47c191401f8986 0x1d3c21886dd0566 0x50c39f83710472 0x1d1400f8823004b)) (q (w 0x7e3a787430592 0x5cc2f8843f07fd 0xf9c22583670a3e 0x1d3c2e884fb003e) (w 0xf9c25d40558e7e 0x1d540b0801f00aa 0x1d3c39f85d10b12 0x156218806c803f))) (q (q (w 0x52036c3d30029 0xbac10a40938ff6 0x224c2948592823f 0x5de2e88a6282e7) (w 0x113a10ac42b07f5 0x97a1a7c5c902ee 0x1cfc1a783f3003e 0xa3c01d821e803f)) (q (w 0x18e4362821702ca 0x25241b2867b017a 0x176c0d0868713f6 0xf9c06c40bd8a22) (w 0x94437f40d987d6 0x87e1bf8392842f 0x1b72128c8e505e1 0x1d141a788a9086a)))) (q (q (q (w 0x73c214874f11ca 0x7e239801e839f 0x85a0e7c1cf04a1 0x87c012401f803e) (w 0x1d1421484310dba 0x7c3a7821711ca 0x8c200fc3b7039e 0x6cc0eb40258bfa)) (q (w 0x75e210876c839f 0x1c8210bc4211001 0x1abc06f421f9076 0x37e26881b90a02) (w 0x9460728ad701cd 0x18a20d3c213034d 0x8f4385421387ce 0xd3e126801e85e3))) (q (q (w 0x1be21dbc4310dbd 0x7a088c111036a 0x8e434443fb937a 0x10dc3b284350eba) (w 0x29443af84310ed6 0xcec2288a768473 0x1d92227c40107fe 0x52239c7710a1e)) (q (w 0xb643af44bb826a 0x5241a283268987 0x14602886988a13 0x702298c2b70a11) (w 0x60c00f41c191aa 0x158e2f289648307 0x1bda2c4c847003d 0x4419a459d8862))))) (q (q (q (q (w 0x222a2ecc0130012 0x17241f583e9076a 0x7a2f2cb1f0cca 0xda4267417b82f6) (w 0x133e35d852b0a3e 0x2a543c688a70ced 0x1a022f8c5cf11da 0x15c42cd84ad08d2)) (q (w 0xf4c2ac461186e2 0x185e21e80148ab3 0x18a61e985710ab2 0x85647f879b0429) (w 0xfd2126c24d168d 0xf4c25d43f58a4a 0x19962eb87868977 0x7a335c555003d))) (q (q (w 0xb4c371418d831a 0x1a2627d86ce8cef 0x1a661c4843b0785 0x1892354cb3d0dc9) (w 0x7a357c3890876 0x22c14e424f849e 0xa762a983a88117 0x15c21d4c6530de1)) (q (w 0x1422b8c3d309f6 0x9cc2e540518236 0x10b41d4411b8dda 0xdc403786eb029e) (w 0x207c0c286f08753 0x21a453346cf92ea 0x1bec37cc5f50dbb 0x1bdc2ed86cf0752)))) (q (q (q (w 0xf9c58f43a98d0e 0x208c59386eb0d9f 0x1a1c37b83a90866 0x7dc0fa81c48753) (w 0x7de1368af283eb 0xe0237fc3710649 0xea435443818a46 0x1c2e51d86e28753)) (q (w 0x6c51a43a98752 0x10ec1e345f78bee 0xd8440686130bd6 0x13d417280bb0182) (w 0x12fc40d8b03051e 0x68428585db0b52 0x59406e81c6878f 0x19ec3628639051e))) (q (q (w 0x5b44a4803706ca 0xdc436e83c681bb 0x216c060880d0b46 0x176c28581a1059e) (w 0x17dc18884350f72 0x216c27a84c70182 0x1b444a482cf104e 0x142c2ed86870fa2)) (q (w 0x8da0b2c3a90342 0x148c1c1407580ea 0x21420e3c8b907a6 0x1f4c46684790c16) (w 0x71c1c0881f07ce 0xcf400b808900b6 0xd9433d867f0c72 0xd842fb820d086e)))))) (q (q (q (q (q (w 0x2ec05f85a3098e 0xb3c27a88270066 0x176c4a4885b0fe2 0x5940d0850b0386) (w 0xea432784350752 0x21b458f814e802f 0x287a05fc3e70bd6 0x59655f864302c2)) (q (w 0x1dc20e3c2d30f45 0x4a41ba420d954e 0x10602081c8846f 0x7260f88ab50eb9) (w 0xcb422984590715 0x1f8a188c3650cf6 0x299c4068801117e 0x131418884a308f2))) (q (q (w 0x10a41678687097a 0x68428581c502c2 0x8d409384330842 0xcf4285865b011a) (w 0x19fc176803705d6 0x13d4219842106ca 0x209c0d0850b0bb6 0x142c41340378a16)) (q (w 0x1eb41598250811b 0x49e1f38a59163e 0xacc4a380fb0801 0x58445f40fb8b9a) (w 0xd3407d876d1176 0x20343da88010fc6 0x12f434380370852 0x196406180a30142)))) (q (q (q (w 0x10cc27a83650cfe 0x16a42ed801701b6 0x142c42d8421059e 0x17ac4a940a18342) (w 0xd84214816710da 0x142c42d84f50176 0x299c23c860b0342 0xb3c2d185db0142)) (q (w 0x1ecc46687bc8147 0x28c09386c08187 0x30c21980170386 0x168c53384790c16) (w 0x216c05d80a1059e 0x142c0d084f506c2 0xde21480370bb6 0xdc40288cd1035))) (q (q (w 0x28453384790c16 0x216c2d183610176 0x176c167868709ea 0xde21481a10a16) (w 0x660b58019005d 0x13d2017c0d70ed5 0x1db43b280a186c6 0x1c1c1c987ac8147)) (q (w 0x52442740c386fe 0x5c17082d70186 0xb940d080a1006e 0x7c2ed850b1216) (w 0x1042cd40c385be 0x1f841e985230706 0xb7c00f85550186 0x142c0d080a1006e))))) (q (q (q (q (w 0x182c4ab40418bb6 0xb3c27a85a30816 0x176c1b8838915c6 0x49e01b81a10a16) (w 0x49c02080c31009 0x213a020c2cf097e 0xdc00b87b9110a 0xb9416b87b906e2)) (q (w 0xf4c161890b0d0e 0x10243f440c3806e 0x49e1b883890f5a 0x49c48582e5109d) (w 0x28416b87ad0292 0xdc2ed850b0342 0x1a4c5164127802e 0x49a11ac05f0052))) (q (q (w 0x1064dc80410186 0x524061c371109d 0x242c17282d70f6a 0xb7c00f8037002e) (w 0x4da020c2a30082 0xdc41382e50566 0x1ed2093c50b002e 0x7a175c1271596)) (q (w 0xbb615981398272 0xbac3b643118292 0x48c09b42eb8082 0xf4c00a884d0936) (w 0x156400a843d06e2 0xacc34387e707a6 0x142c0d082eb0142 0xdc400b81490bb6)))) (q (q (q (w 0x1a1c3b8432d806e 0x1daa196c041065a 0x28c1e982c3083a 0x142c2ed832d024e) (w 0x10415180370342 0x29043af40a385d6 0x1060518041024f 0xe2404682ef1011)) (q (w 0x61420e80d70f66 0x10405182eb006e 0x28442087ac8083 0x1042ed850b0342) (w 0x1ee2020c0a305d6 0x28c02086871136 0x5241b882988083 0x11b430582d70f7a))) (q (q (w 0x299c2d184790876 0x176c04682e5059e 0x28600b80370082 0x28e0508ad30eb9) (w 0x1be20c2c03706e1 0x27d214cc0410bb6 0x542ff86010756 0x1dd421d86130956)) (q (w 0x10404682e50532 0x5c01b81490142 0x284051875f030a 0x28e17388e28143) (w 0xdc020843b14cd 0xa665338040830b 0xb3c2d1860b0f4d 0xa6423c81850bb6))))))) (q (q (q (q (q (q (w 0xb3e2d482ce8533 0x2ec05181490ba5 0x614167828f0532 0x5c01b80a1011a) (w 0x1dd200bc1a10bb6 0xde38e8165059a 0x6844f2850b0146 0xb4c130828505ca)) (q (w 0x2ad44168324811b 0x5241a2862508d6 0x10743da40a19432 0xa662ae86af030b) (w 0x2b4c14282e5011a 0x1a02167c01704c2 0xacc312850908d6 0x23405082cf068a))) (q (q (w 0xa1417280170aba 0x30438a408d84c2 0x20b431780a18db2 0xd14312843b08d6) (w 0xa662ae8299059f 0x28c38e81430185 0xb94168801f0532 0x2b4c00b808d05a6)) (q (w 0xa140d0828f13ca 0x1042046c5db04c2 0x30e1f385eb0876 0x1b6214cc7b30f6a) (w 0x189423586810c5e 0x7a173c6e5068a 0x30414c82cf05a2 0x2b4c2ae82d305ce)))) (q (q (q (w 0xa3c05d828505ca 0x7a060c1a104c2 0xdc4230884f0046 0x2a6428583730286) (w 0x30437d80a31012 0x68414789e5002e 0x1dec130828505ca 0x2342ed82870bf2)) (q (w 0xde16980368183 0xa6617289e50146 0xde404c802900bd 0xdcc25383fd01c6) (w 0x2642e987008133 0xb9e1a2802f0292 0x1c1c09e83890131 0x70c16682e70f66))) (q (q (w 0x266130828f0176 0x234060829905a6 0x6841428ad30a16 0x10d4046c2610bb6) (w 0x12fc58f86f68183 0x1bac2f583e70ac6 0x9842198823164e 0x234060850b0342)) (q (w 0x30421a86fa8183 0x3060d0808d13ca 0x68417289e5006d 0xa1405180c10a16) (w 0x2b4c1ba403784c2 0x1db2051c2d3011a 0x12fc2424299859a 0x2ec1f380bf0ac6))))) (q (q (q (q (w 0x17ac0d08261051e 0xb940b282991436 0x2fe0d08261050a 0xacc2e8895501cd) (w 0x17ac1f3886d0e02 0x1c4c3868715059a 0x10a42198421017e 0x684130828f0176)) (q (w 0x7a05fc5db0a16 0x2fc05140e7907a 0x234060803705a6 0x3ec1ac8332806f) (w 0xacc3558a95113e 0x2fe11c86de8147 0x11e423682dd0c1d 0xccc20040c186e2))) (q (q (w 0x6bc480882e82cb 0x23741b380590a32 0x644a241af8a3e 0x96c05689150342) (w 0x20409988748033 0x57400f4133856e 0x8e649d801e82bb 0x792023c04703e5)) (q (w 0x92c00f41e585a2 0x5fe0bf801e83e7 0x7a124c249003d 0x62c00f418f831e) (w 0x5e60bc801e8317 0x7a125c557003d 0x82c00f42998a9e 0x80e101801e8417)))) (q (q (q (w 0x7a032c065003d 0x82400f4205840a 0xb76421801e8413 0x64a034c1f100d1) (w 0x7c40ca419383e2 0x916122801e832b 0x7a031c063003d 0x7ac00f42e78aa2)) (q (w 0x1ae0f8806a83d7 0x7a11dc23b003d 0x7a400f41e783ce 0x186030801e83d3) (w 0x7a11ec23d003d 0x24e400f42eb905a 0xd860f88a00865b 0x7a0fec1fd003d))) (q (q (w 0x192c00f43659472 0xe2e336801e8703 0x7a1c9c84f003d 0x29bc00f43a9908a) (w 0x1026577801e878f 0x7a205c8d3003d 0x1e9400f44618c8e 0x128e0f88768890b)) (q (w 0xb12262c883003d 0x43c00f42c583e2 0x131e2d2801e821f 0x7a258c4b1003d) (w 0x226400f44f58d2e 0x1466586801e8a13 0x3f215ec2bd003d 0x156c00f40fd83e2)))))) (q (q (q (q (q (w 0xa5614a801e8a9f 0xc2224bc497003d 0xf400f41f183e2 0xc263dd801e807b) (w 0x7a2a8c71b003d 0x1cec00f438f871e 0xa7e14f801e8aab 0x7a1e2c3c5003d)) (q (w 0x34400f4207840e 0x155e2d0801e81a3 0x7a2adca15003d 0x58c00f40918122) (w 0x158e516801e82c7 0x7a2b2c565003d 0x191400f45a18c7a 0xbc6178801e8b4b))) (q (q (w 0x7a1fac3f5003d 0xb3c00f4235846a 0xb3e0bc88a6803f 0x1bb2205c40b09c1) (w 0x1bb412a45d38316 0xa0a2fbc18b02f2 0x1bb22e9c54f0ba6 0x291a317c18b02f2)) (q (w 0xd3c19046398316 0x1df42e984028c7b 0x6340bf87388c8b 0x16762ce88048c8f) (w 0x1b0a325cafd0f09 0xe7c4f582c9157e 0x552327c3950742 0xdc36184fb15ba)))) (q (q (q (w 0x1b4c19a83390592 0x5fc1ce89eb0cb3 0xe841cf83950d2a 0x13fc13f43958c9e) (w 0xe7e3c882b30aae 0x2ba21cac3950d19 0x7ac2a043a18a4a 0x17e43d341eb89a6)) (q (w 0x11c408344d38bea 0x150c16e83990746 0x115c168860500c2 0x25443ba83b91012) (w 0x1ffc3d382d30e3a 0xdc4269831f05fa 0x584105464f93c2 0x7060e081de8cdb))) (q (q (w 0x284a0efc3e50511 0x19ac57043e58496 0xc3c12d86148cf7 0x25e2e680968cff) (w 0x2b4415185530d69 0xb0c2b080971206 0xf4c2e68523069a 0x256c2128810812f)) (q (w 0x1dd41e785d106e6 0x154e3de8ae512a2 0x68440d80dd13f5 0x214422680970a16) (w 0x1f6406d8425086e 0x13439e83cf0bb6 0x1e3a04bc9510eea 0xf3c2a980970772))))) (q (q (q (q (w 0x5b204bc9510eea 0x2f628880bd0342 0x25a06ec26f08c1 0xb843af4097886a) (w 0x16521e7c37502db 0x18bc20043db87b6 0x14e409d86e2889b 0xb443824553859a)) (q (w 0x26c414d87008c5f 0x1a3622d87108537 0xa6c34ac4310db1 0x1a5e21a86d88537) (w 0x26c438086ab8566 0xa6a357c71d0536 0x1c0214dc71d086a 0x1ad637e89b102ba))) (q (q (w 0x198a360c5050759 0x1abc38e884d11c2 0x1a8214dc29b0db2 0x173c44f8a951162) (w 0x1abe59187048cc7 0x2a542d684eb0e06 0x9ec37e81790d42 0x1c042ab829b02ba)) (q (w 0x1c642a586a19362 0x1a544d887010cc6 0xafc2af860c8cc7 0xfdc22a85ab04ce) (w 0x135c30286670686 0x141425f82690a0e 0x175c3538a2f0e32 0x1c04331829b0bea)))) (q (q (q (w 0x16aa133c7051362 0x2f41fb800104c6 0x141c26b82cb001a 0x175c28284bf11f2) (w 0x429687188003 0x1c0c36489c50c5e 0x1c2435386d904ce 0xa6c2fa89b10e02)) (q (w 0x631786a10cc6 0x1bf205ec3710ab1 0xa9438182b10d5e 0x26c414d80010e02) (w 0x156c45040018d9a 0x98e0bf82b512f2 0x147c38e86c90e29 0xf342d242678a42))) (q (q (w 0x1804388846b0496 0xdac48384150c4a 0x10bc38642698712 0x1b5c386429b8db2) (w 0x17d42fc833f0e3a 0xafe000860514ee 0x165a165c5f90e09 0xdc41b582690c66)) (q (w 0x10b43864269869e 0x18342ae859309f6 0x1754165837105ca 0xafc2a182690e3a) (w 0x10a4288847b069e 0xa6a134c0010d9a 0x4dc19282b30ae2 0x423d834f04d2))))))))) (q (q (q (q (q (q (q (q (w 0xdc428889b30e02 0x1a8a134c6cd0852 0x15c4192429b82d2 0xdc4000842d0e1a) (w 0x161405080a8857f 0xacc38182a101e2 0x74330870d07f2 0x283426e81370c6a)) (q (w 0x16a42d381cb071a 0x152c31f810905a2 0x1a0432f8169068e 0xafc116834f0486) (w 0x41f987090d4e 0x11741b8851109aa 0x18bc1a7401d88aa 0x1614050828c81e3))) (q (q (w 0xca438687030566 0x16a42cf8a0d0c6a 0xfcc32f81690a96 0xdc428884d50002) (w 0x42411181388213 0x3c607882e507e6 0x7407881490d29 0x1c04214826908a2)) (q (w 0x1c4200ec6cd1366 0x3c648384150c02 0x1c64000862f071d 0x764d98701003a) (w 0x7437e84290229 0x72e4d987008213 0x152c11885b104c5 0x1c042f887190e0a)))) (q (q (q (w 0x14744e889b30a86 0x99c2fa801d0dfa 0x1b6400081090e06 0x1b6415b82af0862) (w 0x7437e82530862 0x1fe44e883d88213 0x150c38280f10bf2 0x18b435981fb0b32)) (q (w 0x94c084871d06d6 0x400e86fd0a3a 0x10c401c86d88003 0x7437e80010e0e) (w 0xf9c2b640018396 0xe634683c2803b 0x1ae2078c2670e05 0x140407841098cd6))) (q (q (w 0x88e0bf838481e3 0xd342e688c101f5 0x18bc35a86cc81f7 0x1c0c01b838e8463) (w 0x8c44d98701145e 0x8c6382862f0d9a 0x1be329806f029d 0x11ac3128a6506d5)) (q (w 0xd3c12986810dfa 0xc0431682310e32 0xa940e542638d9a 0x1b3418084b30256) (w 0x18fc192412b84c6 0x98c180862d0397 0x6ec08942678d9a 0x7542a1824b1076))))) (q (q (q (q (w 0x1c641338aab0b7e 0xf3421d85ed0462 0x744095845b0e22 0xc7455c412b8d9a) (w 0x17b418082ab02ae 0x74409586fc83a3 0x44a095c6cd04c6 0x3c40c0869912d2)) (q (w 0x176c32f8a65097a 0x1c64288812b0e06 0xa6401c40f18462 0xb9411982850496) (w 0x4ac38186cd0c5a 0x7c147403981e2 0x1040d0855d0132 0x3c401c86130302))) (q (q (w 0x18b4187800104c2 0x4ac38185db0d9a 0x8043e181d4803f 0x17fc38883cd0856) (w 0x7c2d785c10c02 0x1b3400087130e0a 0x11ac1b58624803f 0x95c3408a650ff2)) (q (w 0x8c438c801f069e 0x2c4a00fc6cd0c5a 0x1994037871500da 0x189431f855d06d6) (w 0x1c6400087130966 0xe6366862d0462 0xe421d84250e29 0x1bf412985310db2)))) (q (q (q (w 0x232201cc6cd003e 0x30c0504041856e 0x98414680bb0082 0xc0c3fc87050c7e) (w 0x7c37e803905ca 0x1c4c09587030bb6 0x1a5a00fc6cd0002 0xb44366870101ce)) (q (w 0x7e38282cd003e 0x1c4c16886ab0b41 0xb3438086cd0002 0x1c5422582128073) (w 0x1c0c37e86c9011a 0xb442d082a50562 0x1c4c16687010072 0x1c742ea86cd0002))) (q (q (w 0x1c82000c705003e 0x7e18782b710fa 0xb8439282b10eb9 0x26dc0db800a8073) (w 0x4ec18d8877150a 0x159407485ad0c9e 0xd3c04b86fb0ab6 0x1bea005c2a503ba)) (q (w 0x10744084041812e 0x1744142880911ba 0x15940bc865905ca 0x155c56e8abf0c86) (w 0x25c1a786fb0566 0x1cf414387a704c2 0x50c000406d809a 0x57c036800080df)))))) (q (q (q (q (q (w 0x1592005c00b0f1e 0x2c3de406d8566 0x3941b880828017 0x1040a182b30312) (w 0x20e42d187bd13a2 0x1cf400585110a96 0xacc2ef404d809a 0x13440480970df6)) (q (w 0x1364a587bd1036 0x2c02682e30001 0x1e406c400b9296 0x774036404d80be) (w 0x1b62e880970df6 0x1fa4036842d1011 0x174415e400b8016 0x2e005894c80db))) (q (q (w 0x66a046c5cf03ed 0x1044a587bd0566 0x2e4a9800b0b9e 0x1060db81e71391) (w 0x149a04bc3730001 0x2662e6834d1182 0x2041c08301c9 0xe4433740a1827a)) (q (w 0x366342800a8187 0x3962e7871f0501 0x1c92073c0c504a1 0x10d436d40f185a6) (w 0x4ae5b087248227 0x4f616282df0ebd 0x28920a1c3750e4d 0x2c143af40ad815a)))) (q (q (q (w 0x60616f872082bf 0x26820cdc01f0ce1 0xb843ad41b78292 0x1414285873883a3) (w 0x77628f836883ab 0x17820f3c21f0ee1 0x7a42a041f78862 0x806169879683d3)) (q (w 0x244210fc2f708fd 0x84a118c5cd0856 0x14d405f42138bb6 0x22e406d881f10ae) (w 0x98e1b9897c8467 0x8cc1b982010001 0x1d92100c4351172 0x16d4202423390ae))) (q (q (w 0x12c07585470052 0x233c407404b855a 0x1ba419b85b307da 0x14041b381b111ba) (w 0x99e23380008363 0x1132134c4410805 0xb4437142af859e 0x31406986f2857b)) (q (w 0xfc428080af0162 0xb2e1708142857f 0x24aa167c2e30285 0x8aa18dc9f501f6) (w 0x1d6c22081930a02 0x173407d87c714c6 0x111a07dc3e90ae6 0x3ec36f86e104d2))))) (q (q (q (q (w 0xd2c481831b07d2 0xd342e682c70aa2 0x8ae0ad854081f7 0x9a610d83db1209) (w 0x12aa18dc0af0161 0x18441ec808708d2 0x14ac31f835308c6 0xdc42e6878d0ad6)) (q (w 0x34c1f3831a863b 0xb9e173856281a7 0xc6e06d85531365 0xdc431a8105026d) (w 0x121c00a4105854a 0xd9e1b885848697 0xffa083c1070001 0x174a1b9c3e908c6))) (q (q (w 0xe162e883ff0632 0x17441c6c5c90ba5 0x65e0cb83c68787 0x6de1298371036d) (w 0x11c21edc3710889 0x150c28483990746 0x134c3d182d113a2 0x1dc408282a5109a)) (q (w 0xfcc03c807b06fe 0x22a21f6c257027e 0x13ac2a343f184d6 0x5e4492869f07da) (w 0x156c09d827b03fa 0xc3c16882d30002 0x201413582ad0006 0x1dc456e877107e2)))) (q (q (q (w 0xfb621d800a83fb 0x176428985c50461 0xf4c29182c31206 0x8c62e68561069a) (w 0x1972161c3890015 0xb843b5410b8216 0x81627c82048713 0xcc01a895d0d61)) (q (w 0x132c29584c88067 0xe64289403580fa 0xf3455743f18b9a 0x9ac0458a84880b) (w 0xbe4306408b854a 0xbe62fe85d5149e 0x17cc06a846d0821 0x105622d800a81ab))) (q (q (w 0xda2022c0450cb5 0x1fe03f8807080e 0xffa04ccadf0131 0x86a217c5bb0b5a) (w 0x1540df41cd839a 0x80621b820080ab 0xfd210dc51f11b9 0x132c17343f58cd6)) (q (w 0x10de3768a4485cf 0x24214ac2490529 0x1f403b40918ff6 0x146155805080ef) (w 0x1f3a020c17b0081 0x1494003443b87d6 0xf7e2e483de800f 0x28a205c17b0815))))))) (q (q (q (q (q (q (w 0x174432240a38b9e 0x1261958048888b 0x4421b3c44b06cd 0xdc4314411180fe) (w 0x39e00280e6888f 0x182a226c5cd0bc9 0x9cc15f445b8baa 0x34e13980d2857f)) (q (w 0x8a006c4bf0019 0x7940f140238a1a 0x26e138809a83cb 0x2a138c5ed0015) (w 0x17fc00544678bd6 0x11ee300800a88db 0x2a23fc5210015 0x187400544b38c5a))) (q (q (w 0xdae1b5800a89a7 0x2a275c5690015 0x186c00545098ade 0xc06180800a8a27) (w 0x2a24ac4950015 0xc1c00544938926 0xc0e181800a860f 0x2a182c3050015)) (q (w 0xd1400545218ace 0x11ae235800a868b 0x2a293c6250015 0x188c00545318c42) (w 0x2e30f800a8a83 0x96224dc6070935 0x181c24c42598c0e 0x154e30386028933)))) (q (q (q (w 0x1272186c6070619 0x3d4000449d8c0e 0x3ce079800081eb 0x2237c46f0001) (w 0x4ec000406580ca 0x4fe09f80008277 0x2031c0630001 0x4bc000406180c2)) (q (w 0x4b60968000825f 0x2232c4650001 0x50400043c98792 0x4c609880008283) (w 0x2081c1030001 0x3fc00041018202 0x19e07c80668003 0x532035c0f900d5))) (q (q (w 0x2d240d440f981f2 0x53614c85a481ff 0x12b20d4c83f1189 0x27a2acc14108ca) (w 0xfb41b4409f80c2 0xc2c290800b09ee 0x159609084988ac3 0xb8c04b44138826)) (q (w 0x15a604b83fc8acf 0xffa2b5c2671139 0x13ec34d456d812e 0x15c603081068adf) (w 0x161623383ed10cd 0x17f416080a50c1d 0xb0627d83d6814b 0x41058a9b01ed))))) (q (q (q (q (w 0xadc09d832887af 0x742b283ba8b3f 0x4660908118803b 0x1e7a12fc26d04bd) (w 0xec414582610836 0x11d423883ed0c2a 0x6f4009825f01ae 0xb94181843d120a)) (q (w 0x66418785310016 0x13ec1b584b308fe 0x1bc21a892a8517 0xb4c19083250566) (w 0x6f441483030966 0x11ec23689eb0026 0x109437b428b8516 0x44c0e2816906c2))) (q (q (w 0x11ac24a827d0566 0x9b429885270b5e 0x1a040e68829060a 0xa2c4df822d069e) (w 0x11fc0cc850300fa 0x16420e2c36b0966 0x17641b483cb076a 0xdb423d846d092a)) (q (w 0xc1426885310a4e 0x12cc23f86811052 0x17641b641cd86d6 0x16fc23d846d04fb) (w 0x97c238428b88fe 0x10f42448905037a 0xa2c298800b0606 0x7140e689bf0b32)))) (q (q (q (w 0x6f623f84b306d6 0x1ec03c830d07b5 0x12ec499827a838b 0xc042a041238246) (w 0x48c340425f84e2 0x52409b83290486 0xd861b880e88247 0x27ca1d8c2710015)) (q (w 0x142429343cb9622 0xc9c0ab848b07b7 0xec20abc3710602 0x11fc13e43b18586) (w 0x9f6161828b01b2 0x14a41e9837110f1 0xc1418180868837 0x125603783288913))) (q (q (w 0x13460c3808502fd 0x9640e080530911 0x18fc09c40538452 0x7064e2836a8273) (w 0xed400a843d0795 0xc442bc85330aee 0x96626881d88453 0x1422114c1350451)) (q (w 0x114411484d1938a 0x1a1c1b542298a86 0x157421880550db6 0x150600b81c08a07) (w 0x192c2ce85030e4e 0x4e41e5846301ae 0xed42a1845109a2 0x19ac29985770aba)))))) (q (q (q (q (q (w 0x3241b544d18452 0x16742ed855d138a 0x4e41e584630c96 0x134412c8199044e) (w 0xed42a184510452 0x19ac2bd85330aea 0x2714360836a8193 0x19ac2a184510f72)) (q (w 0x10f427489868273 0x23fa113c42d002a 0x146423281d5075a 0x1541b5845105b6) (w 0x32429983b50a86 0x9ac05981390cd6 0x2ce06481050192 0x5c3f640c985c6))) (q (q (w 0xd040ab836b0e3e 0x441e5890f138a 0x150c22884630012 0x2142bd85750aba) (w 0x2ce29983b50166 0x4e61e584750929 0x15ec09c80c908c9 0x15dc05983b50a66)) (q (w 0x32621886e48167 0x118c23280d705b6 0x14cc2bb83b50796 0xb4c16d87908273) (w 0x89e09a822682af 0x7062a184510381 0x119450380171425 0x15741da81c102ae)))) (q (q (q (w 0x4e415a82a90a66 0xcdc0b241398166 0x174400480130022 0x5c370416588c6) (w 0x15740e084310d16 0x4e415982a5061e 0x7062bb80d70166 0x118c01885411425)) (q (w 0x4e415282b10382 0x11442ae85330166 0x6f2059c3b50a86 0x11fc13e84f70a3a) (w 0x2cc2a18451138a 0x2400883390bb2 0x4141da84630026 0x4e42b382988273))) (q (q (w 0xe0c37a805a8273 0xdc41e989e9002a 0xe6c244405b88c6 0x162c24783d9064e) (w 0x9f20e0c37108a2 0x8a6163854d08ee 0x122212cc3b50166 0x166412b8137138a)) (q (w 0x2cc2a184510382 0x11fc29841c186e2 0xc54042853708ee 0xdc405983b5069e) (w 0x10b437541c18382 0x11dc244426b9172 0x123c1ec8325066f 0xdc405981c10b32))))) (q (q (q (q (w 0x70605983b50452 0x1aea114c4fb04b1 0x41423b847f039a 0x16641a78229010a) (w 0xed41e9841b09f6 0x12520e6c3710166 0x11d429881bd0526 0xed41d185370ac2)) (q (w 0x161c09c83710166 0x11fc0e681c10a3a 0x4419c84f68273 0x73600485d90026) (w 0x6f40e6844101b1 0xed423f8139020a 0x70428e83710166 0x1afc1be40d988ee))) (q (q (w 0xa643cd80090bb2 0xf4c1da814905c6 0x25c23180b30836 0x1b8c1e8879e8013) (w 0x1e2a09cc1a10d3a 0xca209cc13914ca 0x261b885870012 0x19d415186ef00b5)) (q (w 0x166412186810c7e 0x16e20d83d306e2 0x24ac01881f915e1 0x118c1da81390532) (w 0x1c8c09587348063 0xc9417280310db6 0x161c118841b06e2 0x16c00482b3054a)))) (q (q (q (w 0x149a018c0b301b2 0x122c18b812b938a 0xdc42a184510062 0x2cc06c805b0012) (w 0xc5c2a1812a8063 0x4ae1e98371002a 0xc409589c507d9 0x150c228805b0012)) (q (w 0x28fa004c0b301b2 0x7c423a86150d3a 0x3dc0004031876a 0x185c23a801100c2) (w 0xc3c1da80310532 0xa9400480d701b2 0xc61b883d30566 0x98425f88730349))) (q (q (w 0x1ca439187250e72 0x122404480310db6 0xacc18b8477060a 0x106c06c8543054a) (w 0xb941b880d70166 0x1a0415340098012 0xdc44e283050912 0x75422885430012)) (q (w 0x26059841b01b2 0x148c2cc8257066d 0xdc41e980b30012 0x122c1ed863e8013) (w 0x119c42f403186e2 0xb4c4f5405b87da 0x118c1da85670532 0x119c00540d9812e)))))))) (q (q (q (q (q (q (q (w 0x1224293412b87da 0x4e600a857907b2 0x20042f4814907da 0x804211842d0de2) (w 0x4e20d2c0d90586 0x261a09cc2c30292 0x89a0e0c47b08da 0x14cc2bd85790a12)) (q (w 0x9ac3f1812b0aea 0x7043f082c3083a 0x36606c81a5076a 0x17641f684670819) (w 0x44199837a834b 0x148c46785d90026 0x3641e983b50a9a 0x16641a783ca83ab))) (q (q (w 0xed41e541f187a6 0x24018832483f3 0x23e40b589f5044f 0x13ec2948a1303f2) (w 0x21447f81f10b0e 0x36416183b50a86 0xb0c11341f183aa 0x9c415d41f981b2)) (q (w 0x26ea113c3270a62 0xc2113c2270602 0x25a018c63f0606 0x2a8c1af802d00d6) (w 0xf4c24483030f96 0x4e423583250062 0xed40fc8031044e 0xa6429b81d50586)))) (q (q (q (w 0xa8c294858703e2 0x14c2035c0d909f6 0x192209cc271060e 0x13ec294806b05b2) (w 0xa640ea80d90a86 0xb64393406b83e2 0x7e6451829883ab 0x1a04244846b0a4d)) (q (w 0x1ac2cc81f904ae 0x3641e982c303e2 0x149c235868080d7 0xdfc004876c83e3) (w 0x7e640082db0f6a 0x122434083d51375 0x106c0188009060a 0xb0c21e85270762))) (q (q (w 0x2606c806b0882 0x7e4004841d0bd1 0x10f423184650a4e 0x2606c82c300d6) (w 0x170423d846d0349 0xed4004806b8256 0xb0c27440098586 0x15ec2ba80d907a6)) (q (w 0x10743b641a58012 0xb8401741f986fe 0x57c018834b03f2 0x119423180b307a6) (w 0xb0c00480d9034a 0x260d2846505b6 0xc659e8431037d 0x1aea004c4770011))))) (q (q (q (q (w 0x2ce28e88cb03ba 0x242c984910b29 0x10f424d84d282bf 0x69600480150b2e) (w 0x41a0dfc0051579 0x25c1c241dd8442 0x9b40ba828283f3 0x7760ee8568844f)) (q (w 0x151a114cb5d020d 0x9cc0708107011e 0x41a047c795055a 0xe64238424380c6) (w 0xdac259853084b3 0x95c25983268527 0xdb40958368854f 0x11b411584f6860f))) (q (q (w 0x80218bc47f0a42 0x9bc5a7817782ee 0xc3c21885e904da 0x25a19bca510b92) (w 0xd2e27f82d3086a 0x5de1a585c902ed 0xd2e291834d0701 0xdac244828b0525)) (q (w 0x46c1d4435f88fe 0x46e265817b0ac6 0x12aa1bec10d0eb9 0xe06172896d08f2) (w 0x7241a743838baa 0x1bc1c1806f064a 0x149c1f6823e8737 0xa6412589f4875b)))) (q (q (q (w 0x13ec2cb854303ce 0x1d94118852907a6 0x11ac3408415075a 0xeb43b241e78a4e) (w 0x1a040f3859907a6 0x2a820f3c52708d6 0x1bfc17284890baa 0x542c1855d07b2)) (q (w 0x52405f43ad86e2 0x17d42ea8869075a 0x35424143ad8aba 0xec60a58a5c81ab) (w 0xc84191823b0c7d 0x1ee4169806e8477 0x2d0c1c587a31136 0x10421c5c89b0f72))) (q (q (w 0xdc34f851f07de 0x9ec323818b02f2 0x229425b80bb08f2 0xe2c3d18421101a) (w 0x4fc17586408177 0xb4c068c0d1025e 0x1ee405d878b0f46 0x9c404540bb9136)) (q (w 0x71c097408b8602 0x1ee4190832305d6 0x4fc194418b9136 0x12243d181f305a6) (w 0x226c3dc80bb0316 0xd7a05dc7a305a2 0xdac2cc81fb07b2 0x7ce2ed89d68317)))))) (q (q (q (q (q (w 0x19d400b86811279 0xdc21b3c3d306ce 0x226c3dc80bb086a 0x11bc03281068177) (w 0x157400b836a80cb 0xc9424685968717 0xf461f68526876b 0xa6425484870429)) (q (w 0x17441b383e70012 0x10941e98805101a 0xa943c582010862 0xdc405d82b10e72) (w 0x10d45a1889b0f72 0x12b400485968177 0xd9e1c583d9042b 0xacc0a282570651))) (q (q (w 0x12245a1863c828b 0x1bdc25982b3028a 0x51644d87b90176 0x1a021eac4d30959) (w 0xf6e1918329060a 0x10f625982b30276 0x93644d824d0f71 0xacc18f81c70275)) (q (w 0x1bdc44d87b9049a 0x2d0c304424d8176 0x17a220c0bb0dee 0x24cc070830d00f6) (w 0x2c8c406821b018e 0x1e8c39c82870842 0x17c0fe878a80bf 0x155c0bc869f0f46)))) (q (q (q (w 0x9dc09d827b1686 0x1ee405d86f70566 0x110412681451136 0x129a02fc7a305a6) (w 0x94c0914145834a 0x17c1b881c7092a 0x1ee405d86f70566 0x20c0c4405f9136)) (q (w 0x1a041f040838292 0x62623582ea8177 0x145a0d2c09703b9 0xc1417541c78f96) (w 0xca40fec32303bb 0x17e02f820c8437 0x8362ae80170a41 0x6920c5c3450315))) (q (q (w 0x3342c2424d8daa 0x110623584ba87c3 0x12a2233c2ad0ce1 0x7ec1af44778012) (w 0x12cc27d82c103f7 0x3140bc86c28907 0x9c404a855b04f6 0xfb405540958552)) (q (w 0x1eb2055c4ab01c6 0xe2c2d24179885a 0x543bc800908d6 0x5e41e98095094e) (w 0x1d7c0fc85e90586 0x25639380a1133a 0x27cc275883b0add 0x129c23283c90012))))) (q (q (q (q (w 0xb0c35187ad07a6 0x5e602f854b0142 0x21c05584eb0271 0x10541ec802913e6) (w 0x12ac253835d08d6 0x88408082c3022e 0x15a404b89830142 0xa416186d48053)) (q (w 0x3f40bc85e9012e 0xa60508727012a 0x21a04ac42d1081 0x169428488fb013e) (w 0x54004846b047a 0xb0c04a83d3094e 0x93204ac0290142 0x27e04b80a10586))) (q (q (w 0xa416c80950bd2 0x3240fc85e88053 0x256014899d0ebe 0x294208bc4311679) (w 0x25408b85e903f2 0x8b435240958052 0xf4c09cc4fb0b32 0x11fc1b5829b0f5a)) (q (w 0x14440b485e91076 0x20e20bcc2c30a96 0x256c1b482970cf2 0x1d7c23f836b0ba2) (w 0x5a43d6899d1076 0x5e404b854b0a22 0x11fc09c42218dca 0x50404385090c92)))) (q (q (q (w 0x8841e986d50262 0x152c1618179012e 0x17c288809502d2 0xa604a82d90052) (w 0xa439382d90129 0xeac04989be8053 0x4ac293847b08ea 0x24e1f680290716)) (q (w 0x5b40498b2b0ef1 0x20422040938052 0x17a404981848103 0xf34284806a8127) (w 0xfb425484ab026a 0xb0c2f48093030a 0x11b4106812a80d7 0x16c3bc842b0bb2))) (q (q (w 0x17441b983e10a6a 0x179c18583168127 0x1de43da87ad06d2 0x15bc532814c812b) (w 0x13ac04a83d30102 0x10ac0b2800915ee 0xa40b6806b0126 0x5a429e409380be)) (q (w 0xff419d8511070a 0x5b4035809300be 0x1b92035c2c30052 0x24e03587b5084a) (w 0x25623684eb0255 0x464255809d01f1 0x2541e5847b08c6 0xfb42c283e70c76))))))) (q (q (q (q (q (w 0x10c42f48093013b 0xb0c03586e50052 0x24e2e882ae80d7 0x1ac014c2db0051) (w 0x3e6215816480d7 0xa603580290e4d 0x324035c87d04f5 0x26242f481c302fe)) (q (w 0x26240fc80c98052 0x56425280948233 0xc645a980f901d6 0x2dc4bc8281084e) (w 0x174401481c310fa 0x4ae21287b4816f 0x1b94161809d813a 0x26240bf80c9016e))) (q (q (w 0x186205bc1190052 0x20fc20284eb010a 0xf4c04082410352 0x10b43d680590a52) (w 0xb0c2f48029016e 0x20605081a480b3 0x2dc16f81710ebd 0x17a202cc0590052)) (q (w 0x21602c86e50862 0x1d7c2e8895b0255 0x16437280b705be 0x1b9205bc085012e) (w 0x2dc0428059013a 0x45c2f440598586 0x11dc30c4085922e 0x51c117409d87a6)))) (q (q (q (w 0xa40428058816f 0x32616c8058810b 0x21208bc0a1134d 0xb6c04f40858192) (w 0x16459e8059010a 0x174427a806c813f 0x2140148a410233 0x27c19b82d701b6)) (q (w 0x342014c0c900b2 0xde40554059855a 0x6942b484a70206 0x25c014806f068a) (w 0xf40ee8328810b 0x7e41a280850576 0x20a01ec02900de 0xcec1fe40838566))) (q (q (w 0x152c0b4856709ba 0xab41808322810b 0x73204fc3450292 0xe2c1ec815b029a) (w 0x15c423283c905e2 0xd14182848900c2 0xe4c23f806f050e 0x1222055c06f068a)) (q (w 0xe4c064c06f0ae2 0x346399872106fe 0x1bc1a2830f0156 0x3240e3815e8157) (w 0xbac03083290576 0x1bc1a283050912 0x62429340c98052 0x5c2ae80c9064a))))) (q (q (q (q (w 0xa4143806f068a 0xd1418780ab01a2 0xa4143803d00de 0x85420a892a807b) (w 0x2ae1ec824f029a 0xbac24a82b30716 0xd1403783050912 0x3261a2806f0726)) (q (w 0x32434581fd0929 0xd14187806f007a 0x10544fa403d8052 0xf64127814d042a) (w 0xfb40a240c98716 0x32205bc3d9016e 0x1224175814b05c2 0x3260148345060a))) (q (q (w 0x1bca068c3450649 0xb8436f412b87da 0xd3c06841318292 0xf401480c90262) (w 0x32417087208193 0xb843ae403d807a 0xd141c581e68193 0xc1405b848881a3)) (q (w 0x86a05bc149068a 0x4c61a281490566 0xc9418280ab0911 0x24aa055c34f068a) (w 0xed420a82990496 0x2ac31f83030a4e 0x1b6c1a2838b069e 0xf6014803d0262)))) (q (w 0x2ae1828681016d 0x7c205bc2bd0052 0x1bc1a283250716 0x2de01e8029016e) (w 0x2de05b82e30079 0x5240c082b307b5 0xa41a280b70db6 0x3d807a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,87971266134044),(1,106115154387097),(3,8449424030210529992807),(4,15906611296),(5,9445859000902036996222),(6,486445941273698309),(8,128657491853459),(9,128657491853475),(10,1153043564357484640),(11,60480052191273),(12,257522661737780766182893494296),(13,468400752277372933),(14,65894390228326215200850017),(15,869296443176157224),(17,255037713424214244062587461655),(18,74357498213433237096063031),(20,125357211500640),(23,140751716122676),(24,14228324417),(25,12214247431),(26,1108014716318695526),(27,56628808704041),(28,869296436800716829),(29,468396903785332753),(30,8412471971624629231640),(31,9445795941159391469737),(32,8449433042359063699500),(33,3837377657284981891077),(34,31435871668058053327265809),(35,3837251554846148182041),(36,32039855012065095822385156),(37,64382421161938158447796326),(38,527426234952074045781106040964),(39,3800484182882397790244),(40,8449514115399230496870),(41,325348827401290810495617364372725725077607),(42,125358553686081),(43,12214255645),(44,9445602261082954891292),(45,968391031161602144),(46,900803498022609028),(47,1867876),(48,79724055724060),(49,77524495597596),(50,959379431309541404),(51,918813498284212253),(52,918813498284212269),(53,815241702775717928),(54,64382384263957957951291436),(55,106113677393948),(56,9445732875370438467680),(57,12953501750),(58,19344621101943064459608070),(59,1153050712592744550),(62,15638241382),(63,8449509606301105332326),(64,8412674674293616672796),(65,1153027619626885216),(66,7858781405293295542313),(67,11678236816),(69,1153027619761332350),(70,15369412771),(71,544751954708561191007215730716),(72,1062954526427062316),(73,959366237506388012),(74,1153050711652548704),(75,121510329843740),(76,1031441426146467993),(77,4990047222293879285499063180378214),(78,9445732875369297813600),(79,869295343665135712),(80,88520954478620),(81,1031430429687881812),(82,11601985080125602800888159733762196302931647578116),(85,869299741711646816),(86,12215287927),(87,9076897086833690034331),(89,8781708634960684171366),(92,114345842532034600351768466014761019031556),(93,9445602261633047142545),(94,990902431893364832),(95,12080840756),(96,552186244405247747142592675936),(97,1346634568740470850),(100,12080070685),(101,9076897086833958805682),(103,1328620170230988866),(104,4320631147863587784154630121226281),(105,609140252142318315476933337235),(106,532377692914658662118489096288),(107,140751716917332),(108,1067474621144481888),(110,125906229289004),(111,1071974371340607590),(114,8449437547608159698984),(115,7379526392431846301843),(116,140750441865369),(119,990908476992716841),(120,11274616861),(121,87421577486364),(122,120406926319644),(124,1053963823135236192),(125,38552257076985008925944994159732883480),(126,8412580081103282741285),(127,147019264542846490786566762667680261849128),(128,990879889287643164),(129,120957017735196),(130,106115154485344),(131,120957017620508),(132,1099004214166470700),(133,3320801258230648078359),(134,572004985391734809),(135,905323042246434860),(136,609140252252913194481826996326),(137,92369178075176),(138,106115154387040),(139,7416419872881676910620),(140,64382384259452708452499500),(141,41543364945227193804792254998085148716),(143,4353931536691911606319),(145,77378373727310567582146656),(146,604186074354943536047022768328),(147,12886376500),(148,12885426205),(149,8227932473293496041496),(150,88521357598748),(151,106113677910044),(152,7121258448105537011756),(153,968380034099437721),(154,95668317397088),(155,106115624271968),(157,106113677860892),(158,12886376493),(159,106113677795356),(161,864783493941952540),(162,633889985320169902368961577056),(164,106113677860960),(165,106113677795424),(166,9445804951657180807212),(167,13423403111),(169,540385181999502115706661357786036221034500),(170,609136625364764877852272533606),(171,1572893),(172,7896035225944951242888),(174,106115020169260),(175,1071984269495500896),(177,824258248953348140),(179,14228553812),(183,1360506088001935259430858445435426592386203654),(185,77380034168475377247715372),(187,995412627785408537),(189,125905155678252),(191,99517145063468),(193,125905424130092),(197,8560158541694794252384),(198,125906229436460),(199,125905155432492),(201,6641584561993418833965),(202,8412471993069535789101),(203,4624835101245879880234078825381932),(205,58337681351871520808796200),(207,4685941425712683933737),(211,10846969271807239315490),(213,10847144912193109418018),(214,7859213794843492163737),(215,7933059328927998353510),(216,8449577170192060063846),(217,96218610196582),(218,100616656707686),(219,106114214731872),(220,100616522457190),(221,100617059360870),(222,547227834750364574096108273766),(223,1099003667699794067),(224,1130515670078832712),(226,869294793372459104),(228,12080021549),(229,9445602264932790157408),(231,55617081744409742328004710),(232,100067638165533),(233,68614473322459135542206566),(234,105564390924328),(235,117659824562228),(239,262470492332660276116620591122),(242,1342130966160039970),(244,75566645439072129009442860),(245,9224444023324233981996),(246,56631627194404),(249,391843407506751513),(250,490949537008263206),(251,14363033625),(252,959366232875040796),(253,633897239760540312880249028710),(254,77378373727308368021798956),(255,1031445275242553477),(256,1638425),(257,1062946280492531756),(258,584362711161498060632718368812),(259,7859182270745812500520),(260,1062942981554798636),(261,1062946280089681964),(265,7933059328375423197239),(266,77380034105428831225774176),(267,117661972045908),(270,9445795944457456451686),(271,7933045817576541085751),(273,959367338091946028),(274,75566940623001156840759443),(275,134152566677667),(276,8412706206640988487708),(277,619041959436878880845826687143),(279,1153043561136136288),(280,125908377215072),(281,13423247432),(282,584376917405086214967023181868),(283,105559626350633),(284,99517144965164),(285,9445602264933326389292),(287,117659824365620),(289,990879887877570588),(290,106114751733804),(291,7859141737248580796456),(292,11879653420),(293,15906480172),(295,1153052360249057324),(296,7379526384184502435972),(298,9003038045797384519845),(300,1058467423098404961),(302,572011034249224245),(303,9445858987704877244542),(305,121510329843777),(307,121510733455388),(308,39549320097733549837842482221934747745),(309,116561655562325),(312,16577388670),(314,8781713156154108223584),(317,12349513892),(318,589330189420595642534363709536),(322,463904850171019305),(324,1783483732595408962),(325,9261337509270549151846),(328,98967321321512),(329,9224480028478732746854),(330,1153047412648255532),(331,328785315336847385),(332,15906725932),(334,77380255538428507475165389),(335,8707894644214906798124),(336,30529029805961730265759748),(337,14362927207),(339,7121298997546895679614),(350,10200915992),(351,604183051560571944536686379032),(352,9445804932963335544934),(353,17248010336),(354,12080128045),(355,15369789542),(357,864783493941952565),(359,864783493941952557),(366,8707917141872414392364),(371,1058471820808724524),(372,116561655931021),(373,106114751643692),(374,7121258451955639648300),(377,531457195314110505),(378,531457195313979417),(380,4685941401522220113956),(381,572022027821768727),(384,106115691372670),(385,106115691307134),(386,106115691176062),(387,42540367076656659825509152104693678176),(388,9445804952204318916652),(389,15772442726),(390,860287596064129151),(392,869294244153262124),(396,14765695155),(397,106113140432949),(398,591806673962089726149930041440),(406,7121298989300558536748),(409,108312768168068),(410,109412279795844),(411,12013019161),(412,124805442584708),(414,1841997538375368710),(416,8560320698775345209508),(418,141300197212256),(419,481942341511651369),(421,1031441426146566188),(423,12953460780),(425,1053968221517553861),(429,954875284611965060),(431,8560208090637752320102),(432,106115154255968),(434,1031425481885761580),(435,5192846557110910011611043928137769),(436,14362935495),(437,16040050790),(438,9076870068534930620518),(440,17248559200),(441,134155117174880),(442,864744459064385564),(443,1031423831812808851),(446,6641399871520561856537),(447,121501739647029),(448,77379369883004197665685600),(449,9445723862671410847840),(450,120960574726188),(451,1837526928123854914),(452,116560312827933),(453,131400095686697),(454,1098995421228212268),(455,125906228920364),(456,1824016129241743426),(457,1153027620230922284),(458,604169449042037347019018272812),(461,633891798155447435563205296156),(462,134152700993689),(463,9002826343619750215724),(464,1099007517063979172),(466,75566940623005555088785586),(468,1058471817587605548),(470,8818412960925818290228),(471,2393487760056462351299445629517828),(472,9445602261633785274464),(473,14966546578),(474,633897239908249382807682809952),(475,98966247743540),(476,117110941868213),(477,999917329072070758),(478,4523291815260892398415288331763778),(479,11274657832),(480,1098978926540390553),(481,117112149811244),(482,9445602264933125660716),(483,6494037630451750895660),(484,121509792972828),(486,14027432032),(487,864790091011719209),(488,9445804940660856307808),(489,14027399264),(490,633897541549340921010334974048),(491,321264441793256784820945166951532936396828),(492,14026940512),(494,9002826357366263160900),(495,1099004217321234578),(497,1108003719121936531),(498,8744810653109174239272),(502,122609975935072),(504,1044961022799683789),(506,135805055344684),(509,1044961020786016300),(510,14765695172),(516,117110136397868),(517,73753035317191155001876524),(519,9076843043636752203878),(521,609133904986599416346117660769),(522,122610244370528),(523,4989873899201702315859107291406361),(525,1071967225186164832),(531,959382731456159913),(535,16577691861),(539,990909028157898884),(541,7859213796492960931987),(542,869294244153507868),(543,1108007019066613958),(546,990909029164687404),(547,70125778116882415158607968),(549,968391031362732128),(550,75566940591480358435463369),(551,9002970490146860630117),(557,69827176546398),(560,125906229542956),(562,121510732496924),(563,7121298996998213673056),(564,122610244640864),(565,122606217838688),(566,16846250110),(567,121510330736668),(568,995415378645057633),(569,1026930678283706420),(573,16846119038),(575,16576921702),(577,8781555508725532311654),(578,1099004214502015020),(580,106115691053182),(581,122610378874976),(582,122609573568608),(585,122610245099646),(586,9445602261634254635036),(587,1067479020399124524),(588,1004422574275289185),(589,1004422578033639551),(590,141300130111585),(593,12885336109),(595,1153042464845856864),(597,1153043565162791008),(598,9445732885816805687392),(599,999920077515260000),(600,125907236102188),(601,17248559230),(602,1153052361860161737),(603,69825297080375),(604,69826370822199),(609,105565196288045),(610,1031414485225668652),(611,1098977826827182124),(612,9076870068534930358374),(615,1058473469204021350),(617,131406606360702),(625,1062977070777794724),(629,16040943742),(630,1031441426146566246),(633,531481937547378695),(635,9076870065234516426854),(636,100067035111527),(637,15638012006),(638,128108474212454),(639,99517815881786),(640,16577388646),(643,486445391383535689),(644,16040452222),(649,135804652871806),(653,128108473950310),(654,15637749862),(655,16577650790),(656,131407411134566),(659,1153052361390276734),(661,16040943718),(662,125906430894124),(664,9445859000902036734078),(666,120960709206197),(668,106113610194997),(669,7181475932),(671,7084364974253111541824),(675,7121267469050499432550),(679,134152566628396),(680,1031441426145919020),(681,138004414546047),(682,9003042540048410787884),(683,869294244153565228),(684,77379443796107671557111836),(685,101167217549356),(689,8707894651364685422636),(692,117111142481948),(693,134155117174812),(694,1098995421160407068),(695,9445804952206466400352),(696,990879888682876956),(697,1031441426146426982),(704,604179726793211598816805068946),(708,1044961022799421484),(719,9445602257235738828828),(722,9445804952206936621100),(731,3984965149811403989012),(732,9002965970608408698964),(748,128657491853511),(753,463926292795432998),(756,14228652116),(759,134701919838310),(763,73752887671166675153362988),(765,572022030372397118),(778,100059853537308),(787,106114751733918),(789,14227767341),(792,1062975420436652134),(795,9002875898615794270360),(796,959377233696301100),(799,106114550341728),(806,8523595838),(808,100067638255670),(810,73752887671172173986726069),(811,11274821672),(815,468429893160771625),(818,60480052568134),(819,67076987985997),(821,15906676780),(822,1062946278478282789),(824,7121298997547969486944),(825,4686022466316049661978),(827,10200784920),(829,1044961021927129132),(830,572024229194113079),(831,869294787197820956),(832,12953460894),(833,33551602663466231138893870),(835,495452590638030889),(836,1071980970558169190),(837,833265441161150488),(839,12886278184),(840,869299193029853337),(841,15235457220),(852,12886147096),(854,1071984266945257574),(860,1099008066819752038),(862,810737003167514676),(867,108314177724548),(869,69218936178212807294337126),(871,125908511531209),(874,1153042464376094816),(901,12080840728),(907,869295893421146208),(911,1031423831544315944),(917,9003002016997143888004),(931,1053962173800874068),(945,34088551882774),(957,819722210310119483),(966,9003074085041038983270),(973,1053962173867958469),(981,16846069956),(984,106115086336028),(991,8707894651364685938852),(996,75566940623005555088842956),(997,7416383839136856023180),(1002,828762947690086502),(1003,109961364119576),(1007,968374537212338308),(1018,7933059328928937877606),(1023,106115691372688),(1025,8449568150896902185082),(1031,73753182891128349166551142),(1034,1108014716520284262),(1038,9003074083387744747622),(1039,14362935448),(1041,14362542177),(1044,819752450236145826),(1053,486445391383207977),(1070,134155184283795),(1077,134152768102547),(1082,7932928709695397691545),(1083,106114550341785),(1086,833265447134036008),(1087,1049448671051579432),(1091,89070240825402),(1092,959364587500781715),(1095,56631627382820),(1096,833258850064269364),(1097,97318120980524),(1099,968391031162069145),(1103,125906430894243),(1105,1572909),(1106,69822948237334),(1107,108312969625746),(1109,75566866754954021261688934),(1113,34088551882790),(1114,604179122219364580645621506084),(1117,30240126828564),(1123,572022031244599351),(1127,130307497607301),(1133,2251609940123301666887350513639463),(1135,15235514581),(1136,106114751668377),(1139,14295793757),(1141,16577634500),(1142,1062977070777671843),(1144,117110337872019),(1147,486445941139406884),(1148,59380540940324),(1153,1099007517265797316),(1154,819750800968704165),(1157,463904850171043881),(1158,8560320698775009304709),(1159,125909316288644),(1161,8449568162991865798759),(1166,14631002263),(1178,968371786755547283),(1183,14294949957),(1184,122060220711091),(1197,134155184300245),(1200,106115020169380),(1209,12885426229),(1211,9445602264933326987424),(1213,11274723368),(1215,1153027619291398207),(1216,860244157367992361),(1217,16846127317),(1219,1053962173263970376),(1220,12886376512),(1221,1076482915011870838),(1225,1076465322825826422),(1229,1108007568553484435),(1230,1572917),(1235,905324691513933977),(1242,12214255669),(1248,9445602264933259804825),(1250,8523710556),(1251,486445941139071012),(1255,3984965149813551734820),(1256,67077457846357),(1261,38387305919409498479984711),(1266,69822948237350),(1269,128657491853370),(1274,1053962173263806516),(1276,2576128492272046993798200480104454),(1277,463926291654434857),(1283,1053962173263822902),(1289,1053962173263708200),(1297,486445941138989091),(1301,99517815881782),(1303,125907034890421),(1312,12080128052),(1313,14227554329),(1314,120960574963893),(1318,33551602663466231138893873),(1320,1474625),(1321,125907034874025),(1324,125908377288837),(1329,1098995421161267333),(1330,56631627194409),(1332,7416487442269720486038),(1333,14362001461),(1338,3984965149812410720297),(1341,4685936917165052977193),(1344,10200981528),(1346,9076667383459068944550),(1354,1098984424098439315),(1357,1026919682362613907),(1358,1573044),(1360,69826908110910),(1364,7084364974254185283648),(1378,14227767349),(1380,69826908110942),(1388,4161200135),(1391,125909316837577),(1397,12214255661),(1400,1053962173935091798),(1403,117110270763161),(1405,100064081920067),(1407,549494686386659373),(1409,54429986775078),(1412,117110270763177),(1413,12214345782),(1420,128657491853357),(1423,125908377288905),(1425,572013781484757033),(1426,7822234731705210650708),(1427,14228324449),(1429,118209782390937),(1433,14228652129),(1438,10201079832),(1444,59380608049219),(1445,274854729019137883487955435547),(1449,73752887671172171906097289),(1451,125908847075461)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2480542 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2de18783010c29 0x2dc11d82ad0c29 0x2de0148345061e 0x119a09cc30103a1) (w 0x4e4170875b069e 0x2de0148131016e 0xb84098c06f0649 0x1b7c180834f0273)) (q (w 0x1b8401483450116 0x2baa05bc03d016e 0x2dc01e80290602 0x2704041875a8283) (w 0x52401e834505be 0x20e0a080b70052 0x11ac2938a6506d5 0x5061a283270d02))) (q (q (w 0x50431f8a650375 0xb7c36f82a5150a 0x1b6c37082710602 0xf4014805f0106) (w 0x10943cf403d816e 0x1c4100408387da 0x10c3bd83ae80e3 0x17e417a82f300ea)) (q (w 0x144456c808304c2 0xc3c1b385db05ca 0x22418282eb068a 0x281a021c4890296) (w 0x1054269824f029a 0x1224021807107b2 0x17c0148345060a 0x5ac05a88ba8087)))) (q (q (q (w 0x107c01740718262 0xd141f6876d01a2 0x534125801280eb 0x18e41c583b5086e) (w 0xfb41a2820103ee 0x1d423582eb082a 0xc94246848b00e2 0x4e1a2846b05d6)) (q (w 0x16940a6824b140d 0x18fc24680130a12 0x11ac20a82eb064a 0x18fc1c94013868a) (w 0x10c00985270a12 0x4e02f8029068a 0xc0423582eb0271 0xa401e8013068a))) (q (q (w 0x1c6169875c8087 0x11ac17581310086 0xf4009808b0602 0x52021c029068a) (w 0x27d428483cd0c7e 0x149c045813105c2 0x97c236847b0602 0xd3c01483450026)) (q (w 0x4e01e80290086 0xf64127814d1425 0x11ac1a2848909a6 0x5341f24043882a) (w 0x18fc24685090b4a 0xc9420a846b068a 0xa41a783450086 0x12240a5822e8087))))) (q (q (q (q (w 0x72a03ac029068a 0x10c03a85270a12 0xa41a28013069e 0xa5c581877e8027) (w 0x120c1b484f70332 0x152c41d865f097a 0x144c17281690a22 0x1a0418083ed09a6)) (q (w 0x1a0410a4043860a 0x10c41d83d906d6 0xd1418284890296 0x7cc3f140438a96) (w 0x16fc27b8199052e 0x11fc241853106d2 0xd141c5883b138e 0x10c0b485110a96))) (q (q (w 0x13dc0cc829680eb 0x14c41b4877f0b7e 0x20ec23f836b0906 0x11ac1f6868100ea) (w 0x10c0b4854b068a 0xdaa03ac05f0052 0x1d4041c5271076 0xa4021854b068a)) (q (w 0x6ec0e5407580be 0x13ec2df836909ee 0x20ec0c5836b0526 0xd1423583ed0d02) (w 0x17c01480430a96 0xf4009807504e2 0xa41a280430106 0x17c009854b007a)))) (q (q (q (w 0x512009c013077e 0x189c1a2803d87b2 0xfb4244814b060a 0xe2021c0290026) (w 0x52c01e403985a6 0x2416e403d8c4e 0xf41ec8095095a 0x189c181834500c2)) (q (w 0x12240a58013060a 0x2c6201ec0430052 0x12b42ac84eb0792 0xd1401e83d9042a) (w 0x52c00983050c4e 0xf602180290912 0xec401cc1c30071 0xa42448013068a))) (q (q (w 0xe4098403d807a 0xf4014834504a6 0xf401481370026 0xa612281308027) (w 0x49c0098a510595 0x4c09481428073 0x17a42148012807b 0x12fc23f85ca8087)) (q (w 0xdbc0df4075897a 0x136c23680748107 0x15ac19d83490022 0x221c04187970802) (w 0x144414184c702c2 0x10242e8838d00be 0x298c219879680eb 0xe34164807509fe)))))) (q (q (q (q (q (w 0xb6c2e8801305b2 0x195c01c803d0086 0x10d40094039807a 0x26240bf806a807b) (w 0xa0a021c1c30dca 0x10a03ac2271552 0x2cf2021c039007a 0x10c01c8a510472)) (q (w 0xe408c8a508107 0x10c42f4833701b6 0xe645180430106 0xf9c34481d30801) (w 0x15ac3cd40438ba2 0x22613683328107 0x2d618280bb0911 0x2d419088e10645))) (q (q (w 0x2de171843c816b 0x72205dc30f00d5 0x4fc24440d185be 0x2d209bc3210652) (w 0x170c2a340b58966 0x4fc34081fa8283 0x4be1b584b3025e 0x3ac31381cf10ed)) (q (w 0x4ce12a8b530266 0x4fe01c80b701a1 0xb440a2c4350dc5 0xc3c0458614828f) (w 0x4c09f81468117 0x4221891c827f 0x9c01580e1020e 0x9fc13d826d032a)))) (q (q (q (w 0xf5a013c2b30276 0xc1424482eb00c2 0x167a015c13f0072 0x2e43b140e1848a) (w 0x148426440b99166 0x7f20a3c47f0616 0x1b6a0a5c1370276 0x12cc0a58137048a)) (q (w 0xadc4bd801e8297 0xe40a5870b0072 0xb4c064414b827e 0x620a5c14b0193) (w 0x660b58511009e 0xac03083a305b9 0xe42448303062a 0x150c1c9802b827e))) (q (q (w 0x52c09f80390386 0x2e41a7897e809f 0x137447b802108ae 0xcc09d804f1692) (w 0x18540b5867f04f2 0xe4156813f061e 0x17c0a580130a22 0xaa010c0390966)) (q (w 0x14440e188f70a86 0x12cc192805f0296 0xe409d813f069e 0xce22881068057) (w 0x181401585430cd9 0x1d7403085f90066 0x12cc1a783250912 0x8401c813b027e))))) (q (q (q (q (w 0x4da010c70b0192 0x324015c4b3069e 0x10d409f80390042 0x91c39940218026) (w 0x1b6a019c2390176 0xc3c345803302ba 0xc3c345802a8067 0xae09f80210072)) (q (w 0x1bac1c580370085 0x10f406b808b1046 0x1b8c21984290966 0xac0098039087a) (w 0xacc05a40138042 0xe401080130cee 0x8615881128027 0xae13384490205))) (q (q (w 0xe623783550889 0xeea009c03d0025 0x9ea015c01d0056 0xf60b081690042) (w 0x4c2fa8aff00bd 0x7b42f7830c8087 0x200406380b101e6 0x9bc34885b30842)) (q (w 0x2c9409d85b90006 0x584009805f0de2 0x229c200404f92c2 0x13c2e8842711e2) (w 0x13e158896102ea 0x22d2045c0430c55 0x108428886f307ce 0x1744013803d0db6)))) (q (q (q (w 0x152c009804f0116 0x344451804300be 0x2d4a013c2e3086a 0xb8c08b403d884e) (w 0x10e06882b5004e 0xfcc02a85070f59 0x1952027c05f0026 0x22e2f485d1084e)) (q (w 0x34415a8043009e 0x23e2027c05f0a96 0x152c02782d901fa 0x584035404f80be) (w 0x1eb4287833f09ba 0x152c06883f300aa 0x10c045801300be 0x10e06881c3056a))) (q (q (w 0x2841a383bd095d 0x114422f845508ba 0x17d42a58027138a 0x17c28880130baa) (w 0xfcc02a87a90e4e 0xf4c021804f0026 0x484534406b804e 0x12bc041849b102a)) (q (w 0x28404b8569085e 0xdcc22584fb07a6 0x14440ea40838ba2 0x17a417180828117) (w 0x9c02780d100d6 0x2142f4404f8026 0x1c9c02787ad139e 0x10c04582d901fa))))))) (q (q (q (q (q (q (w 0x17c2a580270d52 0x94c17184948087 0x9c06882b106e2 0xacc091404f8086) (w 0x13c021806b86e2 0x10e15e802701a2 0xdc415882530929 0x1bc04b86d4809f)) (q (w 0x10c406b408386e2 0x10c0688083010b 0xb8c01388a306e2 0x269a013c0430402) (w 0x84c3da40438276 0xadc021408b821a 0x1de459587b48087 0x10fc209840c816b))) (q (q (w 0x2b14019876a8173 0x9c21485e901b6 0xa403783808177 0xdc401382e1012e) (w 0x1d72068c0130baa 0x1db2079c0130426 0x1d6c00980f306fa 0x1b7c08a802702ba)) (q (w 0x34601380d102ba 0x34420d898b0139 0x92400985f50baa 0x2760db8371004e) (w 0x9c4ce8223024d 0x22c3c840d1813a 0x462045c0130ef2 0x34454e808b066e)))) (q (q (q (w 0x22e04e86a9004e 0xf9c54e817f01a9 0x33c0d340d5804e 0x13c430581510902) (w 0x15242ca855d1542 0x223c26b85430a8a 0x1414151837b0676 0x17542fa805f097e)) (q (w 0x58c4c440cf8026 0x9243d487b5019e 0xa1c29483d3004e 0x33e04e808b01aa) (w 0x33c16b82231481 0x4a40fc40cf804e 0x35601389730ebe 0x3421c83a70091))) (q (q (w 0x16542a1860509ae 0xbbc550855d0abe 0x17542fa86510cfa 0x4c02f8505097e) (w 0x12616d81f8801b 0xfcc22580d5001a 0xf4c1b780270492 0x4343c8400d8a52)) (q (w 0x3ce3da80130ef2 0x34079804914a1 0x9c354808b019e 0x122c075400d813a) (w 0x6b429a803d1282 0x344c485d110fa 0x96c0b7408b813a 0x174401e8158819f))))) (q (q (q (q (w 0x33c448875f0876 0x178c27781a30abe 0x53c04587b506c6 0x342ea85f5097e) (w 0x143c06887790d6e 0x17c009809d0f5a 0x33e17080808117 0xf40f040d18ebe)) (q (w 0x3442e8817f10fa 0x9c124808b0a3a 0x20201ec00d013a 0xf6006803d05b6) (w 0x206013810f1311 0x274040810f1481 0x2674006803d004e 0x25ec390400d813a))) (q (q (w 0xf6013800d040e 0xf439182130e49 0x1c92040c00d0026 0x1c8c0408735021a) (w 0x3436d8013007a 0x1c8201ec00d0d1e 0x9c3938311019e 0xf2040c03d001a)) (q (w 0xe14390403d819e 0x9c0408263007a 0x3c4041403d801a 0x1c8201ec03d001a) (w 0xf439382d70092 0x49a006c00d004e 0x1c5a01ec15703f2 0x9c1c24049818a)))) (q (q (q (w 0x5dc2fb82828103 0x9c06485d10102 0xe0c19240818cee 0x25c037834f06e2) (w 0x324041c0270026 0xd3c1b8821c8117 0x9bc1ee409d804e 0x150c19d8333013a)) (q (w 0xdcc22784010f36 0x174431c83c30a9e 0x144404180810116 0x36006802700be) (w 0xacc54a809304f5 0x3406480818ba2 0x354006c083004e 0x20c16b803c8107))) (q (q (w 0x4a2006c00d004e 0x20e009800d00aa 0x322045c55d0b49 0x24e04180270622) (w 0xac41e280910651 0x1b6a048c17f048a 0xdc4048809d8862 0x4c01389c50a86)) (q (w 0x24c22f80c90106 0x157434384fa8123 0x9ac1e985970b36 0x27142a184310dc2) (w 0x117c1a78371020a 0x4c04980c90122 0x20c02f800d004e 0x20c1b880d68123)))))) (q (q (q (q (q (w 0x341c48091001a 0x13c04e40838122 0x24604180270622 0x8e4049c4310d51) (w 0x9c00680550e4e 0x2fa048c0130122 0xdc429c8329003e 0x1bc0138091069e)) (q (w 0x3402a89890106 0x292048c0130122 0x27645282f705f6 0x144453a83f90b6d) (w 0x165c1e9826a814b 0x4c41728aa10aba 0x3bc004834f06e2 0x1bc01385d5001a))) (q (q (w 0x33e00980910106 0x1d92068c2ed0eb9 0x11e410a83d3085a 0x185425c84b70aba) (w 0x3441a7837100b2 0x33c176801300aa 0x9c006808300de 0x33e041806f0a72)) (q (w 0x236c33940d18126 0x9c00989e50972 0x12e425b8b4b01ab 0x2d41798b230026) (w 0x199c3d48791083a 0x15142fa85d50122 0x3402a875f00be 0x267406880cf0026)))) (q (q (q (w 0x30c0f240b5819e 0xbcc25c86730a5e 0x58413d82a90ef2 0x30e00985f50f52) (w 0xec04e88f90355 0x19bc334833d03c6 0x2a41c8838705f6 0xfe41fb84c10542)) (q (w 0x137426c89c70686 0x1ea401380c305f2 0x288c2fa86670d6e 0x2714052875f08aa) (w 0x17c00985d50a22 0x114408180ed0f22 0x3402a80b5138a 0x34405080cf0122))) (q (q (w 0xba01dc0130106 0x17a43ce82cd06e2 0x10a4006c00d0076 0x3542978672805f) (w 0x3201dc5fb0216 0xbc56240558842 0x12e401d88a48107 0xc7c3ce82e505f2)) (q (w 0xacc13d834f02c2 0x9c01780830ed6 0x17d409d85110baa 0xee02f800d0026) (w 0x10cc119802b14d5 0x4ec006801304ee 0xac3b640838076 0x20c21980810eca))))) (q (q (q (q (w 0x9c00680130076 0x15418786150276 0x99c00e87d68077 0xbc378800d0026) (w 0xf9c54086df148a 0x15401d86f10de6 0x2ec006401d805e 0xadc0d988748077)) (q (w 0x176429587250166 0x8a413380b9059a 0x4c1f3851f0056 0x9c09d8065001a) (w 0x34210803b14d6 0x21d42f781328057 0x7c3b6804307ce 0xac01d813b0e42))) (q (q (w 0xbc019800d0842 0xcc385801d004e 0x76013802f003a 0x1843e584330fc1) (w 0xae1a7831f0ffe 0x34378813b055a 0x15600e8027005e 0x3dc3ea8a9b078d)) (q (w 0x41c0008267123a 0xbf43ff82ff00c2 0xc1dc834f063e 0x206013813b055a) (w 0x204041c3b90e15 0x1e7200ec01d00aa 0x1bc43c2803b006e 0x6430a403b805e)))) (q (q (q (w 0xe7a00cc30f00be 0xdc3ae80558ba2 0x9c18780190f62 0x6600e803b003a) (w 0xa342fd80a703bd 0x1524392832d05ca 0xbc22889c50a76 0x3400984210276)) (q (w 0x1c92040c02700be 0xb3404082290086 0x177425f825b0b56 0x4c2fa805f0276) (w 0x8a42d680b88103 0xf9c0a780eb16a6 0x1c8400f876d0086 0x20409d800d0026))) (q (q (w 0x6401987b10842 0xec013802f001a 0xdc3714019803a 0x7600c86e1003a) (w 0x6400e80330e15 0x3200cc027005e 0x4ec156802f0056 0x65a00ec0270032)) (q (w 0x99c07b8005001e 0xbfc03081070002 0xd3c18f82fd0ffe 0xab4001801d0772) (w 0x1600c80270276 0xbc00280830de1 0x10d400640058032 0x6613389ea801f)))))))) (q (q (q (q (q (q (q (w 0x2bea002c00f0009 0x1400ec0130baa 0x4c12e87928057 0xee43b08331065e) (w 0x1401787c50056 0x1d6a015c68f000b 0x8e42ae875f118e 0x1754013802b0612)) (q (w 0x14009800d093a 0x150c00786a9133a 0x83c1894033800a 0xcec2508aa101fe) (w 0x114c22c88e70cfa 0x1db40d78473138a 0x1d7c3ad82ef0842 0x17a4013802b0472))) (q (q (w 0x342ea805f005e 0x267400980050bea 0xcc002800f0d52 0x99400d81528067) (w 0xa2408f819d0422 0x2a842fd8a4d0d06 0x3428882ef15b2 0x15242a280130baa)) (q (w 0xdd4164877700be 0x6e00680050066 0x1d6c177849f0c99 0x271416b8451070a) (w 0x9c01983750036 0x14006802f0bd2 0x18c105401b8026 0x224c2e8817f00ea)))) (q (q (q (w 0x3401381430ebe 0x142a1802f0bd2 0x14a421987648067 0xbbc550855d0b26) (w 0xcc11c82490eb6 0x12742ea80270056 0x3c3548543001a 0x2b22015c013000a)) (q (w 0x5cc2ae866513b6 0x175400680270f5a 0x15242a285430026 0xb5c0a1843300be) (w 0x4c006849d0056 0x276a015c0050036 0x27ec53d89f9008a 0x67c006805f05de))) (q (q (w 0xdd42798b0b0026 0x17542a285490056 0x12fc002800d0026 0xae02f801b0a0a) (w 0x17a44e2893f09ad 0x12fc0028013005e 0xac02f801b0a0a 0x1aa457b8a508037)) (q (w 0xbc2f48033001e 0x2672015c0050036 0x1d7a015c02b000a 0x3401381430446) (w 0xce01780050bd2 0x1d72006c1130019 0xbc2f4800d1612 0x1400d80330592))))) (q (q (q (q (w 0xa0c0b088b4801b 0x144452085d10786 0x9c59e8337001a 0x4c02f802f0bd2) (w 0x6c019802b000a 0xcc57b8a40801b 0x3401785e90036 0x36002899d000a)) (q (w 0x1ca40b0851109b5 0x17440368b090c6e 0x2cf416b83370ec2 0x17c01785e9004e) (w 0x343d483310656 0x2bdc00e4013800a 0x142f48013001a 0xb5c3b04013805e))) (q (q (w 0x1400687a90026 0xb4c00786e2800b 0x324002400d800a 0x3400282d300aa) (w 0x1f542c0400d804e 0xab43fa80cd01ce 0xb4c3ce400f8006 0x36006802f000a)) (q (w 0x1600682db0009 0xe3c390400d89aa 0x4e002866b053e 0x1d7400dca530009) (w 0x4e00982d10e4a 0x761b880970735 0x1db428f80250eb9 0x14163807d0842)))) (q (q (q (w 0xda42498340804f 0x1ec12b82c1120a 0xa2c264836d0016 0x11fc1b584b306be) (w 0x14163807d07e2 0x2c013801c8017 0x164a00ec1c30eb6 0x1f4335834f063a)) (q (w 0x72013c00506e2 0xe3c002401d80e2 0x16f420b88868057 0x63406e84611006) (w 0xbe00285f5011a 0xb9c0ff80390031 0x118406e808d110e 0x3d41a94019800a))) (q (q (w 0x16ec1418403114e 0x664267840f0b7a 0x1f43cb8515008e 0x1bc081808d058e) (w 0x173404b895b06d2 0xb4400284ed005e 0xc3c30a800b005e 0xe3a017c4350386)) (q (w 0xbc019c00505c6 0xaa009c013003a 0x4c093801d9146 0xdac40a827c8027) (w 0x11fc163807d07e2 0x1544002402f800a 0xe410f875c8073 0x9c210876d07ce)))))) (q (q (q (q (q (w 0x1734242403b8eb6 0x11b44fa4043800a 0x10c005404588f6 0x1322005c1c90076) (w 0xdac08483f104d2 0xb1c2e6807d0cd6 0x49a01dc00508fe 0xfcc051400b8016)) (q (w 0xb8c3d84043800a 0xac02182bc80ab 0x12021c00b0026 0x224140405f8a5a) (w 0xad42aa837700c7 0xb1c2e6851b121a 0x62036c005031a 0xf40ab81430592))) (q (q (w 0x2c00986a900da 0x18c272406d8086 0x243415a818706ee 0x1416385cd0a36) (w 0x1d616c82ce80c7 0x20a40af407b80c6 0x10dc07c84cf0a56 0x1f41a0819102fa)) (q (w 0xdcc2768063058e 0x1b403d80050b9a 0x2c00980430d52 0x14415581108017) (w 0x42009c0050a02 0x20540628889015e 0xda42b1880f0d8e 0xfc42a8866b09be)))) (q (q (q (w 0x140416385cd00fa 0x1f41b64011800a 0xb1c1b4845b0aba 0x143b6847d0bea) (w 0x10c27e80fa8087 0x36c0098501050e 0x4e00285cd001e 0x12c35e83ad01bd)) (q (w 0xab400981490092 0x3e00285cd001e 0x1f41f880450525 0x3c1808005058e) (w 0x3e0058501017e 0x24d4131811d0931 0x1af44ad8411057e 0x101c1f380cd0fbe))) (q (q (w 0x424008856302f6 0x140416385cd0cd6 0x1d7c05f800501b6 0x158c36388aa8027) (w 0x19ac008878d008a 0xb1c2e6807d07e2 0x3c05f8013000a 0x240c22640118016)) (q (w 0x1f42e6834d0c62 0x130c0084013800a 0x1734002400f801e 0x10e1a680048023) (w 0x12022c5cf0009 0x14940024049830e 0x14633580048097 0x12031c5890009))))) (q (q (q (q (w 0x1334002406d8996 0x206271800480f7 0x12041c4e70009 0x137c002409189c2) (w 0x2861ac8004813b 0x12051c3570009 0x148c00240a586a2 0x2a60c88004814f)) (q (w 0x12057c4e50009 0x3443f40b38a9a 0x2d63df8004801b 0x1205cc3fb0009) (w 0x227c00240bb945e 0x3161a980048187 0x12067ca590009 0x23b400240d1898a))) (q (q (w 0x35e38f800481ab 0x1206fcb570009 0x12c400240e7824a 0x3b625a800481d7) (w 0x12079c2950009 0x233c00240f7892e 0x3ee35c800481f3 0x1203ec07d0009)) (q (w 0x15cc00240fd8d96 0x40e163800481ff 0x12083c81d0009 0x240c002410b9006) (w 0x4464898004821f 0x12089c3770009 0xd04002407780ee 0x1e0038004822b)))) (q (q (q (w 0x1208bc29d0009 0xf7c00241198c62 0x4862428004823f 0x12091cb1f0009) (w 0x5ec002412586ca 0x4ce20580048253 0x1209bc5630009 0x634002413f87ea)) (q (w 0x5361d480048297 0x120a8c4610009 0x60c002415395be 0x56e0c7800482af) (w 0x120aec2350009 0x1b3c00240418082 0x58633d800482bf 0x1204cc0990009))) (q (q (w 0x37400240e581ca 0x236046800481bb 0x12084c1090009 0xfc00241638742) (w 0x1fe03f8004807f 0x120b2c1b10009 0x8c40024035806a 0x5ae1f8800482d3)) (q (w 0x1208dc11b0009 0x243c002416d8696 0x2c1dc800e800b 0x47e1f5811e8017) (w 0x2e007800b0039 0x3e01c82011501 0x2a0b7c42114d5 0xb7c005400f801e))))))) (q (q (q (q (q (q (w 0x572007c00f02e3 0x15ac071849900f2 0x4428f80c71336 0x108409d82cd0f3e) (w 0x4a4013833305c2 0x4240908137013a 0x40c008803900a2 0x3c00582df00fa)) (q (w 0x1e62198232804f 0x9e00580271339 0x10043d582990f91 0x51a05ac011016a) (w 0x31423685210456 0x55419a80f7013a 0x55c23f81030022 0xda2063c15b0252))) (q (q (w 0xb0c017827d012a 0xbe081816b06d6 0x2741b480d30189 0x140400881030232) (w 0x440a583c0812b 0x3c04c807e81a7 0x64c0dc803480ff 0x1f7c06581150bb2)) (q (w 0x3341f38411019e 0x14040078011112e 0x1f4081816b00fe 0x31c1f48122801f) (w 0xea01ac4fb01fe 0x9c00881210072 0xd403e802e8073 0xbe0b880270072)))) (q (q (q (w 0x4dc08d80950669 0x424356836d0516 0xdac03e816b00a2 0x9c23f80110206) (w 0x4c1b44035805e 0x5ac1b6828b001e 0x11fc081836b00fa 0xbc01a800b04ee)) (q (w 0x134128400b804e 0x37c00883ff02b2 0x4e174820a801f 0x1f401240278172) (w 0x1d743ad851f0206 0x4ec29c8ac4804b 0x96012800b05c2 0x2c9a017c16f03ad))) (q (q (w 0xbc01280358016 0xe5c1cc8552804b 0x229c07e835b044a 0x35404e80490152) (w 0x2c081807d01f6 0xbe28f8025008a 0xe60228049020d 0x274403e862b00c5)) (q (w 0x9400581030bea 0x85a012c02f0a86 0x9600580250852 0x2a54017c0d704f5) (w 0xac54e403b808a 0x27442a1803900ea 0x2a7400585e90bea 0xd3c2c94025804a))))) (q (q (q (q (w 0xdac03e84b300a2 0xe2026c1c90073 0x136026803985be 0x95c1af4075804a) (w 0xdac259848301da 0x6c03a407f89f6 0x6f407783be812b 0x1f421e812f0992)) (q (w 0x11fc005810306d6 0x25403a80250056 0x4942ad8a2a804b 0x1d40198024812b) (w 0x940058b32804b 0xdac03e84c8804b 0xc1a03ac47f0206 0x11fc081836b0586))) (q (q (w 0xb0c08b828a8133 0x2642d7810306d6 0xd3c028859a8133 0x27d204ec37107a6) (w 0xf4c22380770792 0x2e627d8371017a 0x14419289930b25 0x2f603e8371069e)) (q (w 0x940e485f500de 0x17d405e40c7815a 0xb7c012806f015a 0x262056ca9d018e) (w 0x1fe012807d00fe 0xdac16180510add 0x32e03e8098818f 0x1fe056807f024d)))) (q (q (q (w 0x11941e4837f0e8d 0x1fc0568038819f 0x128c06380ca8073 0x94056807f0072) (w 0xe2038c0710073 0x9a01cc07105c2 0x1f41a7802780a2 0x1dc13e40718016)) (q (w 0xb0c04c83d301da 0x1fe081836b00fa 0x7601c801b0039 0x15ba04cc3bf0055) (w 0xb4407389eb0a56 0x3bc23283c90012 0x1bc022800b0206 0xac04c806b06e2))) (q (q (w 0xac01c409980fa 0x7404c88a28057 0xcc01580250072 0x52c31b401d8072) (w 0x56c0404025808a 0xb4405e402b814a 0x1bc2ea875d0bea 0x14e40058ac48067)) (q (w 0xd403780330073 0x32400580311312 0x1d2019c04d0063 0x745288143036a) (w 0xc403f80330062 0xcc2f483b705c2 0x10643b640318016 0x74005876b02ca)))))) (q (q (q (q (q (w 0xce01880b90062 0x740b2800b042d 0xd601980310636 0x1b541e98077019d) (w 0x4ec187800b06e2 0xce0188033006a 0x3d4047825905b9 0x18413983ef0162)) (q (w 0x56c3ff82fd0d7a 0xb441a78071063e 0x26c3b680cd0eba 0xab4280807d0832) (w 0x17d4005876b0276 0x742fa89d10a86 0xcc005876b0062 0xc400e83610baa))) (q (q (w 0xc409d80388067 0xa9c0a040338066 0xc0415685010526 0x74018813b0066) (w 0x17a2018ca9d0192 0x7400580bb0126 0xc4022839d0062 0x57c411400b803a)) (q (w 0x1c8401b875c803b 0x47a018c00b0eb6 0x740b340338022 0xdc00d8732806b) (w 0x2c3ce80bb0f0a 0x76214801d006a 0x354040802b0665 0xae0a58051014e)))) (q (q (q (w 0x171c03d84c70671 0x2d201ac0dd008a 0x17241f583a5029a 0x1eac47580650ad6) (w 0x4402181530246 0x27d201cc13b02ce 0x54c0b5810f0ad6 0xb7c3b580110086)) (q (w 0x271201cc039014e 0x136005850b03ea 0xe600e84290071 0x1ec4054803709fd) (w 0xe7413d827f0076 0x7401c80450566 0x29c04e401d8016 0xb7c00e81c90073))) (q (q (w 0xefa032c01d0072 0x1a2038c039009e 0x474234810101f2 0x243408257095a) (w 0x157407685910b32 0xdc40538615002e 0x2c037830f07a6 0x19408280710072)) (q (w 0x760648009803a 0x5b201cc2d31485 0x19600e800905c6 0x2433b80390011) (w 0x155c1ca403980ca 0x1141718a950186 0x29c0b040658566 0x155c27f812480d3))))) (q (q (q (q (w 0x19400e406f8566 0x26004803906de 0x76a00ec04300d1 0x80c03084f900ba) (w 0x3ac0ab820b0142 0x2c129800900a2 0x10e00480788073 0x9140ab804b004d)) (q (w 0x4a404840278012 0x243cb405d80f6 0x19611f876480c3 0x1440ec82e90409) (w 0x12c129815701d6 0x1a60058009056e 0x242a013c039004d 0x12cc1a7832505ca))) (q (q (w 0x1ffc01340398016 0xf6402580e10052 0x58a013c37101e6 0x19c403480530022) (w 0x9d405f801f0006 0x94c025805102ae 0x10c0e4800b0e42 0x10c013897a8007)) (q (w 0xa00fc00305c2 0x1bc2001c01f05be 0x4e200fc20104d6 0x242c4da402785ca) (w 0xdc41a780270016 0x9e05f80030086 0x22a014c2010dcd 0xbfc3ff860d07b2)))) (q (q (q (w 0x14e028837105ca 0x175c1b8834f0272 0x2fc021800b0bea 0x9e05f82df004e) (w 0xdc41a780530261 0xdc402c803080d3 0x260430a40598386 0xd3c03481310cfe)) (q (w 0x164005830f06e2 0x16600585f50bae 0x119a018c1c30061 0x175c1a7803100a6) (w 0x164170800b0bea 0x12ac228804c8063 0x17d40a485d70182 0x2c3ad81a106e2))) (q (q (w 0x3a40048765047e 0xc416f803106e2 0xe01380030086 0xfc2cc80d907a9) (w 0xd14004848907b2 0x16c00f402784a6 0x7e005814f103e 0xc600180430012)) (q (w 0x66a01fc34f0261 0x70c0258253004e 0x2ac293404d8292 0xe2c211876d07da) (w 0x1d941a2804d0e42 0x25da026c75b0012 0xd1402582b7004e 0xd1401f40278292))))))))) (q (q (q (q (q (q (w 0x25c01c8732807f 0xfc244857106fe 0x9c0a4830f0c2a 0x261c03681e8804f) (w 0x11b40f440398382 0xe42118af100da 0x16941ec83cd010e 0x10541f6846b00a2)) (q (w 0x2c00b855d0a4e 0xb7c17080268073 0x10c0188003009a 0x10c0018031013e) (w 0x4e00980828007 0x18200dc01b0005 0x2400d872d006e 0x6e004877f0016))) (q (q (w 0xc022886b005d 0xbe02f8002804f 0x860018021004d 0xc013c2b30075) (w 0x1441a780128063 0x11400480370032 0x2c00180350296 0xdc02386e28027)) (q (w 0x4c0d0801b0a1a 0x6a009c30f0c2a 0x84c39a401b8866 0x82c041810d05d2) (w 0xd4028834f0e4a 0x13c00480450296 0x13c36d83bf0006 0x9c00d80030f62)))) (q (q (q (w 0xac407840278006 0xb8c0138003005e 0x2c0098027804e 0xb401a80828027) (w 0x165c10583cd00ce 0xdc40e28051069e 0x6c00180450296 0x2c01380170aba)) (q (w 0x4a016c01305c6 0xa009c02d00ae 0x9c0e1801300d6 0x8400f40138036) (w 0x51200dc0130012 0x7e005801b006e 0x7cc17283d10fc5 0x1bac3cb8261050a))) (q (q (w 0xd1400b855d0342 0x212010c00b0012 0x240a7879f00b6 0x1b8c00583450006) (w 0x8c09540278026 0xa3c17280390a4e 0x108c0138261050a 0xa400f83450042)) (q (w 0x6c00b81a10aba 0x2c2eb80130012 0x5e018800980e6 0xc01b80b700dd) (w 0x2c00b80090026 0x4c02a80948027 0x2ec00180090566 0x264c480038006))))) (q (q (q (q (w 0x18a009c0031145 0xc0124017806a 0x12c00b89888037 0x6c4c4401f8006) (w 0x6e0098003003e 0xcdc59e401f94a2 0xb6400f801b02a2 0x1a4c09b401b8036)) (q (w 0x36c00d401f8142 0x4fc1f183328043 0x1f8c396816100ba 0x442108433001a) (w 0x6c00e814f00a2 0x36028801f0016 0x2c39381110f59 0x10cc16280030036))) (q (q (w 0xc1e7400d801a 0x392006c00d14a2 0x1c9c08980070a7e 0x2c00d80030d16) (w 0x8e432b401d8042 0x2ba00fc01b003a 0xad400280e50112 0x44c00380490096)) (q (w 0x7a002c00b0036 0x1e006801d05b2 0x760038003046d 0x17e401b810b1455) (w 0x2c0a5801902a2 0x1c00e82db05b2 0x58c0624007801a 0x36008816102ae)))) (q (q (q (w 0x4442e895b001d 0x4f4006400f8036 0x1c00883730096 0x3600482910006) (w 0x1c4ad816900c9 0xae400740198022 0x15fc253400f8006 0x4cc0f581350afa)) (q (w 0x2cc00380110082 0x6400782d50036 0xc6446f872b018a 0x217406f898307fa) (w 0x70c00883730012 0x98c0038169001a 0x1a3a004c0070012 0xc0048011000a))) (q (q (w 0x1de401b8790800b 0xc005800901a6 0xcc2b6400b8036 0x24008800b05c6) (w 0xf2002c005000e 0xc004800704ee 0x2a72002c00505b2 0xc3c840078006)) (q (w 0x2600284708007 0x6a002c00505d1 0x2400a400b825a 0x90c00083a30766) (w 0x2c2c6858f03de 0x34410580a30432 0x20c00283330412 0x234028802b002e)))))) (q (w 0x52c022803501ba 0xc1698001800e 0xc16d80008007 0x26) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h28 h30 h44 h56 h58 h60 h62 h64 h74 h93 h120 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u137 := (R Z3401 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480542 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4132,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1123 u94 94),(R (R Z2167 u74 74) u108 108),(R u121 Z3143 121)⟩,⟨(R u71 Z330 71),(R Z1338 u74 74),Z2394,Z3661⟩,⟨(R Z700 u74 74),Z1586,Z2646,Z3962⟩,⟨Z902,(R Z1868 u108 108),(R u120 Z2892 120),Z4039⟩⟩,⟨⟨(R u1 Z44 1),(R u71 Z1167 71),(R u60 (R u44 Z2229 44) 60),Z3259⟩,⟨Z387,Z1392,Z2439,Z3866⟩,⟨(R u71 Z749 71),(R Z1654 u94 94),Z2683,Z3981⟩,⟨Z926,(R u101 Z1899 101),(R u57 Z2922 57),(R Z4058 u93 93)⟩⟩,⟨⟨Z141,(R u120 Z1215 120),(R u101 Z2310 101),Z3325⟩,⟨Z503,(R Z1473 u157 157),(R u57 Z2493 57),Z3919⟩,⟨Z799,Z1728,Z2748,Z4000⟩,⟨Z969,(R u101 (R u71 Z1988 71) 101),(R u121 Z2940 121),Z4083⟩⟩,⟨⟨Z287,(R u57 Z1248 57),Z2351,Z3446⟩,⟨(R Z593 u74 74),(R u62 (R u30 Z1519 30) 62),Z2589,Z3943⟩,⟨Z864,Z1765,Z2821,Z4020⟩,⟨Z1022,(R u57 Z2076 57),(R u57 Z3012 57),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4139,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1127 u94 94),Z2183,Z3225⟩,⟨Z334,(R (R Z1362 u28 28) u155 155),Z2411,Z3668⟩,⟨Z705,Z1598,Z2651,Z3966⟩,⟨Z906,(R u37 Z1876 37),(R u120 Z2900 120),Z4043⟩⟩,⟨⟨(R u65 Z65 65),(R u71 Z1175 71),(R u60 (R u44 Z2235 44) 60),Z3263⟩,⟨(R Z410 u137 137),Z1423,Z2470,Z3898⟩,⟨Z778,(R Z1658 u94 94),(R u120 Z2692 120),Z3985⟩,⟨Z940,(R u101 Z1932 101),(R u57 Z2927 57),Z4065⟩⟩,⟨⟨Z163,(R u120 Z1221 120),(R u101 Z2317 101),Z3384⟩,⟨Z525,(R u62 (R u30 Z1504 30) 62),(R u121 Z2516 121),Z3923⟩,⟨Z803,Z1749,(R u62 Z2770 62),Z4005⟩,⟨(R (R Z995 u28 28) u148 148),Z2048,(R u121 Z2944 121),Z4087⟩⟩,⟨⟨(R Z296 u69 69),(R u57 Z1254 57),Z2366,Z3505⟩,⟨(R Z597 u108 108),Z1557,Z2593,Z3947⟩,⟨Z877,Z1813,(R u120 Z2834 120),Z4024⟩,⟨Z1053,(R u121 Z2096 121),(R u121 Z3036 121),Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4146,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1145 7),(R Z2219 u108 108),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u71 Z362 71),(R (R Z1366 u28 28) u155 155),Z2418,Z3745⟩,⟨(R u71 Z733 71),(R u30 Z1608 30),(R u60 Z2662 60),Z3970⟩,⟨Z910,(R u37 (R Z1888 u5 5) 37),(R u120 Z2906 120),(R Z4050 u93 93)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1187,(R u60 (R u44 Z2239 44) 60),(R u120 Z3310 120)⟩,⟨(R Z436 u74 74),Z1431,(R Z2482 u108 108),Z3905⟩,⟨Z788,(R u37 (R u1 Z1678 1) 37),(R u37 Z2719 37),Z3989⟩,⟨Z948,(R u101 Z1937 101),(R u121 Z2932 121),Z4069⟩⟩,⟨⟨Z183,Z1225,Z2329,Z3390⟩,⟨Z532,(R u62 (R u30 Z1509 30) 62),(R u121 Z2529 121),Z3927⟩,⟨(R u1 Z814 1),Z1754,Z2786,Z4009⟩,⟨Z1000,(R u120 Z2053 120),(R u121 Z2982 121),Z4091⟩⟩,⟨⟨(R u7 Z315 7),(R u121 Z1276 121),(R Z2376 u126 126),Z3525⟩,⟨(R Z623 u5 5),Z1562,(R Z2616 u179 179),Z3951⟩,⟨Z885,Z1822,Z2843,Z4028⟩,⟨Z1076,(R u121 Z2109 121),(R u121 Z3040 121),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4153,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u71 Z1158 71),(R u44 Z2224 44),Z3253⟩,⟨(R u71 Z367 71),Z1388,Z2432,Z3822⟩,⟨(R u71 Z742 71),Z1641,Z2676,Z3974⟩,⟨Z917,(R u101 Z1892 101),(R u120 Z2910 120),(R Z4054 u93 93)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1209,(R u37 Z2278 37),Z3319⟩,⟨Z462,(R Z1442 u124 124),(R Z2486 u108 108),Z3910⟩,⟨Z795,(R u101 (R u65 Z1704 65) 101),(R u101 Z2736 101),Z3993⟩,⟨Z958,Z1958,(R u121 Z2936 121),Z4073⟩⟩,⟨⟨Z187,Z1235,(R u62 Z2343 62),Z3430⟩,⟨Z545,(R u62 (R u30 Z1515 30) 62),(R (R Z2563 u58 58) u178 178),Z3939⟩,⟨(R u65 Z847 65),Z1758,Z2798,Z4016⟩,⟨Z1018,(R u120 Z2057 120),(R u60 (R u57 Z3002 57) 60),Z4101⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2382,Z3635⟩,⟨Z652,Z1568,Z2642,Z3955⟩,⟨Z895,Z1857,(R u120 Z2888 120),Z4035⟩,⟨Z1106,Z2135,(R u62 (R u57 Z3112 57) 62),Z4121⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4133,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1124 u94 94),(R Z2168 u74 74),(R (R Z3155 u93 93) u126 126)⟩,⟨(R u71 Z331 71),(R (R Z1339 u74 74) u94 94),Z2401,Z3663⟩,⟨(R (R Z701 u74 74) u94 94),Z1588,Z2647,Z3963⟩,⟨Z903,(R Z1869 u108 108),(R u120 Z2895 120),Z4040⟩⟩,⟨⟨(R u1 Z45 1),(R u71 Z1169 71),(R u60 (R u44 Z2231 44) 60),Z3260⟩,⟨(R u1 Z389 1),Z1393,(R (R Z2459 u64 64) u176 176),Z3868⟩,⟨(R u71 Z751 71),(R Z1655 u94 94),(R u120 Z2685 120),Z3982⟩,⟨Z932,(R u101 Z1901 101),(R u57 Z2923 57),(R Z4059 u93 93)⟩⟩,⟨⟨Z155,(R u120 Z1217 120),(R u101 Z2311 101),Z3327⟩,⟨Z515,(R u30 Z1501 30),(R u57 Z2497 57),Z3920⟩,⟨Z800,Z1732,Z2753,(R Z4001 u93 93)⟩,⟨Z970,(R u101 (R u71 Z1997 71) 101),(R u121 Z2941 121),Z4084⟩⟩,⟨⟨Z290,(R u57 Z1250 57),Z2356,Z3472⟩,⟨(R (R Z594 u74 74) u108 108),(R u62 (R u30 Z1520 30) 62),Z2590,(R Z3944 u93 93)⟩,⟨Z865,Z1773,Z2824,Z4021⟩,⟨(R Z1046 u5 5),(R u57 Z2080 57),(R u57 Z3013 57),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4140,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1128 u94 94),Z2188,(R (R Z3232 u64 64) u191 191)⟩,⟨(R u7 Z340 7),(R (R Z1363 u28 28) u155 155),Z2412,Z3670⟩,⟨(R u7 Z716 7),(R Z1603 u93 93),(R u60 Z2656 60),Z3967⟩,⟨Z907,(R u37 Z1879 37),(R u120 Z2901 120),Z4044⟩⟩,⟨⟨(R u65 Z67 65),Z1177,(R u44 Z2236 44),(R u120 Z3298 120)⟩,⟨(R u65 Z424 65),Z1425,Z2475,Z3900⟩,⟨Z780,(R u37 (R u1 Z1666 1) 37),(R Z2697 u124 124),Z3986⟩,⟨Z943,(R u101 Z1933 101),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4066⟩⟩,⟨⟨Z178,Z1222,(R u101 Z2320 101),Z3385⟩,⟨Z526,(R u30 Z1505 30),(R u121 Z2519 121),Z3924⟩,⟨Z804,Z1750,(R u62 Z2771 62),Z4006⟩,⟨(R (R Z996 u28 28) u148 148),(R u120 Z2049 120),(R u121 Z2945 121),Z4088⟩⟩,⟨⟨(R Z298 u69 69),(R u121 Z1265 121),Z2368,Z3506⟩,⟨(R (R Z598 u74 74) u108 108),Z1558,Z2594,Z3948⟩,⟨Z879,Z1814,(R u120 Z2837 120),Z4025⟩,⟨Z1056,(R u121 Z2100 121),(R u121 Z3037 121),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4147,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1146 7),(R Z2220 u108 108),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u71 Z363 71),Z1372,Z2420,Z3754⟩,⟨(R u71 Z736 71),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2663,Z3971⟩,⟨Z911,(R u101 Z1889 101),(R u120 Z2907 120),(R Z4051 u93 93)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1194,(R u60 (R u44 Z2240 44) 60),(R (R Z3313 u124 124) u126 126)⟩,⟨Z443,Z1432,(R Z2483 u108 108),Z3906⟩,⟨Z790,(R u101 (R u65 Z1692 65) 101),(R u101 Z2729 101),Z3990⟩,⟨Z950,(R u101 Z1938 101),(R u121 Z2933 121),Z4070⟩⟩,⟨⟨Z184,(R u120 Z1226 120),(R u62 Z2332 62),Z3412⟩,⟨Z535,(R u62 (R u30 Z1510 30) 62),(R u121 Z2532 121),Z3928⟩,⟨(R Z833 u145 145),Z1755,(R u120 Z2791 120),Z4010⟩,⟨Z1002,(R u120 Z2054 120),Z2999,Z4092⟩⟩,⟨⟨(R u7 Z316 7),(R u121 Z1277 121),(R Z2378 u126 126),Z3550⟩,⟨Z626,Z1564,(R Z2618 u179 179),Z3952⟩,⟨Z891,Z1845,Z2858,Z4029⟩,⟨(R u30 Z1087 30),Z2117,(R u121 Z3041 121),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4157,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u71 Z1161 71),(R u44 Z2225 44),Z3256⟩,⟨(R u71 Z368 71),Z1389,Z2434,Z3823⟩,⟨(R u71 Z745 71),Z1642,Z2677,Z3975⟩,⟨Z919,(R u101 Z1895 101),(R u120 Z2911 120),(R Z4055 u93 93)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1210,(R u37 Z2291 37),Z3321⟩,⟨Z493,(R Z1444 u124 124),(R Z2487 u108 108),Z3914⟩,⟨Z796,Z1712,(R u101 Z2738 101),Z3994⟩,⟨Z961,(R u37 (R u7 Z1971 7) 37),(R u121 Z2937 121),Z4074⟩⟩,⟨⟨Z188,(R u57 Z1239 57),(R u62 Z2345 62),Z3441⟩,⟨Z546,(R u62 (R u30 Z1516 30) 62),(R (R Z2565 u58 58) u178 178),Z3940⟩,⟨(R u65 Z849 65),Z1760,(R Z2804 u126 126),Z4017⟩,⟨Z1019,Z2059,(R u60 (R u57 Z3003 57) 60),Z4102⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1335 u74 74) u94 94),Z2385,Z3644⟩,⟨Z682,Z1569,Z2643,Z3959⟩,⟨Z897,(R Z1865 u108 108),(R u120 Z2889 120),Z4036⟩,⟨Z1108,(R Z2164 u108 108),(R u57 Z3117 57),Z4123⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4134,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1125,(R (R Z2169 u74 74) u108 108),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R u71 Z332 71),(R (R Z1340 u74 74) u94 94),Z2404,Z3665⟩,⟨(R (R Z703 u74 74) u94 94),Z1589,(R u60 Z2649 60),(R Z3964 u93 93)⟩,⟨Z904,(R Z1870 u108 108),(R u120 Z2896 120),Z4041⟩⟩,⟨⟨(R u65 Z62 65),(R u71 Z1172 71),(R u60 (R u44 Z2233 44) 60),Z3261⟩,⟨(R u1 Z398 1),Z1421,Z2463,Z3896⟩,⟨Z758,(R Z1656 u94 94),(R u120 Z2686 120),(R Z3983 u93 93)⟩,⟨Z935,(R u101 (R Z1904 u69 69) 101),(R u57 Z2925 57),(R Z4060 u93 93)⟩⟩,⟨⟨Z160,Z1219,(R u101 Z2313 101),Z3328⟩,⟨Z522,(R u30 Z1502 30),(R u57 Z2499 57),Z3921⟩,⟨Z801,Z1734,(R u62 Z2758 62),Z4002⟩,⟨(R (R Z992 u28 28) u148 148),(R u101 (R u71 Z1999 71) 101),(R u121 Z2942 121),Z4085⟩⟩,⟨⟨Z293,(R u57 Z1251 57),Z2359,Z3495⟩,⟨(R (R Z595 u74 74) u108 108),Z1553,Z2591,Z3945⟩,⟨Z868,Z1787,(R Z2829 u56 56),Z4022⟩,⟨(R Z1049 u5 5),Z2086,(R u57 Z3014 57),Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4141,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1137 7),(R Z2217 u108 108),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u7 Z341 7),(R (R Z1364 u28 28) u155 155),Z2414,Z3701⟩,⟨(R u7 Z722 7),(R Z1605 u93 93),Z2657,Z3968⟩,⟨Z908,(R u37 Z1880 37),(R u120 Z2903 120),Z4045⟩⟩,⟨⟨(R u65 Z68 65),Z1182,(R u60 (R u44 Z2237 44) 60),(R u120 Z3299 120)⟩,⟨(R u65 Z427 65),Z1426,Z2476,Z3902⟩,⟨Z785,(R u37 (R u1 Z1672 1) 37),(R u37 Z2710 37),Z3987⟩,⟨Z945,(R u101 Z1934 101),(R u121 Z2930 121),Z4067⟩⟩,⟨⟨Z181,(R u120 Z1223 120),(R u101 Z2322 101),Z3386⟩,⟨Z529,(R u62 (R u30 Z1507 30) 62),(R u121 Z2523 121),Z3925⟩,⟨Z805,Z1752,(R u120 Z2780 120),Z4007⟩,⟨Z997,(R u120 Z2051 120),(R u121 Z2980 121),Z4089⟩⟩,⟨⟨(R u7 Z305 7),(R u121 Z1270 121),Z2370,Z3519⟩,⟨Z599,Z1559,Z2607,Z3949⟩,⟨Z880,Z1817,(R u120 Z2839 120),Z4026⟩,⟨(R (R Z1073 u69 69) u93 93),(R u121 Z2102 121),(R u121 Z3038 121),Z4115⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4148,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1148 7),(R Z2221 u108 108),(R Z3237 u191 191)⟩,⟨(R u71 Z365 71),Z1373,Z2427,Z3756⟩,⟨(R u71 Z739 71),Z1637,(R u60 Z2667 60),Z3972⟩,⟨Z913,(R u101 Z1890 101),(R u120 Z2908 120),(R Z4052 u93 93)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1199,(R u60 (R u44 Z2242 44) 60),Z3317⟩,⟨Z452,Z1434,(R Z2484 u108 108),(R Z3908 u93 93)⟩,⟨Z791,(R u101 (R u65 Z1698 65) 101),(R u101 Z2732 101),Z3991⟩,⟨Z952,(R u101 Z1939 101),(R u121 Z2934 121),Z4071⟩⟩,⟨⟨Z185,(R u120 Z1227 120),(R u62 Z2335 62),Z3424⟩,⟨Z538,(R u30 Z1511 30),Z2541,Z3930⟩,⟨(R u65 Z840 65),Z1756,(R u120 Z2792 120),Z4011⟩,⟨Z1008,Z2055,(R u60 (R u57 Z3000 57) 60),Z4093⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z1282 u93 93),(R Z2380 u126 126),Z3613⟩,⟨Z632,Z1565,(R Z2619 u179 179),Z3953⟩,⟨Z892,Z1847,(R u120 Z2886 120),Z4033⟩,⟨(R u30 Z1091 30),(R u44 Z2121 44),(R u62 (R u57 Z3106 57) 62),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4161,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1163 71),(R u60 (R u44 Z2226 44) 60),Z3257⟩,⟨(R u71 Z369 71),Z1390,Z2435,Z3824⟩,⟨(R u71 Z746 71),Z1651,(R u120 Z2679 120),Z3979⟩,⟨Z922,(R u101 Z1896 101),(R u57 Z2919 57),(R Z4056 u93 93)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u120 Z1212 120),(R u101 Z2304 101),Z3322⟩,⟨Z496,(R Z1445 u124 124),Z2488,Z3916⟩,⟨Z797,Z1724,(R u101 Z2742 101),Z3998⟩,⟨Z964,(R u37 (R u7 Z1973 7) 37),(R u121 Z2938 121),Z4078⟩⟩,⟨⟨Z189,(R u57 Z1242 57),(R u62 Z2346 62),Z3443⟩,⟨(R u44 Z555 44),(R u30 Z1517 30),(R (R Z2567 u58 58) u178 178),Z3941⟩,⟨(R u65 Z856 65),Z1761,Z2806,(R Z4018 u93 93)⟩,⟨Z1020,(R u57 Z2067 57),(R u57 Z3010 57),Z4103⟩⟩,⟨⟨(R u71 Z327 71),(R Z1336 u94 94),Z2388,Z3645⟩,⟨Z687,Z1584,Z2644,Z3960⟩,⟨Z899,(R Z1866 u108 108),(R u120 Z2890 120),Z4037⟩,⟨Z1114,(R (R Z2165 u74 74) u108 108),(R u57 Z3118 57),Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4135,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1126 u94 94),Z2170,Z3211⟩,⟨(R u71 (R Z333 u69 69) 71),Z1341,Z2409,Z3666⟩,⟨(R (R Z704 u74 74) u94 94),Z1597,Z2650,Z3965⟩,⟨Z905,(R u37 Z1873 37),(R u120 Z2898 120),Z4042⟩⟩,⟨⟨(R u65 Z64 65),(R u71 Z1174 71),(R u44 Z2234 44),Z3262⟩,⟨(R u1 Z402 1),Z1422,Z2465,Z3897⟩,⟨Z768,Z1657,Z2689,Z3984⟩,⟨Z938,(R u37 Z1910 37),(R u57 Z2926 57),(R Z4064 u93 93)⟩⟩,⟨⟨Z161,Z1220,(R u101 Z2316 101),Z3353⟩,⟨Z523,(R u30 Z1503 30),(R u57 Z2503 57),Z3922⟩,⟨Z802,Z1735,Z2760,Z4004⟩,⟨(R (R Z994 u28 28) u148 148),(R u101 (R u71 Z2000 71) 101),(R u121 Z2943 121),Z4086⟩⟩,⟨⟨(R Z295 u69 69),(R u57 Z1253 57),Z2362,Z3500⟩,⟨(R (R Z596 u74 74) u108 108),Z1554,Z2592,Z3946⟩,⟨Z876,Z1799,(R u120 Z2833 120),Z4023⟩,⟨Z1050,(R u121 Z2093 121),(R u57 Z3015 57),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4142,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1139 7),(R Z2218 u108 108),(R (R Z3234 u64 64) u191 191)⟩,⟨(R u71 Z361 71),(R (R Z1365 u28 28) u155 155),Z2415,Z3742⟩,⟨(R u7 Z723 7),Z1606,(R u60 Z2661 60),Z3969⟩,⟨Z909,(R u37 Z1885 37),(R u120 Z2904 120),Z4049⟩⟩,⟨⟨(R u65 Z71 65),Z1183,(R u44 Z2238 44),Z3300⟩,⟨(R u65 Z431 65),Z1428,Z2477,Z3904⟩,⟨Z787,(R u37 (R u1 Z1677 1) 37),(R u37 Z2716 37),Z3988⟩,⟨Z947,(R u101 Z1936 101),(R u121 Z2931 121),Z4068⟩⟩,⟨⟨Z182,(R u120 Z1224 120),Z2325,Z3388⟩,⟨Z531,(R u30 Z1508 30),(R u121 Z2525 121),Z3926⟩,⟨Z809,Z1753,(R u120 Z2783 120),Z4008⟩,⟨Z999,Z2052,(R u121 Z2981 121),Z4090⟩⟩,⟨⟨(R u7 Z306 7),(R u121 Z1271 121),Z2373,Z3524⟩,⟨(R Z621 u5 5),Z1560,(R Z2615 u179 179),Z3950⟩,⟨Z884,Z1818,(R u120 Z2841 120),Z4027⟩,⟨(R (R Z1075 u69 69) u93 93),(R u121 Z2106 121),(R u121 Z3039 121),Z4116⟩⟩⟩,⟨⟨⟨⟨Z35,Z4152,Z35,Z35⟩,(R u7 Z1149 7),Z2222,Z3251⟩,⟨(R u71 Z366 71),Z1384,Z2430,Z3820⟩,⟨(R u71 Z740 71),Z1638,(R u120 Z2674 120),Z3973⟩,⟨Z914,(R u101 Z1891 101),(R u120 Z2909 120),(R Z4053 u93 93)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1206 u56 56),(R u60 (R u44 Z2243 44) 60),Z3318⟩,⟨Z456,Z1437,Z2485,Z3909⟩,⟨Z794,(R u101 (R u65 Z1703 65) 101),(R u101 Z2734 101),Z3992⟩,⟨Z954,(R u101 Z1940 101),(R u121 Z2935 121),Z4072⟩⟩,⟨⟨Z186,(R u120 Z1228 120),(R u62 Z2341 62),Z3427⟩,⟨Z540,(R u62 (R u30 Z1513 30) 62),(R (R Z2562 u58 58) u178 178),Z3938⟩,⟨(R u65 Z843 65),Z1757,(R u120 Z2795 120),Z4012⟩,⟨Z1017,(R u120 Z2056 120),(R u60 (R u57 Z3001 57) 60),Z4094⟩⟩,⟨⟨(R u71 Z319 71),Z1288,(R Z2381 u126 126),Z3632⟩,⟨(R (R Z651 u69 69) u93 93),Z1566,Z2641,Z3954⟩,⟨Z894,Z1848,(R u120 Z2887 120),(R Z4034 u93 93)⟩,⟨(R u30 Z1094 30),Z2122,(R u62 (R u57 Z3110 57) 62),Z4120⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u71 Z1165 71),(R u44 Z2227 44),Z3258⟩,⟨Z386,Z1391,(R u44 Z2436 44),Z3854⟩,⟨(R u71 Z748 71),(R Z1653 u94 94),(R u120 Z2680 120),Z3980⟩,⟨Z924,(R u101 Z1898 101),(R u57 Z2920 57),(R Z4057 u93 93)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1213,(R u101 Z2307 101),Z3324⟩,⟨Z499,(R u30 Z1448 30),(R u57 Z2490 57),Z3918⟩,⟨Z798,Z1726,(R u101 Z2745 101),Z3999⟩,⟨Z966,(R u37 (R u7 Z1974 7) 37),(R u121 Z2939 121),Z4080⟩⟩,⟨⟨Z190,(R u57 Z1245 57),(R u62 Z2348 62),Z3445⟩,⟨Z577,(R u62 (R u30 Z1518 30) 62),Z2588,Z3942⟩,⟨Z859,Z1763,Z2817,Z4019⟩,⟨Z1021,(R u57 Z2074 57),(R u57 Z3011 57),Z4104⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z1337 u74 74) u94 94),Z2392,Z3651⟩,⟨(R (R Z699 u74 74) u94 94),Z1585,Z2645,Z3961⟩,⟨Z901,Z1867,(R u120 Z2891 120),Z4038⟩,⟨Z1121,(R (R Z2166 u74 74) u108 108),(R u121 Z3142 121),Z4131⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
