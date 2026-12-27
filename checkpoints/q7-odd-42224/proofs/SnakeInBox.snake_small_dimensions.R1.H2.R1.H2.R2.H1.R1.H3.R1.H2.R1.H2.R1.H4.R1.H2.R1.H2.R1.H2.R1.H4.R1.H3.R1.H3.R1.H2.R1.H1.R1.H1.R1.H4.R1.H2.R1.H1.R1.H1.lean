import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s2486805 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 101717107859607) (lf 7047274597) (lf 3375481)) (node (lf 14228357266) (lf 11953940561512599404548) (lf 811091) (lf 102265050841116)) (node (lf 14966579355) (lf 1744981) (lf 140204511707326) (lf 123157516910646)) (node (lf 8560118009301034123400) (lf 139103322218653) (lf 3326251) (lf 138552827412566))) (node (node (lf 1368199) (lf 1531963) (lf 16712016101) (lf 11275395112)) (node (lf 100615985504407) (lf 114362498449544) (lf 16712114405) (lf 11274813480)) (node (lf 123705863954589) (lf 103367511405016791359471638) (lf 794689) (lf 647232)) (node (lf 1417387) (lf 9371950412022486253726) (lf 3408193) (lf 139654889193596))) (node (node (lf 112711552868493) (lf 1564735) (lf 8389501029) (lf 15033171975)) (node (lf 828750302635278472) (lf 5167947789) (lf 1693419988264484952) (lf 13087637548)) (node (lf 15369314467) (lf 66526963769369) (lf 3211529) (lf 15302418532)) (node (lf 4362477615) (lf 15772459235) (lf 3342667) (lf 4362477615))) (node (node (lf 14027202705) (lf 4362592305) (lf 7449927727) (lf 102264782405656)) (node (lf 1286299) (lf 123709085556881) (lf 16980599003) (lf 1695796)) (node (lf 100616656707747) (lf 68725987057749) (lf 3408153) (lf 16644694136)) (node (lf 12550824083) (lf 1892455) (lf 3424613) (lf 12550824083)))) (node (node (node (lf 1597587) (lf 855785096552530070) (lf 7047274537) (lf 3539321)) (node (lf 47830433718291) (lf 1026937276964839618) (lf 2056437) (lf 116558702215196)) (node (lf 1318945) (lf 1531272257522516036) (lf 8523849793) (lf 138550679928886)) (node (lf 32438747488291) (lf 9298154428528259072156) (lf 3391797) (lf 136354475212896))) (node (node (lf 22541666230281) (lf 12819325107) (lf 1117020816129425576) (lf 1105972)) (node (lf 6715326495144419672198) (lf 127557309071496) (lf 16443547861) (lf 13892911144)) (node (lf 123705863938193) (lf 122060220809366) (lf 3227907) (lf 15033172032)) (node (lf 1941677) (lf 123710025212065) (lf 3547567) (lf 1941677))) (node (node (lf 1433759) (lf 35738356211759) (lf 139104127639781) (lf 15436144742)) (node (lf 50029725442067) (lf 15906480325) (lf 16712106168) (lf 123156845821996)) (node (lf 15302197410) (lf 6376104027) (lf 3178765) (lf 16644595832)) (node (lf 4362477613) (lf 15772442787) (lf 3539285) (lf 4362477613))) (node (node (lf 10109185075051814371347) (lf 581699) (lf 1076488969238724782) (lf 10201194520)) (node (lf 2214846487) (lf 6107603027) (lf 17114816699) (lf 15301640244)) (node (lf 127005875314855) (lf 68725718556701) (lf 3277083) (lf 17047347326)) (node (lf 20669964338) (lf 108203214755541699262988326) (lf 3359079) (lf 20669964338)))) (node (node (node (lf 4630585349) (lf 101717107875993) (lf 66527500738601) (lf 3416479)) (node (lf 30238650327059) (lf 15503909063) (lf 2056419) (lf 126454307012636)) (node (lf 35736342732825) (lf 14295916741) (lf 1024121) (lf 123157785346106)) (node (lf 10994736881380318601250) (lf 140202833862875) (lf 3522869) (lf 136354743648356))) (node (node (lf 10268844169) (lf 12550774941) (lf 15906726115) (lf 524295)) (node (lf 48930482233353) (lf 1925325) (lf 8121147447) (lf 125355600674856)) (node (lf 1368227) (lf 53332287348821) (lf 3350935) (lf 16912449600)) (node (lf 4228243495) (lf 123709957996704) (lf 3342661) (lf 4228243495))) (node (node (lf 2214731789) (lf 69823216705591) (lf 139104127393965) (lf 16912539772)) (node (lf 10404368998033204142098) (lf 909391) (lf 2056315) (lf 138550008840236)) (node (lf 30239321546787) (lf 14967070931) (lf 3244303) (lf 17047249022)) (node (lf 3691421747) (lf 1603340847951945826) (lf 3342681) (lf 3691421747))) (node (node (lf 1728659) (lf 1630403) (lf 13577299093589848621104) (lf 125354526933016)) (node (lf 4228112407) (lf 6107586579) (lf 16980549869) (lf 17046683700)) (node (lf 8486285992611741450374) (lf 123709890977949) (lf 3162407) (lf 126458065109076)) (node (lf 1499191) (lf 131407143526599) (lf 3285391) (lf 1499191)))) (node (node (node (lf 319495) (lf 101717040758936) (lf 128108608659625) (lf 10200743943)) (node (lf 84023517438318590189256710) (lf 15637995657) (lf 1859763) (lf 94569274638376)) (node (lf 35736342700049) (lf 48934106488855) (lf 8389402689) (lf 138550948364346)) (node (lf 1417261) (lf 140202833862815) (lf 3359035) (lf 138553901154406))) (node (node (lf 24740957921293) (lf 12483657884) (lf 9224444023324234498218) (lf 14227767303)) (node (lf 1261056276323049480) (lf 1053962173398220994) (lf 7986798679) (lf 139649252048936)) (node (lf 11476983971) (lf 53332287348761) (lf 3514795) (lf 14362001475)) (node (lf 16040452267) (lf 7181475939) (lf 3162443) (lf 16040452267))) (node (node (lf 10805715081) (lf 140200551866527) (lf 1957999) (lf 92369177608216)) (node (lf 51129505521677) (lf 1958095) (lf 8255135803) (lf 524340)) (node (lf 56628540153895) (lf 1810525) (lf 3490067) (lf 15033172047)) (node (lf 3959873587) (lf 130307766132933) (lf 3318163) (lf 3959873587))) (node (node (lf 14295441555) (lf 55531042086981) (lf 974899) (lf 139648178307096)) (node (lf 12819112095) (lf 14698602707) (lf 2089087) (lf 12214460470)) (node (lf 1333122667527872520) (lf 139103322218709) (lf 3408169) (lf 123159664394326)) (node (lf 11437512784544503578646) (lf 1044962122311188646) (lf 3359091) (lf 11437512784544503578646))))) (node (node (node (node (lf 1204359) (lf 105015642841239) (lf 66527500755045) (lf 3408249)) (node (lf 1237015) (lf 14295867589) (lf 811059) (lf 10469507100)) (node (lf 12819095703) (lf 48933972369477) (lf 140204511576254) (lf 125356540198966)) (node (lf 1400875) (lf 139103053717709) (lf 3440941) (lf 139652339056726))) (node (node (lf 1630343) (lf 11584834533905444192282) (lf 136904835899561) (lf 11543085063)) (node (lf 118208171548823) (lf 1044949476048404616) (lf 16712114389) (lf 11274838056)) (node (lf 123705863954585) (lf 103367511432038389123694614) (lf 3162371) (lf 1695808)) (node (lf 11611234445) (lf 1843297) (lf 3440961) (lf 11611234445))) (node (node (lf 112711552966797) (lf 35738356244535) (lf 7315693645) (lf 15033491552)) (node (lf 1269787) (lf 14027432133) (lf 136905641238713) (lf 13892943916)) (node (lf 15369347235) (lf 12691900407449987498068) (lf 3227913) (lf 15435874371)) (node (lf 35737416605737) (lf 15369789603) (lf 3391829) (lf 35737416605737))) (node (node (lf 7674638256168252833928) (lf 4362592289) (lf 140203773485287) (lf 10201071640)) (node (lf 1319069) (lf 15101206673) (lf 16980598971) (lf 14227767348)) (node (lf 127004935774371) (lf 53332555767837) (lf 3424537) (lf 16912449615)) (node (lf 837769598262853778) (lf 108203214782563847118798918) (lf 3457381) (lf 837769598262853778)))) (node (node (node (lf 1597603) (lf 828762948696850582) (lf 66527500754985) (lf 3187075)) (node (lf 30238650343447) (lf 1630279) (lf 2007267) (lf 117658213859356)) (node (lf 18144022470681) (lf 1531274456545771588) (lf 1040505) (lf 139650191573046)) (node (lf 58827831894059) (lf 1826911) (lf 3424565) (lf 138553498501216))) (node (node (lf 9739988966106397196292) (lf 12819325099) (lf 1925227) (lf 12214255623)) (node (lf 7895918115861830975622) (lf 12175328519692063703106) (lf 8523817079) (lf 116559507521576)) (node (lf 123705863905425) (lf 118211594469526) (lf 3252619) (lf 15301640256)) (node (lf 3288719403) (lf 123709958095056) (lf 3178821) (lf 3288719403))) (node (node (lf 927837191354318982) (lf 35738356211743) (lf 139104127639725) (lf 16643981319)) (node (lf 50031738724379) (lf 8707854109071898083468) (lf 136905574121656) (lf 125355869110316)) (node (lf 15302230178) (lf 6241869851) (lf 3195149) (lf 16912449603)) (node (lf 4362477609) (lf 1876069) (lf 3359063) (lf 4362477609))) (node (node (lf 1237139) (lf 680003) (lf 909421) (lf 116558433779736)) (node (lf 4228128799) (lf 5704933395) (lf 2072701) (lf 15435874356)) (node (lf 127005875298467) (lf 105181121531399715726917660) (lf 3490077) (lf 117661971955796)) (node (lf 20669964338) (lf 108203214782563847118569510) (lf 3408231) (lf 20669964338)))) (node (node (node (lf 4630618117) (lf 136901614297257) (lf 8121032745) (lf 3441021)) (node (lf 47830836371475) (lf 8486466157489704943750) (lf 2056403) (lf 136349911810076)) (node (lf 53328528777241) (lf 14832804037) (lf 8389599297) (lf 125356808634426)) (node (lf 129204361732267) (lf 123710025195679) (lf 3359031) (lf 138553766936676))) (node (node (lf 11342585993) (lf 16980074669) (lf 15906726059) (lf 1105984)) (node (lf 1261025489527685128) (lf 1794243) (lf 8523800679) (lf 126455112319016)) (node (lf 1400995) (lf 66526426882133) (lf 3416479) (lf 17046683712)) (node (lf 12819243183) (lf 123709823778976) (lf 3211591) (lf 12819243183))) (node (node (lf 5435957261) (lf 96114251522628260181950494) (lf 1135037413930598572) (lf 17046683655)) (node (lf 837756402579759250) (lf 1712335) (lf 8389615675) (lf 139649520484396)) (node (lf 56627600613411) (lf 14967070875) (lf 3260687) (lf 14227767375)) (node (lf 3959857203) (lf 1603338648727339076) (lf 3359067) (lf 3959857203))) (node (node (lf 10403111059) (lf 1728707) (lf 1007735) (lf 126454038577176)) (node (lf 6375596055) (lf 14430150867) (lf 16980549853) (lf 102266795671606)) (node (lf 1384489) (lf 139103053766869) (lf 3211559) (lf 136353669906516)) (node (lf 34638307581975) (lf 131407143526567) (lf 3457393) (lf 34638307581975)))) (node (node (node (lf 581639) (lf 136351858475176) (lf 16712016103) (lf 10201653272)) (node (lf 84023517546408279781031942) (lf 15637979273) (lf 1728691) (lf 11274715176)) (node (lf 53330676293657) (lf 103367511432038939215151174) (lf 991329) (lf 139650460008506)) (node (lf 1351139265060642858) (lf 140202699612375) (lf 3277119) (lf 139653412798566))) (node (node (lf 24740957888517) (lf 16912957612) (lf 1941613) (lf 14228185172)) (node (lf 101715094462601) (lf 1679437) (lf 7986798647) (lf 11543150636)) (node (lf 15235080355) (lf 66526426882073) (lf 3547567) (lf 14362894422)) (node (lf 12819226791) (lf 6778806307) (lf 3195211) (lf 12819226791))) (node (node (lf 14026940553) (lf 140200551833775) (lf 7449960551) (lf 94568200896536)) (node (lf 1279072873855819802) (lf 1712209) (lf 114248139091603012690067514) (lf 548916)) (node (lf 56628540137507) (lf 53332555817045) (lf 3227927) (lf 15301640271)) (node (lf 12550856883) (lf 15906709733) (lf 3514795) (lf 12550856883))) (node (node (lf 14295474323) (lf 46734412128261) (lf 1007715) (lf 92369446043676)) (node (lf 14966595743) (lf 14430134419) (lf 140204578693311) (lf 13893025846)) (node (lf 101716168335497) (lf 123709890928797) (lf 3457321) (lf 125358687682646)) (node (lf 11437512780695877238806) (lf 1071984270166769830) (lf 3391859) (lf 11437512780695877238806))))) (node (node (node (node (lf 1335431) (lf 105015642742935) (lf 57731273498665) (lf 3449251)) (node (lf 17044108140563) (lf 15369609413) (lf 679987) (lf 13087506460)) (node (lf 14966579351) (lf 51133264076869) (lf 1148555359906676926) (lf 126456051843126)) (node (lf 32438747504683) (lf 139103053717661) (lf 3457325) (lf 125359358771296))) (node (node (lf 1122313) (lf 11585104751532957909034) (lf 15638241449) (lf 11543830572)) (node (lf 118209782161559) (lf 127556637982856) (lf 16980549861) (lf 13087604776)) (node (lf 88521223381137) (lf 122609976631495) (lf 3187075) (lf 14227767360)) (node (lf 1450157) (lf 53332690051105) (lf 3473729) (lf 1450157))) (node (node (lf 9961593105864873607174) (lf 35738356244527) (lf 7315693613) (lf 15301927012)) (node (lf 32437673631771) (lf 15906513101) (lf 16712106216) (lf 116559775957036)) (node (lf 15369347241) (lf 12691900407449987498008) (lf 3293449) (lf 15436636262)) (node (lf 26941055115281) (lf 15772475619) (lf 3424597) (lf 26941055115281))) (node (node (lf 1204243) (lf 1441187619047604256) (lf 140203773485231) (lf 10201096216)) (node (lf 1810589) (lf 1728595) (lf 17114816747) (lf 14362001460)) (node (lf 100617059377319) (lf 68725718556749) (lf 3490073) (lf 16913129596)) (node (lf 20669964338) (lf 108203214782563847118798886) (lf 3506533) (lf 20669964338)))) (node (node (node (lf 106663500726406) (lf 855785096552431766) (lf 8121032805) (lf 3219847)) (node (lf 47830836387863) (lf 12027664488512300269574) (lf 2007251) (lf 123155772080156)) (node (lf 35736342749213) (lf 1531274456747122756) (lf 1040481) (lf 12482773050)) (node (lf 58827831861283) (lf 105785658228184424664121374) (lf 3473717) (lf 139653010145376))) (node (node (lf 9740061023700435124228) (lf 12819325083) (lf 7181459499) (lf 12214919222)) (node (lf 1253401) (lf 1679555) (lf 8121147495) (lf 117659019165736)) (node (lf 725166411895472272) (lf 122060220711062) (lf 3285391) (lf 15435874368)) (node (lf 4228259887) (lf 123709958095008) (lf 3195205) (lf 4228259887))) (node (node (lf 1187857) (lf 34638576148527) (lf 139104127590605) (lf 16644104312)) (node (lf 50029859659795) (lf 647239) (lf 16712007864) (lf 126455380754476)) (node (lf 15302230184) (lf 104576584825608357357961242) (lf 3162383) (lf 16913031292)) (node (lf 4362477585) (lf 59930162520133) (lf 3539287) (lf 4362477585))) (node (node (lf 1269907) (lf 811075) (lf 7449976881) (lf 117657945423896)) (node (lf 2080595991) (lf 6107619411) (lf 1711436586065690716) (lf 16643981364)) (node (lf 127005875364007) (lf 123709890978005) (lf 3408159) (lf 123159530176596)) (node (lf 20669964338) (lf 131407277777095) (lf 3457383) (lf 20669964338)))) (node (node (node (lf 73735) (lf 136901614297241) (lf 136904835916005) (lf 3473789)) (node (lf 47832446984211) (lf 14027382981) (lf 2056371) (lf 138548935098396)) (node (lf 35736342732817) (lf 1098999269653364932) (lf 1024097) (lf 126456320278586)) (node (lf 837765199746654370) (lf 140202833862871) (lf 3408183) (lf 139653278580836))) (node (node (lf 11342651529) (lf 16980074653) (lf 16040943843) (lf 1597575)) (node (lf 1261056276323049494) (lf 1925315) (lf 8523800663) (lf 136350717116456)) (node (lf 1466531) (lf 48934106603545) (lf 3449251) (lf 14227767363)) (node (lf 11745452199) (lf 1859683) (lf 3227975) (lf 11745452199))) (node (node (lf 2214731785) (lf 140200551866551) (lf 1067481769849749676) (lf 17046757502)) (node (lf 981871590655615122) (lf 1695943) (lf 8523833403) (lf 12214255668)) (node (lf 30239724216359) (lf 14698569883) (lf 3326223) (lf 14228774996)) (node (lf 3557187619) (lf 1603340847951945796) (lf 3277149) (lf 3557187619))) (node (node (lf 14161240211) (lf 1859779) (lf 974947) (lf 136349643374616)) (node (lf 6375858207) (lf 14698586323) (lf 16980484317) (lf 12214337590)) (node (lf 1333122667527872550) (lf 139103053766813) (lf 3309863) (lf 138552693194836)) (node (lf 65424633159703) (lf 1071984270166999238) (lf 3482023) (lf 65424633159703)))) (node (node (node (lf 1122439) (lf 136351858475160) (lf 136904835915945) (lf 10470088732)) (node (lf 100615582834835) (lf 15638077577) (lf 1126034062429536434) (lf 100066832859176)) (node (lf 87046200935750735069642768) (lf 103366625961301253300994070) (lf 991297) (lf 548928)) (node (lf 1351139265060642828) (lf 140202699579551) (lf 3350935) (lf 138555109113976))) (node (node (lf 9887797112474236461060) (lf 16912957596) (lf 7315742821) (lf 14362001415)) (node (lf 10805780617) (lf 6241755205) (lf 7986667575) (lf 100067101294636)) (node (lf 12013887651) (lf 53332287332377) (lf 3383707) (lf 15033172035)) (node (lf 16040452263) (lf 6913024035) (lf 3244363) (lf 16040452263))) (node (node (lf 11879587985) (lf 140200551833759) (lf 7449960495) (lf 10200973336)) (node (lf 1279072873654468620) (lf 15101206733) (lf 17114833147) (lf 1597492)) (node (lf 56628540203047) (lf 68725718605909) (lf 3277079) (lf 15435874383)) (node (lf 12282388643) (lf 16443547845) (lf 3375461) (lf 12282388643))) (node (node (lf 14295474329) (lf 55531042021381) (lf 1007699) (lf 10469408796)) (node (lf 10671579287) (lf 14698569875) (lf 140203773386943) (lf 116560447045686)) (node (lf 128105521160359) (lf 139103322218701) (lf 3522857) (lf 126458199326806)) (node (lf 105015777091751) (lf 1071983720075411622) (lf 3539315) (lf 105015777091751))))) (node (node (node (node (lf 1335443) (lf 855785096552530086) (lf 8121032807) (lf 3473785)) (node (lf 30238247673875) (lf 15369674949) (lf 13651140118577370775602) (lf 13892812828)) (node (lf 14966841503) (lf 1531274456747122770) (lf 1040509) (lf 136351656640566)) (node (lf 58827831877675) (lf 139103053652125) (lf 3375413) (lf 126458870415456))) (node (node (lf 22541666164741) (lf 11585104751532957909018) (lf 16712016041) (lf 425991)) (node (lf 118209782145171) (lf 127557309087880) (lf 16980549845) (lf 11274936360)) (node (lf 123705863938201) (lf 122060220809414) (lf 3195139) (lf 14362001472)) (node (lf 1417357) (lf 123710025212113) (lf 3522881) (lf 1417357))) (node (node (lf 1433745) (lf 35738356244511) (lf 59930162339885) (lf 15435874311)) (node (lf 32437539397651) (lf 14832738501) (lf 136905574121656) (lf 117659287601196)) (node (lf 11544101026) (lf 1794139) (lf 3326217) (lf 16643981379)) (node (lf 3288703017) (lf 15504007331) (lf 3490133) (lf 3288703017))) (node (node (lf 1812127763) (lf 565315) (lf 140203773452463) (lf 13087473688)) (node (lf 1302559) (lf 5839167571) (lf 17114816731) (lf 15033172020)) (node (lf 127005338443943) (lf 51132995575837) (lf 3522841) (lf 17046683727)) (node (lf 20669964338) (lf 108202919607636519910162470) (lf 3539301) (lf 20669964338)))) (node (node (node (lf 872488965) (lf 855784546461073558) (lf 7047258153) (lf 3277179)) (node (lf 47832447000599) (lf 12027736546106338197510) (lf 2007219) (lf 125354795368476)) (node (lf 35736342749209) (lf 14832804051) (lf 1040449) (lf 12482895930)) (node (lf 10994736874783114616866) (lf 123710025195735) (lf 3506485) (lf 126459138850916))) (node (node (lf 92919001391241) (lf 9224227823600260169882) (lf 16040960235) (lf 12482723847)) (node (lf 18143619768329) (lf 1794253) (lf 8121147479) (lf 123156577386536)) (node (lf 2886000675) (lf 999917328870719638) (lf 3326211) (lf 16643981376)) (node (lf 3154468903) (lf 1013431976714698912) (lf 3227973) (lf 3154468903))) (node (node (lf 1140957193) (lf 34638576148511) (lf 139104127590573) (lf 16912449543)) (node (lf 50031738740763) (lf 778319) (lf 136905574121656) (lf 136350985551916)) (node (lf 1368103) (lf 14967087323) (lf 3211535) (lf 17046683715)) (node (lf 97318390276241) (lf 13134568226422340206660) (lf 3211609) (lf 97318390276241))) (node (node (lf 1466515) (lf 1614019) (lf 892977) (lf 123155503644696)) (node (lf 4228112411) (lf 5839151123) (lf 16980599021) (lf 16912449588)) (node (lf 6715398561535624495238) (lf 139103322218715) (lf 3178785) (lf 125358553464916)) (node (lf 2523189) (lf 128108608413863) (lf 3539303) (lf 2523189)))) (node (node (node (lf 188423) (lf 136901614182553) (lf 15638257893) (lf 3383707)) (node (lf 47832447049751) (lf 15638077639) (lf 1859795) (lf 139648446742556)) (node (lf 53330676293661) (lf 1761367) (lf 1024065) (lf 136351925076026)) (node (lf 1053937981860438178) (lf 123710025162911) (lf 3473719) (lf 136354877866086))) (node (node (lf 756688309946753158) (lf 16979959965) (lf 16040943787) (lf 1695879)) (node (lf 1261056275853262856) (lf 1925339) (lf 8523800631) (lf 138549740404776)) (node (lf 1859747) (lf 66526963769431) (lf 3482023) (lf 14228676692)) (node (lf 12819226795) (lf 6913040483) (lf 3342663) (lf 12819226795))) (node (node (lf 3288473609) (lf 140200551866543) (lf 1135037413527748780) (lf 85772107743256)) (node (lf 1286173) (lf 1827023) (lf 8255266875) (lf 12482723892)) (node (lf 56628003282983) (lf 9224371956933029675162) (lf 3358995) (lf 14362001487)) (node (lf 3557187603) (lf 15369789637) (lf 3211615) (lf 3557187603))) (node (node (lf 10537345171) (lf 1613893) (lf 974931) (lf 138548666662936)) (node (lf 86441664369572614550798358) (lf 14295916691) (lf 1139548161054703836) (lf 13087719478)) (node (lf 1333122667058085896) (lf 123709890928845) (lf 3375401) (lf 139652204838996)) (node (lf 11437512784544503578662) (lf 1071984270166999206) (lf 3539313) (lf 11437512784544503578662)))) (node (node (node (lf 1237127) (lf 136351858360472) (lf 15638257833) (lf 11274616839)) (node (lf 118207768879251) (lf 127557309087940) (lf 16980582645) (lf 102265856147496)) (node (lf 87046201075363972919820304) (lf 103367511432038939215151126) (lf 8120967233) (lf 1597504)) (node (lf 11879686315) (lf 8265145767599913156766) (lf 3375425) (lf 139654620758136))) (node (node (lf 9887797121270329483268) (lf 16912842908) (lf 59930565189677) (lf 14362402902)) (node (lf 12416458905) (lf 7315497029) (lf 2039929) (lf 11543248940)) (node (lf 11611218083) (lf 66526426865689) (lf 3178761) (lf 15033983072)) (node (lf 16040583343) (lf 15504023779) (lf 3260747) (lf 16040583343))) (node (node (lf 14027071633) (lf 860289795624386718) (lf 8523735143) (lf 100065759117336)) (node (lf 1279072873855819788) (lf 14027432081) (lf 16980599019) (lf 647220)) (node (lf 88859811120685952352403462) (lf 51133398294557) (lf 3375385) (lf 16643981391)) (node (lf 12282388627) (lf 9003074085041039229124) (lf 3391845) (lf 12282388627))) (node (node (lf 10470228114) (lf 11953868503918561476612) (lf 1007667) (lf 100066027552796)) (node (lf 12819095707) (lf 8043744303020015894674) (lf 140204511707358) (lf 117659958689846)) (node (lf 15637881001) (lf 123709890863261) (lf 3195179) (lf 136353804124246)) (node (lf 105015777091735) (lf 1908841) (lf 3252619) (lf 105015777091735))))))
set_option maxRecDepth 524288 in
private def p2486805 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fd625087f4806f007401b40ab803e02aa054c01f015105c6010817088d30b64234416f804205ba17fc27305fd0e8616b83a0873f0b5c1cf429384e20a4a0dcc1b911111f7e00e87de91970b8c02548c9876e0f92463c3950759231614883f491870b9c047831e8aa7154c02245278a4e00022ccc2270b0e06ce30b859880bb01740d948c187a2120c0f545f98c2e17e245fc7bb0e1921364268306917b0294196456f808a1534305856e9177118c28042d385ae0b4c1d845918b5216443dd48b985220cb22f8c5250b55154e2f88552907b12ac41e48b783a221b245ac4af09621bfa459c291064d22c60ac88af83d615ec0ba48ad8af607aa455c09f065122a63dc86f49077082410380a11075229e26088a58c061626308858891470b9c1834879895621e2450c0350181227e1738333060d22762d485910f711fde19987f691372254304489984b609740254897814a030244ac5a90b2207ba1c4c2b10711224e173832089db14d4276489182ce119c1fb44ed89da07b2447c47903cd223623c84770fb9222e12a8502911310dc0cb485f8916217a291c60b0a4600022d7c5ff0b5d221e14583208a8717fc2a1487f878e12723efc059017a00da2e0c79b09761c2a155c5c1055502ce0f487df0165203e20781789013128443f4615876e1014435857907a118160e881fa8b870dcc1ab4567841608240dd880e89db11fc24184ed0ace0f422c4c5890b8607ac24283068af720242bd45c589da171418345e3811e12f40fc45678c2a178a2b1c6050ac514ee29d85668a9f153c022488590160f420f2c1e50fbe02e2440c2170f950b0e249848907660b0c18a487d88361312303c6070af514de29b857a8fef12bc17384c10fee0c1a43bc0a7041520f6258870a8b7b16f415545798bbe15e23eec7dd060d1ec6052832a874b0e9405a404189de137424484e30e361bc443b879f11021e540e981e90b1a14dc2f180410d2e08dc36984c507fe106c3cd8533876e11141e842c98a421e3208bc3d309020c22020c4dd09be138c38d87510ed220f437888770f3e1ccc440879501ae14843c687b104721ccc0e981e90a421e3424484c507fe035c2c685370bc6162429985a10e660b7420d8427022e1e6c35c83b703960f4c41282770e160b2c43e80410591220e29087329103137443b879f091221fe21084c490fb122443dc2150991045e084811707661e3243cc4ad0f3521de26e88758a3a1cca439c7dd061116fe0b082068a5b0aac29685be8f8f055412681f68acb176c2b2458b8416081c0418241016a09943e385628a6b162c2c685350a6e184c2f184ed08f60f423edc1230fb521c6052820a90df0efc148841707f1215e20d885690db12ec0ac81f690d710140ac81748b97127411782f501fa03522cdc6170b95094e02282530aa617c42cd486981460ca2433c2e3075d21961c782f9064d218e17a831490c30f041ef485f82d20fe242ec2e30761216e28e86828b7311f418345258a4a16e41554859883e0a4a07fc0ff01a5215e1488821092e0fe242ac2e7063d214e0f484850611214623d847f1029171630986050b89213e28e86a08b770a1c1ef456b8b760aaa29cc5390ad5095e12b8259009521360e987dc9097142c39948498a361ca2423c3950a05211628c879c908709541044841842e20e241fc2dd076520f626f84e1057120ee0b2804a9073109c26645c78b8e14e42c781ee8fbb1f740f64837893e132241ac3d31067178c29b858d03dd20c63fd81ee905f10ec1ac84f685930eac1d980fb02590b1e16482c709ed20b625184c48f7b07443de482b893e1312414c4dd09ed209e28b879c8c0f14dc303482584860992411c4e9045d2086148832a903f1f3c18444cf8942133a30ac5f50c29206e396881b0e5520760b081dd0415206e1db840307a5202e40585e29033003440bc26f04e20a9240ac1eb10271f141e94811893e133a0d9c1b3101f03e4025480d83a61ef2405c1ed101314dc2c645858bea16122efc6110bbd0a2615382a505860a22403c2e70611201628e86ec90070e54194480186d213b23ffc4dd0f551ff614883f88fd71fac13247fb8f4a16822bfc60d0afd1fe618487f78f66180a39bc7370019178630285e08feb105426247f38f9215da1e4c3c909391fc608080d48fdf0114155854f0c1a16ea2afc2f3065514f618f85cb0a7a157c05a47ed877e10641fb47eb8f7a16823f4c0ff06ad1f9e16d84708fcb07a43f1c53b0b211f8617983268fbf162430885608fbb1f3c2c747db8256012a3e9c1d10fa517e62fc84868fb30114016854d0c1614fa2aac4bb07ca120c0fd45318b6e011429885548faf1644260853b0c111f4e25d87d28fab09dc18447d382b207dc2c9c5930a7a161c0f347d183a613b40f487a90c251f3e29c85c68f9b08543e5c4a3099117a630b85e88f93185c2c947c78c0a168a295c001008a149c306854e8a53000429585288f8b16343e1c5f50bc51f0626087bf8c061ef6299858903cd1eee0e981e68f7307440f447b784ca169e29d85a68f6b095411c47b38c22170a3d8c36f06fa0ae23d7c3b707a11e9e3d384c08f5b000415585290bfe16f23d5c37909ed0e2615b83888f5314d42c547a78c0614cc2ef83d08f4b18442c444618252048402542b5856a00320aec15d08c20f923d1c2870629) (ReplayFast.packedGroup 6 0x129c3d54945872a0c9a4a1c0ef0a3a1c5a4a0c3bf11ff12941ef48c5877e21bc47f88c48b7712a42dd493f896224f60e887c09277109c26240b7866a02da2ebc08f0b250e362eb838c8a5705540a8852a816f023c05b47e58fca17ba054c395064e0cb424982fb0152040c28144cf8846133a077c70d01de145c38c47af88021eba49cc40f02e924de1798634926b11043d74933881e24aa498c08302120302497c3f709161312496c32b064e041403580a88a9301142a4803c9257072c0ba492985ce0c6a46ac43d11a9249e1798314924b020c1964923841624860ef81dd04e1247e2c785650169247621d883a9027204c3dc40ef81de1c44290870c8e27109c41540b7816e1ef42b0470f83de18ec0fd469f837e11a2077c82b0842109c07781a9029918be2fc858681df127c38680ef09ee094e287804081df127c404871306b20e0434084c90e1a1b5c0f7858d0a6e03bc3308217042a1a7c37984c508361c540e5886a81df1b5c0f787a90b46163429b858f0a721c34317870f015a044406d84c507fe05fc34f821903e221f438a81cb02f205d4132850f0052055c07782529237108c26248b183a222c248cc4dd0939245e2d18264922b050c15a4913877e0fe2488c0c1024a02020dec1bb037a1402487c395099212341934197836a065a486c1e5002221ca0cbc139032d242e48584270d6d242e485890d08361e622f2c5e509061204439490d87fe243413c827d076e1d8c32786ef0e6204440e581ef0b1e16343d485650a721f3c29b87c30b46203c0ba88d307a209940148157088a00fc182835f016a03c447a403f81b6037c077803f0a96153a486c3b7106a1bba298c3e507c6055c298828c921710843c948cb875a0ecc1cc88ca92130ddc41f490786da0e441d648d1804e02e221fc43f11a10bb617682ef0f5924160ee81df04dd240e04680890a55240622c83e291ff06f40b748fd814e0bec4104807866a201a451c3351145042e062810b01b523b624683de8f8f07643e3408b83b2022c47648fb8b7a0eec29448f98afe153a08bc27d022d23de1dd83d091eb16a446d87ee91e70be424e445b88b60f8a478c15102e923be23e84d709b20af415548ed849e07e2354c8d30d52110c2b547558eca002c004860a8c1f1d5430748eb89621b52474c1c703961afa473c029023202e2472c349060e238e15e88dc88bb149c294854f08ba16f2470c27304ea127246fc02702f10af618382bd0611237629685d506d50d3617480cb06be0d241a648db84d6099c18448d9846e1aea46bc10f01e602d21a4c2e906920c1a08fc56f023d1aa646983d504f215aa2d6c6a90b59235622185bc8b5b002c00485ac91a710f4468c3b907a1233e04180b486b70ba41ad8306919b021405a48c3850a105c1ef4853876a0f422f2c3d30bce17943f187cf10a514960ce819b007a061c292854890b3053c041820e8e3f1c8c38f45a9802e005405b41d58b52075414681eb07c6155e2ab858c90770edc20283d08e6f113422486e08be7077c0ee85f28dc31b8439b4823885e11a2406c2070416040c3d1c06b01551bee08d81110d1917ee37d800b001217ea3a8c27707a51d3640685a08e930b6c1d74745883613323a0c52f0b5209a21d2c08f05ce0cf42c3858f0b3615943e7860d074a0c1a39fc41b07ed1cee2528790838b071401c819c8e6f002c00485f28e3f002c00485f48def0cb4194802305f20bec00582728b3b0024005859c8dbb125c19345798af205e22e9c00b0012174a307c00b0c1d1b062f1860d04820e2c28146a5801600242fe4685893e1bba333c43b07a1190e25b81f687eb118c1fa463f88c60f1421c459383a2164c30b463b8f4a165231bc1db04aa208a31ac4a90f4507560ea81d70a5118761dc85f88c2f07440fc461183a207da307c0090bd9183625e88c2801b190c006460b8ca2182a2ffc61b0bfd17f632685fc8bf718b42fd45f58c6617d22f9c6290be517b631d87368bb718fc2f645d98c92176a2e9c61d0bb1170e32285d28b6b19542da45ad8c4216b22cec6250b390b5627085c285730b5442c42938c6e0ae2138c02304e10a3e16a829284d30b34134428d859a0a32134c269051d0a36134828c857318d415c400b80160ae2004c0090571003639f800c8c171d3400645ff8cce00322fec749001917ee37b800c8beb1c7c00645f38dba00322f6c73b0019176e3a2800c8bb31a1400645d38e8200322dac751001916b6352800c8b3b1b0400642b385660032138c271001909ce139800c855b0ab4006426f84de003213ac275001900062ce80008b0316742c045478b3a151a2a2c5d90a89156e2ff855a8b5317fc2da456b8c1a15aa293c60d0a4d15f630685ac8a9718342a540458c1601122b8c60b0ae115b62d4857c8aa318442a8454d8bb615322acc5f50be5155e2fa85ec869b185c1a640698c2e01a226dc60f09b5121e2fe84868aa317ec243434d8ba60d3207bc56d01ed01a62ab80688a9b156403440458a9a0112297c551008900062978000902f084441d4289902e0a223ecc0150fb1230e19a88c285870ddc161415d897605722e1c2f50b85222620187ae90b309c442c415f8032057a140c26705010e36167838c84ff099c13f402d802a00b2015c01500550a3e00d828e851b006c146409b802e026a04cc0170131)) (q (ReplayFast.packedGroup 6 0x423b87dd06b222643b2899d119b11e4414843b0a421e1c4d087848ecb0e5446383ab02120a5c3b2489988ea27541e8843b1052273a1a1c0270052005423c87750ea61dbc3b884dd1342079c21d84450b1e163427b86c50a7214dc3e18359046e08cc49c89490d1216dc0ab85af021614ba089c93b0686044c350488f89761a72089c34310fa2024089866788f21cac3968441134117c63c784bb0e05044e262887d10120d0c29182f307fe0c0425f847508f21cb4390871d0e561cc44d0888f088610f422289471382163c2c686bf0e520d641c282330a721f0c34185b707a6044c06f80db0026032c2f889488b9f27444e945238e4e12e439643438a2e24ec2908301097e11e426283ff0cce193c3a587630d6e072c404879303ce26bc2c7858d0052009c2b285370f8625240ba86c30b5615f43cc85cf0972054c0ab83430a46011408788cc8ccf13141ff80ad0432000423c84dd111e163c2c687a90a7214dc3e185a31012199c17986c313b21abc45587870f0a25f44d0843b0886226413288df0eb219044d7817502ae27040148359070a276e01f868c93b30e5442381ff0651199e404888f0b1a1f0c00084dd098a0ffc23a86c313aa199c3bc49d78d6612e435647798f0e12e43bc49d58ef612e43c749d1897627424e9c705097a1df2333c6670f55273e4e7878093a312e437f49cf89721e6244cc4f70f560e1437d4001936a226435c89b500021b4c23c81e70b1a1f0c42b89cd90121e52000c9b500022266109870b0976205e43e879a800326d4399800100821f6e28b87a0800326d400082d9932e1e8216bc2d705b1078e16b81e280130b5c00446f785ae1bda005c2d70015017616b805c8e9f0b5c44c425785ae095a2b3c2d7102d118616b8566857f0b5c3ed404b85ae012a155c2d708c100064da87330d721d9c3a78653097e11d423c887d0f3608cc11b85b70d2e04440f4858f0b1a14e429b87c3098a0ffc290878d10121e544d083d308760afc27b87ab06b20df41b7877701b6263413e80c7019610ac155800102a61ef24e5c6f509761cb24e4c6f5097a1c9a4e3c709097a1e0242fc41f0522217a4e2c169083e23f414889c507f126ae4d586ce938b0f1c2fe406184661b3202dc05b00c206024e1c41d0989270617984a3137f11d423c831504ee20524dec9b90e5526ee0a7858d0a6e05da4dcc47508f2103c2208884936b26d428784b5096e12cc39686f504021c9a4bac73112ea1a0a4dbc361111926d625589ad8a1e1cba0b5c77f0f2e05ac4d6485788ea111413ac40f07a105ae47e816b0bf9080620d88fd04ea1314266848d0402208213ac2910836215c1fc801f04e926ce24f887c9363038c03f49af88f222b40bc49ad8f2e1dfc4378790929311d44a448cf867e13023b4c21309951d96467832c8e4708d42db416f827205ba16bc7230a1e1da416b84dd0a2e1d924d5c2330b6d082e04e820a935300ac2a1852e934f070c435425183b209422b7c56f0b1926960e1819a934720ec3e287ba9343202c41d499f83a225ba4cec5210f15266e207827d0c85266620d82a8932f145c2838732932b177c41d432185ce023c1904993842a21c23f9c86b0fe622da4c8c29707ee0a3a4a6c2a90542106c147493583961a6a455c1cb0d5d1f463e8840f08121e3a3e8c6b108021aca321c44107a9094612886428adf1f0c44444d389a61f422aec2fb1155026e2a9855d013504762b7811c925704441324903846216da3f2c7e507d123b61b182e706621f72472c49711d9115e02084a706e613da1c4c0470711114e46d88e48563114c158845691cb0b3c472445d85a21172295c0190a55232e00b890285a70b4c465434d89b20d3248cc40912692316133894c85db09ac176456792da159a461c41711891d8624f89188e2f0efc46146c3894621f231fc4e50c7d0fd61e283f48b3b1b0c2ce46a58ec21a9215cc02305710a3e011828e8b6f03bc38b428d85d20bac000828c88b704e40b8428d8b6e0aac146845a8f7b1024495470f83a21c3a2cac7bd0b2900de143829f054a016c01b498f8486164a4c6c769001600242da438988d20b8c1d883ab02520e224c5c77305e61dfa4c4c209014e17f24c3c169083126160b085fc9307082c4c0c1dd03be17f24bfc13f0bf9244e21283de90c3109443044198832244a343c4190d0d09d61e3827492fb11143d7497b878e058c1fb432f85f6029c19749798416040c10349778a2a145c3944975846e1afa4b9c5df0f5d25c60e9896f888a202c3d7496d803e008410545bf83ba16fa4b5c2350cf903f603980fc92d31ebc3c249678e4e0724363496583ba077c305462f8f76074c317496388821eba4b0c3350e4d0ce64b089630eda0ce43b54963867a0cd43bc49618cd619bc198866c81fb03f4055418b8b7a062c297495f8722139c281495d800e05224adc41d099921de0ef88768d0f0efc0a0827107f1174e34385d292b31d84224844d0d490fee20f829107f523ce27388f283c7002c0f1495785fa01b41ab42d9801201fa0f1c0090526078c47042d785b20b5c27f495589020f3a3d3c47909061e9a47dc3b911f5117e22f83e492a71104276495192861c324a7c89b0981181e30384c0929b148c2d5827e9297084405080c092930f4c1e882bf04fd251e2538379106b0c5413b88348f57) (ReplayFast.packedGroup 6 0xc24151864d0e9e09dc20f803305c60aa2151c47700021dfc1fd86550ee60cd423c81e90b1e1f3c18482770b0e166c326893309ba03640b485030a02257c1c5839908c6119c352804b05c2107c01982a30516276c18e4655800224cc06c88fd0ca9263623183c507f923f6326874f04b613741bc84a70f56107c01982e305a60eac154812907220b1c446c7b510bf112c352465589ba1eac21d84a70c9a11d423c85030a02257c1cc846308ce1a944ac804b058a0b1c3c881e70b1a1f0c1e883ff00660aa21fdc9b5008226d4000879f095e1e0c06c8169126611dc23c83fb136a00043cf84af0f0619544998379094e273c49383c711fa09ba1fdc777067e07a4446858f06b21f3c184827710be13dc20f829107f60a7c432842f05ba26324f4c8790f3d20f641e879e93cf147c39643878a421cba1bac375070e1a924f2c07b0bf9278e4f184ad095e1df24f1c77f09721e5a4d8c3831361278612a81db041d0e761ce832893bf059402549db8106276a4eec2e10761276e4c0820e93b30a4405449bf86f2129c17989be898712941be84c28bb7002400585da939f0de4179849d120a249a4d8c009001600324adc00b028d1c8e1498009001609ba2ecc00900161762254c4a90706130e226882881b3036449984c30e46256a421c1db1085256e49584af0e4e0e54256872d09ba13fc231829110ca1c7c1be82dd075524ae28887308e47147406c458b872a0bcc1bc8329075a01ac4d841f586f224da0b5c06b00fd0366000872f104e000439786b51266130c26e80d90f2205ac3b981f5066a1dfc42382410b1516661be836f0d49162e23c81eb0f52168c2c685370396203c058826483eb000435a872f1266130c06c847909ba1e440b5877303d616343e184770b1e1f3c18383590a6e1594056821f08ea072c207885712720f44367814f087613dc11b848f0d26044405a858b03e905ae23a84790f56079c21d858d0f8609d206cc93309861374000872f0d6a02b423c83cb0b321dcc0f487a90b46036419a877f072a211c27f8241037e05ac25281cb08d224ac2248693070213da0b5c77f07c20a440b580a881b311e400085990ee607a43d485a30b1a16142c787cf0aca12943a3875f08ee22341ac882911ce0c2415e843b12b2113c0e5834712be1b3c120819d04ca004c06c86930a4a1c8a2ccc4dd08e611e43d5895912be0e4416a8241018608b40f385990b6d24ce4ad89331373147439449338a36256a0fac6b50e0e07d449949b789d226da4b2c9650e1126de0ed849c92b70004397888f8a421e22261c9b50e6626d400083898a3a1e7a19cc88f0d6500064dc89d9000212344ad83390946127c24484c3108e0e541c444c392ee130c21383390002127c4db81129373130c21383390b9e26de10984cc92b7007c011832a921f145c4e74389865213fc08181bf0712012a261c9d9136e145c19c800109421f44251849f091211d423c86b70f26273c08981cb03d6163429b87c3101e0f4c012827712b6130c290878b0686243a4adc2a50686267219cc33912b626e24ecc001093e27564da82d88673000424584a109460ce44dc841d137b0a441fc817b051126e63a28339015a080410c49b78002128424f89b686730ce420e84cd0672000424f8213138e145c4e4433986721d12328c52113790ce600084a1093e26dc4dc833913aa02b410c8001093e233400084c30a2e19424ccc2ab05a5194600084a30942127c23c86510f261e043ba840f03960cd42f289af115e09dc012814f133224bc16e82e308c61d3c4af875493ab000424f8729137b145c3c549b7937a1a8219cc001094602b41d18339093e14844db49b98002128424f89b50f421ae44dc87948003000426449bd937a1cc24dbc731136e1c924e9c01f13a5145628a873093a7008410649d1884e1ae24e0c76d07021a224a4c78d07021a5a4a3c519139d000649d800091331e1c25d87008ccf137427f4001815a000410c41138f3212ec38440278dfa12ec3b84001898a0ffc0898001097e11dc23a847308f2009c39287210e3a18c435081e90b0e163c2c681b30bd214e43e787c310121cac1e883d3083610ec13c85230e5a199c42b88d30e621afc26e882906b208dc11983070d0616dc19e810b0e520e54021884709fe0a2c01182410e9e11641138225009a0f9c06581af0fdd009e2628113000212fc23b8479004e1aac0f485870b1e1ea40d987cf0b462024358841b13ae148435783950086008c14b83ab07620d64084830b04f22264466c5170d6d22664eb83950c3e1a8c353847308f2137442384ff0482095412d874f0b6e11a40268381044a089c215867b04ca06ac06280cb0fdd1d9629086ae804f145c013434380460e5442382cb89fe0e243a74043872a0c9c196849303fe211a013c4c5083620241ff81cb135e13140e583ff0226000425f80ad08ea11e400a80250052009c1a181e90b1a1ea43e185a30eca0cf419a80b104ca090444c87930f321e04485878b10ae0f4c4d08695072a211c4af86d104ee10ec24984e5064e1d5414b804306fe0b2a44cc7a90b46072c13282410b1a1f0c29b858f0a7211e426e85031132211c46687870f0a1d641ac89a112fa24e422186c9036208dc4ed489988ea275444c833907a60e9c13b894c8ecb11e40f4858d0f86163c2b284c507fe))) (q (q (ReplayFast.packedGroup 6 0x22ea013c2970761004e01380d9000219d4009870709761e5c25e877f024a1e2447e83950c9a199c2318467057e16644634125804e0e1a062c1410bf9009e0098001004e0314420865f097619ca089c0090bfd03160098027018a10743fa887d0d86133424589bc818b107400080c5042e1332062c65f097a19b205dc0090016170a013c0130176272c01385170225009e00980bb0672036409289cb101217c423c81e70f52168c2c687c30b1e1f3c18b800108ee11d424f84dd10560ffc28483d10876072c41489af06b200442908899137e211c013824104ca0154183802b068a151c2e840bb80260314092818910de02ea0c4c18901770a4420d84cd098a1b0c246832b01760a220c4c131118504964e485cf083620ac28b89c6818b0864062410b89ba1402062c0010cc620dc263401381b2000408586750e5e12dc10180a500261f6a032c4950926082427d832880270594000867504060294108864d00ca00bc060801302561e22009c64d000219d410181650026019605282110356012c24d839c8027000433a82110406029442180130b6d00ce2398479044e089406380cb018a14a40c54013800219d410880a5006a03040928693009a04240b0864b0e8e1d7c23b847308f207b42c3858f036614e43e785fd0066019403c82410ee6089c11283630196031418580df0582004c0c58529031206343f74203904e080c3c4864d000219d44f1831101421de404e812b008e0b4c1c083790101080e10188448623278c0b487da84071934000867513c605a43ed80a10ef202743bf821108ee11e420f803500b60aa413b820303da1dcc2c78331103d080e26e84a70b82080c188887f0bf91f6e10889828ef305a410881ab0096126423382b88b8316fc2fe44b782161cbc000867501b212dc2e087790fb61e241a1c0a5072a0cb419482f309260d0a3edc8450ef3000433a864d09ba14843c48395108e096c328c74f057e21722e0c001021619d425b80a50e5e193406c85c10f3a14643c483950652124c17c884709fe096c3a78463057e277435245c1800219d4052864d09ba14843c48395108e199c194825b08c60be415f86a506fa231a25bc10b0e5e036425b882686ef0ddc35244b78d6a19443c889e30a421e2423c80010cea079c2c687c30b0e06cc26e864d08ea11cc0e5840f0a1226bc13b802507a210ec25b82a105520fb433385010722090412a825b0b6e0afc169822506fa060c2e044b78c9a0b74171874f096d194641385210f12278c00086750c9a137426184b704aa096c3a785b7057e1eec26e84c3096e090423984790b0e06cc11281830ca20dbc1c888668ca325642e0c63f0d4912de4af86dd0a01042e14f810a835725b43a7856682170364000810b0356170425b86628b830e5410a80a50992148e2468328896f131c1ca800108f213744158655106e211c32c86630086090414b83b1039604243f544b58ff609920d5c0010356148c3288215106e243a0d5c001035612d433141ab835612d610a8744835726cc263410b81b2000425b8779096a198c10a81ab021512d63bc84b50b82042c24787da82171f340528215132625b4104825b0e9e042c0b847db896a21ec2e044b58002195425a47798a461de44a380010ca2195610a88368ca319b425c86728b83000433b80010a3219ba25bc41b096d142623a8479102912de00084b70cc6085426644b7896e1942018c0310095131e00083ee896f000424f84c7042a12d6290866e81b3036425a879f096e1c1a25ac509096a170420d882b0fb5170628784b48a13170425984b70e0912d639984b70de90fbe28b8676853f084c41c40d981b20806100872e80ef01dc2fe42018a1e1e7a06cc20101b20a7c26484cd091e12342848733096612d439683ef0e4d142606c8201053e1334264848d091e1f6c25984b50a1217ee28b87988a130fd41f7c99307de1ec21fac5170f010a7e00086790cc6142433b4201906e036600082150cf2036425a82010cd906ae24784c88217001c018891081b319e42598672806726044c4400180660004256851d0e590006000872f104e000406c879100661e5c25d87070e5e193432587470ebe24cc4da89e913c60e54056847708e611e426e858b108e1dcc120825504b61d3c0f485b7009a161c2c787a9036614e43e785a3044e089417183b107560424155835906fa0dbc132869306161a940d5810b019609e421587ee81b3000447e800100661e5c25d8707126626d44f489e3072a0364056847708f213742c584a50cce211c3b9825b03d2163c3e7846908920f044148359061609dc48940339266036400089b508ee11e4019883d0caa271425888b50dfa0cfc0f4858f0f9e0c2413b841f052221941fa829f05ba17ea4e2c0331266000438384bd0efe26d441e80ad13b119564da8001006620f405689330caa12c445a858b0a221c2232ac00100661c1c25e877f126626d441e80ad0b1623f21fdc5170e5d00ce49980d902d200cc1fd89c5095e273c32a8726939f03640b480d9126619544e742b987fa0ae41fb49cf895e144c3c049c58066000447ec8270e5d1b7623186a487f72754019c0d902d224cc1fd8033063a19561ca841f05221b741fc431d895e0a8e28e87268067036400089c5000224cc1fd80d908ee11e43bf86550ee60cd40f4858f0f9e) (ReplayFast.packedGroup 6 0x1674162894c84c3066411c80d7096e067402b81c30fb104ee281810b093e076c42189e1042604ec11985cd03720fcc422412d897201d425f812d0b6e091c0cb8241016a148425f85b70f76163429b85870bd2042c22c8001051218f43ab88371056084c1ff842108361ab43bd877d039609821bfc37d08a220a2144c4bf0b6e1eec2c685370b0e17a40858459093e143c0208001108e19043ac88371056084c1ff842110fa1abc45587850f0e09861db880f005214c2096c5210a1e01d412080b500820c0425c8197025a127c119849b03de16343e1882b084221f43c2897d0f0d04b624f81db046a140c08580ad108e257c1cc88490be20df41638829107e0b1409680591299065e05a817b00e905f6163844d128105ee05688371056046e213821880eb098c28e807481eb1e9c3e040758972046c406833500020b9c07a850f016a010412080ad0e0e09842818501071614f404180750b6e09143dd81d30b0e163c2c681e50fba166c3e78585004a0d644948807057a0a2c13b85210f12257c152817b091e20a421d842f02fa1a94228823882fb1d7c06b8237096e0674367417b8412083c0be821e80eb0c5c18080ad10b6210c4f0828f043e05ec0be81650466065c31b807508d210d44db84a505110a0619f833d0efe211c3c4411b823614743bf411b8a42090428780b50082211c28e8788816b12e400085170e221b0424a84d109ce139438c8755048a091c12187bb03a60aec38485870b1e15943e7811b0f020b9c40385f904c60cd417385170e961d8c3278241121a02d4041820904261adc473854f119615f41dd828082371b04273851709ca1d5424984890e220dfc08d833d10ad0dfe3c584c510ba242c1bf869490af145c25c86c10e321eec2c78565092602d4041852110061e2a360c8570a2e1b044b248578482145c388889309720004360870910ae0b9c13182610a060e2c29e8083053e083c35b814f03de163429b893910121e4a44cc2e30765215e28b824110ad224e19e833510cd1b0625c82410a2e1b0442bc52110cd1b063dc85870b361f240e886c08e23145c306c51d0f3917ce01c87d88a771c44121870089732014442889310f214ec36a82410a1e0104281838b0a2e1a1419a82e7062e257c2bc867d022217cc3bc853d0ac212e43d985df0dd6228c06c829f06b21b8434d84f70986114437488570d7517ce28b868510fa224c43c82410a761b5428b86850a1e010418b80830e820c042f985cd8a06226410745798a1e01044af810b070213dc11b88d908761cdc21781c90dd2115416382c5053e1a6c41e887d129a1bac01285790f5d14ee44988790482090c36b808f0a1e010419a8503071618342e6853b0ef225aa2f8c2930be122660de81710277001c09d849d06a20bfa449c6e50a1e21e40208241108e221629086e685d30ba418345f1801217c243cc5170ddd21ce34a837f0f15219e3c088470f151c6626e84e90e310b3e16782cc90bb0e542628945052e0eaa42dc1db01da087c42140f581ea03aa424c437086a211631b8075136d20f620788090dd103ae07580f10a7920363dc8335011e247a166c2cd12521d5a3f8c0ad0f450d4e1a987f0832f10dc0cb449b8d92211c3634497912a19721bbc0030bfd07d614384a706f207d41bb863509360bdc17a89591226087c2fe813110190dde24b83c106ee18d2391c31505070a0c39147518ea20a923a6c74d0dd920c618a807b04dd0dde1b68376903f10ec3fdc833107503b60b4820e813703b4033809a868b0d64451407580ea0d122f8c00b11c1152613c84430be10a36173828c898f12ec26344b7802a152223bc4bb096d0a3623b828c83ab00040ea462f800218ba2a4c04f0a9109b613688fa8f8300043e044b7880a12da0d5c2110355175e25e85d68e1f00044c7459380021c3a0c5c0010b25006e00d818a8c2f000430b461180021842255c379095505be0da816e8fb712041854779822202d21a4c8d7069223d22dcc083112511f623e85b88ed3085c4084741893e143237bc87d0dd5197e21388108ca3085c32e45f192aa0c2a04dc0170135029e17d80a7065116e647185b88a93003c2a445d188a21c7a175c83104c9034617482eb01a10dae15e834b06d51436213876884d709ac13383090e690b2628682c90e65173e0ac87bc8b87224c2d982688b8309f4439450d8a1a11e2284c85b0d25141644e85ee81330b9c175809889f7028c19644c782b2102c1f585550516249225bc159119112ae1b989b088f3143c3944475846e1b22239c27d07a50cde2a1827d00550cc619b83310ee5116e0e087ee883305a4343439d88fe11ec4424355878210e21a2c35505fd0d0e24d89210f610ce64be86d2862301e42fe420d93a6277c10642d3836a116a018c01d006107b608681150a5d062e1668740802706640a340018316004c25681ed0f0e21e40008673097e278c258870506860e54052832909260cb40118667108e06fc32841ed802612b40c589e6831b147437a41138016044a0c5c013031612c425781ed05a6063439386f5072a02941948493067224ac1ca866708c60c4219cc46704b61412188c395065a008c15f88c706fa1bda169c18d1092004a101c51d0cc507b60008663031b1474009418b802612ac43a4189842205a44918418824b1ee438340d989ca)) (q (ReplayFast.packedGroup 6 0x29c054850f0992131425f80270222006c0218395052e0eac1ac851712160104423825503fe16dc19482e5060e21342e489350f6d02a6053850d0135029e056811b01371474447851d0a1e02a438880410c9a026c053833505021dfc3a7829105c60e5443283ab09fe0df436e40a78136143c01380a90e22010406b80a70efe0b9c058835906fa0dbc35280d904aa03442db40b1804e02a4388850f008220a4058850304aa035c0d482388163009c05487111052035c04d839112b202c4352811901b102c63c8802701521c44414843b0a1e010400d80d70222026c053877f0ebe192c15d837f0d9e072413285a10b461ecc2ef85631146201c3bc835f04fa020c044826d01ce09d435a40a7872a13fc2318599072a13fc231864d108e1d3c12a825d014e02c435240a7872a0b841d5409b8a1e009c05487110082044406b801b01360cd4140877f04b609541ca80a70b6e13fc23480b50e9a099205ac64d039608e435a813f0569026e054809b0efe0b9c05a82550b6e03f405480b504b6143c3888041105210ec0818125104613fa092c02701ae0e44446411988961ed2081c797004e1c44088801b09860dfc3c886cf039209944b985a0816b026c3bf82e713c6143c01380a90e22010408880d706021404281838b0a7a020c05a8849085e16dc27b80fd86b2034642686ec816b143c020850112be11a435281bd06fe034204dc75f0c9a143c01380a90e2201040f88317072a211c27f825b04aa1d3c23485b7009a10bc27b83590dda044400d87bb0b12163c2d085610a7209943bc80b50382026a02ec05d00b20602073c16901a3278411c40b185f20d5c06981df065e0fc447940a98152147400d81048153147428780270e22010442383950cce06fc0888707016216dc13081b904be0d641be836f01ce040c352842b085e118c3cb84bb0f2e1c1c0ec87470ebe192c1ca87110cce1164088801b015a02a41d8832905160a5c14a82e511ca1e4420083b707c617bc2f585a70f66177c2a882650a9213640e6845a8163006c11986cf024a072425a4027804e02c4290868c8163009c0f280fd032e13ac11a828901de148423a801b0f761ea42d185210c821d6439e858d0a6e163c3e7858703660724132810f0232034405884c50a1a0ffc0bc86ae804f079407e850f032e010418080ad025a1474349826b06b2009c345807505ce0cd44268680804f03f428781970082006c423883704aa084c340867b0f76009c0e587a90212245a135c50f00820c04056882904d601d411c84510896174c1c8895f0cce096c43e846880eb095403a426b8086211c1ca88c70046061e3a7805f075504b61d181e501fa00042878197008213ac00d8301046a08dc4a187bb03a6161c2c787a90366166c2b287cf0b4614740c3812d059e0b9c19a88a3057a09ac16642cf81fa1eec3d485a30b1a14dc2c787cf0b0e06cc1d1819709d6006c31e87570e721b1c4b38265021e046406880b1106e131410983ff02f21ab2068c1d304c6089411381850aa615a42ea80d106d61f720c3c3a309d6006c367875f0e8e07241328109021e0464167877f05ce0cd445182bd04c608941138187030a0d2c47a42cf8702231a166c2cf059904b61c08043108e231c011812c859b098c2fc8225044e10b41a588dc84c7135c26c847c83cb065c05681e5023614220f2c26303ca0a2628e888e84c7143c020801b015a0e0411a82610a3a046c0824261908e0e5446380f90cce06fc12f424583a2074c3794105820a1dfa07ec8850cfa065c122880511b207241c08629003603f41328109118e15e444c874e81fb23640e48381105210ec31485a10b4a177c2ac850d0d3620f413087370dd203f437b426187020e444af866704b61164155874908e1091640281e5815a046a0dcc0f904bd065e28b899d02771bbc00d813b0a3a1e7414f86b70396065c19a8781004e042417541978a3a1e7414f86b7039600043a587630c9e006c404887d0f261f443cc83b703de17942c3858f0b1a1ea413c827d0b3617a42b287cf0a6e1f0c2d188e702ea203c1e888d304ca054c0ab846b0692043c057828d063e14c209dc0ad02361832013c4c5072a009c021c043099104b6094874e8237131408d84c8824b049437641058dda175c38340fd881214ca075c255040d02d608880da803703ac00d850f0a2e1e8424f80b481d71484287801b0a2e1e8402080eb0de202d4264821301fa13dc08286d303de16343e1880910fa1e544be879a820b10ec287801b0d72145c3d08233089e1c6c3ca89a3102d03f600d850f0a2e1e8407586f1016a132410986b9039613141ff87670ca60d644a48111101221f43ca879b03de163c2c685390f9e14dc3e180df101e237c49c897d0a92013c0d8803e81d7006c28785170f4203ac24f838881d7143c00d80ad016a131426480bb843205cc4e840b58036143c1c4401b8a42098c00d40758a06042c09d80fd020a08cc31b80ab000e06e200dc301097204b419a850f00ea090405a80410a060e2c173800101d60c5c24f84bf0a7a020c0cb813b0b6e09143dd81d30b0e163c2c687dd121a07942cd85650f9e16143e18359004a0c6c1668807057a20a413b843b04c202ec3a086af0d92239c2278969003502ee085842f0876127c4af829f05120dfc22785ad0176239c4d1801a8513) (ReplayFast.packedGroup 6 0x278412a85ca81db01ec39786d900d6050409a8137026604fc09880e710661ca400380ed00fa08fc11c84e306f201f439584f70876222439680070c6603cc15f8891109503ce31983b3075a0b8c1a9822f0a16095c39940ed8db21cac000866300fe03940f787a50c0603b419d8727124e09dc3fe881a80f701ac09f814101ce1b640f7858d0f861afc395897d13861cb2038c97d0e5901ae2fa807b0db207bc2c687c300d61cbc0388731047e051439589630e5a1074416407180d61cbc07384c502fe197a035c5f500e224ac035814b0a361ca41bc863480d724ac36c81ef0f4a180c2c687c300f2198c038806b01ce00040a2872b01e61ca41a080ec81e71cac1bc831504ee206c4108727067603b620684c081cf128c39784a71255034631984410a6a0d644cb897707661cfc2338463075a241c1cc871f05c2012a05dc2af056e115205ac1c7127102a62738356814f0f5c24e4075849e03cc30b406d82560b22026c01b015a0134036807501521aac0538765046e188424f84dd06f20dfc3d5844b05ae0e444af8187120d029e05680a6816716442f740a980da1c4c03ac8cd00da01d4251893a811b114442f406d80361dcc0268827111e13741198237094e0dfc3d5844b0d4a0e444af82d500da03fa026c0b30176128c026808d01a202d434c85170d6e1a6c05486b103de16343e184450f5e21f435940a989ba02a4254837906e616b43da82390216140c21b839f020218da05ac0b3017602d402640d1816602ec02680ad0f96084c28b86b70b161d9205dc01b0166013414f86aa81670134046882700361dcc056888f00671bb426e86cf0f5610ec3da823912be14044ac842f0f2207240f7858d0b0a1f0c0cd897d03061e5c31b84670065029e10c8836809b029c0bd804c816320cc4be404d814e02343678693111e0724088801b0ee61c1c3af84dd009a1eac21d86ed03a21ee42c680b303161614124824b016102e6041818a8163067401d85f2814f08fc046c01b011a029c05887410d560e140a680a989ba127c27b801b0d5612a422485ad05ea02a441640b18162233205ac2130f9502c6053829f0119029e04686cf104e1bb40538791111e02be00d8773070a137432687ab046a10ec2db87bb0b1a1ea43e185a303921ebc3cb80af0212242448389990d4a096c06c40af80361dcc3268265048214044af80d908ce1a941558908814f006c3b980ad03ea223a046c08d02f6029a054c3d90629029e046888f0e0e08d42db86ed00360134387408d904e02b403a84a3023501d600d80738a2e1dd2026c083011e1dfc4c5880280670954281850106a611a4039885a804f0004208894e8037147428780270f3e006c24f82d88037009c287879f00361e0c17383350de200cc35c85170f420104404887d0f2a1e6c0f7858f0b1a1f3c3e18307105e20ea00dc0270a1e1e7c3b3865300360c5c378800100661ae40e585170f4220ac1ff880910fa1e543cd81ef076e161c2c687a90bd214dc3e185a3101e20ec132802908d6043c29840338066009c287850d0f3d00ce013850f0f3e02b428b87a1106e02ec415402d86a20e82013c51d004e145c04685170066009c016849f0f020cd4173801b014e01d404d800107460a7c35b81cb081e07bc2c3858f0b1a1ea42cd87cf0a6e1f0c2d1817911a609940578111016100b60138517011a00cc3bf833505ce145c3ce87470ebe1934325801b004e029c03a809b00020e8c05482550e9e16dc02687bb03a621342c3858f0f5217040d9859b0aca1f3c2d182bd005a17e411383bb07720d2c3d68089018e02c62298854805b006c47782630a8e044405c8265039600b2054c489091e02b4281839901521e5c3f8820901da087a054c77f066a0b9c00083b7080202a42c385dd0f7625f44d540a98912140c280838b08b202a203ac075020a175c24f87808153123c2cd85e9063e21641f240a7804e010e28b80428067147428b8027006602364ce849f111d00ce28b802700360e540468033072a026c0218001091a12241808523003e029c423849f0cce09543cb84590b6e0edc20087bb0b0e17a41f1828b064d029e1ca83a3062e0b2c433409b8136127c39d409b8f3a12843c9408d872a010c03a818b0106148a03ac707093e1c22021c6850dd900ce24688b2804f148401980270222006c37380a911560baa019c09b10fa026c03a84c9066a009c088801b014e084c05a809b014e143c2648213101213141ff84bf004e044400d8043072a0a2c011829707560d6428b890b0082211c33382550e9e11642db804d00661eec0e9858d0fd61f0c0e5846f0d621ebc35940338c4e1b7c36d86eb126a1a6c3748265076e167c2d081b30bd21ecc2ef83e307ce15242398153006501d604d887d014e026c25f80270222006c2878301015a02c418b82e70152039c3e880fd008201d42db80d1039609942cf85a10b4616943d287b30bbe158c2ac87bb11b6228c40382bd069a16a43bc80b911ce2344374835904ee023404480251052253421d82db11ee117423840d185ce0c5c088801b0c3e1a9c351869b0d62275c06886b281fb145c09d40e79012026a068c3b7109a1eec0e9835f06ce161c2c787a90bf215942d184d70ef209942b5808d039a07042a740b1804e044400d80a9016202d637286ad03de072c25a40b18136)))) (q (q (q (ReplayFast.packedGroup 6 0xc40c425780060ad2127c00304e508f600182ac8457000c3a742238006095a10fc0030acd012e001804a807b006c2f6803d0c16129c056821f070a01fa01ec5130006006c2f685fd094602b415682b3056a040403f837b0079087e00182ad05660ad42fa801b020217b2072c47f090a1712068c3e101c9003e068800e82fb05f4007421d92f6003a109c987001d082620c800e83eb1d1400741e58fda003a06cc0d9001d07364c6800e8313062400741c18572003a0dcc3e105a5065e45c800e832b1cfc00741918d0e003a0c7c941001d061e361800e82ff24bc007417b8e2e003a0b8c87d001d05b631f800e82d321fc007416790de003a0b1c821001d05463fa800e829705b4007414982ce003a09dc163001d04ce148800e8263119c007412d88c6003a092c3c7001d046e0b4800e82331054007410f883a003a084c41f001d040e20d800e81ef105c00740e787c205c205cc3e108d102d61fe800e815f0fdc007408187f2003a030c3c5001d007e1df800e803b0f84147400d87c210a2002c9271299000e0028003001a02bc31080610c9a0014001801d0bea143c2da8881009a0dda00ec633000a000c2f680610c9a007400f801b0c36085c0608127010102be030864d015e202432240af879600140b98148813f07442b781ea81230d74174400d801a14842fa4061800a000c28e85f4807b1464006400f8e5a17ec01e80610332024428e800e80cf090405c403d8a3a1c5401e81990122003e3cb8837042e003a01ec50f0f3600f43c386cd00ce112c22880e70bb1019e28e803d0f0e143c3cd84dd0f561dc436686eb03a6024405680010eba1d0c3238797106e127c43d821710520dfc38286b306b20dbc1c0824303961764348842b0f721c3c2c3858f0f521f240d987cf0b4607dc3e3826502a2043408a81ed0a9e156c2bf8099031e0c2c112822309b2019c3f7827b0a55024639685fb0ce600f43c3872d0036143c01087708113085c267407583a623b201ec5210e59003e35986cd0eba1d0c32380ad042a1cb438286eb03860744404878f0fa2079c22285870b1a1e943e485370b0a1f0c40780b511e2066c0ce88d301f6013c00781af0056150429f854b0afe149c022803d0322031c048810d049601d407b40878112170a029c00103a613542fc403385f6027c195402d87a2234c23883bb00a6008e47c81908043010408180210e661bc41bc84a70f56008c080844b08921b4c3ca851d0f3e21f4058879a80470de425382c7107e0b7418a8927005900861bc84a70f560424019807d00f208e40108101058e20fc16e8927025602f415082a900460a3c1f682570a0100862248021017e04ac41b808704ae18cc28e864c804310bc2198431118e0ecc1d682e306a618dc04382570c5a189401086450c5226444cf898d0c91021e2178500806701ac04387ab021210ec28e810f02320874376867512b21e44057803282331eac084882b1012109c0a6410f894e196c35d86cf009a202443e86cb0ff61b32043c7ab021220dc04380f30a3a1b3a084c379094e0dfc225810081e703cc35f4087810e01aa082c40d01e9021e41b87ab08760c0428e86ed0cea25643c881c9009a07bc207858d0a6e16143e1893911be066c0ce897d07aa03ec47b843f035e021c13f81910b0216c2081c37905ea18d415b82af00821eac21d8455046608dc0818391120e0b544ab807f0246034a081c7950de21c6c3998389105a1b0c4e889a30f350406149800b001209bc139831481ff07bc3e283d481f7111c0ce82c107a9021e00c801b0582231413f85ab0ae2057c043870e81e7112c2e840ed80d61c92016c3ab01f600b2073c0e70d3e257a073c3910ccd039631b82d313c1038e2878777003619e2068c63f01b204cc038c22b036e0652035c0e700d601c439780d1029a06a407187330a22146c39887ff0e51038e285872e81a301c4397850b0db201ac35080710e5e039c39980d100f201f42fa83c30262050c0998135047e08e402080f30dea074420988e9115e146c0ac84a90e521cb43d5887f08920bd438f40d18cc6034407286d900d61a84038872f03de1e9430180010826130419d89370e4d034633186d900d601c439781ef0f4a180c073800100fe001c0a381a9125601043998457095220a43d5871f06261ca41e080ed07fe0f7a038c07100f720243954071905a01ac1e58149026a04dc098814d0352257436c80e707fe01c4399807b0e6203fc03f81ef01c6163422087c30f5e034439640ff81ce01ac1e5814d0352052409b813512ba01c4399807b0e620ffc09881a10d421b6403e823d09d203cc3e586f5017e1ee4068858d08821cb43e1883a80f701043b0830f09ed01c627c80710592040c1bc84f7106e137c27080bf05861c7a038c4f900fe08dc4cb873080d7039c36c806b000e0504098813f026604dc09a807b02fe01c407f866300fe038c07281010f961cba081c5070e6104061ff800103de1e9430184c10a160cec39988c70e4d03fe36c872b000e01f411f82390cbe1cbc42584e306f203cc27b86f508761ee42c687c31112107c396407180f605fc035813f0e5201c403e823f106e03f628d872e80e3198c03d83ff0db201ac0a0872b027e1afc00081ef0b1a1e943e1860301da1cbc20e807081db0d04260407b80f61cbc28d80ec81e7) (ReplayFast.packedGroup 6 0xe240368075014d043e003897e817b012c018812b0542030414585b8816708140dd804b006202ca053c0a70256048c28e82110096059409f850f017a0834115820b0b69029e10880a70a3a143c06080bd813a04fc2fe85b5051221ea053c2110552027409f81cf014e046c0c08257047a098c087851d0d49029e10882a9013a04fc0198317003a09ac150406d8422201441b887880cb0d4c1c6405f890611ec113403384220e3c052881d00be1ec4019824e80bf0e44036851f071e0844052881d04e20e4c1a180bd05f621c408d846100be053c036850f10821bb43cf884300ca16dc053879108020edc0e9800105161f921a1c343071d0e4e1c780a5042222821c8c38f014a08441a182a908c22282154c02f016704ac060406d871e0844052881d0bea0e3c36c8001014a08440ef887705f6053c08d8035112e01b4230803300ca210c02f828b0e1a210439780a70e56100c1db80b307d1029e21282a907ba029a1c7c2a30efe1c9c108883707e90d3e1a7830687130c443b943818256048c025423f833208fa1bfc2cf00950de615e836d0456013a1b6c12b059e008a157c2cf05c104ee000805707fe229a092c12502760aba1a6c2af032e0c7e0a78083054d03e607c804a85df0bbc04a831e868309f43ed8472861b09e41bd42a780021812123c33f114a233a036c897014a01b423042098f7625420c4c4a7052613da0b3c189013a0822094c199047103ee094804a801f112400740cf85a60aec30740cb857613da063c0c701960dea027c2bd0a0500461ce87bb03a6161c2c681b30a6e16143e18179033606741ea80fb002206141bc804f048e0db40678226829702940b38133065a052c153424d85ea0b4431a41e984fe16bc1a6411f8a420a4a05bc5290695022e00081d303d2161c3e4808b074a178c40680b7049a015408f425388421294262405791fe09dc2e3830c805b129402b891b04a6050c02b84ef09c2137c2488421005a23fc004826a84a7138426f895b005b015c27784910059015e12983410e5d0086010805686fb008446a437b80421eb21bcc021096d09b6010826c83db00840f6411d80420472146c02105190bb601082ec86ef0084465411f8042047a1b8c0210fdd0dbe01086a886db0084292436b804214b21a9c0210ad50d46010854e808b0084022434d804216f21a5c0210a5d0d263df88ce828f001c0a343418a160102150c2cf05410cbe32d801b0d7d0cae17d824e854f0b240258031059e0a9a18ac34f06a20c5218dc0f7003e16ea189c2e900be0b8a082c44502090c3e14989c0860f0e8c1cf40238762008a175c3af00450ba61d6802285c70eac01142e18766008a095c12b0045048609080228247048c01142dd871e008a16bc37100450b4e1b7802285a30db401142cf85c6008a166c3a900450b2e1d3802285930e5c01142c38732008a160c39300450afe1c88022857b0e5401142bb86fa008a15cc2dd0045049e0938022825304a401142b58702008a149c3790045008601082930ebd0ace22485ba82f712940bd42b18926137c27081ac855f04cc04040218e42008428b876280430084156c49f02e10a063dc855708ed008601085170e410086149875f0ec600843a982810d4e0aac334801b0e410aae213876885030a4c3af82d10e42006c3348837101208543ad86f9050211da010c7630042008c29087208043008428787208527147439040578f72163429b85870f920edc20280571025008e394851700450a46108828f813a210a144c48f0355082e0ef820a84c300d40a0807904c10a1600f849c850317bc2b685ce8047008c373424982e60132110c133006507ee3fc84c082f711340bd41dd85160f8a0d6c4a709561c8a08cc12503ba1272078c80b07a9008e01189b90f1103a644d88ce80af09f402b40df894a11244144089838e05d2011c0230eda1e2c394801b0cde022436488410d5e037c3c2823302a203bc3dd85870f921954380853b116d037e00d849f03de161c2c687c90a6e1f0c0b8866f0c821d641db840508e6015c32a87008113008c3b68729003619bc3c580890f0a037c42086ae81bf07bc00d866f093e163432a85370e02269c0b840898eda006c337815101121abc06f8215007e1c0206fc421102100fe3dc857b0b9d00b6142842111fd008e23c878b01d200b4077878d046e1a34011866f0332074c24f86410eb2061c415880907fe109c3c286af134207a421d84430b1e16343d488290a7214dc2d183590e521bec45587bd01be09940bc88df02ae013c01f40e98f1600b407786c9030e20244b88784805b08cc36481ef0b1a1f0c0c3880912fa1e12011c78d11021f3439486af0e0203c436481ad044208d434681d110560ffc32087590046090412582490216116401687850232056445687bc805b070c0f584450b1a16143e18559134a00b40ce402383860744320875902ee05443c281eb088a161c2c687a90f9214dc2c287c30b46184430b88f1134a0714469826502aa03a401141ad8e02074429d8177030d03c6078883682ef056443685970a6e1ef2078c6e7042e1abc10a87010e5225dc3c58187046614ec3e9405782b2074400081fb116e03c44358177035a015c4d4405d83320ac2001c00300b909ee001883084e7000c482426f80062452135c00304dd098e00182b284c3)) (q (ReplayFast.packedGroup 6 0x1404b867b10121a3c0be84dd061e062402c843b030e042c1db800b134620d4161868105ee02ac06a80d082fb1a0c28b8694824b025c10c40ef8d2e143c34140a9840608042e94097897e20e410b86570d060924287869680ff148434140558f721ea42d1858d0a6e161c3e4861104ca01fc0aa817900aa0d42036c0970249010e0ad81530d39002e00289a301de13a4445400980160022007c50b0a3a1ccc28d85110e62037c26e84a509ee113438f82bf00da1c9c007806b00861c92007c51d0a221cc4285873309ba129400782290a0501b615f82f9009e08b40544043800200f6199894e801f1474288873102c2142c39984dd07fe104c203817d0d4201b4007871f05fa05041314009801200f42ff402f808600ba05dc1990175001e0cc80068277066409d400f8332003a106c19912b5051e0cc814680e30664038408d811a00ba105c26f005d08160cc88e88347068c0174193832600ba0cfc19f005d080e225802e84031144017414d833205320e7c44f005d06a60d4802e834f069c01741a5834a00ba0d0c1a1005d02e60df80b8839b240c01741c1884a09820ddc6f500661a82044c0890273147436c40898a3a06ec0ac808908ee24e42f5846f13290226288850b02b2102c0dd8089005e146c39887330e5601ac09c87248377146c0dd85770f9217a428584c7057a1cca0ddc1c102b2102c151817502b2102c258857703761f242f483eb063215520e0c1c7005e142c28e85110a361cc439980410db20a04395844f0272062439241bd866624f20ddc40b0962181a0d6c33f0e4e1ccc08587248023111400841138a4203e607c82030ce903e624f86630a1e19e402081bb005e06b427b844b08a2044c15f850309fe0ba418981bf01f106b6331850f093e197426283ff106e06f433081d3101219c400080410c3219941ac82b5052606b432b866b08561eec2c3858f0b1a14e43e785370f8615240e081cd061609f40b88427076e19642fc81cb02f224e44d084d902a60df4063854301ba036c028802a839b120418188148383198c32e850f0cf2213417282e70cda24ec15e804f065207fc10c41bd82c206ee24f8171101213143388427088a196441d84970bcd03ae25380ea835b0b4c0d641b78a3e19d20d6c2bb02250606145890080db1374036417785ae047a03fc18100fd05ae16982bb0d4901fe100818102ee05ac0ac83ff029e007c057812d026201fc41384a509ba05f4352824d057e0b4c3b9801b0cea0e04174407f8a4205da037c06f00fd06ae11b802e830305640a8816a8287050c017417782d61cbc0ac815082db002c004827082d7103c0ac879102d6026c0b8416b8a2e1caa0b4c231005d058e099810302c60c7c0404145828a00ba09ec04d0cb1047e08f82bb10e5047e3aa82b50ba501de2538293124e0ac417983270abe24b416e816b04e606b41e480768217129c1498927057a1f8414a82e281f70ef40a9845e80b30afc16883130456140a021c44b025a05b427f81b70586097a002c005008605c2002c6d910f2001436c850f008605a443d865d0de2016412d822b021620a422587b50a4203ec157410b8db2006c08f86e280b3001436c850f0082010c0b4887b0cba006c37186f1021610bc024c5210311001636c850f0082010c0b4887b0cba006c37186f1027a001405c8049037a06fc281805905061b841c18829124e0b14183894d0fbe0b8202cc39b062a09cc3d1820e800b1b642878041008605a443d865d00361b8c26284c90de2042c27f822b04ba07fc02c80050dc2148415f4005858e0e0c16f800480b30a7414d805905320c542af86e1060e0e0c17041698db2143c3788043027a1a6c36a81690dae0764121817682d31b6428786f1008604fc37788090dd204f436a869b126a18540b2c44502c308cc017413f8a2e1b6209ec4bf084e092432884ca80871b6425f804282770ce43ca4139889e1294016882904660d6416982bb117e1c7c2c3858f07821f243e7813b113e0cfc3938663009e0af41bc824109fe1bd43088159025903ee09080fa811f023c040814f054d04de0018706824b092c0fc410f805a01b205ec2e7008e1f5405e4107870613da017c6bf0a3a00ba053c109024901de1c2827a80db1294142402f805e148435f405b85ce0cd404787b90b26161c0a7859b110e0202017c0a700ee0f2c35f850f00da02b419786c500b61a640208189005e1aea03bc6cf021e1b2a036c6bf0a42196c36780a7093e01dc362806d0d32188c08386d3008221ec35e86bb026e1b2c010802f09ee001c16982bb0b3904de367810f84a6029a083c50f0d7d029e35f85170da101de32d80a70da21afc28780410d76148403b40eb86e6218a03bc07700da1a640c483db005d029e28b86be80ef20b4367406d90821b3a02dc50f04921b4a017c02f0d9e13c40b8402f903e1b2a003c4f509be0adc06c812d02da13fc0838071027a001c0b48139039a0c941a7829305fd000e00186750e5e143c026879e80071ad40538981005e000c00380770471000e35a802f0bfa1b3c06287910e5e01b42db8971047604dc397850f0f3e058401983170356070410885bf025a13f4084800300b608e41ba852105d5029e4c0872f0a1e1e7c108828f130a03aa017c6b5021e1cbc287879f006617f40ef8291035616dc01780770d26) (ReplayFast.packedGroup 6 0x22ba029c08b0d421b6420780010e3a18c40568087087611042218731093e0594419870d03a607ac2c3858f0bd21f3c03a82ad09920edc10c847300a6010404884f7068a1c9a029c5e900a603ec0884091846201040d880bd03fe1164047c1dd065901d604586a10db2021c220873102ca1c340e981eb0b1e1f3c4198445081e1c74318833d06b6179408b837d079a0ab403a846b03a901d603a8096810f1b6404586a1010e1cc4419883b0559021e04586a10db21c74318808f04fa09e406c872703de0cd420780010b0e163c2c6859b0f9e1f0c048883b04ea0dbc043826c81b3023c13b808b0db21a8420780d9107609d40818133076a120c152808103d600944dd40d990661b62047c08b0d42103c07f86d88117022c38985148117022c14f86f4811724ec24f87310a0e24ec24f86d9011e039406c870d10121cac3988441091a122424586311082198c3dc808b09a6161c39383590f92058c11880b9000e06a405e40e590121cac49d849f0e621104246848909161b6400087b906d221042c387a90cc61f242f4861301ca141c4008727046211ec0b181fd017a10040c0408f8db20744404872b1276123424584270002079c4b785870f92166c0b187271082198c0f4808e817302f405c81b083fb08c419341e982662584145813306421c9a0ecc48f043e04a60a5804a800f0ba418980070095035e06b823e8243035c09440d381ae034a003c121000d075e15a8006836f0b5c00340bd89fe02f20d8c503017906b628080bc83570b0c05e412d825a02f20d4c4650179054e12c80bc8297096c05e413d84ba02f2098c131017904d612a80bc8257139405e411389d202f2088c4810519022e00d808a82170cec0d6402180360082039c1d900e5041e016822a80db12f403640fb896603ea059c1fd0165038e07b814a81c312f417740dd87820aca026c4df0099013e0278724819f1b640958726819b13dc0b082bb03c5030e10b84c8810b0a4c067404d88920d52014c0ad0036013c28780bd005213742908189009a12a4224824d001101660708006809b00a428e850f017a0164085804c808b06bc0af40298a2e147428780bd009a006c027879d0c9e1d2c0e580c30f26103c0f7858f0b1a14dc3e1893902f2237c4698029030e0edc3d7815702a60f4c221827f118a07a42d581d705e2011404280cd0a99030e28e88090f39017e15f80bc80b3006c02780ad09ba012628e80490a1e115c034843b0226143c05e804d02e601241b980590f76161c2c681b30f86148417a82bf06ae140c061824100be09d202cc1cf0a1e02f43c885210f96016410c4049894e01240048201020d0126101804881b7013c00d81b701f102c638387910fe61ad2037c0dd00a2036a00cc13506020e240374017802e0064153862a80e7090c0fb404f809e14743b9404f90121b8c027807301621dba039c51d0ee60ab4039404f8a3a1dcc027866b000a145c3ba80e3055605c443d86ab007e1bf2049c09306e103260d484f680d305842db404f8ede143c05e87350c7202b428e87730492001409e81cb081e145c290877501c613740d58007022207bc2c3858d0f5214dc3e185a311be203c49c88d304ca00a40d8824102e2013c1db883b02a61dac1e9844306ee0bb446281e903ae03240344231857a02f2008c1cb081e0042037c13513ca01ba116c7b90c7609420e6c1cd000d0496092800680270464009422b83121134224817684530b8c15c81010c1d089e16087e8844722a436c42098fae08220ccc48d059221a20bec2b1031105de14984a7020104ae19d80f4819f0d6416980cf02561fdc35241698d42006c355413b85a60aec38f412b85a60aec2ed40e5866a0b9c07287dc824f0014376412581ae05da08fc00111d5042e0b9814c81df049c00340e3893e128c3ba40bd910621d43cf80e30eee128c26280bd101203bc3ca40bd8e6621d43cf84a3098a02f4378810b0846054401f86b8821721d43cf84a3098a1e544e887a110ea1e7c020818908761bc405e81d11342061a071c8750f3e2734071867910ea1e7c05e86f10ca6265c3d0849f055605c401086b881df21d43cf84410de202f40e889d11342040a071c01b0e65037e22c87e681b305a400340d58c1205843f1820880fb01f400340d1846a001a05ec0bd0d721c2c16c87330a3a1d0400140bd8e1602f443a879e817b0b6444180bd0de2010424f87330992085407184c50312094c0b0843b0f2a1c6c4d18102817b1ccc378851d0f3e265c3d0849f099208540718253030e22542f3813a81570da427640978356001a03fc4d70c3900be23d84d9061a0f4a005c6030f6618042cd80bd0095001e284800b0d2a001c41b400b89d605f2003c6830a4205f400586830a1e1a5c10a867f000a025c33d84eb093e137403f84f705a6047c003803f01b1001e04b867b00161a0c10a867f000a143c34b849f09ba01fc27b82d309d6047c0038161007e00ba003c03f000d01fe00586830a1e1a5c26e84f500fe0afc28184ff05d202a60df838080ff01fc09480a880ff002c341850f0d2e137427a843b1056025c33d81cb042a19fc03f85d3089a0b1434782e10c2a04ac1c082230262140203fc4f50876002c341850f0d2e025c33d81cb042a19fc06f868f0c2a040a005c657024a1a0c00d8689094603bc03f84c507fe))) (q (q (ReplayFast.packedGroup 6 0x1c09380f503de01742c685370f8602242c2801b001a070c0bc8175002a07c44be8445134a071447b83d5035e057c13e85750a8a00aa00ac1ef0b1a14dc0e18179002a05d42c285870f92006c0178707088a0744036815501e2071419b834a801b009c003812701ea07bc2c787cf00ba163429b87c301120b9c2c3859b0366010c02a879d0e8e072c0bc8175004a01ec1af836f0b6615cc02283b7003a00343a84045829e01040f882e7024e00040378269071601944948323091e0c14041885107a6083c0b08483077609044a88045044901ee012830b04ee01ec00e800d054901ee012804100de06ac032807b0702012c16784f305c101be05e81b106da04c409e804a80cb01040d5805f011a13dc15d82cb059a0214030812d002210e4025819f0346018a02ac21510f6133424781cb020605e40ba83b7003a00940a783d3040e25e413b814b0542012a021c12703de163429b80890f52168c0e58179004a00bc3ce8707043605844a8870f12622092017c1ef0b1a14dc0e581750f86161c2cd87c9005e0d641af83670086010424f82ad123a13da021c8d30396005c17380010e961c241b7802103a201b42d9805500ca09a40f98322805f07bc2c68537039605d40a78179004a1f0c46985870f92005c173858f0f9e14e41a08549061609dc133894d059e0ae405482ad076e20ec021815702ca2544122862f018e1364017806f01261532054c1cb002e1c2401081d100da05c4081848902fe04c4096804b0eaa06ac1a381b106de090402a40898f021dfc31e849f0caa1bfc0108170804f03d408886d901021cc4020808901f202a419f80268113020439880410db20224054c04f031210ec3fd803681130224088802706661c9c050c041046201dc17480a903610226020811108220d64149813b009e1fdc393823100ee06c422c812d035202241c086f5004604f41bf40818a22044203dc131010100460d48080800f004400386a10cb200a434d4007800e147403d400781ea01ec20881050022198c05087310082075c22280cf046201dc0d881bf000d0416008807b020a025c28986ef0052046607c8676820b025c08241178f4e0d22082c7310143144403dc011022201ec048c0f90052049a03dc111024e00a41f740118142004408b807b0a3a1b6407781d70122041407a41178022030608380d88143041c008851d12e9004608380f50142049c00886b70d6a02d624f80ad8caa131434e899f0205004608881070142004402ec40f01e900460e180f5024e03bc00880d10b6e1eec2c685370f8615640ba814f088a02d2008c0ad0386049c07780f50e96017444a8011088a0b8417485e70bee16dc15c82cf0356017c4be80b502261d540258061025a06d421c40ad81ea049c0eb812500ba04ac22280ad0b0626940c188950bce25f4030812d0871028608380a1012e1ada050c107022201ec07a840f024e072c07781170b1a14dc0ba814f02f2009400a85590f86161c2f487c9016a10ec23580a105c20ba415c82cf0356017c02580970eaa04ac0d48193035a020421c82410e1222dc03040a1800203bc0eb879d023200841db83e30e120f4c145821510f609dc15080c1091e02840948206823304940308118816b103c1e8883b076a046417082e905b608c42388459016904660eb81250f3a04b40ca41178f760732088c0530e5d041e28883fb0a2e014a07fc45900ed03f60df8153009503ee098838081eb1cac07a85170f2503d6395851d0dd213ac39580290ce21e4432a87030136030c358803f0559034e174812301a502fe02f80bf05d103b6118834c816b264405a40e9835613ea072c23103610386014851d024d036628e8730815b1ea42f088c0806f00dc3504081829606b203bc23101790026004871e80cf122c040400f89821034007872a806f014c397800100ce198c0558077006e1cac20880ad01d2013a056c0530e5e05f4495403782e6019c01b80530e5e00044a7805308261cba03bc0530e5e104c00080530e5e05cc033843b00ee1cac4a780378cc6014c397833f067603dc0278727026600da03bc0ab00ce198c029872f082203d419f833b009e1c9c0998077125502ae02980fc8123014c397833305d208c4393406780a61cbc209800101221bd43dc87a50a22142c28d86030e62130402080ed00a61cbc1998727046206c403381968123014c39780910e4e0294285851b0462065a048c0530e5e104c000817303de1e94301850b0a22130428d873106660104027818900f2129c2fa811905ea03cc083814c8117017c05c408784ee03aa03dc07d009d01d63f180d1117d014e076805300f501660f786d880a7014c02c82ad0e61016602c808b0d421b64207836112a5014e02c851500a6198c36c849f00ea179c3f187b910f61bd203ac6d9093e014c331808b0d4220ec0b2870d10f61bd40ac82810fa608b422c8241008206b202cc0530cc6022c35086d9081e01d439884410156021c48c85e70fc6088c43d8215091e122428387bb0e1a04d41038059037208ba043c1f500a6198c04586a1081e01d439884410db202ac0778631042a1bd40b8848b091a1ee429a85870b1a0d641b2835d0f92166c3e182e902c609d4321899b07161c9c136830501c101d6029866301161a8436c849f10f61bd415681d1081e056414089a108da) (ReplayFast.packedGroup 6 0x2f2012c12d002a05bc002400f80520304285800f00c204e2007c033005a00bc013800f00b2097c0d580bd025a078c169822705fa0092007c11f031a013400c804f02721ee42c787a50f9e180c15183330a3a227c1ac800e806700b4017803301950166016802f0362001c02f81e2809b029c118813306560c9a014c51b070d009e0988058803300ec00c4025806a098a00cc029004a0064013804900ba018c075820c804b006403b806e8033009400c80d700f9009600c804d0052018401240598292016203fc0490029018628e80368053018400cc18700fe00a43ce806f00860bd400c80728053020c28d80f9010a00a4035408581c21b62041c07f01b1020601c810080ff13ac012851100f719d4014872e809b011c1884005809a001203cc20b000901de0e7800480eb03140024073821e0012037c31b000900b6016800480db0934002406981c6001202bc0570009019e0b3800480cb0544002406381ba0012030c1c1000901760bd800480b3079400240558426001200fc01f000901460c78004809303dc002401b8036026a023c1430009011643080048087256400240418322001201dc809000900e62248004806b05040024033889a0012018c3c1000900be2528004804f0a1c0024025827e1bba00ec1450009006e1e58005800a142c00280178a1e044200ac061025a02ba002c0150a42001200ac1110a360012006c0750c11002e025803100c5001e095812d03590016003851d0036001c00281730016129c006813701860242006c00700160244002800b0556006c03c8007001a03d4093899f00fa0484084802b0bfa08740a98014801b01040c4809702c2080c1008127009205dc02f800d05a9002e093800b000e00a400b401b80361474003401b804a001400e8007009e006c07c82ab008205cc07a80030e0e009c03b80a102d604b44cf8126804f001400e8007009e006c07c82ab02e6000c38380250efe049c25e864b0e8e072407a8445003603e44cf87b903a2161c2c687c90b0a01b40cd819d004e00ec01c802b048207dc0fc81af025e025405b402b808206c40d681ab0029009e3dc87a90b4603442db8825030a014408e4025800a0074003804f01ea147400d80f905560104013812700021c1c3dc85870bd2009411880770362028422c824102d6062c0968083076e10040474025803603e40138097024e0aac38387b90b0e1f24325874709d61dfc1738025005609e413e8069000207441db85f90f921c3c03f807309b202540ad837a80571ee42c3800103a20b9c1db85f9080216343e1858f0f9e17a418483cf061610f4221846b06be0f8c1b583190e1e136a012c2ab0082042401280bd002a04b4091816b05d10096093870703a2000402081ab00be005404681ad048207dc0a780af09160184066400b8016001200ec005000e009400e804e804f05cc4208002804b1474005c84111f9001e003800b005e0c0401280410526129c0c480bb005608c401380768057044407a840d005500be00386630016044407a804f067e111420686d90002045a015c43b019e198a013c42f045100960408730800f01ac00340238462044c03b80fd0361001e027800502e6001c07a8111004600cc199840d098218243f1805880471bd40278005001603d40888445081a1b6408881ef127e027c2c3858d066604243e487c30e4e214c076400b81021cc436c8001022203d420680410016025c0c4816101e6017c16a800d0cc6042c104400d852601e4069400b81021cc436c8001022203d4206804f0016198c19f80d50981002e04087310db2000408880f5000a10340b9800d0dea06ec19987f709820d6401a80230016048c4a5400b84220764023800a80470104064400d81021cc436c8001022203d42068041001a1c9c11880770362028422c81bf027604b41db836d009603a4145850507c5003636c8001022203d420681bc800f044425784b10375001607a800d0d42001c01186b7000a129c34d80290a3a196405686b4800b001c07a800d00461adc350851d02d2196435a80b50009008e00685170d41001e0068007109e1ad2003c00d0d4200140148659000e013c3e585170d6e010414981890406080405f85ac800f003435080050052196407a80010c3e1a8c00385170d6e195424f869d098a1ee40e883ff0b0e163c2c687e30bd21f3c3e1816112a21c3c0118115021a0ab41db815d03da156c04c848700fe13641b883670a91008e00280290cb2195434e87b902c225443d485a30b1a1f0c24f84c5104a11bc3d78102801b009c00685170043038408c400d801a1474013400d804e03d4207800d0042049c0118025029a01040c4843b02c2080c100895102ee074c075827701e100963ce87cd0e11008e07a8127029a074420780230082062421d8203040203c40438176804700fc01181710f39008e25384a30f39008628b8026801b009c027800d003b006c00bc51702310056098812d0702012c0b582ae801b013c013800d0a2e147401380f5024e00040f7805d0b0e16343e485e90a6e007400b80f5039624e40a78014803b08c405288bd0652065c1458493076e03fc1f1401584620db407a8015008201dc0d88241037e0e040258023014603a40cc8297032e131405840158f3a1c240108171020604cc033400d804e013c28b851d004e)) (q (ReplayFast.packedGroup 5 0xc0b981070f3a00b401980190d4a00440238005004e17f40d281a70042002409e820e8003002c00b803b006a00bc016802b003a0004090802903ae13dc02c804280030034005812700761c1c01a802b03de163c3e780010d6a00b4017803706b205ac27a8031008a09dc03a801f03c20b9424e4037802e002c016802f09ee0064021402b8a42003200ec00d0016049c01d8707003a00aa01ac00d001600ec413402b80021ad2006c11100171474006400980160022014c0ef0011000601f8000804f039c00040258f7a0002011c0a50011008604e8008803f0c2c010401380260bfa00ac409000100360008021080e12b436c800d007a1c9a006c001125600b428d800d0d421b642038023004a081400a86f50a16007c072402580120004016850b0462157403c80b8804700240eb8024801b0004010851b125600b401786d9080e003401187f70a160d6427b80330072006438f40238012007428d87270a1608c4090836d004500360108001080e12b40138333001a1302013c00903ae1c9c012c50b014100860278013804a00840094025807623f428e806a804300ec1c3851f00d5002601280090a26009c0108008804f146c012c03b00f6049a004c0010156014c3978407095a198c00b86d90a221cc4016803300d600bc027824706b213dc01c80190011005e28580168033000415b808a802b22c40004013806600b4017806d052602040c4400f8922126401885f080030194000400b8702012c167800a800f071c016802f024e075c4d6807b01de034427b85b70876010c3dd805f0b1a02f4175855901bd000600a80070026003c0938001003226b403d802b003f04d40904019802a004c016802f001e049c0eb89ad00f613dc0138042802b003c1c34007802600b4017800f024e000403b8015135a01ec27b816b000e01fc09e80b2802b00640078773002a0d8c093807b002601dc00f804900ae011c2fe833104421dfa00ac097002723f4007c0150002003c03380c1005a00bc00c8147027200dc28f850f00d2009c17f8012802b000400780c100ee0064033802d005e007c024805d00a2011c13b827304d601cc11082e505fa17c400a850f025a068421c4015863a013c350872708260ccc0fd400f8032030406d86d901820004024805d0a1600dc08d8055002a24840b6807305fa0102002c1df00f10006000802900b60134019800f009200ac01386a5025a009401a800500e2007202dc00f11f9016602f81b705d100060078127009a1c1c014801f009200042ca80ec800301240078127003219d438380010ee6007c02d877e809b003c4d64027805a0b4c02f82e901f6) (q (ReplayFast.packedGroup 1 0x7bc2c68537004a053c089813503b6083c01180210032003c009849c800f002c006803b0002000c002802b002a001c41340058016005c015803b0002) (ReplayFast.packedGroup 0 0x280070242003400580170076041c3ce802b0066006c0008003024e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2486805 : (runProg 6 (evenMask 217) (s2486805,get4 s2486805 0) p2486805).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h56 h58 h64 h74 h82 h94 h96 h100 h108 h120 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u94 (R u82 (R u74 Z1331 74) 82) 94)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2486805 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1375,(R u56 Z2648 56),Z3858⟩,⟨(R (R u74 (R Z491 u66 66) 74) u90 90),(R Z1735 u36 36),(R u57 Z2926 57),Z3964⟩,⟨(R u71 Z746 71),Z2117,(R (R Z3259 u123 123) u128 128),Z4043⟩,⟨Z1021,Z2371,Z3525,Z4145⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1447,(R u100 Z2687 100),Z3900⟩,⟨Z525,(R (R u100 Z1866 100) u108 108),(R u121 Z2974 121),(R Z3984 u96 96)⟩,⟨Z788,Z2194,(R u64 (R u56 Z3284 56) 64),(R Z4068 u96 96)⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2434,Z3615,Z4167⟩⟩,⟨⟨Z289,Z1553,(R u56 Z2764 56),Z3925⟩,⟨(R Z597 u108 108),(R u37 Z1912 37),(R (R Z3076 u28 28) u58 58),Z4004⟩,⟨(R u82 Z894 82),Z2242,Z3352,Z4092⟩,⟨(R u56 Z1191 56),(R u121 Z2519 121),Z3670,(R u56 Z1191 56)⟩⟩,⟨⟨(R u71 Z370 71),(R u64 Z1615 64),(R u56 Z2813 56),Z3944⟩,⟨(R u94 (R u74 Z684 74) 94),Z2052,(R u121 Z3137 121),(R Z4024 u90 90)⟩,⟨Z945,Z2341,Z3433,Z4127⟩,⟨(R u121 Z1280 121),Z2594,Z3778,(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1390 u123 123),(R u56 Z2654 56),Z3864⟩,⟨Z497,(R Z1763 u66 66),(R u121 Z2931 121),Z3971⟩,⟨Z758,(R (R Z2141 u10 10) u58 58),(R u64 Z3268 64),Z4048⟩,⟨Z1034,Z2380,Z3564,Z4150⟩⟩,⟨⟨Z158,(R u94 Z1474 94),(R Z2695 u120 120),(R Z3904 u90 90)⟩,⟨Z540,(R (R u100 Z1870 100) u108 108),(R u121 Z2980 121),Z3989⟩,⟨Z799,(R (R Z2219 u108 108) u123 123),Z3321,(R Z4072 u96 96)⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2465,Z3620,(R u94 (R u82 Z1120 82) 94)⟩⟩,⟨⟨(R u71 Z330 71),Z1558,Z2784,Z3930⟩,⟨Z606,(R u101 Z1937 101),(R (R (R Z3101 u108 108) u123 123) u128 128),Z4010⟩,⟨(R (R u82 (R Z914 u66 66) 82) u90 90),(R u37 Z2278 37),Z3372,Z4098⟩,⟨(R u56 Z1197 56),(R u121 Z2532 121),Z3715,(R u56 Z1197 56)⟩⟩,⟨⟨(R Z410 u10 10),(R u37 (R u1 Z1672 1) 37),(R Z2855 u120 120),Z3949⟩,⟨(R u7 Z710 7),(R u57 Z2070 57),(R u121 Z3144 121),(R Z4028 u90 90)⟩,⟨Z952,Z2348,Z3446,Z4131⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),Z2618,Z3784,(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1428,Z2662,Z3875⟩,⟨Z505,(R u100 Z1799 100),(R u121 Z2939 121),Z3975⟩,⟨Z770,(R u74 Z2152 74),(R u64 (R u56 Z3275 56) 64),Z4058⟩,⟨(R Z1049 u5 5),Z2411,Z3570,Z4155⟩⟩,⟨⟨(R u100 Z185 100),(R u94 Z1534 94),(R u101 Z2732 101),(R Z3909 u96 96)⟩,⟨Z564,(R u101 Z1892 101),(R u57 Z3003 57),Z3993⟩,⟨(R u82 (R u65 Z840 65) 82),Z2224,Z3328,(R Z4077 u96 96)⟩,⟨(R u7 Z1146 7),(R (R Z2486 u108 108) u128 128),Z3641,(R u7 Z1146 7)⟩⟩,⟨⟨(R u7 Z336 7),Z1566,Z2799,Z3936⟩,⟨(R Z621 u5 5),(R u37 (R u7 Z1974 7) 37),Z3105,Z4015⟩,⟨Z919,(R u101 Z2313 101),Z3385,Z4102⟩,⟨(R u57 Z1239 57),(R (R Z2563 u18 18) u58 58),Z3732,(R u57 Z1239 57)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R u101 (R u65 Z1698 65) 101),(R u56 Z2882 56),Z3954⟩,⟨(R u7 Z722 7),(R u57 Z2083 57),(R u94 Z3202 94),(R Z4033 u90 90)⟩,⟨Z966,Z2359,Z3498,Z4135⟩,⟨Z1341,Z2632,Z3823,Z1341⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1441 u90 90) u96 96),Z2677,Z3895⟩,⟨Z515,(R u100 Z1854 100),(R u121 Z2943 121),Z3980⟩,⟨Z775,Z2179,(R u64 Z3280 64),Z4063⟩,⟨Z1076,Z2418,Z3589,Z4160⟩⟩,⟨⟨Z261,(R (R u94 (R Z1547 u90 90) 94) u96 96),Z2748,Z3921⟩,⟨(R (R Z572 u10 10) u28 28),(R u101 (R Z1904 u69 69) 101),(R u57 Z3013 57),Z3998⟩,⟨(R u65 Z849 65),Z2230,Z3337,Z4087⟩,⟨(R u71 Z1171 71),(R u57 Z2493 57),Z3661,(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z365 71),Z1595,Z2806,Z3940⟩,⟨Z667,(R u101 (R u71 Z2000 71) 101),(R u57 Z3124 57),(R (R Z4019 u90 90) u96 96)⟩,⟨Z926,Z2329,Z3408,Z4118⟩,⟨(R u57 Z1248 57),Z2579,Z3756,(R u57 Z1248 57)⟩⟩,⟨⟨(R u74 Z470 74),Z1729,(R u57 Z2922 57),Z3959⟩,⟨(R u71 Z739 71),(R u121 Z2102 121),Z3211,Z4039⟩,⟨(R (R Z996 u18 18) u28 28),Z2367,Z3509,Z4140⟩,⟨(R Z1364 u28 28),(R Z2644 u123 123),Z3833,(R Z1364 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1379,Z2649,Z3859⟩,⟨Z493,(R u100 Z1749 100),(R u57 Z2927 57),(R Z3965 u96 96)⟩,⟨(R u71 Z748 71),Z2119,(R (R Z3260 u123 123) u128 128),Z4044⟩,⟨Z1023,Z2372,Z3530,Z4146⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1468 u30 30),Z2688,Z3901⟩,⟨Z526,(R u100 Z1867 100),(R u121 Z2975 121),Z3985⟩,⟨Z791,Z2196,Z3317,(R Z4069 u96 96)⟩,⟨(R u94 Z1110 94),Z2435,Z3616,(R u94 Z1110 94)⟩⟩,⟨⟨Z293,Z1554,(R u56 Z2765 56),Z3926⟩,⟨Z599,(R u101 Z1932 101),Z3093,Z4007⟩,⟨(R u82 Z897 82),(R Z2244 u36 36),Z3353,Z4093⟩,⟨Z1193,(R u121 Z2523 121),Z3708,Z1193⟩⟩,⟨⟨Z386,(R u64 Z1616 64),Z2843,(R Z3945 u96 96)⟩,⟨(R u94 (R u74 Z690 74) 94),(R u100 Z2055 100),(R u121 Z3138 121),(R Z4025 u90 90)⟩,⟨Z947,Z2342,Z3434,Z4128⟩,⟨(R Z1282 u90 90),Z2615,Z3780,(R Z1282 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1391 u123 123),Z2656,Z3866⟩,⟨Z499,Z1765,(R u121 Z2932 121),Z3972⟩,⟨Z759,(R (R Z2142 u10 10) u58 58),(R u64 (R u56 Z3269 56) 64),Z4049⟩,⟨Z1038,Z2382,Z3566,Z4151⟩⟩,⟨⟨(R Z163 u36 36),(R u94 Z1475 94),Z2700,Z3905⟩,⟨Z541,(R u37 (R Z1888 u5 5) 37),(R u57 Z3000 57),Z3990⟩,⟨Z802,(R (R Z2220 u108 108) u123 123),Z3322,(R Z4073 u96 96)⟩,⟨(R u7 Z1132 7),(R (R Z2482 u108 108) u128 128),Z3632,(R u7 Z1132 7)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1559,Z2788,Z3933⟩,⟨Z609,Z1957,(R (R Z3102 u108 108) u123 123),Z4011⟩,⟨(R (R u82 (R Z915 u66 66) 82) u90 90),(R u37 Z2285 37),Z3373,Z4099⟩,⟨(R u56 Z1200 56),Z2541,Z3716,(R u56 Z1200 56)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R u37 (R u1 Z1677 1) 37),(R u64 (R u56 Z2861 56) 64),Z3951⟩,⟨(R u7 Z713 7),(R u57 Z2074 57),Z3158,(R Z4029 u90 90)⟩,⟨Z958,Z2353,Z3456,Z4132⟩,⟨(R (R (R (R Z1312 u10 10) u18 18) u28 28) u58 58),Z2619,Z3786,(R (R (R (R Z1312 u10 10) u18 18) u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1429,(R u56 Z2665 56),Z3876⟩,⟨Z506,Z1817,(R u121 Z2940 121),Z3977⟩,⟨Z771,(R u74 Z2161 74),(R u64 Z3277 64),Z4059⟩,⟨Z1053,Z2412,Z3572,Z4156⟩⟩,⟨⟨(R u100 Z186 100),(R u94 Z1535 94),(R u101 Z2736 101),(R Z3910 u96 96)⟩,⟨(R (R Z567 u10 10) u28 28),(R u101 Z1898 101),(R u57 Z3010 57),Z3994⟩,⟨(R u82 (R u65 Z843 65) 82),Z2226,Z3331,(R Z4078 u96 96)⟩,⟨(R u71 Z1163 71),(R (R Z2487 u108 108) u128 128),Z3644,(R u71 Z1163 71)⟩⟩,⟨⟨(R u7 Z338 7),Z1579,(R Z2801 u120 120),Z3937⟩,⟨(R Z646 u69 69),(R u101 (R u71 Z1988 71) 101),(R u57 Z3112 57),Z4016⟩,⟨Z921,(R u101 Z2317 101),Z3386,Z4114⟩,⟨(R u57 Z1242 57),(R (R Z2565 u18 18) u58 58),Z3733,(R u57 Z1242 57)⟩⟩,⟨⟨(R u65 Z424 65),(R u101 (R u65 Z1703 65) 101),(R u57 Z2919 57),Z3955⟩,⟨(R u7 Z723 7),(R u121 Z2093 121),(R u94 Z3203 94),Z4034⟩,⟨Z970,Z2361,Z3500,Z4137⟩,⟨Z1358,Z2633,Z3829,Z1358⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1442 u90 90) u96 96),(R u100 Z2681 100),Z3896⟩,⟨Z519,(R u100 Z1860 100),(R u121 Z2944 121),(R Z3981 u90 90)⟩,⟨Z777,Z2191,(R u64 (R u56 Z3281 56) 64),Z4064⟩,⟨(R (R Z1098 u18 18) u30 30),Z2420,Z3610,Z4161⟩⟩,⟨⟨Z264,(R (R u94 (R Z1548 u90 90) 94) u96 96),Z2753,Z3922⟩,⟨Z580,Z1905,(R u57 Z3014 57),(R Z3999 u90 90)⟩,⟨(R u65 Z853 65),Z2233,Z3339,Z4088⟩,⟨(R u71 Z1172 71),(R u57 Z2497 57),Z3663,(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z367 71),Z1597,(R u56 Z2807 56),Z3941⟩,⟨(R (R Z675 u10 10) u30 30),Z2011,Z3129,(R Z4020 u90 90)⟩,⟨Z932,Z2330,Z3425,Z4120⟩,⟨(R u121 Z1274 121),(R u82 Z2580 82),Z3763,(R u121 Z1274 121)⟩⟩,⟨⟨(R u74 Z473 74),Z1730,(R u57 Z2923 57),Z3960⟩,⟨(R u71 Z740 71),(R u121 Z2106 121),Z3253,Z4040⟩,⟨Z1004,Z2368,Z3512,Z4141⟩,⟨(R Z1365 u28 28),(R Z2645 u123 123),Z3835,(R Z1365 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1384,Z2651,Z3861⟩,⟨Z494,(R u100 Z1750 100),(R u57 Z2928 57),Z3967⟩,⟨(R u71 Z749 71),Z2128,(R Z3263 u123 123),Z4045⟩,⟨Z1025,Z2374,Z3531,Z4147⟩⟩,⟨⟨Z141,(R Z1469 u30 30),(R u100 Z2689 100),Z3902⟩,⟨Z529,(R (R u100 Z1868 100) u108 108),(R u121 Z2977 121),Z3986⟩,⟨Z795,Z2207,Z3318,(R Z4070 u96 96)⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2439,Z3617,(R u94 (R u82 Z1113 82) 94)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1555,(R u56 Z2766 56),Z3928⟩,⟨Z602,(R u101 Z1934 101),(R (R (R Z3099 u108 108) u123 123) u128 128),Z4008⟩,⟨(R u82 Z903 82),(R Z2248 u36 36),Z3357,Z4094⟩,⟨Z1194,(R u121 Z2525 121),Z3710,Z1194⟩⟩,⟨⟨Z387,(R (R Z1627 u28 28) u30 30),Z2847,Z3946⟩,⟨(R u94 (R u74 Z697 74) 94),Z2064,(R u121 Z3142 121),(R Z4026 u90 90)⟩,⟨Z948,Z2346,Z3437,Z4129⟩,⟨(R (R (R (R Z1309 u10 10) u18 18) u28 28) u30 30),Z2616,Z3782,(R (R (R (R Z1309 u10 10) u18 18) u28 28) u30 30)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z1392 u123 123),(R u56 Z2658 56),Z3868⟩,⟨Z500,(R Z1787 u36 36),(R u121 Z2933 121),Z3973⟩,⟨Z761,(R (R Z2143 u10 10) u58 58),(R u64 (R u56 Z3272 56) 64),(R Z4050 u96 96)⟩,⟨Z1041,Z2406,Z3568,Z4152⟩⟩,⟨⟨(R Z164 u36 36),(R u94 Z1476 94),(R u37 Z2719 37),Z3906⟩,⟨Z546,(R u101 Z1890 101),(R u57 Z3001 57),Z3991⟩,⟨(R Z805 u96 96),(R (R Z2221 u108 108) u123 123),Z3324,(R Z4074 u96 96)⟩,⟨(R u7 Z1137 7),(R (R Z2484 u108 108) u128 128),Z3633,(R u7 Z1137 7)⟩⟩,⟨⟨Z334,Z1564,Z2796,Z3934⟩,⟨Z612,(R u37 (R u7 Z1971 7) 37),(R (R (R Z3103 u108 108) u123 123) u128 128),Z4012⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),Z2299,Z3382,Z4100⟩,⟨(R u56 Z1202 56),Z2547,Z3724,(R u56 Z1202 56)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R u37 (R u1 Z1678 1) 37),(R u56 Z2863 56),Z3952⟩,⟨(R u7 Z716 7),(R u57 Z2076 57),(R (R Z3183 u30 30) u58 58),(R Z4031 u90 90)⟩,⟨Z961,Z2356,Z3462,Z4133⟩,⟨(R (R (R (R Z1313 u10 10) u18 18) u30 30) u58 58),Z2626,Z3789,(R (R (R (R Z1313 u10 10) u18 18) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1430,Z2675,Z3877⟩,⟨Z509,(R u100 Z1845 100),(R u121 Z2941 121),Z3978⟩,⟨Z772,(R Z2164 u108 108),(R u64 (R u56 Z3278 56) 64),Z4060⟩,⟨(R Z1070 u69 69),Z2414,Z3574,Z4157⟩⟩,⟨⟨(R u100 Z187 100),(R u94 Z1536 94),(R u101 Z2738 101),Z3914⟩,⟨(R (R Z569 u10 10) u28 28),(R u101 Z1899 101),(R u57 Z3011 57),Z3996⟩,⟨(R u82 (R u65 Z845 65) 82),Z2227,Z3333,Z4085⟩,⟨(R u71 Z1167 71),Z2488,Z3645,(R u71 Z1167 71)⟩⟩,⟨⟨(R u7 Z339 7),Z1592,(R Z2802 u120 120),Z3938⟩,⟨(R Z647 u69 69),(R u101 (R u71 Z1997 71) 101),(R u57 Z3118 57),(R Z4017 u90 90)⟩,⟨Z922,(R u101 Z2320 101),Z3390,Z4115⟩,⟨(R u57 Z1244 57),(R (R Z2567 u18 18) u58 58),Z3746,(R u57 Z1244 57)⟩⟩,⟨⟨(R u65 Z431 65),(R u101 (R u65 Z1704 65) 101),(R u57 Z2920 57),Z3957⟩,⟨(R u7 Z725 7),(R u121 Z2096 121),(R u94 Z3204 94),(R Z4035 u96 96)⟩,⟨(R (R Z992 u18 18) u28 28),Z2365,Z3505,Z4138⟩,⟨Z1361,(R Z2641 u123 123),Z3830,Z1361⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z1443 u90 90) u96 96),Z2682,Z3898⟩,⟨Z522,(R u100 Z1863 100),(R (R u121 Z2945 121) u123 123),Z3982⟩,⟨Z780,Z2192,(R u64 (R u56 Z3282 56) 64),(R Z4065 u96 96)⟩,⟨(R (R Z1102 u18 18) u30 30),Z2427,Z3613,Z4165⟩⟩,⟨⟨(R Z269 u5 5),(R (R u94 (R Z1549 u90 90) 94) u96 96),(R u56 Z2754 56),Z3923⟩,⟨(R u74 Z583 74),(R u37 Z1910 37),(R u57 Z3015 57),Z4000⟩,⟨(R u65 Z854 65),Z2236,Z3341,Z4089⟩,⟨(R u71 Z1174 71),(R u57 Z2503 57),Z3665,(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z368 71),Z1598,(R u56 Z2810 56),(R Z3942 u90 90)⟩,⟨(R (R Z677 u10 10) u30 30),(R u100 Z2048 100),(R u121 Z3132 121),(R Z4021 u90 90)⟩,⟨Z935,Z2335,Z3427,Z4122⟩,⟨(R u121 Z1276 121),(R u82 Z2587 82),Z3775,(R u121 Z1276 121)⟩⟩,⟨⟨(R u74 Z479 74),Z1732,(R u57 Z2924 57),(R Z3962 u90 90)⟩,⟨(R u71 Z742 71),(R u121 Z2109 121),Z3257,Z4041⟩,⟨Z1005,Z2369,Z3515,Z4142⟩,⟨Z1372,(R Z2646 u123 123),Z3841,Z1372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z1389 u123 123),(R u56 Z2652 56),Z3862⟩,⟨Z496,(R u100 Z1752 100),(R (R u57 Z2929 57) u58 58),Z3970⟩,⟨(R u71 Z751 71),(R (R Z2140 u10 10) u58 58),(R u64 (R u56 Z3266 56) 64),Z4047⟩,⟨Z1032,Z2375,Z3563,Z4148⟩⟩,⟨⟨Z155,(R Z1470 u30 30),(R u100 Z2693 100),(R Z3903 u90 90)⟩,⟨Z535,(R (R u100 Z1869 100) u108 108),(R u121 Z2978 121),Z3988⟩,⟨Z797,(R (R Z2217 u108 108) u123 123),Z3319,(R Z4071 u96 96)⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2463,Z3619,(R u94 (R u82 Z1119 82) 94)⟩⟩,⟨⟨(R u71 Z321 71),Z1556,Z2772,Z3929⟩,⟨Z605,(R u101 Z1936 101),(R (R Z3100 u123 123) u128 128),Z4009⟩,⟨(R (R u82 (R Z911 u66 66) 82) u90 90),Z2276,Z3359,Z4097⟩,⟨(R u56 Z1195 56),(R u121 Z2529 121),Z3713,(R u56 Z1195 56)⟩⟩,⟨⟨(R u1 Z398 1),(R u37 (R u1 Z1666 1) 37),Z2850,Z3947⟩,⟨Z705,(R u57 Z2067 57),(R u121 Z3143 121),(R Z4027 u90 90)⟩,⟨Z950,Z2347,Z3439,Z4130⟩,⟨(R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58),Z2617,Z3783,(R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z1393 u123 123),(R u56 Z2660 56),Z3870⟩,⟨Z503,(R Z1788 u36 36),(R u121 Z2934 121),Z3974⟩,⟨Z764,(R u74 Z2150 74),(R u64 (R u56 Z3273 56) 64),Z4054⟩,⟨(R Z1046 u5 5),Z2409,Z3569,Z4153⟩⟩,⟨⟨Z184,Z1499,(R u101 Z2729 101),Z3907⟩,⟨Z551,(R u101 Z1891 101),(R u57 Z3002 57),Z3992⟩,⟨(R u1 Z823 1),(R Z2222 u123 123),Z3327,(R Z4076 u96 96)⟩,⟨(R u7 Z1141 7),(R Z2485 u128 128),Z3635,(R u7 Z1141 7)⟩⟩,⟨⟨(R u7 Z335 7),Z1565,Z2797,Z3935⟩,⟨Z615,(R u37 (R u7 Z1973 7) 37),(R (R Z3104 u108 108) u128 128),Z4014⟩,⟨Z917,(R u101 Z2304 101),Z3384,Z4101⟩,⟨Z1220,(R Z2562 u58 58),Z3726,Z1220⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R u101 (R u65 Z1692 65) 101),(R u64 (R u56 Z2874 56) 64),Z3953⟩,⟨(R u7 Z719 7),(R u57 Z2080 57),(R u94 Z3193 94),(R Z4032 u90 90)⟩,⟨Z964,Z2358,Z3469,Z4134⟩,⟨(R (R (R (R (R Z1314 u10 10) u18 18) u28 28) u30 30) u58 58),Z2630,Z3792,(R (R (R (R (R Z1314 u10 10) u18 18) u28 28) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1440,(R u100 Z2676 100),Z3881⟩,⟨Z512,(R u100 Z1850 100),(R u121 Z2942 121),Z3979⟩,⟨Z774,Z2170,(R u64 (R u56 Z3279 56) 64),Z4062⟩,⟨(R Z1072 u69 69),Z2415,Z3577,Z4159⟩⟩,⟨⟨(R Z188 u66 66),(R u94 Z1546 94),(R u101 Z2742 101),Z3920⟩,⟨(R (R Z570 u10 10) u28 28),(R u101 Z1901 101),(R u57 Z3012 57),Z3997⟩,⟨(R u82 (R u65 Z847 65) 82),Z2229,Z3335,Z4086⟩,⟨(R u71 Z1169 71),(R u57 Z2490 57),Z3651,(R u71 Z1169 71)⟩⟩,⟨⟨(R u7 Z340 7),Z1594,(R Z2805 u120 120),Z3939⟩,⟨Z652,(R u101 (R u71 Z1999 71) 101),(R u57 Z3123 57),(R Z4018 u90 90)⟩,⟨Z924,Z2325,Z3401,Z4116⟩,⟨(R u57 Z1245 57),(R u82 Z2577 82),Z3752,(R u57 Z1245 57)⟩⟩,⟨⟨(R u74 Z467 74),Z1712,(R u57 Z2921 57),Z3958⟩,⟨Z728,(R u121 Z2100 121),(R Z3205 u128 128),Z4037⟩,⟨(R (R Z994 u18 18) u28 28),Z2366,Z3508,Z4139⟩,⟨(R Z1363 u28 28),(R Z2642 u123 123),Z3832,(R Z1363 u28 28)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z1446 u90 90) u96 96),(R u100 Z2683 100),Z3899⟩,⟨Z523,(R (R u100 Z1865 100) u108 108),(R u121 Z2973 121),Z3983⟩,⟨Z782,Z2193,(R u64 Z3283 64),(R Z4066 u96 96)⟩,⟨(R u94 Z1104 94),Z2430,Z3614,Z4166⟩⟩,⟨⟨(R Z270 u5 5),(R (R u94 (R Z1552 u90 90) 94) u96 96),Z2760,Z3924⟩,⟨(R u74 Z584 74),(R u37 Z1911 37),Z3052,(R Z4002 u96 96)⟩,⟨(R u82 Z891 82),Z2239,Z3351,Z4090⟩,⟨(R u71 Z1175 71),(R u121 Z2516 121),Z3666,(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z369 71),(R Z1600 u96 96),(R u56 Z2811 56),Z3943⟩,⟨(R (R Z678 u10 10) u30 30),(R u100 Z2050 100),(R u121 Z3136 121),(R Z4023 u90 90)⟩,⟨Z943,Z2336,Z3432,Z4126⟩,⟨(R u121 Z1277 121),Z2588,Z3776,(R u121 Z1277 121)⟩⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u90 90),(R Z1734 u36 36),(R u57 Z2925 57),Z3963⟩,⟨(R u71 Z745 71),Z2112,(R (R Z3258 u123 123) u128 128),Z4042⟩,⟨(R u82 Z1011 82),Z2370,Z3519,Z4144⟩,⟨Z1373,Z2647,Z3854,Z1373⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2486805 ok2486805)
