import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2288038 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3293515) (lf 548869) (lf 548869)) (lf 88521357631641) (lf 35738221912093) (lf 6913024035)) (node (node (lf 6198790635083801870468) (lf 10201096216) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 127005338443943) (lf 56630687899719) (lf 16040960235)) (node (node (lf 10134659219) (lf 109963377180726) (lf 10134659219) (lf 10134659219)) (lf 3984766962290204639244) (lf 1712335) (lf 132507191877809)) (node (node (lf 1269787) (lf 1695828) (lf 1269787) (lf 1269787)) (lf 132503030833297) (lf 14899962010) (lf 3227913))) (node (node (node (lf 1089541) (lf 3309935) (lf 1089541) (lf 1089541)) (lf 8264866511433774596240) (lf 69823216705591) (lf 495453140528414790)) (node (node (lf 918820095555379332) (lf 105563585773596) (lf 918820095555379332) (lf 918820095555379332)) (lf 57727649128457) (lf 468418346611163144) (lf 892973)) (node (node (lf 10537345173) (lf 12482936890) (lf 10537345173) (lf 10537345173)) (lf 3288719403) (lf 132505178579089) (lf 1040507)) (node (node (lf 1286173) (lf 16107044948) (lf 1286173) (lf 1286173)) (lf 1351829) (lf 1826911) (lf 3195163))) (node (node (node (lf 13221798021) (lf 12483354682) (lf 13221798021) (lf 13221798021)) (lf 1351717) (lf 2398355985748246003744) (lf 7047274537)) (node (node (lf 1433735) (lf 105564391079976) (lf 1433735) (lf 1433735)) (lf 1400875) (lf 876635) (lf 61030076833839)) (node (node (lf 87421443301523) (lf 131954281152576) (lf 87421443301523) (lf 87421443301523)) (lf 1071953480082866342) (lf 46734747664404) (lf 69827243532351)) (node (node (lf 2214846491) (lf 139654083887216) (lf 2214846491) (lf 2214846491)) (lf 12282282134) (lf 140202833862871) (lf 3244331))) (node (node (node (lf 22541666230281) (lf 15033171975) (lf 22541666230281) (lf 22541666230281)) (lf 774711505958748292) (lf 680003) (lf 132506789404873)) (node (node (lf 11879456909) (lf 11543273516) (lf 11879456909) (lf 11879456909)) (lf 1053937981860438178) (lf 5436448781) (lf 9372022478413690945710)) (node (node (lf 18143619751945) (lf 16107044931) (lf 18143619751945) (lf 18143619751945)) (lf 62125695639569) (lf 122060220711062) (lf 141304291786976)) (node (lf 999887088878043286) (lf 33539064487979) (lf 123710025179297) (lf 3211583)))) (node (node (node (node (lf 548899) (lf 3244369) (lf 548899) (lf 548899)) (lf 123705863954585) (lf 11658630518499585654812) (lf 6644342821)) (node (node (lf 7379454317793767399558) (lf 13892780056) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 127005875298467) (lf 127008023060679) (lf 1941613)) (node (node (lf 1220629) (lf 117659958689846) (lf 1220629) (lf 1220629)) (lf 95119232770189) (lf 1712209) (lf 9445818464107210014896)) (node (node (lf 87421711769747) (lf 15034081376) (lf 87421711769747) (lf 87421711769747)) (lf 132504104607889) (lf 6107602973) (lf 3162383))) (node (node (node (lf 2483134469) (lf 3219847) (lf 2483134469) (lf 2483134469)) (lf 2617548835) (lf 69823216672799) (lf 131407277777095)) (node (node (lf 385041) (lf 10469629980) (lf 385041) (lf 385041)) (lf 3837174995301750325256) (lf 128107668971721) (lf 131957302051020)) (node (node (lf 1237015) (lf 131953878499386) (lf 1237015) (lf 1237015)) (lf 3154468903) (lf 132506252353681) (lf 8523833451)) (node (node (lf 2213753419977885646860) (lf 126458199326806) (lf 2213753419977885646860) (lf 2213753419977885646860)) (lf 34638307680295) (lf 69825498701911) (lf 3178785))) (node (node (node (lf 188423) (lf 1597447) (lf 188423) (lf 188423)) (lf 24741763391493) (lf 292768064398032928) (lf 66527500754985)) (node (node (lf 927837191354318982) (lf 11274936360) (lf 927837191354318982) (lf 927837191354318982)) (lf 10994736874783114616866) (lf 1794253) (lf 110621361578709332567638062)) (node (node (lf 118208171548823) (lf 13423370312) (lf 118208171548823) (lf 118208171548823)) (lf 62125695688749) (lf 52232641372183) (lf 69827176415294)) (node (lf 2080595991) (lf 66524816023607) (lf 122610245099679) (lf 3178801))) (node (node (node (lf 79791760533807327459983364) (lf 16107044871) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 30239724216359) (lf 1613893) (lf 131957033582792)) (node (node (lf 14026940553) (lf 13892943916) (lf 14026940553) (lf 14026940553)) (lf 59926672416811) (lf 14027432133) (lf 62129856716849)) (node (node (lf 252219172996677640) (lf 17046683715) (lf 252219172996677640) (lf 252219172996677640)) (lf 91882494649641645491191824) (lf 123709622395033) (lf 3162371)) (node (lf 53328528793625) (lf 4501275802401721630746) (lf 141302345441441) (lf 3350935)))) (node (node (node (node (lf 1335429) (lf 3277149) (lf 1335429) (lf 1335429)) (lf 123705863938201) (lf 69823350956091) (lf 57181181870116)) (node (node (lf 95117487743109) (lf 126454038577176) (lf 95117487743109) (lf 95117487743109)) (lf 8486322021408760414342) (lf 1646665) (lf 7315742765)) (node (node (lf 46731190542357) (lf 12214796342) (lf 46731190542357) (lf 46731190542357)) (lf 130303739076749) (lf 62128917192721) (lf 9445818463007429755056)) (node (node (lf 120407060603027) (lf 16107823216) (lf 120407060603027) (lf 120407060603027)) (lf 8855301943827497287824) (lf 6510256157) (lf 3293455))) (node (node (node (lf 10000343173) (lf 10470088732) (lf 10000343173) (lf 10000343173)) (lf 3422871587) (lf 96114251522628260181950494) (lf 130857454854310)) (node (node (lf 647199) (lf 123155772080156) (lf 647199) (lf 647199)) (lf 128104447402149) (lf 8560226109437932765320) (lf 1957999)) (node (node (lf 30238650343447) (lf 13087801408) (lf 30238650343447) (lf 30238650343447)) (lf 7449468967) (lf 5704933395) (lf 8255135803)) (node (node (lf 88521223348365) (lf 126458870415456) (lf 88521223348365) (lf 88521223348365)) (lf 279253966913945638) (lf 52232909938719) (lf 3178789))) (node (node (node (lf 1237127) (lf 13422878792) (lf 1237127) (lf 1237127)) (lf 10773096719422698307588) (lf 17181450416) (lf 7584161833)) (node (node (lf 2214731785) (lf 123156577386536) (lf 2214731785) (lf 2214731785)) (lf 102816082665643) (lf 1794243) (lf 132507192090799)) (node (node (lf 118209782210711) (lf 688195) (lf 118209782210711) (lf 118209782210711)) (lf 35737416605737) (lf 51682885550102) (lf 17181958382)) (node (lf 6375596055) (lf 35737953443865) (lf 9371954918371161129118) (lf 3195187))) (node (node (node (lf 110510650499205) (lf 17046683655) (lf 110510650499205) (lf 110510650499205)) (lf 56628540203047) (lf 5704884293) (lf 1925227)) (node (node (lf 7674638256168252833928) (lf 126455380754476) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 59926672416805) (lf 13758931085) (lf 508967238281003056)) (node (node (lf 119307817394327) (lf 13422461000) (lf 119307817394327) (lf 119307817394327)) (lf 106114751783081) (lf 123159866572952) (lf 3227907)) (node (lf 35736342732817) (lf 12550750362) (lf 1153045214564909216) (lf 3293509)))) (node (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (lf 106113677861009) (lf 69823350956079) (lf 61029942616135)) (node (node (lf 95118293049477) (lf 92369446043676) (lf 95118293049477) (lf 95118293049477)) (lf 22542605918217) (lf 44535120437257) (lf 7584194605)) (node (node (lf 86321931657363) (lf 13087752250) (lf 86321931657363) (lf 86321931657363)) (lf 1062946280693907596) (lf 123709085556937) (lf 811091)) (node (node (lf 120409073868947) (lf 17047347326) (lf 120409073868947) (lf 120409073868947)) (lf 3691405331) (lf 5704884253) (lf 3211543))) (node (node (node (lf 11074117765) (lf 11543830572) (lf 11074117765) (lf 11074117765)) (lf 11208532131) (lf 35738356260897) (lf 1908841)) (node (node (lf 1302673) (lf 139648446742556) (lf 1302673) (lf 1302673)) (lf 8560081976655523119240) (lf 647245) (lf 69826572574823)) (node (node (lf 47832447049751) (lf 12885590080) (lf 47832447049751) (lf 47832447049751)) (lf 16040468655) (lf 5704933445) (lf 892989)) (node (node (lf 87971467575436) (lf 131956831289446) (lf 87971467575436) (lf 87971467575436)) (lf 12282282134) (lf 105785658228184424664121374) (lf 3227943))) (node (node (node (lf 22541129293829) (lf 688135) (lf 22541129293829) (lf 22541129293829)) (lf 11611218085) (lf 140750441808032) (lf 66528037642313)) (node (node (lf 5436088337) (lf 139649252048936) (lf 5436088337) (lf 5436088337)) (lf 129205167038635) (lf 1679437) (lf 140203773485287)) (node (node (lf 1253401) (lf 15033172035) (lf 1253401) (lf 1253401)) (lf 62126769446957) (lf 999917878962077846) (lf 141304358904033)) (node (lf 10805829783) (lf 1531963) (lf 6510338081) (lf 3244349))) (node (node (node (lf 92919001391241) (lf 94568200896536) (lf 92919001391241) (lf 92919001391241)) (lf 96218610196643) (lf 112163609419970) (lf 7449960547)) (node (node (lf 1812127763) (lf 102266795671606) (lf 1812127763) (lf 1812127763)) (lf 3984766962290204688420) (lf 663631) (lf 141303419363565)) (node (node (lf 972865490711134356) (lf 131954818023496) (lf 972865490711134356) (lf 972865490711134356)) (lf 97318390276241) (lf 1007707) (lf 3326211)) (node (lf 53330676293657) (lf 35738222026781) (lf 843875) (lf 3162443))))) (node (node (node (node (node (lf 286727) (lf 3342667) (lf 286727) (lf 286727)) (lf 106113677910173) (lf 4362575917) (lf 7181459491)) (node (node (lf 7379382255801213173892) (lf 13087473688) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 127005875314855) (lf 98530627489893313900199942) (lf 15906726059)) (node (node (lf 10403094675) (lf 12214460470) (lf 10403094675) (lf 10403094675)) (lf 97318390292645) (lf 1695943) (lf 141303419347177)) (node (node (lf 32437673615379) (lf 14362001487) (lf 32437673615379) (lf 32437673615379)) (lf 106114751733905) (lf 6510305365) (lf 3326217))) (node (node (node (lf 1409359877) (lf 3342703) (lf 1409359877) (lf 1409359877)) (lf 8265006124671624773776) (lf 69823216705583) (lf 495453140528414758)) (node (node (lf 918828891648401540) (lf 10469531676) (lf 918828891648401540) (lf 918828891648401540)) (lf 3837174995301750325284) (lf 468418346611146760) (lf 7315497005)) (node (node (lf 10268876933) (lf 117660227125306) (lf 10268876933) (lf 10268876933)) (lf 3288719399) (lf 132506252353737) (lf 1007723)) (node (node (lf 2214830107) (lf 983124) (lf 2214830107) (lf 2214830107)) (lf 1343636) (lf 53332690034775) (lf 3244315))) (node (node (node (lf 7231862348606289805445) (lf 12885426183) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 24741763391523) (lf 292768064666533936) (lf 66528037642343)) (node (node (lf 1433759) (lf 11274838056) (lf 1433759) (lf 1433759)) (lf 32438747504683) (lf 12175328519692063703106) (lf 69826438324271)) (node (node (lf 100615582834835) (lf 12885884992) (lf 100615582834835) (lf 100615582834835)) (lf 1450033) (lf 1761367) (lf 69826438225983)) (node (node (lf 2214846487) (lf 17046683768) (lf 2214846487) (lf 2214846487)) (lf 12282282134) (lf 123710025162911) (lf 3260715))) (node (node (node (lf 40133852274697) (lf 15033491552) (lf 40133852274697) (lf 40133852274697)) (lf 1368103) (lf 811075) (lf 132506789404841)) (node (node (lf 14026940557) (lf 13087637548) (lf 14026940557) (lf 14026940557)) (lf 1053944579064430763) (lf 630853) (lf 1974385)) (node (node (lf 252219172996694036) (lf 16107724912) (lf 252219172996694036) (lf 252219172996694036)) (lf 62126769446929) (lf 123709622509769) (lf 141304291786944)) (node (lf 1318945) (lf 4501284810151336230954) (lf 141302345490641) (lf 3277119)))) (node (node (node (node (lf 9518817198302440767492) (lf 3260753) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123708011454623) (lf 35738356244535) (lf 7315431461)) (node (node (lf 1155085) (lf 10201235480) (lf 1155085) (lf 1155085)) (lf 127005875364007) (lf 7896134315035445444742) (lf 7584194667)) (node (node (lf 46730922074131) (lf 123157516910646) (lf 46730922074131) (lf 46730922074131)) (lf 130303739125925) (lf 62128917192781) (lf 8892402629997261095088)) (node (node (lf 102815008792731) (lf 15435874383) (lf 102815008792731) (lf 102815008792731)) (lf 7084346957107568115856) (lf 745501) (lf 3211535))) (node (node (node (lf 2483200005) (lf 10200743943) (lf 2483200005) (lf 2483200005)) (lf 2885984291) (lf 96111964126363120197550110) (lf 128108608413863)) (node (node (lf 647185) (lf 13892812828) (lf 647185) (lf 647185)) (lf 3837174995301750308872) (lf 128107668906121) (lf 131957302050988)) (node (node (lf 17044108140563) (lf 12483231802) (lf 17044108140563) (lf 17044108140563)) (lf 4228243499) (lf 8265082710607389065360) (lf 8523833435)) (node (node (lf 88521223397525) (lf 131955757547606) (lf 88521223397525) (lf 88521223397525)) (lf 34638307680279) (lf 53332690001951) (lf 3211553))) (node (node (node (lf 319495) (lf 1105987) (lf 319495) (lf 319495)) (lf 3020234789) (lf 292766964886405152) (lf 57731273269289)) (node (node (lf 1187857) (lf 13892911144) (lf 1187857) (lf 1187857)) (lf 10994736881380318609451) (lf 1925325) (lf 110621361574202983892762670)) (node (node (lf 118209782161559) (lf 1695811) (lf 118209782161559) (lf 118209782161559)) (lf 35737416622121) (lf 51682885648454) (lf 69826371108926)) (node (lf 4228112411) (lf 31339772715033) (lf 140202699612319) (lf 3211569))) (node (node (node (lf 79791760605864921497911300) (lf 16107233392) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 56628003282983) (lf 5167980613) (lf 131957033582760)) (node (node (lf 11879587985) (lf 11543412780) (lf 11879587985) (lf 11879587985)) (lf 33538124898341) (lf 15906513101) (lf 62129722695729)) (node (node (lf 88520954929301) (lf 17047249022) (lf 88520954929301) (lf 88520954929301)) (lf 97318524526761) (lf 123159866687688) (lf 3187075)) (node (lf 53330676293663) (lf 4501284809600976371738) (lf 141302345375905) (lf 3178821)))) (node (node (node (node (lf 1597573) (lf 3211615) (lf 1597573) (lf 1597573)) (lf 106113677893777) (lf 35738356211759) (lf 59380205125668)) (node (node (lf 95118293082253) (lf 131951596797976) (lf 95118293082253) (lf 95118293082253)) (lf 8486322024707295297670) (lf 44535120453701) (lf 7315742765)) (node (node (lf 46730922074117) (lf 139650191573046) (lf 46730922074117) (lf 46730922074117)) (lf 792728653582860428) (lf 101553310987325458780586000) (lf 1007715)) (node (node (lf 120409073885339) (lf 983119) (lf 120409073885339) (lf 120409073885339)) (lf 8855301943827363070096) (lf 794701) (lf 3326223))) (node (node (node (lf 11074084997) (lf 11274616839) (lf 11074084997) (lf 11074084997)) (lf 6644097059) (lf 1581121) (lf 1071984270166769830)) (node (node (lf 647215) (lf 126454307012636) (lf 647215) (lf 647215)) (lf 97318121808009) (lf 8560262138234951729288) (lf 62129856929895)) (node (node (lf 47830836387863) (lf 109964048269376) (lf 47830836387863) (lf 47830836387863)) (lf 7449600047) (lf 6107619411) (lf 1007725)) (node (node (lf 720662262378037388) (lf 131956428636256) (lf 720662262378037388) (lf 720662262378037388)) (lf 279253966913945622) (lf 69825364451359) (lf 3227941))) (node (node (node (lf 1368199) (lf 1695751) (lf 1368199) (lf 1368199)) (lf 95119098552483) (lf 17181450400) (lf 8121032777)) (node (node (lf 3288473609) (lf 126455112319016) (lf 3288473609) (lf 3288473609)) (lf 129204361732267) (lf 1925315) (lf 140203907735783)) (node (node (lf 6715326495144419672198) (lf 1597524) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 26941055115281) (lf 122610110881943) (lf 17181958366)) (node (lf 6375858207) (lf 66524816023593) (lf 9371954918370892693662) (lf 3309875))) (node (node (node (lf 92919001325701) (lf 17046757502) (lf 92919001325701) (lf 92919001325701)) (lf 88858040197222780681601030) (lf 5704818693) (lf 7449976939)) (node (node (lf 1204243) (lf 131952938975276) (lf 1204243) (lf 1204243)) (lf 59927477755949) (lf 15906480269) (lf 508967238280806448)) (node (node (lf 119307280507017) (lf 117661166649416) (lf 119307280507017) (lf 119307280507017)) (lf 132503030849705) (lf 1794139) (lf 3252619)) (node (lf 53330676293661) (lf 12550750362) (lf 1153045214564843680) (lf 3211591)))) (node (node (node (node (lf 1597587) (lf 3342687) (lf 1597587) (lf 1597587)) (lf 123705863905425) (lf 69823350956063) (lf 61029808365639)) (node (node (lf 112710479093893) (lf 94568469331996) (lf 112710479093893) (lf 112710479093893)) (lf 31339370061863) (lf 468418346611163204) (lf 7584194637)) (node (node (lf 10268876947) (lf 109963645616186) (lf 10268876947) (lf 10268876947)) (lf 1062944631225090188) (lf 132505178579145) (lf 811059)) (node (node (lf 981871590655615122) (lf 14362001492) (lf 981871590655615122) (lf 981871590655615122)) (lf 3959840803) (lf 696349) (lf 3227927))) (node (node (node (lf 13221601413) (lf 12214255623) (lf 13221601413) (lf 13221601413)) (lf 11476967587) (lf 35738356228129) (lf 7584161895)) (node (node (lf 1433745) (lf 94569274638376) (lf 1433745) (lf 1433745)) (lf 1044928033423917192) (lf 745551) (lf 62129856897071)) (node (node (lf 84022336846697872777953286) (lf 117660629778496) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11745452199) (lf 5704933397) (lf 8188166204)) (node (node (lf 86321998758028) (lf 15436021862) (lf 86321998758028) (lf 86321998758028)) (lf 1499302) (lf 105785658223678075989245982) (lf 3309863))) (node (node (node (lf 22541666164741) (lf 1106004) (lf 22541666164741) (lf 22541666164741)) (lf 95119098552453) (lf 1597507) (lf 66528037642281)) (node (node (lf 5436219409) (lf 100067101294636) (lf 5436219409) (lf 5436219409)) (lf 102816082649251) (lf 5436448837) (lf 140203773452463)) (node (node (lf 18143619768341) (lf 15033983072) (lf 18143619768341) (lf 18143619768341)) (lf 62125695672337) (lf 122060287959190) (lf 141304358904001)) (node (lf 10671579287) (lf 34638710399027) (lf 6510223393) (lf 3277117))) (node (node (node (lf 110511187435657) (lf 100065759117336) (lf 110511187435657) (lf 110511187435657)) (lf 100616656707747) (lf 109964384813188) (lf 8255299691)) (node (node (lf 3422740499) (lf 105565330604086) (lf 3422740499) (lf 3422740499)) (lf 3984712917445207425036) (lf 647239) (lf 141303419363561)) (node (node (lf 972861642219094152) (lf 13422755912) (lf 972861642219094152) (lf 972861642219094152)) (lf 132503030833321) (lf 745499) (lf 3350935)) (node (lf 53330676293649) (lf 4362575931) (lf 876643) (lf 3195211))))) (node (node (node (node (node (lf 286739) (lf 3178833) (lf 286739) (lf 286739)) (lf 123705863954589) (lf 4362575901) (lf 7315677253)) (node (node (lf 7379454313395251101828) (lf 109961363914776) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 100617059360931) (lf 98531217785703672605851654) (lf 16040943787)) (node (node (lf 10403111059) (lf 13893025846) (lf 10403111059) (lf 10403111059)) (lf 97318390292621) (lf 1827023) (lf 132506789224625)) (node (node (lf 10404368998033204142098) (lf 14362992726) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 132504104607913) (lf 794715) (lf 3178765))) (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (lf 8265006124671624741008) (lf 69823216705567) (lf 468430992672604198)) (node (node (lf 139271) (lf 13087506460) (lf 139271) (lf 139271)) (lf 3837138962656239321096) (lf 128107668906183) (lf 132507057873069)) (node (node (lf 10537312389) (lf 123157785346106) (lf 10537312389) (lf 10537312389)) (lf 4228259887) (lf 123709085524113) (lf 1007707)) (node (node (lf 4093911069) (lf 17046683732) (lf 4093911069) (lf 4093911069)) (lf 1499191) (lf 69825498701915) (lf 3277083))) (node (node (node (lf 1105927) (lf 12886007872) (lf 1105927) (lf 1105927)) (lf 2751766563) (lf 292768064666533920) (lf 62129454243913)) (node (node (lf 1695903) (lf 13087604776) (lf 1695903) (lf 1695903)) (lf 58826892337187) (lf 1695949) (lf 69826438291503)) (node (node (lf 118207768879251) (lf 139650862661696) (lf 118207768879251) (lf 118207768879251)) (lf 26941189365801) (lf 52232641470487) (lf 69827176546398)) (node (lf 4228128799) (lf 35737953558569) (lf 140202833862815) (lf 3309867))) (node (node (node (lf 40134926016521) (lf 15435874311) (lf 40134926016521) (lf 40134926016521)) (lf 30239321546787) (lf 1614019) (lf 128108608430249)) (node (node (lf 10805715081) (lf 109962706092076) (lf 10805715081) (lf 10805715081)) (lf 1053944579064422562) (lf 893005) (lf 62129856946257)) (node (node (lf 252215324504653832) (lf 983107) (lf 252215324504653832) (lf 252215324504653832)) (lf 91880723694654925561987088) (lf 123709622509721) (lf 141304291655872)) (node (lf 35736342749213) (lf 4501284810151336230938) (lf 123710025113761) (lf 3309887)))) (node (node (node (node (lf 1106053) (lf 3342673) (lf 1106053) (lf 1106053)) (lf 88521223381137) (lf 35738356244527) (lf 59380608024644)) (node (node (lf 9887797112474236461060) (lf 117657945423896) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 6715398561535624495238) (lf 8486430125394151096454) (lf 7584194667)) (node (node (lf 46731190509587) (lf 126456051843126) (lf 46731190509587) (lf 46731190509587)) (lf 130303739125901) (lf 62128917192777) (lf 9445818464107209818288)) (node (node (lf 120407194837147) (lf 15436734566) (lf 120407194837147) (lf 120407194837147)) (lf 8855301943827497320616) (lf 6510256205) (lf 3244303))) (node (node (node (lf 4630683653) (lf 10201653272) (lf 4630683653) (lf 4630683653)) (lf 3422855203) (lf 96114251527134608856825886) (lf 131407143297191)) (node (node (lf 253959) (lf 10469670940) (lf 253959) (lf 253959)) (lf 97318121824421) (lf 8560262142083443769540) (lf 130307833036972)) (node (node (lf 30238247673875) (lf 139650460008506) (lf 30238247673875) (lf 30238247673875)) (lf 7449468971) (lf 5839167571) (lf 8523833403)) (node (node (lf 88521223397517) (lf 14362280022) (lf 88521223397517) (lf 88521223397517)) (lf 30239992635415) (lf 69825498701855) (lf 3277089))) (node (node (node (lf 581639) (lf 1597575) (lf 581639) (lf 581639)) (lf 2751766533) (lf 141300197630113) (lf 8121098345)) (node (node (lf 2214731789) (lf 11274977320) (lf 2214731789) (lf 2214731789)) (lf 10994736881380318601250) (lf 1794255) (lf 132507192090855)) (node (node (lf 100615985488019) (lf 1597519) (lf 100615985488019) (lf 100615985488019)) (lf 62125695688745) (lf 51682885648406) (lf 141304358887647)) (node (lf 6375596059) (lf 66524279136297) (lf 140202699579551) (lf 3309873))) (node (node (node (lf 84122371432581) (lf 983047) (lf 84122371432581) (lf 84122371432581)) (lf 56628540153895) (lf 5704851525) (lf 128108541313192)) (node (node (lf 14027071633) (lf 117659287601196) (lf 14027071633) (lf 14027071633)) (lf 59926403964965) (lf 14027432077) (lf 62129722499121)) (node (node (lf 84122774184073) (lf 13422420040) (lf 84122774184073) (lf 84122774184073)) (lf 106114751783085) (lf 123159866687640) (lf 3195139)) (node (lf 18143888220177) (lf 1532074) (lf 1153045214564909264) (lf 3195205)))) (node (node (node (node (lf 1204359) (lf 3244383) (lf 1204359) (lf 1204359)) (lf 123705863938193) (lf 35738356211743) (lf 59380607778852)) (node (node (lf 112710479126669) (lf 10201530392) (lf 112710479126669) (lf 112710479126669)) (lf 1384489) (lf 40136939708425) (lf 925805)) (node (node (lf 46731190509573) (lf 105565599039546) (lf 46731190509573) (lf 46731190509573)) (lf 1062946280693907620) (lf 101553901283135817486237712) (lf 1007699)) (node (node (lf 102815008776339) (lf 1695864) (lf 102815008776339) (lf 102815008776339)) (lf 3959873587) (lf 794653) (lf 3227925))) (node (node (node (lf 13221568645) (lf 11275395112) (lf 13221568645) (lf 13221568645)) (lf 6644129827) (lf 35738356260921) (lf 127558852591782)) (node (node (lf 9961593105864873607174) (lf 131951865233436) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 792726454291169416) (lf 8560262142083443769480) (lf 69826572574827)) (node (node (lf 47832447000599) (lf 12885549120) (lf 47832447000599) (lf 47832447000599)) (lf 11879702699) (lf 5839151123) (lf 8255283261)) (node (node (lf 720662262378037388) (lf 15033368672) (lf 720662262378037388) (lf 720662262378037388)) (lf 252231819058266134) (lf 69825364418591) (lf 3309861))) (node (node (node (lf 1630343) (lf 1105999) (lf 1630343) (lf 1630343)) (lf 11342749859) (lf 140750441808032) (lf 8121032745)) (node (node (lf 5435957257) (lf 131952670539816) (lf 5435957257) (lf 5435957257)) (lf 102815948431523) (lf 1925339) (lf 132507192058031)) (node (node (lf 7895918115861830975622) (lf 14362001475) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 62125695672361) (lf 122609976533143) (lf 140754603065566)) (node (lf 3468267126628559306774) (lf 66524816023577) (lf 1843297) (lf 3178813))) (node (node (node (lf 110511187370117) (lf 85772107743256) (lf 110511187370117) (lf 110511187370117)) (lf 88859811084653856798556166) (lf 97926090784102505085681668) (lf 7315742819)) (node (node (lf 1543675923) (lf 11543707692) (lf 1543675923) (lf 1543675923)) (lf 59927477723173) (lf 1062963875027648652) (lf 508967238012370992)) (node (node (lf 720660063086346376) (lf 123158724870216) (lf 720660063086346376) (lf 720660063086346376)) (lf 132504104607919) (lf 778331) (lf 3285391)) (node (lf 35736342700049) (lf 12550750362) (lf 9445746397715736690848) (lf 3227975)))) (node (node (node (node (lf 1597603) (lf 3211631) (lf 1597603) (lf 1597603)) (lf 123708011454617) (lf 34638576148527) (lf 56631493189671)) (node (node (lf 112711552835717) (lf 100066027552796) (lf 112711552835717) (lf 112711552835717)) (lf 26940786663433) (lf 360328107062231048) (lf 7584194605)) (node (node (lf 10537312403) (lf 12482895930) (lf 10537312403) (lf 10537312403)) (lf 1062946280693858444) (lf 132506252353741) (lf 679987)) (node (node (lf 981886983952629915) (lf 15033172052) (lf 981886983952629915) (lf 981886983952629915)) (lf 3959840787) (lf 630813) (lf 3277079))) (node (node (node (lf 11074183301) (lf 12214919222) (lf 11074183301) (lf 11074183301)) (lf 11476983971) (lf 35738356162593) (lf 8121032807)) (node (node (lf 1695889) (lf 100066832859176) (lf 1695889) (lf 1695889)) (lf 1044931881915957384) (lf 876623) (lf 69826572574767)) (node (node (lf 84023517438318590189256710) (lf 123158187999296) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 16040452267) (lf 46734814781461) (lf 2089087)) (node (node (lf 87971467526284) (lf 139653412798566) (lf 87971467526284) (lf 87971467526284)) (lf 1499286) (lf 123710025195735) (lf 3326247))) (node (node (node (lf 40133852209157) (lf 14362001415) (lf 40133852209157) (lf 40133852209157)) (lf 11342749829) (lf 565315) (lf 62129453998121)) (node (node (lf 9731940489) (lf 102266124582956) (lf 9731940489) (lf 9731940489)) (lf 129205167055019) (lf 663629) (lf 8855513644349823500462)) (node (node (lf 13745439023113) (lf 15435874371) (lf 13745439023113) (lf 13745439023113)) (lf 35737416572945) (lf 118761685827734) (lf 141304358772929)) (node (lf 14966579355) (lf 34638710399019) (lf 53332622835744) (lf 3309885))) (node (node (node (lf 110512261177481) (lf 102264782405656) (lf 110512261177481) (lf 110512261177481)) (lf 127004935774371) (lf 112163408068740) (lf 7449960491)) (node (node (lf 5570224147) (lf 12214362166) (lf 5570224147) (lf 5570224147)) (lf 3984766962290204688396) (lf 778319) (lf 141303419363537)) (node (node (lf 972865490711134344) (lf 139651399532616) (lf 972865490711134344) (lf 972865490711134344)) (lf 106114751766673) (lf 6376087579) (lf 3178761)) (node (lf 87046200935750735069642768) (lf 4094124077) (lf 811043) (lf 3244363))))) (node (node (node (node (node (lf 548883) (lf 3211601) (lf 548883) (lf 548883)) (lf 106113677910169) (lf 4094009373) (lf 7315677221)) (node (node (lf 7379454317793297612932) (lf 10201194520) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 127005338427555) (lf 98531217821735768159698950) (lf 130857723322538)) (node (node (lf 84672462880915) (lf 12214501430) (lf 84672462880915) (lf 84672462880915)) (lf 130304007577771) (lf 1958095) (lf 9445818464107210014928)) (node (node (lf 10404369013426501156891) (lf 15033172047) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 132503030800529) (lf 745557) (lf 3326221))) (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (lf 1335331) (lf 69823216672815) (lf 495452590436827174)) (node (node (lf 253969) (lf 109961632350236) (lf 253969) (lf 253969)) (lf 3837174991453258285064) (lf 119310502109321) (lf 132507057627309)) (node (node (lf 702645114753925252) (lf 126456320278586) (lf 702645114753925252) (lf 702645114753925252)) (lf 7449485359) (lf 132505178546321) (lf 1007675)) (node (node (lf 4093878293) (lf 123159664394326) (lf 4093878293) (lf 4093878293)) (lf 34638441930775) (lf 53332690034719) (lf 3326235))) (node (node (node (lf 73735) (lf 548871) (lf 73735) (lf 73735)) (lf 3020202019) (lf 292768064666468384) (lf 66527500755017)) (node (node (lf 1695919) (lf 109962437656616) (lf 1695919) (lf 1695919)) (lf 10994520702001000833058) (lf 1679555) (lf 110620845065368920025317422)) (node (node (lf 100615985504407) (lf 13422362691) (lf 100615985504407) (lf 100615985504407)) (lf 35737416622125) (lf 47834326425623) (lf 69827176546366)) (node (lf 6375612447) (lf 35737953558553) (lf 140202699612375) (lf 3326251))) (node (node (node (lf 40134926082057) (lf 15436144742) (lf 40134926082057) (lf 40134926082057)) (lf 56627600613411) (lf 1630403) (lf 132506789159081)) (node (node (lf 11879456905) (lf 11543371820) (lf 11879456905) (lf 11879456905)) (lf 1417261) (lf 630797) (lf 62129856946225)) (node (node (lf 252219172996694024) (lf 1597560) (lf 252219172996694024) (lf 252219172996694024)) (lf 91882494582086001678942224) (lf 119311441666201) (lf 141303352131776)) (node (lf 35736342749209) (lf 4501284810151336165402) (lf 141302345490593) (lf 3326271)))) (node (node (node (node (lf 1204357) (lf 3227987) (lf 1204357) (lf 1204357)) (lf 106113677893785) (lf 35738356244511) (lf 59380608024612)) (node (node (lf 86321394720901) (lf 123155503644696) (lf 86321394720901) (lf 86321394720901)) (lf 8486285992611741450374) (lf 8486466157489704943750) (lf 893035)) (node (node (lf 15944596496389) (lf 131953610063926) (lf 15944596496389) (lf 15944596496389)) (lf 97318390243469) (lf 62127843385361) (lf 9445818464106941382832)) (node (node (lf 102814874558611) (lf 16107044943) (lf 102814874558611) (lf 102814874558611)) (lf 8855234388183685070992) (lf 794709) (lf 3260687))) (node (node (node (lf 4630814725) (lf 10469212167) (lf 4630814725) (lf 4630814725)) (lf 2886000675) (lf 96114251527134608588390430) (lf 130857454854342)) (node (node (lf 385055) (lf 117658213859356) (lf 385055) (lf 385055)) (lf 92919941079177) (lf 7969930299079227113608) (lf 131957301805228)) (node (node (lf 47830433718291) (lf 12885450816) (lf 47830433718291) (lf 47830433718291)) (lf 4228243495) (lf 6107603027) (lf 8255266875)) (node (node (lf 86322065875085) (lf 139652339056726) (lf 86322065875085) (lf 86322065875085)) (lf 34638307581975) (lf 69825364451415) (lf 3326241))) (node (node (node (lf 1122439) (lf 13422362631) (lf 1122439) (lf 1122439)) (lf 3020201989) (lf 12953452704) (lf 7584161865)) (node (node (lf 5435957261) (lf 117659019165736) (lf 5435957261) (lf 5435957261)) (lf 96218878664867) (lf 1925327) (lf 140203907735787)) (node (node (lf 118209782145171) (lf 1695939) (lf 118209782145171) (lf 118209782145171)) (lf 62126769446959) (lf 47834259308566) (lf 140754603065566)) (node (lf 4228112407) (lf 66524279136281) (lf 8265145767599913156766) (lf 3326257))) (node (node (node (lf 92918464454789) (lf 1106040) (lf 92918464454789) (lf 92918464454789)) (lf 56628540137507) (lf 4899512325) (lf 131957033337000)) (node (node (lf 14027202705) (lf 123156845821996) (lf 14027202705) (lf 14027202705)) (lf 33538393350181) (lf 15906480325) (lf 508967238281003088)) (node (node (lf 119307280507029) (lf 13893173320) (lf 119307280507029) (lf 119307280507029)) (lf 132503030849709) (lf 119311374549144) (lf 3219847)) (node (lf 35736342732825) (lf 1532058) (lf 1013431976446263456) (lf 3227973)))) (node (node (node (node (lf 1335431) (lf 3277151) (lf 1335431) (lf 1335431)) (lf 123708011454621) (lf 69823350956087) (lf 1892455)) (node (node (lf 112711552868493) (lf 139648178307096) (lf 112711552868493) (lf 112711552868493)) (lf 26940786663461) (lf 57729259986953) (lf 7584194637)) (node (node (lf 10182981046450943836164) (lf 12482797626) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 8707655931444491223180) (lf 101553901350691461298487312) (lf 1007667)) (node (node (lf 120409073901723) (lf 17046683727) (lf 120409073901723) (lf 120409073901723)) (lf 3691405347) (lf 696397) (lf 3326229))) (node (node (node (lf 10000375941) (lf 11543085063) (lf 10000375941) (lf 10000375941)) (lf 3615787041520735256611) (lf 35738356260913) (lf 130857387475110)) (node (node (lf 1187975) (lf 10469965852) (lf 1187975) (lf 1187975)) (lf 1044931881915957412) (lf 8560262142083443753096) (lf 62129856929839)) (node (node (lf 47832446984211) (lf 13893107776) (lf 47832446984211) (lf 47832446984211)) (lf 11879702695) (lf 102157552558725185994768402) (lf 1007677)) (node (node (lf 87971467575444) (lf 139653010145376) (lf 87971467575444) (lf 87971467575444)) (lf 279253966913847318) (lf 105784551419033653416149022) (lf 3211559))) (node (node (node (lf 1122313) (lf 1695879) (lf 1122313) (lf 1122313)) (lf 11611185315) (lf 140750441808032) (lf 7047028777)) (node (node (lf 3288604689) (lf 11275272232) (lf 3288604689) (lf 3288604689)) (lf 129204227498147) (lf 1053962173398220994) (lf 140203907735727)) (node (node (lf 7896026205551422750854) (lf 14362894422) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 35737416605713) (lf 122060287959238) (lf 17114710238)) (node (lf 10805829787) (lf 66524279021593) (lf 6510338129) (lf 3195197))) (node (node (node (lf 110512261111941) (lf 92369177608216) (lf 110512261111941) (lf 110512261111941)) (lf 88859811120685952352403462) (lf 112713432342661) (lf 7315742763)) (node (node (lf 1812111379) (lf 139649520484396) (lf 1812111379) (lf 1812111379)) (lf 2213825486369090469900) (lf 1695823) (lf 508966138500743216)) (node (node (lf 7969714099905612644488) (lf 126457259802696) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106114751766697) (lf 745555) (lf 3293443)) (node (lf 53328528744465) (lf 35738222026797) (lf 1153045214162190496) (lf 3342663)))) (node (node (node (node (lf 873787397950718084) (lf 3285391) (lf 873787397950718084) (lf 873787397950718084)) (lf 123708011454609) (lf 34638576148511) (lf 61029808136231)) (node (node (lf 112711552966797) (lf 102265050841116) (lf 112711552966797) (lf 112711552966797)) (lf 26940786647049) (lf 468414498119122952) (lf 893005)) (node (node (lf 86321931657349) (lf 13893058618) (lf 86321931657349) (lf 86321931657349)) (lf 1433647) (lf 123709085556881) (lf 67076786634802)) (node (node (lf 981886983952621714) (lf 15435874388) (lf 981886983952621714) (lf 981886983952621714)) (lf 11289668611578869858322) (lf 12839366270349736509468) (lf 3326231))) (node (node (node (lf 13221666949) (lf 12482723847) (lf 13221666949) (lf 13221666949)) (lf 93469629776035) (lf 35738221944865) (lf 7047274569)) (node (node (lf 1302663) (lf 102265856147496) (lf 1302663) (lf 1302663)) (lf 1044931881915941000) (lf 876611) (lf 69826438324327)) (node (node (lf 84023517546408279781031942) (lf 126456722931776) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 16040452263) (lf 5704818709) (lf 69827243663423)) (node (node (lf 1302559) (lf 16107110512) (lf 1302559) (lf 1302559)) (lf 12282282134) (lf 140202833862875) (lf 3195179))) (node (node (node (lf 40134925950981) (lf 14362402902) (lf 40134925950981) (lf 40134925950981)) (lf 11611185285) (lf 581699) (lf 66527500509225)) (node (node (lf 10805715085) (lf 105564659515436) (lf 10805715085) (lf 10805715085)) (lf 129205167022243) (lf 7315529805) (lf 9372026984762365821102)) (node (node (lf 18143619768329) (lf 15436636262) (lf 18143619768329) (lf 18143619768329)) (lf 62126769446953) (lf 999917878962077846) (lf 141303419248833)) (node (lf 14966579351) (lf 34638710399003) (lf 141302345490649) (lf 3326269))) (node (node (node (lf 110512261243017) (lf 105563317338136) (lf 110512261243017) (lf 110512261243017)) (lf 100617059377319) (lf 1630279) (lf 4501501009324950700074)) (node (node (lf 3025491222364862709779) (lf 13087719478) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 3984766960640735870988) (lf 909391) (lf 141303419363505)) (node (node (lf 972865490711117960) (lf 688207) (lf 972865490711117960) (lf 972865490711117960)) (lf 132504104607917) (lf 14967070875) (lf 3211529)) (node (lf 87046201075363972919820304) (lf 4094124061) (lf 7181492323) (lf 3260747))))))
set_option maxRecDepth 524288 in
private def p2288038 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa4e02982928ba314142e8447988ca11e223dc46508f51b7e28386de8b9f14142e745d38a0a174a247c467091d122e233848a8dc3141c370429180a60a42246c4670919021e027808696430cf45904a738a0a29ca505c05114152e363ad845697171ae45364b898ac226125c3c52d170b04d42a64b838ebe22c23c7c78f01692a060058a810f312a7e358875688571d1c378834d0e8a1bc40e98361153e10aa506c5b709862834409476d8eda002a5c0c06f05692dfe236849e96fb09b41534b7b8cd612da5bcc6ef0dee1ad41b08a0e96ef0b5c18a4b758d62188a5b9c5a10ead2dc60a783bc96df15a40bc4b6d89d603c25b5c38106de03225b4c18507d12d9e34282e48f470b541f64771830a002c3b887a28ff7130c36387fb105220725b2c5690a4617ba5b1c15107792d860a5855896bf03245aec05100a60ee2592c91f16492d6e55a817896b301fc0bf4b5785b20fb25aac6cf0ea12d3e5a7845496a7066c1f74b518b6a16bc5074b4f93fe2a1a5a6c75b0da61c223d4c0b50f12209c3d4455f8912157a5a5c12902f12d262168a9f953e02d23c7c81f0f1d15262a48624968f249449685a912452d1604981b296871a9c386447d88ca11f2524c051009e20c4524882c96831984369870e967f078c22a4b3d8d9e1a943864b3b8912155a59cc7190a7a184259bc1450ab52cd613182b6947f0ef41dd8147147d2cce0a1817496631ac43a34a078d62281a597c46909592cb641a865f10a128961c18a249657141c280870e965314b42a74b278a1a1bda592c84101912c8e09485a10ab52c8634282e0963f0b5411f4b1d831e06da58dc2810daa18c258cc38700fa0af258bc5330b46152a58ac7210e912c460498b10962729745338b11841a06f23b4c8270ed2002a3f7c8250fdd2c3e09a8164961b01fc15e4b0b8252153a584c12d02c91e064128780960f24f4582c58f12712c0e12083a296031b4c31748039006130a57fc27f07752bf612582aa95f70d442254af98e4e28ca57bc46d0a812bd62ff860113bd2bce098812d13c12bc61fd89dc95df098c1df4ad388da2b4a576c26305512bae09a83b295d312043124ae786fa0db4064436586ca27664ec80b495cb0d641ea844a8f171e2c05a4ae38bf21882570c1dd033d2b7e05a8805104e1e2228dc51b0e212b7614183ba8edf05a40b180610edd2b6e1e9844a95b3098c23f863495af053c1df47fd8ffa130a56ac1ef08892b4e2fc860c95a3052c2ae4acf88da193c30a4ab5820a2ad2566c6110e321502565c46d14452b260338168958f083c0de4ac582960ef2561c10903792b0604f81bc957f0d0c2274abd8cce1c4255dc27b0775204612482aa87ef0fdc22147ff90221dd626187750ffd2ae604f831c8edf0e54096813100161db43b7878b016a09a420e83b0956f0cec11e82e4956b076c0cf4ab380ce0592558c7130c1d280e1048a02955f197428684a0955b09b41d84aab8d3a2772554c04900960ed2553c60f0e261cea552c64104da0a8a551c26d0c960a9a550c0b508622a7e3c7881f0fc52a7634a873a953703ac0644a998c5a0ae254bc5bd0aad2a560a380c89527078c2224a91882e110a1b9c37301912a3e36982830c612a363698a8b891218ba544c6d30e9d2a1e1c4837501911fe6075833901911dae3b587f909852a1635c85a90e952a0e2fc860e950320a43b64a7f8a221bda53ec48f0cca122a53dc3ef0afe1d5a53cc7210e7529de06980d1089129d633986790c1929ce0ee857f0ba129c6296854c94df127c06a849a94db17e43114a6b8e5a0f8a534c7170e91299e0498a5c94cb1b5c1b9870e94c7083c108893c94c30cfc19c82bc94bf10841d94a498ad2292252eca5b13fe032252dc2d107d92966244856094af09e411f4a558ff6130a529c40311dd29461e4844a949f098c11f4a4d8b821d4a525c421128929261088176948f16a43a44a4583ae0fba521c27905b608fa520c2bd04720afa51fc27f019128f616a8314947709641bd82be94731b5c0644a378912157251ac72114671a8439d4a3184f60efa517c5f90c7a1842516c46508ce12ca279c313062a13cc0504a2b84b20afa514c27f0771289e2808503096928961b880c889d312d425984e908f9288e29685409443122431a47a190521e8250fc37704b20ad250eca1d06ee0dec4a04a1d91be0e1447947bf90521efa4a9c953003d286e29184b49433216c4c080c893a7252442889d292332464420801e942f1e943e1c81f0f8528560ee819a942710843a44a118d761acc507c0b509861e2c506c8290ff5282e0ed810502a528260f7844a940f16843a24a05850618d2501c21b0191280605a806b0f12209c3be49ff83160fba4fec6230e360ed24fdc09306391e4e3fb877b816a1dec3c949f9847a0a4a4fbc37f08a927d6105821f019127ce234854093e305a402b80f093df0c7418c823b05c927b60fc844493d714a42f949e983e611124f3c5f913cb092c30749e3801e006413049e1801602d43b688290f151dce00587718ee61dc24efc00b09861dc441287fc93bb1c9c39d49db8a520e1c38749d98f12209c3e449d784b219b24eac215040a03224e9c25504ba007a4e8c23b05c2134e269801e939f1c6c1d849cd826a153a4e5c2710d76188a4e4c54d0e3a0eca4e3c64d0c7a26e24e2c64d121d) (ReplayFast.packedGroup 6 0xaaa0f6c06103da05a2639c72d08460d143a38331054531c6131862298df148c2f94c6d82520ef2635c1f9089531a61aa835f11bd319e6328af30f1616b40f481d498cb10a4213878a98c709143074c61823a049448c4c5f839e058a62ec06103ea05a24f4c3f913d1316e12b8ab90039009615180250551316608e81251105315e3b687730f161adc3fe4c55864e1d1a629c067054d3086610839511f91806300862498a301240238166989f13e427f86f4989b0d7c2244c4b869a1bd437b83310c160a8a624c8030ef2257e1cd895e988f13e427e85dc988b0e6c3b94c4380b600bc1554c4189c6150261fc76d0f6d30f63db881304ee1cb42108aeb0e9230ee2ba85b69873118422e8540986f0d0c1514c3583ce103c2224c33869610342214c31902616da617c72d1852301c0b14c2d86ba07d42244c2b83ce07440b14a818a5a14c4540813e984b15f46124c078e5a07446034c29838a071c3a44c278f5207fa612c0f90ee1308e27f84fd0e89308623084630e3d2ce61cd8b38983f1cb42d68c06967309142fe8b390e3d307639684230d7a1d1a60dc245049a1db4298871f0c12150260ccc0b0c2a11c43e94c119196304260bc25f07453056205844498271a5c3fe4c118026007400d8818981f1ee413b4c0d8d721d12605c68b0bf6183a604c6b50d161bc2603c4250e91301615182630c612536009894c98071ac43a84c018b4215325ffc26302520f0a5e8c93717a12ede0098bb697fb0124023816497f7106420d877697f314543b5880497ef1cb42088a4697eb04040aa4bf388da128a5f8c1f903de22c25f7c905003a004c00d884897db1cb45f34beb88da18425f4c5090be52f9e35c874697cb1ddc5f1c7d709092f86136864117bf17e43124bb980262ee25d7c013175d2f7605a878f0f8a1e94164818507d52f6e03081f702d11976033865d05552f661e5816902c601845794bd780b60a9a5eac531025a03fa5dfc013177d2f4e1aa82aa97a3007400d801310712f3e092811d11492f365c38922942f061450b82c897971a645674bc9824a06f25bfc65716fd2f1e23f8558978b19f45e1c00b0f8a0b225e0c1bd037204740cf4bbf8036007440743f786a20fda5dec421072a0f2c52f8bad07612eee3e382c89773007400d8918976f007400d8824955f019c557494d803a25325dac7470d6218da5d6c26917592ece40b85b697632e1c2d08752974310745d04baf803a006c4524bad84ca2bca5d5c3550ded2ea61328243054d2e9e27d8793090d2e961ac86f6974702e41c74ba1872a2e7e13483b0973b19544684b9b83b604140ab4b9992b2261c43089e0972f14a43ac85f6972b0d3c3468a0e97272c542228443038e15d42db80d717231dec40d4b8f8db21a1a5a7c44f15ce2bd60a383bc94fb0ddc2274a558d520c724fccb57003525ae186830b0085259e0c983ee92c701bc078436d86da0df44ab495f8bfa1c7a4adc69511a9255e064818b07e1254e39d858b0b3a1c8c3fe494f833213424a6c01b106125262d48b1492630b4416a88010191238e3ad8b4e803f21ac00f48c590c6238a441c82d1105229643788c4909320f44524839908a2122418c85b12a520a642f8828904f219c41348259062209240fc873103d206641a8818901f20e4407480b90a2202a47fc50314f9135e42b84d68feb21543fa47e9808a1fa2233c05508cd116e425845a909b014c4fc448f8a06123a245c50309151236281848c9003215c400448789f6121a242c4fb0909120e27d8482890f117c243448588be1212241c45f0905135e42684d6803b007426b40138026135a00dc01b09ad007e4b1801e91c7256c00f48839106007a462c967003d229647f801e909324c400f482992ae007a413c95f003d2096452801e903f25ac00f4819918a007a407c8e3003d202e4a4801e9003253c00f47f5929a007a3f4c849003d1346268801e88cf119c00f445b88b6007a263c4c7003d1196232801e8ef31fa43bc47e78fd21f9a3efc7e90fbd1f3e3f487ce8f8f1fa43e347bd8fd21ef23d7c7e90f5d1e9e3f487a68f3f1fa43cf47978fd21e5a3c3c7e90f0d1e0e3f487828987206426140b5903202d2005c81900151fc640c87f08fdb207c4054537904a14da3dcc8250f711ece41287b28f3720943cd4795904a1e523ebc8250fe91e36414878c8fa720a452a476d90521db23e8c8290fd91e4641487d68f13209c3c44537901e14da261c80109850e7e3e9839e8f1b1f441cf40b58f2202d23c4c78901691dde3c680b480171ddc00547798ef2002a3b7c3cd0edd2bce0248af28ff713fc3fd4ab388c62bd2555c3d7156528b62018aaa89d328b427449e78c82279a500c04714012c663338b18950718f45414a7d88ce29f252fc39514bd09de025827684e7012c139413b809204ea13ac04b04e914de23085368d9313fc364451589f21452363c4ff0d8d1b2e27f86ca8b7713f42dd45b789fa16da2dcc4fd0b7111d622e847480d7011c0354069808e01a2243c04d090d1216026848489070134241451389f2144a28bc4f90a2d04fe024813e827b012409e4b1b8cc62c6a3fcc5070ff1021602780848103013c0404083809e020a044c04f011114ae280852a82ab01440aa415780a2055a0a9c05102a527e619d89f8851f014c14746dd8a0e1b72146c0530519)) (q (ReplayFast.packedGroup 6 0x60c42dc7790f5f11cc1268acc8307200c3de8c1d073a14c40c185410e3e2de450780db01aa1bc435c860904ee0a92002c00511261d7c2c7888e800b1c9c54e86950f2e0ffc43a83fd10f2163c447875d112e318c6708004884b0e5460d4005910e220439385970b0e200c3e38c1d05921ef43e9882b000a1de42128887105622045bc878b01b603546484425983a1094603874917da297c0e6827707d61c742a0802f004e0a9a002c7270b2e161c60e88030f8e1f4c002839d0a620b242a0871f03062de43c580db01aa18241554183873a10940c183ea8f2f1c9c346858f111e1d746258896885f21fc1fd83d3110e20ac440872718661cec2c784e50b0e223c16188930eb2225c2088cb1088a110c3398c2906ba283a161ccad10fd072e1eb8727085e072c42c895112fe26843d7875f0eb626744d28c1f19ce1ce427285950b0a216c40187fd0f2e338c47582c30ef601845ed81f706a6059c15580f50056045a161c42318e60b0c121824918f60f8a42dc7270d2619cc42d88ea99d30e54556485b8e8a1d1c2d4885b1335339e4d087270e760ff44758ce386fe113a670c109097d1ebe1eb897f12a22164393893907f630cc61a8cd70e761dec27287af100616142ba899d0eb226942088b148f5f24e41fd8727046b1a3c39d41cb8e4e072c11a859b0b1e13942c3868f0f5d2e0e5c188b48f5f1ebc085811319c61d7c430898712b23382671c86912c2263c670c80316721de2669c4210e8d306e21083ea941b1f341b442358e4e1cec1fe83ff0b1e161c2cb82350f5e04240858113183621844c389590ffa318c3b947af88660f5c5fe8c39141a1d7c3ae898f13821f4c3d787fc941b0f5c61c8bfd0866261c4d987d30ffa1d6c3d789b6846b08d40848a0d18371d7c45a84bf11e5283645888ef097f330c0de4235897e12f421983d717fa28343af875d046a2702506c3d717fa12fc25e843313661d6c4db82359836334c67041cb8e4e28344a08935125e210c671873b0b36163c2728587127a1d644a2868f10061e9c672810b022614ec3bc839b0e3e08d41f483e303960612672c7fd0fa60f5c3d7cc2f0f5d338e39c83ff108624bc49a894107ae1c9c2c785870b2e24f43ac8945198e30f66178ce30fa61ff43d7c7af015201840b480d7191e0aa46498773073a14c438f85f918791ebe3e9881310061ebc1eb8c2f195207fc211816302d21d2402d85b70a5a04bc6244cc7926a042c089853f198d338e1eb8cd3108624bc49a8c1b19c301840b480d7191e0aa42fd8c930c1a14e438f8395073a0f843b6867f0f6e1afc13b4c1b87ae30bc60d8cd388461b0c3a34c1b87ae309c3c5877702d2016c2fd8c1b0c1d28361eb872707f630cc39d858f09ca161c3478c3519a6335c654853b19b2336c3ac8cdd082211143a4815b19be0134423854f1419337e5078b9308be153a66ec87112d2283a66dc86912c2283a66cc86112b2283a66bc35d19ab07d42254cd389fe261c4c78cb10eb2265a658c4110e8d10be3938cad19622a7449c83fd07fe22b42178109037a23ac0848cc299a30d0c3784ccf83d204c40b347e58d6a1d1a217c3ff12721a54217899d0eba269463187e490b7216c4c08421120e1ffe2278b6315cd167e3ff859e8fcb30744bf885907ae30bc3f28cbf184d312e2fd86b50cfe0f743a3442f8d2a25fc4a888590dc60f5c39385d50ec22f6c63185930b0a10bc3f281e90bb6283c1a686f68fcb0f5c0b4805b199d10be1eb8c6317b61cf44bf895110b2302c2fd824d0c1a333c0f485db0dde1bdc625867d18ae0a7c05a839d02ca1f9409680f9085e0faa667c3d712fe254442c81630ede04a4666c3bd120d32c63938cb11539332e0e483e4996722c408e8125118932c61ff858f19661a546584cc980ce1282658c1130216163c2cb8cb70b0e14fc6588cbf18c6183423185fb10061ebc3bc80ad03fd331e497884318c632d665a860c99670ffc34a87270b2e32dc6594cc58e4e165c49a8695196732c42c38cb299870e8c660c30f089d32fe1b080d90ded32f637b865d0a252aa6554883a99670f5c6318bfd187232cc1a68361184e070c0e0816500b60a7c3078c0b0e361c6407f8c48997710841d84cb9900a144a658c7270d2a163c2c38597196232de27c84ff0ddd32c61eb8c6318a232c408581130a7e18342318cb58bf6277a658c3d718c6314461c8cb098c717f46314cb387ae1bdc37880d91966070c0e08aab02ca144c02d88090ee60e7429880fe996707fc61387ab0d6e1f4a658c3d71592058c0b4805b00c232bc1a6829f0c1e302c38c8a0f18fe3122657c6f70de2144c4048807100a1dcc3e9812b0d6e1e22656c3fb19571c9c54e4ca997fa30e45074ca791ce20dc4708a0e994b04244f94ca38d661882650cc4113bd327e64e87731023016c4084c9d848609941514c9b87622eb41d94c9997fe059a5f9c06717e5325e2e285bf0192024c5e04c958b821d52649c05b1923093415547318e2a1cbc3988c411005323e15582290551323613b82a89837091463d8c1a9917027c27a4c898d6e1bc25ffcbff0551321e1358622990b0b241f54c838216044c59c87729903107c1d946979816306434b87d298ff042c095816298fb20743654c7b873a1dca63cc6f10dee0cc456fcadf0a2531de3588686929b26044a64c7586a6) (ReplayFast.packedGroup 6 0x324408581130ef10fde3d38003113e245443e83d71242245c41f800507ee23e44eb82570746042460c822710b530661cc8ced030e2f524ebc91f1082318463d81bd07461a9467886cf061e0c242918709171e275a1fbc3f716aa31ea5e6c003124221f42cb858711ba24540028bcd125a2da40c1846d11f2246c20b8c6f0b422c525e6c67118f621f41fb88f916d211b448d8c6f147316842e08bcc87ef1d4c00c891f108217042e28c9702aa0a141e141cb84ae0e8a0e0c003122a100c46e8405113e1a5439b800310fa248448a835f0dee1424378891d122e20fc00285970b1e161c49285f30bee16840e087d30fc2201c1fb8749082e072a1fbc5a1124a21f41eb8921123e210449685c1192e248c2b7831f170e29c424881330a2610c461641c1923e19c435a892d0b8a16fc60c8bb880070014001845303810b0e2368a6e8383222c43f83fb0e4e165c2c3858f0e760b0c449868f07a630cc443888110061f1c51c840f18860fdc222839b059207041f34a39910e22043e98813111e0f4c619882b141e032c1ae844b0886034420882a9112e16e41318a39081621ea51cc889105a0f0c0948a71111a32540a88a389887103c6218444800700142298002997f1efc40e86c6996316544564c9380c232fc0b4411780b60592001c00307ae24e41fd8c3519ae30cc39381170e751e56092811d1061045e42c897f016a1f143bb879509ca0fec4a883d70e4e1a3c3508a0f0b1615dc2bd895f0592324c1f4871b073a045c016802b0c21324e16483e707d20e743b9805b198a324a001c00508a6000a644c39d190714c438f4c8186620c9c1514c4383820f9261ec6cb0de92fce19387fa96d317ec3064935872a04c4640442f869a3222001c42f0d42000a473c11d024a1fd2001c5970b0e163c2cd842f0e4e239c0018935125e210c4a2868f0ffa320c67240038e4e2da439c868f00052da627f8cb1132d000e1eb8c351866335c2cb85870b1e166c3938cf319523374084853b082206dc222818102b6000c4238cde91cf165c2c3858f0b3610bc34a800511ce24d449788431282228449e88df17e6042408581130a7e0e8c120868f0c222a263fe85fd0ee5239e39c83d719ae30cc61a8a890b2e161c2cd87390e4e239c41b88e1194e1ddc3c786750cee1e945b4810b02261dcc0c28c4295130f5c39c8cd7186630d461e85970b0e166c34a87270d1e2a24084853f198e13e427d898f1152126c1d181bd12da09041878523145e2d044c54cc7998e33ce41788a3141d331e0db81810006118c58186108007283c40180470096000c62887c705520b2421e83e695130f5c654898f198e13f427f84fb0a821814310854b1511331e27f84fb0e3214b43108a899306262c2e08a8898870e6c1f44b6987ae2ff43bb878f0f4a2da42a0871f07360e743b9818500b6310c1f38cc5887a05a261ec5970b0e163c4c3868f19b12da638e853116d110be1eb8727000a1cec1fd83fd07fe163c2c38597126a24bc42188df114224f4663842f12822fcc61e894497e7211449b8cc519e214242918bf3126533c62f98b3d06de325a662ccc50be617c428485230ade24cc0338aab094204a423f8560998b16fc2e28bd11833027c5e0442f8e4e1cec1fd85970b0e331c2c783ff19890016002887d124210bc60c8cbd1251306634a8c1899df0ebc1544c19997a24a460c8a79125a163c3ae8924997b1d7c625c58f124930661eb8c630866247448b859b0b1e1cdc2c38597124a1d744968c4b06aa092c60c82ab100e018465e4c4b88121f6c3e18775058f17ec60486b5069a0b1c33f442f885e001448a887d1242312c1eb86950d1e1a7c4948cd7123a245c41f858f0b0e24943ac892d19d732bc65aca0f03ce106c2224caf869610642214c4b8e7210be0028921085e24a46258a79125a163c3ac8924989700144908915080a100c44f873710fa0f5c631842f1252245448e8917107e163c2c38597124a1d64496818311f2105c61687490e8e312c648c4170f5e30ac64d83990eda1de43c586c31005060e48e8917107e318c0c1810b022614fc65a418387ae318c1d288dd123a245c41f8c5d0f5e060c48d8caf10061f4c3bc80f319d633b43c584190e8e1ac43628c9099db079c63f4ceb98c22464673c099037932be46e891d107e19c42fd8c7b195e19fc3a28747065630ac1638ce18f7e1e2a657c6b10d7e32464938c738cc231ca63dc91f18c206f40db8099013e24640c88bb898e70a24318442f922a21f41eb891d122e20fc1af86f1085e2a0666b873b0896110c39187250b2e079c1998a0e885f245437187670baa21f448e8917107e165c2c3842f11f20d7c37886f718c62a04625c1090a7e2eee1d182410c292a061eb835f1926317454088030fa61de4403812d1556144a540cc5d18161adc5798bd902ca10e43cbc299076d10be43e89150baa247448b883f074a072e1eb835f0de2324c63181cb021614fc3bc8a751005072e1eb8c6306be324c37886f718ba060c657851302c6201c40681e70fa61adc3bd418387ae11b45558ac90a82070c54040058396222c2178727000a1cec2c7888f0ebe1a544494005800a0ff41ff887910ea12fc0848c59044e060c34a8ce31125060e1e683fd110e20ac44087270b1e161c2cb888f0ebe1d7444988970f2e30744018bbb1006))) (q (q (ReplayFast.packedGroup 6 0x26640098dea9bf315a467f4ca38a5e14c43bc8ca29bef08f41474ca38fee200c2418ca29ab7018402d8d5a97d717e431f8bea9beb04240bd4df381ca02126f8c2d907e537be1bd870a99d3102c6744ded8ef6206c2dc4deb9332007400d881e998f0f446634de98bf218fc3074de781b2035c3794d1d9a3a153a6f2c3831b312e0612d8b80894b1584252855a9443199451043498d320d24378448b80aa122a6f1cb63019137866cb83bc9b17114422983711081191632286b91b15377e14186330dfe0ada6eec14f0ac1376e0c781ba95d317e45744dd988d611bc4ef4dd78b52291c38a854a9bab12045efc63f17bd374e34487089ba31c843a24dcf87fe22826e6c37900de372e12d82be9b9304041de4dc78d3a29e26cbc1051b2d076e1de83bb04fe36ac1c180c903b60fba6e2c6b90d2a18ec3784a0789122a2c50385569b8717e43908a0f0eee1a3c35f867f0f72189c11782729b8310646dfc6c50e8d36f63908be69b77095412e881e9b732c843ab4db7880628d26dac4b11b6713bc23e4db192760d644764daf9a062e2a6d6c93906b223aa6d5c841089d1f3e3e788029b531a546d14da798ca1e2c6d2c5ad0e91368e2fc863b0c1d368628385050e9d367e2fc863b0c45367626285010a0600d42564d9b80fe0afa6ccc07d057d365e0ed81549b2b18c425286369b2701740b44d918b7e1d4a315c62b091900d601a847c9b1f0adc07382ba976f22ac5db4d8d8e422a726c5c4810b52188438987449537075c54d41538036007423388290b8215842ab856502a52dde3528b7685330a641da4d898eb6114211ac7230469361e2a087190c19361638d860e9b0708f415a4a898bf62a221e0c147078136063b487eb08e91b6e36d87509aff098c15c4d7d828e05f26bdc17f03b205ea6bcc3270646188a420c213108135de3668a8a9aeb0e1415b4d7386f62ae265ec64d12551be649586f90c9a24a2420c20301911be649586f90caa22fa37cc6f9122a100c46e837b0806237412c8405113e18e449582b70746318413e863d124d1be66b98639125618f432a8927117e0e1437c88dd080e227c4908cbd08b2085c62546f9870a1be46ba8925108214246bc892d1aee2a2c4914d798eb61d426bbc5a9089e078c2ee4841870a1c3c65e89208df30e1435886cd0daa1b4c49687210e8a16846bb875f0df22d1c4f78489089e247c42080df019207642b04d77923e210422a89f5124a163c4904d758ebe148c3874d739256194c48d4d7181a6035437b4d6f841e11623fcc45308a234f43fc4cf999f21cea6b6c5c10eb21d3a6b5c6d30ea135a60c685809acf2ab4136871b0c45359636b87509ac70dec38447c9882610543bd87890f9216142c98d3710060d9c6b0c7230d261cea5cac3630d362e526afc8130b712786134826513c10a6614c81649abb077c0a94d19879634626adccfb0f15356638e854e9aaf1a3c12289de9aab04240b44d538d2a1bc26a8c1651a9f042c089876c9a9b161c5074cef879633bc0b34d4b99f60ed26a4c5750ff5351e221844b1a22104c6a2c1fb141d350e1ae81fb0895055e0ef81569a8316ac2d18a0e9a7f1a5437b4d3d83b20ef2693c2031a4d34ee1548cd70896110c19781e7154134e620c841b141d34d63468d349a6f0d3c5ca8a0f1a6b1c8c39d4d338d7a1ad45074d3184b6026418e83130d071a0c172413b81ea04ea571c63b0d722b8a5c5c63b171534be2d485ab154134b625784690c1934ae20184429a531b4c31b4d2795ce1142692c50d0bb9348e2ae855703be04040a94d218e523482609c52d0a951a2e3458c129a431cac5074d1f80ae0d0c15a4d1d8e32188268dc29f02d1346638e8c9a9a2f1a643784d1593962bca689c25d04aa2462688c4151a1f07ac2224d0d867e1d42685c52d0a621894684c76d0fe6120a682c33b1a09341e0c783ee9a0b08f41704373870e0dca681c26307751e4e311862104d61e4c2414d0183b2054a67fc523096d043e02d810f02d133f638b8746952b0eec1de828b152904ce099812f13c12a961258355154933ee1cb83990ed92d0e23a87d10efd14861c0852116852d563ac8b5499f31c4c3064cf78e4233d620b874899e316a43a24ced8d422792675c33f051933961f280f90f4f0f8c1f28677030a1e9c4014005916604940024cdf913a04944244cd9829e28da663c35f1411331633c871e94231bdc37885110a16284264bc39508422ab264ac5f3095217c220ec41f083a1dda001c655000520462c388028147028c4084c91930e336263dc9b712fa26bc29185630bed2f364ba8489134d204608e81bc800b22cc08e882680070014229800287ef0df44fd41838dde1ac43aa4003979a1ccc0018bcd0e4224b4392872310fa0f5c0c18921122a335c48e8917107e166c2c78597124a1dac4018785150224a41fb88dd06a2112c221881103ce02345078c1986560bf2540c35f15021bc25e6c00303061cec5e686a111b92f36001892110fa0f5c0c1858f124a166c2cb85870e76245448e8917107e1a3c40189d7125a0fdc54e892893af335c6754183800a114c0c1485b8d2617ec4f241c1812606f20c1c73700060704494891508061014490858f124a1ce4001887d12420f5c44f88dd122a247448b883f0b0e165c5e6880307ee24b4631818311f2105c6168b150e8e) (ReplayFast.packedGroup 6 0x2002279c5050a0e1c843ab89988113264473288cb0d1202241bd85070a021c3c333896f0cc6395c4c6408991962644732808906f61a24279891f0e4e1cec1fd8e5e89e7096426680c5017a0c4c73684f3001e066c1f94e6d84b20fcc735c1af074539a60d783f29ccf0d5c5074a0987aa2822732c4cf098a1ab272cc3d50885022626784c501121ab2595c4cd099e140428284c514f2101c355cbb705c7085c2f9408981122644355830716560c3417182d513021a2431f896f144e260426684cf098a396c2f48e590b362eda72ac58f13111aae4c882e301121a2418387030d563952731c399025a0ed2730c94b09ee14fc5ec4e558a0a141c3ab89991caa3984712c8cb0e4218e42fc8617129613dc26684cf0a02141426289950cda1cec2028bb713023704541860d18c6394c126853f131232542f6856303c608444c2888917aa3892730c66712de395e31f89808d571c0c183830b05aa2654228893707aa22241d1811b02462002044c991099e13144c686ad060e02245c487030cc6265446583d31ca9022626784c513222634356830705c626543558b890c72198438186630112395622889368113141c282875713321a2453c896f061a0b5428184cd017a133c28084c5080a394c5db8989130211e472c85ed08da08442b78d8701123774084896b10012e2628385030c5d1aae482898d13220b8c34484cf098a1ab416a8307061a2e2446586630a0e14043878e5513321aac1318e57082e397e49b8e5d8ebe396e72989889caf29e426684cf098a394c4c4875f126e10145db8e590bd2395c1db4e59837206f40c781251001395e09485030a0214142f785590422261409a88889cab140c5804e538b1e26025c4c4cf098a1ab4183899105c60b54482898d0d12031c14a828d0d561c0c5c48da113312e264c689910d5619844b7865512961c845c48937082e1d1c58a8575130211b42cb8b690c1a1fec728c331139d2e26281850508aa078c728888900ce059c09481351711394626684cf098a087410789890b2a2eda171c0c7099e0b941718019002208ec1838e511ca624da65dc3951975394e1d189810b1e26243af8459042e08740934e51923e0fec39386890e75393e00b80c9031606da726c8c1117a0f2446b4e479c8e2352725c8d911a6235435c86f09c930f344a14e478caa26fa722c1210745390e2c389de9c83269471fc58f136d38f61db815f055138ee328824d08e6389a71cc067055138de16a828904ae08fa71ac289077538ce4668655134538c60948162939b14b44e64c0f981e2fea65cc76b19712c7e13e8b1e9c5f0c6418986890482183a716c695137d38ae468835f136538a671486410ca226e2714c8d50c76234a713c6950c29389609981629c47270c4da8759137d386608987ae938b04bc07f412b920e384448781a11222271434a858f1216085c70c8913025622f42cb85871c460e8c084811d19be361c236890106e2243455fc6b9157e1bc21b8c27d0cca08fc15b863106e21a1436f4e23920620ec47e824104aa09743078c0b0c2a21242fe880308e603cc3bc4e198b1e38644854e2182122c0a70cc2170eba114a095c9110342163c48582170256090412583a311b6048408e8cdf19831e8c001412b9c22243c48889c51c3204ac47c82170746244c3908e11121e06f454e83fd1982236a095c2171c22243c48889c51c320e8c4898433120620ec47e83d9025621ec10b81bd1bfe00e44248c9384760fb2095c7210d2a0f5c6c285970b0e06dc30a8c0b18c610ac0c084730a7214fc40186bd19261de4507812b01fd386648987210d2a06842198903107623f40848121023a337c70c887b044e163c48585970b0e1ebc10b80031816324c1ec880308561de46998c2918fd387e16783129c2b1c3c27587089c23384410b8e149c2338444fb875f1c2938763298e1788da361a708c83d120a384447c8e1707dd3846482883d1c22244c46d8e1b87fa28d270cc3d7024221ea70bc18b150e113a70ac90b1c27163c4834e118eb611442298203150d383e04c831c9c1b1d2419987449c1707dc03081669c1302d44104e0785a60c62702c2d10625380e1098e01811e06f26ffc11b04222c7209fc78f0f3a04fa3d4c7a903f937665348aac963f094c58f4afd8cae2bf2686cd0d078536761368067155a0edc55182a9072e09341ae834b15e51b3616c86a50d9a1a1a69dc1930b01313e0258c4e9a1711846854c15878e30525c0c10b17011abe02980550c651aae28185070c650e4e35584cb0d5d0e361c680bb0725312622e8c488857308c2154d3786c634da63cc3d11a752de665b8b788f9310dc3e44c4f989e31e24ebc3d113ad28466278a1085330f2c14c4d0b8e32342a64fc3cb193d315e27f8c5699370f2c64d4d5b808e356a6c0c45d1bb134be27e8d2e9a6713fc6994d4189fa35024f0c04b13c134662308d18826701240994b5189fa2d426b9c45d1b0134c60088d3099bb265c66e4cdb931e336a626c3d3189933ce4548cf299af1a9c6b94c5d87a2335a5eac3d118b92e061cc8bd495a70de45c0463f8c7e2b4a513cd9d144d37f63ad8d64974f01345d34d778cc235da62cc12118b12efe4748bbe9773247c5dc4baf932a2eba315c0530c5523fe02a88fe891f0154247448d80aa12326fdc1bd036e02640c7881e9bd7)) (q (ReplayFast.packedGroup 6 0x3bc15e4371853a059a171c4dd0bb906760138a00818b0f242058442817b0f3c57540a38ef21fda044c9810b3622ac0448999033a24dc28085050b1e26243ae82e28113067449b80c50112265432686950dc61cf426787610e4226042cd88ab042e028c1d18109023a04946c3880108da14e44b783711576263448286b90bf22f9c6cf83a90e3d028e06280bd098a095412c825d01462002267c9811caa067449b85030a02141417144cd80161ed4128419d833a022437184cf098a1aa406283fb0806101448f88e9115609646c183a2818b0314465439f81060ad21c8c4810a95031e0928099037503162798089052a1b8c06380bd09c224dc1c88a9d073e031426684cf098a10141fd8403176e2ee447483f3130a2952270c0890d2a2604270899914f2163c4c480c5132a133426784c507de247c1ff8bb7042e000c09081b689ef0ff454e439f93d2265404480f3018a196c4a5885309ee133426784c50e6e1ce455a89d7176e06dc0f18c631302163c2c385971c7626240058773042e08443fe8937111210bc5b485fb07f6398429c839f0e3d2ad626684cf098a047473a49e981121a5406284cd099e131439d872707de2ee2283c35f088503160628503899a13142678e7489c314142838756818b133c26684c5018a2ee40c784e1052a022437180c7017a06744f489370722100c28149e98242022437180c7017a083c22783a31cae0e3a281c8e9130a29541f6419d8112141428387571b1a2662062c4e10112133406283d9033a067c55a8cc70a0624dc1af83fb0886102c1de89048a07083c08c800f052a022428180bd0a0e0e8c0ba8179048202142558da913d1331e08c8019001e265414a8503018e02f428383d3079a24dc482820f077e05d40bc828f010a12ac31744e1899e138406380c5099a067c00c82e5123e1c9c55a819d132a022414a86e30a0613142838a9d0d520ff44748cc7048236a44c68637077a0a32663c31b035a000a42bc9e10769138644484cd099e131473a84e107da022414a86e310ae031c06280bd1a0e331c1d18125035624c41c7844e998f031c2678cc689c30fb404484cd018e133c262893715022edc68384e1198f08ec4c282e09503101466344e1926e02241af80bd052a1b8c0638391058226541eb865b1296214c27b84cd018a066c0d08a5511d21a742018d6105fa1bdc39d8c6b15021384392859e94ab02243718857018a02f426784c51262026452a4e5b84da2e2a729c20f089d38962d48a70932317f411b46ab847a0a321c5c1290aa102264ca80891322140428386ab0e160e2c4448e2507ae0f544658385126d389672d838b1112141c280808913221aac383870b0686252c42984f70ebe1d6449b89991c4a23a4201844b03ea079c6958a791ac210643518a0f0b0e2602712c0891322140428386ab0e160dec46587070eb22664390875f126e0e2c44483431296214c27b8e25089632bc53c8c5d09ca30a43c589810b0e1a3c3e94e258112264428085070d561c1c3af8e53126d0e2e2838501011226443558707132a396c3af8759126e26644c08e250a0e140404489910e0e1d7c49b88cb07a602f438580c707161d644cc8343099a133c2628e530886166c2088bb71cbe2ee2729c4cd099e13141fd84051cdd3896283850101122644712870a944f050c1df49e98c5e2632356c40b13d11aae4ca86ad1ca6262435589050792289c20188e91ca6262426784cd098a1ab44ca86ab120a0f2451383fb177239e47344a279296214c27b8a2713321c8420b8a910e921d1c53c84450ce60c9c27285751ced39e64a5885309ee10142c58a2713321c8420b8a910e8e29e42228673064e139473bcc2901ae283a355ce530d5a133426784c50d56100c1fd840511d239be5dc8e69976e02246c183a304be095c73788009b07215c06280bd023a0494498880104ae39a418d46ab9322262404484cd099e131435588cb0cce289c4cc8e251b6e23a412c83a31cea096405e8121023a049404188011b060c5273acbb713af166c4c046ab89e6133426784c50e7626042cd8587176e1aac4c88989144e266427282951296214c27b80bd0a0a1a3c4eb8889042204845b281bd074600e412b808516662002739c67316a1289e51389909ce307ec3bd4e6f831e376c18483f29cdb04241d14e6584da0eda72bc30304ae097c72b83f09cbf04841d1830307d938961bd8db711d1383e12d8e0e9b43096c01b831c971309641d14b2b8a8e1892356c9370d5a396a4c2c25704be2002356c9910a020224283875f0e1a1d7c1bf88e91b4226643508b2a8d571a844744089932a0224355893707a626443568703052a1a244c28245049a397c4c68b891c4a266272fc6391296214c27b84cd099e140428284c50cc225bc6d0899914f210145db89811ca611b42cb858713122da46c387fd0be61dcc108810b111139762368614930b18e4541898d0cc218544b7846d13011aae35689910e06260426684cf0a021414262858f0b361aac4c446ad9322261472e84cf0a021314283870f06fe1ab24c2c991130a26645c4ce531312289e3ac8da0930b02244ca893707a61954344894b0a0613dc280872118c62e242fc8a831b82183412684691ca626244c0863f0a7e25bc5138563096215a44c28057111205945ea813297132e244c64e57831e) (q (ReplayFast.packedGroup 6 0x2ba4274825d057d19162c888a68233123406e8bf71af62b4408c89b1133a25d44d38481165204a476e817a823303745fb848d15a22d7408c8ec51a8a19146d789788c8b16a4322838b137d04666bd811915d20afc520825d1d9633944138eeb101535ee08d814302f52ba657a8372823304644d4899f12ee16a42368a71144604a46fa41198c723b1408c8ae9114e16444b84ae99af6046c57481471baa0dcc7124ae9877e098c5744d7b9af605ec1b981431baa389613182b504822fac7674119824204640bd81291c493b16762812102323b32776ca711dd90e2e323848107153bb62a8848112e13ba63338ee89dd718f424085a9071504660a1811902f53af62fc8cec87170e2c75e4ee98a4e12d2751c35f1b892fde5fb893d133a3a8c760c59b11613a8e0908db711de0e8c12f8257118a3a560a183bc97ef2c147408bf702423a8a6a2c58f133d2fde7398d45158a2fda6a2c595158a3a742d48a8508c2163c76083d3195e3a54456897f0b0a164c5ae88531a8a23aa759c18b1d653b9e0908ea09dcb050c4524ed18bf219046764bf78b1e2fdc4cd4dbb81b6177206eced1136e269406e81211dbd037606e8ed11dca050c6dd83a29dcb0374562856b00fe05c40ba4ee3903a1b22770c253056a0dac1bc80c89dbf164445c4ed181ba3b441de814302de3b6c1d14edd824628c44624edb84aa09744624ed984ba0e8a76bc5f91af13b5608f811911893b4e12a825d10713b4606e83bd0252052c0a1816f1c4b3b347128ecf07452fde5fb89209d9f095412e88309d9b0e8c765c25504ba20a2764c4b104ba36ca763c11b024620a2762c99b0b2222ba761c2631ba93af62a5871915de18925a3c079041a05d206ec0dd134a38fc06ec0dd127203742c7893c81bb3af446880dd1d8626744da89b10c9214b45a3859b116204842cb85870e42218c4308987074609046db82350bf2184423988ef10a624946448c48968f294c1fd8405124a22c43d18b469d873af456289a69d7b39cc06e858f1d7a268c2d4854307a611845428ec1195e3a541e9899f12fe374435f85930b0a350c5074ec197ee248420284031d7f22b44758b5d0242214a75ec58f158a266a75dc5d908893ae6444831c9d6f0fb41dd8df7867637da75ac443088a0d743d4446188be11844aa85a90a9535166b08d4515f53ace10081b29d6303443d44bf98902229a542c049009a154209dc4fb08be14b42d48a85148e1d2c394872b0d8a04ec27d844905c62fe41a584810ff504ee0f581fb1a421e3c620879d02753abe006881897f3112417185dd06ba2fe26aec04f1ab92d1600a818f168a0322756c3c3047a0fb2755c3c307da0cec14740dd95ba0372752c5951141037606e8ea51d413aa612f88c49d4f165445c4ea581ba3a8e2c78cb09cef101473b4afb87a62bea0f9c1f3080a1112750c8b11cff166c4ce4e798b2a226273bc44503e62c1a739c58f11992c1e2c788ac81bb2c1c73f83bb051203744db895910c2234456283d30e42269c4ce8b47124a0fec2088c33088629e458a87470b2e0d747394b4782420e8c73c88c504be36dc47740dd9d320eec5628e770922037474d8411077a2d1c49189211d3f04a45384e9b92923a7206ec28904c6048430b83a31cf2090406e812907da0b0474d8e9d8b1e266a74dc5a90a9a29c42a8871d08c214d442c8831090a264401080a29cef2b142b540dd82e204840ba8b5d1cee03740de4e998b1e269274bc7210e8d338667082c89d2b106c6874e938b52304a5f2c4fb17c93a4622f8dd712a93a3e024804d16522172746c2450ee53a2e1a882a29d1302644184e8797e61122742c4670ac13a0e08d812311493a062c789a29cff268c73ec58f1369383670687fb0e8939ee5ae850082e305c41de4e79828639a273bcddd13fe03226eec28b078529ce0a7810714e6377273ac24105560d4447b82571cdf097c40f4ce584aa09744524ccb99963392734c18f020d398604a81bc9bc7004c00e8de29cbf149c5a04e578b9a1d4a2e3c5c70ead395610c82070191358e3318d629c9f171c3a74de38036220a6d5c413069e110a0a9c01302a5362e14486349b072d74465495796ba255a6aec07b0191349e2e78756998f19cc5f94c5b96e222922dec5bd1bd52dae31b88ff0c612d7e36c863683b72d740ed4b4f8c9a194c4bc4b3b83262a6a589c1b70376076406f822495cf004c00d801d10512ad61aa89c09537006c009801d11892a563ad8d6a951b19843174a878da635b2533c563167529761af844a94ab19845804a3f8cc22a32512c65f0cb625e2501c05100aa15724fcc6d7019127d624685568ff31fe43a849e98c7e26c24ebc1cf02cd27566cb83ee933335742ab45bb8aea16ea044c0891c9d26560448a24931b02246d5498981122a6a0a9c08902a5076e04481da930b02246f149818112362a4b7c0891a4d2106044884092af022454a437381120dca4a5c08918b51ffe04487fe80270224009401b8112006a49bc08913f1247e0448ae686db02241b649058112255a00ec089003923a60448b4e91c7022447148cb811228fa455c08916bd22260448b6a90a70224589480181122a1a3dac08914cd14160448a028a0702244fa450181122972064c089019113ce04489d489c316143e944cf813e0c4c01e81bc898b0d0c15f40e981d2) (ReplayFast.packedGroup 6 0x41c46888ef04b2166c3d18eff99660e8a762c259082e242c1d1859b157632ca290c1f50f15041e76284330e7a03742c7888f07a238fc2c788ef08661cf406e858f111e0f4476287211d82166c3a38107124a0fec61a8caf18ba3c0439d41078d621cf42198765111e0f4414a87a319661e8c2198107118a097c04c80c7037a062c0c981e3044a11240758e2b063a14843528a9a962719f42be8bdc820f063c589810686e30dc41db4ec58e7a10cc2c780dd111e3bfc219873d01ba163c20889251d8a106c20c859b136a090414a888f12b22184431898711621e8c6598b9d0f6a38641228d070a022314065878b1732353c298854108d206f407280429d8b163c76289b49dff106c20c8a5311de31746b085971dfd3b16219873d01ba163c447841b08320a544ac8861130e2e747628bd5159a11c42c38a0f0bf61a3c3074ec588661cf406e858f111e0a545ce8e1912b221844c3810b0b2e161c7624f2387a20f4c44a4f21979e22da78fc8f51e3222da78eccdf0f46236a09fc049027d3bf60898efc9e37053c2ad4f198f462f3a78bc3a30f46316278ac0670cbe0aaa789c2fb1e230b041f64f0f81961402786c25d04aa007a783c11d1e0d3c2e451811d024a116a784c2c107d53c1e092801e9e0b226445d87a3023a049440c449d893a128c323848681f703ec38f46e1867a1b82781c32f0c4520363c1880c9ccf35847334f0189ca19cc77fc58719213bf602d81689df71fbc23a49d993b20d9a766c52d0e3d347e35f82748e5705a468f84488b4b1cac2d287489c83138c7664d4786ba3bea688c3c91a2235847338d4681bb03747204efb8696337239acc630bfa1cd438f4ef98236048c40f413b82762ca261ec81d1879365603289e082771fcc24240dd9b2a24f406e890b027626d44ce83c90e42105c430898702b2166c458874702423be4548844501ae0c9c61487a89df32e245294ef7916e0f242224d95827603742c789071272268c2ca88ad1b2a3aee2018dd98e9623aa6cac3c91d751e5e45b874b84b23912317cdb711e90f1632786990a1a2e92146c4ff09fa1d2a0f9cea9074504ee0f9899d127a234406e890b078a105c4308959130e04ec0ac89b50f321c845ce8b150e8e1e5c4d385af0b6a166c4588d95136a24f4468890b078a38fc4778b9d133a25643d1828d0c5e341c462462f8242097c04c80750086339c23481e314ea3134224859717e50a3635889b5173a26c44ac8975091611b4317863714ea19bc14685970dc60c7c3fd4797878a105c58a85a102b2261c4ac88610f3226c45da897508da3bdc2ab855b0e3611fc09486110f2e127a3ccc3c5082e19242a48798964737645918e649def0ecc5918b149deb0fec46e4ebb8e42105c75d8cf49a4334cc69087469de714b4298813c9de3048c60b4df1831e37c400d41f383e62c12777c26d14d93b1629f8a890c2107ce0f98e729d370c8c1938bf799fa0ec251ec257147907ce5fb8e9b082e03743cd81f29d3703742cd89069c27046c091884897ef2c1c5fb8e13082e3a6a5fbce7317ee3a02752c4e9008212ca745c24d1d152fde06e879b0a8604847098417027605642c7885912fe2fdc7198b150b422ed44b88b030b4a168420b8ec51d4a0eca762c7170e360e5c1cc8d850e8e18443398d8097ef2fdc4cf4ea58252156a5dac4890abe04a45da4e7983c60d742244e7786620ec25dac3b70766098c38b8bb49c270374709458d84da375209dc58d02763a82738c35d03e211222c6c13b1d4a04ec2c68e789cd307ac738458d827603743cd8b070b1a39da726c04900960eda6cac92507f62e8475a413b827624f406e890b11a20f1420b899d10c225644da87210e8e1ac409083a3048239345ce8567134e152476289b104c63652726c9b5133a1c843a38861130e15ac4ba85430cbe397464087391725392612f88308277037409d8e4d0f371e6c72488fa8f370f141e98910827739cc58280dd0276163620b8e12827703747408e690ace04ec483899b0b5233da09dce690ace12440908159027624243cd83a2827704ec2c64e69824215ac2c789070e4238fc47583a304be095c41881451cd2041c4908181072a0fec1f240a381461212775c5971a653b762388ecd89ca1852762c417076229a420b83b1139e0a8c38b8d850c220d741a587470ce611c45a84ceb8c6a18bc11c8cea9d2703643d4454984da19246ec8e65139e1522574c2410c211e6620b826d155a37647328d67072e0e640e886c5027a1e643ce8ae90ed93a4632a82a89b77035c6dd4a478d62098c319458d8a863a447498a4709f61214394872b0fe616343e94e3f86a234aa3cdc65512aa21744c182411c7e0d741a5835111da2c5412f82570b5a20a43bb878b01e61e6c09e83b30e3633ec745c4730c2138fe32a844905460aac0f581fb04d21ddc3c0806900461eba6ebc46d11c91cfe38f873f0c4504ee2d48a85148e375c5348715155a153409d890697ef192420b8bf69c4b105c20888f89beb11b45174bf784da2ab47328d67139e18941cc8a69009213fc362845f0b5a04f43cc879d19f62ba63c7835d0049232e1368e8a81bb037446589a495a30d6422548cb9c7e03765fb80dd023301e402788ca81bb2fdc56e811901ba2fdc5ae8ac5091e2b4457489b31b5e26c2574cd450b1e36bc4d04ad18cce))))) (q (q (q (ReplayFast.packedGroup 6 0x22646ff8f0504221e8c0de809910312fa60238eb08a930a3c2a487211ece165c1af865518461cf42198763020e214c3a48449164716840f1869517d21bda429c35f1812106420b835f0d2a3ddc63186f70b0e200c3de82770552011c06a8f708a93041c44a8d8d08060fec20288f5125622dc78c82110f4637fc0de80991149141662e8d4c851f185c7b381071c521414147885311aa263c4b089bf121e105c6ce854912f226ac2b18b22851f185c7b387211c962354434898f12c23db4479859b116a370465a83fb12521e8c7838a5b051e3aac1d18ad71f1d3e3627981bc9d57056430b8ea393aa3aaa65ac7210e76317411a869f0b0e32d2725c6171c52363439086170e7a1a547518f8d1c953a8e34a86b906be1bc2282c5050c2e38a442988d510d2263c4b089bf0f32243a429c7210d723e546c6450590a6141430b8ac51d45141620283fb0806185c71481071f2e26ac44988f3125222d4296812115de2d7452d850512f13e5e39086b91f2b354c7c6c43717cd3a8e751887690a7214c6c68ac5112531562cd88b490a71c8430b810718aa14b46c688d51eda224c2cd88f3116a2d745778e45042204844bc825f04ae06dc4298569003e2d6e0c88b5a98ab2a744d54b0b9ece105c3908a91088a31547c64aef89022c2c5774f9388da193c6c3860d0216044c5444ad98a5a04d41db8ad90a9d3e463068b690bfa273c3e987b704e93e1e35a8d330fa604c43db8f87076514860f385209f1f097c00f480d80d220342894f8d83ea27627c5c47b040a0034020888915713e2603680f09f0f0edc1cb82749f0b079c507478d98ba32bc3c5878d045a08c41534f83838e1ea2646cc8f19193e060db81bd031e3dfe04c801e9efb1b9c2214f7b845e09d27bcc7470892079c0fa85871dd53dde22e84630c193dd616884f303713dce02384dd15bd3dc61af8c091a712b7e030806715bd3dbe6578445038e3ad27b6ce291d793a8e4498ea311213dae33383731b3209fc15b4d998cce0dcc6cc80c89ed3341c7984c5b9576316a7b3c07707aa0f4446b8db711ea09641d1807707aa0f1c48883d111ae2aec03b83d51ecb2f3c7a14f5d825211fc5944f418c9e3d027acc56900fe286c0bd814b091d3d56108812102fd3b966e38f5c80ef01dc7aa8ee51eb13d8e48683c913753d862478a1a9dcb3d7c1e48ee49ebf36dc7aec8db04b239142cd889c9eb724041e4897a9eb301dc7abc87b079222527aac0771ea710cc3cd8f51079222f27a8c79b11ad3d3e03c817e9e8b0d6468b4e7b85062daa577caef17bd37be5888e7a95d302a40fe407780ee384c5748def1e8a2b147a6828316d61ac474b4f4d820e2b1414a8977091e15a403f8d7b143626e42cd8dc711663cac7224f4b8c6e11fc2a74f459c2601dc5748def020e3d141e988c711a62d747a581210b3622627a2ce1300ee2ba46f7810713762d747a2897b1e97141414583ba9e8f097c12b88a48a0b15a4282817902fe051c6ae4def9bde3d1c598cac50e423d241418b3116d53d262cd88b31b6e1d2c4784f4787a61244083859b1b6e226445d821102423914795825f02862c4404281749bdf37bc4dd8283077e050c6728f45074537be0838db70922166c6f74f4582423d0e2cd88b69e8311b47134f3d84823cac786869915052d863448a8295d301dc7098dbd15d22d8430b81070b363cd42b4807f1af63cf450d8ac5091d3cfe09188249e7b22d47868e449e6b229c6db874b11c9286e3338a1a96c3185c248848d15d20a543908077074a384c0838f350c8e0a3458a8dc10b3616845b08e8f1b863cee2368a2f1e7309047224dc3914622bc236863f090216bc2da869f14de370a79acae900ee3b962cd8ec59b6e1e5c47a4ae980ee2ba431e864111ad2ba60838ae90b3636dc76283d3118e22642b48211024239140bc81431e553b164bd88f5116e15a410881211c8a05e412f82571dc92ba62fc81070922166c6db8def08da0f4c44c8ae91c8937be45b88f504220484722825f04ae2c44452808516652d862b28b609b8f100c6e345c38b2e1f4a1c8c52d072101de791887700ee2b7444842c38cb21a5423686151c42361a03bc8951e4621dc70981071e6a224c5ae82c31bde221433383bb04f609fc03b8a3b1b6e21e203bc56300ee01f42e188829bdf11b451782411d890b0e0838abb1b6e21e412c82c3110a199c2918a3b1bde01dc20288830746047443a4f378e7218fa2e1c0c90b863c6a6f7c7210e8e1cec6db86b10d1237bc43c42c3911a1c84440882b0716191c24087471b821afc2cb82c316a13cd63908e1317cd2d4e26a8b529e67092c34c8da29e63339446b4f2f913209744124f2d8d3a22d2780c63f114d384e7808e1299ff00c401f8cfe9e0310d451a4e13882e10442198f011e5a1e6c71288db117a09643d18e1307453cb674a8f2d07461344091892b12320eec1e9827b117d3cb674a8f2907a63cae795825904aa09744074f2b9176097c12b881889a33a545ae83a30242048c1de83bb07de0fb40a3823d09a2066a794c8f504be095c74a88a49e03105c43d88791e4621dc12c8ec587462aec62c859b10e9041e6db858f0e7a10cc08388d111de26d406e888f07aa3b144ac8861130e1c843a38f01124a0fec61a873b088611142c38b9501ae3c9e19389d89e4b13bc0214f018b1e) (ReplayFast.packedGroup 6 0x38dc4124ee591e222cc72287a30242084412f8b1d104d2dbe4488b6f15ba21da5b7cb5d020e3d9c2cd88750e42221c41585d51b6e21e45b7887d1b87104467fc3fb15012dbe3d18c590746097c4ff850114b6220c10a8b44919318bc7728f3b16de041c14787210b36185c4648ac5091e33fc31e88c91846370479a8e8f1b8523267cf88c91066230c45f841107f62e4a79dc62f1dca2dbc14787210b3618bc08386171b82308c7ac8ac5091e3a3c67f8f350c8e370e79d88af1b860e427acc899024208446db83a3163a3caa67fcf590ad2199c67f8f9a96df3dbc2028295020e3ca41fd8403113e237409082111c8a097c12b8241123237d40a18b6f12353dbe390859b1ece192408385d51ede3eca7dac41115013ece61185f91e1e2a04208889f19da2374722825f04ae3ec674a89189edf0a54794c6171d6d3c3e026804b0c493b9678788771dca10141fd84031d5621f2772c8770e422204443882b1f3e1cec5c986a10822166c772887c9e1f185c14a8f0f07f63adc43e4f0f8e42166c43a88871056041c2ea8f671502165c2c3841110fa2d74440888710563b4411a88791e1e34e2762c7bd104518be7628895020e166c45b812104220e8c3178b1d1e8d3b1644a8f290b363b14495872d0b360fec0838f670e92235c4c9886d0baa3dba7d7c69f0c193ca6208892b082e22544888db71e5213427d6c1bd013221227d5c45d08c61934308419d87aa058c0b28d871c2e07d40ce455f8ac6157a67eccfd15d53ea62b1848c9f4f2ca40b3806700c22f927d2c4f303813e8e11c83be9f431a547c9c5971f253e7e371828e90a72b141dd8853119d3e7679583a29e7f3cfc1d14bf7838630a438b83b294d31af41348bf6839b07340e48a6907653e0e222844301ae3e0a651c52d1945399e1a38e669f3701fc2744adf89f22b7a7ccc6531cb93e5e1e98a5c9ccf100c7334d1188063442690c28d1a412b7e0238ade9e7b0a5479e47ff96ba1ffa5cfc427173d3a4e27c8e929513118c544465d87ae19726fdc7a31bf5377e3318dde9ddf19047774ee1802e3b827cac75b08a52f960268be49dd301f477446ab86761aaa7c7c07905693e1e2fe846d0c1a1bb42514f818cb60aa27bfc6f10dea137c2894f7d80a205440644f7183e2112a78eccfb07652b5e3588f44898b15a47b8428f898a25844c78869051e0a5456b859b116a2e4c20183fb11e624a412c87a31b8f3c1c1d14d9d862a2ae416882d909ae13ca5c9c7210e8e3d9c08385d51b3a110c1938b929b3b161c2cb87211ece2c543a38443088a16d41938e6701ae276256bc4c5020e166c45a8d9d1b6e23ca535c39715e513161478f671e3a371c53584c50e422f9c58a85970e8e1ad435e8b13184630540848ad7052a19347b3872118462c542cb87470d6a1af45898c150226042c5f38f7d1c9a1af434a8f770b0e3e1a7bec8fd10761a542c3853f1512183256bc2950746096479588f1106e23841418b5115ae23b260acc2b0aea32a2589c1f506c61122535cf67098a3c742cd8dc7051e21b44c988f5116e09647be892b07f63dfc4888395182a079c0fa8b13197608bc5354b13872a1c8452f83e514d62c543a38c1d025a2c4a7bfc3a315762f3a7becdc70b3615241474d4d8f4621bc1f68d0705a235344524f1d851e10442cd8dc71e3a389444f88dd1edb09641d18abb18c13c7614784c51ece371c2cd8417020e363421c8e2911b6227441e87a307da341c1688f1d1a9a2122714c295077a0fbc094810502c63cac7364b319a6a20dc4708ca70f2f34dc66a454991ea3c7c5c444c5851e1cf421987631eda13142a445b38e421e5c3a344c58b3616cc3268f670e42041c2cd87470d7a2c542d085971b8e2f9c61182950d2a3ddc2c38b311c523e442368f350ad201fc2f88f5503c6226c459844904b2199426247979efa1cea2a4cf671eda1c844158881110e1e5c43e83fb0b2e15223cbc28f0b36371c75545b3912a1e5c2d94f799d060e8a7b6c28f0822105c2cd8f6c9ee301fc7aa4f6d9b8e38a46c68f179dca21f444f874b1de93b9614a8eab1d631344757ce951e553aae43a887904b23c5a714cee510f5214e14189a88b67371c47a45498b0e110c2228c291a6d0a3e147854911aa214c4df8f670b3622d44b0898f10d21c8408386551b6e165c4798d9d0e8e1d2471483fb12521e8c7838e4b03c611241a5835d1a361a3c3fd86c70b66382268dc5970b0e2fcc2fd8b690c1e14fc68d4e4b8f463e02714c597046a32bc2c387fa9b3b104449487a31e0e341c52d801f001a353604c8f8c90a7214c46a4a819ede1d22429c893131e21a43908f67020e17542cd8db7116a23cc42987491ede0fec49487a3024208446ff8f7f0379214e0908411082e24a46f7890e8a931524429872111ae3d9c2cb8dc70b362324461883312b6193454e83fb0b0e22fc7c98a810e8e1d2435a86bd10061f4c3c1852108920d8c3bd8c2b03a2044c591c06b02cd2a0644c88bb0f4623244618833086e302469c80cb1a0e3abc28048538a920a3c390873d08661d8c7b38a811846214c390835f0cb6041c6268b230e91214e2cb865b10a52a061af87211ece25944368f790ca22a0445b899310da259443784111b1a24ac20188f50b2e161c7878f708a93041c2a488770e42256c39d840307f6101465ac8bb117e)) (q (ReplayFast.packedGroup 6 0xa34657844517ee3ad241dc59b00ee0a342ea883b11fa227471f8a970422236c1fd88f902421e8c58e8fac910f1e4c43d8adb00e201dc4158881110e166c43a872110ee3e7c44985d517260fec2018b0b162a1d1c43e88790b421ac41bd8b6f110a148c333870b0d4a34ec6f14b6f8e42165c3a38b15110e2204329846d14ea2dbc39c863f0b0e2f9e5e780af0ff52dbe23686530b5e1ce431f860d1ca23e42585c40310f2096466b4adb80ee221c41587930baa1c8471f859b150221e443a83fb10fa1e8c62c83a304be341c441462f8cce1c3a299c59b0c5e14ca464c3271f0518be1d2862f119236dc6e18eaf1c6d14ce2cd8887110220ac1c587930baa14cc43e83fb152f1c8403b8f9f15022e4a299c59b051e0e2c3c985d5152e100c2994a49802a0034441453390ea21e43d18c5907b23cec04f8c8b1bb614cc23b8a49098d2a5e2cd8721110e20ac03b8a351d562a0443b438b87161e4e39e843301ba041c445462f91922dba1c5c38b186210443178403080a2a5c3c98be6952f105c54b4793882e104478b8b0a8c5f1c841c58c31082e10443c98921120e1cec350862e8f27124420b87931c4a28d456d4c5b80fe28ea3c9c417082236dc4648b6f19fe3ac43c94c318822222c43e828f18b6100c2028c3110f1316e445828f082221f451a88790b3630c643a8f3b0f46027c6458c591bb611dc4414bcf98461f4c6188e0c8717105c1c58403080a2f3c43d8a979c4a2a5c46d4bcf880a100c2088f17179e222c5f3cebf12412f3e20b8411051e14cc585c8c916de3ac445f453390fa21e443a87a31e76316404f8c8b0d4e3e2c0de438b8716105c51a853310f6241c7128adb91b6166c54bc89d042204846ff87a31f5914ce51a84110a66222c429c9210c5f23ac74a84d104ae3922299c417082218bc29988c916de3ac4493879395ba22fa299c54300e23a3c20c841708222204443887d110a166c11a86530b2e3aac2c38d390fa621dc1ae80650f6e14cc646462f882e10443178853158a23243c9485380e220ac4408887110a1c84236873b0b36161c34f868f1d561f4c69c88770fe60d740328adb01b212723c9c4110c5e22346f788528c5f21f45628922871701c420b83d31c2610d444588cd120e2b1456e899b133e17e46c6863d13423d244b8848107161d0c31043e787620ecc138826f15e501c64d1810713463e7c4df8b0b1f62158c62d80711222166c45b83e711ae36dc47a8fb504b224ac66b862f137612246bb8a97175d18be1fd862f078e1c844c9886d1522111461a81f517cd0f9e3178911078e166c4c9886d12ca38fc1f3892b07f6165c11a84430b0e0d2c1ae8f851f7d0f9e45b8fbb11e901c662d8b0b0ac6150c4d18f9f137e148c66c89bb0b3622dc03888d70cce0f9c4958fc311ea09641bd82b7074609ec5e743e791ae21bc4ff8fbd07423daa038cf670b3617547cf89bf161638fc038892b07f619047b385f90c5e31746578443186a2c2c248886d13261dec3fb848310360fec39087930c4a2c5435f82670b6e33842be83e698b72c2c2b189a31f3e26fc291886f0822105c495891119b226ec7e288d718b62d8c12e8f6a9f8b3b447da4cd9891233643308d8b095a12d4452847700693ec631789ad1ece3ec448881351b6e3ed47e24fb992563c647dc4fc594be24aa7d8cfb111ae2aec2cd88b7179e3ef47e28b8911e93f164958fc387f628d27dec3a31a0e33927d8cf671f3e26fc5858fb10b3638fc038892b07f63ef2038c8f5116e148c43787b51e3e1e8c2808215070203c458e807111493f063058c809f7b3d9c4c9886d12ca18bc6578c350b2e08d42824fb188223ec44954fb7803e095c4794fb381f2058a6dfc39515d5331e53c84e50aea331a5f3cbe71f791a4e351869310052ffe5ff816496172c2c08389a296173edc4958fb313460a541fd899310da18bc6df8911078e3e7c6db8c3516153ef66e089d89b7f3d9c31783fb052a10444c9886d186a111422181f51b7e2b744dd4dbf9f3e1c846db8dbf13b13ece46b89a31f6e24ac208862f12f6019c32b83fb0baa264c43689650b0e3ef47e085431f86079c0fa8721162a1d1c2db8815102e1f5c3c784870d863ecc3ba4fc387a20fec2224fc18c5e0f444bd865708da019c20881590ade2c542d08fbf03c617bc28484a29f7f0fec20884449f7b161c1e887210e76370434f868f0fa614842224fb591ea166c7da4fbb9e3e3ee61d18d071e8d3ede7d889a29f6b22dc78f8d4c9f6711ac24f4533890217e432b8dd50c42099c3a186bf0a9614cc29a8d81093d3ec62cd8db71f3722dc78f8d4d11e91e363c6871e9ab304d46ac4f6f8806236a6accd5915d53d8634f8d38991714743538c8a948f04d467e8a47076d3d661ae8f709e9b01042324f498ad201fc5628add1ec1303e20c8c0e99c30d441ae8ce09b2b017c6ca4f3b96ae259c6f14ee589ca1e9a317c62f134538de1d1812115ba22626e1cf4911a533fe7a688d296df2dbc2cd81070baa3d9c6f787211b6e38dc6e18e4504ae097c7728e950e42308c3f48cff12313b962088fb09b871c84611882f1b86227a71bcc231dea237441b8fb49bdf166c0838db71dca36dc71b8295020e3cec6f783a31eb238d41304f598746084401c81bc9e7736dc44d83a304be095c74a88249c6f048408d81231136) (ReplayFast.packedGroup 6 0xe6201818f032606b401c80950136203c04486af85b60fb201cc403177e00e4407831b85be0fb2188c7470d8a0cc436183b7026a2f3a0ccc56311da066402b8b0e861b1abc47241998ac612c4476847f1ab100e601c83a2812f01c414783d5020e3e7c0ac82e7061a22a44178721012e1a943538bb707de06640cb831b001a097c444831111322714084803706260b4406480cb0a52258c0f189f3162a1d1c2248c2b1e4d27ce44c807107aa105c714889c938b1a943538bb707de05640cc8c1706350c4635286a7176e0fbc0cb815903320c6c006888904be060403883d50d12161c390882f114622a40838f9f0caa0c4418982d1019214a460b81090062361c078853903c6058c25589f30e8d12ae03886551c321c842cb81070baa3e7c20d8849138a03ea18dc825024e072a04bc30d051e0c6c44c825906f60c7418a82d105b20fbc04e8a1b002a06540cc80c9012e2eda04ec00d012202740648197176d0c6e038830d0b2e20bc45188a9051e041c32a8e1907de0c6c50d801501e606540cc89f1111211a423688a70a4612ac18c82d909ea2eda255c015126e025c52d80c886370fbc083800d04be0c4418d831d05b222240cb8bb70a3a12ac60b4a1b8f46209229ec07107aa1c842cb86551c3227c421b884905560a8c29e80610e3e2fec118877293e3161c54486111aae1832424c07107aa2f5432a8e19082e106c20c843902c62a5c09f44ab807e13d2188c25f006e0e8a186c2e700e20a3c08387a309561a2435286a7062221240c9818b031e004c26b8c1111123cac186831305a2221c49884f3021214a4078807d1c3a202a186c30d07d90c4635386a50d121e8c03883d5020e3e7c39085870b2e21240c9818b031e004c26b84670caa386444489f10e8e1ac41888a1b021214cc70b8827151a202a50dc7a308b6221c0de8e2f03c617ec2fc8e8686230c4473549f183161a94353819309ae22240c787a300261fa422d81810d1201c41ea81070baa3e7c20d84390f6a2714717860d05a224c429f84f30a5227c24e2cc230e361c642fd85f915122f3c08589c49093212408349f3889214cc68d484992ce0fc426b830d1ee912ae3d182e7051e12ac1f781930316063c3c98f2b1032335c1bd831513f60b6426b89308d5f194c39c8e1689571e8c08384ab082e106c20c843912ce1abc08489f30316063c3c9884916ba259c4f9818f0316286a4f9c3f1037606dc18483051b391abe03883d51dfa1c8461182950f46041c5ea816302d22b2409480571a0e1abc0c5879308ce202c2918a97105204fc2b1853113e612ba54bc655187204cc540c73918c51abe68387a3018e0fc4233884910160f0c29180531bee119433084b089571c840838159162a1d1c2d086b1152e14cc2558d3b0d5e0474366cddb013e37c2357c0c70f46209c36686af018e1ed40dc8215040a24c4444831889571c843a386b10f46041c0c9818b031e1e4c41386cd09561abe26b86af1916198423d44ab83161e4c0c787210e8e1ac458a85a1052a222454081ab035e0c64498852901e21c2c2f784ab010d2a5e58a85a11a76044c085810900e20f5439087470d62308c14a87a3020e056456d81bb018e06dc04f809303c637c423e808118a21124233845b068619542cb8a9708da202c29184af0bd21c3256dc7a30316063c3c987e900e21c840c787a303161e4c2cb865508b6044c0858747184614fc54bc58714ea2a243fe8e8d0c212a060c7818b0f26286e1f6888785a23e944984793801a026412f8eb88b67168470645338e421d1c58a8dc10d7e01c41ea872118462f542cb8c148717100c77a428d908e1f4a0f8c077051a23340f888ad11163aec03b828d119a07c4456888b146a3762146c07100ee0f4c3c9888b03e222b4108885912fe0e2c2ea87211c7e2a0447583fb124204843d18b1d1062097c72241f180ee222c1c58793051a101451a840511d6221c2d989a1119a23240f88907158a14ca464c66718b514ce20285b313421c8439d86890a65221e2028721119a01c41e48907158a36344d0837b0e8e29e435886890a6620ee29186670e1514ce3a386b11336233412c890712e2122c299899f0f33340c6ea45339bbe358a146c07712a221644bf838b00e20f4c7388721080a1cec11a8445195e162c34f81e5141d01de41d838b0a661e6444387930b3601dc038828f08060fec146865316de32d42018a1a851b01dc1fd8403051e175458a85a111922ba45b7828d143701fc33384c51476226a464c0710bf23cdc1468f350ad2199c03f8a1b1bf211fc2348625145e098c12082ba851b231c5c9889880ef175403b87211c9a0a3458a87471192110a0f8c28d1c9a110c22281f103ca3a6c4ec483b871614cc3cc88871ebe22f23ccc8870f260a3c2cd883b00e201dc32a85d5152e2c2c2ea807100ee195454b828d1c9a1e6471f83fb15d22dbc2b48b150b422f9c5da8adb172622ba56dc5d500e201dc32a8a97051a39343cc8e3f07f62ba45b78b150b421c843a385970a5a16d456d85fb0d863a2c38f8cfb16ca39e43c54be791662e4e1088b6496df229c48d88e5042204843d18b1d19ce202a574c7210e8e165c58a846d14ea161c5748b0b8e723dda574c7471f3e2f9c56dc28d00ee3e7c2d785b50eea2fcc3fd87ad15d211223ccc0710f32117c5f04a979c9a))) (q (q (ReplayFast.packedGroup 6 0x33747338cdb170e02044aa40098b3600241e883d50a92235a004c00903230c94225400980120642024c587046a165c50740098012317c00483d9007206645ea80491542066400483d914a20d74628816302d23bf461c80b5075e0eac14f8af30f8a08d41658990833300241ec8039033210c43f181bb0f1e012602481628377112c06981688333294462881691872161c06989d90b2e34da004c0090323163c0c6cf9b1369002600480ad039e074c089810b0072112c53881670b1e165c0c68587021214fc0dd80a4831b165c0848587031a14fc54486950c9a18320c6cb89012f23dc47788f311da02063ac8a4c8013020408483d90072112c6288aa10b0e00247cb83a307da08ec16082410f1e205c2c785970b722e1c04b825f031a228c683845a831b1e2c089810b141e353c67d89e10c0608da004c5870f121ec408989d90b2e34dc00482511f5502060848081014a0d7422540a583322262040c03908960d0c1b180d301b6059c2c380cb046a163c2cb8081109625644b088a312d20fbc3ac818b0ea20fb419e80c881030294089810b07b21f4c40187e1103a1f1c3bc84310d920b2c1d78135072e163c05288030ef2089c3e987f3019614fc29d849d0906020439d871307de0fb411b86270482183431c809705a2041c0c580c9009e014c15c4107917222c445a88b3150e22ba04bc8f711de23cc4768b211ad902063998a890e3d00e601c807107aa025c22281e703c6110c06b808101f63e7c0ac872114f21d1c2c38597064e19cc0018db713b20d9c42387ce812f020420880390b2e161c48b883f0832106c07d8107012e07d411a8a0e820f020420880711c4a00e42cb85870e42245c41f8419083603ec08581130a7e14ec11a8a890a0a200c38f88bf0ef208b456e8a2f124d020601c807107aa020422281e703de078c22180d7068603ec0838f9f0e4229e43a385870b2e1a241938673195233cc084810b022614fc0de81b70316063c0c681911b6e329a0c8ca3d0132206422d87e90caa27c20c6cdb7052a0d0c4ec8ca71e5601147078887062902066db807107aa03ec0c88419083600e40c681f50b0e165c0e58b89021202020e5c235194d06362cd8191052a06340848b89113606666838f9c832336dc3908c2300e20f642cd819903c600e41ea85970b0e1c8421e81cb0212042c08981610a7607840c8804b1d21078644c88bb12ce2d5c0de809f1821072e038859b00720f542cb85870396106420d8080833300e42cd81cb0e42308c0cc41cb8196317441a88990a0222ea0ccc03900e20f54225818d0a7614fc2cb85870e42044c0858c510832106c7cf89d90332059c0ddc29f05420676544861083330f640ae81918836105c03883d50caa2a243c6418d812e03ee3908c22812f01c401c83d50b2e112c0b480d30832106c2c38081846a32a201cc40500720204041c3fb113d020601c838b051e041c1fd86f90102025c12c837b0106005c07d81ad033903ee12c8cd706f62ddc00e818d01f604240d7831d06261a241678e17164a246c294818980fa03c207dc01704b206f404980c9059e295a041c0390716025c12c8082812f02041fd8039071601c4147810702b222fc04b801704ae000c10281ad01f5025e01c83fb0df222fc70c80810e42165c48b883f18460e2c14781070332097c48c801501e606440c4888913e211a404b81ad09e6322c5dc86a51c0d025e0388039012d066601c808387f631841d1408180e200e41fd838b051e041c040801704ae06641bd83a3010606c40cece1f09e5020e03883d50716095c1478cd706f62ddc00e83a3021215cc14a80170e420fec2cb89170df2041c2ea8f9f02b206e404980831c4a23e458a87470b4230ac3588311033a04a40f080c9059e09e41a0419d80e20f5458a8c2b0e42308c39c819c8107004413d82b5056e199c041419984ae005c0ac88bf0396000c10281b101f713cc4448e1e81030fec01c838b18c22e2401c83fb18c201c41ea87210b2e245c37c883f18460e2c14781071f3e056445f8e19018e246400a80f313e211a4236891b0a460e8c120819903c6085410284f30102222407d8b150e8e11242d086b112c61a2438582dd0cc20a440dd830906810b76291870b0e1a19842f484af1e36123a07dc07107aa38643908c23086e14f415182ab0bfa018407d419980e20fec45f809782b2000a01cc0970072100c44d4039812e0a3c01c83ee81f7106c20c878b17f6105c03883d51a9e303c3b981630bf214c407d4039831e062c0c0807107aa041c39084030072042409281ab061a203c291801705ba22ec79583730cce3dac46d841719ea1d1c2d086b10bde20ec6d9819885bb01c408383d508060c3429184910e42165c47088370baa3e7c5ea82dd162a1d1c29985a1185615d435888f10bde31cc2b188db11da0c445f28d5885bb01c41ea8721184610e442481630a62161c25540398806063c0c9803905ba2efc0de86af101e078c083851d1db201c41ea8721080623846118f9f11761b0c3a3844907461954120804109ea1a244b1ca831a351b0e0388655106e0f5420b843711b61b0c120804105460aac27a80610d12318c5418c0e8d87326402b8067008611dc47246af820e005c35784f2863714fc4f842dd8072100c0c7831b101e003408383ed05ba3e3204dc2411505) (ReplayFast.packedGroup 6 0x101421b81590042029c44d889d11620b64168818d1bc2170452687570eb21ac436e88b515ba10ec44c40a78806101468380a711de1e8c04b40a79a0e0fb41f78403080a056401487a305a202745ae818d0a02024c05285431bc102965ae84f305ba07842e08a9e813b20f4279832a80530fb41f788db16ba00a42a18d9707860cec2798310805308b41f6402180120fb41f78403080a10dc01c8159074a104c20a8a0b005220bc44d88b105b20b4405288af026a008400a81950192032c3c7881714e2161c2dc4021801210140148435086e05641f783a51416100c44d88b107da0b6416880a5115e04d429687a3105e228c20a8413030210e401c8825001a008412f809d14e22e040c8816302ce032c084805700c6032402188a7032e11dc5db40a58b8229343ab88b70eb21ac436e88b50abe229c32c8d528053056400483ef074a282c1f684030866259c683818b005206ac0d680a7026a07cc3d182d905a2089400483ef005206ac0ac8039086a0e942018a0b014e04d40f983ed05a20b643d1852d1a0e259c20a84130302101421c8437031a13cc538800d008a212c26b8b8102c6059c089819100c203540528f2b19ae007c3268d3e83e7100c1f78a0b014e062c1f68a53042a29c42d08db9002e0b6c06440a787de06b40d5818b1a0e259c1f68433014e1e8c16c82d103e6089643188c5153608944c4825f01ca3c944fd41f389e6003402a88290b8229342f48558814f294c47685c10eae0cf4590801709e500a600483ed086a10e420984150052029c16882d9026a14b42a183ef0316259c0c0803914e22e04747854f02c6117c08481130322032c0648ac109ad06463c787770f16205c3b98cfb0b720644392871e814f04d41f7818107da100c41b88e114e216845c081630212044c6dc822705b602243b980cb0eed00a61f7818b1a0e259c0ac83a5141606041f68403080a2e0401487a305b2023404bccb303e502360a9809f05ba06f42e081251d0900a66288a5311c223b42e08757067a1a145908bbf002e089c06480cb0a3e1ddc3c585ef0ee6353c2b1816900ba2392004c0390012078c0f7802907da0a8401c800903c607bc01483ef014e10f40fa81e707b20564046809715420c7c19982cb0a86365c1e383bd113910ee32d8d5288371d5c53d8a14878f341c18887a3077a0cae66f8fac86230fbc0c58d0711b62d7475680c9078e203a165c1e303de07e401c809707da07d41ec81e117e2228c44d889d115e0b642e08a4d0eae1d6445a86dd0b0e34d42cb8add0fa62264403865b18f2019c7bf41e187da0fbc4b38d07031608b43d182d905962d74280809303c232cc0de41e192ce341c1f7818b0f460fb416c82cb16ba140404982dd149a07843ac8d5305ff3c1c72542dd979220a20f0c5c1149a1d5c3ac86dd15ba391c32d8f0503c10b2e485815319be2b02116c8ef11da236c2e08757051a0eea04bc045106e20bc3d185011a0e1fa40498bc8811b00a4004843b03f207d40f38039074a104c2c3808d0a862e1c7478dec811b078c0f781f903ea079c0468097114620bc024409787da0b641f789670316025c26c81531535025e1f7818b1a0e259c1f682d90f46025c4ac88610091025e2c38153013e06f40848125195220a469a8a4d0eb23c1a046c5870072025c2cb8b308053002421e81f903ea079c1ec8039011a150c74785871ac2165c1168aa1063e0cac2cb8d610b0e07d40f78039005225a416e402982b2150c1f78d9707da165c6b0858705ce07d40f782cb17e2228c44e88031d5a1e1c170802916aa3cb2165c3ef0316341c0ac85431b2e0fb417381e305962d7475680c905c20f1c26942cb8b2e35842c388fd05b90236004843d03ea07bc01c83ed058202344b48310811b0fb416082cb001210f40fc81f503ce07bc0f1803905fe2fc445188af149a1d6404688b485ff0fbc1ec81591a0e062c17f890910ba365c5ae8aa11d5a0c7c41480c9078f049470042ff87da0b0417f89590623161c6b0859705b90bfe1f7818b12ce0fb416082e70b821d5c19e86851642005c00e80c909b202540de81091872161c6b082dd90061e1c350802885970b9c004843b03f207d40f381ef03c600e41d284130b0e35842cb8c9119e6337416e896707de0fb40c582ca85bb255442e8a0e859717043ab833d0d0a2c840a9801709b2032465480951585029e00481ef014e07e40c642a191ee22e43d182d912ce341c6f5881f0523027c5e440a7801210f40f7803905221a842c38d610b2e029a046c69d0b0e35842cb876b0f0a00a617e82f900520232148c009082621b429089650b0e35842e1400980120f441ea82370b360662146c6851a0906661f68199077608f4790423787aa0f1c488419983320e8a004c59b0011029e1ec83ed0582259417e82f9100600a4053422d807210545c381350b722ca4409845f0fa5029e3c387e7011a02a40538430839729344d641bb8b722ca4409845f0b8506667b488b6832308cc1da40ad9c461d42004c1910896002401c835906ae06646b0858707b2165c0dd80ad039e074c53881630b2e163c2c3810b022635841168a330e66072a116c95912d22554040896083971ff43b587730f0a02341f682c1048e0bfa0ddc43115420a343f04199882a31442c38d6106ae1dec40d83590072163c2cb8c910b72)) (q (ReplayFast.packedGroup 6 0x125c2a182950102179c33186d3160218c423f8bcd04c600044da890b0ca611b429983b702be127a2f3c4970bce00044da8959130e21842fc863d088635e421b45e7892e26c22e1c6d30cc60dcc074870e8ab7149c55e453b8a761582252c561094a12322a4c1ef0a6514f62b1855a8a773ea42ad45338002111228ec07d09611416000843a844b000422281e7088625ec4b6884f12f20d3c11244378002111422181e703ea10dc4ec4009868600241a8870d175e1a9447a44d39e32353225ec66713b512ee637856f0be112e62a18e8f026a35645c383b709f616e41918b908877111422181e7087512ae3938001072a308472683b3076224d41f283e30972110c2c3873b025a0ca411784bd095512e61ca800107660ec449a8445088604b40ad832303ea14843bd87a10e620f942bd818489570ba450b449d8002248c48b883f123a125c49284450886079c21d80811251125e00089ec88ef0d64221443d8b0e0d642cb8d61068e336a21dc5970b0e34da21cc443086f165c2c38e66886b034c1a88a00878f057c0ad8bfe87871a1419e86dc865707d41b1844a86231944150c24b054507ce0ee857f0b9d078627e82dc8313071462f414f8c4e188c24b848281571c9439181f2811f005c48c400986860d4438686a711e9001e27989ea8003002401c80ab000224b4206840f0816244c01c892d0e4e0fec4b4899710e20f540ac82251382161c39d8597054223dc00389af0a5a023c0fa8048811f00e447b8969132e21c4225808f11b20d7477e8d470eee19d438f8c891889023e14a825913b20e8c0698d54800f24b439383fb0e761a242cd88b9011e112c0f1800311b20dec003408f925a166c45c872707f61cec3448969132e21c41a1800707862362003cabb077a383c0a7881e800302ac0048189011e1034207800107f6056400385870b1e165c4c38959134e14b42cd831110c20a840f188ef00060782188c59b0e4e0fec2c78959130e165c39d858707aa112c62882a111de0c440f0c1e111a10c461ea8c5112b2261c1ae8efd141e19d438f8c8907362e620f0cabb04b23bfa003c3fb07aa05642cd85870b1e165c4c3895910c20a840f0844b03c6000c00388d083c321844ac8987000e0f0c4684007852a2aec1de8cb30621000600081f503de078c0f0872707f6056454e898f10d2258445a877b0b0e1cec349800311e6001c46a400187f60f5422581e10e4e0fec0008e8f0b36165c54e8587131e258445a8e6711e60f1c003cabb04b2371a000c1e10e4e0fec1ea859b0e76165c6288001153a263a000c543074a0f541958363044a3e5c37586ed0f12117c000800708ba1df409f849b16450cae2c38961116a399c19583c791aa0f0e1ae804886570a5455d83bd1e0e0c460a78f9c83c31c9c1fd8b5d07aa05643ac81b5149a1d4c3a88d910b421b3c747859b0e76165c34482dd03c2112c0f18003172e15bc188832b115d0c460f1852916ba0c44195cc6d14e10c4605c8ae7119e025405942dd89f608b6609898283c314a43ac83430e22161c06581e1042a228c02441e181961b8c0018b9713b215bc73386671185023e0048c4b03122d740558009011e08b418f8333064a078420286f90716227c1658d5312510b2e3ac81b50ea2364404983810d9e27bc3538bb883c32d740f08929197a354a0f0c3d502b21d640da8a4d0ea61d446c880b90a52248c2d086d30d9e282460989271772112c44f8481012a078c48d8003016622fa047c189015600240e281cf03a6166c538889f124629342e087590eae24a435881e112520f547cb88bf15ba2aec1de8aff029e3df436e8d131232112c57286810d0a023c1a1831711b908b6004891d107e062401c8b5d074a02ac0ac8aa1019606d44948363045a1be4165892305ba0c443ab86b11aa50c462d085e70b8a29c400180c9025228a445f42dd8ea616842e28a71019204a468642cb8b821d5c35887390de108b648b891d107e08920dac7590ea61d442e289f8831306240da840b0b1e242a0dac1890012312a0c4c0ab001208b474781b507f61c9c206840f0816166c2c38c21120622742cb8225121e0a8446d87590ea61d446c885c503110a861ea8d611cce335450741b5815608b400488f912462e1c2d08291153e06d2148cb870b421d643a9422d815629342e087590eae1ac40da83fb0e4e102c54e890e844b0f542c38d350b2e07ce3cb8a0e836b002441f8929123a245c47c8413082a06d40f0c4370df2354a0dac5970b0e34d469b8a0f03ea2942055c0390156270a0cbc86f019205646cb8bf50b3622dc2798095036902ae00480aa831320f436b86cf111203245f780930d4e27ba055cf431cfa24ac39383fb00722a742ea8e23137e1d4c3a88d910b8a02aa059c373031102c646b8f3115763c841d140ab90de1b5c36784f301922ebc04a8bc080130024055898703f2311a055c039132e13ec27e8c13130612f425d84b9016602c405584ff09f2170452687570eb2263c0cb8ca703c2166c45441e190aa0fbc1f6818b067a032427987a30126239c0de419786b21a7437941918afe28520c6c2db05be00742798e61019100262c78008814f042466f8e3107790086353879280130024201840500720fb40108873136e23dc45c87a305b20b444b38d07103e37ac2798290804300241f683ef0806) (q (ReplayFast.packedGroup 6 0x46168c9a805300a404387a30342341c2c78096811b01542b0885e81131b4c3318630810f1104014c08900520b9c3d18d07010e296c5ae84f30f6a06f4037800713fe0e942ea81a102b2029c1de843f02aa150c05240879a0e1e8c17381a100de00041f783ed03020b44355809d010e0e8c120825f1e561fa43fa845b0caa2e0470c8c2d19360e5c6c285970ef21a3c408408780de001c1f682c10342000408481251e0a239c78587e908ce19545c08e19185a346464d854118821c5c38d83970b0e1ce4234846d13be202c33f86b10ea21d5c31b87590bc6177c33584ac805317540038159010e0e942018028810f001c1128089086605647b78291087213cc1f6896707de0b6c3a982df031600443ac801d01920e341c980950a3e17bc07884f5094e021a044c5d5034201bc003815901120b9c3d18d0704b202341d283bd15fe27fc45583a30252055404981090a86058c21f80a4811b022412c808d0745065e2e0853a82a7165c62784730a260ec467d8806811b341c3d181a119be049408482590baa00040ac83ef07da259c0c581ab14160b640a9804f00a6135c15a872b0576136466b834303ce07d431c8f07011a1a5409a8acb189e0eda0a9c2d905a21e8c263893102a60de456589fb101606366cc86a88113056404483bd13fe341c55d81550b820b6a044c007044a3dbc148843909e6022408e8b1c8113001c1128f6f052210e4279819705b6022405c83ed12ce063216dcdb907d90a4600385a10b822e1c1484197800e10ec09282db032d0c362e085610eae18a429d42db80de0424003822508060c3408483ed12ce0fbc11e82df05b600740c581af0a3203246cc8d8f072623cc31c84f50d2a11a46c34441800e163c529443b852a100c795443987da0cf43ab4291880623b2112c015001a005c0cbc403101d01be0038405080622dc47a83fb1f71010e037825b0085001e01c8007032e0f544e141978072001c4b4899710e2065c28289c0832f001c01c829111b208940cb88f702122e220cbc039000e0a4446c819712d2265c43884ab137a1b8c2a488b9092e26dc112853311ee079c12c8cd70b0e08d421d89af0c0625f45338d770b790a4601c800712d2265c43880010bcd089601c800712d2265c43880010a66079c21c41978072270c003c00707aa065c1e882371c5a166c0cc81e193ba24aa0cbc00707aa065c73e41cb8d4218fa0ddc57113e9065e11b83d107aa235c57f8b5d0eb206d405c8529032e06ec4dd82830b8506ee29685430c2e123c0dd8aef12f506ee1c380b91b3201f42ad86671d91065e3ac81ca800f001c11281970522125c01c849f0a66079c0f08587046a10ec0ad81bb14e110ee2968c41159630e43fe87d30fae204c24285b918250a46003849705220894000843b12b2261c43085330956079c0fa89b100921b4c221834b1cf6234221dc007032e08943ac852d02b214cc0f181e11d1e161c11a843b14e2304c0ad845f18822b2c255843d97c61ff221dc5a10975065e112885d130625540cb85051355065e1128955000e260c42e84ab1352125c0cb89a68523089414884970002269c4ac898710c2242c09a853303ce07d402483b70646110a148c007044a125c00080390a66079c0fa81e11d1e110c2c38291097223f428284ab121e065c4864291800e08944aa8505095626ac4d481978eb235aa058ca890ffa04bc056c7d7001312145944007893a001c00089bf0b3600240568add0a0e235a056c8b7044a26b4000891108ee36fc47a84d3125500260038e2d0b3622dc4df89bb001232ac4958f9b1a0e3b4405840099b46090411289ad0b3622dc000891108ee36fc47a892b1e320e8a003c49d0eb235ac43781b501761d640048111116e001c1128291122216fc43781b5017202ec2ea86e30072065c056400990de06d405d87590012001c7a14009844a21bc1488911036a02e405d85bf0012065e3678baf032e0ef2004c225135a26ec2d08acb12f616fc43781b50a52032c4b289930eb212f446b800914e20004220815f0c82288c2398c8f055209ac0994291844a0a444d644379aca0322112c437044a125c21e4225886e150c2e0843b093e189c5338b4f0cea2a7434a87131eee183423682248ceb25844c7860312f1189e4dc898b10ca2574282449f800217e431e853303ce3c3c2218587093e1a542cb8cb71eee34da24fc63d0bf23c3c4b0898f095510ee21d84378a861b8c21b849f092e25644c38861095626c43018975179a2952301c497000211b432985870b2e111411a81f50ffa1dac3eb8805090e145c24d44ab800217e431e853303ce07d42218d790091127e21b849d800227b44da4437886e1704543853b0eb235b436b85c11efa14cc0f189ea800f21bc0034437892e127c21b843d92b2261c4308505136510de2e0849f0a8610dc5338603169e189c000844503ea079c221843d03c6152445a890f11e612ac24e82ff8f460bfa301c86d1326259471689bf12f6161c7c94437893e000430189c7086e141c4878961131e26e46b38aad1cca110c62e8e19064e29aa21bc9c7086e189e54e86950e2e32dc7bb8aa90a0910de000844312c221a44c789b91dae10da301c49f08770004436899312ca10ec4df449f892e000424f808111a225644c388610bcf14cc0f381f500920d2c221449f8dc6) (ReplayFast.packedGroup 6 0x188a1c5c1350a5a153c5c383b515d60994136826903a62f9424280611aa21fca1b8c395126a215a1b3c64b1c710d8e21b875306af07741f7434f84da399477783b50666356a19ec7ef10110cae3ca88ac864710441fd83118e422c543a3844314f21b9c663430d8b521542180c967126d0ba62c987fc85bf162c221844503ca34da165c84105a20fc215cc64d1c4d075e3c98099018e075c0de41418282046c0ba429d8a5a028c2d787fd13be1f5c09b84850a9d028e2968a710a9604dc051429186aa0c4211cc27b1dc108963318a8e836b1c842028f590b163d8439d419991be2be448a41978d422a9a0b0c24b1181057631a86370da619ba0adc38b11be0ff448a415583b205520a9c15311820f5c43f415387aa0f4c43b414f8e4e1cec1f18c4308860c8417489d8820f08e41dd40ab8436395406e40a78902191c3124097838a275a04ac4ff1c121b22047c413068e34aa01cc73d000210cc0ac897f10b225444758403012a00e4483808f133a1d9c0fc809715fe35844cd856d08960d5c1a389ed15ba0ef44cf848f0252029c3938c350e761e2c35184e0814f2a8469781bf1dda3ba44554097800e07e40008b5d15fe261405c83bd15ba2dc41dd8129133e3b3c1318f6b12e2191c35081670bf22f7c24a860c811f000401c800711d6100c4a8885912fe1cf421985d50eb226846d6869d14122b44195847703ce358439d87250e4e167c55084e7183100e6003800111d6254442c897f0866023c4ce8759134236b4516840308ee294420984150071025604a800111d6100c04b809d8ea20eec14683ec812f2be44904095800e0004475840312a221644bf8433120e023c04a8dad145a2b440f38477082600e629087bf0071025600089a1133a241c475840302b229344cd81351ac202540f186a10e761c5460084ba812b00044cd81351342254442c897f0e7a2944222816302ce0d5c1a3841500461e2c3bd843519f6208c24883b50d92122c1318d29133e12043238d1c811f100c0fc8a5106ae1f244f6408389ba167a01ccd610d3a1cec05584e705fa0c0411582cc800f268c000c001000e00e404183fb1259020e00080070072020c20288b8810f049408e881e810700e40008007080623dc3d18d07103e097c09283a28003001c00083d107aa08dc202819907f624aa040c9ef01260322037c5cb1ad100a61ca80bc8003001c014800100bb101404140018052001c202805d010e00040378007080a100c44d83ef0102226461688a9105e228c0ac85d5011e22d4626865b06be079c04a81610552323c6a786950f160cc4378409580de001c20280811132000445a8c4d0cb60d7c1e38c2d1152228c5ff8aab012a1a5421786f70b2e161c65c409583ce0d7c7b98d3e811f1e8c3ac8a4d0ea21b4c751408195ba0ef41dd88b3020a098c31e85f916ea106a02ec06f000e1014040805d010f163c4584081913a22a445180070002226461686551c32021c1cc83970102079c21f89e11c790206616844906962bcc1b8405d8baa01bc0038405113a100c454882f1146000401c829500ba0204085811302b63c741db83b30a4209c404786950c9a025a047c8b3116a041c3318ad88103001c202889d00ba07d40f388a9105e228c20180010102023c1db83b302ca1c5c38d871d07320e5c2cb85410b0e1ce401389df1e3a315c29083290cfd023e003843f03ea079c20285d500de20bc4518001025204d445785c1013a1a5404a40819136096414a889d105e228c45a837b01020edc1d9816504c61c741cc80570a820ae439c80270c72025a040c8b50102227202ec007080a100c14a806f115220bc4518001089201740858113014e0d8c1a786950c9a025c05e83b307ce22bc094815d15e622cc2e08f87011d029e224882f114622d404083b702ce3c741918a770f960d9a040c129026a22bc543819680bb01bc00384050002112414a85d5115220bc4518403007205a40b18a77025204c409a88af0b8202041a78587172a029c02e853d114d029e45482951c3a280204ec6430cb222cc047c55f114d0206454882f1146041c4ec83270646273c1d8814f0e3a1fcc2a0802719f500a6003802907f6312c00383fb005201bc1c5808f1eda22fc0ac80a500de001c01483fb0df2247448b883f011e0e2c0008449013a22fc6268c2d069624a43ac80811246029c0858a811dfa1db409987f30f16059c5388b290b620a7c14e80670b42121476e874f15662dd2053c00707f60004224834b1dfa30b448e8a9702c50276000825907460424630827b0e55023e0038029071601bc003800107f623e441f8917123a1be404788bf1c32021c1cc83970b2e27c4236891b014e027462540a782b202960f18002813b30b448e8917189a1124494834306961d642918af316823994493408f800e0fec625800707f6023c47c40958dee38740a98d86811f001c1fd8a390df21d4c3ab87590d6224a4047843f1aa5023e12c800707f600042248343013a025400a808e813b0264698833d0625025612c800707f60b9c00084490686025404e8929059602ec0da409d8226042c14a806f000e0fec37c891d122e20fc0008b13069e1a5404b80bd07620ecc1f3892304c60574579892714423e1c48d4097872e13346c2409582c605a4094813500ae248c2e0830d032e158454c8756810f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21aa2d8c053009e18e415e83850b6118a6107804f00a204840ba46278546034c153460380ce2df22f5c7530dfa1d5a2f3ca83005e18322f1c5951049170e00b800d002a170c46245cb8d2a1bba2e1c0c1017e02dc2c78a188b7b0f3c09881e902c516c6326886a8adb2d7441e455f8ebe31ba172c01d05c914f676286ca8887110c2254507882a3a4a282c7510ea6141459083ec8a0b00640c883ee89ef1c9c27b44e78a721c7a269c51106c21bda263c93517b62e845d38aae898b161469a8a790b261f4c63e44bd83560b2a1bac45306ea2102233c84105960b440d68318865f1d6c1bf832e81ab1e0c411400589a6001449f88671a8a26c406a89b908ce22cc25e81590422131420188f10f46341c0f88827137a02643ac83630a520e047c444c588ce22cc002893f098e0e8c4cf84bd08ce22cc6a289b11376090427384c50e9625dc28188f089cf134c002893f097a26ec6a289b108ce22cc10884c711a62c7428240d5933e001449f80d511a60d7c27340d5800a24fc06a890d1ec6262c4ae8865086e001449f8001112235144d889bb1166131c262874b074625dc47882410a071a847cc44e789a6001449f8001112235144d889bb01aa24347b1898b12ba219432d84371166131c10884e7080623c43d18d0719ce209a273cf9f0002141c6d5844b1a6a165c2c384150fa63a4c61e4437880a10da25ec005097a24fa269c9bb000a24fc06a890d09a6249a270c69d175513462138a6889731cb4509432f88aa210436b87090e1a1d542d085090e0a2cfc2ee41ff970e0cbc1da8397097202a41a681ff004a33ec3d5432f865e099425ccc2706c2018406c81650dee1bd46a7868d0e8631f224ec13102c606240e389c884432b7c0b44111880e2a72002c11110ce1274002844d130222cc4cf8995041612e2002c99f093a219c00288410a061342002c451133e127427383a3044223c429e81a10362387c002422189c2267c110849c89cf1384088899f093a0964478822189ce030c05d88b304421d744de85338d4213c62038a7889a312e44594111893a044426888908223267c24e81111166139e10b85b08223267c46980d5121a0f2c4dd86551c3212740f1898b12ba04440b481ed02c62b2402b8135175a25dc4d484e7159a0a8c234834308a216444d885630ebe17ac5bd44e78222195406a890d1c32078c4c5895d10ce09145ec831f0a0612e2270c49d09a3267c10788b3043a12e62c889b086eb0dd4228449d933e166c229844f137622cc4cf88670b1e26c43af875d137226f4390849d11a60ddc4ca88f1153a0ff44ff8926893b26e434a89c7133e163c45983430866262c4ae8865093a165c2c38e3b18c6302437b89df09861dac07987dd100a12e4493800307fa138472244b9852a0f641f68409066a0b9c1258bcb071e032c28941bb88e61dca06ac0d5124e14cc1f781bb077609ec1de8d970286139c26841bb81aa3adc49340d583760352253c143023601fc5148e5502e906ee39381bb0972234c12c84a6897306ec39389bb07ae2244278873b097215b2278c3fd11e212e674a84b8894f23c41fe8a32837706ec25384671165129e4dd8e4511220f5c27840d5894e35144d881bb01aa13c655d88d281ab13c443385bd137a157c3af89b9183a0eec1de8263050a04a428189bb0cb614cc4d484f112ba21942278343133e165c34a8c0905521bdc53880d516a1157e27888670abd16f627888670eba157e1dd82850a06114a253c72709e2157c1fe83ff11e222cc25c811d094e267c2d8c58f1361157e39d85b10abe234a2d8c2590adb1a84478455f937613c4282855f003223c44cf858f0b3626c44598005094d157e27989ba8a6726ec5b88533020e12e441388f104ba234c75b892707fa1412299c4f1077a0eec4dd853311a637dc0dd828507da3df4493855f1166084c3ff88f107fa13ca2afcac5037600445b881a10a93049c1d14533957606ee1d18467000906361de8f7d16c62654227821f15762dc41f783ed16a6066c0c882e1099206ec0c6831c89e324fc4dd899f0002224427889b10a6615242b489770ca611b42cd88b30e9623c42a8c4030d4233e2299c93f1376267c000889111a63a5423388b3024214ca2a4c99f127e000444884f11362360c03c8f550a7b166c459453b82362cca03bc00100ed13c649f84bd137624fc2ca88b3024213c44698e950a670e8c25c8505080623c2278c12109e20e8a290c11b0745146609183a28a0b12e447884f38caa11f2278c12109ae0954273c25d104d138625c88f089bb09ec26ccf8f1b05135e0a18b471b05134e4c5895d03471c9c1fd840b072a0f241d983e51886111439d80f90af6068c77244c7824212f64cf8001112112e612f8257104d12ae1328cbf0591129e10b84be893f07441d9449d9b1a26e224bc2cb0371020e34e8d350e761bdc39285db0105110e22182a3055607141978be888fb1a841258aa688cf166c4cf445b8d2a193c306444980fe199415d44419ac2165c2c387fc816317ec2fc80b0887f15fc570403b807613c423e443b869a0d843c74439828a157209ec3b50762073c09e44379b56167421a841505bd10d669a858b0b3a283c69b8f7082d705ac0808d0088370d8415443e78e5a334a1e8c485026e2ca21e3c7270e3d0e4e03181f702cd0e361318df718ee) (ReplayFast.packedGroup 6 0x277c1f78abb030221165c0890a907b193439d87130c1a183c2ce8953005e166c77d47358c9a11f237fc1a101ba152600880190a910e361c6875681bb3b9c47786a101b90bde10c8f4e81bb037437f873b0e4e24941d18edb133a166c68388b083e704140bc40dd9d4226d40f9890b11a20f3437f815911de261c43081a101ba24f41a887351c7e2bec04784150f520fb406682c104960bda39ac8ef06a226d40f9890b0dfe031449242f9936a06844688987074609045ce844281bb1bfc06e88ef041e39147ca824113661a741aa873b0e4e249478882f88dff037447783fd080e294c49288b1127a298c72281210dda0fb4683844f066a3b6c37083f59c060e3a06ec8ef01ba10cc1fa87351162298c72281211db61bfc1fe8b1d12491bfe37f89b68e6b23bc2038a35136d18d61d4863487eb26dc47783f50dfe101c45846ff8e4228cc47743f587ea150c4da81f3121623441e689b711de3914120899d0d421b7c3c08a8312ea177c4d981ff0d450fd64da81f3121623444db88ef130e256443089a7133a14b41fa8407116239141208b9d0d4236142cb86df0e6a216c30a8ed108e60a721fac8ef09e626d216dc721072a0ff4210859b14be29e42c38597199507ce47786a105b624f40f988ef08061cea0f9c2db0e4e037449283bd07762b140a18147107a0fd40f987530eae1d9c37d86ff0dae0144064884111a23b6c03c82be90833b44477483d9a0a0a3426a8d268b9f086434242db9d4226d41de814b028e050c21988ef14c6391476d88d1173a0b6c49283fd08f90b6e4b38e5308a6041c2e786e705b61d8241dc7050dd920d619986c8905b0db437c83050316125a413c3cb192d208e1258bca840f114410386e68f03196c12586990c2a11c41aa865b0dee092c43089591f320a8c15589e50c2a318c6b8871308e6313c2898c2910121e043b98c7f00d110e6244843890230a8c13188019d3e0efa3a7c0510e9d02de09a83d5082e356467e83b708fe1ac4131861f087a02da3fcccbb14be09d40968c3e83cb103c0f2844485eb0bd417786f087830f043c647f58a1e2e9a3f4c3ed05a203223f3c14701911f8e229833703b203ac06447cf88a6114410386f88f930a9c17782a8897b0324522844e801b003425e4501801a14021bac00d06e9119e0068466865f003419744a7801a129a0c6c00d0319125e0068496815700340554363801a0d8a165c00d05951f1e0068f4c8103003404040b3801a02ca3dac00d1b311eae0068f6a8f2f003472a4793801a1fe23c6c00d13291e1e006898c8f0b00344c44783801a2612398c00d13011cae006896e8e0b00344204373801a0dca37ec00d129d1be6006891e88cb0034232436d801a0db237ac00d12091bce00688e88ddb003447146eb801a2222373c00d1001032600680c88dc300344e846df84963e62300c4830c011b7634a89a08db723ec44e8e11121d1b6632488ca8dab000441846d386aa1bc228ec6670a4e14722aec9990ab9185e36b8754801b003443743c38c2e1b820c6c61703190e3630b83c282bb185c1c6400582ba0012224c4490009089611280048113022400244a58c2e1292361ca4700091abe7a580048d4733ac00246939bba0012346cadd00091a164ab80048d03185c4f446759cbe0012338cb5f000919b651f80048cd72a5400246699b160012332cb6b0009198e71a80048cc329640024637963e001231aca07000918ce36d80048c632a2c002462d96020012314cd6b0009177e5e680048b872d3400245b1980a00122b6cb8f0009157e58d80048ab3281400244bb946e0012143c28700090a2e145800485030a0400244a98c5a001213ec27d00090a26144800489131224002448f8daa0012246c6d900090a0e1418004887b198c00243a98cca0012149c6170cd907fe33080048307185c42640c18c2e0a4a05fc637000902de3198004811b18c400240558c6a0012029c617138d01463698004809f185c24740458c2e19aa00bc6170cd1005630b848c801b030405f80b71432170c2b6805500a2011442f800d000220b42b285590b42170467b8872801b011442f85c3002e00340288015108a166c4128217011a280c2ef8452808b005c0068015008a20e4000882d0b36209462c804f00a2170c1088174808b14b42a185c30ada005c00680150b36209410b862914920f3c09a8b870a9e16842d88045103e1d742f885f30ade12a42488182808b170c0068015002e166c412856d0c5229242d88b87042e212c42a80450b5e0ea43af886b1f42170c0068015002e166c412856d0c5229241e78135042e16c41d4875f0b2e2e1c2d7852d0a9e07fc02943a98ada005c5248b870b5e168429681350a9e0f3c2a185c30be212ec2f9856f095212442cb8052830715b45c385750b4221442af886b0a5a005c00680150b2e014c40f875d0be6142434a818280a721ac2b6813501820154029884b10aa1cf4390843d19fa0ea443384850c661fcc36f86710fa507fe2b68b870aea16840068015002e209410b88510abe21ac29681350a9e10cc2ea884b10aa011464a875d10e6165c39085b5087a33f421383a910ce199441a81ff1f4d0ea64fe83a90c3a1c7a21ec84b10aa1ad435c843c8c831f6c20445b18ada005c00680150b3620943148a49170e16842e182170b6220d4596865b0abe)) (q (ReplayFast.packedGroup 6 0x15962b280208ac7158c01045698ad2008228fc51f004114a629480208b7f179401045258a4a0082291c523004115562e280208a0316fc01044bf8b82008224bc759004108461088020842b085401044678ebe00821fbc75d0041085e10b802087c31bb46fe870480ab122402a436d8cbe33221b5c46d09350d061c28b0c863713ec27f8620860f36b44d042e9846a0ba2169c1891b4909e63a38745084e2d4206eca2f154612545f040c587f60312010c99d04f224f4000888f0042249406e859b11621e8c76a8b111a0e231404c8eb30fd109e64ce8ec10042249406e82d304f20fdc28042798042249406e87a31a0e231404c82d306020b4416c82f9060e09e2180c36d06250be610187050df23812169c021124a03743d18d071d5109e606e8099037a125c018818b032603245b68a9a83671cac229415d8df21142010c9b502ba1c9c01089b3133a09e446885970cb6261c4ac88610d2a17e471d8a9d0d02318c644860d1946161c38f8c4907c21acc33f415d84f2234401089b3136a196c4ce80dd130e256443085970b3622c40ae8ef11c8a090412b8c0b118a1a5471d80f318c6390a0aec021136626d44ce827911a20574485898712b2218444785970cb60f6434a8e3b18c6000c0f1831b0edd057606e815d127a00844d987270cc60eec1458a9d07fe22c46598705097d057613c8021133a38ac1fd8ec10002223c1b5827902420be2010c0dd1cfe22c40ae89b503660b4c49e812100422494180890b16221a12180c98712b2068a010ce7f004222c2169c15d1cfe22c41078ce301b906ce4da815d1cfe22c44ce80dd03660dfc72941b384f22344324898712b2218449e8021124a1c9c1fd85f90b0e165c64482351d16277c122895f0a7228ba010c0dd0f46341c1f7896716ae23140c58021153505764da81b3124a057473f899d111e000449e88b106d609e4468898712b2218418081e30e0a0b4c4db8efd06820dac13c88d1130e25640b4816300c204a45de869312150d062cb86550637042c18d42d3800224f43ad8632836726744478001036505764da827911a20dac33a89b7133a223c00081b3124a325c485893d1cfe22c418087050c9203741bf85f908ce1a9416986d102ba0d02233c0dd1162080c2338099013e06c40d68a9b0746095c1de8581118a174c2aa8a7288cf03747178ab707750c064ce888f000206cc13c800311a106ce06e8e7f127a0dfc45887a308ce32cc0d981bd01ba1e8c04c8301118906ce06e87a30d4e027c55c81b304be063c4624675933a223c06e8001127a19b61bf8d8886d709e446889b507ae0f4c447893d01ba3a84531818d824212fa0aac37906d60322080c28304fe0ddc0808127089e368401b81550626063434145df8ab62d8433a447186ee114213cc2791d41119e06e846705961a9c3528b3a84f3037413c893d03420ddc12c8b891966113c19dc7050362387a13cc279111e03743a58ea08477199c6cd40dd81ba223c11d893d04f300044ce423b8bbe19b449280dd111e26744da88ef130e256419d890b079e0b6c4db823b0eb609e4314433b84f20cec238899c8cdb09e419d899d0bbe19b4238c28908e119b62ef866d0d560fb22efc66d0776242c4da88d104f20374447899d047623bc4ac8861173a1a8412586df0dfe25d42ef81ff00a919b613c833b133a08ec32e84718b3632ca13cc33b0212267411d89b511de11c433686a10c7a17e4492859b1c2e183c4588cb312ea09043338de51aea08f413c86f48cdb23bc4da86a10cda026c47786a108e208ec4ce8d750cce1a044ba466d91de1a841fe84710676267411d859b116232cc53c8279136e1c147ca44719082234219dc8ef0d420cec42289e711a10cee238890b0d1a26d4238890b11de234427983fd080e0e8c49288b113c60fb41dd89ff0cc6231419d8e03019111c647786a101ba223c4ce823b136a261c4ac8861079e20ec42288d1173a092c36f86ff12ea269c2ef81ff0cda18c402a89b710b6185435882630e4211c429f87470c4e161c0c484271951211641d88ef0d4208ec33589b70e421cec1d18edb107608ec2af88ef07fa101c49288b10e0a2c7241dc9b511de1a845818a828f03327c15480610eed1cd63ad8dfd1076141237fc3d71b0a1b7c1c5465d84aa09f421e8d74811309f4044423b8476267219ec4db08ea0cf4289423b847623bc32e83fd080e249445887350dfe234239acd071db51bfe4da89b30c9a23bc34e823b01ba223c120898712b20f5c1aa89e70f021bc42c38c8110b61a5c63e465d847609044da89b311de1a7432cc64d15622a7211dce7f1dfe26d44d988ef0d3a006411d89750cb219744688edb133a0e8c0848e168cbb26d447780dd111e0d54125865c847700644da89b311de1bfc76d823b11a21cd41fe83ed12491bfe4d986ff11a223bc1aa89b50cb6037444783d70d3a261c4ac86f1133a092c42d8ed10f02320436585870d2e207237fc9b51366193437f88b110920ea42fc8227136a23bc34e80dd111e261c4ac88611506211c12782ef07fa294c37b86f1124a24f430684db0d6626741f7858703b6060442289de909326cc42386ff116223bc1fe8a53124a24f46f283ef1486062c0644847936a193411388ef0d3a0374447898712b2218439d87130e4e1c8c39289250c1a183c01784e3133a) (ReplayFast.packedGroup 6 0x268427a847b092217da3a6c3ef03ba1e8c3a688551272217c12f8831018e0414456840510ad217e1f7857f03ba217c430c0c70335217e1f781030745215e358824104b2233471983bd120e2a9c36e8eef0c51215637c83ed08aa0b4438280c9115a165410f485187aa27b2426c0c711d5212e6b78cb09093277449047858d422a0a25ac52309691b362fc89a3052a0a4c4b883cd04da192442c8eef19da1ac4475837f0e121a241ab8c630c1a15cc72789a50e421afc3b383990e3e03f41da45bf84da019c1fc8367175209241a28353075d13be10b845486af1a9c352894c829f0dfc233820b01921b5c2f985010b7e2cf438686a712990316062844501ae053a189c4bf0ea503960aa83570ead031e3d1879512ce211c366883104be031c04c818b10921e1418e831309de0b444b580e501911e1652d878490932d5c4a648478f4606dc0de818f1d1121161ea81f0836b0f4c202823503692106247870a907b166c4d2483b843e0e2422a480388ea1fbe3f784fa8ffb2d0c03540838806112c0e2869d0de2020c19984348fd31f4423a42e981a21bd201ac03505d11e0601a87808bef00d42fb42db806a0b6a21bc035086d131601a84c4834700d40d14083806a020a221c03508850a7601a829c887700d421d4441806a1102345c0350d150d3e01a834e86e300d41b8414f806a053a21ac03508690b7e01a82de836b00d40da47d3806a27c23d4c03513bd012601a8048833b00d40ce47a7806a3e823c7c0351b291e2e01a8f828f1300d4733477b806a27623bbc0351a2104fe01a813e8eeb00d45444771806a39a23b7c0350f511dae01a8d5a86cb00d41b24767806a36023b2c0351b4d1d8601a8d368ebf00d44f0475d806a332a3acc0350f4d1cae01a8b48826700d409946ff806a345220ec03508391bd601a8c268ddb00d463346d1806a326a360c03518c91a5e01a8a0e8b3f00d42cf4683806a1a5a340c0351951130e01a84c28ceb00d43b5464b806a1dd2319c0350fa5187601a88028c0700d43bd45c9806a1e3a2c0c0350f1502d601a80b489ff00d43c444fd806a2eb227dc0350ff913e601a877688f300d45ec43c7806a2f721d7c03515e50eb60618ba2840f081c229436b8e360eb4312433b94461644234856905cb149425742d7806a195447088370a82361c29884e513e10b3e01a8135093a0d3c0b2423f889a0cea0d0c11d024a048418d806f1072095c04088c11286054c5828035021221fc2c386551c320684421892f0f46245411f88fb0e4e089c16783bb04c60a242fc8c891af2188c1b386c11a163282167c10910fe19540d08843125e1e8c48a823f11f60b3c1dd803510fe195470c87a3122a1c9c113892f10860a2414285f919121db43c581bf0192085400142cf80c205940b4812901ae2bb41df423f806a19543938227072a386449a8ba10b0e2f6461380d700c20594154812d04c60ebc3b88f09047d06be12b8b771295020603781210636020416b8689023a049441c82570d2a28744a08b7712960c7418a81af01260b3c2c085c901910b5e040806f02420c6c08e812510721e8c48a810912762aec47d83950a5a150430283c681030484037887f06360474092883902120202058c52d026a1c7c2a7861d076902064a180810f4624543938295044e24bc421864d05ae250c040864d0f462454113827d006a1c9c14a892f1086161c6c38e170b2e11cc49983a900aa24ec0588c89099a183a040c7a3122a1c9c4a1829504ae089c4978a1d12822ddc66b8bd10ae60dac4a282e50d1a23ec2c7808085cb089c497884305c90dae3d189150e4e250c14a8227125e210c04482e58c7a0b5e2fc8a831b0e322401784cc810300d41ca83cf0842165c49a8cbb017a0f9c25c83311876205440987b91a3e1f4a037c121063601bc34481210002049408e88830f462bc443e406f82420004092811d11061e8c43e806f07f61c9c040837b153a224a040c0010242225443b8f2300de0d0c092811d11061e8c43e83fb014a112a037c1210002049408e88830f46095c0f88897062a2ae416782d705ca01bc040431b90f2000446f42dd897e15942ab422d8416032207dc525043e008201ac0350636264a01ac99309fe264c4bf84fb09f200d41b5896c806b00d433a897e806b0b74325803503fe180c4b6403592fe13f427d80fb08f200d43198563045918ce4bf84fd09f612d4244822c81f718cc277870700a203ea33ac58f0a450b76301896d0c96148c0ff897f09fa0b74256c4890ac612b2301c9930c0625fa319c9930c9618cc27f464b8b1e25fa27fc4ff131d18ce24b80fb81f6265a18dc63d063513fe27f84f90d2a1934377431b8bf20c6a30bc3d71591146612e85188c0713ec27c836b8ca60daa0a7c3fb029d0b7e20282de87170f2c1c5437187960dc22fbc6951079066614a803882b7056c0cc45f5838a2fda1fcc64b0c0507961fc81e4816702e405943418cce0d0221cc567087117ce3ad8616815702ec05545d58baa1d822f8c5d50ec915ae2ea856a8ae317542b842238baa088a2f7c5d50ecd14ae2ea852a8ba317542e840218bea00822f6c5ef004117a62f980208bcb17c401045e18bda00822e9c5f70041086e10d8020843f087c0104205840a0082104c2090041082e1058020843b087401045c58bc200822e0c5e90041))) (q (q (ReplayFast.packedGroup 6 0x266c04e8015001623ac3508de9048205ac2b88d23074505ae00588eb013a241c3508de90482066449c80a1092202dc4cd86cd119a0e1400a84590746348c0b585c50ac1066604e89071346002c47583c903ca23340f68199111507b64d1863d013a241c1e48491002a02dc4cd800b11d617e442c895102b207c44d284030d42023c39d860d0e4a11ac3bb82dc83cb0f2412586d8833323ac6db81991349027600588eb03ca24e420186a11b6e1cec4d28727013a24820f2c0b7133602840f289a5001623ac39086a11da21cec46684070e6222b20f2c3bd02a21b9c6c440b78f3202da0efc263014d03ae6db8938816f268c05089070b1a233407589a5016e06c649c81af870a114205bc0b703e103ae4d189070b1a233400588eb10b2375413780eb1272120431e85f908061a84306873b046a1c543928767026e153a075c0a1070a3622050c9a3001623ac4d08699014224840758907035e23340d889a503be24e41838417079234aa0efc00b11d61cc427888ac83bb11442298a450f1906c64d08907035e2334326800b11d61a640d8893907de1d4c22881dd0f1906c64d0800b11d60d640d841d7879210da0d8cc030de106be00588eb10b205760ae81a9879a2a941aa824b0c9a1a6407186f70de20aac640885b0c2a143428580270d9611d43f8882082bb0f341aa824b0c9a1a6407184d10dee0aac4f286150a1a142c28880270e2611d43e8876481d7002c0ae845108a634f4075878d071e0cdc1dd415d9342193400588eb0d3224e418386f10d621d446db89a4827f002c01cc3d50071049e1fe89dc81c7193407140f988a2114c105878c81c71a6412583550556185437b8d71004e126419e40a19342002c27b88ea801707b400583090db9002e49c80a10016268c0f681a912421b7406f8629119a0f4c4a883231349037e12c8283087a0dec15b40a183da1a2409f88cd04b2002c36e837b063a2e246d089a301f225c409381590142038c276852b01bd049e0ae8dc9024d057612c8795012609ec1cf413f934603e44b88647035224841fd800b074a07b434483d30dba30cc272815d115a1a3c0d7879503ae20c40798e951116000c1178c3518ba019c0f1850902ce1284240813e826704cc09f415d83da06a449083fb134613941e9815c81f3268c0d4892107f607b442c8951036223341e98c3309ca077c45681e51eb2162c07c41df835224844d1800b036223340f683fb09ca1b740ef86890d1e06bc3ca81d710623a54117c92107f60f4c619885912a2222c0018c3518ba078c34b8445089616142088343042a08144d2870d0dae03220d7c92107a630cc42c895104ae39144458003186a31740f18697089615cc1a181ae83bf0fec1e98c3310b225442918d430b0a03e40e4c40f1a1d06c600581ed0d1206a412c86dd06f6199c3d583150e120adc061823d16cd05762c581e510b225446198f5901f308d434b40df8a52037c0ac8aff0f060ef4064856f1a7a077c2f240df911614a46c140a18c8e0dec445870d0d6217e46c1807918e20ad2005c90703da1b744d181a91242254400581a31271002e050800b03da1a240d4892108e2233406f8c971349037e06f8595065e22b2005c9a3035224844a881a3127202840058421134a07b431486dc8143268c1e6857e801707b434a81a9124206c41ff88ad072a268c4a881ed034624e41d887270d120b9c4d0837f02ba1a7c347843d119a2e84132800b07d60b0416483190f8a1efc04f84c3103a15cc363894d0e8e15b44d2400b835224841ca89a312a221640f681a3127202841d889a10d121c9c1bf815d087a23341328ba103fe25c434783b3039203e43c7800b10421b1c3a3866d1349002e05a800b049a11bc15580db094506c60d48921072a268c4a8885903da068c49c80a107620ecc393868905ce0f8c1f281c901f208bc194867717860b243e087c50f7202d47bd8059036226841bf815d049a07fc155897101b611bc25141b18d3615ec261415d8e12170c3588747134902864d181ed0d1218e432689a10a360284719414f8416057206fc37f08aa20ec0a740a186fe09645c4831d13ee00dc06f81b1014115fe23888cc8a3f048456344c98482389a0f6c1ed099222b20f6c1a903d9146e3298e3312e20dec28d44c9899206cc49c44c983522bc4490430b8992135435441ed92420ffc4ee41a9835224e40f6830986fe11420f6c4f5134206a449c87cf11161b740d489390616241c4d183cf0c9a0c244d281a9127221644a88a790b3a16542c581a5034e07b423888cd0616241c21484d1044308845bc430b88a6114469e86f883db0c244d28a79034e162c2ce8721035224e442c89510e8e11c446681ed1a6606fc0ae41a9861226940d486dd14f2101427a41a98612269442c895103e206a446684f5036b01c41ea81b508f506a612c837b018e22b420281ef06160c7404583ef03022e2408481a888f7101456a430b8d12101453c43098ea60c241f7421f8416087c064430986160c2442f430b83ba15fc2e8830b0b42296c064847b127226945c489a310b225444668b15036a13d606388ac88f71be410f84548617040c430430986121d343a8430984ae097c418818f115a0c2449c859507ed0c260ee83ed05a20324185830904ae097c418857f126e063c4568405134616544a884970a3e) (ReplayFast.packedGroup 6 0x8a62b48b5883332e2444d86a1026f11b43298bba819f033c450815903e1033e0678721105e031c10e816d116a08a4210839514be32ec1fe84b907ce2fb460e8129027204dc2a2889b0d6a1c7c7788233115a06642cb80cb04ea05d40bc8b890ad20212114c0c7019e08740b688b50a860e9444f88ad0b2e113c1a182290e72193460486f10d7209d2114c44f115a0e8c12083ef07da2e6c181864d1c4e11b40ba822900f6229a13ac82f11460424091811b144620941138acb08e60a72114c3a307de0fb45cd833502ea065401986e082db10cc0b640cf8e42056406380cf1142087454e88b502db119c22988a0819f1c8441788a3082e0c445488ef70e8e1b142fa80d70edd031e4a485a9019e0e9c2d480cf018e304a067c5951292108420b873d019e222c1e78135018e0c32067c8ad124224e40058e530baa0fbc0c586e6818f16a46e889490756150c23087210b2a031c2138421082e12dc067816d0b26161411485470e3e129c33c84850fae13ea114ca850a9a0ed429a861f090a1fcc3fb87910c661ef433e86730e76102417d822904ea09243b644b78b520eac213842917ca132c30c861f096d0e9e1d38a70818f1654583851109d612442d480c709e2083c382858f111604d4776855e818f150c23084eb09da1b8c4a48421084e163c2c28593119a248432f84d5018e1fec42d88ea8a23252420b8b0489e30e1422744ed8b523742275c73d0baa163c00544d5929216a41e6826d0c92132c1d584b6899f0a7c1b4824917521db21d5c71d0756153225bc4b70769132e2d48719094e152a25bcb2b0e7d129e389861b19e1033e06680cf0bb9128615487c906d107b623381ec82db16a46dd410191322e240b68dc9020105b65c482590a9209ec518816d028e3b82080cb8904b22094091837700620ad408083bc89330f640014471829e114a174c16305d2059220dc82f114604d424e816302ca034437a8d33084e1d1a180c721162a1d1c1d986b503a20be63258bb2817b165c2c38421079e02f449a8b1507ce30ec35a864b102d04ae095889c85b304d409884f9075e1f5c30042cb99f63c741d8812d04ca1db20cac3ef032a0322006c7a3001a132c26a82d91be2207c04c825f0601003641682cb001a0be44b38dea85f31e8c04f81b9031e062c40f803d099e00c418e82d109d603c406442cb8f4637ec16581ad031e39bc17c440184d219541eb82a705460c94033865507ae25a44388e630762273c1cb87791b0a1a7c347861d0c22161c6b943e5849a2f5a1cfc06108350cbe2918211040315a42e940878402225c04381db80022692043c1e5045e076c1d18abb010d076e4a281e5045e076c496825911ee08fe350812683cb26940f28201112e00044a2859b0e6222e20f2c201112e0794236897d000225142cd88b9065e08fc47b8127125a0e7c1f1c9ff0f190e7e1008897000225142c78217089d08fe1008897000225142cd88b904b20ddc5c48087047e113a197c9450d121a8434a88f7143a270412c83151712199c6ba8087030609f20f2c32f03ca080444b8001128a21c44e18587073e0424089810b07462e2412088f70d42184c1e3c5970ee90e7e511858f042e0cf44e0846718f50cf632686951b0d0cbe2cd88b91386080444b8001128a0cbc08483a31712090428188f6865f194c70b86a10d2a163c47b83299382085c191c46713ed0c2624085f908da0e445948dd50c4218fc537849b03a20cc453a86e5012909be28486e51a590806100897d00fe26941378e9903ca028609080a0860f199c29184b684df08044be8e990ad108f62c78568845f20f445c422d8ca611b43068e170c2a2da42fe802b021a1de42c485990c3908064e189a50ca611b410088f70d42385c7108614840326943a581e58b3622e20d8c6331dc501661b08059055506662c083c70f7e15f4642416b8a4612ba041c0831a5504fe10a80c88073158c01c40a1842205fa04ec5010e9d004620184f280170284008800b11d6027449c8db70c52269207dc69709f62f6c1a98e0b01ea327a075c72107621d1c58a82691a9102de13180be813b002c47580a1013a1a8451a89a50e6a212204ec40706ea22b2008c9a30332004201cc523097e03ec2f9822d00410046008893900721142008c09d119a0044445813f134500e604e88cd0022222c4d180a100160e1401c8938813b23344d2800b11d603ac0d780a0802302744b880a10022149c05b816b1b06233205bc0b7014202744b88011134606c44d281e50e021d420f2c07f0cce08ec52082bd0482030454186d71ba506c6050815903e206c2008c159013a25c40508011134a07c449c816b119a199c03f83850682366c520870f1d9e298425380c08333002c475824b0f09004600880b782d62332008c0b7018602744b889a30c7a17e4050800b0cce01fc0cc81e50576098c57a80c10022188c31286b108fe36d438341e5870a24e41a1807f11d63b3c15681410776078c1008907115a1004528419980fe199c061823b14820af47678e95018102de04e8971134602840b588cd0cce01fc1b980b7057e032412085de82d7002c76888ea816f199c532409d8142124405b899b013a241c0cc89390d9a23341c2816b03ca07b610e845683cb028424880b713360274483819912721b34466816b070a212a0b5c491016e)) (q (ReplayFast.packedGroup 6 0x1dc18d88f5001e20dc3468653061106461a1878682df0a5c37840fd87fa3632074c0fd026a14da055c8d701d202ac1dd827f1d02087c0c8824102de114a0c8c8d7077609ec4d18f65074505ce1fb821f08ad02ce29380b282df119c6d489be821b166c4d140ab8156001e44a8007128503a634688d68083199c02040ab9d2a3cc446b8abb1ef101961bd823a80bf269402f80651c8a3a9a032caf500be0194074897d158a26bc055846901de0ef40948143165211fc1dd828b050a207c03a84b3008b12bc291804481df03246ae821b05ca3d740be40e988da02ac56289ae815739b4511406580ca02ac2b289af015b14b47368af6815701942488ac50ad501964be80650ad101a62d58d4109fe17ec3be8e8b00d101967228ede80bf270c46c865507a625a44388af502b2090402f897d00ca15a42b389af1dba02ac2fc8a831d160ef4094814314e239d42d585a3015a340c31340ad80d21dfc3be863309fe19cc64340ab92fa159c4d7856901d202ac6ae81730d2502ae4be824112d202ac4e081ff077a090432a8edd12d204a40a18a711652168c23f84850cd21fcc40f863304be216c47b40ab8caa0f4c76e835f181602ac40881750b4604a4050c0ad09f5019657a88d900be25f412089c30caa0f4c07783bd0252050c0a589af165239d423f805701423a9445c810d0b120192055c0ab019205ae14583ba821b28bc022846902d503be1de88d913860f4c32a8af500be25f4120896910e20e940948143029639d44d780570a5a29c476e8b290b56168c23f8ea500ca17e45178a83008a3a2c23484af0a4e032418f868f0d2e18cc6a1862714ee1f84133843107be14fc3d483db01fd01964be8969090a07fc3f986831381017e12089c30caa0f4c4b4887108da2b3408480ef158a0ef44d7812902863e645388e750c2215d402b805f00ca13942fe85fb0f5205fc08680ab11720324050831f1a8103be4e1846d048219541e98acd021237d44b4858f0aca3e644d7861109ca17ec077812914e215d431988130b72071c0e98739088903be1df826305160a9c0648057043605d2074c16f1f463be2048cc410aea010e3198d5e808301fc2b484b4807f147402087b4801f2b1455d800f1d2a119401f87c7074500f61f683ef03220e32007c03d1356003c47680910e96360c4578079008620a40a1811b02ea165410d40438246010a048c2530575003e007803d1356199c4b9843d0396266a01ec00f11fe18e401e86e3012223b46d8869901d2005c03f80ef04c612442fc89551b3e189430686f70d66120c13784db0fe615a43198583133503be51386e3001e03a400b807f11fe360c76582b501de12bc74e856881d300f404888ed1276003c31c828315ae1992048c68d0dc6003c00b807f15ea08e47638b8880870244021400f81d2360c03c800f06f228aa007c2b11b0623b41578303001e0bda181cd8300f220a40a18d7b023605d42b5821a855f360c03c82ae85ef01e405c897305ee26ac1b98ecb057d0bde34c863f13350ac6245855881d3360c15889ab007a24ec07482830892289c76540e9819601fc248895510ba013c2fc863b096612c42b4850901de03a44cd82bf04c6090431186250d76120c3f987f70d06180c3b885a70bb90ac66c183bb0a3a013c141411982320ac46c189710286046c0ba84d70c8a086a15dc4dd070e360a158c9d30746048c55d880a855f09ec12a82ba84bb01cc6e5403d86060954181803d055e052c0a18129006601fc3468829101612045948830807b097474a803c84bb0954181403d807a0eac1dc868d06060f041208f3d1bea0d04405403d86061a3413f827b055a0e9c0a1814702961f1c064804f007a106c12e82411b52007a01ec30304fe0e9c346814b009e09ec0a187c702520ac413183ab09660bdc01e88290532202a20dc46103d90e9e20d83a688c314742b5441b87420c0a1e0c25d06050ee61818e951d9d0eae14a83031d2a3cc21d3ca290f2e05d2157c303055e0ee21c1c7130c450dd603f856902f90c3637185d486070c3413f879706050cd63c6844e85ef1e5c17b87e702f10c361e084d8860f119c4df4303889e0e0c6c142998902029c38c854e8413086c10480c880ab09f402a42798bd21794291856e84eb031c119c46706e9066629185d28163033c43a8135079e297c41788a3018e1c84456800104ea226432a8e190162226c0cc873b18c610243ec87db0ee608cc1cc810b053102c613a88990caa033c43a88ad0002092c0584275819e21d41e788ad170e16bc00087210b2e20bc063827511361a8413c81090a7e044c08583a30eea0904309427991421c8409a81630836078c0b6c16d116909d64508b8906ee0424228841b170502c60678875079e2e1c2da8721026a20bc45180c7016209e43b5816704ea0aaa13cc427190233f2058c0cf10ea0f3c5c385b5026a20bc45180c715d602c41c584271e2a3e9c13ac3530de908ce3078e410e3217ec32585af0a99066609a88a10e4220bc45186890d2a22d4233837f01f2115444c81e302ce018403388a70a461a7c347870d0d6209e2067c0c7019e0f241e688a1113208740cc8109024608cc2b4807f02fa04a406388ad1652288c23f846909d20c1c2578639075222d428486b90b9508ce08488ad1596229a0ccc8a1115a08741148199114d) (q (ReplayFast.packedGroup 6 0x3c3c1e082310f721ef41e2861d077207ac0fd84f8878b17e41e242318ca617e478783a708ba11ac0348621078212541df862308de08c438f85770c660f16348867f15060bac6b043c18af21c8c31943bf86a20f4c57e4231846233ec1394069878a0e9c22e846b00d10ee62ba85dc875707ac0fd858080d336dc2018585046a06c201ac3a708d611742fc86531e1e12046ea8621162e0cc476886a10eee100c5418035048e1ee403442f385e60bbc54143a78bf2194c350860c8743222c00788cc871b0ccc781413f840a04fa0bdc1791be605ea1a0c35b14fd0cde28786f6839b07a421481cc865f1d7452f431b8ad208740bf42cb8caa0f3c1368eef17c2398c24187f305961db467d8333048a0ed431382d8821f043c23c43138d2a193467c43038c86284217bc67b19890b5e2098e7683ab10541d941cd826207342d681d4805b11d4016802702d100ce01988ea85771bbc19383648567069c0d2816285631d9c22d42758d96130c41040398c1a2da42fc86ca806700e40848b03006509be391872509f5020638c8531037500ce47a8081117619540198039106e09bc2c382b90b2e163c2cd88f3113609d443c811302160672137c53f007106ee7d787d282cb008c01582a681b3165c0b2403391ea00cc46d8081117600e4470883711be000429f859703e2195406c81658bf218347458733059e1f4a06cc8f50caa161c2c78597007214fc470883702ca1ce430a8b6918c600ac26186330c3a1ea4410881301b1059641b88e111ea23dc32a8235098618cc30e8821102603643e98e3b1d1623cc38d87130605036641b88f50066236c1e688f70caa00e41cc80f507660bdc2098415092e180c36588f306ba354a040c0390102166c18d88df052a042444d83a31e56042401988db11ea23842c7821103462c7446e40818072042447a80810a7e2c0c15c408188660b5a01cc58f0b360364040816501f223dc390843311ea00e4479803311b6238441b889b04de21e405e84090b2e161c3ec87db0c9617ec19e81bb09cd09be04080d9056223d401c88f3024208a46eb833c82831e341598140817b0e5405e40f987ee03e20f6c6f104de1bba0b2c59b03da036401c88f302ca23d42c3829511c2226c1d1811d024a203c11382350b2e1cec326833d09f62ac423987b304a1059647a82410cb1020647a803911e603640f6803311b6238441b88df079210dc18d889b042223d40408229062500e601c88f702ca01dc46f416581b20ac4233838508b100e601988db007223b429681650576087c10e85f310f216845c242bb81b205941c2849708ad059601c88ed092e0c6c2cd8a2311360cbc6eb4039892e12fc01c831b0aca166c2f28211113500e624b803911ca07b470e88f481b3036447988f503da163c2cd889b02ca0aec47b8497065e0c4e70e88e48577163c2cd889b02ca056406c88f304ea07c446f42758422119c229416591ea00cc46d88bb0b36226c2c780d911e621e418d821700060f8447b82750575036647a803311b622ec1e681ed11c220dc32d858f0b36226c19b88790636000410b800307b20c4c69a842f08121f6c3ea80d9026206240b283b300b60e5c1cc876881b310ec2e486f71ae203640b4431383da166c2c785970b0e238426187dd07b2000401988db081229e447b83f70ea60c4c2d08b8711d90cde0f688f50066236c45d859b1136163c2cb85870cb6238441b82111c3a38ec19e8c6311ca14e42b48121066e13ec3d481bb036e06045a580fe866f23d445d865b1e72302a0f6c6950d1e07b2167c399190507b647982cf10f223d44708837066e165c0f888df03da22ec32a87af0b1e119c10e820111ca375c57b85310fa50806291820083db0cdc16781f111be21e450e88f30b1e07b219bc58f0e6620dc470803311b623dc2c3859709f606ec4798303892e0c4c31488ed0bf23b3217bc8f70066236c1d98415062616e453888ec83771c741cb839903761502167c68f0b0e056418d8001059e22ec34a82d791e628742c784670b3613bc44d42cf8d2a238447a803311b60f3c34f84fb0fae23cc2c782bb159604d41678008857723b447a86550f5e056418d84670b36226c10b82d71bae148c2b185d2855f1d143a384290b6d0a5e32f83d718a500ce14b803284f70fdc189403384f60e84019820b11e60aec15788f6857723ac01983f708a60ac62cd82171135082e233845304161142157c8eb0066166c44d8217089e0d0c44d86e304f600cc6e2810707761a34130833707e903be2968569017601ec0778ca502fd0a5e2c788ea84f709ec6e483a284ff1f8c22841d983b20322105c20b0dcd09ee01988f507460eec13d889b024204944078abb05120a1445d8f290e0a000a13dc59b11d509be06d836482e71e340b941cb84c629b414140ad8bf21ae4571860d09261bba034c6210c4a0cc41394033806623aa02ac3a900a900ce05684910636237c00088f511c220dc0e5824104de0a541e989e303e2195447b8ac50776041c1de88ed04c609843e381290a5a3b7431382a3054e00cc538854f069631a42d0806908fe23cc2f58569095d09be18d81cb11763cac03f823d1af5072e1d181a10b36226a056c31b11be072c2c788e5158a23b4056824111ea239445d865f000207c447b8dd71bea389c479823b892e18a20e5c8e511be) (ReplayFast.packedGroup 6 0x64415140d785a213cc46a401f85a2235476882d111aa0f5c4d086490002258443480330bf2386408b8a830d1e1a7c06b825704be007c07985870c9218cc3d487cb04ce188c31381c681af035c01941c7854632041b440d781ae268208bc9a10482035e1d1858f134200044a0815905a223542cd88b51e0e085c660408181021502012c9a105a223544b08869038e1924012846d01b10096434896105a2235404b83d704da19247318eef01ae2ab44e783b7072e189409a8131090610c43f98327004a1db206bc86912c20b4446a809707ae09b43248eef0666045c09a8131059600960008efd004a035c21d411784da398c1da839705c6353c08b876c812f0f5c13686491cc63bbc04b8243054e189c640805b05b239941da8cfb05c5090e1368e630492090c3b687f3061a273c1db8625026a120a186c24304da398c124876d06660b8c1da8131075e0d4c3c042e386661f843f980010e360e543128483170e1d0c0e9842c812f09b403383f90b7e0d9c5d482491cca0d4c1a28773012e13e20e3c9a10002250416888d502b20c3445a81c705c6085c00182ff00660dc41dc897885e3019c1eb829705521f24178873a87730b4446a838b8d421b7a1b8c5970b0e0b4446a89c10e420f5c4b0886909220e2c32a8ced10b61c6c075827b88522f3a0e3c9a100020b4446a83d712c221a439e83b912f2289403383bf04f626ac09a8b87161e059c08981c707c6382c3af837105520edc192872a87c700044a083f7176109ee4d082e304f50efe0858b0884f7000413d8940877300044a082d111aa0f5c4b0886909220e2c4d5858f04f50e2e09a838b16520e5c1cc848502761fcc587805b0ed90ca651e803282e70fdc57f81730ea50b4616888b5061b166c4d042d185a2224c18689a10b1e085c19483e3089d0ca621989290652287422743298652386c4e0432985a2224c4d080011282163c07c430d928200044d042d182420b444a0820f1c8a3c340a08e5285a30c3448784d705a10c364df8961034624a468382d085ef1e2c0e9804285c7163c4d042d19e1a0e8a0d8c2d10065057e08d8b8881d30ad415b807f002d02d639487e4814b2e6c1f7409589ea00ca034c1b10b1e01a419480950c9209b41e68447115902560d883cd19d22c12034c64904da10740d88395079a2ab420f83a515520ed465d8ba119d23bbc19480a5112e119473180b5012a175c09a84570772205440985930b1e03a403440b584da19241e681e303ee057c05a858105520a9c3e68343099e0c3422a40a5836202941f0409584da107420f83950bba0b8c1fa83bf016a13fc2c080950f9a20143d084c10e5e19f428a818500ce12841f440a59dde1ac45b981b104da192420e83d9014a163c17b441d88be118c31242f78c920e541e68aad03620fd4171826d076a04d473183a515522e84777858505ed0fd60308dbb19dd0bde20f8395083a1a5c29b82f6877f09b41cf85dd1a4a1ba401282d8865316540d8c3cd04da33a40d8832912720fdc0054329997626920d8c3a50e4e30841ca83cd155a107c13683b519762e846748eef0d62166c23581b10b2e13dc019832908e20efc43f43299dde1acc1368649079a225c1cf858719b906c62cd8727072a06c401983f508ca0ca445c43f58d6211c41fa894088e30fdc3aa84bf0aaa1be42778875026a22ba0d8c3fd0b2e35842c381b088d711ac2388475843a0fdc2294471879a3bbc1ca8ce9074a2ab420f8727184211ac0ac826d076a0fd44a086b30b2e11c42fc871e88e314bc779879f0c390fd6358849707ea1d5449d85a10a5a304c30d871e88d7166c1ca83cd155a09b465d864908ca111c45c44658816292a230c21d06470c8c01944578b761772223ce451ca6090461b443b816a283221bc7f30fee1db4301816517b5066e37e819a88630d9c0128d08883707c443f441986aa345a062c39508160f241fd80c487eb125c25f875487c3163c44543118e42370420c831087bf15d42cf43db880e11f21e3c6f7064e1bba010c52300410cbe2c983fd08420e5439383cf024e161419743c580ee38ca09dc1351a9e04ea086c10d116d0f06446800113350efe136865107960f941cf869518c60ebc1a686bb0de10eae7838c17003d070e0e381c313910e9e2018445089610543c443a18a46125c2f04021841200821bfc3590d3a100c0478d2b089635842cb8587082a1d5c34b86b11bcd0d1e2c2808f0b261dda19ace190b2e166c2c387a90216062417442f98b0e0be2190c321059109ce089810b0ee909ae2368acb0b0e116c089823182160f1a0b9c55502e508ae34a8b2683f70dfc01941eb80ce193c5bf87f5094507961158250807300e437841018a4604020a4c5230c2a2a0c234810183fe12b205ec8b70e4e0a5405e889d02022a741fe8032817b1c9c34a88a3029221d439d83fd006622b42c780bd11720fdc2384149915a163c0a48b8909ee00ca0a4c1090292229c236833c829308741d28375066a052422988af07ee033c0f2406985ee18ca01ac65300d20d1c01a824b07a609ac15140358ca60e9c236803500d20d1c2fc838d03d607e469583a10792241a0f5c403088d01a61d3846b08ba17e43298f0f00d218843118493092a0efc0f587b707560ee43508403154e1ddc123827283d7194c1d385f900d21884249846b08ba))))) (q (q (q (ReplayFast.packedGroup 6 0xe8a06cc64d159e388470b40d18aaa0daa067c5211049025e04b80f91169025e45088b5008601dc45c858f0475017610e831c80a703bc06440438b1e036445b80971142000443a88a3105e014c457804f00ba22741e480cf01d2039439d85870b2e1c5c39181390c66010c538812901a222640208375116a078c3b0844a81a320741e48eef04da2ab416b88350b020d7c7cb80d11f0103a604b88a1080622dc000887501b22bc444f8457150609041d1811b01d1017602988af012e228400088750336100c0b6805c833722dc31e8097114201dc45c80d90e760eec1de826302520e0c53886b116e5039604b88a100ee036445188a717f20e44594873b0b0e07442cb87230085014e06c8f01012e228400088750aca036445b88a3105e2b1444e8af1113e0394201819b046608bc44c83e3166e014c22b85f91506179c41282cf044e1332119c5a1097e33dc45c422f916e3bbc35886490792020420b87571171066e2b28721117212fc59b845701d30e3c41240e5916e025c45080d9000221d42a18ac5113a0f24578889f09221594451882f00ee1cec45c85970e2609bc25f83a10fae2cdc45a84830c860dfc312862104c609b435888991e56039407440d98e721a842c385970b1e025c4508077116e000443a88a301b20f4c1e48899113a003c08a8aff15ea0824064815500f20ad413180ef114e029c1c882990bfe074402140d98bf222dc39980d9113e161c2cb8c8903361c741cd822f08e615040158a2e845f161c2cb88a3105e1a3c3d4419b812e228400088751146310c38f87590a5a102c4578ac51139036604b88a1000221d406c889d02db0fbc74a838f08ae2bd40cd40d98d1222dc04b88a1000221d4451882f01b2226408a83a30d2a115c08d88b5104a045c19440d9879201dc3248eef0b2e161c3398633103a1a5406c8fc10d91025e119822f012e22dc31e858f043a2afc0b64233845e025c39088b7114620bc43a8233113a02c414f863d0bf22a0c31f860d059e179c0c48539099a0e5c38f429f812e22dc31e8a350b1e082c45a86b905ea36a2119c0970776098c2c7820b171622d2117c0f90d2a22d207cc58f0415025e45c858f07ee025c3c9889c812f025c07c8898812f22dc23a887507ee228c4178097039f053c229405b880611f2026c5cf0639011e0ea866b03f607543ad84330dc63bbc02681cf00b6011a0e7c6b104da0f2c14a86e30922019c1b38293199e0c9c21d870f1c2a032c295405b809a01a43248eef03f607543ad86e300b501360268be080b71ac413684330796016c55683b5039e0ccc22a87550e56078c2d083f480b70f2c1368e63083a1c6c1cb862500b6333c1548327086e10ec24181351c15016e136871b0c4a0e5c38e83cb1cc6107414f8431026a153473281d3069d011e324826d083a0f2c64082a70c4e0a8c023805b06d20b646a587ca83ab3a6411781db046625120c4c65507ae0b2c13683e4825f11a45174063864a185c0b4818900c61dea004c12f001104e609c81d4890322140008970807f02e42ad851d007e36ca23ccb8d1d32119a00ec2d111a9004e00e801288e318f432680df003d11ae32a846d0fa5006e47d8907000221ea009c01b0026119636a888288bf166c0d0c1a1114107ae23681ea82bf0fec6e7403382be00ca12ec25d00650196032803281cb0394019414f829e00ca006c00d00650d5e1ab8032875b211c01941b3836600ca06fc0df00650b9e17383ac88af3bc4019415582aa00ca223c637006510b61738504883f296c0194239847200ca0e0c1c10065056e173815a87f31d2c019428d85ce0a321f1c8c900650efe7a3803287732d1401943b7971200ca1d5cdfb00650e3e3d1803287032b4c019437d9b9a00ca1bdc9f700650de63ff803286ef330c019437185ce31a21b7ca7d00650dae37c8032863b1bcc019431985ce2c8218bc6eb00650c565ab8032861f28ec019430d943e00ca049c09300650c16187803285ff0c1401942ed870200ca171c36f0065026604c803285ab0b5401942e186ee00ca130c2e704c10a76173838e84f70b9c170425f93de00ca12dc3170065096618c8032813f027c0194257862a00ca129c31d00650926352803284871a9c01941c784b600ca0c8c2530065063612b8032827b0de4019411786f600ca08ac259006503ae1be8032804726fc00fc9a1003e008a05bc489043a113c1a180b7054502065568e6502522f1c1b540238b1e224c01180811281035e17681270599020616888d512c200440198081121e068c494859b116a084417f408185a2235400880330b3622d47228ef11d2a3eda011c8930b1e0b4446a86550046243c0408ed107b61a1445a8e5301c2147a040c21d0066166c0c688b48047224c23a89c10e42165c16888d50caa0f3406b86a100663bc407580810f5e093408a8023116a0aac1a18e5281030b4446a896110d21f4c04080f302123edc1d140eb8d1e0b4446a896110d211cc30282cf0b0e192c3d4879d072e099438f852d0279035e16888d5079a1c844b0886918c6166c2c388b51c8a090430a8a830c1e3e646c284730bf603ac14e827a804b018463a401f934231544d0800112820094487801f01ae00cc1de83bb0cc60a2c1d58f070e0a04140db40d78002250416888d507ae035c20388b50caa0eec12582630516) (ReplayFast.packedGroup 6 0x10cc0a98af51d2a01b4022812102462334021881901da02ec00288cf029605f42c88208800b00142a1804f0866054c02288cd1ea62bd474a8123103203b40908043021201b4565833b118d03b6064828507750116466843302a63d4c56288cf008a231c42280050c7a20cc18440459ea610cc0a98e9500da05fc0228e73042101161d18f530866054c0028e95158a013c036817f15ea090407681071d4a1f1c02240ed8866088c076812f095d01b67a9843302a62b1446780050866054c7a98af500da04e476188c6827301d46ae8285103101b61dd8f52800b3d4c219815315ea0014036816b1ab901b60368f530866054c6bd8663103101b621981530246001403a817f02723d4a002cf530866054c036800502731a14106804301f3166c46640059ea605fc29d817d024620640a588cd0512122c7b38005001901b67a9843302a61a147a9843302a60f5403683bd158a050c2458819051200140f8800c81e7193431e801d078a03ae11d800c817b0004466409d813a0032043c211008501fe1c681d303d901be6d5859d086a105416f405f83ee35c40b440538ad201fc6be805280b70de46f0400d810e00344a2806f112e017c02d891280df00340ed894480b726944b489c3010e236432a800d128a068c496805b00dd00364e1808711b200344be89a5071602f434a89c103aa225c068c58f08c102f6006897d13862694236808711b219544b48871045a185402182411c8a03aa006c9a501b603444a289c3010e236405e80d1134a021c46c89c3001a195435089e50e36092c30a8c6310b6244c1e6894512d221c4239858f01e6225c01284010da20ebc19a40f3842e021c46c81210636015c22982ab08ce2ad2006c945134a03ac006818d01df391406d400d81d6115c4d28ef9103e20f4021800d041e163c0db856916b503ae4d2858f01d6003406d40eb9386269404388d90006166c074c217008502f605e89a481a303444d289c3010e000444b805f122625a40d1892d00df3a6406d8001112e10cc03782110755034604388d90022270a05ec655017a03444e081fb03aa225c22b820708ce11e4107879707763a5414285e281a3195405e86e301a2036e2cd804281a306cc00685d5042e000c28f812106ed02f64b4824b0d42216c1ed86150b1e165c2c3804308da085c319820b0776113c40389c104c60d0c37b80b7854a35c428940b18d32092c1488c8110b6318c29e82768087010c45640a9867e0ad2052c4e31006100c6b040978b0a350c34b4043916e010c052809711420f4c1e480b0812f02dc43a80a9113e029404b8043116e1a5405e889d079a226406d80e901a2095422480d9114d03a606d80a9113e02dc43a88b7014a010c05e889d079a22640ee8097023600cc1d182411796229c1d4807f057a11340a040db8152227c05b8875116e029402180bd113a0f3444c828104fa1e5c068811b07460ab422740d1916e029402180a9113e02dc43a80bd113a0f347978f3e817b0eec1de86851d2a0a2c144814707da08645a9827b063902de0528043116e0f5c1e780b191321a3444e40a98b1e029404b88b7015222741e483cd01622282054c0a91172029445b80b710ea00041eb88a102e6226205bc0a911721c9c04b847502be2a72054c0970dc60a3c45080a5116e02a444e83cd016302f444c40a9814a22dc058889907ae02a443a40b1812e1b8c14780bd114102a604b86e3051e2284021821d0d0a13dc06740a5812e1b8c02180a501520a3c450858f0162227405b821d0d0a033e075844e816f025c45b86e301520a3c450864d0d2a03942c380b7113e02f444c858f183a165c451882f10ea000c61781e3044102c645b80970152161c05b889f0b1e165c45180b1072a108418040b7814a025c37180a9051e228c1ec80e90b2e1a546c6858f0812161c3ed87ed0c962da435a8c0908da1bbc06d85128153163c45c80a5015222840008875016e227c0b6804308ae034444c8115088e033a068c8b7012e1a5406c864d113a0d7c6318e3b0de21ac43ab8043114620bc2d08233014622ba05bc0a9114232b404b40a9916e025c054889f014a163c23a83f7017a22640a78002815302941f681b10b1e0fdc10f875301a21152052c09709ee227c05280011142163c05b80a9117102de45b809709ee029400080e90b1e1a7402188a3105e1c842cb8587016e227434683bb1132098c270842b073e0bc428986b50cea2012074c0970c9a22da05bc8b70162025c34e85870b2e29e42c788a3105e02dc177835b0d0636143608300816f22dc05888af014a025c34e858f0086228c4178d170dee1ad435e8509016e226406c80e5114e0cf42b1848907522cba05bc5870b2e13ec0008c9d193e0e640968335060102a61fb842c814b025c02188a310ea029445c80a9016e2282054c69d08060d642c385971a6a34ac225858f0c96130c0e287ad104207f405486cb1bcd02de04b84f7113e10b42c783f6814b22dc04b84f7113e1a74371882f051e29e445085970b1e08742c3864d01b2229c2b480a50c2a183c239877501e602dc114817f1132015c5e940b7812e228c45b864d0d06204c371828f11421c840218123104a198c44e80b1055e22bc3588055016e2262052c8b7012e193410e804304960bd444c86b10d1a0ea41ba863101490396084853f0992)) (q (ReplayFast.packedGroup 6 0x10a0d6c20f0085047608e804282430484021409f813e010a0c9c1930085062e0c58042833706b4021418f831e010a0cac73d0ba900363ab800c83231d4c00641858ea200320c1c555001905ee1fb800c82e7123400641718dae003209fc6cf00190146028800c82731d6c006412398720be2048cc39012104365fe82e8807f0e1c01f40d781ae0b2206ec3cd01b903e62fc85e681e7393478e40d3838a070a067c65b0da5030622e88028177195407940b98c9e08aa053c65109c102963288418804315a40104097804e1ff204ac2d11c8d01ee11b807a80ef19540b9400587a60012019c0770065020e019893880f723ec1e7894280f3235c46181a3117d01ce1e4847680cb0cb45e24063827e010a022c501001900f63968c8108461d1a01bc3bb04fe0ef201acf31074500ce4d18033006a00444664035806a241c1e48037003e00cc031800d001603e424b4035806e007c031800d044a00cc4a8863d007a00d420186a10aa22a9c2c2802f014900f601b801f00c6003424b800a806f00cc01b88cd00161b8c21985ef0c9a00f41e4890707aa222c0328043001e100c4a88a9d0e2601141dd81df0d19019657f82091b0601e429d8ecf1c8900f61ac895110b2020a01bc0330d321934031885907a605747a2824b150602c2019c433007a222c4d18033003e00dc021800b024217bc1088cad019d00de4d18033003e00f4445895110b2075c20289071956214a019c063001a00cc021800b0b2a125a019c9a3006623341e98063001a254442c800b092e21344908af107f61a7c3478c330392025a019c9a3007a222c05c807b0866007c31e8063001a00cc04a8907079217e401b819100ca25c41fc804301760b54053899b148601ca053ca4f1ba901ce031800d0322045c03986b10c46098c15a82b700f21bec72b80c880e7018c00680a700f201ca05dc063001a248400586ad092d029e08b8191057e241c031800d0086002c24b87030d5a0ca44904073819217343ab4037803e045c4188073038e097415a80650c56098c0c180c112e202ec061833f1baa266c16e85c706ae096c04c8037044604e43ab4095822e17e40078abb106201cc0e382b500ca098c053897080f700f444589a3017200cc21986e3012a241c55d88310016048c2f78d8300f6005c1be40b9934600f444580b9120e254408680730066034a086c0b9120e025400f843d061d034e41884470346248204ac95110b2025205cc2831b06289c05c8079070208e4418409587f2075c021403d9346025400f803d195a248201ec84d003e0f54031800d12a22164021840503ae07bc483803d14ba233201ec3ef076e1a34081803c812b002c031800d092e16540218095109a248204ac00b00c6003424b83fb10a20fec1ea800b00c6003424b81f912a22164207840d18d608d42c285930d2e317406988cd02d204241db40639b6e10cc038873d00161d8c37185f100c60252077c5d907bd036e26d84df0c290256490841107f621140f88159012a2a4c001409583e210cc005873d0ec61b8c49083fb0822254442c8445062207d40f3877b1cb1018e00f800b092e003439080630d121cec202809480c7007c0058497001a07c400f884d008607bc20283d50016125c006895110b211ec2258417120e036c4b8806302120edc0da88cc81b7007c0058497001a1c8429181f107aa213402184050e7600344a888590e72213402181ef036a112c46683430cce045406f83150e160f0c12b40d1892e0032067c3ad1241022625f800c80df18cc1a98bf30d821d1a00ac06f002a26fc044811b074609046d4408993460efc077406f81123a0c00a817b00de0e8c22b8115077e033c49583ff07f6010c4a18e8101a219bc351848b0aca05c2068c20f087215a40bc8b9b036d033e1d183bf019e250c20281c0819f0e8c1df89a3083e06543cb80b90772036a037c089002a26fc0378457114a32ac495841f032a1e5c067406f81123a0c00a89a31c5a01bc46b83f91e8501be00a8943137e05ec488886d12ca1e6c578892b07460efc683806f008502260c68e45021900564d1801501a2250a00ac19b0366268c0848071001a06f446b83e3011225ec00a858f159606120dec19b031a3914021817b071e10cc3cd8071001a2444495839508161654556823a8367066c0c683a2833705ec74181b307c6235c0de80ed12863d440068e8100f6055c4888363033633a449541c19a0e010a0d9c1b3128606f67408460836725ec74181b313460e8c1208bea8367268c2c7819b80e203aa0c2c2dd135905ee0bd8121021901ee2b4807a82fb06f4021417b9d2a0efc1d1407b80f6086c0bf41758d561a1a0b9c65712f505c60a2817a82db0c5c42080c882d718b4006415f86be3e7c151800d04c619c20abc6e308ce03b47114029884200a20a7c3bb077a0a2c0ec414b8bf61a44307413982fe05d42a98156825f0d441b8894081f3268c483885912a20d1a076c071128502f61ca85b710261e8431981850cfa306a036c0bd118101162c58d610d42065c39d859d049e1c4c401860c800b2334219815301f2010c09080051ea605c402288bf07763a5479482891032380434240458866054c7a980f9008600147b38171008a233c419806d047a231a036c1210ca60c24342823f038101162198153000a39cc2b240059ea6) (ReplayFast.packedGroup 6 0x3449d8135170e12740488107021900360448563020617b40f181c1037a0fbc0b480c9031e015c769800c820f1adc1a441038112088a078c04110fe23ec04180f512762e1c2d0819081bb250c42180a988da194c35085871f323874306824f04610106041800501ba0102006c00d067202a2020c083000a023407840078a460104027800703be06e207ac089032103c6041859b010624cc0ec894100a21a8400280f1091618fc21e816a81e3021c04485650bc9037606882d103b2030e499808d8b3600c2028c0830b36014203bc64d0d2a0cf4139860c8057161c2cb802a80a3020c002804583420eda018c087024208a2010c1ff0119001600280118b36020a003c0c30041001600380111182001446b40118106001c0188005008a25040688153010e0374018838b002101160418031000e00140a981210f36021c00881d9126615a408383a28063250c0038f230022021c0188157040201dc04140318432250a008c007002200140a980258f3604841104011928600547914007808a001c0368876800f00c40038011008a21fc0038031004a034435086550496020c4f38051071624cc29181ff0e1e0d0c2d84025925e210c0978941010619541258d170d422a0c6c280b11c32009464e82a31902216c36884fd066900c6022800701ea020c0008881105604dc449803103c607040de80c9063e107c43e83fb088a112c207835d009100c6001838f03f2028c18b80930a520524078817d020600c4232413780021a54578887d0146024c0de838f029205f4081812508c903d60038045026e034407a81c1037a03240b88184826f01140038941010621fc4978843013e090422f83a281eb000c075c38f038e028a04fc6550d2a161c63185971c320ae46058aa70d0614fc30e87a90fbe10241ec800303c607040de816918fe0324030831f0b01001e0228006813b000444a407988da1542022c09d0436011405d81211606100c0cb40458106027410d8087008a027c2b480eb12b601e2075c0d1033101e60438121160604845418079117a2bd41d181fd1e5501e60e48078813f011441988c30436027446386530b2e161c04f80d100561a240758079117a2b140f78051030900ae23686531c3a1854015860c813f11b42c386531186007c4ad8acf08b60cf4015cb69005617f433a87b104a1011604e821b010e0114068820102422c0c06886e3013e1a2409b80eb01ea246c39383fb027d03d634f868f02421954043815908da37d456685870c221c6c38984630bfa18cc26187390fe61edc40387c5036e110c0c0834b06ba0c8413b851707d2059424d883f033a121c17b80f514e103ae06880eb01460a4c29482ed0e2104de06881f0813f2a0c075404584360274043801f026e15a40908b030d2a0d7c32a8a8302fa2bc437b8093013e14242f685a10306022402280c9083e248c5dc8c1308fe057a09bc12116061a540be8af101263d0448d80a3883e081204ec21b118202740b08083010e028c068850301bb080449940a38d42021c097812102b605f40458f12813b230410d80870106028c4a080d1040204840438933026e027447d84570746063441c853b02fa024c042409d8d1224cc23680d1118219544978843010e0e94399817d036e024c04f8099010a05dc2b2848b013a181c12682cf037502761d280d1118203740b9809d17a105de2f2817701122e6a0f8c1f10309028e043808302421a540ec80a30e761c9c48a81c982fa107c0fc81f48147195434a8121044223ec6318e3b125e210c04385870b2e1cdc05185f91dde0b3c35987a8814724cc2b48221039223ec4998569125e210c49d80a30b4217b4111c5090dde1ac40064221877a115c1d18143031a20e210dc0151286235c10c81570442086c00542218432055c04382008437005446b807784961a844bd80771cb9086620189bf0ca211f2010c1830041085e0c5878c842b03a40bd84528087113c1b5818b07e20bfc0214105820a10fc2f6413f830a064409f81710306032439d831701261a2412f4213827206b422940fb89f603ec1a282691cc6327a0f8c6b103e108460868c2902c5083e39086031dd6206c15741138b36165c1ca82db197600a452f842107ce24d425c8265025a02d4091811300ca076a106c6430d72345a103c1b3089d08161f7818b0191080e00683ed051a0eea0feca270a760a2c6ae410780ea041c13041f983160fba0fac0930191068e09083a282eb2bc434a890f12c2068c4df417382e605d405f41f19dde01420f7c8cf0612231a03dc07b1eae21fa009c01317a107b61e683cf10ed079e02881390309077e24784a9163203220eec33114ea1fea0edc72d07d630943a441d98586250a0a4c093008500264a1892f108619541258e19029607544a08ced0d423b442cb8f990b0e24cc319877502921fcc004893a83ab092c32a83d7004a386434c8bcb06aa0a440538ab118c6036c2898c4f101230a463f877283a716840948660839312240448556838f07140b6c09302f9047e0e081bd02d901d603a811f02fd01f603e8525012603c2087c4d1021d0716092811d1071070e23f8489139a24ea0dcc3730c5d010e0dc8042836f06dc02141c1840a010a0dec215008506d610180428127024c02140998132010a08fc11f008504960928042835706ac02141b38426))) (q (q (ReplayFast.packedGroup 6 0x113a029cebd1199014612580050e421a84740873b079a0ff454185850b26052c631817d098601bc04587c505460bec13482cc809f222c0d684f08093048444540478972074c52f403f8c961ea43d28187170100de2108ba107ce16943fd40358d42001453c85930b0a049c390858f0bf21e1407c860d048e0bac00b864b0c6603043d487a51cc604b40c3827107261bb200bc6bf0cfd00160028595009e001403c8049007e005c01b858f008e00d4483865507ae16141dd83a304c6164c12083e50572302c14b80c0806b011c32a83d70d2a163c7bb8109023a04945fe890710620ef41c7812912422aac0b181e90069011e023858f00a601444904053874a19541eb86950b0a3ddc2698395174224d42c98aa90d2e2c0c60540478caa0f5c34a8f770212047409285bd17fa163c418838f124201a401a8067161e131a01bc079007e011c01b8139003d011e027800500f2012401f8017008e007a028c053014501260028595000a00fc0278079002e01ac007801d0d2a163c7bb8585086621644668049076e042408e812510622aec09583cf02d2017c02b830d04fa17e4028404f800a16540028017007e0f8409081a3035a05f4182844e806b19341eb86950e4e164c269858518c6163c01a824d0112013c1a6842f0de21ea41968333073a0fac07b8fb2811307dc2ed83c7009f1a5c2c087e916d101260f481f70bb6013a01ac6950c9a16140248035181607dc1e3869680d704e40fd845080a706cc0b640399b0a183c5548774802f00142ca803900f2001400b805300d60f5c1f08017000a01e401c805300d600fc1e6812b035a0484342844f00e703840be405380f2007c00b81e7007d00de21980370db500e60028e7300a600fc00b868d00f210cc002808f02720074007869900e604ac2c783e1079e3ddc2c288590072143405c83c70dde13142c982ef029609d2039c1a3000a00fc2c781ad1d9e0504227406b8caa1a842c780cf035202c201cc58f0d420d042c284f700d601cc123824f011a0bbc37b850b007202bc1988e6318ad00e637b850b075e022466780970071023618982350b260302039c58f0d420d042c2814b009200d42c9863303d20f1c2c0406b8d421614377850b006a093c17a8313046a030201ac5db0091005e76880050b2a001401a803f00d6023400e86990c7a1e1411f8241048e093c1a080171ce6163c09580731241005e31e800507c23ddc2fc8f0f079e163c00b88cc811b04e42ca808f1ce500d601f8005011a3b4400e859511ae13dc49583ef0316063c3c680350356113a047c4510f1a06d4229408d9da200fc09c81af11ad01ce57f83ef031608143c68206802f007431e85f90c1a001401f843313961bfc2c78089037e07a4667878d00e6015c2488495002e35fc5ef40898e5603cc2c0407382ce164c04b406b9da2001403c8073003a1a642ca806a80e700fc039800480f33a0400240738b2a084a035c09b0345014e2ca8004807300e406a806a80a3272c2de83650605013e15d86f68093161430a860f0b2617ec3f7802c807f0014015c58f0105003e3268094800b003c002817b0b36002a007c215000900364d6886d04d625ea003c015112900160068083000a00ac003809d00f2120400780890ac600fc0008203047e21f201fc0011056220443d807b007e0b440688050807f100c35080010c9a01cc0eb80b315a1003e0068007010600ac0008005013a01e424084030782003c57f804905a20344346804f007e166c04880c880932a7439380dd10f9003e000807908061a84415888110f601ec2cd8597011e110411a8587074e130c3eb82f701a61f14609878900921214066878505fa091c06b40078056020c0298005000e03140068079000a001c20186a10a86003c046864d1202213c4a38aa703ae01f612081a280a7020c03e802a800f01f40068005000e01e457f80530231001e05582d101a2001c03c8403000225cc480884f128e3d6c2cd81210b2e023c2c3823508820e8c17b87d70482304c3c2848480f3194c03c40ab88061a8400083590c9a166c0438121045202ac480884f00e62944059cba50826141a055c64d00f101f600680050b36100c3508087024207841d181b7031e3392015c00d01060014015808900fa02ac05982d101a22d8c57f80c90a52166c03185e8816701f400680830002001401580ab0dc604545b18aff02aa03242cd806301260edc1298125023a0c2c441838f033e0522055c083015602cc062c2d101a203d2055c09d010501f6078800480a3148c2f0402b8106000414a80ab01a20b440288881112a1a540158af1090221f42cd807c81670004415888110f6075c05940ab81060004078882b07820314055810305a2045c23880df06121204333852307761c3c35881ca820719340c281910d6216840e58800818b020c04e859b01670004440882b10f6045414a810305a2031408b887d014606f404980b304a61204344802a8207000444082950dc61a540ba802b10fa120403ec0a3037a04f403e40f180a2020a029c20900a6003a055c295015501462cd8041822a068a006c041001a014407880890406056a078c15b01bb27541de40918382060c13c400d8106166c02886a1000a010443f807b128623ec04180dd1266210c07880d1024e0b4448a864d0b2e161c07280770a72) (ReplayFast.packedGroup 6 0x195400284d10d2a0ae4605860f0c66030438d80590b021b0424f8050804f00041c7401b8caa001435c8a8302de2e2a00cc361066d003e002864d0d2a1c8400085f90d7236f403f8c0c80130054000c0090496000400280190dc6003c34c84eb003600c44458e5d004d00c6000869900321b8c007800500123ddc1aa824b07ae038c02582a2804f006c00280010dc61a6400c800f09d6002402984e1049639046318f771e660d54445882b0b0e009c34187b7100e09dc05b401b800a000437186990032003c275800900a6092c720885b18c63ddc27983fd080e0d54090808702fa022c17d82c1059a1f14261858707da2482004c00100321b8c00786990012006c4668833118611b402f85870b2e01dc43b401b8036002421980050e42000400c86e3001e1a6427584f7153a015420380d910b203a47bb805312421a34483803111160f3c01c8109023a04941088ecf106204c41138a43040a032c37a8d93075d00c609081a3006206da016c39905610026016801b000a000400c86e3001e1a6427580091186233443b859b01d2161c2cb80690076233c227834305ce1bdc60486330fe6201c24285131652032c094813501921a4c45e403b800a0004371801909d6006c0168009119a21dc41985970b0e01dc23480690b3603a44638563091200ec1dd83bd02a20a2c22780c901ce0b9201dc01b005a0024463800500021b8c00c84eb0ac6233443b87211066165c2c380770a7e014c034859b086622f40f68211025212ea01cc1b7074600c60c78ece801300c400280010dc613ac01d840707fa03a400489208063001400086e309d610cc002872100020064371800f0d3200ec20383fd01d200fc346812b0b0e165c7bb80e500a60cf42398049079e08445fe8135026204b4107803906b6091c01840498076101c1fe80e9001221f201fc005000200642278343041900c6604803e805b006c00086e3000a13ac01688c70076101c1fe8031117d00b600d800500021b8c275821d009e00ec20383fd03461464090891b04aa202c0c781b680570654005401b8036000400280830066076200dc04900ce001420d802b0e42000400c80830066166c42189330b2e161c02980770a7e01a4346841b00f6006c1088135005a24ea034c0050e4200640008a9d05e60832033c0490056001404180330185012602488c080bf3974116807c80a7000400280190dc6003c02940558002001400c86e3001e1a64056404b80960752029c6bd0691009e00083550496001400c86e3001e1a640ae83cd03aa029c155861501b6009a016c5630c69009e6b880271019006600c897b0002268c411802c80a31b0458a402d9346166c016403b946a001200cc0050e420004088800500e2250c74080e900021b8c01682951e66006448883bb05120a2c2278f2100e60a7200cc00500e2250c74089a3005a0a544b2800101fa24ac01888950922006401d89ac806315a40284019874a0004002802d01fa24ac32883551e660a5403889431d02158c0288895079600c400c405181d2048403a83a31926098200cc5630912157405f8019031e0c641f9403b826a00140008f3300a21ad401d4051814a000201dc5970b0e0282018c263054100b6002807112863a0407488d7000a01c44a1800109ee24ac004c44f042e0fba000c023005a082c041800501da00240188001108602a449940098106166c0288031000a00b4000800900da1a340188001005a01542b1893b0a5a014c2e080050d42002403680510cce210c497849102b21c8403d801b007604d42d785b50b2e070c2a786c3090a109c3a187f3021a18cc09d85fb058a19fa02ac055005a00140188001001201b4028855f00c50156016800500620004004806d00a2148c2f685a10d1a00ee000815900362e1c49d810100aa00ec0e2817c80a701440188005005a0004004806d0a46014c2e985e90ac6168449d8b870d1a23ea029c52300c6070424781b880a300c4002802d000200240368843125e03b439086a10bf228d4541859b05d60904123824f0b0e165c00b87a9059e23ec1d18abb038900c6018802d041500c6350802d000a03b420d803100a601240b0805112663974041405180a2020a029c65501762302028c02d0a4615a40188051000a03b4019892f00a6230202bc5690242021c03a8ac5077a05fc49d8129028e050c6ae852d1072123c14386ae80a719540028721005a166c2c38597010e216c2d985ec8063001407680310106001435080331266194c2cd846d00fa1852018c02d002200c2028c00501da1a84028804902c22a0a028c6a100a2020c00280330c7e24ca028c02d009f00142998030805b3a04016801e809336dc002402d8b2a00b201ac71f0e820ec2016c58f0056012401a804f16063a043c280050e421a847198951119a0f5c2c2859310b6185431986751c1a1fcc3f585a901de175c243836d0059013e7408433000a1c84084811d024a38cc4a88859119a20c412583d70b0a164c3c282d310b603ec33186da806b3a04024802b0b1e001401a8b030f0a0e8c1c284331d9e157c027868d0db5013e4a8832f1242063c25e81b3036d00d60158e81009210cc2c78005023a04944a888591062197431e8abb0db60f3c0e680348093163c015804f009210cc719888b12a2216446681ad00a21b6c02986850712)) (q (ReplayFast.packedGroup 6 0x7ec22740098b1e001e00789a30b36003c00388d700020014019894305c2004a003c59b001e001c0048895079600344884009801e0022003c00f0002005400780071222166c006c001000a00cc0078943041626fc0068daf0009003607486631e42016c0db4007801e00142cd80331286000400380e90021001e007892b000a00cc4a1800d060e21b44b288950032006c003897a8037161c3d34019801e001401989430b3603a4000836f11ad00360028033001e250c2cd80e900020034008cf1f02fa06dc04c818f071e2292006c00f125600340028033001e250c2cd80e900020dea006c011001e2254011800d000f006400389ac80330e54002842115d500361ca800500222e7c64b800f112a25ec0068543126a07aa008c0050066003c4a1859b01d2000446b82e108b1001e000800f000e00144138046801f0044007808301d2000400c801d1241006600f80190caa0044007808301d22544000800508c200c40d186dd0482006c6058e41005e167c48385750971007e008800f010603a4000801f003b0e3c195801c803f0064008800f006a020a00ec17d036e02640c788308033003c466808300020b84008801381d2113a007c011000a00cc000800f005a004c01280050022004c043802d001e00cc0008019024206dc0c080eb122a001432a858718c6165c421892f000201f401e86150c1e3614239853f0a7217ec3ba80ff0986187460387c50f76180c1648627004e2a0c13b4019805a0014019801900260044000808701d50066016800500662454390800f108624bc32a8019001e1954002802d0066245401e80130022048434a801f010e06dc00e8beb126615a4291810502f100760088013010e048400081b7030205f40498099005a1a5400f868f000a003c39082950066007447d83a300ae0634042853b10710076000800519760f9c255842480330934303860b191206ea009c005006600b40098011003200040754013805a00140198011001e24bc00c83d9003a007c000802104860924009819307dd0086000801100c600b40028033001e24bc00c83d9003a007c17181b104b2066c1f8401d800a165c3908655153a1a546318587005100660078003005a0014019801911f6007400f800f0caa106c14a8153122a24bc42180110b2e1cb470c81e300c60c7c01c89330076318c01085f90c1a322429f8773185e05a403084f880430a2c2478020807700b40028033001e24bc421841b052a054c32a8e190b2e078c01c89330022018c18f801d003e245439680010d121a3c01d85f919121f4c305803f0b0e1ea201fc0050e5a1954133895f1672189c2978c2f0d0100ee29181ff023d00e6235810b15910066002802d0836003c32a829502a6165c01989150e5a3864421892f0022000452f8cbb07ce0064096826500c900760028033005a24bc007865508360a540a989151086165c3968e1900220004089809f183a000c12281e30b0e01dc29f8609185e00740b48c8900c204ca016c011000203a40168043007100b6007802d000200441e6812b039e119c00f80e9005e00145c5829b1b8900e60078011006b03a4001402d80020044074802d00630c8c00f402d800a1c8400786550b2e004407480330d2a2a747bb8c630b0e00a424c800f0d2a006c00880e9000200b4017c12102fa024c342402d800a00cc008800f0caa1c842cb8695153a3ddc6318587005238ec0d180e502560364120842114be12e46058e4d180e00d409140298002190400080050f860b1c325402794be108460381da803b1c84108400f800a00cc0078011000201144604019897200a42be8424801f004400080e9001e0c8c00e400f802203a4000864d0d2a003c02081210346230c4198f2b00be231c2b48179028605145cd81b6801f00440748001000a003c00c86950c9a009c22783430de21ae4227836b077a016c331814d036e049440c402780020dba00cc00102560dbc0f6400f8d2a000400880e9001e010409081a301b2231c0db8f2b0ad207ca007c00500661c8454e80010022193434a85870b2e009c204801901ca00b443b882b001e1a32016c005183a1c84008803318da084200cc0050066004400c4029805224d452f84b907ce04b405e4019800a1c8454e80010c9a1a542c38597004e10241ec80190255009e7bb8001000a1f643ed87b30c9617ec6058b690d6a19fc01781e48033001434a800101b2006443b882b10fa22141708115001e32ec1d48b348033193400080e50d2a03645fe833d001e11cc29c8019117e246c17083b7022a0ea408e8125056e09f448c40198d2a19340028f770e4230744af87f8802300e42cd8011000200641eb83cd111601744834019800a166c008800b0e42119c36e89a1000200e432a895110b22a741ff859d0b16248400d8c630076087422b804d120e134400c803104820e8c08d8027106100660028019005a10a42278d3319a100b60028b15016a34840e883b30e3600b201dc59b0022002c23389a1000a1c8454e86dd00721954631888b034a069c4a882b30252043c6664039800a166c390801100022334170800b08ce268454e83ff1242107c10f844e806b001472d80350d1613ec63185fb0e520b3c01c40358fae0f4429680050fae1dcc24285fd072e099401a8c12807300143d4876d016a30241b086c08063) (q (ReplayFast.packedGroup 3 0xf3c4cd800d119a0b8400981150022248465d8a5f0972098c09485a1094a0ada009c009001e241c00688cd0002004c4d083b70cba0caa009c009000e0014371802a801b00240058159000e0f3c00281cd018e266c42c843300021954006801304da0624777836709221b1421d8dbb0ae216843a18080802710cc0058007001221641e7800d0caa0014063899b0b0a164c0088921072a0f9c0238cbb006e07744b882650cfa11bc01340118012000400e81b30145003e00489a280170024005888a801b001c00283cd0e42195434a8a9d09a2164c631858509a600a460f84211a41002e0038005035a0004004800b032a) (ReplayFast.packedGroup 2 0x8595000d00060048083001225440078009000223340068009000a002c00383d710b205642c285930022000c49081b50366307c064814f063e004c34b8c6d1c150006006800100120edc092811d157620c2009c5f9000a1c8434782350d7e005c1ee8e96801b002c003800f000a00040048907018e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2288038 : (runProg 6 (evenMask 217) (s2288038,get4 s2288038 0) p2288038).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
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
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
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
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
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
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h44 h46 h50 h59 h62 h64 h90 h92 h94 h95 h122 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2288038 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3668,(R u1 Z7 1),(R u1 Z7 1)⟩,Z785,Z1514,(R u57 Z2503 57)⟩,⟨⟨Z188,Z3946,Z188,Z188⟩,Z950,Z1773,(R u101 Z2729 101)⟩,⟨⟨(R u65 Z415 65),Z4038,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1102 u150 150),(R u101 (R u71 Z1988 71) 101),Z2895⟩,⟨⟨Z599,(R Z4115 u106 106),Z599,Z599⟩,Z1224,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3353⟩⟩,⟨⟨⟨Z35,Z3824,Z35,Z35⟩,Z806,Z1566,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R Z295 u69 69),Z3965,(R Z295 u69 69),(R Z295 u69 69)⟩,Z989,(R (R Z1843 u44 44) u164 164),(R u62 (R u50 Z2771 50) 62)⟩,⟨⟨(R u90 Z478 90),(R Z4056 u106 106),(R u90 Z478 90),(R u90 Z478 90)⟩,(R u7 Z1132 7),Z2053,(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨Z652,(R Z4136 u106 106),Z652,Z652⟩,(R u122 (R u90 Z1334 90) 122),Z2382,Z3443⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3908,(R u65 Z71 65),(R u65 Z71 65)⟩,Z864,(R Z1627 u160 160),(R u50 Z2651 50)⟩,⟨⟨(R u71 Z328 71),Z3984,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1023,(R u37 Z1885 37),Z2819⟩,⟨⟨Z520,Z4075,Z520,Z520⟩,(R Z1177 u95 95),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3227⟩,⟨⟨(R u7 Z707 7),Z4164,(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2414,Z3521⟩⟩,⟨⟨⟨Z158,Z3925,Z158,Z158⟩,(R Z913 u114 114),(R u37 (R u1 Z1677 1) 37),Z2679⟩,⟨⟨(R u71 Z363 71),Z4003,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1072 u69 69),(R u37 Z1909 37),Z2858⟩,⟨⟨Z557,Z4095,Z557,Z557⟩,Z1201,(R (R Z2222 u105 105) u123 123),(R (R Z3311 u124 124) u126 126)⟩,⟨(R Z754 u95 95),Z1452,Z2468,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3691,(R u1 Z17 1),(R u1 Z17 1)⟩,Z791,(R Z1521 u26 26),(R u50 Z2551 50)⟩,⟨⟨Z192,Z3950,Z192,Z192⟩,Z958,Z1799,Z2753⟩,⟨⟨Z440,Z4042,Z440,Z440⟩,Z1108,Z2011,Z2907⟩,⟨⟨Z626,Z4119,Z626,Z626⟩,Z1228,(R u46 Z2336 46),Z3382⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3868,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u1 Z814 1),Z1572,Z2626⟩,⟨⟨(R u7 Z305 7),Z3969,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z995 u148 148),Z1861,(R (R Z2800 u114 114) u126 126)⟩,⟨⟨Z493,Z4061,Z493,Z493⟩,(R u7 Z1141 7),Z2057,(R u57 Z3116 57)⟩,⟨⟨(R Z673 u142 142),Z4142,(R Z673 u142 142),(R Z673 u142 142)⟩,Z1352,Z2388,Z3469⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3912,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z876,(R (R Z1631 u64 64) u160 160),Z2656⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3988,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1046 u5 5),(R u101 Z1891 101),Z2830⟩,⟨⟨Z526,Z4080,Z526,Z526⟩,Z1186,Z2188,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u7 Z716 7),Z1401,Z2421,Z3545⟩⟩,⟨⟨⟨Z163,Z3931,Z163,Z163⟩,Z922,Z1712,(R (R Z2694 u114 114) u124 124)⟩,⟨⟨(R u71 Z367 71),Z4007,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1080,(R u101 Z1932 101),Z2869⟩,⟨⟨(R (R Z572 u44 44) u140 140),Z4101,(R (R Z572 u44 44) u140 140),(R (R Z572 u44 44) u140 140)⟩,Z1206,Z2267,Z3317⟩,⟨Z765,(R Z1472 u157 157),Z2480,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3746,(R u65 Z22 65),(R u65 Z22 65)⟩,Z797,Z1557,(R (R (R u50 Z2565 50) u58 58) u178 178)⟩,⟨⟨Z285,Z3955,Z285,Z285⟩,Z967,Z1818,(R u50 Z2760 50)⟩,⟨⟨Z453,(R Z4047 u124 124),Z453,Z453⟩,Z1121,Z2031,Z2911⟩,⟨⟨Z632,Z4125,Z632,Z632⟩,Z1233,(R u46 Z2342 46),Z3388⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3898,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u1 Z825 1),Z1579,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u7 Z315 7),Z3973,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1000,Z1867,Z2806⟩,⟨⟨Z499,Z4066,Z499,Z499⟩,(R u7 Z1148 7),(R u57 Z2074 57),(R u57 Z3124 57)⟩,⟨⟨Z689,Z4148,Z689,Z689⟩,(R (R Z1363 u59 59) u155 155),Z2395,Z3488⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3916,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z885 u26 26),(R (R (R Z1654 u92 92) u94 94) u95 95),(R u50 Z2660 50)⟩,⟨⟨(R u7 Z339 7),Z3992,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1051,(R u101 Z1898 101),Z2836⟩,⟨⟨Z538,(R Z4085 u106 106),Z538,Z538⟩,Z1193,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3259 u95 95) u123 123) u125 125)⟩,⟨(R u7 Z723 7),Z1411,Z2432,Z3555⟩⟩,⟨⟨⟨Z180,Z3937,Z180,Z180⟩,Z935,(R u50 Z1729 50),Z2700⟩,⟨⟨Z386,Z4012,Z386,Z386⟩,Z1089,(R u101 Z1938 101),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z579,(R Z4105 u106 106),Z579,Z579⟩,Z1213,(R (R Z2275 u106 106) u124 124),Z3321⟩,⟨Z772,(R (R (R Z1497 u94 94) u95 95) u125 125),(R Z2484 u110 110),Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,Z801,Z1562,Z2600⟩,⟨⟨Z290,Z3960,Z290,Z290⟩,Z973,Z1831,(R u50 Z2766 50)⟩,⟨⟨Z467,Z4052,Z467,Z467⟩,(R Z1126 u94 94),Z2048,(R u57 Z2926 57)⟩,⟨⟨Z644,Z4131,Z644,Z644⟩,(R u57 Z1251 57),(R u46 Z2347 46),Z3424⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3902,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u65 Z840 65),Z1609,Z2647⟩,⟨⟨(R u71 Z320 71),Z3979,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1019,(R u37 Z1873 37),Z2811⟩,⟨⟨Z512,(R Z4070 u106 106),Z512,Z512⟩,(R u71 Z1165 71),(R u46 Z2122 46),(R u62 (R u46 Z3178 46) 62)⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4158,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,(R (R (R Z1388 u89 89) u92 92) u95 95),Z2406,Z3501⟩⟩,⟨⟨⟨Z153,(R Z3921 u106 106),Z153,Z153⟩,(R u90 Z901 90),(R (R Z1658 u92 92) u94 94),Z2664⟩,⟨⟨(R u7 Z343 7),Z3998,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1058,Z1905,Z2843⟩,⟨⟨Z546,Z4089,Z546,Z546⟩,Z1197,(R Z2218 u105 105),Z3298⟩,⟨(R u71 Z736 71),Z1447,(R u46 Z2439 46),Z3601⟩⟩,⟨⟨⟨Z184,Z3941,Z184,Z184⟩,Z944,(R (R Z1759 u106 106) u114 114),(R u37 Z2712 37)⟩,⟨⟨(R u1 Z398 1),Z4034,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1098 u150 150),(R u37 (R u7 Z1962 7) 37),Z2887⟩,⟨⟨(R Z595 u92 92),Z4110,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1220,(R u46 (R u37 Z2284 37) 46),Z3327⟩,⟨Z777,Z1503,(R u57 (R u50 Z2490 50) 57),Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3670,(R u1 Z10 1),(R u1 Z10 1)⟩,Z787,(R u62 Z1515 62),(R u57 Z2506 57)⟩,⟨⟨Z189,Z3947,Z189,Z189⟩,Z952,Z1787,(R u101 Z2736 101)⟩,⟨⟨(R u65 Z418 65),Z4039,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1103,(R u101 (R u71 Z1997 71) 101),Z2896⟩,⟨⟨Z611,Z4116,Z611,Z611⟩,Z1225,(R u46 Z2330 46),Z3359⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3825,(R u1 Z37 1),(R u1 Z37 1)⟩,Z808,Z1568,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R Z296 u69 69),Z3966,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z992 u148 148),(R (R Z1844 u44 44) u164 164),(R u62 Z2773 62)⟩,⟨⟨(R u90 Z480 90),Z4057,(R u90 Z480 90),(R u90 Z480 90)⟩,(R u7 Z1135 7),Z2054,(R u62 (R u57 Z3110 57) 62)⟩,⟨⟨(R u46 Z656 46),(R (R Z4137 u106 106) u124 124),(R u46 Z656 46),(R u46 Z656 46)⟩,(R (R (R u90 (R Z1335 u89 89) 90) u92 92) u94 94),Z2383,Z3445⟩⟩,⟨⟨⟨Z87,Z3909,Z87,Z87⟩,Z865,(R (R Z1628 u64 64) u160 160),Z2652⟩,⟨⟨(R u71 Z330 71),Z3985,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1025,(R u37 (R Z1888 u5 5) 37),Z2821⟩,⟨⟨Z522,(R Z4076 u124 124),Z522,Z522⟩,Z1182,Z2170,Z3231⟩,⟨⟨(R u7 Z710 7),(R Z4166 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R (R Z1393 u89 89) u95 95) u123 123),Z2415,Z3522⟩⟩,⟨⟨⟨Z159,Z3926,Z159,Z159⟩,Z917,(R u37 (R u1 Z1678 1) 37),Z2680⟩,⟨⟨(R u71 Z364 71),Z4004,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1073 u69 69),(R u46 (R u37 Z1910 37) 46),Z2859⟩,⟨⟨(R (R Z569 u44 44) u140 140),Z4096,(R (R Z569 u44 44) u140 140),(R (R Z569 u44 44) u140 140)⟩,Z1202,Z2254,(R (R Z3312 u124 124) u126 126)⟩,⟨Z758,(R Z1469 u157 157),Z2469,Z3610⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3692,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z794,Z1554,(R u50 Z2560 50)⟩,⟨⟨Z247,(R Z3951 u106 106),Z247,Z247⟩,Z961,Z1813,(R u50 Z2754 50)⟩,⟨⟨Z444,Z4043,Z444,Z444⟩,Z1109,Z2025,Z2908⟩,⟨⟨Z628,Z4122,Z628,Z628⟩,Z1229,(R u62 (R u46 Z2339 46) 62),Z3384⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3895,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u1 Z817 1),Z1574,Z2630⟩,⟨⟨(R u7 Z306 7),Z3970,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z996 u148 148),Z1864,(R (R Z2801 u114 114) u126 126)⟩,⟨⟨Z494,(R Z4062 u124 124),Z494,Z494⟩,(R u7 Z1143 7),Z2059,(R u57 Z3117 57)⟩,⟨⟨Z679,Z4143,Z679,Z679⟩,Z1353,Z2389,Z3470⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3913,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u50 Z877 50),(R (R Z1632 u64 64) u160 160),Z2657⟩,⟨⟨Z334,Z3989,Z334,Z334⟩,(R Z1047 u5 5),(R u101 Z1892 101),Z2832⟩,⟨⟨Z529,Z4082,Z529,Z529⟩,Z1187,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u7 Z719 7),Z1402,Z2424,Z3546⟩⟩,⟨⟨⟨Z164,Z3932,Z164,Z164⟩,Z924,(R u50 Z1724 50),(R (R Z2695 u114 114) u124 124)⟩,⟨⟨(R u71 Z368 71),(R Z4008 u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1081,(R u101 Z1934 101),Z2872⟩,⟨⟨Z573,Z4102,Z573,Z573⟩,Z1209,(R (R Z2270 u106 106) u124 124),Z3318⟩,⟨Z768,(R Z1473 u157 157),Z2481,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3752,(R u65 Z23 65),(R u65 Z23 65)⟩,Z798,Z1558,(R (R (R u50 Z2566 50) u58 58) u178 178)⟩,⟨⟨Z287,Z3956,Z287,Z287⟩,Z969,Z1819,(R u62 Z2762 62)⟩,⟨⟨Z455,Z4049,Z455,Z455⟩,(R Z1123 u94 94),Z2033,(R u57 Z2923 57)⟩,⟨⟨Z635,(R Z4126 u124 124),Z635,Z635⟩,Z1234,(R u62 (R u46 Z2343 46) 62),Z3390⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3899,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u1 Z827 1),Z1606,(R Z2643 u113 113)⟩,⟨⟨(R u7 Z316 7),Z3975,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1008,Z1868,Z2807⟩,⟨⟨Z500,Z4067,Z500,Z500⟩,(R u7 Z1149 7),(R u57 Z2076 57),(R u62 (R u46 Z3166 46) 62)⟩,⟨⟨(R Z699 u94 94),Z4149,(R Z699 u94 94),(R Z699 u94 94)⟩,(R (R Z1364 u59 59) u155 155),Z2398,Z3491⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3918,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z891,(R (R (R Z1655 u92 92) u94 94) u95 95),(R u50 Z2661 50)⟩,⟨⟨(R u7 Z340 7),Z3994,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1053,(R u101 Z1899 101),Z2837⟩,⟨⟨Z540,(R Z4086 u106 106),Z540,Z540⟩,Z1194,Z2203,(R (R (R Z3260 u95 95) u123 123) u125 125)⟩,⟨(R u7 Z725 7),Z1412,Z2433,Z3560⟩⟩,⟨⟨⟨Z181,Z3938,Z181,Z181⟩,Z938,(R u50 Z1732 50),(R u37 Z2703 37)⟩,⟨⟨Z387,Z4013,Z387,Z387⟩,Z1091,(R u101 Z1941 101),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z581,Z4106,Z581,Z581⟩,Z1215,Z2276,Z3322⟩,⟨Z774,(R (R (R Z1498 u89 89) u94 94) u125 125),(R Z2485 u110 110),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3757,(R u65 Z32 65),(R u65 Z32 65)⟩,Z802,Z1563,Z2606⟩,⟨⟨Z291,Z3961,Z291,Z291⟩,Z975,(R (R Z1839 u44 44) u164 164),(R u62 Z2767 62)⟩,⟨⟨(R u90 Z469 90),Z4053,(R u90 Z469 90),(R u90 Z469 90)⟩,(R Z1127 u94 94),Z2049,(R u57 Z2927 57)⟩,⟨⟨(R Z647 u69 69),(R Z4132 u106 106),(R Z647 u69 69),(R Z647 u69 69)⟩,(R u57 Z1253 57),(R u62 (R u46 Z2348 46) 62),Z3425⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3905,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u65 Z843 65),Z1612,(R u50 Z2648 50)⟩,⟨⟨(R u71 Z321 71),Z3980,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1020 u92 92),(R u37 Z1879 37),Z2813⟩,⟨⟨Z514,Z4071,Z514,Z514⟩,(R u71 Z1167 71),(R u46 Z2124 46),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4159 u124 124),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,(R (R (R (R Z1389 u89 89) u92 92) u95 95) u123 123),Z2408,Z3505⟩⟩,⟨⟨⟨Z155,(R Z3922 u106 106),Z155,Z155⟩,Z902,Z1659,Z2665⟩,⟨⟨(R u7 Z344 7),Z4000,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1060,(R u37 Z1906 37),Z2850⟩,⟨⟨Z547,Z4090,Z547,Z547⟩,Z1198,(R (R Z2219 u105 105) u123 123),Z3299⟩,⟨(R u71 Z742 71),Z1448,(R u46 Z2450 46),Z3602⟩⟩,⟨⟨⟨Z185,Z3943,Z185,Z185⟩,Z945,(R (R Z1762 u106 106) u114 114),(R u37 Z2714 37)⟩,⟨⟨(R u1 Z401 1),Z4035,(R u1 Z401 1),(R u1 Z401 1)⟩,(R Z1099 u150 150),(R u37 (R u7 Z1971 7) 37),Z2890⟩,⟨⟨(R Z596 u92 92),(R Z4111 u124 124),(R Z596 u92 92),(R Z596 u92 92)⟩,Z1221,(R u46 (R u37 Z2285 37) 46),Z3328⟩,⟨Z778,(R u62 Z1504 62),(R u57 (R u50 Z2493 50) 57),Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3689,(R u1 Z15 1),(R u1 Z15 1)⟩,Z788,(R u62 Z1516 62),(R u50 Z2547 50)⟩,⟨⟨Z190,Z3948,Z190,Z190⟩,Z954,Z1788,(R u101 Z2742 101)⟩,⟨⟨(R u65 Z424 65),Z4040,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1105,(R u101 (R u71 Z1999 71) 101),Z2904⟩,⟨⟨(R Z621 u5 5),Z4117,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1226,(R u62 (R u46 Z2332 46) 62),Z3372⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,(R u1 Z38 1),(R u1 Z38 1)⟩,Z809,Z1569,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u7 Z303 7),Z3967,(R u7 Z303 7),(R u7 Z303 7)⟩,(R Z993 u148 148),Z1852,Z2783⟩,⟨⟨(R u90 Z483 90),Z4058,(R u90 Z483 90),(R u90 Z483 90)⟩,(R u7 Z1137 7),Z2055,(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨(R u46 Z668 46),(R Z4139 u106 106),(R u46 Z668 46),(R u46 Z668 46)⟩,Z1341,Z2385,Z3446⟩⟩,⟨⟨⟨Z88,Z3910,Z88,Z88⟩,(R u50 Z868 50),(R (R Z1629 u64 64) u160 160),Z2653⟩,⟨⟨(R u71 Z331 71),Z3986,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1030,(R u101 Z1889 101),Z2824⟩,⟨⟨Z523,Z4078,Z523,Z523⟩,Z1183,Z2183,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u7 Z713 7),Z1399,Z2418,Z3524⟩⟩,⟨⟨⟨Z160,Z3929,Z160,Z160⟩,Z919,(R u101 (R u65 Z1692 65) 101),Z2683⟩,⟨⟨(R u71 Z365 71),Z4005,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1075 u69 69),(R u46 (R u37 Z1913 37) 46),Z2862⟩,⟨⟨(R (R Z570 u44 44) u140 140),(R Z4097 u124 124),(R (R Z570 u44 44) u140 140),(R (R Z570 u44 44) u140 140)⟩,Z1203,Z2256,(R (R Z3313 u124 124) u126 126)⟩,⟨Z761,(R Z1470 u157 157),Z2470,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3696,(R u65 Z19 65),(R u65 Z19 65)⟩,Z795,Z1555,(R (R (R u50 Z2562 50) u58 58) u178 178)⟩,⟨⟨(R Z269 u5 5),Z3952,(R Z269 u5 5),(R Z269 u5 5)⟩,Z964,Z1814,(R u62 Z2755 62)⟩,⟨⟨Z447,Z4045,Z447,Z447⟩,Z1112,Z2028,Z2909⟩,⟨⟨Z629,Z4123,Z629,Z629⟩,Z1230,(R u46 Z2340 46),Z3385⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3896,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u1 Z819 1),Z1577,Z2639⟩,⟨⟨(R u7 Z311 7),(R Z3971 u106 106),(R u7 Z311 7),(R u7 Z311 7)⟩,Z997,Z1865,(R (R Z2804 u114 114) u126 126)⟩,⟨⟨Z496,Z4064,Z496,Z496⟩,(R u7 Z1145 7),(R u57 Z2067 57),(R u57 Z3118 57)⟩,⟨⟨Z680,(R Z4144 u124 124),Z680,Z680⟩,Z1355,Z2392,Z3472⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3914,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u50 Z880 50),Z1652,(R u50 Z2658 50)⟩,⟨⟨(R u7 Z336 7),(R Z3990 u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1049 u5 5),(R u101 Z1895 101),Z2833⟩,⟨⟨Z531,Z4083,Z531,Z531⟩,Z1189,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3245⟩,⟨(R u7 Z720 7),Z1403,Z2427,Z3550⟩⟩,⟨⟨⟨Z178,(R Z3933 u124 124),Z178,Z178⟩,Z926,(R u50 Z1726 50),(R (R Z2697 u114 114) u124 124)⟩,⟨⟨(R u71 Z369 71),Z4009,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1083,(R u101 Z1935 101),Z2875⟩,⟨⟨Z574,Z4103,Z574,Z574⟩,Z1210,(R (R Z2272 u106 106) u124 124),Z3319⟩,⟨Z769,(R (R (R (R Z1495 u89 89) u94 94) u95 95) u125 125),(R Z2482 u110 110),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3753,(R u65 Z25 65),(R u65 Z25 65)⟩,Z799,Z1559,(R (R (R u50 Z2567 50) u58 58) u178 178)⟩,⟨⟨Z288,(R Z3957 u124 124),Z288,Z288⟩,Z970,Z1822,(R u62 (R u50 Z2764 50) 62)⟩,⟨⟨Z458,Z4050,Z458,Z458⟩,(R Z1124 u94 94),Z2034,(R u57 Z2924 57)⟩,⟨⟨Z637,(R Z4127 u124 124),Z637,Z637⟩,(R u57 Z1248 57),(R u62 (R u46 Z2345 46) 62),Z3415⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3900,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u1 Z830 1),Z1607,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3976,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1017 u92 92),Z1869,Z2808⟩,⟨⟨Z503,Z4068,Z503,Z503⟩,(R u71 Z1158 71),(R u57 Z2080 57),(R u62 Z3167 62)⟩,⟨⟨(R Z700 u110 110),(R Z4150 u124 124),(R Z700 u110 110),(R Z700 u110 110)⟩,(R (R Z1365 u59 59) u155 155),Z2401,Z3495⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3919,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u90 Z892 90),(R (R Z1656 u94 94) u95 95),(R u50 Z2662 50)⟩,⟨⟨(R u7 Z341 7),Z3995,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1054,(R u101 Z1901 101),Z2839⟩,⟨⟨Z541,Z4087,Z541,Z541⟩,Z1195,Z2214,(R (R Z3262 u95 95) u123 123)⟩,⟨(R Z728 u143 143),Z1413,Z2435,Z3598⟩⟩,⟨⟨⟨Z182,Z3939,Z182,Z182⟩,Z940,Z1734,(R u37 Z2706 37)⟩,⟨⟨(R u1 Z389 1),(R Z4014 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1094,(R Z1957 u110 110),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R Z593 u92 92),Z4107,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1217,(R u46 (R u37 Z2278 37) 46),Z3324⟩,⟨Z775,(R (R (R Z1499 u89 89) u95 95) u125 125),Z2486,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3820,(R u65 Z33 65),(R u65 Z33 65)⟩,Z803,Z1564,Z2610⟩,⟨⟨Z292,Z3963,Z292,Z292⟩,Z976,(R (R Z1840 u44 44) u164 164),(R u62 Z2768 62)⟩,⟨⟨(R u90 Z472 90),Z4054,(R u90 Z472 90),(R u90 Z472 90)⟩,(R Z1128 u94 94),Z2051,(R u57 Z2928 57)⟩,⟨⟨(R Z649 u69 69),(R Z4133 u106 106),(R Z649 u69 69),(R Z649 u69 69)⟩,(R u57 Z1254 57),(R u62 (R u46 Z2349 46) 62),Z3427⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3906,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u65 Z849 65),Z1614,(R u50 Z2649 50)⟩,⟨⟨(R u71 Z322 71),Z3982,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1021 u92 92),(R u37 Z1880 37),Z2815⟩,⟨⟨Z515,Z4072,Z515,Z515⟩,(R u71 Z1171 71),Z2126,Z3211⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4161,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,(R (R (R (R Z1390 u89 89) u92 92) u95 95) u123 123),Z2409,Z3506⟩⟩,⟨⟨⟨Z156,Z3923,Z156,Z156⟩,(R u90 Z904 90),(R u37 (R u1 Z1666 1) 37),Z2666⟩,⟨⟨(R u71 Z361 71),Z4001,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1064,(R u46 (R u37 Z1907 37) 46),Z2855⟩,⟨⟨Z548,Z4093,Z548,Z548⟩,Z1199,(R (R Z2220 u105 105) u123 123),Z3300⟩,⟨(R u71 Z746 71),Z1449,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3603⟩⟩,⟨⟨⟨Z186,Z3944,Z186,Z186⟩,Z947,(R (R Z1763 u106 106) u114 114),(R u37 Z2716 37)⟩,⟨⟨(R u1 Z402 1),Z4036,(R u1 Z402 1),(R u1 Z402 1)⟩,(R Z1100 u150 150),(R u37 (R u7 Z1973 7) 37),Z2893⟩,⟨⟨(R Z597 u92 92),Z4113,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1222,(R u37 Z2291 37),Z3351⟩,⟨Z780,(R u62 Z1509 62),(R u57 (R u50 Z2497 50) 57),Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3690,(R u1 Z16 1),(R u1 Z16 1)⟩,Z790,(R u62 Z1520 62),(R u50 Z2548 50)⟩,⟨⟨Z191,Z3949,Z191,Z191⟩,Z956,Z1791,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z4041 u106 106),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1106,(R u101 (R u71 Z2000 71) 101),Z2906⟩,⟨⟨(R Z623 u5 5),Z4118,(R Z623 u5 5),(R Z623 u5 5)⟩,Z1227,(R u62 (R u46 Z2335 46) 62),Z3380⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,Z811,Z1571,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u7 Z304 7),Z3968,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z994 u148 148),Z1859,Z2795⟩,⟨⟨(R Z488 u106 106),Z4060,(R Z488 u106 106),(R Z488 u106 106)⟩,(R u7 Z1139 7),Z2056,(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨(R u46 Z671 46),Z4140,(R u46 Z671 46),(R u46 Z671 46)⟩,Z1347,Z2386,Z3449⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3911,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u50 Z871 50),(R (R Z1630 u64 64) u160 160),Z2655⟩,⟨⟨(R u71 Z332 71),Z3987,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1044 u5 5),(R u101 Z1890 101),Z2829⟩,⟨⟨Z525,Z4079,Z525,Z525⟩,Z1184,Z2185,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u7 Z714 7),Z1400,Z2420,Z3525⟩⟩,⟨⟨⟨Z161,Z3930,Z161,Z161⟩,Z921,(R u101 (R u65 Z1698 65) 101),Z2692⟩,⟨⟨(R u71 Z366 71),Z4006,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1076,(R u46 (R u37 Z1914 37) 46),Z2863⟩,⟨⟨(R (R Z571 u44 44) u140 140),(R Z4098 u124 124),(R (R Z571 u44 44) u140 140),(R (R Z571 u44 44) u140 140)⟩,Z1205,Z2258,(R (R Z3316 u124 124) u126 126)⟩,⟨Z764,(R Z1471 u157 157),Z2471,Z3612⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3701,(R u65 Z21 65),(R u65 Z21 65)⟩,Z796,Z1556,(R (R (R u50 Z2563 50) u58 58) u178 178)⟩,⟨⟨Z284,Z3953,Z284,Z284⟩,Z966,Z1817,(R u62 (R u50 Z2758 50) 62)⟩,⟨⟨Z451,Z4046,Z451,Z451⟩,Z1114,Z2030,Z2910⟩,⟨⟨Z631,Z4124,Z631,Z631⟩,Z1231,(R u62 (R u46 Z2341 46) 62),Z3386⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3897,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u1 Z823 1),Z1578,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u7 Z314 7),Z3972,(R u7 Z314 7),(R u7 Z314 7)⟩,Z999,Z1866,(R (R Z2805 u114 114) u126 126)⟩,⟨⟨Z497,Z4065,Z497,Z497⟩,(R u7 Z1146 7),(R u57 Z2070 57),(R u57 Z3123 57)⟩,⟨⟨Z683,Z4146,Z683,Z683⟩,Z1358,Z2394,Z3475⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3915,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u50 Z883 50),(R (R (R Z1653 u92 92) u94 94) u95 95),(R u50 Z2659 50)⟩,⟨⟨(R u7 Z338 7),Z3991,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1050,(R u101 Z1896 101),Z2834⟩,⟨⟨Z535,Z4084,Z535,Z535⟩,Z1191,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u7 Z722 7),Z1404,Z2430,Z3551⟩⟩,⟨⟨⟨Z179,(R Z3934 u124 124),Z179,Z179⟩,Z932,(R u50 Z1728 50),(R (R Z2699 u114 114) u124 124)⟩,⟨⟨(R u71 Z370 71),Z4010,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1087,(R u101 Z1937 101),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z576,Z4104,Z576,Z576⟩,Z1212,(R (R Z2273 u106 106) u124 124),Z3320⟩,⟨Z770,(R (R (R (R Z1496 u89 89) u94 94) u95 95) u125 125),(R Z2483 u110 110),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3754,(R u65 Z26 65),(R u65 Z26 65)⟩,Z800,Z1560,Z2594⟩,⟨⟨Z289,Z3959,Z289,Z289⟩,Z971,Z1828,(R u50 Z2765 50)⟩,⟨⟨(R Z465 u26 26),Z4051,(R Z465 u26 26),(R Z465 u26 26)⟩,Z1125,Z2035,(R u57 Z2925 57)⟩,⟨⟨Z641,Z4130,Z641,Z641⟩,(R u57 Z1250 57),(R u62 (R u46 Z2346 46) 62),Z3420⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3901,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z833 u145 145),Z1608,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 Z319 71),(R Z3977 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1018 u92 92),Z1870,Z2810⟩,⟨⟨Z509,Z4069,Z509,Z509⟩,(R u71 Z1161 71),Z2086,(R u62 (R u46 Z3168 46) 62)⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4152,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,(R (R Z1366 u59 59) u155 155),Z2404,Z3500⟩⟩,⟨⟨⟨Z141,Z3920,Z141,Z141⟩,(R u90 Z895 90),(R (R Z1657 u92 92) u95 95),(R u50 Z2663 50)⟩,⟨⟨(R u7 Z342 7),(R Z3996 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1056,(R u101 (R Z1904 u69 69) 101),Z2841⟩,⟨⟨Z545,Z4088,Z545,Z545⟩,Z1196,(R (R Z2217 u105 105) u123 123),(R (R (R Z3263 u95 95) u123 123) u125 125)⟩,⟨(R u71 Z733 71),Z1414,(R u46 Z2437 46),Z3599⟩⟩,⟨⟨⟨Z183,Z3940,Z183,Z183⟩,Z943,Z1751,(R u37 Z2710 37)⟩,⟨⟨(R u1 Z392 1),Z4016,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1097 u150 150),Z1958,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z594,Z4109,Z594,Z594⟩,Z1219,(R u46 (R u37 Z2281 37) 46),Z3325⟩,⟨Z776,Z1502,(R Z2487 u110 110),Z3651⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3823,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z804,Z1565,Z2613⟩,⟨⟨Z293,Z3964,Z293,Z293⟩,Z982,(R (R Z1842 u44 44) u164 164),(R u62 (R u50 Z2770 50) 62)⟩,⟨⟨Z477,Z4055,Z477,Z477⟩,Z1129,Z2052,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R Z651 u69 69),(R Z4135 u106 106),(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1256 u26 26),(R u46 Z2351 46),Z3430⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3907,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z859 u89 89) u113 113),Z1620,(R u50 Z2650 50)⟩,⟨⟨(R u71 Z327 71),Z3983,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1022 u92 92),(R u37 Z1883 37),Z2817⟩,⟨⟨Z519,Z4074,Z519,Z519⟩,(R u71 Z1174 71),(R u46 Z2135 46),Z3226⟩,⟨⟨Z705,(R Z4162 u124 124),Z705,Z705⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2411,Z3519⟩⟩,⟨⟨⟨Z157,Z3924,Z157,Z157⟩,(R u90 Z907 90),(R u37 (R u1 Z1672 1) 37),Z2667⟩,⟨⟨(R u71 Z362 71),Z4002,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1067,(R u37 Z1908 37),Z2856⟩,⟨⟨Z551,Z4094,Z551,Z551⟩,Z1200,(R Z2221 u123 123),Z3310⟩,⟨(R u71 Z749 71),Z1450,Z2467,Z3604⟩⟩,⟨⟨⟨Z187,Z3945,Z187,Z187⟩,Z948,Z1765,(R Z2722 u181 181)⟩,⟨⟨(R Z410 u137 137),Z4037,(R Z410 u137 137),(R Z410 u137 137)⟩,(R Z1101 u150 150),(R u37 (R u7 Z1974 7) 37),Z2894⟩,⟨⟨(R Z598 u92 92),(R Z4114 u106 106),(R Z598 u92 92),(R Z598 u92 92)⟩,Z1223,(R u101 Z2317 101),Z3352⟩,⟨Z782,(R u62 Z1510 62),(R u57 Z2499 57),Z3666⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2288038 ok2288038)
