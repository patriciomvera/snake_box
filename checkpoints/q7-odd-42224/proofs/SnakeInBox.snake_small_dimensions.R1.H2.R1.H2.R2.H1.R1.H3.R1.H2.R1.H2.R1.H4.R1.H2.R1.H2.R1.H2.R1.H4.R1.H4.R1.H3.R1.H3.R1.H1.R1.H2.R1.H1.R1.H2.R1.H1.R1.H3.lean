import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2459388 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 12080144436) (lf 286725) (lf 286725)) (lf 8560081976655523119240) (lf 114912724066449) (lf 9445818464107210014896)) (node (node (lf 1695903) (lf 1695828) (lf 1695903) (lf 1695903)) (lf 132504104607917) (lf 68725718491165) (lf 140754468946140)) (node (lf 10671579283) (lf 68723839311925) (lf 468429893160960036) (lf 3195197)) (node (lf 11476967587) (lf 125907840311429) (lf 62129722712165) (lf 17046683655))) (node (node (node (lf 2483200005) (lf 109963377180726) (lf 2483200005) (lf 2483200005)) (lf 130304007577765) (lf 5839052823) (lf 2023603)) (node (node (lf 1204243) (lf 125358687682646) (lf 1204243) (lf 1204243)) (lf 1499315) (lf 69825498701911) (lf 9445881521099733975230)) (node (lf 121506572181645) (lf 12953575583) (lf 127008828350631) (lf 3293515)) (node (lf 95119098552483) (lf 936859236700815496) (lf 132507057823949) (lf 15301640216))) (node (node (node (lf 1122439) (lf 123158187999296) (lf 1122439) (lf 1122439)) (lf 7449600047) (lf 712777) (lf 7986798647)) (node (node (lf 46732801155093) (lf 138554572243056) (lf 46732801155093) (lf 46732801155093)) (lf 1499191) (lf 53332555735073) (lf 1157564758318907584)) (node (lf 14966595743) (lf 35738356260913) (lf 7584161893) (lf 3309935)) (node (lf 8412526037914533249156) (lf 6241787981) (lf 69826572574767) (lf 138548935098396))) (node (node (node (lf 900799099506311300) (lf 15435874371) (lf 900799099506311300) (lf 900799099506311300)) (lf 35737416572945) (lf 14967070931) (lf 16980599019)) (node (lf 84023517438318590189256710) (lf 101717107974313) (lf 7181475939) (lf 3260687)) (node (lf 53330676293657) (lf 581699) (lf 132506789388489) (lf 1597575)) (node (lf 127005875364007) (lf 663631) (lf 9372026984762097385646) (lf 131952670539816)))) (node (node (node (node (lf 1204357) (lf 13893009460) (lf 1204357) (lf 1204357)) (lf 163830319898658) (lf 132506252353737) (lf 9445818463007429755056)) (node (node (lf 3288473609) (lf 16107823216) (lf 3288473609) (lf 3288473609)) (lf 132503030800529) (lf 139103053766813) (lf 69827243663455)) (node (lf 1286173) (lf 1423205656265465884) (lf 1062977070778040484) (lf 3326269)) (node (lf 15235113123) (lf 98530627489893313900199942) (lf 62129722662989) (lf 1409048))) (node (node (node (lf 11074084997) (lf 125356540198966) (lf 11074084997) (lf 11074084997)) (lf 1062946280693907620) (lf 1108007568553951430) (lf 1859795)) (node (node (lf 12013707411) (lf 125359358771296) (lf 12013707411) (lf 12013707411)) (lf 1466515) (lf 105784551419033653416149022) (lf 141304359002353)) (node (lf 990878240020267148) (lf 140200686117047) (lf 9076870068535266164902) (lf 3244369)) (node (lf 125905692565667) (lf 12175328519692063703106) (lf 132507057627309) (lf 17046683672))) (node (node (node (lf 1122313) (lf 138551351017536) (lf 1122313) (lf 1122313)) (lf 16040468655) (lf 696393) (lf 17114783927)) (node (lf 83418980732527781374738436) (lf 531458844581576726) (lf 141302345490641) (lf 3195139)) (node (lf 12819095703) (lf 35738154827808) (lf 7047258153) (lf 196615)) (node (lf 56628540153895) (lf 7315497029) (lf 110621361578709332567638062) (lf 100066832859176))) (node (node (node (lf 95118293082253) (lf 16912449603) (lf 95118293082253) (lf 95118293082253)) (lf 11215908654132681310224) (lf 16846119067) (lf 17114816731)) (node (lf 963857191810515078) (lf 101717040857256) (lf 15504023779) (lf 3227927)) (node (lf 123705863954589) (lf 1728707) (lf 1049465172316979368) (lf 688135)) (node (lf 8486322024707362447494) (lf 1712335) (lf 62129856913457) (lf 12886310976)))) (node (node (node (node (lf 1335431) (lf 125356405981236) (lf 1335431) (lf 1335431)) (lf 15772000427) (lf 14698602707) (lf 1007715)) (node (node (lf 5436219409) (lf 14362001492) (lf 5436219409) (lf 5436219409)) (lf 3557187619) (lf 139103053652125) (lf 572024230268092478)) (node (lf 3394345040695296950284) (lf 35738356211743) (lf 1062977070777794724) (lf 3211591)) (node (lf 55528088969251) (lf 8486430125394151096454) (lf 13429788191944845590604) (lf 548888))) (node (node (node (lf 11074183301) (lf 139650191573046) (lf 11074183301) (lf 11074183301)) (lf 1062946280693858444) (lf 1108007568553853078) (lf 2023543)) (node (node (lf 7748434236364146507923) (lf 139653010145376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 32988906012692) (lf 123710025162911) (lf 141304358904001)) (node (lf 4228128799) (lf 12819292319) (lf 7047274597) (lf 3244383)) (node (lf 125905692598437) (lf 1925325) (lf 139104127393965) (lf 13087506460))) (node (node (node (lf 40134926082057) (lf 1597519) (lf 40134926082057) (lf 40134926082057)) (lf 12819226791) (lf 794649) (lf 1144050110474928310)) (node (lf 98966516703378) (lf 135802505339063) (lf 1153045214564942032) (lf 3293443)) (node (lf 1318945) (lf 141300197695665) (lf 62129453998121) (lf 11275395112)) (node (lf 88859811120685952352403462) (lf 15906513101) (lf 140203907735783) (lf 109962437656616))) (node (node (node (lf 918820095555379332) (lf 13422461000) (lf 918820095555379332) (lf 918820095555379332)) (lf 132503030849709) (lf 68725718605909) (lf 2072701)) (node (lf 2214797333) (lf 12819194011) (lf 15504007331) (lf 3178789)) (node (lf 123708011454621) (lf 55531042054213) (lf 4501501009324950700074) (lf 15033491552)) (node (lf 22542605918217) (lf 1712209) (lf 508967238281003056) (lf 15033794656)))) (node (node (node (node (lf 873787397950718084) (lf 139650057355316) (lf 873787397950718084) (lf 873787397950718084)) (lf 130304007577771) (lf 51132995510293) (lf 679987)) (node (node (lf 11879456905) (lf 16107044948) (lf 11879456905) (lf 11879456905)) (lf 12282405043) (lf 1135028616763637916) (lf 140204310388959)) (node (lf 86322065875085) (lf 69823216672815) (lf 4353900032388126785574) (lf 3162443)) (node (lf 55528088969221) (lf 128106595147973) (lf 139104127639781) (lf 1695768))) (node (node (node (lf 73735) (lf 12885549120) (lf 73735) (lf 73735)) (lf 4228259887) (lf 712789) (lf 974903)) (node (node (lf 46732801122323) (lf 139653278580836) (lf 46732801122323) (lf 46732801122323)) (lf 101167217918116) (lf 9371954918371161129118) (lf 141304224555201)) (node (lf 6375858207) (lf 140200551833775) (lf 62129454243881) (lf 3309933)) (node (lf 99517413499013) (lf 1925339) (lf 69826572574827) (lf 123155772080156))) (node (node (node (lf 110510650499205) (lf 15033172035) (lf 110510650499205) (lf 110510650499205)) (lf 1450033) (lf 14967087323) (lf 8389615707)) (node (lf 30238247673875) (lf 9076626847213796245654) (lf 1153045214564843680) (lf 3227913)) (node (lf 35736342732825) (lf 1153027620231053472) (lf 128108608659625) (lf 12214255623)) (node (lf 127005338443943) (lf 15906611405) (lf 140203773452463) (lf 117659019165736))) (node (node (node (lf 1302673) (lf 131954818023496) (lf 1302673) (lf 1302673)) (lf 106114751766697) (lf 68725987057693) (lf 68727664771132)) (node (lf 1270064574955216914) (lf 137451705614490) (lf 59930162520101) (lf 3309863)) (node (lf 2617548835) (lf 97926090784102505085681668) (lf 16040943787) (lf 16107044871)) (node (lf 468400752277356552) (lf 62128917192721) (lf 141303419363565) (lf 16912842876))))) (node (node (node (node (node (lf 286739) (lf 13087703092) (lf 286739) (lf 286739)) (lf 8560118005452542083208) (lf 132506252353741) (lf 8892402629997261095088)) (node (node (lf 927837191354318982) (lf 15033172047) (lf 927837191354318982) (lf 927837191354318982)) (lf 132503030833297) (lf 105180088500219139439820828) (lf 139105000063196)) (node (lf 14698143899) (lf 68723839311901) (lf 486445941139210276) (lf 3244349)) (node (lf 15235063971) (lf 918844288368394372) (lf 68727060930667) (lf 17046757502))) (node (node (node (lf 4630683653) (lf 12214501430) (lf 4630683653) (lf 4630683653)) (lf 130304007577741) (lf 52232641372183) (lf 2056419)) (node (node (lf 1543675923) (lf 126458199326806) (lf 1543675923) (lf 1543675923)) (lf 12282388643) (lf 69825498701855) (lf 9445881521099197104318)) (node (lf 720662262378037388) (lf 17114341567) (lf 9076870068535266394310) (lf 3342667)) (node (lf 99517145063587) (lf 1044949476249747592) (lf 132507057823917) (lf 15435874328))) (node (node (node (lf 1237127) (lf 125357211287616) (lf 1237127) (lf 1237127)) (lf 11879702699) (lf 712729) (lf 7986667575)) (node (node (lf 29139004465157) (lf 139654083887216) (lf 29139004465157) (lf 29139004465157)) (lf 30239992635415) (lf 123710025212113) (lf 1157563658807279808)) (node (lf 10671579287) (lf 35738289143856) (lf 62129454227529) (lf 3252619)) (node (lf 1368103) (lf 7315529805) (lf 69826438324327) (lf 139648446742556))) (node (node (node (lf 1155085) (lf 15436636262) (lf 1155085) (lf 1155085)) (lf 62126769446953) (lf 16846151899) (lf 16980599003)) (node (lf 118209782145171) (lf 106115288719529) (lf 6778806307) (lf 3293455)) (node (lf 53330676293649) (lf 811075) (lf 132506789388457) (lf 13422362631)) (node (lf 6715398561535624495238) (lf 647239) (lf 9372022478413690945710) (lf 138549740404776)))) (node (node (node (node (lf 1335429) (lf 12080283700) (lf 1335429) (lf 1335429)) (lf 163834346455083) (lf 123709085524113) (lf 1007735)) (node (node (lf 5435957257) (lf 16912449615) (lf 5435957257) (lf 5435957257)) (lf 132504104607889) (lf 139103322218701) (lf 572024230805094494)) (node (lf 51131384602653) (lf 1423205656064065564) (lf 8707908163813707907236) (lf 3350935)) (node (lf 8338730055520019054755) (lf 98531217821735768159698950) (lf 68727060930637) (lf 12080021528))) (node (node (node (lf 13221568645) (lf 126456051843126) (lf 13221568645) (lf 13221568645)) (lf 8707655931444491223180) (lf 999917328870719638) (lf 1859763)) (node (node (lf 14161191059) (lf 126458870415456) (lf 14161191059) (lf 14161191059)) (lf 1482805) (lf 123710025195735) (lf 141304359002337)) (node (lf 990879889489035404) (lf 140200686117039) (lf 9076870067985174806694) (lf 3342673)) (node (lf 125906229436579) (lf 1695949) (lf 139104127590605) (lf 11544002588))) (node (node (node (lf 22541129293829) (lf 139650862661696) (lf 22541129293829) (lf 22541129293829)) (lf 11745452199) (lf 5704851481) (lf 16577781975)) (node (lf 99516339626131) (lf 531454995955236886) (lf 123710025113761) (lf 3227907)) (node (lf 14966579351) (lf 106115691389089) (lf 57731139051561) (lf 1105944)) (node (lf 56628540203047) (lf 7315628109) (lf 110621361574202983892762670) (lf 105564391079976))) (node (node (node (lf 112711552868493) (lf 16913031292) (lf 112711552868493) (lf 112711552868493)) (lf 11216124826914795094032) (lf 9224371956933029675162) (lf 2089211)) (node (lf 13745439023113) (lf 105565532897448) (lf 15772459235) (lf 3277079)) (node (lf 123708011454623) (lf 1859779) (lf 1080992018976014504) (lf 1106004)) (node (lf 8486322024707295297670) (lf 1695943) (lf 62129856716849) (lf 1597612)))) (node (node (node (node (lf 1335443) (lf 126455917625396) (lf 1335443) (lf 1335443)) (lf 1053937981860438178) (lf 14430134419) (lf 1007667)) (node (node (lf 10805715085) (lf 15033172052) (lf 10805715085) (lf 10805715085)) (lf 3557187603) (lf 1135030266232520908) (lf 572022031244836926)) (node (lf 88521223397525) (lf 69823350956087) (lf 1892455) (lf 3227975)) (node (lf 55528894275619) (lf 1646665) (lf 132507057873125) (lf 1597464))) (node (node (node (lf 13221666949) (lf 12885450816) (lf 13221666949) (lf 13221666949)) (lf 1433647) (lf 9076798001593970114710) (lf 1040503)) (node (node (lf 1220629) (lf 126459138850916) (lf 1220629) (lf 1220629)) (lf 29140413874196) (lf 140202833862815) (lf 141304358772929)) (node (lf 6375612447) (lf 17114325175) (lf 57731273498697) (lf 3277151)) (node (lf 99517145063557) (lf 1794255) (lf 9298240007368016167116) (lf 13892812828))) (node (node (node (lf 79790579942186610048679940) (lf 688195) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 16040452263) (lf 598041) (lf 2056315)) (node (lf 98966046916740) (lf 7010591510958326464662) (lf 1013431976714698912) (lf 3326211)) (node (lf 35736342749213) (lf 869299194036617376) (lf 7047028777) (lf 1409159)) (node (lf 100616656707747) (lf 14832738501) (lf 132507192058031) (lf 11274936360))) (node (node (node (lf 253969) (lf 117661166649416) (lf 253969) (lf 253969)) (lf 106114751783081) (lf 51133398294557) (lf 68726792364093)) (node (lf 2214797321) (lf 16845889691) (lf 15772442787) (lf 3227941)) (node (lf 123708011454609) (lf 55530236715013) (lf 16040960235) (lf 15301640199)) (node (lf 468400752277372964) (lf 62128917192781) (lf 508967238012370992) (lf 15302230116)))) (node (node (node (node (lf 1089541) (lf 105565330604086) (lf 1089541) (lf 1089541)) (lf 95119232770189) (lf 414377900465750036) (lf 2056439)) (node (node (lf 11879587985) (lf 16912449620) (lf 11879587985) (lf 11879587985)) (lf 1482931) (lf 1135030266232406172) (lf 140203773386943)) (node (lf 121506572230805) (lf 69823216672799) (lf 4353927054535982366758) (lf 3195211)) (node (lf 55528894275589) (lf 128107132035271) (lf 130307900350637) (lf 688152))) (node (node (node (lf 188423) (lf 13893107776) (lf 188423) (lf 188423)) (lf 7449485359) (lf 5839167513) (lf 8523800679)) (node (node (lf 29139004497941) (lf 131956831289446) (lf 29139004497941) (lf 29139004497941)) (lf 101167217918100) (lf 9371950412022486253726) (lf 141303419248833)) (node (lf 10805829787) (lf 140200551833759) (lf 7047274569) (lf 3211631)) (node (lf 125906229502117) (lf 1053962173398220994) (lf 62129856929839) (lf 125354795368476))) (node (node (node (lf 110512261111941) (lf 15033983072) (lf 110512261111941) (lf 110512261111941)) (lf 35737416622121) (lf 14832853203) (lf 8523833451)) (node (lf 30238650343447) (lf 9076653869361651826838) (lf 1153045214430625952) (lf 3162383)) (node (lf 35736342732817) (lf 9445602264933327044768) (lf 132506789404873) (lf 12214919222)) (node (lf 127005875314855) (lf 14832738445) (lf 9372026984762366017742) (lf 123156577386536))) (node (node (node (lf 1433745) (lf 138551887888456) (lf 1433745) (lf 1433745)) (lf 97318390276241) (lf 68725718556749) (lf 68726725247036)) (node (lf 10671595675) (lf 137451705548954) (lf 59930430971941) (lf 3326247)) (node (lf 2885984291) (lf 125907840344261) (lf 15772442795) (lf 16107233392)) (node (lf 101716705222823) (lf 101553310987325458780586000) (lf 132507192107217) (lf 17047060606))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 109963242962996) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560118009301034123400) (lf 123709085556881) (lf 9445818464107209818288)) (node (node (lf 1187857) (lf 15301640271) (lf 1187857) (lf 1187857)) (lf 106114751733905) (lf 139103322218715) (lf 140754468831452)) (node (lf 14698111123) (lf 68723570810909) (lf 130307766132933) (lf 3277117)) (node (lf 11476983971) (lf 1026930679425286276) (lf 68726792478821) (lf 10469212184))) (node (node (node (lf 4630814725) (lf 117659958689846) (lf 4630814725) (lf 4630814725)) (lf 130303739076749) (lf 122609976631495) (lf 2056403)) (node (node (lf 10134659219) (lf 138552827412566) (lf 10134659219) (lf 10134659219)) (lf 12282388627) (lf 69825364451415) (lf 9445881518900173848766)) (node (lf 990879889489084564) (lf 106115691372719) (lf 9076870068535266394278) (lf 3178833)) (node (lf 125905424130211) (lf 1044949476249731208) (lf 139104396091597) (lf 16107044888))) (node (node (node (lf 1368199) (lf 126456722931776) (lf 1368199) (lf 1368199)) (lf 11879702695) (lf 794709) (lf 17114783975)) (node (node (lf 46732801187861) (lf 139654889193596) (lf 46732801187861) (lf 46732801187861)) (lf 279253416822489110) (lf 141302345490653) (lf 3162371)) (node (lf 12819095707) (lf 35738289143840) (lf 62129454227497) (lf 3187075)) (node (lf 30239321546787) (lf 5436448781) (lf 69826438291503) (lf 11544100904))) (node (node (node (lf 86321394720901) (lf 16107044931) (lf 86321394720901) (lf 86321394720901)) (lf 62125695639569) (lf 14967070875) (lf 2072827)) (node (lf 118209782210711) (lf 106115288703145) (lf 7181492323) (lf 3326223)) (node (lf 87046200935750735069642768) (lf 1614019) (lf 128108474212521) (lf 13422878792)) (node (lf 8486285992611741450374) (lf 778319) (lf 1974385) (lf 139649252048936)))) (node (node (node (node (lf 1597573) (lf 117659824472116) (lf 1597573) (lf 1597573)) (lf 11745468587) (lf 132505178546321) (lf 974947)) (node (node (lf 3288604689) (lf 16913129596) (lf 3288604689) (lf 3288604689)) (lf 8855301943827497287824) (lf 123709890863261) (lf 572024230805094462)) (node (lf 51131384569877) (lf 1564735) (lf 1044961022799544484) (lf 3178821)) (node (lf 1351717) (lf 127008023060679) (lf 68726792429645) (lf 12214255640))) (node (node (node (lf 10000375941) (lf 131953610063926) (lf 10000375941) (lf 10000375941)) (lf 1062946280693907596) (lf 1108007568553951382) (lf 1728691)) (node (node (lf 10403111059) (lf 131956428636256) (lf 10403111059) (lf 10403111059)) (lf 33538661720085) (lf 140202833862875) (lf 141304359002305)) (node (lf 1302559) (lf 140200686117023) (lf 1908841) (lf 3277149)) (node (lf 99517413531813) (lf 1679555) (lf 139104127590573) (lf 100066027552796))) (node (node (node (lf 22541666164741) (lf 13422362691) (lf 22541666164741) (lf 22541666164741)) (lf 12819226795) (lf 696345) (lf 16577781943)) (node (lf 99516339626117) (lf 531458844581478422) (lf 141302345490593) (lf 3252619)) (node (lf 14966841503) (lf 141300197744825) (lf 7584161865) (lf 10470088732)) (node (lf 88858040197222780681601030) (lf 14027432133) (lf 132507192090855) (lf 11274838056))) (node (node (node (lf 95118293049477) (lf 17046683715) (lf 95118293049477) (lf 95118293049477)) (lf 97318524526761) (lf 1810525) (lf 2056427)) (node (lf 18143619768329) (lf 105565532881064) (lf 15369789603) (lf 3277083)) (node (lf 106113677893777) (lf 1613893) (lf 1925227) (lf 14362402902)) (node (lf 1384489) (lf 1827023) (lf 62129722499121) (lf 1409108)))) (node (node (node (node (lf 1597587) (lf 131953475846196) (lf 1597587) (lf 1597587)) (lf 97318390292645) (lf 14698569875) (lf 811091)) (node (node (lf 11879456909) (lf 15301640276) (lf 11879456909) (lf 11879456909)) (lf 3691405347) (lf 1008927827197264028) (lf 141304358887647)) (node (lf 88521223397517) (lf 69823350956079) (lf 4353927054535982596166) (lf 3293511)) (node (lf 29139809902597) (lf 44535120437257) (lf 139104396091627) (lf 13422362648))) (node (node (node (lf 13221798021) (lf 13087801408) (lf 13221798021) (lf 13221798021)) (lf 3288719403) (lf 6510272597) (lf 974951)) (node (node (lf 29138736029715) (lf 131956697071716) (lf 29138736029715) (lf 29138736029715)) (lf 32988905898004) (lf 140202699612375) (lf 141304224686305)) (node (lf 4228112407) (lf 17114325167) (lf 57731273498665) (lf 3318163)) (node (lf 125906229469349) (lf 1794243) (lf 1957999) (lf 10469670940))) (node (node (node (lf 79791760533807327459983364) (lf 1597524) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 16040583343) (lf 1794139) (lf 8523849851)) (node (lf 98966516703364) (lf 9076653869361651925158) (lf 1153045214564941984) (lf 3350935)) (node (lf 35736342749209) (lf 1153027620231119024) (lf 132506789404901) (lf 12080021511)) (node (lf 127004935774371) (lf 15906480325) (lf 140203907735727) (lf 13892911144))) (node (node (node (lf 9961593105864873607174) (lf 123158724870216) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132503030849705) (lf 68725718605853) (lf 68727664902236)) (node (lf 144128933447761928) (lf 104465551409306) (lf 8634112179769926238370) (lf 3211559)) (node (lf 1008894837821505680) (lf 55531042086981) (lf 15906726115) (lf 15301927012)) (node (lf 468396903785332744) (lf 62128917192777) (lf 508966138500743216) (lf 15436447846)))) (node (node (node (node (lf 1409359877) (lf 12214362166) (lf 1409359877) (lf 1409359877)) (lf 130303739125925) (lf 1761367) (lf 2023651)) (node (node (lf 14027202705) (lf 17046683732) (lf 14027202705) (lf 14027202705)) (lf 12148170915) (lf 1826911) (lf 9445881521099734106334)) (node (lf 121506572230797) (lf 12953575607) (lf 128108608643271) (lf 3244363)) (node (lf 10773132748219717271556) (lf 128106595147913) (lf 139104127639725) (lf 14362001432))) (node (node (node (lf 319495) (lf 12885590080) (lf 319495) (lf 319495)) (lf 4228243495) (lf 794711) (lf 8523800663)) (node (node (lf 46731190542357) (lf 138553901154406) (lf 46731190542357) (lf 46731190542357)) (lf 99517749035156) (lf 1843297) (lf 1157564759124345024)) (node (lf 10805829783) (lf 9371810785588483047582) (lf 7047274537) (lf 3244399)) (node (lf 125905692565637) (lf 1679437) (lf 69826572574823) (lf 126454307012636))) (node (node (node (lf 110512261177481) (lf 15301640259) (lf 110512261177481) (lf 110512261177481)) (lf 62125695688745) (lf 16846135515) (lf 8523833435)) (node (lf 47832447000599) (lf 9076653868811560468630) (lf 1859683) (lf 3211535)) (node (lf 53330676293661) (lf 1153027619828400288) (lf 132506789404841) (lf 12885426183)) (node (lf 127005338427555) (lf 15906480269) (lf 8855513644349823500462) (lf 125355600674856))) (node (node (node (lf 1302663) (lf 139651399532616) (lf 1302663) (lf 1302663)) (lf 132503030833321) (lf 51132995575837) (lf 1153060609606910172)) (node (lf 10537361555) (lf 137450900242586) (lf 486445941139456068) (lf 3260715)) (node (lf 3615787041520735256611) (lf 112713432342661) (lf 9224444023324234498218) (lf 16912449543)) (node (lf 128105521160329) (lf 123709085556937) (lf 132507192107185) (lf 100067638165556))))) (node (node (node (node (node (lf 1106053) (lf 12080242740) (lf 1106053) (lf 1106053)) (lf 8560118009301034107016) (lf 132505178579089) (lf 9445818464106941382832)) (node (node (lf 2214731785) (lf 16107044943) (lf 2214731785) (lf 2214731785)) (lf 132504104607913) (lf 123709890977949) (lf 2089087)) (node (lf 981871590655615122) (lf 1423172670715232284) (lf 1062977070778040516) (lf 3309885)) (node (lf 12013854883) (lf 1630279) (lf 68727060930661) (lf 11274616856))) (node (node (node (lf 10000343173) (lf 123157516910646) (lf 10000343173) (lf 10000343173)) (lf 792728653582860428) (lf 122609976533143) (lf 2056371)) (node (node (lf 10403094675) (lf 139652339056726) (lf 10403094675) (lf 10403094675)) (lf 1466531) (lf 69825364418591) (lf 9408965512754617893054)) (node (lf 990879889489084556) (lf 106115691372703) (lf 9076843046387410583718) (lf 3211601)) (node (lf 99517413499043) (lf 745539) (lf 139104396091565) (lf 16912449560))) (node (node (node (lf 1630343) (lf 131954281152576) (lf 1630343) (lf 1630343)) (lf 12819243183) (lf 6510256153) (lf 17114783959)) (node (lf 46732801122309) (lf 531458844581576742) (lf 123710025212065) (lf 3187075)) (node (lf 14966579355) (lf 35738289045536) (lf 7047258185) (lf 3219847)) (node (lf 30239724216359) (lf 6241755205) (lf 110620845065368920025317422) (lf 98967321215016))) (node (node (node (lf 95117487743109) (lf 16107724912) (lf 95117487743109) (lf 95117487743109)) (lf 62126769446929) (lf 14698569883) (lf 17114816747)) (node (lf 819742003734659206) (lf 105565532897460) (lf 6913024035) (lf 3178773)) (node (lf 106113677910173) (lf 1630403) (lf 132506789159081) (lf 1695879)) (node (lf 8486322021408760414342) (lf 909391) (lf 62129856946225) (lf 12215222326)))) (node (node (node (node (lf 1204359) (lf 123157382692916) (lf 1204359) (lf 1204359)) (lf 11611234467) (lf 132506252353681) (lf 974899)) (node (node (lf 5436088337) (lf 17047347326) (lf 5436088337) (lf 5436088337)) (lf 3691421747) (lf 139103322218653) (lf 572024230804963390)) (node (lf 2213753419977885646860) (lf 35738356211759) (lf 1062975421309026468) (lf 3227973)) (node (lf 29139809902627) (lf 7896134315035445444742) (lf 13429734148749317144652) (lf 12885426200))) (node (node (node (lf 13221601413) (lf 138550679928886) (lf 13221601413) (lf 13221601413)) (lf 1062944631225090188) (lf 1108003719927611542) (lf 1126035161941164210)) (node (node (lf 14161240211) (lf 138553498501216) (lf 14161240211) (lf 14161240211)) (lf 32988906012708) (lf 140202833862871) (lf 141304358904033)) (node (lf 2214846487) (lf 12819292335) (lf 62129454243941) (lf 3211615)) (node (lf 95119098552453) (lf 1794253) (lf 130307497500845) (lf 105563585773596))) (node (node (node (lf 22541666230281) (lf 13423370312) (lf 22541666230281) (lf 22541666230281)) (lf 16040452267) (lf 6510157849) (lf 16577650871)) (node (lf 85771907383428) (lf 105015777091751) (lf 141302345474257) (lf 3285391)) (node (lf 8191210140627843104918) (lf 106115288670369) (lf 7584161833) (lf 11274616839)) (node (lf 88859811084653856798556166) (lf 14832771277) (lf 140203907735787) (lf 13087604776))) (node (node (node (lf 112711552966797) (lf 17047249022) (lf 112711552966797) (lf 112711552966797)) (lf 106114751783085) (lf 68725987057755) (lf 2056411)) (node (lf 2214797335) (lf 12819259563) (lf 15772475619) (lf 3178785)) (node (lf 123705863938193) (lf 55530505183301) (lf 7449976939) (lf 15033171975)) (node (lf 26940786663461) (lf 1958095) (lf 508967238281003088) (lf 14362706006)))) (node (node (node (node (lf 1597603) (lf 138550545711156) (lf 1597603) (lf 1597603)) (lf 97318390292621) (lf 981902380672499858) (lf 811059)) (node (node (lf 10805715081) (lf 15435874388) (lf 10805715081) (lf 10805715081)) (lf 3691405331) (lf 1135030266232520860) (lf 141304358756543)) (node (lf 121506840682651) (lf 69823350956063) (lf 4353927054535982596134) (lf 3342663)) (node (lf 55528894308389) (lf 3837283095438648967176) (lf 132507057873069) (lf 647192))) (node (node (node (lf 7231862348606289805445) (lf 109964048269376) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288719399) (lf 5839167561) (lf 974935)) (node (node (lf 29139004465171) (lf 138553766936676) (lf 29139004465171) (lf 29139004465171)) (lf 101716973625493) (lf 8265145767599913156766) (lf 141304224686273)) (node (lf 6375596055) (lf 17114325151) (lf 7584161895) (lf 3342687)) (node (lf 125905424130181) (lf 1925315) (lf 62129856929895) (lf 117658213859356))) (node (node (node (lf 92918464454789) (lf 14362894422) (lf 92918464454789) (lf 92918464454789)) (lf 8781505959783715651750) (lf 6376104027) (lf 8389615723)) (node (lf 1237015) (lf 9076653869361651925142) (lf 9445746397716005126304) (lf 3178761)) (node (lf 53330676293663) (lf 1153027620231119008) (lf 128108608659657) (lf 12080701492)) (node (lf 100617059377319) (lf 13758931085) (lf 140203773485287) (lf 11274977320))) (node (node (node (lf 1187975) (lf 125357748158536) (lf 1187975) (lf 1187975)) (lf 132504104607919) (lf 68725987057749) (lf 68727664902204)) (node (lf 1269787) (lf 137451705614506) (lf 1876069) (lf 3227943)) (node (lf 1335331) (lf 55531042021381) (lf 15906726059) (lf 15436144742)) (node (lf 468400752277372936) (lf 62127843385361) (lf 132507192107241) (lf 16107536496)))) (node (node (node (node (lf 2483101701) (lf 13087719478) (lf 2483101701) (lf 2483101701)) (lf 130303739125901) (lf 6376054855) (lf 2023635)) (node (node (lf 7674638256168252833928) (lf 123159664394326) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12148170899) (lf 69825498701915) (lf 9445881521099734106302)) (node (lf 121506840682645) (lf 12953575599) (lf 131407143526567) (lf 3260747)) (node (lf 10773348921001831055364) (lf 1044949476249747652) (lf 139104396091621) (lf 15033171992))) (node (node (node (lf 581639) (lf 117660629778496) (lf 581639) (lf 581639)) (lf 7449468967) (lf 6510272537) (lf 8523800631)) (node (node (lf 29138736029701) (lf 139653412798566) (lf 29138736029701) (lf 29138736029701)) (lf 101167217803412) (lf 53332689952801) (lf 1157564759124213952)) (node (lf 12819112095) (lf 1581121) (lf 57731273269289) (lf 3285391)) (node (lf 125906229436549) (lf 5436448837) (lf 62129856897071) (lf 131951865233436))) (node (node (node (lf 756683911430455428) (lf 15302418532) (lf 756683911430455428) (lf 756683911430455428)) (lf 62126769446959) (lf 14832853147) (lf 17114833147)) (node (lf 47832447049751) (lf 106115288719541) (lf 6913040483) (lf 3244303)) (node (lf 35736342700049) (lf 565315) (lf 128108608430249) (lf 12886007872)) (node (lf 127005875298467) (lf 8707854109071898083468) (lf 9372026984762365821102) (lf 126455112319016))) (node (node (node (lf 1433735) (lf 688207) (lf 1433735) (lf 1433735)) (lf 106114751766673) (lf 68725718556701) (lf 140754468946156)) (node (lf 14698127515) (lf 35738221977629) (lf 486445941139456036) (lf 3178801)) (node (lf 11208532131) (lf 125907571875973) (lf 1941613) (lf 16912539772)) (node (lf 8560118009301034123428) (lf 132505178579145) (lf 9445818464107210014928) (lf 105565196386356))))))
set_option maxRecDepth 524288 in
private def p2459388 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x290e06082b094830f3c1ec8604947f03044f34a3d832e22d251dc099006d28e62d18510946f041c17c41fd83fa28ca51ac2e906b928ce224844d0f2928c61828a2f818a279a252c4a7094a242a4ffc8f7042219b44ff822c945b112441b4a1989d2155428346ef80ea1b6c3a286ee93e7168c0d8851083fb27f451381fd0c3f11343c441fd83fa133e226878d051e1134468878483fb07f426783a1055609fc13781710106249c07d82fb0422085c47b8123002a003406941fd83fa133e226874a83fb05c415581fd05d20d741a986b3074211b44938069089a1ea43c9865511ee0844218ca29045907f633881fd074311343cc41fd890e05c4218892711960d4c267861f06ca0d9c4f981fd0741187e47b82110cda0bec17b811d128e06bc11344318816017450c43e987da0fa426c442b8856187c21843b38c960e3421843ab87560ecc24c473f8aae141a370c73f0dc128ae211851885f70bec31382f4945315fc33a49b18c6626c2513c445089a1e7a512c28f11d5288e22e845f05f1288631b86391049287e14782c6943b01a40914a1b8b5218124fcc9f313f1286604f83db00d2126250bc30d06b1285619183589427156c2e886069423065c4be4a0f818a2362506c28f11c5282e1c68428941313a42844a07860a0ac2502c1970565280e33683ba940303043c749ff80da04744a382fc91a30c14468450b836213a428549fd889a1e3a4fdc46d13e127e6303860907b215cc1dd49f783b6266c3d049ad8c6626b2192c327064a020a4fac639105527ce1b28367073d248e14289228d4b102c26c46a38d4a186c351449b87de0fa430344978ac2141a1d7c49b075e125a4c4c05b131127c632a867893c713a44f149ef8342083c11349ed841e062a4f5c18d034206bc46b8019016603f409249e980ba08124f3c9730561279632a868e8d8b1d1436280048e1f1d0c38746d98e861b624f1c6450ba2148a4f0c64509e218ba4efc27906a9277623c867893b70b9415f49d98602212a391c7230751275e22888b093ab065c2a281f893a70a3c16549d18f52113444e49cf9162111444e49cd85360af24e5c66d131d272606d80d90d99271e0cb88d68c87037432182c8938b0c8407d82f4938705b449346ff84fe09bc041426984d21bfc03a46dd8dba01d24e0c0750e4a1d1436d49bf8b6226924dec639058d26ee0ed82d4937305741a449b783760af24dac3d70a1d26ce2aa850885b3038c16c49b18c7220c238ec71d0751150e1b885430a0526be0e181f2935b18d445f49ab8c46159428449a9816604aa4d3c0c105651cb60e982d48e3f1cb4367c3a90d9e1c7a4d2c06f0461268e1bf850c9343184427f499f842208ba4cec1b70406142428683d500560e0a4cdc4e90c960e342ab852691d719044754999807600f416549978c9a193c44b84391145265627f86110ced264e29a81c903e5254e0a181068b4b169433f83d312a5264606082b4931f0a8418e82f8931b029c22f81069317161c33b4989836e080a373c1410136020a064c00501921b143a286e6930f06f40d48018930b16542ff498389561044214498182a20d124bfc313068509d613a80829267197c4994277851609dc04147198136092404146c78d8e1c641d4497d89be13fa4bdc2f908ca1a9a4bcc6550ced25462b985df04aa093c17b45a58d0a1a042ca85a512a1231e31f83130b7a14e446346938112021c1a346918d26182c34849778c1e184c347497591321ad444949738c2619e24b8c4b1010525be4b3808301f60cc417c4967841a259a4b0c20d12c125b632782d692d71ab448444ed89da14224b4c71b0751259e19782f692cb06b4479414f81f6053a469c33511a5258e25786470d41258607d808292bf083c17e495d8cca19ac4624927863e249a4adc13b128b0be417e813f12892566136808292af0ccc16b495587fa136a4a9c66112a3198c1dd494f863a0b5a4a6c3010f4d252e18083489293083c11447f986021fe24a3c2a9054e00624a2c24d0105250e27485069283235c3e4493f834e0af249ec1bb127716b42844939834e0ae249bc303069124d632f867c9267174434f4931871a192c217492f85ae24b630d82f8925706b415c49298652192434f49278642020a16dc62105b52496123813f0105248e13980829243068c15c491f86460be248ec29d0571246e2d3867e92330c0c33d4917871a149a48ac5ad0cfd215642a801892271dac44080828dfb1cfc37e4911850e181a487c62b0a1924360a38106921701d41d486dd0e8e1c6a484c65f0cfd241e332862e920b13a42ac85249207050c05680e6920316f42f848ff82b20d2247ec49d0d1523ee0e4851691f303f417e48f7891a121c1dd48f588fe19e2479c29b057121ce3ca844310e51b9632085170c2e0b2a36ac0750daa1b92478c18503d523be140835891db05ac0b9808291d7072416348e9831a0aba473c5a303761422472c641118d238e0cb82ae91c3012404f48df82c20d1246ec2e506a9236e20a862e8d9b001403a86c90e8e1b72365c0050d9a1b2a46cc28f0561235e14782b291ab00141d486cb0e861c72469c3370105234606282b084d701d413586ff8db61d1437f4569835a06ec2b448cf85e208b2466c16f02d2020a465c17106b123261db8018918f072428b8617058d16fe0e585bf0a2d) (q (ReplayFast.packedGroup 6 0x27e603482269393097c2c1890a933f19544f28345068619e409984570952023436a8736933b175c277857c92d3136c34b84d2925b083c47b8016923f0aa4525801491e3102c04f486f88a621f2435c66f020a12ac235486790e61104229879c90c70aa415383b490bf03fc337898e90b70a4414986ca90af18cc4d681df0e41215607d833105f5213e1508333106b19ac17b481f80ae027a401c66b123d1fae137827f0f251f3e310892c8f631f742c387e08f27249c04180fb05f51dfe33d867708ea120432b871c8ef70a9c17e4777851e0b223bac2a905f91dc608283b48edb22041078211001a1dae00a874c8ecf00bc03846f18d8a1b2c378871d0b1a067a0e0c22d044e165c2d18017001a0702040c07d010100663bd80188ecb1dc441a47618efe207a3afc74b0f251d5e3ad88028ea71d7c3f547518eae1f3a3a6c76b10a91d1e3b687b08e8b1ddc3a347438e9a1d1239ac7750e851c863c187348e2b1d44390470b8ea61c521f5c7650e150eee3b383ba86cf011c1b343e3808a23c21c7c3eb071d0e461f5839087170f8c1c5438987c60e221c5c36107150e261b0838887771d841dd4017802e0eea006c00d0775005600a83ba8033219c00c483590b6006240fc86b00311e4e3c980189007207c00c47eb906a00623e7c80300311ec642b80188e8f218c00c47458f6200623a1c85f00311cd643780188e431f3c00c47158fd60062385c84f00310ed61da801886cf0d9c00c436986d200621d6c3ad00310d961b2801886d70dac00c46d38e161b4a384c70b0e111bee38586fa87531cd41d440758e6a01d2002c73500091c4e39a87148def1d0c37b46f38e861bca374c7430dd11c063a187128dc71d1c4b443ab8e8e0eaa36fc7470e011b6e3a286da87531c841d440758dc601d236dc6db00e91b4636f8074800b1b4400246d38da6001224dc49b13f125ee01d89c892df00344ce4951854225ba24cc3e7093116961b285a487df0fbc4a8495b8cde25ea040c08112b524be150892e8b7f19042df450b8ab2142a4c6c59d133d259e298897c927f0a844b34719853a24fa0e8c03d03a1073601e81cc839f00f40e745c987ce17222e3c3e70b8d172e1f385ca89530f94254437986be0de202ac03900a9014e01c8052871700fc1c54389807e0e221fdc3e107f5038601d80e0876f0ccc1db46e787de1c621f6c3ed0dcd24e614e893887070d941c1405f8082017a030c04100c103a602180e881cf010c07348f1849623c20f4c04503d1079602281e48bbb0fbc2ee41e3808a078a0f5c04503d512e61f684b8882f0da420b438586ca0e122edc3ef0bb5177e1f785de8bc30fbc2f044f586d613d225dc3ed097512de1f684b6871f0d9c1c745e387de178a0f3c04503cd0e461b383908237046c4c649038086240a4f5c40b01050d6e19486b106b526662de894789be145a428c305099f11fc4f8423393fa08cc267831d06b2113451387850d660c1423f89f10f51133e11984ce8dc3192c1c685228d93127426945b38dc201d2119c3a104650ede324866b0d4d0bd61498291032a1b2a119c23313fa07f4155831d05ea11343c94233874208ca1d5c6c9000908ce51389fd03fa0aac1d5835906a61acc35d82e9136208cc40f894714be06bc0d0821b003203f417d4233851e07b415581fd13fa0eac338899913d60dac1b283ad002a0edc00688510f2621bc43380d3018229ac095812511ae01a407d818d010608cc10682290afe16cc5388a6f0a5a1432538c5b50b7a095c0ec886294df17c42f7809104d127ae15589eb128d0eae1d5892694db16f43464a6b86360b2409b89e494d315242a788b494cf17bc2fa85b904ca242a532c4770ce9298e2a087dc924b026c4924a6188ee19e2501c2ed05a9258630b84fe85eb0a84526894714be01bc10d83bb01fe0bd24a3c947140625821d5c0690756297e0958127006203f40694a5d89fe295630b82b2945f0c1423f8a2e940701bc501496192c204ac093822701fe03f42bb80d30776009c1e8809e928f08a44d28231041e084403680190776251c07e866f05f1293e1418271010528c610782f6940701b410f894705f60bdc07f8a0292c3049c4b0822691ef19b417b471b893a1a3a24cc3a90b8e1c6c3a3873a8757049c1a7c2f1044d07f630f81fd11ee28c452a8671075e09bc13f831d07560a841a7849906a2293c4b88a5a869f05ac1a78a4e94b710e4226879c92e3193c07282d6893319c41d783ab14aa09bc13f831d0542288c24c83cf0872113426c879d0e9625c252cc6270d410f6e1ec83db0459295652a865508da11343c28a57860a19e252ac31d0ce20eac1d7846d0542288c24c83d907b608b41068a5311da0d6435987a90f86030418289e694a7010c02287830c920b72528c62705a928c647b846d14621eba4c3c18d044d23de0fe8a2711ee261a527c08313ff0a84021804505a523de18e83a1089a1e4c52688f6930f07f4513883b106a23dc526883b144e27fc123883511ee07f42368a4f050601a4423875f106a0a84336821106660bf442580fd148e15fc2c3822f130e210a527c75f107607f4198808293ff289c41d883511ee07f44ff8a4d8542292e336821105ed29262e7869e93ff289c0fe846d13fe15fc52383331095291e32a867493ff1d7c41d883513fd29163c381970f41) (ReplayFast.packedGroup 6 0x137c29784fe96df161c52349998c7626625b6cb6d16de224c21fc43f11212dbe223843b113d2db63cd879f086a1e725b5c05d040d2da60a180e896cf12b433486a094af195423c8a56966b0a8c1b34af595ea1e7c44987db1152152e2a58b34813307fc04c820296cb031405d879a96c70c1417f884885b30a9416c41a589d206dc0d283670a4d1ece14d82f88e871ecc3a14b6186020b6e131834285a70b6c16945298c96157c1c68528936b1994337888c84a30934128818a87bb0f744da491d83562472506c415014e11aa30ac197052602d415942358cae161433b420b8c2a13f20bec541051e283446b83090172031c38187050d961bf42c081c509c605f40f9823504152d0e2c3867a93cf11e418280bb13cd2cde23a8b4294ab0c1415a82af016e030c309829112e61b2c33b847509022cda386c36d0166295428044418d8a1c341bc438b872e11041c549338d52191449948e38c2e238a5acc1930336216c5ac4b5f816e0ac25aec2af0c2e14025adc1930d952d6615880b707552bce2aa8af296ab05b45aa4b578b9a13bc3704b5582ce020a5a9c4e913362c0437040898112022c2fa4a59865219241ab835514b21b9a4f1c55513c52d4614782ae8c870a3c3214b4f838e07143664149895e10a421586250826039c0a486a0969b0a5436e4b4b8b0e17c25a4c1c9168f0c4c31f8a1e96830a3c5a08342968b18fc29381c3143d2d0e32c867888df19e433b83cb08de1c725a0c2c703de0aba59fc26102c60d2259ec0bb05692cee15a82af167302fc42d496192c20aba508c5871421296609e814114b12c7e58f84fc966f161438e4b3586e22c2a599c1970a052cc61318b2f8a8a065c0f94b2d831a0ad2595c315062e242a594c5831651272612f89c912162ca632b8676964f17042dc890a964b0ad417a82b09647009c0188202933314bc4cc4b2188da19e258fc6110ce9296652c82d6885f0a8c32681df05b9052e34186230a1102962178429029602940734b1d94da184428a4b198cb62c6258dc31504be0d1a58cc65d121529f606b842a81ab13bc31740d1832e29f2004c0d100120352585c0c116152c5e1898a6c8b4b167c33f85a50c46141a58ac2630aa12c4e274852696230eac38883888513092c1444b0f83360aca3b0cb0d0ec228c61538a30961b0aa407e82f8851306141094275851209d24a7c2a1129d2c2e0cb8a55032e14024f5c4d509b612cc4f54a1b8c261a32203c2a3054a0d9214ac295052e0eaa141c283080e286a584c6750cae19643914b07839207da582c3130c7e1a3a250c63d09421a2a581c28106b92c0612981e2947306ec51c4aff88e219e2487c1bb121e2a3257ec7ad019a1d5a57dc0e3082624c257cc0cb05792bde13188fe91070c34351476f91061dba57ac875071a227a579c4e911cd2bc617582be95df0334065874c95db08fc11d81f295d708ec24c4ae989c213f2573c281046508262708a930b720974104857084b7096c18a834295cb1c74380890b094e0e22571c64d09e2077c292458f8b1e0ea439c48598ef22194485476f8ede21644854ae184c2057c1a44adf88a621c256ec5b90d191c7e1a989710dfd120e38f848295b711ec2c586748f570b7c14c8ab3057206fc0dd81ab0e16032c3d540eb81d607d256cc72507f52b5e1f083e70bdd0646271819095ab13a42ab85088ee7221442e877312152b4e194896295a310443174acf8cca1a0254fc2df06ba2a7c1ab4acd858e29bc1644acb82be1b42564c04d033207e2563c1f902f207da562c1d103ed2b0e03783de9543160455085890dc52b062f885f5047e27064e083fa957f17c4538c5b50af922364468017001a00543b04799910229c43f6476b91021daa1fcc6630cc21e6400683f88cfb167c33e48898b4e16c44448017001a005400c4abd8c721ff255dc31b06321b7252ec19714b906460c884fe95730a6416f82b894e70a4414981950d962a4236fc6df06150fe63cc86610cc629ca1f9c5f507e60fe436e4ab783e6007c0fb4ab5819603343af45bb87561b2c36e85bb0e392ace14c82df05752ac615e82bf05320baa557caaf11861ad44584aaf8d561aa44564aad87c20f9c2f9436b86d20dac3174707800a1c1a545c64b0aae2a2a555c7fb11722aa62d68682954f1cbc2544aa584c2057c1a34aa3826204cc3474a8187ce0f9434543f38bea17c41f98a809543160428183750dc51f563ea800d002e005438a4a9f864e09da54ec6f703a12a6e2de863b0d152a661c6852a952f029c06945818b02138427f4a958be612fc3484a938b7216042f8449786f6125a39fc37b0e7d29ee33085990d051dae006876a907720ec53d4743801a1d0a548c315062e1b4253ec4df0a6a13fa395c6d30e5520264048a7c951f004c00580ce951b06ec15c4a8b871a13a44cd852304a6177c0f1857302fe1422544c0b9018e2352543c3710a012a162da85f095070fc426b4a818b721b8a536c63b14d929fe1f885f48947169c342449f893e128c485455180a215440fc4a79910229c653c8a7094fb005c00a800d0ea129ee00b8015001a1d4a53cc6810d0a198433185b1001929de314842894eb098c1a34a73802e00543af4743802e00543a14a718d021a1433086630b621dae00b876a94df071c0e2897a94d7143428483d50705297e32285d70a45))) (q (ReplayFast.packedGroup 6 0x226c3be8869102e22dc3f1854912822ccc30b88e306ee0acc18480b90e0d12fe3478263068e2cbc0fc85f5011e2a8c1ca83bf097e2b02418c81514d20c344618831109e211c5f2882c97d30c34343863317d21af43ff8a4704c60d1c23685f502a227941f884bf093a135c4074be98c6619544038801061a0cfc5238979060e2794346870508ae16e45da83c70d9d20c641a831d124e20c40b688bf17d2235a5f6c9c70cea2fa6059846d02552f9e5f38beb17d22d844084beb978a20525f4c587148e2f1440c4be79096210c5b7884697cb0c0431c8b4097c7205c45b89c7105d2f86180881a844b0044005895f00de089449649ed83aa27b25eec2590fd6293c3e587b1060225e43f2866b05ee2f6e1868342979306345ea4b7f8fd6293c3e587e106022dfa4acc01113de09ec4ac4941845a089c2bf818d09fd17264a087c68b7f0c342db87c70fc62f143e545b7861a2f243aa88011022205c3ff8813170218d426f8819068e0ccc3fe88eb11ca16fc0e482970b6e0b3409785c89793065c5e488b6947b1f8451e881497af20545e2884697932d8442149c3861a270c1998bc917971f743f08b710fbd2f265e48bcb17a32f4c4234bcb979611b409580b317ae2f445ecc81511ae20b25ebc81311ae20aa5e8cb6116e220425e4cbc90fc5270e5ea89c317832f0445a896711752f0653a881316c2211253acb8117b9270e46088b716e222f245fc6750c22195427f88b886e7270c0a8830d06e60ccc45f87c70fc61f2c53a87c8917f2f6c45f8815108e20b453ac30116a122fe5eb8bdb14ea2f421b9c151061a2f541b988cd065e2f245a48bd9106222e44258bc1117d0dce0a8830d06e52f7e180897886e72f545ed837311862f764258b6110312f6e4248a7511810dce5ea837317b32e045ebca7510890dce32a8887115a20543bc8865108e22d41b987a497ab1f743f187e116e61f7a5e9cbd110892d2646188151692211a5e8c7ff1312210a5e4c8491182098c5e44b4991762d244164bcf8fc21f945c087de977f06a45df822e97972f2c5e68bcf0fc6098c4604bcf860219ea5e6c81504c61f1a5e5cbc9178a20443fe87c71326204a5e4c7e3105e22dc4c988bc93f30a9c10782f705fa051411280110016257c52789f903812efe2cd8bbe978f203c4208bc586020d0a112c20f0022002c4af82a700de01a400b892711a613cc3bd866d028a254419e825104aa08942be49f9841e0044005895f054e06844f789f900de005c279877b04a205140414bc38b62167400b4bc184c6264a0e0c22d0b5207025dfc5af002d2eee408882911662d244214539848e2eea297c52f177e22cc29c88b4977f14d42a288ba8a5f1f743f0852f0fbd2ef610782a7002209441138bbb8fd60cf25dcc77b002d2ede18082b4976b161c28147418cfe0f6434045c987ce1b7403a83ab0e822adc13185c897670a6c15d4bb18186216a4afc0ff0cde218c4af4baf8e0a0c1a41ac32310692eb618f82fa9757123c5674ba9857e0ae414e8afc974f181c1e88600974b08cc4114ba381fe049a5d0c06d04612e7e34782410d1529263338a488ef719b43bd4b9d8f1a11344114b9b841a089a5ccc66f11ef03fc17c45778aee23da5cbc46d148d2e560cb86f0972722e4189882896770c0459d4b398c260aba1b9c301056a0abc59c83728ddf06540c786ca82cb1bbc0b24b8d92ee23aa4f6c2a709e206844f64b83851e19040e482ca96af17543004b4f8b52165c4464b278422165c2e6857c95cb15042f94ac1807a2b0256bc36115c9272613389c894cf2b5c5334ac1955a2b02572c3e515c916ee1f385ba93730bfc4dc404d807201321b7c35f06dd28461f38b2693d700f45a744a587ca12921f4c3e913d5127e1f2849e80830b8c02041d385c6074a4c4c539142111061af844090b3221c42c492d854e24b24b7c98912dd06962ac81a496a7155c5a94aff8cb22bfa396c6490e5926ce27489b295f30a7c57c473f89d21cfa24bc5a1092d21ae209886a90af215c4d8408180f2020216cc64f05b12d363278b8294bf156c5ab4a198b3e2862444c59d11112676333899c936b13bc52f47678cda26d21c8c3d70ecd011e0238390911f223c0068b8c95570c0455588c491e301a44784a87830a0792026c04f009a2d32299c4df0a662a1a5c8c21105f92e3e2ce867e971b223c00b80150e4128fe23b8301147d2e2e2ce8684970f076c3268b1296d70a145b54917863a0a8416a42738c9e0812020c55f0c9a076c1c680410a4e0a141398b868083076c2af8041122d26262b28988808318ac30e81db0abe0102589c55916252e262cc867e970f18ac101438f808e0e3a101c32512e2020a030c09900c2080a5c2c2a103ae0cbc16a4b2389221a12103c00b004e2c8c01982070a1a091427481ea9707104c071843288df03f40944373846a11ba1b7c36f06e623525bec7a70f160c043c74b778caa1a2a5b4c7bb019a2df24e5c66b06661a7a3c9c2a501d11cb60eb833905a90a8e151872c840b02b45b4404180820b54102805d0649074e150831d05ae0b540eb81d316ee09e414280830f26050c4e582128b8b18ec18a85c50d192e0632a8a6c92430a744904b7f8b0e25e25bec73501961eea5bdc30d0d1d2de633287b296ef2d541a94041808201141024b75863a0d525b9c58716e3) (q (ReplayFast.packedGroup 6 0x1b1c00b866d0ae62544571852b0e1a0e74478470d854e0044005895f041e08945df89ed03be13c40c581a703821c1c1ed8017045a15cc2b58ae28e0f002c10782a709e2077c0c581a7044a004c227c0d3025510c6112820f0022002c4af80130fd6089c0d3844f08620c7449680d307b604aa218c20f044a00440ab89ed0fd6089c0d3844f067e10c43eb82330f8d10c63838431054e083c11280110016257c5df81570fd6089c0d3844f031a08b42bf8835067e04243868801100e204440588190a8a22fc4bc847108f60c1c38285810d9d1c3600888d717491c1e21880110016257c10787eb13da089411381a7038206345ec4431854e083c11280110016257c5df815713da1fac11381a703821c1c22780b3025611b42184707906a184432a88c311721f942a289408d931f5c2a488948d8f0f6c249444f8022002c4af820f0fd627b41128227034e2efc15389c5106a055c0b88b5509720c7c51886250c36194c5b6841d089e203c57a8428889f08b42bf844f14ca1e6a227ca65089e282c43844dd89ba202a306c30116c20c3451886530ced17262a285870cda2afa29cc20f044a08b4008800b12be005c496899d0a7116462a28587134113762a18804897f0f6409343a98c2e183416342958cda19ac2ef417d8492177a0abc0110016257c0ab817d17862d3c460417d82ae05f4008800b12be083c1128bbf045e08b40d381a1052a1f8c4608a4f01f6215417d8be3124a02cc0914295841e0044112822d0fd608bc0d081a703060634005895f177e0a9c0bb866505ee27e41868925048e1f8444388150ef2219444c828d14d2027414a884f118618cc38680170ada15f42da868d0c26184432e82b309fe140406380b90792235214ac815105a235c06087a482fb0044005895f041e08945df88b7116a199444489f9034e08ba0abc0110016257c1078225177e0a9c14a866b106a213c17b830d066e234c4ac808502ae22dc3ee888510ba210c44a88291786098c31c822f031a069c4088777143e0d1c4f588d682af004414a82a7041e19ac17b88d3010a089419b8959061a213c41a800b12be04241d48bc3045e08b40c681a704b2249404e81570f8e1f5c2e480c10f0d055e0848157107a1d74419881b02fa1ffa0abc54102ae18d431c882b0ffa2674386801682af150455681f9007207cc1868343068e042425f830b0ffa1c140e385b302ae203c2478968897f1504556830d0e1a005c4ce8b9d03e6264c46b8777112e21844f543a98a820214107889b111621a442487e3105e098c31c834702a20d0c18483a9045e06340d381f31512205a1d4c8690efa083c15381770afe08841bb819703320c2c38186cb052e23ac16388bd038613c40c5437783e613fc0e184dd03150c2611682270afe06342fa81f907e2238214ac0110016257c1078225177e05dc184829513de08b4113857f178606340d3877d1116205c45b88c50fc61504319826303f207cc4a08b71166617d42f88611097e022c2e08313153a2a4214ac7070bca0044005895f041e08945df82a704b20a540c68183034e068411088390a9e0ddc40888b7110a217445c86650c660bdc1868925048e0a3404e83a9002e1244095868501661b0415986c912ed0ea62b6857d0b6a1a342f885f30cba0f0c1d487390b210dde18488390a9e0044005895f041e089412c8295034e08840d08183031a1c1c2f282a706ee2274405889b0c66199417b830d124a091c1a3828d013a1c3400b857d0b6a1a3454a861311260acc24789a886ef20e4008800b12be083c1128259052a069c11081a10306063438385e5054e05dc36388c512ba206417b8925048e0a340428a71002e15f42da878110da153c2f285f10be616241bb848f0d8219fa1bbcb8b02561b0405984bd0566185c149850106ee0dc41d5872707f529c624886828d8f0c2412c8295034e06840bf8707054e1b1c18683131462186c3328a03105d1b7e21c88a48d8f20e42a78259052a063418481a703f200e455681f30c6608840d081830e0e17940bb834706861a4c0a886c70b6a17042de86df10d2205c53881d11513235c3bb89eb818e02e409789ea94e31bd437c8aa100ea197455146df844a083c008800b12be0a9c0bb81090cca0bdc17e8247028a0a3429c809d058215f40e880170dea1c3436f46c7955a160431985f115ca1a3454a85890c221974280835f06e21b1c56c48398022002c4af820f044a2efc12c8295034e08840d08183031a1c1c2f282a702ee1f4c3e687c70e9e1f8c3ee87d70fca19942a0863305ee0c344928247051a160404e870d002e15f42da85f10d1a1624309865d15120aca14ac3090022002c4af820f044a2efc153822f0afe2f0c45b88c50c660a543f1895913da03ec45e82fb05fa16f418686530d190a56319854110d2222c3be85f50be217042de88bd09e2062c0e181df03ee2adc417808b06260b1c1668347052a04bc36e43098e0e1794008800b12be083c1128bbf054e212442588430cca0bdc17e830d028a25643e58bc3045a09644928247051a027411781a70a8218cc4198839109204243ff81970b021c3400b830909e629c2184c5f10d1a1624309865d055e1b3c38283088e1b12441ef870d02551c1e008800b12be083c1128bbf02ee042419f87eb13de08b411381a71786089c0c6822d0afe) (ReplayFast.packedGroup 6 0x10be16782cd0022002c4af8157041e08945df842f0ffe045c5e9442f859e0044005895f0afe0894107892d061a055c5df87eb08620c7421789268a572dcc415442f885e20444148a25116510be0b68b71128220ac409861117d90b3e16680110016257c00b85970afe0894107877b01f625645df88b5108e1fac21882270a5e22ec0c6897c859b0044005895f002e165c2bf8225041e1dec07d895909e624b45df82a7067e0b343f082cf14d210bc0d38227031609644d7442f8022002c4af820f044a2efc1868157054e205441881170d0e2f02167c0110016257c496820f044a06341138925054e005c279877b01f6256419f8597073a02740c58bbf059a28f40ab8899061a19c4217884f059e230c35e82bf0caa18cc08d8445115a1c6c26b442f854e083c11280110016257c00b84f30ef603ec4ac8597031a062c0e1892d044e09645df82cd116a1f84186882d0f4a152407642cd867e0044005895f002e165c2bf8225041e1dec07d8959125a13cc5df8157054e0b3412880e9022e1f243e381a7044e062c1ce8bbd013a24940e1842e89bb1f5c260c44d0f0d10be186842f0c26182c163442f8fae19d4236847712d21f6a128c7dd0fbe09441cac18d16e50946186820f054e062c12881e9109e2f3a1bbc37316c22e0440c43739166065c4094309867e29d45b08812859b0b34131833f0022002c4af80170b2e15fc112820f0ef603ec4ac84f3125a055c3388bbf06ee0c241b98925130d0dde2cb852f067e15fc107877b01f60c342798671054e069c113818b073a094404d809d010a07a442782cf0d7a0afc08d82630016004c42b83470bea17c426d856d139e1954523868f0b822a8c1e084c108ae1dba184c52f041e0a9c0bb89c3031a0e7404285b6859b0044005895f002e165c496830d09e6055c1078225054e109403c842f02fa234a162c157084a179421889ed09e2083c11282a7034e08bc1ce807902fa10ba076c347044203b40fb4221859a183c162417d810a161c131854502ee18e41a38151061217d42f8822103160ddc0e18199137a0ea416681f70c260a5c27e803b025e19d41af83bf072a05f4220442f80220a9c107866b05ee234c19b82fd044a045c07488230ffa069c113809b013a111441382bd023625a203cc157084a161c2a28117086227b42788671044a083c008800b12be0a9c0848079073a06340d3881917d224b41e8807b834e055c21882630022002c4af820f044a2efc5f3846d00f50e76113818b048a0a3203dc157084a161c1318117086219c40d3880b10321af432a834714ca054426d880e80f3002c008895f041e08940ab84250b0e098c08b80e9086227b427882a700f601e419e8a31125a186c3298295077a0f442178227031a05fc0d385250a5613741ce834702a2027a217c08509e2004c08482210316070c21787fd05d62ea2217c42f05e6202a217c42f0c7e15aa217c3a90b0e1514166856b085e0d7c27e456b85e62062217c03b04c61a341f385c1085e284436a8471161110be0978346884b045c074843113da0044005895f041e08945df82a710220e660d382f385d60ae20bec4710b75045e074843102ae0044005895f041e08945df817d05e606340cb88430602045c1868b930cd628c2179c20f0022002c4af8225177e055c074817d05e60e641cdc30116a220b441483010b0e164433b4399886203a441e881b1402235a179c43113da0aac0ab8225041e0044005895f13f207043368a4f002e03ec2d482fb045e24940c68123024e02cc5db824983fa20f20bec43113da03a4008800b12be083c1128bbf0556055c3e587c9060205f44fc81c10cd609644bf87e482fb0a3c18089ed041e0a9c3d88bdf0fca19ac17b830d11d2045e1138259068503a64f681570022002c4af820f044a2efc153885501d209245ee8249041e215400880e9149e0964005895f044a2efc15384f103be062c0c6884f0862055c08b88b5112a210c45c86550602153c4bc85830b162d841a4825b03f219e418b808708e21dca08bc249041e215400880e9149e0a9c27881df0316002c4af8225177e0634427843102ae045c44c884711860c0432a8a6911c60ad428084190cf1045e0ab80110016257c1078225054e13c40ef818b0c9a03a4110811710aa293c12c884f002617242c3801702fa2b8c2958399071a0e6c1ef841708da18bc32986748493083c42a801101d2293c005895f044a2efc15384f103be062c0d3818d0c9a213c21889ed02ae19c40848811102a1f1c40c85870a8a2fa45014117841e215400880e9149e0a9c27881df0316088412c800b12be08945df81a7031a1934427843113da055c33886bd0ad62b8c293824902fa1b9c1c7828d052a293404e862f061a109426c811717ae161c2e482f2822f225422288a881d30a9c10784f103be062c0d3864d109e10c44f680110016257c1128bbf045a0704074856b022e2b8a179c7dd0fae1f842a187d081d30044005895f041e0a9c27881df0316069c4f68225038208b4326884f086203a41c6852b022f0fbc14a8255140503a63638117054e083c27881df0316069c3268855044a0044005895f0026105c31780e905e6034c09440e9802603a42174117841e0044005895f07b6045c5dc46c7841e0894116864d03be13c40ab86710022002c4af870707b6)))) (q (q (ReplayFast.packedGroup 6 0x27b42788011041e089412382a700f219ac17b830d066e07a403d84dd02ee20b44238815034e089c0c58259038603b20bbc177084a03420bbc157054e0044005895f041e089412380d113da10c4074811700f219ac17b88d3066e01ec26e81e9061a191427880130b0e05dc3fe880b0ffe2f340be89e1045e105c0c6817f0be2150c2da8a99100905de153820f01a227b421880790cd60bdc26e830d058a164203dc011041e089412382a70cd60bdc19b81e901a227b4005895f177e05dc53180110016257c1078225177e03444f68247054e19ac17b833703d205dc08b807b061a0b142b6407981a2045c074843113da0044005895f041e08945df82a700f20e6403d417794d21f8203dc8110a921f1a03cc0d101d210c44f682a702ee0e642f280d1022e03a421889ed0022002c4af820f044a2efc0ab87fd10221f1c3ff88190b0e0c4c5e68079045e29fc03d417781a2045c074843113da13c4008800b12be083c1128bbf02ae091c1de82a702ee1ff43aa880110221f1c40a87ff103216a40f481c10626195431f822f01f609640c682fb124a279434681f9024e2bb4349846d091a19d45e38585093d05de0d38227045e062c12c85a9038620b43f088c3108e0c4c076c0ed0f490346008800b12be083c1128bbf02ae091c1de83b1054e05dc427885512b207a429785db01a2060c1868a310c46194c1288259059a069c117839d031615fc04281c3059e0c2445a88991176230c42384df062a18ec18b8a4708e2145c2e18858861307dc33a85f1007227442de8845112e218418b847114210b3e3f287df12021f82166c157041e05dc4278011044a091c42a81e90762176c0c1825101a20c34518861b0016257c5df8959054e0b3c16683d9045e05fc50142cf8022083c005895f044a2efc0ab8177109e21544ac824703d214bc128830904b203441868a310ca60b3c51e43098fca1f745bf87c6859f0634117857f0ad60dcc33b85f1060216f440c42cd8ce22f5412c800b0026034c166815102550b365e8894b102220545b9881284a300441078225048e05dc42a81e901a20c3451886530762213c2ed818312b2055c338800b12be2efc11383db031a05fc0d38bd504ae094409588cd041e08b42bf82cd107a299442042cd841e089c0d3822d0afe0b3433a82cf08ee183440542cf841e089c0d3822d0afe183440742cd913220543d28a3f11590946005801301a507a652785a904590346112820f02ee21544ac884f048e0ec40ab86710022002c4af8bbf0bb6060c06881a7044e08bc12c857f07b20f4435e82cd03d22264461865514ca22b426d8151068d07a60f4889d068e054426d8a2683d319545368897068e29940a884db1155034633881e917aa03442bf822d04b20944166c84510962e04423425186122faa0f4c18d147a089c0f483770ad503463388bd504a20c2445a88bb01a220520c1c31d030509464228a75108d05de12383b102ae0044005895f041e08945df82a702ee1fac41a89ef045a089c1ed857f0b5206340d385db0306249c0b6812b01660944416852b105109465e5825111ae2042128c9c7102a2dc44094183841e089400887eb044e069c0bf824707b6002c009825716aa113a0bbc24702ae0044005895f041e08945df8177059a0b3c49281830342256411780fb097d060e00882cd044a002c4af820f177e055c1238177059e096418687cb030616a411781a7178a1f1a0c1c7cb059e096418682a70fc209440c18bc505e61f1a167c20f13de08b411385a9030609443f042cd82ee091c0ab86710022002c4af820f044a2efc51882fb0cd603ec4ac87cb0f921f9418981e9045a089c2d48bc883d3293c5e74177841e0a9c00881ed02ee0b3c0f482cd14620bec311866b01f6062c52781a716910b3e0bb824702ae0044005895f041e08945df822d044e16a40c681a7108e0e6c40a42cd8022249412c8177048e002c4af820f044a2efc00982cd045e06340d380d30b6e048c07d8a4e859b096418681ed0b5214bc42388bb105a1e940e480ec82ef07b4153839902ed07a612281e882ef055c008800b12be083c1128bbf054e0b342b58373059e065c3fe817710320c4c5c041778022002c4af820f044a2efc16682a702ae15ac0f685e504c614bc33881770cd60bdc46980850b7d0b3e5dd8811117219ac17b830d16c10b36008800b12be083c1128bbf02ae0b34116857f17a6098c306842e859b0044005895f041e08945df815704b210bc166884313122112166c15700220894005895f041e2efc12c842f0bca0e6a123c1570022002c4af820f044a2efc00b892d09e61dec336830d01f60b34117822d0afa06340d382590fd6293c12382cf072a178442785b70a722f4a2dbc8bb105a264c45a453996c210be408881313261ff21cac2cd041e0044005895f002e1dec07d80e90a710b3e10780110016257c00b877b01f60894166822d149e08bc0d3895909e624b40ab8bbf0fc2094408b87c6859b089410780110016257c00b877b01f625640ab8bbf059a0b3c21787dd0f961fac2188227072a1f7a217c225041e004421781a7044e1fac166859193fa20f2217c225041e0044005895f002e1dec07d89590b2e0b34167856d177e15ac217456d8022002c4af820f044a2efc29785450862210a2b5c18d044e1fac42181970ffd) (q (ReplayFast.packedGroup 6 0x26c402286ab0c72206c17f8bab0f59030602281170c6618c406084770cd60e7419982a114a6127c25f81d3095e1a9c2eb85d90a86111c180870d0465111e25f849f05421d842b682f900da015c13d80ff013e1014446439d8c6e20fc180839c8183011408b86330ce2030433586ab0ef60e72060c671097a1e0c42582ff0f861c7c3fd895d13da15b40b7827b00d2049c07f80fd0e4206bc40f898d080a223a022c1170c621df431a86390182111c415832905c60a8c22580450d5a197c3b9444b801e001c3a24447818218e431b877d022e111c44f882703b60ca417182d3008601042258874888f18e4318811701820ddc2238822818318e431a877d022e18cc30784511156224c06082b1104e210433582ff06021ee445787f106660a8458689ed05f229345298765074b15b407f81af04f626fc00641d3907a0c0444d4045874a0b8c0e98045122d16662cc850e89ab18d431b88a286ef076c1bb4427884e0eda1cec6370c6a0e72231c33305420b72152c1db054a2c4a1cec6311442228c45281db0cbe0ccc15082f9040a0b72152c2a51669045e3198117073a1f9431b86390fb21f2419484630d660fa2231c39d0fae0e7422387da87d319ac4b1436d8cce0db21cec4630cd6045c2318323073a045c1f4846309aa030435286370d6618cc31889630d4228843db84b302e20a841ac8a530c1a1fba26ac7470652135451047478c6e1acc4b1889089ab1acc3d74463873a0fa408b833f0c6626c423186270e8e227406081fd0d4a1f0c0b8831d10de255426a47478c6618dc45389b10f060cfc307889d11a21f0c3fd817104660c741a886e68d4b183c503446387d20e74231811689ab18cc31b88a713621354255888f149a1fea2a5c99b0816078404144638c6626c43c1833f0c1e227446887c30ff605c4119827f0ad90e761f481170c620e7423186b30c6a18dc31c854b105e22f44528329095e258c3128a0b0edd152e31c86b30cbe1d1c257896306520cb4195882910461d6c2a585bb01061a9441047478c6e183c4508197134e2242231c11707d20e74319860f1172065c4d3889c873b118c33586b30c7218dc3a386b3073a1d743d7c32312c51d7635986370c6a18c451088a3065224a45b385d70c590e76245839c8e8f20bc56988a48c5b003400a80170e8d118e31988c50d72199448a87fa87d311341f443a5874a22f2217c5530a9221da1f4c45111250e9645589e70f790e8635885d112510e762d5893486db175c49441178c1e045c3e587d70182118c08b842f06da18dc3ec86390f921f8c32f83398d561dea08bc44d107a114c226887106da10bc08b8301089a18e431a860b0eba12bc19c88990d5e10241f443398c620e7444b84af071a0ecc21489830086208c44a862d0c4a104c0728557133626d40f081df0ed6244c1d2836a822f114c2268871089a18dc31a83390742045a3c0c2a112ad1dee199896287d32c8426843398672226c31a86310cbe1d7425783e88ebb18dc44843e98d3a225c2e8889886731aac35788c0822f226c44888970d56197c4b184af097a0e341d9811700860ce43da873907d110be1b6860f08a2224c42080c1085e22bc231c301056110be44980c10fb6118c21788a888c718e4413860f0c62290c32f82ff0f721fc4554807905420ccc2488a4d08c516960e18b3087d7005c1f543d18aa6153c43c436d8c66183c42587e50efa12f41b6889d0eba03041e88633135a1e0455788c30aaa16921b6c6331096183c44e80c106da0f4623b82b086db18cc31b88a7135a0e3425e89b10c6219943c088c307a21dec1b688b90a922c2a3c0c6330cca030430783a1085e0ac438f8aaa8efb18cc4eb477b94be1e0c50c84e9092e0dfc447840715a11dbe3f1876f10f51d763ae887c8ee7296449443e98a860fa23b7c8b70a96226a3aec7e51172152c44e444b8896224a39cc893091e1ed238fc8b1091e1f0a38dc6810b3a12243b5470d84f615b2068c263069101e6068807880830344020470781a2248a0abc0d102ad074e06881d28407034410146ff81a22d522d2c0d10b4909d606882748dcf034438f46cd81a22a7a006c0d10019005606880148d8f034448f460d81a21bfa2f0c0d10fd5005e0688016864b034419245db81a224922e4c0d111a516fe0688a4e84ef034413b45bb81a223b22dbc0d1128915b606889508ad70344493408381a2020a2a1c0d1119914e645e8301108914ae5f0882e89e716bc11844bf8ff21fa2200c5af097d0e9602c837d08020e9225fc1bd0702144224fcb630f820c043d7447793b22312231c0d11446005400683bb06d501862ac84e9034a25bc030444f88c618ba218c4ef0cda2c9a217c60f1409109601783dd0705105e2a284fe812f025c02f43d18ab610241cf43a185fe2bda1cec60b0602262a1cdc7ed155222521ccc8a10b5a1fba1cac267068d058e0b1826706910dde171891686e709e4119430985362a3217ac1790d990b3e2c5867a859b03340368128858b162c240867a84e711fc5234251860a2cf2123c2d504e60b4a112cbb10569088605c82b083d31bbc38e41e3830a078a0e0c2f51321062e332867e8307216c157417d837627320bbc1c9044105260d78ba0822f191c0a440ed85c22592074c0a3059503461d0888080f70a5c06c82ca80f3034408b80e90862) (ReplayFast.packedGroup 6 0x168c304442d8826038c21642bf857e206603c8ab4902f01442a981f89023161433a480f8b1a19d23f4c4910fd1201e06580cd00311c2632782dc8617196c32e830b0e121c8a400c24f0bc51fee1708bb28ff305f43c447f187f216c43c447ef861a0c4c3c682a10cca2de433f86810e82117c2bb80588fd708f428b47e98b561a0a38fc6650e3d1f9638783788fbf167410882288fbb12245d147db8cca1ee407f80588f87124424480588f7b13ac28447b989221ede2d886828eeb199433881570d0616c42ce805901fe049c036821f0eea1d7a386c6650ce2055c554870d09221224389875e8f6319340ed890484430a4c11047af8f061e7e51388928f270a94095806d0ebd175e1e385d68f0711443c0ca270f350bd6010877701460d0c1a28a1f011a08dc17a4499869207cc24c477386260a3c18087770ee62d1a3bec1530ecd1dee2de8b1c8b3313ac2cc477386860d141588237011a04bc3b7c0c502c901c62ce8211131a08a413d80708ecf1b743688b5901710f9e0d682be87cb0f9c1f286908ecb06bc100476184da2e6a396c2f70e5a0bf20aec15d0ebb0c0c1a2474786fe144226ac5bd09a91d165088b190d191cb60a281068e430aa446d46278626189a38fc6810e8219fc24485950ed51c4e15480fd17220052386c66515521224248806d037a263400646d7839214f428d86e5070e29f2369c1c9128d1b1650d82c68d4b069c4a44689847e0b1a31bc55709d224f2318c0fb0249189e1808b4080a70aa4029460f827e0cf22ebc3cb0a0505fe293852302fe2c02047c08f02c916ee0e4853d171a05dc1d48a2a8b4b0a6c483456d8b5a062a2a5c1b9057914e60df81ab0e29014e209805289ab145c3088a9a899f00341c144bf91c614020f9c16303e50896112883e896b111441e43c98792110224fc439107d126613086d0830b0a840c244478ece16da213c1790a310fd61d586f503990fa630886890a2d0e962d183a18b7e08c21c5c2a105ee0b541258a8686b70d0c1a2826102c9089621c883c83cb0bfc0b181f304b60892043c08702c906160c281e4854b003c07e8a1d0105061616e818505ed079616e82f704960792142c303099d08961018349068a0984548420382a6056c36841f38dde02e20b1c29316bd035638986f88173089415740b180da1d3204ec7c706021f8a024cb9f09321a2a022c66101a901062788284806f011431a87a30c7201143c680450c6200dc0ed80410092127c257844700cb1e54030c4490f35014e07e80b0808318e4030804900a6127c31980450c1618c401b81db013a0ca417189ff05aa010431387a70f420e84032898b0f49027602980450182014c022809d0f4d00de01b80450f0d014e02981f280b718ac0ed82030549014e24f8037008a1e1c029878f0d5a0ca417189df0f11014e24f8333008a00dc3c3879f0c6e1e743a48791093e18d4319860f0c6224cc3d2835b0f360e943d085410562031c05c8163055e06340c987890da61b1438b86d700a6016c3ca837107ea0e2a02dc1db071a14a42af85d90a4e18ac2788a5305ba038c072875f0106016c13d8200874b13a42ac836d86ee1e221adc65f05fe1e143c482a113da29342258a5305f20e943af4037806e07ce31c8061808a1e3201bc037093e011431b80610d660ca41f4879c80c30114319849f006e18e43c680610f4e019404ec79f0c1629843cd406586520cfc18287850f1219ac150898f127e294c07d86ff0c1a08cc3cd403380661432030c049093e00dc356865f0c720114318878d06520db4030874100b3003400b835a809318dc022879c8087098c4dc403783da011401b87a1148a011431c878d03da0aac176878f093e183c31882af01820ccc150893305aa16943d24037808a07b415582ed0f1e012401b80450c721e3431b879d00ca010c2248794808703940718043071a155c4cd854b03c2077c1d1808300b21d7a032c045093e18e43c686310f010126022879a806f011431c878d0c6e1e7424f86310f3e00dc3d285d113c6109c3c04037808a18e43c686370f3a127c319863104c6153c4dc87850cd60ccc150878114a60b544b880e3038607840ef81f303ee020c3af818d009201943c48a4d05f203fc00685af0702269401b809d02360f7a24fc633008a1ea2030c66900c1112e3358b0c873b06f42874377836224ea1adc0150ebd0ce6187825f06850b660068015002e1cd2151c21113390a160ef8526840715644b741178ade2baa060c94d0f1d018625a86a0808b18c408b8045018218d431c80610d660a1426a882b095e0ca417186a10d460a8c31386670896080a142c0c1008a01843598639022e183c3188285095e0ce41ce86b3095e0ce416c882f060a1f9c3d6832304f2232a16cc6b30cbe1eba142c6b30c62127c51040618182045c31889b106ee26b2020c2e303b60b64020806084071cb410185dd0b760a141ad449f83b60ca4171833905a60b5425987928673076c19482e314a21a82060c60f01820ce431a8a43112d0ce6060860f067218e41ceca4310450ce60608339022e076c0228631073a12bc2238477889a2b7a1cec6370739111e2af838d14ee149a1cec60f1486224219cc6330182183c521889c8183030419c863513e90ce606089ad09aa01143358635067214e2060c0c1073a18e4295439d8182))) (q (ReplayFast.packedGroup 6 0x188402d447d806e1dda239c037143d10b6327842c88c712f43c144378c92118a020c64d0081092e2d38b4e83c7092c0f1441b8f0a1e2451383ef891e0d1c0a8877482cb1e243c287970e920d0c1a2826704be05440b28341154602cc1b6c6130561055e15086650ce2289c25e87490f2e1e143c3848f04c60d0c1a3815106da1e2449f81570e1a0d043d08a450166275415986930c261a3455185c102c90db63c287970f221d2433886830afe17c42fa85bd0b82023c3d18aa30c9a0c2c21c87a10f3a1fa453d84e915a2016205cc0b9094e0db41dc437789d20dda1b6c52d0a6e15043d187a109d20db21dcc54f0f0d02e625380470171082e2248804838311f41ba820a817307043c380b905fe20e43c540b98f0e1e5c3a482c1144e12f41a1834504ce097c0a987890da202e4076878a838304241508665144e098c1a3878902a210e43ce864f034a121402a859d0422062c39684c508590696341857f0b6216742fa805907e212ac26940478626011c3c6414b854219943c287a30e6a1e842478b0d03b619341f781a50295011e02384a7144e0c34150866505f21e1424786830aee1f6c3c440e585260ac2023c3130f1a03940234181807200f43a782630a9e07da072c2ff0df61d243c8879703ca1e1c17f8317062a0c4c51384bd152202e429b8541038102e63a487970b661ccc37b87870f22031415880b90ece186414884390836073423981c109521352023c4a7008e0c34150878b05c20392023c4a705421994084830d144e0cfc3c3878b16f20bdc3c48a4d127e011c04280550d0616c410e80591562041408180cf000e020a02ac48b1089011e18686651462153c3f782630f2e1d24084831506262a4402386d90dee1e8c3f9844914b61e5402a8afb00361d7a072c671030223ca023c7970e920c5c18a86db0e4a098c1508665061a289c25e85130b7a17c42f9857f07861a0c1fd848b090a13141c9843700b2011c3ce8b4d085603941dc46fb84ce1bd60ad8348817302e442b82b0894f113400cc0190f4d04ce51384bd0b7a1a343488343068a184c099826704be1dbc158442394da1a443bd86130cba0b2421184a88033113400c87a4811b19543468a27097a02341a1823b133d023632a89e50d1a0d0c1a284a70119006637a830100321bea397c26d01050066226831706261bd418080190d0e1de45ef872f0afe161c3f3882b172606c43c9c55914111de618083170e5e2f7c2c381c08e6b1e8c3d887a08e5f27c42388b290caa2b6c51384bd0b7a14dc38a8a8115361b8c397843909510e560af83948deb113437a472385c203b40d987f48df7195434687bb0ced1bd600c82850f0a18c63c5878906b706b403c8832868318c43c942bf8f120b840d682be838311243d18a5b13ee1e5200cc019089a1e9a00cc01906020d043f08779110e219437a81c106b51bd600c834110ca221c3bc87e10602201c1adc0190f4a0d061a08b610e9e1f343e983010caa27c456d847106860d1455189c8868311343c3844d04c60c5c18a83130602195451384bd0a9e25e454085830b160d243e289f1010e11c40fb803d011e17cc2de87f30dea1e443714019889a00643d3430b8682162418543418c2217d427e83bf0615022e224887a8033022c40a82850f7e006451342b786b61a3a045c44d0f0e195451384bd04c6022c2a78a810f8a0adc34683470b822a8c04381f9031a1e2c19f880f05d623ca15bc6550f8a0c4c3c5880f056e1f9a043c039010d022e1a0878b0caa2b6c3e2826314d22a04343833f0d7a289c045868f068e12740a886fb0b0e1cd237dca470bea11b4541408b84c61e8454983150626098c2c38a4706c606442fa84710e461bec0e881f70072022c42e4341889a0d0200cc0190fed0d063d383410f4a195440c8875162e1f2243ac655144e231c3fe87e70f8a0ade3d6829b056e2a3240cc6550f8a1e2c407c2990f121e1440c89b6868311341a0452f88f6203a1a0c7a710ea144c29787a50caa16f41a08b4b0f410d061a08a6c90eb19543d2898b0f4121be2d7859b10111df62d3818a89db0554276472b86860d14133825f0ef90fae00a800d07d5138e271872a90db199433f86810e821654422c48500b11d6e24583f88eaf1e943c688c70f45096e1c28169000e00d42df89a483830d1412d81c110951b2e0cc86ca856f1d6c14d807910861d5c15b866f01fe121c092816f0b6d1d5e3d687e700f2210c0dc82b70eae2114434c46f00de1c4a425c15515951fce5638ac480330a6c03c80188f77179c1a1473585361eec3f9807916d227340dc884b0e690d8e1af836309f9218617d820d0a86049a42ec26315262caa42cc05103ed07060e08a4290af009442d480795c2290c53989908033201c4e681b90032212e007884a90ab013c02889c0909703f4422846f024a01bc03485b70cde1c4a422c487091a1c4e389866d0029210e3d68af915fa27321adc25b068a04cc1ad420b8416106a420c6550d191f1618188f48e2b0d841b1851487730ee43368a3683031e9c5d9866516f200c417b80a703021d7a29cc1b50a7106ce32689ba83471c540d681a303661c2a38ac7c50372069c38a408d811a08ec13544ed82be1b720d5c1ab09d920e60768788805f00bc1c14833956a2732418c3030f0a2ecc413c8190f110e960de83a49043) (q (ReplayFast.packedGroup 6 0x161c2a145458b5e166c00a4543967219da29dc0a701520cf2299c57f038d14a6336872c89eb158c41042bf8caa0c0c0d28b37057e19da25fc29905be0b52077c34501de11f2253c5a10c11128e3dc871b0cfd111e2cd87bc8857161c44a43e78362166204cc0990e5e07fa102c19b16b5038e17083e681bf0a8417c80e3040a037a13ac5871509003e09480930249001e13a827d001e001c008870a88471aa448d441f8c22105a20dc6d1061609aa1b5caff0c22137c272867906d619da1f7c33305a90eee35484a2849f15e412785dc80eb0eec00a807487d31f0424688ae87cb2bfc46a43d7837608a21dcc46512190e86066854a86db2ecc1b682bc8703210c03c87ac86ef2bfc11a890b08f60d062c6867a859f11ec167433d8cda2e4215bc129024a01bc03484468513001c03681b9074100be1eb802e811b000c00c87810f4a02340c4859f0d6a1a143ad867e83130cfc3d38b7d0ff20c0c4138784811b000c3d287810c761e5c3a48781097a1e9c1bb808d06ee1e1400187a500321e0418683130f1a1e243a5807903121234144806f07020ee41d6425b86f60cf200cc79b00320f9412d428590260e34406425b8f1a096c3c080030f4a18ec3cb87490c6612f43d38773050a1e14318878684b7000c3d2878d0f020cfc0f682eb0c7618cc3cb87490f0212f43d386550c4e1f1415b88310f15006600c878100060fa200cc3e50f0212f43a487970f4e0ddc00c8301011b19543198003056e023200cc78b06ee1e143d386550c6600643c0878900f22ad412d832f06620df42df854301060d04034846d024628a4467437d801e001c3af425b8f0a1e2403c8ab5031201bc246828908de096c1be874b07590f963cd800307ca1e041f4c63b0f490f963c083e506260c343cd878d06ee1e1424681890f110f9603286330f3600643d383130f1a0c343c482850f0a062403c806f05120df43af800f077303f44304377850a1e9a024ca810dc62a9c0244371832e12fa12dc7890f0a01e40c48ab500de0a242d4825b02550db60d682ea86d711ec2c7435b82b21d7219ec5a10a21045e4bc89f10796115c08b430b86022cec37780b516490b4e03c8aef02f90afe2c68b2a855b097c4254289880616a4561421995de27320e7c07915dd071e33286828383199455441a584c21bd201ac03506c906261508a4d173201620b2c4810cf1056e29d853110ed055e01f803d0a31039e07d812681c70b84073864f05720aec49089ff01c600c41b5414b8af6062427a40df8cca0a6c17b8b7905c2037c15c82bb124227fc01880a71191039e170896c81bf03b4170828905a502e60d689cc80eb003400b836a800711340014053857a00cc53540478c66129a022c0e300a5000e31980450f0a02e43c380e7144e17942538047097a1e2438687a10a820d6c3c5847d168e070c0a5826704be000c09b80df0d1e1a443ce86110b6a16f42f387a309fa14a41b88794800715043cb874900ea1b542d986f90e6e1bac0ab81cf000610e4070414b944e17942538047008a1e141f787888173098c0f680450172289c25e85e5008e129c19f80e70a9e01541f28343068e056c04381f902961e2c3c287890e1a29120a5c4bd0295056e0978aa30c260b220a5c2ab03da1e441758785176623cc55a818d123a07e43d0808706162a8a073c0b90f19035606282ff11b101562e081c70d8901162f28047008a0bfc1a182db05fe03142f2804707ca01542f4836d0d19015617f80c50172179402384a701aa23643f3881d0eb21f244158641026620a2022c5e5094e19940848a270f161e24073825f163617040a880450f0e06b44e6807100aa2aa434187a10afe15042f840e78bca129c3c58789017219940238a2702b6096413382630f0e052c0d6812d0fbe015455486830f4216c42a0805908921e5407384390f39039e43584ab0822039c498842b0f460e1c30c415b8bca129c3c5829b0f12199408480b9008e289c343833f068e05440a9815b008a1e1c0a581ad04da273403880550d0616c410c805905fa0bdc081833c80e326340168070808b1794253829b0cca02e4513833f03da1d5c2a782eb08722ecc47989390f3a00c4325875f034a104c022805482af16f4211414b8bca129c3328047144e1d243c8878b0f0e1e2414d81ad057a1f7c059805515521a0c3d0857f0b62150402c8455038218f2099c55906ed03562f2804707ca16f453681330d2200f41f440b98bca129c513868701721e1424780d50a5a14dc2a083b902961cd43d0832f14f6177a06ac5e5094e02e43c28a27091e199416084bd008e1a1c0ab81ed057e106c3c5825904ce097c3c4893f155201e40b287a101aa1e8c0ed82ad083e184c1598a5b089206343ca87df0bbe14a2156c68d0b6a0ab220fc0b306821d2c2a142ad88921e542948a5a81ab16f426f8a6d0c322664348865b0cba035415684ff0a66162432640d58c260acc0c9841f0892073406a83888617151418542f5855a0bd2320c2ff0e550f8632086d6868301e41a0403987c200e229ac6410a690c2e32a830a89330bfc24c463d87ca1d122ddc63d0b7500e601c88548d2727fc373464d807e2b5a047c3e1011d18ee35a886c89ab18ec26a4071876201c230cc63b0ef5081e0db8206874b001c1d243e98c160fa229ac5350da515de01b89d280b7) (ReplayFast.packedGroup 6 0x16ca36ec7970db9209e3cb8a6e8e3b1e5c38e46d18f2e1b42378c7970de11dfe3cb877e90431e5c4bd48198a9a1f42409c1730649204635c868488d32d943da8a430f09118600a8017001a1dea161c61705861462004c00911de01a42b5444f88c2113a233c46708d218ba407c5bf0461201e0b580829007102c0b984d890030e341cf47f988120e7a3fac4090c111f6e04182770ba6181a2ccc3030b311f062c387c080230cfc0084373867e0dca02ac63f00a90fd601e83f48fa70cdc3e9479f827e1f6a37dc2e30df51de635887788d7f158c4f944bd897a1afa0bac4bd02e9125625e8494892712f424946c1897a1b02361c4bd0d8512e625e84b8896f12f425b43af897a0eba26cc4d90f3d134e269879e89af135c3cf44d189a21e7a26dc4db0f3d05ce0b9879e82d305a43cf416b82d61e7a255c4ab0f3d121e243879e890b12143cf4405880a1e7a207c40f0f3d132e265879e8817102c3cf440988121e7a263c4c70f3d130e261879e896312c43cf44cd899a1e7a264c4c90f3d12ce259879e895b12b43cf44af895e1e7a262c4c50f3d100e201879e891b12343cf448b89161e7a1fec3fd0f3d1abe357879e82df05bc3cf448f891e1e7a35dc6bb0f3d1ad635a879e8d571aac3cf46b38d661e7a0b8c1710f3d1ae635c879e8fe717344c247af8d6a1eba2d5c5ab0e7d1fbe325838d0a4d1fa60d886f4833f23641578021033d1e5e3cb844d10fd1f9e226889a84a3065c12847e5832e295220fc41f0ce9150e2c381970a8507a6180822116a22bfc1678b2903d1060e59286ef018e060a3e9c66b0fa51bfe38d81670dfe183418f835484db09ec13680828fc309e446e47db827a04ec49747d38282020431086a0814b192c1c680a4801f003c2db812480ff0a3c01b8b51056201fc16447818a82161c22683010a9619dc0cd81930c2213f41f28781078e11023e7c2110b3608ba30cc3bf06f218641fd47c18a8219dc30884fd09fe19ec162877f004a11fc3f247bd8aca268a098c2a102611eee32285d10d3d1b66274862e8bc31784306821701f61b623d8c30508fe19ea3d6c5d10d391e8e32489ca8f271dc417c472d932e245a326c30d0c990bd617b820d010501fe03f82f4848b0d5c122813d0136020a009c013041e01e4396401180222b9a37dc0110df5002600880088e37004438d46b780221ada394c0110e511b6600886d8825300440944035802200d21b9c01106e502660088098856f004415b470780221c1a37fc0110dfd101e00884068d9b0044366477180221dc23c4c01110c51836008860c86cb00441b243b580220ed21b4c01106d1178600885e0875b00441d64233802208ca192c0110649176e00885da8b9300442e445bf802216fa13bc01104ed0fb600883ec8b6f00442db456b802215aa041c01101051e0e1278644885710ac44c4781846a0f944b986790cf60abc03e865903262e5207bc0f7061a2de23bdc0770ebd1de62ea832b0d451dde12782f68a27144c400414b8a26052a127c513049d1bd63c986f4836706cc37a4775970e1bd2099c1330de90e2e289838a830b144c0c2417f82fe1bd231bc6370de91dce48286f480b7016c37a42a385461bd2020c0410de90ece1d986f4886310c437a476f93da1bd23b3caf30de91d965a286f48dc31b8437a475b92861bd23abcb530de91d2e4d986f48e7f1cfc37a474795aa1bd23a2cae30de91cde54586f48a17142c37a473594261bd2397c99b0de91cae49886f483bb077437a41e183c21bd20ecc1d90de907560ea86f483bf077c37a438d871a1bd22e9c5d30de917662ec86f48b9b173437a44f189e21bd20edc1db0de9191632286f48c97192c37a455d8aba1bd22acc5590de9157e2af86f48aaf155c37a455b8ab61bd21f1c51307c5177628985dc83d7144c0f545258a4a1bd2293c5270de9148e29186f48ba3174437a451d8a3a1bd2290c5210de9147e28f86f489df13bc37a44e989d21bd22f1c5130bc5079e28981e68aab155437a45698a2615a2328c5130ca115ee14d880286fb164c2ff434f86b20d5c13c82e8825f0fdc2f9407f825e0d1203ec0bf161d01de226874c8023004403f807d00ee0df4226891280af015c3b2427184e22d5a08cc28706b1002609580090db1044e17682e9063a0a8417b40098012044c05380fb0232034c3068031069e0d62089c1130af51c6e1ae835704fe15aa35bc3570e360d722cfc59f0d6e062a394c6ff0af6083408a822c8d230c0c348405586320152014c029013d1c96236857f148d1c6e19082768e1711fc5b742438c8e1a7a109c2150486084a37dc35d06ae0c9c38346f5912e11343d146eb826e0b22373c0bb0db70c1446c46d98af6049a046c44d01191b5e30b82b08da7164c2d0800c8d8b081459d42ad95220d14156834287cb02d407242cb84420f9209ac5650e8d04a607f8129056e01b443140e185960b1c09a80e08d230ce4162865d0622166232ecb29166e0b1448589c90de919360e184728c7b09940fb453f8a7e216231dc14705f118c605382f88c4f195c40846198e1e1ca22f4caef0f6910362068606822f195431989e50d1a0d0c4bc85e7022d0fbe046879a848f091c3e741318c920fba043c131010d166659b8343068a054c4e4457b8dfe08345d645798a822ed2166c28900da0b3409d812a8a97))))) (q (q (q (ReplayFast.packedGroup 6 0x38c0a3811b05f608340f3821982d605cc04141e7828e046c1ac860d0f3612c433e414791360b7422c8a788237038c2bd889d063a208c31f830d093a279444e40e381c602bc12182190b920f4a071c46505ba127444e80e30caa18cc5bd40e3828e119425c82dd02360e8424e81e70106095c41e889d0caa0bd40718b0510450bd644a863300321da442987d713ca0afc3da8077001d0b7644d86650911095e306817306b1079e44e8465028e046c24e829b041a0bdc30d86530e3227340dc81e70e9a16d412980ad05ba208c31f868a8237046c053800f020d079e14d820d05ee199444d8625028e119425d83a1031a06e40d381ad0e9a029c07e80ad0f6a1f5c44e8895093a1da442986c90c66279415f883d0c1a2acc12b879b0386079c39581f500a221c2121c147053619ac12180af0432172417a40af8d3602ba121c66b034e06e43a680fd0f6a06b43eb818d0742225414d869705ee0874121883d12d61acc358889b08f22264215841e8487051c14d866b0d2e0bdc1068083043a086c10881a703721d3423286c701fa0e84121889b08c62192121c7b50ce2090c1818385075f11443cd4385912a214c357840511320f7c1c283930f81090e1d784c4815f19ac14d82f908ca0bdc108876b028e0834041806b074228c434a86990912090c41e83d3037208543a683bb015e02b43da830309210f4e335829b05f2119417b82110ed6051c106808300d628c428f81070e9a003c57783bb07a628ea28fc66b05360be4232814705ee08443b5820d010601ac25b88990912090c41e876910a6029c07e87b506061a4441180e30fae2bdc3cd44b790ba203a248c5b5112a19ac0c681ad0fae1b242488823132a10ac29a87ba892319ac14d8185086e147c31743bb801e112c1ec874d037208c2121c29b0c1a20d450a820d0106118c0b94219874211943358489112a0a6c00981470f46208c1dd869f04860bdc32284b70eda0a0c44c842b043220f43068173142908663b4885312ce1a440c682190f690eee3d1882308ca19ac244829b00260c34191883d077605743da4489913619fc3a0859d0ed505763b4885306061a4444c815d0e26217443043bb853603f442743a185a605f405383b8872b110c23b84511122102425584d086db0c4c0774331861a097c434432f81fe047c5cc42ef913225d433f86810e82165442c42b780f20a6c15e83a1042a23e43a6425f8536047c07e87ed00f2213a090c00f0fd9047e3f6833f00f20cbc411833110160c040e986650f360bbc19e82fd056e083408f836d00da0484034806f0e9a020c3b6814d1419047e059866510461e6c17782fd041a0a3c186833f10a605442db811f0c1e02141cd83bb08fa22641a388d704be2c3c0c9882086db1f741b6812685df199403c830d10a60aa417784a30f721d343d7801b00da226423e8473072a209c3eb81af131a089c3b585db0fb90ade19e82b709120db6248876a86630cbc03c829b15de0cfc1b6432f80f20cc41508333065e0cf4041806910d6202c577812308c605ba435c33f03a601a433284a30f721ebc23086c102de1f72434c8df090d219632f86ab10c71a043a0885890c3103c302485d8b52165c3b54857849a020a3fac5670fe91fce32384af0d411f9602e82008c0f001c303463b84da0cdc31d86a68adf1c6c1aa81730ad5003e03c829b15de003c434884e816301e4092812b01fa02c21e5c3cb0add0fce23b879a8753195431f868d0b72279402a854f0bca1da442988950856262c523845707521b2c039808504ca0fcc2b58483060620f21d4c3c70782175c27e85f503de0ea2365c19110521c7409b82c90c2e0a5c36584fe8cfb110c448446f8cca1fb456787410946288c24a42cd907a0c4c41182a1061a1da442982bf0f6a2e643b5846f091a0b34405446f8ce220f43b4885303a61f9215fc303046a0afa166c07917322bbc3b584030b5201bc16683df08de0d92007c66f01fe003a03bc48d090e01da20dc48509161182117c83d0ed2214c0f6852d0a7a153c2a986c9113221c427484970836102433e889b10ae0fbc08b8ae110620c2c117456f8ade163a33ec6650d6a19f43f98859890a1daa20dc1ed0d92153c44c841b11361fb43d7856c883707b4364853d107a1da442985e510ae106c1174857860208ba42ac66d0cde1daa20dc3ef11be05841a48b3f062a0c5c20d47e595c20c2c418422f845e202a3edc6bb02e605ac3ed45cd8532265c317437d8b9a0df23d6c17305160d62387c6450f590de61bc870f0e391c4e35782590b7e0d0c2598882845f1d9c3f6407785361dac236833f00f21c4c3b6833d00ee04740dc822f0fca15fc523889c909f0e843a647e580f21db4577884f15e11e5e3cb87e483d31e5c0f4407f8f2e01fa3c0c7970f011f063cb87c088371e5c20d42ad8f2e0ab2348c7970d210b2e3cb82ca810f1e5c043465d8f2e19722ccc7970b310afe3cb82be86d71e5c1b5484b8f2e23521bbc79706ed19063cb864089db1e5c27648458f2e212a135c79704d512663cb849883cb1e5c0f242038f2e080a026c797009909a63cb826886df1e5c1b748438f2e295241cc79713910fce3cb83f290671e5c56648318f2e2a42415c797157520a63cb890a8b1f1e5c2c744838f2e120a367c7970d9d1b8e3cb86e28dab1e5c36a45b38f2e) (q (ReplayFast.packedGroup 6 0x15da08cc6bb02310ae620485fe856f1efc2f087f6851304940168126815302a431842878f1e0b943c34261836e1ef212fc4e90a11090e189807e843b1ebc3be421584c22c1a057c2e30d721bec057816b0e0e0d52109c2e3050e084c35d835484271aec05741a585c6076c39640bf832a02fc46b417784fe019c1184175809e18f20aec7af0d81052e18286770c26184432b8659056213f433d87b1016e0f1c1b78440828f1aec5814023804a008c15a414186061ed409fc2d30fd904ee28186190be9012e132804b03f104de0b78082825b12343b5411b8a0e0f342ff40f9890a122c3b540e3881212bc4018779100e1362007c00f0fd90206172829b06aa0d5c3838081027619b417d88f31242084a057c32502e61bea04dc09b02e9024e0dd874680ef06b417081db0aba09f40ff4073867612cc350404d89d21d1c212850e808b08c41148093027e215a007c0e3009a1e6c039812d001e217444e86550cea11b41ca400f825a003c3da804d01c62274022883d00e60a043cd8077104618fc32a829b02361f5c05783590cea11e407c412d808a20f403982810f36038c44e8077104618fc026829b0afe046c3eb80af06b20ebc07cc7ad02d6020c07c820d07ae2252057c655015d046e17281ad0fc21c6c11880930ad502be22880ae81f31eb4041820d05ee215420182570b6a14d42e940af861a0c842b5868d081e16d412b400f808a20f4039804d01c62274140865500f2003c0e7846d0cea15fc394835906420c7c14482a50e9901ce02680730f6a0b4c21580f880e7038c022883d0f36046c17287d700ee208c44e8899015e01cc221847711221cdc2de83e080e722643cd804d085601ca08dc899008a20f43cd804d05362a3437f842b00e61ed207cc04d01c622745cb800e80ef0c7403b4073912a1504071889d009a011441e80af0ed2214c523846d090211e423a8073061a1f843eb807710460c6c02a8a6707e2134203bc2df0e360d543cf860c80e7038c44e8633112a01342a08a4708ea11e42408655008a20f43b4885313ca1a342e085b90d9e1ccc03b87e10fae01cc50886cb025a208c30682df16e901ce0398443095101de0268045107a038c44e8321063a1834411856f07520b943eb4045808a013644d82dd0cc60502022c04501c6227414d876910a6013444a801900ee1ed41ad8063061a0c4c07c87d680ef003c0e780b908c601da07cc723104501363b4885305a61d9c3da8899060604dc08b404581c622743b48853009a011444c80f902360b4c3da8303170204de18a83170cb9046e2158a4712f211b4181810f801e1ed207cc29b11360b7433189150d02117c22d82fd029618ba022c0450efa226a031c2bf06b50116071889d009a02bc02281ad01da0872022c6550ed21f5c2e2811b062e01144e680b3039e1e6c3da830302b22cdc10a8349034a09642d982310d4a1bb4031802d021e1d3405080f8808b0c341898823149a0cfc3b48853037206ec0d3874d112a006415f82cd0f6a073c022843e823719543eb85c50c661da442983850d1a170c08d815d031a06e40dd81a70e9a225400c8967154a1634252842d1121046e3eb833f045e18cc14d88230b7623ac0bb88910586035c1c384330c4a104420980130e9a06e4179404d81c62274429811b1122193c4118313028e22643be889b0caa090c0c681bb035a006436487d703922e340bb88eb0b8a04dc02681f48487038c44e814711321df444d811b1122193c10ec823062605764e681cf0485051e071889d0236224432788230626186c5c081468237186c071829b083a194407687d702ba0be4518811b113208744e681cf0f361ed40ac80d10606226c16e846f090a1a0210ec899031a06e40dd8771112a0b742158b7082bb038c44e829b061a0b4418482b90576225400c818d039e259c3da857f02b2062c3ae889a8237038c44e841d0ca2186c49f829b05f20bdc5188a4d0bc6046c3da815d139a029c3cd874d02b200b410a818b0462226c12c8936842b15fc2d3889b060625e20aec1b9043a08543b886050c021dac1ff85688237186c14d88f7001e073c15b8a410ed5038e057866b01c61a84323811b112103760e4853d01ba1b9208dc4430f35038e33580e302ba0c34191883d0236090e3da8303068a05643cd415d8846226a08dc323107a0cdc19985c9066a0c3403c825f039e046c0ae81b90e9a0a940b788df0f3505760e78af082371724034800f064620f419b81ad096e0cc43cd40e3815e0a6c44c811b061a0cdc19a85c9064620f407187b500f201a412f81cf068a0d0c0a8825904c6090c15282f10346089a071c899053602bc08d866b01c6051e44d82dd02831a042318484823719ac35082f70f061a8a071c76910a60c8c199883d0d22208a057c0e302820e84335829b08c612b400987b30b92090c3da80af0f46208c24e811b028e0bd40ae883c87431274071811b028e118c1e982f5907a0a6c18682f90c4619ac42a889d0626208c07682f503760b4c2d783dd0f6a08c43cd830304b223fa0a0c463028e046c41e80e3093a0a6c0a083bb061a0be417d866b10aa083444e808307da0c4c049882301da0e8417a43d3870a22721ddc147023620f423184c7001e1ed41818980874306ec27943858c66279212bc5bf0c09090e5778a1c83cf114400c411b88c6) (ReplayFast.packedGroup 6 0x1dc1934045808a0c9a2cbc7cf064d16562f0832680130024193401380260c9a136c26d064d163e3f4832680af015c193458b8ede0c9a138c271064d0a8e1518326886310c4193401180220c9a2c1c767064d0d3e1a783268afb26fc193453b8a760c9a094c129064d15162a2832689eb13d4193457b8ec20c9a1f3c3e7064d026604c8326888f111c193456d8d7e0c9a251c4a3064d0cf619e832682930524193407180e20c9a0e0c1c1064d0e061c083268a7f1ee4193451b8fbe0c9a03cc079064d100620083268497092c193450b94620c9a272ca39064d13564878326896f2a3419344b18d260c9a24cc76d064d10863638326883f183419343db87b60c9a119c233064d10164d2832687c3263419343dd927e0c9a033c067064d087e10f83268437086c193422384460c9a10bc217064d09be137832687af166c193406d80da0c9a107c20f064d08ae1158326845b08b4193406f80de0c9a035c06b064d0eee2d78326845308a4193423184620c9a1dcc8cf064d0ece2cb83268343068419341a7834e0c9a0dec1bd064d09ee13d832684fb09f4193427f84fe0c9a1ccc66505ed0e1e378814a86e70b940d688f286d7142c19343438d72038a0d6c1ad064d01a60348326817302e4193424186e60c9a106c20d064d08fe11f824108e5089e1138326835f06bc193421d8b7a00720f9c65b15b9043e087832682fb1aec24e84b107721a3a0bac17d064d059635589750b7a22720a7c41f0f15051e477832681c715b419340dd914a20fc1cc86650d7219fa064c5bf064d030620485610c11017e0a3832680871ad42bd403f801e202a00ec01d01ba114400e803f0182072429e81ed0c7201ec37287150766146c472803b01b6139c1c380430472114c1c487110e2e0eac36a801b010a017c2268477113210242b083a2807f114c29e81c902ea18e403d87150766146c37284e7007e010c1c480db04ba1012060c01d0a6a01962268894808714fc55b8b10803b160c02187a700ca1e2c3a4879101c6030400e834301c600740328043018213dc3d3878b0e921e441d981f3166e1844272877f02ca163a00ec065008603043d3878b0e921e440a7828f039214f45c182b101460ecc00e84e706d603220a7c28f039214f45c182b101460ecc00e8b290c22139c064867908f60b2a060c7a70f160b040f682e9039214f40608305064e1e1437f81710d661aec5128b830f521e9418680d709aa0d4c24e814f0c19038e02180650f160a3c1d9861101c61e6a074c01d01d20322071c7a711a229843c280c10602026e24c832680870fe4032878b0a6a1e8404d8327043a1c343d280430f09026e032878b0a6a1e841d98611051e23ac31c830d07f20b040f682e90f1e026c3d480e307b9026e1fc86ad07ae0d5c1aa84b70fa6026a032c1ed0582019417585350f420c26184832680cb118c0e4853d0c7201943d286e50a3610843ce83bb07c212bc3d4406589e21e9c31c857d00ca1ea432a80e391fa0f82032c6bb01c601922c1c5350f4115f63ce84390f3515ee3be83268423084419344f189e20fe228ac6a9064e169c48443f987f21aac35c87a903b70fbc3c7405b83b6016a1fcc3f90d0a0fe43f8868087f3122c28a83f9074915a62ce83268a3f10242ad87da874b2e3c19341fb8cd60be44ad81030ee2177404180670749050e15083330cd607ec13682f9028610da28ac4850a2914662d483268237168408d451589160162122c24505ad0a0e14183268a0f1abc257870e89e724ac19341bf837e155c4d141b983720c9a278c4450f350a962258337054903b60768326862b19542e28315022d13be2d88326898b24e419344bb860219da25ccbdf1702162c2c18315062e197454d89f108ae120a099c133064d12de3e18ace894b168c193425784ae0c9a24cc1fd14ca17842bf8729046512460ce8608837706ec19344898c6e0c9a0d9c487036511e62a487a087d313a41f4446f889a1b22049c093064d06a60d48326887f005c006801506cd109622687a087d3239c19343b58f3a113444841b183620c9a1d6c3ad076a124a0d9c1b309160fa20d9c88d091e1d0a02dc05b0365108e5258326883f1134405441d949a0c9a1cec39d064d0a06226878a833b0a04193417b82f60672202c7010da10ffe204855b100109e613c832687ef09043f541cd847a07321f8c665091e2aa209bc169026d0fb62d6832687bb10f43ce43d78cc22e2215dc3f70be9068e0f682e513b60aec14f81a28777153c2de81c907750f4e3308680879b0c3c34443c9889a00621ddc4d5093a0f8214bc6570cb21c7200ec01d004207d2074c29701d109a62f882690bdd0ee613b8a16876718e429e88fa875f199436c42f58d760d5c17a8354848b09141aa43a9827a020a17ac16b04ed076e0ed855f05e90e862f885ef047209a60488268872b0c141a1c2c5060a2cdc0f98b290e390cee3d7871e86631abc39a423b848208ec1a142938a2a146411f81cc80470abc5ae896105220a4c01183c8864f187c3f641df83be13c42ad87ee830b0ccc0c241d58abe075218fc6af0f7507be0f785f085eb0b8c19383250e0e27a2179c4ef0af90b76298894685a719ac19982a105ee0be41dc824f076d0b4624e8b4c859b2264161c44d0f49080e101849883ab13c40ea87ee857f1fbc1d981c301ae))) (q (ReplayFast.packedGroup 6 0xd1c58d830d062e00e40fb80f505ae070c06b870881df0a6c2c485f507820f14077818d057a02cc0e7818302b20d1c07b811081e701dc0f340f1816a226c00780770032098c228897481df0efc1e18502816b202c03b876910a61a1c00481e5030622540cb80191136199419f833b059a098c58a89d51592128c027815d0e7214cc09d40778d0e226c4298769067e01dc40581e5070901de44d8687067e003c03b86c1016a0a6c0e0813f083612141088528816b003c19f868700ee1b0444d81c102ea14ec20d40779136018e231804280930b3401f86af13a2010c44d8655101601242bf86770cea0c0c236810e80930b3401f86af13a20fbc166880b00ee060c021889b007e1abc4e8835b0626208c23b82cd0086226c01f86af13a2195440582990812012444a801900ee060c181867700c619e203bc121090e123408e846080c72744429876908da19cc090818302b2018c1ad83490fae0c3412c8567035a01dc20e86030a2608a2024c6330caa214c16684f7028215840d581bb0a12111c33c84e504b6188c0c2837f0ed60c343c940378d5e2742011c44d10a6113401b845108a611dc05a8587059a1da402485850b1a0c041f286c5056a0abc01189730e7a0a5c38e80f10a6203cc22b83490d16096419889d0816b1144229844d016a0b343b48780816b02d418084430976194c32a89d10a0e0c7c186833301de2092079c23b0b8d02d618080370a62137c33b8613056202d40ab86c5067901260cb83cb060200dc27d83e509f216142c6857f08ee10242f281930336065c226844310a609f42b385a70c061abc2da89d10caa0c541b6868d13e21a2c18b83f508ae145c0244065860219644c58065074e0c040f181ed04c6153c1a4815f02aa03cc0fc81f705b60f940c086ef047a1b420f1c4770602196422a844d0cee15fc3eb8565036214441bd844708c1077e25789d0830f1f5c4488823071a1dd20bfc595030505f632a86330d76103c0b987ad02fa0c3426b868d08da16d4523857f051505c610782fc825704ac0c14125824a060a04dc4ab09b1025e16f86bb0d9a204c17a4011837a1432004c46f0a9e14f42a9822f0a5a002441b8011096a211c0f680430812092404d8225071a0ffc1d1837b06fe025c41d84ab09a5026e218884680230fa4423400988de153c2a984e70136002440288150d7612940ce80c0801314b44e885530a7a153c23784e701360024117801102e20d0c460417193a205c40fe8233145e0ada0b8c17110a2060a008c52d13a2154c29e854f08de139c04d80090d76010c0bf887b033a129400886010ba608620bfc6bb081212942484009901621c444c84090d760df40bf8183001204b6243812c8013202c0bf81830d76147c004417f8086226c35d84090a3e0c1426d804313f6226a04dc46f0a9e026c222889b0b3e226204dc9d109ce11bc2a7853d0aa608bc2968655030e05fc04d881482ff11bc29e855313a214b423c880502fe077c21a828483bf265c27486330082148c2da8435101a077c5bb849d169a06f43a841df932e13a429185b5008219543198a650afe14445bb837f05a20d920bfc4e903da078c21e880d0c9605fc0ef447993a21954117809b90a2026c0c141e3887a0a120efc4e903da149c0f1819d094a08a20c3c9d109d207b44058871113211e40ef8823087a2244325838d0e5e1d940bf81e3030e0c3412d885505ed077e3a281df0b6a1284448447983da11e441185b7113213a421884970ed516de4e88a570b67217c0c144e78a7a139c2374479858210f43ab889088df07b423784788b6301bc0c141b38366060a250c6550941139e2a78583059908be4e8833f011a08ba1b6c30106d9109e07f818283c3078429240bb841a08641a7401f8e3a056405d8b3b056203d400f885a8753139c213439d86fe0e72145c40f0516181216bc44d0cf902f605e80bb10150b5616a82d703c20ea22d7c43b090a122c31645ad8ad6051a2cac33f03fa165411941b3821206ca124c7ff049221222d4c26d035e089a2cdc3bb0ed5142e01b8abc88e706bc2bd44259036208c001882c879711343eb433188120cc20e2c3f7027209a20c7c339058a1974188859881d7063c0e288d701d615da1c2c18301c605741f843718a920dc212ec3f1030508e60b88182846f122c2cd41d184ba07420fdc23f0be208dc11c847283931aec10c8146832b1aec21282f4830b25e432a868d070a115c1e54105883a0a84335864907ba142c17c818503f602b44a940e98a7a18d446c8b51039201fc5c1830f031e06540748ae11041040615482f705f20834082810101061084136806b046113ce252874a830713cc3da410384422bfc1678b2903061c72070c1790872038202bc1030ee209b402b80828b4f09f43fa45398d56038a039c64900e50d9e29c81ab026a0d9a2d1c31b04d113ce2268784894f0b9427944038806129a28cc41d17321182212c56b02e61ada211c5190fa90f1e3f387a687731e542268870867b14c426f84fd0cf619dc1e38296823b0a6c19e8423023a03ec06483b8874b06ec1f6850e864f109444a40ab8cc20e92019c629015600cc1b441fb83f60c9a0a1c143064d0a9615283268b4321bc19343f187e20c9a2cec63b064d073e0e783268b371edc193456f8ade0c9a058c0b1064d05de0bb832680ef) (q (ReplayFast.packedGroup 6 0x6c19f81d30046004400c800913a2214c3b482c10362002c166869111b201fc0c180b3061a01e4225874d00da15ec2cb8137025a02c2005c1b10ac61abc252827d0ada169c13884030706002c01581eb0401008e00d8019001227443eb80231046015c008801910a61da401c8a2516a22e0c46c8311061e028c377820301d1008e008801b055600244e8866b067e192419982ed0715006e0088019001227444298769101600fc35786ab059a226c01c813f0612060c0c7882306660b8408240118092006400489d107e6004440584e90c8a0a6c3178557037605d400d803308ce05c2008c011059a00641f98557009213a400489d10c8a1294279801b0eb606a4390803480230fcc00c800913a2004400dc01b037a06a43a685450e7e0a8c3b5401b8aae1d1c223859a802300641f9855709d2006c3c4837f0021006e00489d10c8a006427480490e42006c3eb854f04c60fcc2ab844f004616d42f8857f0e8e1d6c0d48034804719141db85250d4e1934411401b804601dc00d876a80ef00641f985570362111a011c01900460fca00dc00913a2191400c83f309d2098402487890c5e105400d40718afe097a037c019001214e44e840578a72226a024c009005b19ac4e8402387761cfa00cc0190f35006e2c5874c8033225400489d10032226c28a889b001227444298769059a1144355803f00360c342e4864103061ce405a83d302de01a43ee876a803700244e886ab0cbe1fcc16b4019912a00642158671004600fc19f86c3059a202c00489d1053619ac00d82f700922e64016849880930b34011880b00122744429876903060c0c348882300922bdc3eb40498cd60a6c17c87fb0e46029c169402d891a048200dc023101600244e888530ed20c342e48333066a0cdc04288230c721a440c18121039e01e40b7806908da121c24682a50cea12643a686130b52006c41987d680332254011803f0012274422886ae8013002402488950032008c01640498092015c429800900721954536811680931da4429800900720fbc01680490fae06c402b8655061a0c4c411806f0972110c0c3847680df0a844ee816103060d2428c82590776101202bc06f0ed2214c004803907de00b402487d70caa0b3402b88df13ba0c341898183094a06c413e8063104501be429800900720c5202bc853001200e427b8057059a1da4429800900720fbc01680490fae090c411806f04fa06c4252830d062e018c13588ff030501be166800900720fbc0af834510461da4429800900720fbc01680490fae0c340378183094a06c413e806280df002401c83ef010a1da4429802d00921f5c3438109088611dc0c384090ac612940d8827d0ada180c1c8822b0422144a031c2a1080a146202bc6550c66061433c4049862a2b84185884510620d12016c33f001219c4343803f0d7a1794016403986020504405402d897a0122004c89b00c6010c166802d00121f5c319876900de060c05080771016015c07681ad01720fbc411803900e2056444a876b068e150422a80910bd617b434681f30c26184416382c909fe13f406c8179004a0dbc30c407780de060c44d806300121f5c332833f01be22541cd81b100ee106c13d83e70722165a06fc2ff0556226c0318043059a00b4429876909ee00640ac80bd0692024408740a19136018c332823680df226c03180090fae123c1f88121101603dc050806f0afa15ec136813701cd028644d806300860b342478121101603c4332839b01be03bc03c80090fae214c3b4849908c215a405040ef865e2f6c5cc40df80c6226c02182cd0cca123c090880b01e201e415082a90a7e1a0c411877b0ad20c4c036876b068e05443ee40b589de2c8a031c45107dd015e44d80090fae1994186831301be208a016c063016a00642288063016a0064077880b00121f5c05c81cf151e226c0768259035a146c44a866500860b3411b841b0a821dac0e3857f0bde16f422188910c9612ac20885a5141a11ac0678903005a10cc239851d0a42015a077c0ef00c602d400c889511361a1c4298769067e0aac0ae897504ce03c40c182ff017a043a078c89b00121f5c05a8019112a03c407b876910a6096407982670afa1dac09480ff0166043c08f832f05f61e2410681370511043e15683e5040a0ad207bc0190cca06340d081af0ef60aa407b818301fa0bf4106821b026e049a07bc2ab05fe02f415a40f38cca15a434140f1855602d400c825901e6226a077c063016a006412c889b001e00fc07780f101e7106c39c851b05fe02f459640f1959e226a077c06303ce02d612c80090fae226c19f80778d0e038c0e081b10a36057420d4063913601dc05a88950a82018c16640b591360fb444d807700121f5c05a8043059a14dc09940b591361a1c19f815d031501de231889b0cca010c16685f50be615fc2da85bd00ed0286332839905fa0c340a2864104da060c0a480fd0ef500e60da81c1027e01c420d4009913619943438009016a003c07880f305de00e42fa85f30afe16d40b280778d06106c027c21105e500e644d8687001201dc44a8019016a03c433280f305de03bc56488530ed200e40c681b9034e205c0fc877b009e028430c83fb09c6140201cc89b0d0e002403b8895003202d4078866501e60bbc077829b03da0cfc47982bd05d602cc0e7818302b2) (ReplayFast.packedGroup 6 0x3de11c810f01ed00a6034812b0246109c07e849307b600a410783ac81ef0d741ab80f7083d079613c82e306a5078e07d816883b70d640e9c111083d073e2ba85730dc105861538160839b109c0ba81270ad6087c17d41b983be0afa0bec17d0ad506be26b80150c09067e016811705ee047c12780b4832b0a6c04d418f8262020a0c2c35506ae09bc10c4177805a03fc0bb409b805a041404d417781f60be208ec0b501be06d40c1811c82b7077c08f40678a4604841c7402980ce0f641e78029046105260de83bb02ed047606f80b70239004604880ed0021026e10682f680c3104c130836880bf0a840eb8247170900563928014802f00542bf846d0086005c523889a802f00542bf846d0086113452387a6802b010c04d8135002a06e41e34015806e0054030809b08b2010c02f84090492005c26c40f390461b9c3cd409b802a17f42fb8061081200dc24d4015806e0f6400a81210c4a02c40518148802b018401b801508b204d408b80f30136053621c803c8137018400a845d006e116408b818f035e005c04d80f704ee28d2079c57f08da010c452889101e620fc0fe809b101903ce0218919114900561ec8015076618b200ac3b30029005e10c80f3030900560a68061006e0f6416c80150ab6159c3ea83d90afe259c0cb88090872003a00ac017002a00341b2843f0ff10536030840907b2164c2b086d3087e005c00a8365073d052621f81df014210a2030c4a500c221dc224889480c300dc1ec80610a5a056c2a3842f01be060c0a687d080c3018401b83d9033e05240908872829301843b1884d008615fc0ca83d90ae6017c06f83eb100a259c22a8135033605220cfc0b101460faa030c47700c1065643d8449113504860ef80a10241061635d84c7033e086204dc195069603bc20486bb0afe11b40c2809b148e092a0dfc0b50239017e02f81bf0bfa17e42bf846d148e03a410c8a4701de0d620e3c287003a1e3202fc05f037e0b9416f85fb0ae617e42fb85b507b2010c44681b701be1f6c04d81848387129400041bf8ae617e41ec804308c204d400783c713fa06e62bf846d1231055e22681da80bf017c04b805f008615cc2fc83d90afe11b4230845908ba04d40ab8849148e0244061811e82af24641e3405f894a17f42b985f90bee0f642bf846d008606fc0d681b90386094c02f846108be003c5ce83270c72071c00080df089207ac1dc829d02ad071e2da8849148e0b7406f41bf894a17e42da857f08da010c0df805f001e2e7419381c70f96212400e8a4701bd071e2da844d00021e1c29a80de837f16d402185d301d2291c0db41b9835a07fa0dbc7e3003a20ba02fc21900bd06d607b80f3010506be2b384090d7624420a6c55d016a048408e84c3029a181a0c7c037031d067e0748116831f0244090418b89d217320c3c09101da047a0c2c6bb001e11b4021857f148e1b7a0c1c0b50c4602c4051843f0a4505e62ad840c82eb01a409341718c12135c0a080c882df156c15c416d889a00f20b4c127042e0bea0b3c44500790596061841c82c720dc224803c8253030c3bb812882c3083c009842705f904a601680c30251057e2da811682bb0ad415780c70522212a0acc02d023d017602e840b00d2027a0abc02d05fa0be412683e301fe020c13687e482ab0334065875282930c1411a88430f2e058c0c98386828b0ecc12b414381d20472084c1090929033e08480ce820f042408341238246060a093c127030505060b48182827f05bc0c1413b891e060a09bc48d030504d624381828267059c0c1406980d2060a036c06d030503360668182826305b40c140cb8196060a07dc0fb0305045608a818281fb03f40c1412d8d0e177a094c6a713a1048634e89d0823f1a844e8411d8d3e274208bc6a313a1044625989d0821f1acc4e84105866a274207fc33713a103de19689d081e70cac4e840f18bb22742077c32313a103b619489d081d317544e840e78b9e274206fc5d113a1035e34d89d081870ccc4e840b78d62274205ac64513a102c633489d08147199c4e840a18c8e2742048c64913a1023632f89d080f30a3c0cf407783da0d9a039c99705a901c61af837880df006c16d404f8cda013a02dc2e300b5004e153801280d713a40df40658036150a022c5db0089018e13e84f480af06dc09a400187920002024c08d000100f6000883c8077006c5a84039855e19ec0c68070806b04dc0c14033895a2742015c44d0001006e00d80238002113400483f8803f1aac4e8401b86020f1a00cc0c3016e212a008c2df0532091425f400b807600f42bb875880131114000c79b08a20002003c79b13ce202a000c0190012274433580230016208c32483330002158c3578a4900e61a8400384ad08061daa000c00913a2002c41182a10c92008c3358011059a00041d8801b03ae17744e583b70b3a12bc26684b30992020c035809f00ba219a00dc06f11361da400d88530032008c005882300020eec1de833f03a62ca40d8800913a20ccc09884370286035c3cd806300ca007c0c14001803601bc44d833f03a60044594876910a614dc005802303da18d40158183058a2cdc2cc871d0dc61bdc01980010186073415886130c2e1e6c33b851707ee13b42f383488067214c3b4885b08d20ac2015c00913a2002c411833305421462005c06f1136)))) (q (q (ReplayFast.packedGroup 6 0x226c03881970a92235c15988230c2e0c7427f841d0afe03e4408400f808a01c400786b911361aec44c80110caa0c9c4c5829b085600642a481910226291c08584750902043442987690f360b5c025882305be0c74039404b802218cc19384530a92012c0cc811501b201ec0f880f480330114040889b10a61da419380af0032202a057c04500e2025e1b987d6810301c402287d704f21ae4057803f10462d9446b818d0a361994431404580e20c9c008811d008a045c23f8081059a067435d8097148e15fc226878d1466102430286090b6a14d42ad408181d2045a039c4b102e601ca022c11708fe04740388011064e291c2bf8587059a1aec26081ad04f20b94040804506b9047608b8a2f029d045e2268064822b0044193884b075607cc5498265105503a6008870b064d01c6008805582ae00f2025c3270a92004402a85870c6615e42c084ff0dc601c430b804b0dba20ac37580e8802719b40094113864e152400885bd12ce07bc4cc410784ca0aea06dc3270022161c2a081fb0b460a3c19385870a820044319836312f20c1452382c913ca07cc32180d901b6115c25484830e6208142eb4105824a04ac07e806d0ef503fe19380110c6615042c3865509be16f45c081c5153503b6041820d05f503a631f882b13c902b637081cf0fde094c096409181da024413c802d129e0a840d2898f06a604f40948465015a041a06bc11505f5032e0988088818703bc04040bb8b620f7a008c463002102de06f819d016d02e6099818e8157079c4e680cb03f1029e061842705f1023607881be802b05d454b812a8023004400a810f011a03fc01983f90d02121424580ab0b5e1daa019c0a102b500460088015024603fc0088015021e020405c802d021e02ec1a782f702d6188405380328173043c051c2790295026e4118643007d00ce087802d01760bdc17d82a9020d004600a810f0022041400a810f002203b4088841f023d00460518011002a043c01980ef022e16d40db81468067077c22188a48023028c00a810f002202e4166819d006603fc08b80e9013500ce00a80b9059a067408780d706b200cc088810f0432132c0748257028a108a06bc0330222043c0da80d7081e0a0c0a287d4817300540878327023a03fc08285870a8202e4089411d83be1f6421d87d68023028c00a810f023a04840088105805a061a008c015021e028c08e81210022024409f8219029a041440a414d864e0054051811d0242043c0768111083e09440a5413f821e03b40ed4121802a043c07f8121022e16d409f821906b20674416801d028f02d40ac413f8b6a03a4078801d105904860ef82d68227043c1ac8219005a06542b780bb022504761938549002a043c2c3811d01da02e408fc02d07ba026a05cc10f017104760518015021e0474226803e823b0c9c00a82ab02420ba407b40a38f0e019408e8015021e0c9c3a4878d01da00443c5813f0296028c08f8327002a043c008878b0e9203b409f814b0146051c3d2414b84720d6209fc549021e096420f819d02221e9413a81168243065c182854a823b0054013801501fe047208fc10f04321e6c3d280e90872045c0ef879c823b0b0408782e9030903fe077801481cb08e408780b5019b03bc1ac841f0222056205cc259083e17c4088815e80a301442a881d103e9026e10c8358804f043c077829b032a08640e4835903a6067a00bc19d1469005601e844d004e050c0ef8065002e0b3413e8037002a28ca00bc591007a113419380270286005c03280b901361fec06680cb03ce1d7a05cc44d0e9203fc3c54017807a113403287490f22077c050878d0c7203941668037005a02e4090811f010a16d406f830d0a62137c28b81cb002e0c0c1a2815306ed005e09f8017146501fe00d807e81cb11343c687490f22019407286910f1604745194015881200543fa40ff803603fa0a1c14d076904760a1813f04f6017207fc5410b0e03fa044c177011103fe110836312c219ec33b820508f60a5a072c5870a820d8c00d800b044225844c582cf040a0a5a05cc1df014200b409080ff023d029e019811e80330c1400c40a3860a161c2a0854b0326066c0a5409f82c2055405c4019813e210c0c9819b166e08d4425801901c9027e2408340804f00f452d8591007a1134193802701361e9403284490772102401b80a103be13640a8875d061a047c32987c481371134032830308fe2d0a013c4dd064e1644013803c8113026c041406587f21e9a013c44d07f20f1c03287a50112028c3c581eb053600b40b08177023a0324034840f02ea027c09580a7004e1dea051c19703ed022622680650f4a00dc09a813708c2028c073812114b5019622683f9078e01943c5829b023a01a409f8089005a05840ba812b014e07e6066877a811311341fc83c70b0e15242368135026e118451983930cea182c0b28089173907ae0a0813f03d5005e01b840909b2136c0888033026e005c23080e704ad07de00d82af056a0dc420c89728113098c2c385f50be20d8c58f86270cea0dd43098659079a1b8c393873b07f6172c044821483d7065404141e7805a05820bcc02d02c203f43a84143853604760ca8177010503fe12a80ff010504160168105028502de05b855b02f22e9c08e405f85c60c740f2805f0431048e08782e304f215ba00ac01509a1) (q (ReplayFast.packedGroup 6 0x118c033882f1136051c05a80d500262122033c067145e208a036c8530ed21f5c1ca8898807700ec1e3406796ca1b6a01dc14f001e21440794039824201b40334021805a03bc046801384320332007c4630072003c0a78013007a0084045807b059a057c01e800b007602dc01e8163089a006c03781e901a20ce4188836106be2134043808f072d00ee01e87cb0f9a1f243e8809d06720b3c57f803a80430f1c03682cd007a00840058085016f20742958102810b04b409f81b90285008603682cd007a142c1e587cb0f9a1d3c3e4809d0041004e007801280ff04d409b81b303fa1daa03dc12100cd01b606f8037010205ba022c121016e019a009c46301c9003e009800f007a0124516400f88c6004c022800f011608e40bf400f808a118c009803911361f5c43886550aa61f5c41188530472142c174879b017e03ac042800e808b004c09940178d76005a009c039002600f40248123093d004e01c850b08c601fc009889b067e048c21c8044802708e419f8013009f07f403d4013827e208c059806d026a04dc3b5804f002616d4420830d084206243a6406d816608e4036813a816702bc07a81250ed501b60c6816b11ae02cc03640a38d7610240ce80810c11026608b889a801f0d4c20f800f01f604d409b849905f501fe405843902462032033c067027e037c01b811b0305019e05a813f01be00dc033403b9652153403f86e306221cec41c88290b9604ba010c28f0076088446c82cf15fe2ca4010871d05961ba4070403982ae02640518463173a00f414083c7028e00d40a5858b0072006c0894039851e0ac4059810508da00e2089c249022502660ab803d0146052c2318049078e0b9c3ff824901ba044c0a0803503b20262089c23304da03ec093802f044605d2042c30d0ad611f43468085047e2082051c4630226055c01e81e714b6018605a813f03be0e34030842880bb043c13c80a300ba06d2089c157007a04fc0248439107e0544089817282af118c0ab41618d76018e204806282af08e419f817304f202bc07a83c7024a056c119876a824b04d4076410988b60422056c051015a024a091c13f025a0494370812302d605840ee8157052906560a5813f035a03a4085c2e5094e068c262829f02160d920c9c07d0135051e05a80f1028d05160d681448267082c40540ed884e073409881330ad603b2056c13f025a02b2089c081027e052c06e80ad0225051e0ec8146832302bc07a888c819b043c066415f859a0f4440c414985320b7c0af400182920002030c0610001062e0c58000831f09740004189873a000201cc039000101de03b8000830f0e940004185837a000206ec1b10001016e02d8000808b011406e417d891200020bdc3ed000105de0dd800082eb0dac00041738b1e0002060c0c1000105ae0d4800082d30704000415f896e0002035c06b0001056e2d0800082b30ebc000415789e6000208dc11b00010136026800081c7038c0004093812600020a9c59700010546130800080f3011403c414d8b5600020a5c5590001051e3b98000828b1bd4000413f89d2000209ec75b000104ee3a38000825b155c00041258eae0002091c72f000104862aa8000823f1cfc000405780ae0002031c06300010476223800082330624000405380a6000208ac1ab0001044e5358000821b1004000410b840e0002083c4d5000103fe3d5800081f326ac00040f587ae0002074c50d0001036e282800081b3158400040d786fe0002057c3bb000102962848000813f143c000409b8a220002041c4eb00010206252800080fb0dec00040698aca0002028c5830001012e1848000808b13dc0004019841e0684114400188c60002002c56b06420012008c1330262107c2b58083041a035c116400f83c6107a002c06902ea005417885a880030c9c0008549001e006401e823910a61da400886330f36009444d8045113210ac5238113032211b402581970c2a2ccc2c084170bae120c30b845700fa279400283ab08821be4083882b00a1012e405804b0bd201b2025c03f101600f40d3820f02c2215447985b106a2089a000c0190fae1e6c025809b101600f402f88230102004444d800f04721da40008a4708da027c44c80ff01b6162c2da806d08ee0b5c2af80a50c521b82036c12b024a01b407e874c813f09e411c86bb0b5a103c034881f0029026e00c83730079020600880190096226c007803d047210ac35d811904260c3404d817d1121012e0078019007a1ae409d8798803300440ab8019022e0b0c022c011001e08e431980448033045c0088655064e00642a4852f001e00042c3898b148e0d8c0c884710102012c5d740818a922ccc20c8a5c8097004419386fd04121b3a012c6b902762b3a00cc01102ae004408b800f047218cc0258011022e003c11c802500020c9c2c38a4708da00643e3807b846601ce13f841f01f615ac0b44019864e045c2c385410022291c23d84710caa262c00782390002090400c407188c219bc04f40258022055c00780110c6608e408b802500970b34022c19d0d760d64186884113ca16d424e81af081e16b2012c01100020aac08b8655064e262c00785410b0e291c238847b00330c1c193836300221c0c38286f30d9e13842c08ae90b7215c4012817a801f0114007880b16ca0c9c00c8045001e202c3b488530f2e) (ReplayFast.packedGroup 5 0x118c0124001800600040038149007a28cc096803d02ee047404980af08c210e405883b50822062a003c04902921642000c001007a0f1c1408a2f000200f45198001007a0a041e3801f000604b4003802f007200d4166802109ba0034226801b03021e44081400d807a0a041e38007049208cc1468095054200b40b28015014e04340064021807a008452d402f82ce000600083c6800f265c09f80f103c10006001801f0002053c00381a5145e0112003c445000d00a6406802d00650006001801f01ca010401782a1005a16cc0b28089131e1dac098827f000203f4069802880830a8401685b302ca02244c78809000205e2017c33f0542032c027401f809200bc00f803d109221443ff401f803e00ee51983f2803f00bc23180030132016c00f8851025a028c036401f8caa18cc405878b08fe291c2bf843b003d00be02a8463000600bc519803a806316cc18e823902b610744048137006100ee024880b0b660c7411c80b3083a1dac03f80318b6201cc0958127046200c407e80d2805f118c0018049008200ec2d9831d005d00ee11c8049009e16cc18e841d02b6202409b803a8083202c01fc5b3063a02cc20e876b00fe00ee03e83fd017500be0c8841d023e223200fc12d027e203414286e1008216d4345849d169a1d44007c0d7030a026a003c0071135000e231800f000605f4332813f02f605dc0c38169046e01340a98485099d000e231800f0006007c071402183aa0182001c463001e010c09f817b031e004c01e8425059a000c3ff80c511ae06340b4813b013e106c01783e080271ae4071400f8042003c2318013004e0bac025402188c6003c0098021007a05140a5813f035a03a41ea8439076a00ec07a8460807704fc05a80b108220a6c3174021821e030a009c4630132003c0098021007600f2010c00f0026008401dc47f148e15fc0498a3280431e6c155803f02ee23cc1a6847702ee2734035813b019e02bc42a80a88027003c0098463007600840288177008e0bac55884c502a900ee010803b025a28ca01dc021027e05dc08e80a501d20f5414d803b015a014a01dc125087218b2010c03d004204b4155803f02ee00ec06d802f04620d44479403b82ee00f409f80b3013d008601e813f02ee02cc0524013801e0514009889b032a21240e180468027003c00981ad027e052c07481450afe09cc085803c8027003c0d6813f029603a4085803d028a06b409f814b01d20f54028811d008e01c2007c463001e053c01d801300ce20bc44d8a0f016a2d8c087802080cf00e4182804500ce1d6440e87c9020620b2033c305141e011601e804500d9004e01d814f001e))) (q (q (ReplayFast.packedGroup 4 0x11340e3804a800f00042de8823003a025a001c463000e000c0058011021e28bc3c5843b01de00a2008c5e50f36202c05e830511b201b441182e30121002e00282cc800f001c00189f1060a053a003c463000611fc3cd880b017a0c14002806d11b2017c411400588c6002a001c463000603fc002800b059a009c0008177043a0e02002c00709b9000e1e38463000608e4005801102fe002c19f8899007e00040f682e9000a208a008c815006200040f687fd05d2001610e80f68007118c008800304720cfc002804f0fad002e06c80a2800708e419f804f0fae00040058239002a0b3429b8635067e017432a85bd17021a2c09c80030afe0e82001c00d01ba09e41148499026a000a00ac161002d004623180010f8e01a43aa8239067e028c002805d04f2037416687fd170216f429b830d06320c6c134857f00ae03e400c81010ea1003e0bb808101b2045404d800f06c9001e07f806902160b94083400580d209e406e82e303fe2dac0eb832501720792001c00d10aa001c30e862b000a000a006c0dd00d202bc0c94005884e03b417c80110009001e06e8069023a03a4052807d01da1daa001c6230c56020c03a4001800213c40b68003000211dc2784003800e0004001814d025a265c09f817b002605a409e81890212101c0ac40078002) (ReplayFast.packedGroup 3 0x296c0ef80a100761d243c88069001a047402c8411085200443d286910cf62e742bf842d00ed004601b8062801700240028177015500260018007007a00ac004828100ca28bc001800700460024015803d050204640058449000218d43c8874900ca14dc0818b29059e004457f871d0e0210e41c4401180022bfc38e86f70de608840ae83a9059601e406386d70525002e003800900560b3401d8005006e0204204800b01b217fc09a813701ce0162005c0370102036420480c102e20444064400780061642002c055000700ec00184630025000e1e38003000a118c01340058006001416680010b7a0cfc0bb8ab9000e)) (q (ReplayFast.packedGroup 1 0x1401e8a5b03be028401d8009001611fc00686790ca60a6c02582eb025210b4007400d8006001c015846300ca00f4005847f001205dc1fc8119000a) (ReplayFast.packedGroup 0 0xc00080070056118c1fc811900ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2459388 : (runProg 6 (evenMask 217) (s2459388,get4 s2459388 0) p2459388).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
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
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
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
  intro h22 h28 h44 h58 h60 h64 h76 h93 h94 h106 h122 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2459388 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4020,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1019,Z2050,Z2907⟩,⟨⟨(R u71 Z331 71),(R Z4115 u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1223,Z2349,(R (R Z3207 u94 94) u122 122)⟩,⟨(R u93 Z637 93),Z1513,(R (R Z2565 u58 58) u178 178),Z3599⟩,⟨(R u65 Z843 65),Z1757,Z2754,Z3937⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4038,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1115,(R u44 Z2179 44),(R u121 Z2938 121)⟩,⟨⟨Z387,Z4141,Z387,Z387⟩,(R u121 (R u93 Z1274 93) 121),Z2388,Z3260⟩,⟨Z696,(R u93 Z1582 93),Z2636,Z3668⟩,⟨Z891,(R Z1866 u108 108),Z2791,(R Z3954 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4072,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1149 7),(R u60 (R u44 Z2231 44) 60),(R u57 Z3014 57)⟩,⟨⟨Z456,Z4163,Z456,Z456⟩,Z1341,Z2450,(R Z3315 u124 124)⟩,⟨(R u71 Z740 71),Z1608,(R u60 Z2658 60),Z3824⟩,⟨Z914,(R u37 Z1907 37),Z2815,Z3978⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4093,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1199,(R u101 Z2313 101),(R u121 Z3136 121)⟩,⟨Z515,Z1422,(R u57 Z2493 57),Z3386⟩,⟨Z777,(R u37 (R u1 Z1672 1) 37),Z2685,Z3914⟩,⟨Z961,(R u37 (R u7 Z1962 7) 37),Z2857,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4024,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R (R Z1044 u5 5) u22 22) u29 29),Z2054,Z2911⟩,⟨⟨(R u7 Z340 7),Z4125,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1227,Z2365,Z3225⟩,⟨Z652,(R (R Z1524 u22 22) u29 29),(R Z2589 u122 122),Z3604⟩,⟨(R u65 Z856 65),Z1787,Z2765,(R (R Z3941 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4044,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1124 u94 94),(R Z2217 u108 108),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z421 65),Z4147,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u121 (R u93 Z1280 93) 121),Z2404,Z3292⟩,⟨(R Z703 u94 94),Z1586,Z2645,Z3691⟩,⟨Z897,(R u37 (R Z1888 u5 5) 37),Z2795,(R Z3959 u76 76)⟩⟩,⟨⟨⟨Z141,Z4077,Z141,Z141⟩,(R u71 Z1165 71),(R u60 (R u44 Z2237 44) 60),(R u121 Z3038 121)⟩,⟨Z462,(R (R Z1364 u28 28) u155 155),Z2469,Z3319⟩,⟨(R u71 Z748 71),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u60 Z2662 60),(R Z3895 u76 76)⟩,⟨Z926,(R u37 Z1911 37),Z2830,Z3982⟩⟩,⟨⟨⟨Z287,Z4099,Z287,Z287⟩,(R Z1203 u22 22),(R u101 Z2322 101),(R u121 Z3143 121)⟩,⟨(R Z541 u76 76),(R (R Z1444 u76 76) u124 124),(R u121 Z2516 121),Z3425⟩,⟨Z788,(R u101 (R u65 Z1703 65) 101),(R Z2697 u124 124),(R Z3921 u106 106)⟩,⟨Z968,(R u101 (R u71 Z1988 71) 101),Z2866,(R Z4002 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4028,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u93 Z1058 93),(R u121 Z2102 121),(R u57 Z2923 57)⟩,⟨⟨(R u7 Z344 7),(R Z4132 u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u57 Z1244 57),Z2375,(R (R Z3235 u64 64) u191 191)⟩,⟨(R Z674 u142 142),Z1559,(R Z2593 u122 122),Z3644⟩,⟨Z868,Z1814,(R Z2778 u22 22),(R Z3946 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4049,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1128 u94 94),(R Z2221 u108 108),Z2999⟩,⟨⟨Z436,Z4152,Z436,Z436⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2415,Z3299⟩,⟨(R u7 Z713 7),(R u93 Z1591 93),(R u60 Z2649 60),Z3753⟩,⟨Z903,(R u101 Z1892 101),Z2799,Z3967⟩⟩,⟨⟨⟨Z161,Z4083,Z161,Z161⟩,(R u71 Z1172 71),(R u60 (R u44 Z2242 44) 60),(R Z3050 u124 124)⟩,⟨(R (R Z489 u76 76) u106 106),Z1374,(R Z2482 u108 108),Z3325⟩,⟨Z758,Z1650,Z2666,Z3900⟩,⟨Z943,(R u101 Z1934 101),Z2837,Z3987⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4105 u106 106),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1212,Z2335,Z3158⟩,⟨(R u44 Z559 44),(R u93 Z1487 93),(R u121 Z2529 121),Z3488⟩,⟨Z800,Z1726,(R Z2722 u181 181),Z3926⟩,⟨Z973,Z2011,(R (R Z2881 u64 64) u184 184),(R Z4010 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4033,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1106,Z2135,(R u57 Z2928 57)⟩,⟨⟨(R u71 Z366 71),(R Z4136 u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u121 Z1265 121),(R Z2380 u106 106),Z3254⟩,⟨Z683,Z1571,(R Z2618 u179 179),Z3661⟩,⟨Z880,Z1847,Z2784,(R Z3950 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4068,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1137 7),(R u60 (R u44 Z2226 44) 60),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z450,Z4157,Z450,Z450⟩,(R (R Z1336 u94 94) u122 122),Z2432,Z3306⟩,⟨(R u7 Z725 7),Z1597,Z2654,Z3816⟩,⟨Z907,(R u101 Z1901 101),Z2808,Z3973⟩⟩,⟨⟨⟨Z180,Z4089,Z180,Z180⟩,Z1182,(R u101 Z2304 101),(R u57 Z3111 57)⟩,⟨Z496,Z1391,(R Z2486 u108 108),Z3353⟩,⟨Z770,(R Z1656 u94 94),Z2677,Z3905⟩,⟨Z950,(R u101 Z1939 101),Z2850,Z3991⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4110,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1219,Z2345,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R (R Z625 u5 5) u29 29),(R (R u93 Z1496 93) u94 94),Z2548,Z3505⟩,⟨(R u1 Z814 1),Z1734,(R u101 Z2742 101),Z3931⟩,⟨(R (R Z996 u28 28) u148 148),Z2031,Z2887,(R Z4015 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4021,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1020,Z2051,Z2908⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4118,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1224,Z2351,(R (R Z3209 u94 94) u122 122)⟩,⟨(R u93 Z641 93),Z1516,(R (R Z2567 u58 58) u178 178),Z3601⟩,⟨(R u65 Z847 65),(R Z1760 u106 106),Z2755,Z3938⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4041 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1118,Z2188,(R u121 Z2939 121)⟩,⟨⟨(R u1 Z389 1),Z4142,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u121 Z1276 121),Z2392,Z3261⟩,⟨(R Z699 u94 94),(R u93 Z1583 93),Z2641,Z3670⟩,⟨Z892,(R Z1869 u108 108),Z2792,(R Z3955 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4073,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1158 71),(R u60 (R u44 Z2233 44) 60),(R u57 Z3015 57)⟩,⟨⟨Z457,Z4164,Z457,Z457⟩,Z1355,Z2463,(R Z3316 u124 124)⟩,⟨(R u71 Z742 71),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2659,Z3854⟩,⟨Z917,(R u37 Z1908 37),Z2817,Z3979⟩⟩,⟨⟨⟨Z247,Z4094,Z247,Z247⟩,Z1200,(R u101 Z2316 101),(R u121 Z3137 121)⟩,⟨Z535,Z1425,(R u57 Z2497 57),Z3388⟩,⟨Z778,(R u37 (R u1 Z1678 1) 37),Z2686,Z3915⟩,⟨Z964,(R u37 (R u7 Z1971 7) 37),Z2858,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4025 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R (R Z1047 u5 5) u22 22) u29 29),Z2055,(R u57 Z2919 57)⟩,⟨⟨(R u7 Z341 7),Z4128,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1228,Z2369,(R (R Z3232 u64 64) u191 191)⟩,⟨Z668,(R (R Z1525 u22 22) u29 29),Z2590,Z3613⟩,⟨Z859,Z1791,Z2767,(R Z3942 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4045,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1125,(R Z2218 u108 108),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z422 65),Z4148,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1288,Z2409,Z3293⟩,⟨(R Z704 u94 94),Z1588,Z2646,Z3696⟩,⟨Z899,(R u101 Z1889 101),Z2796,(R Z3961 u22 22)⟩⟩,⟨⟨⟨Z153,Z4078,Z153,Z153⟩,(R u71 Z1167 71),(R u44 Z2238 44),(R u121 Z3039 121)⟩,⟨Z472,(R (R Z1365 u28 28) u155 155),Z2470,Z3321⟩,⟨(R u71 Z749 71),Z1638,Z2663,(R Z3896 u76 76)⟩,⟨Z935,(R u37 Z1913 37),Z2832,Z3984⟩⟩,⟨⟨⟨Z289,Z4100,Z289,Z289⟩,(R Z1205 u22 22),Z2325,(R u121 (R u93 Z3144 93) 121)⟩,⟨Z548,(R (R Z1445 u76 76) u124 124),(R u121 Z2519 121),Z3427⟩,⟨Z794,(R u101 (R u65 Z1704 65) 101),(R Z2699 u124 124),(R Z3922 u106 106)⟩,⟨Z969,(R u101 (R u71 Z1997 71) 101),Z2869,(R Z4004 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4029,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1072 u69 69),(R u121 Z2106 121),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z362 71),(R Z4133 u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u57 Z1245 57),(R Z2376 u106 106),(R (R Z3236 u64 64) u191 191)⟩,⟨Z679,Z1560,Z2594,Z3645⟩,⟨Z873,Z1818,Z2780,(R Z3947 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4065,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1129,Z2222,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z440,Z4153,Z440,Z440⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2418,Z3300⟩,⟨(R u7 Z714 7),(R u93 Z1592 93),Z2650,Z3754⟩,⟨Z904,(R u101 Z1895 101),Z2800,Z3970⟩⟩,⟨⟨⟨Z162,(R Z4085 u106 106),Z162,Z162⟩,(R u71 Z1174 71),(R u60 (R u44 Z2243 44) 60),Z3105⟩,⟨(R (R Z490 u76 76) u106 106),Z1388,(R Z2483 u108 108),Z3327⟩,⟨Z761,(R Z1653 u94 94),(R u60 Z2667 60),(R Z3902 u22 22)⟩,⟨Z945,(R u101 Z1936 101),Z2839,Z3988⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4106,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1213,Z2336,Z3178⟩,⟨(R u44 Z564 44),(R u93 Z1489 93),(R u121 Z2532 121),Z3491⟩,⟨Z804,Z1728,(R u101 Z2729 101),Z3927⟩,⟨(R (R Z992 u28 28) u148 148),Z2025,(R (R Z2884 u64 64) u184 184),(R Z4011 u22 22)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4035,Z35,Z35⟩,Z1108,(R (R Z2142 u58 58) u170 170),(R u121 Z2935 121)⟩,⟨⟨(R u71 Z368 71),(R Z4138 u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u121 (R u93 Z1268 93) 121),(R Z2381 u106 106),Z3257⟩,⟨Z685,Z1572,(R Z2619 u179 179),Z3663⟩,⟨Z884,Z1850,Z2786,(R (R Z3951 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4069,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1139 7),(R u44 Z2227 44),(R u57 Z3010 57)⟩,⟨⟨Z452,Z4158,Z452,Z452⟩,(R (R Z1337 u94 94) u122 122),Z2434,Z3310⟩,⟨(R u71 Z733 71),Z1598,(R u60 Z2655 60),Z3820⟩,⟨Z908,(R u101 (R Z1904 u69 69) 101),Z2810,Z3974⟩⟩,⟨⟨⟨Z183,Z4090,Z183,Z183⟩,Z1187,(R u101 Z2307 101),(R u57 Z3116 57)⟩,⟨Z499,Z1392,(R Z2487 u108 108),Z3382⟩,⟨Z772,Z1657,Z2679,Z3906⟩,⟨Z952,(R u101 Z1940 101),Z2853,Z3992⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4112,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1220,Z2346,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u93 Z628 93),(R (R u93 Z1497 93) u94 94),Z2554,Z3506⟩,⟨(R u1 Z817 1),Z1750,(R u101 Z2745 101),Z3932⟩,⟨Z1001,Z2033,Z2888,(R Z4016 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4022,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1021,Z2052,Z2909⟩,⟨⟨Z334,Z4120,Z334,Z334⟩,Z1225,Z2358,(R (R Z3210 u94 94) u122 122)⟩,⟨(R u93 Z644 93),Z1519,Z2579,Z3602⟩,⟨(R u65 Z849 65),(R Z1762 u106 106),Z2758,(R Z3939 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4042,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1121,Z2207,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z415 65),Z4145,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u121 Z1277 121),Z2394,Z3262⟩,⟨(R Z701 u94 94),Z1584,Z2642,Z3689⟩,⟨Z894,(R Z1870 u108 108),Z2793,(R Z3956 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4074,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1161 71),(R u60 (R u44 Z2235 44) 60),(R u121 Z3036 121)⟩,⟨⟨Z459,Z4167,Z459,Z459⟩,(R (R Z1362 u28 28) u155 155),Z2464,Z3317⟩,⟨(R u71 Z745 71),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2660,Z3866⟩,⟨Z919,(R u37 Z1909 37),Z2824,(R Z3980 u22 22)⟩⟩,⟨⟨⟨Z284,Z4095,Z284,Z284⟩,Z1201,(R u101 Z2317 101),(R u121 (R u93 Z3138 93) 121)⟩,⟨Z538,Z1431,(R u57 Z2499 57),Z3390⟩,⟨Z780,(R u101 (R u65 Z1692 65) 101),Z2689,Z3916⟩,⟨Z966,(R u37 (R u7 Z1973 7) 37),Z2859,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4026,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u93 Z1051 93),Z2056,(R u57 Z2920 57)⟩,⟨⟨(R u7 Z342 7),Z4129,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1233,Z2370,(R (R Z3233 u64 64) u191 191)⟩,⟨Z671,Z1553,(R Z2591 u122 122),Z3632⟩,⟨Z864,Z1799,Z2770,(R Z3943 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4046,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1126 u94 94),(R Z2219 u108 108),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z424 65),Z4149,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1305,Z2411,Z3294⟩,⟨Z705,Z1589,Z2647,Z3746⟩,⟨Z901,(R u101 Z1890 101),Z2797,Z3963⟩⟩,⟨⟨⟨Z155,Z4079,Z155,Z155⟩,(R u71 Z1169 71),(R u60 (R u44 Z2239 44) 60),(R u121 Z3040 121)⟩,⟨Z483,(R (R Z1366 u28 28) u155 155),Z2471,Z3322⟩,⟨(R u71 Z751 71),Z1639,(R u60 Z2664 60),Z3898⟩,⟨Z938,(R u101 Z1932 101),Z2833,Z3985⟩⟩,⟨⟨⟨Z290,Z4101,Z290,Z290⟩,Z1209,Z2329,(R u121 (R u93 Z3149 93) 121)⟩,⟨Z551,(R (R Z1446 u76 76) u124 124),(R u121 Z2523 121),Z3446⟩,⟨Z798,Z1712,Z2700,Z3924⟩,⟨Z970,(R u101 (R u71 Z1999 71) 101),Z2875,(R (R Z4008 u22 22) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4030,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1103,(R u121 Z2109 121),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z363 71),(R Z4134 u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u57 Z1250 57),(R Z2377 u106 106),Z3245⟩,⟨Z680,Z1562,(R Z2615 u179 179),Z3649⟩,⟨Z878,Z1831,Z2781,(R Z3948 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4066,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u7 Z1132 7),(R u44 Z2224 44),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z443,Z4154,Z443,Z443⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2420,Z3304⟩,⟨(R u7 Z722 7),(R u93 Z1594 93),Z2651,Z3756⟩,⟨Z905,(R u101 Z1898 101),Z2806,(R Z3971 u106 106)⟩⟩,⟨⟨⟨Z163,(R Z4086 u106 106),Z163,Z163⟩,(R u71 Z1175 71),Z2276,(R u57 Z3106 57)⟩,⟨(R (R Z492 u76 76) u106 106),Z1389,(R Z2484 u108 108),Z3328⟩,⟨Z764,(R Z1654 u94 94),Z2674,Z3903⟩,⟨Z947,(R u101 Z1937 101),Z2841,Z3989⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4107,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1215,Z2339,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R Z567 u28 28) u140 140),(R (R u93 Z1494 93) u94 94),Z2537,Z3500⟩,⟨(R Z806 u76 76),Z1729,(R u101 Z2732 101),Z3928⟩,⟨(R (R Z994 u28 28) u148 148),Z2028,(R (R Z2885 u64 64) u184 184),(R Z4012 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4036,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1109,Z2170,(R u121 Z2936 121)⟩,⟨⟨(R u71 Z370 71),(R Z4139 u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u121 Z1270 121),Z2382,Z3258⟩,⟨Z687,(R u93 Z1580 93),Z2623,Z3665⟩,⟨(R Z885 u22 22),Z1854,Z2788,(R Z3952 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4070 u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1146 7),(R u60 (R u44 Z2229 44) 60),(R u57 Z3011 57)⟩,⟨⟨Z453,Z4160,Z453,Z453⟩,(R (R Z1339 u94 94) u122 122),Z2435,(R Z3312 u124 124)⟩,⟨(R u71 Z736 71),Z1604,(R u60 Z2656 60),Z3821⟩,⟨Z909,Z1905,Z2811,Z3975⟩⟩,⟨⟨⟨Z186,Z4091,Z186,Z186⟩,Z1189,(R u101 Z2310 101),(R u57 Z3117 57)⟩,⟨Z503,Z1393,Z2488,Z3384⟩,⟨Z774,(R Z1658 u94 94),Z2680,Z3909⟩,⟨Z956,(R u101 Z1941 101),Z2855,Z3993⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4113,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1221,Z2347,(R Z3205 u122 122)⟩,⟨(R u93 Z631 93),(R (R u93 Z1498 93) u94 94),(R (R Z2562 u58 58) u178 178),Z3522⟩,⟨(R Z833 u145 145),Z1751,Z2748,Z3935⟩,⟨Z1016,Z2048,Z2889,Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4023,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1022,Z2053,Z2910⟩,⟨⟨(R u7 Z339 7),Z4124,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1226,Z2359,Z3211⟩,⟨(R Z647 u69 69),(R (R Z1521 u22 22) u29 29),(R Z2588 u122 122),Z3603⟩,⟨(R u65 Z851 65),Z1765,Z2764,(R Z3940 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4043,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1123 u94 94),Z2214,(R u121 Z2941 121)⟩,⟨⟨(R u65 Z418 65),Z4146,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u121 (R u93 Z1279 93) 121),Z2401,Z3263⟩,⟨(R Z702 u94 94),Z1585,Z2644,Z3690⟩,⟨Z895,(R u37 Z1882 37),Z2794,(R Z3958 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4075,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1163 71),(R u44 Z2236 44),(R u121 Z3037 121)⟩,⟨Z460,(R (R Z1363 u28 28) u155 155),Z2465,Z3318⟩,⟨(R u71 Z746 71),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u60 Z2661 60),Z3868⟩,⟨Z922,(R u37 Z1910 37),Z2829,Z3981⟩⟩,⟨⟨⟨Z285,Z4096,Z285,Z285⟩,Z1202,(R u101 Z2320 101),(R u121 Z3142 121)⟩,⟨(R Z540 u76 76),(R (R Z1443 u76 76) u124 124),(R u57 Z2503 57),Z3412⟩,⟨Z787,(R u101 (R u65 Z1698 65) 101),Z2692,Z3920⟩,⟨Z967,(R u37 (R u7 Z1974 7) 37),Z2863,(R Z4000 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4027,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u93 Z1054 93),Z2057,(R u57 Z2922 57)⟩,⟨⟨(R u7 Z343 7),Z4131,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u57 Z1239 57),Z2371,(R (R Z3234 u64 64) u191 191)⟩,⟨(R Z673 u142 142),Z1558,(R Z2592 u122 122),Z3635⟩,⟨Z866,Z1813,(R Z2776 u22 22),(R Z3945 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4048,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1127 u94 94),(R Z2220 u108 108),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u65 Z431 65),Z4151,(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2414,Z3298⟩,⟨(R u7 Z710 7),(R u93 Z1590 93),Z2648,Z3752⟩,⟨Z902,(R u101 Z1891 101),Z2798,Z3965⟩⟩,⟨⟨⟨Z158,Z4080,Z158,Z158⟩,(R u71 Z1171 71),(R u44 Z2241 44),(R u121 Z3041 121)⟩,⟨(R (R Z488 u76 76) u106 106),Z1372,Z2475,Z3324⟩,⟨Z754,Z1649,(R u60 Z2665 60),Z3899⟩,⟨Z940,(R u101 Z1933 101),Z2834,Z3986⟩⟩,⟨⟨⟨Z293,Z4102,Z293,Z293⟩,Z1210,Z2332,(R u121 (R u93 Z3150 93) 121)⟩,⟨(R u44 Z553 44),(R u93 Z1484 93),(R u121 Z2525 121),Z3469⟩,⟨Z799,Z1724,(R u37 Z2703 37),Z3925⟩,⟨Z971,(R u101 (R u71 Z2000 71) 101),(R (R Z2880 u64 64) u184 184),(R Z4009 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4032,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1105,(R Z2112 u106 106),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z365 71),(R Z4135 u106 106),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u57 Z1251 57),(R Z2378 u106 106),Z3247⟩,⟨Z682,Z1563,(R Z2616 u179 179),Z3651⟩,⟨Z879,(R Z1841 u164 164),Z2783,(R Z3949 u76 76)⟩⟩,⟨⟨⟨Z87,Z4067,Z87,Z87⟩,(R u7 Z1135 7),(R u44 Z2225 44),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z446,Z4156,Z446,Z446⟩,Z1328,Z2430,Z3305⟩,⟨(R u7 Z723 7),(R u93 Z1595 93),(R u60 Z2652 60),Z3757⟩,⟨Z906,(R u101 Z1899 101),Z2807,Z3972⟩⟩,⟨⟨⟨Z179,Z4088,Z179,Z179⟩,Z1177,(R u37 Z2278 37),(R u57 Z3110 57)⟩,⟨Z493,Z1390,Z2485,Z3351⟩,⟨Z768,(R Z1655 u94 94),Z2676,Z3904⟩,⟨Z948,(R u101 Z1938 101),Z2843,(R Z3990 u106 106)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4108,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1217,Z2341,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z599,(R (R u93 Z1495 93) u94 94),Z2541,Z3501⟩,⟨Z811,Z1732,(R u101 Z2736 101),Z3930⟩,⟨(R (R Z995 u28 28) u148 148),Z2030,Z2886,(R Z4013 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4037,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1112,(R u44 Z2175 44),(R u121 Z2937 121)⟩,⟨⟨Z386,Z4140,Z386,Z386⟩,(R u121 Z1271 121),Z2385,Z3259⟩,⟨Z691,(R u93 Z1581 93),Z2633,Z3666⟩,⟨(R Z887 u22 22),(R Z1865 u108 108),Z2790,(R Z3953 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4071,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1148 7),(R u44 Z2230 44),(R u57 Z3012 57)⟩,⟨⟨Z454,Z4161,Z454,Z454⟩,(R (R Z1340 u94 94) u122 122),Z2444,(R Z3313 u124 124)⟩,⟨(R u71 Z739 71),Z1606,Z2657,Z3823⟩,⟨Z910,(R u37 Z1906 37),Z2813,Z3976⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4092,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1191,(R u101 Z2311 101),(R u121 Z3132 121)⟩,⟨Z512,Z1421,(R u57 Z2490 57),Z3385⟩,⟨Z775,(R u37 (R u1 Z1666 1) 37),Z2683,Z3910⟩,⟨Z958,Z1957,Z2856,Z3994⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z4114 u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1222,Z2348,(R (R Z3206 u94 94) u122 122)⟩,⟨(R u93 Z635 93),Z1512,(R (R Z2563 u58 58) u178 178),Z3545⟩,⟨(R u65 Z840 65),Z1754,Z2753,Z3936⟩,⟨Z1018,Z2049,Z2906,Z4019⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2459388 ok2459388)
