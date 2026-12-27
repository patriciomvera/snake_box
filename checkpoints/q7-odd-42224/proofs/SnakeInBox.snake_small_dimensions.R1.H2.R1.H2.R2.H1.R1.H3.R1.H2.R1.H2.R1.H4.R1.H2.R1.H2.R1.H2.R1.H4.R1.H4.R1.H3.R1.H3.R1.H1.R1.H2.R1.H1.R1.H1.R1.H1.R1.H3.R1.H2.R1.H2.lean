import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2480234 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139650057355316) (lf 155653) (lf 155653)) (lf 127005875298467) (lf 1925327) (lf 132506789224625)) (node (node (lf 927837191354318982) (lf 16107962480) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040583343) (lf 1794139) (lf 1153060609606910172)) (node (lf 101715631349911) (lf 531458844581576726) (lf 15772459235) (lf 3195173)) (node (lf 123705863938193) (lf 140200551833775) (lf 15906726059) (lf 1753240))) (node (node (node (lf 4630814725) (lf 13893107776) (lf 4630814725) (lf 4630814725)) (lf 128104984289447) (lf 13758931085) (lf 2056439)) (node (lf 1204243) (lf 132503030849705) (lf 6241869853) (lf 9445881521099734106334)) (node (lf 119857237680274) (lf 101717107974297) (lf 1892455) (lf 3244363)) (node (lf 11476983971) (lf 141300197695665) (lf 139104127639781) (lf 14362574876))) (node (node (node (lf 145136608681988) (lf 16913031292) (lf 145136608681988) (lf 145136608681988)) (lf 129204361732267) (lf 132505178579145) (lf 8523800631)) (node (lf 3556941843) (lf 3691421747) (lf 123710025195735) (lf 1157564759124345056)) (node (lf 2214846491) (lf 4362575925) (lf 62129454243941) (lf 3342703)) (node (lf 99517413499043) (lf 112713432342661) (lf 62129856929895) (lf 15033761832))) (node (node (node (lf 112711552966797) (lf 15435874383) (lf 112711552966797) (lf 112711552966797)) (lf 4228259887) (lf 14698569875) (lf 17114833147)) (node (lf 152834129715218) (lf 33538661834773) (lf 123709890896033) (lf 3162383)) (node (lf 14966841503) (lf 35738356211743) (lf 132506789388489) (lf 1835143)) (node (lf 8412526040113757855876) (lf 114912455614601) (lf 9372026984762365821102) (lf 15436447846)))) (node (node (node (node (lf 1204357) (lf 12214460470) (lf 1204357) (lf 1204357)) (lf 8486322024707295297670) (lf 1053962173398220994) (lf 9445818464107209818288)) (node (node (lf 5435957257) (lf 131956697071716) (lf 5435957257) (lf 5435957257)) (lf 62125695688745) (lf 6376087579) (lf 140754468831452)) (node (lf 6789122479188201341064) (lf 105015642841255) (lf 1876069) (lf 3309863)) (node (lf 123708011454617) (lf 1144019871287656606) (lf 62129722712165) (lf 16107372656))) (node (node (node (lf 10000375941) (lf 126456722931776) (lf 10000375941) (lf 10000375941)) (lf 128105521160357) (lf 1695823) (lf 2056419)) (node (lf 1812127763) (lf 132503030833321) (lf 68725718491165) (lf 9445881518900173848766)) (node (lf 51129505521691) (lf 106115288703145) (lf 4353900032388126785574) (lf 3342673)) (node (lf 29139809902627) (lf 1153027620231119008) (lf 132507057823949) (lf 131951865233436))) (node (node (node (lf 92919001325701) (lf 1753288) (lf 92919001325701) (lf 92919001325701)) (lf 97318390243469) (lf 132505178579089) (lf 17114783927)) (node (lf 86321931657363) (lf 450611) (lf 140202833862815) (lf 3162371)) (node (lf 2080595991) (lf 8389107765) (lf 62129454243881) (lf 1245319)) (node (lf 95119098552453) (lf 918844288368394372) (lf 69826438324327) (lf 138549740404776))) (node (node (node (lf 647185) (lf 16912449615) (lf 647185) (lf 647185)) (lf 4228243495) (lf 5570600981) (lf 17114816731)) (node (lf 118208171548823) (lf 29140413874196) (lf 1153045214564941984) (lf 3293455)) (node (lf 35736342732817) (lf 4228309039) (lf 1080992019110461640) (lf 16912539772)) (node (lf 56628003282983) (lf 8560226109437932765320) (lf 62129856913457) (lf 100067638165556)))) (node (node (node (node (lf 1335431) (lf 125356540198966) (lf 1335431) (lf 1335431)) (lf 468400752277372964) (lf 6241755205) (lf 974947)) (node (node (lf 10805715085) (lf 138553901154406) (lf 10805715085) (lf 10805715085)) (lf 62125695639569) (lf 14832853147) (lf 572024230805094462)) (node (lf 828750302635278472) (lf 7010591510958326464662) (lf 468429893160960036) (lf 3326251)) (node (lf 2885984291) (lf 35738356260913) (lf 68727060930637) (lf 11544002588))) (node (node (node (lf 13221666949) (lf 1638595) (lf 13221666949) (lf 13221666949)) (lf 8560118009301034123428) (lf 909391) (lf 1859763)) (node (lf 10403094675) (lf 106114751733905) (lf 139103322218701) (lf 141304359002305)) (node (lf 121506572181645) (lf 864792845495992488) (lf 131407143297191) (lf 3342687)) (node (lf 55528894308389) (lf 1614019) (lf 132507057627309) (lf 98967321215016))) (node (node (node (lf 110511187435657) (lf 16913072252) (lf 110511187435657) (lf 110511187435657)) (lf 1062946280693907620) (lf 132506252353681) (lf 2056315)) (node (lf 99516339658901) (lf 417811) (lf 9371954918371161129118) (lf 3252619)) (node (lf 10805829787) (lf 68723839311901) (lf 7047258153) (lf 12080701492)) (node (lf 125905424130181) (lf 127008023060679) (lf 140203907735787) (lf 12886310976))) (node (node (node (lf 1302673) (lf 1835222) (lf 1302673) (lf 1302673)) (lf 11879702695) (lf 6241689621) (lf 68727664902236)) (node (lf 118209782210711) (lf 101167217918116) (lf 1859683) (lf 3277079)) (node (lf 123705863954589) (lf 8523341855) (lf 1080992018976014504) (lf 1409176)) (node (lf 10847144912193109418018) (lf 647245) (lf 508966138500743216) (lf 12080242740)))) (node (node (node (node (lf 873787397950718084) (lf 139650191573046) (lf 873787397950718084) (lf 873787397950718084)) (lf 97318121824421) (lf 15906513101) (lf 811091)) (node (node (lf 11879587985) (lf 139654889193596) (lf 11879587985) (lf 11879587985)) (lf 97318524526761) (lf 16846119067) (lf 141304358887647)) (node (lf 10404368998033204142098) (lf 9076653869361651826838) (lf 1062977070778040484) (lf 3227975)) (node (lf 11208532131) (lf 35738154827808) (lf 13429788191944845590604) (lf 13087506460))) (node (node (node (lf 1237127) (lf 1835203) (lf 1237127) (lf 1237127)) (lf 8560118009301034107016) (lf 1958095) (lf 1040503)) (node (lf 14161207443) (lf 8855234388183685070992) (lf 1008927827197264028) (lf 141304224686305)) (node (lf 990879889489084556) (lf 549473243426603050) (lf 9076843046387410583718) (lf 3309933)) (node (lf 10773348927598900822020) (lf 1613893) (lf 139104127393965) (lf 13423149096))) (node (node (node (lf 7379454313395251101828) (lf 1835087) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1062946280693858444) (lf 745555) (lf 1024123)) (node (lf 810731505810817156) (lf 12282388643) (lf 123710025212065) (lf 3326211)) (node (lf 10671579287) (lf 4362592303) (lf 128108608659625) (lf 1638535)) (node (lf 125906229436549) (lf 114912455614661) (lf 140203773485287) (lf 1695916))) (node (node (node (lf 1433735) (lf 16913186940) (lf 1433735) (lf 1433735)) (lf 12819226795) (lf 1108007568553951382) (lf 68726725247036)) (node (lf 88520954929301) (lf 101167217803412) (lf 7181492323) (lf 3178785)) (node (lf 88521223381137) (lf 106115691372703) (lf 7449960491) (lf 1597592)) (node (lf 100617059377319) (lf 1695949) (lf 132507192107185) (lf 125356405981236))))) (node (node (node (node (node (lf 286739) (lf 105565330604086) (lf 286739) (lf 286739)) (lf 127005875364007) (lf 1794243) (lf 9445818464107210014928)) (node (node (lf 1187857) (lf 16913268860) (lf 1187857) (lf 1187857)) (lf 8781505959783715651750) (lf 6376104027) (lf 140754468946156)) (node (lf 101715094462601) (lf 531454995955236886) (lf 15369789603) (lf 3227941)) (node (lf 123708011454621) (lf 140200551833759) (lf 16040943787) (lf 1835160))) (node (node (node (lf 10000343173) (lf 14362869824) (lf 10000343173) (lf 10000343173)) (lf 101716168335497) (lf 15906611405) (lf 2023651)) (node (lf 1543675923) (lf 132504104607919) (lf 68725718605853) (lf 9445881521099734106302)) (node (lf 119857371898002) (lf 106115288719529) (lf 61029808365639) (lf 3260747)) (node (lf 15235113123) (lf 141300197695649) (lf 130307900350637) (lf 15033663516))) (node (node (node (lf 84122371432581) (lf 17047249022) (lf 84122371432581) (lf 84122371432581)) (lf 129204227498147) (lf 114912724066449) (lf 7986798647)) (node (lf 29139004465157) (lf 434227) (lf 140202833862875) (lf 1157564759124345024)) (node (lf 2214846487) (lf 4362575901) (lf 7047274597) (lf 3252619)) (node (lf 125905692565667) (lf 125907571875973) (lf 69826572574827) (lf 125355600674856))) (node (node (node (lf 918820095555379332) (lf 15436734566) (lf 918820095555379332) (lf 918820095555379332)) (lf 7449485359) (lf 981902380672499858) (lf 16980599019)) (node (lf 100615582834835) (lf 33538661720085) (lf 141302345474209) (lf 3211535)) (node (lf 8191210140627843104918) (lf 69823350956087) (lf 132506789388457) (lf 15301927012)) (node (lf 1368103) (lf 128107132035269) (lf 9372022478413690945710) (lf 16107536496)))) (node (node (node (node (lf 1335429) (lf 13893025846) (lf 1335429) (lf 1335429)) (lf 1384489) (lf 1679437) (lf 9445818464106941382832)) (node (node (lf 3288604689) (lf 138553766936676) (lf 3288604689) (lf 3288604689)) (lf 62126769446959) (lf 14967087323) (lf 2089087)) (node (lf 720660063086346376) (lf 105015642841239) (lf 59930162520101) (lf 3326247)) (node (lf 123708011454609) (lf 1144019871287591070) (lf 68727060930667) (lf 16912679036))) (node (node (node (lf 11074117765) (lf 131954281152576) (lf 11074117765) (lf 11074117765)) (lf 128104447385737) (lf 663631) (lf 2056403)) (node (lf 5570256915) (lf 106114751766673) (lf 139103322218715) (lf 9408965512754617893054)) (node (lf 86322065875085) (lf 106115288703129) (lf 4353927054535982366758) (lf 3211615)) (node (lf 55528088969251) (lf 1153027620231053472) (lf 132507057823917) (lf 138548935098396))) (node (node (node (lf 110511187370117) (lf 1835208) (lf 110511187370117) (lf 110511187370117)) (lf 130304007577765) (lf 132506252353737) (lf 16577781975)) (node (lf 99516071190675) (lf 3691405347) (lf 140202699612375) (lf 3187075)) (node (lf 4228112407) (lf 8389107741) (lf 7047274537) (lf 10470088732)) (node (lf 125905692598437) (lf 1026932878448541828) (lf 69826438291503) (lf 139649252048936))) (node (node (node (lf 647199) (lf 16913129596) (lf 647199) (lf 647199)) (lf 7449468967) (lf 761925) (lf 1144052860663447770)) (node (lf 118209782161559) (lf 270245118056103956) (lf 9445746397716005126304) (lf 3326223)) (node (lf 1297054836638056464) (lf 4228309023) (lf 1080992019110461608) (lf 17046757502)) (node (lf 56628540153895) (lf 1044945627757707400) (lf 508967238281003088) (lf 105565196386356)))) (node (node (node (node (lf 1335443) (lf 126456051843126) (lf 1335443) (lf 1335443)) (lf 468396903785332744) (lf 7315628109) (lf 974899)) (node (node (lf 14026940557) (lf 139653412798566) (lf 14026940557) (lf 14026940557)) (lf 62126769446929) (lf 16846151899) (lf 572024230804963390)) (node (lf 828750302635262088) (lf 9076653869361651925158) (lf 486445941139210276) (lf 3178801)) (node (lf 6644080675) (lf 35738289143856) (lf 68726792429645) (lf 98966515908636))) (node (node (node (lf 13221798021) (lf 1597519) (lf 13221798021) (lf 13221798021)) (lf 8560081976655523119240) (lf 1712335) (lf 1728691)) (node (lf 14161191059) (lf 132504104607913) (lf 123709890863261) (lf 141304358904033)) (node (lf 720662262378037388) (lf 833265998702641304) (lf 9076870068535266394310) (lf 3309923)) (node (lf 55528088969221) (lf 1630403) (lf 139104127590605) (lf 100066832859176))) (node (node (node (lf 110512261177481) (lf 17047289982) (lf 110512261177481) (lf 110512261177481)) (lf 8707655931444491223180) (lf 8265082710607389065360) (lf 8523849851)) (node (lf 99516071190661) (lf 12282405043) (lf 9371950412022486253726) (lf 3260675)) (node (lf 10805829783) (lf 68723570810909) (lf 7584161833) (lf 12214919222)) (node (lf 99517413499013) (lf 7896134315035445444742) (lf 140203907735783) (lf 1597612))) (node (node (node (lf 1433745) (lf 15302574180) (lf 1433745) (lf 1433745)) (lf 12819243183) (lf 50583038361620) (lf 68727664902204)) (node (lf 6715326495144419672198) (lf 101167217918100) (lf 6913040483) (lf 3326231)) (node (lf 106113677910169) (lf 69823216672815) (lf 7449976939) (lf 12080840756)) (node (lf 96218610196643) (lf 745551) (lf 132507192107241) (lf 13893009460)))) (node (node (node (node (lf 1089541) (lf 13087801408) (lf 1089541) (lf 1089541)) (lf 92919941079177) (lf 14027432077) (lf 811059)) (node (lf 14027071633) (lf 106114751783085) (lf 9224371956933029675162) (lf 140204578693311)) (node (lf 87421711769747) (lf 9076653868811560468630) (lf 1044961022799544484) (lf 3342663)) (node (lf 11476967587) (lf 106115691389105) (lf 132507057873125) (lf 13423050780))) (node (node (node (lf 1368199) (lf 15302418532) (lf 1368199) (lf 1368199)) (lf 1400875) (lf 1712209) (lf 974951)) (node (lf 12013756563) (lf 8855301943827497320592) (lf 1135028616763637916) (lf 141304224686273)) (node (lf 990878240020267148) (lf 549473243426603034) (lf 9076870068535266164902) (lf 3211631)) (node (lf 95119098552483) (lf 6778626117) (lf 9298240007368016167116) (lf 11274936360))) (node (node (node (lf 95118293082253) (lf 1835215) (lf 95118293082253) (lf 95118293082253)) (lf 1433647) (lf 679955) (lf 8523833451)) (node (lf 810733704834072708) (lf 12282388627) (lf 141302345490641) (lf 3350935)) (node (lf 12819095707) (lf 4362592287) (lf 132506789404873) (lf 1105999)) (node (lf 6641602578041397330052) (lf 128106595147973) (lf 140203773485231) (lf 1753260))) (node (node (node (lf 1433759) (lf 17047404670) (lf 1433759) (lf 1433759)) (lf 16040452267) (lf 1108003719927611542) (lf 141304224768221)) (node (lf 84122774184073) (lf 1499191) (lf 6913024035) (lf 3244321)) (node (lf 106113677893785) (lf 140200686117047) (lf 7181459499) (lf 1638552)) (node (lf 127005338443943) (lf 1794253) (lf 141303419347177) (lf 126455917625396))))) (node (node (node (node (node (lf 141839281831940) (lf 13087719478) (lf 141839281831940) (lf 141839281831940)) (lf 6715398561535624495238) (lf 1925315) (lf 9445818464107210014896)) (node (node (lf 2214731785) (lf 17047486590) (lf 2214731785) (lf 2214731785)) (lf 1450033) (lf 6241869907) (lf 140754468946140)) (node (lf 101715631349909) (lf 531458844581478422) (lf 15772475619) (lf 3211559)) (node (lf 106113677861009) (lf 864796144030826654) (lf 9224444023324234498218) (lf 15302066276))) (node (node (node (lf 11074084997) (lf 15033958464) (lf 11074084997) (lf 11074084997)) (lf 97318121808009) (lf 14832738445) (lf 2023635)) (node (lf 1812111379) (lf 106114751766697) (lf 8389369933) (lf 9445881521099733975230)) (node (lf 1286173) (lf 106115288719513) (lf 4353927054535982596166) (lf 3293515)) (node (lf 8338730055520019054755) (lf 869299194036617376) (lf 139104127639725) (lf 125354795368476))) (node (node (node (lf 92918464454789) (lf 1638479) (lf 92918464454789) (lf 92918464454789)) (lf 128654538801323) (lf 132506252353741) (lf 17114783975)) (node (lf 3557007381) (lf 3557187619) (lf 140202833862871) (lf 1157564758318907584)) (node (lf 4228128799) (lf 8389140541) (lf 57731273498665) (lf 3187075)) (node (lf 125906229436579) (lf 125907840311429) (lf 69826572574823) (lf 126455112319016))) (node (node (node (lf 918828891648401540) (lf 16107044943) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228243499) (lf 6241804357) (lf 16980599003)) (node (lf 118207768879251) (lf 32988906012708) (lf 1153045214564942032) (lf 3244303)) (node (lf 1318945) (lf 69823350956079) (lf 128108474212521) (lf 15436144742)) (node (lf 30239321546787) (lf 1044949476249747652) (lf 1974385) (lf 16912842876)))) (node (node (node (node (lf 1597573) (lf 14362787894) (lf 1597573) (lf 1597573)) (lf 26940786663461) (lf 6241787981) (lf 9445818463007429755056)) (node (node (lf 5436088337) (lf 139653278580836) (lf 5436088337) (lf 5436088337)) (lf 35737416572945) (lf 14832853203) (lf 69826438225983)) (node (lf 828750302635278484) (lf 100617327796375) (lf 486445941139456068) (lf 3195179)) (node (lf 1335331) (lf 1144019320927797406) (lf 68726792478821) (lf 17046896766))) (node (node (node (lf 13221601413) (lf 138551351017536) (lf 13221601413) (lf 13221601413)) (lf 128105521225897) (lf 647239) (lf 2056371)) (node (lf 3025491222364862709779) (lf 132504104607917) (lf 123709890977949) (lf 141304359002353)) (node (lf 121506572230797) (lf 101716973658265) (lf 128108608643239) (lf 3277151)) (node (lf 55528894275619) (lf 9445602264933327044768) (lf 139104396091597) (lf 139648446742556))) (node (node (node (lf 110512261111941) (lf 15302459492) (lf 110512261111941) (lf 110512261111941)) (lf 130304007577741) (lf 123709085524113) (lf 16577781943)) (node (lf 99516339626131) (lf 3691405331) (lf 140202699612319) (lf 3195139)) (node (lf 6375596055) (lf 35738221977629) (lf 7584161893) (lf 11275395112)) (node (lf 99517145063557) (lf 1630279) (lf 110620845065368920025317422) (lf 12081004596))) (node (node (node (lf 647215) (lf 17046683727) (lf 647215) (lf 647215)) (lf 7449600047) (lf 761877) (lf 2072701)) (node (lf 100615985488019) (lf 32988905898004) (lf 1153045214564843680) (lf 3211543)) (node (lf 88521357631641) (lf 8523341879) (lf 1049465172316979368) (lf 10470227996)) (node (lf 10846928735012546469922) (lf 1044949476249747592) (lf 508967238281003056) (lf 13087703092)))) (node (node (node (node (lf 1597587) (lf 131953610063926) (lf 1597587) (lf 1597587)) (lf 468400752277372936) (lf 14027432133) (lf 1007715)) (node (node (lf 10805715081) (lf 138554572243056) (lf 10805715081) (lf 10805715081)) (lf 11215908654132681310224) (lf 14967070875) (lf 572024230268092478)) (node (lf 1269787) (lf 9076653869361651925142) (lf 130307497435301) (lf 3260721)) (node (lf 2886000675) (lf 35738289143840) (lf 13429734148749317144652) (lf 100066027552796))) (node (node (node (lf 7231862348606289805445) (lf 1695939) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8560118005452542083208) (lf 1695943) (lf 1126035161941164210)) (node (lf 10403111059) (lf 132503030800529) (lf 139103322218653) (lf 141304358904001)) (node (lf 8117288054694580748428) (lf 864792845495894168) (lf 9076870068535266394278) (lf 3178861)) (node (lf 55528894275589) (lf 1728707) (lf 139104127590573) (lf 105564391079976))) (node (node (node (lf 110512261243017) (lf 1753167) (lf 110512261243017) (lf 110512261243017)) (lf 1062946280693907596) (lf 8855378520966094717072) (lf 8389615723)) (node (lf 99516339626117) (lf 12148170915) (lf 123710025212113) (lf 3285391)) (node (lf 12819112095) (lf 1564735) (lf 132506789404901) (lf 12886007872)) (node (lf 125906229502117) (lf 8486430125394151096454) (lf 132507192058031) (lf 1638572))) (node (node (node (lf 1695889) (lf 15436791910) (lf 1695889) (lf 1695889)) (lf 16040468655) (lf 1108007568553951430) (lf 68727664771132)) (node (lf 7895918115861830975622) (lf 828761849185206420) (lf 7181475939) (lf 3244315)) (node (lf 123705863954585) (lf 69823216672799) (lf 7315742819) (lf 12215058486)) (node (lf 100616656707747) (lf 876623) (lf 141303419363565) (lf 14362771508)))) (node (node (node (node (lf 2483101701) (lf 13423345728) (lf 2483101701) (lf 2483101701)) (lf 128104447402149) (lf 14832738501) (lf 679987)) (node (lf 14027202705) (lf 132503030849709) (lf 1810525) (lf 140204310257855)) (node (lf 120407194837147) (lf 106115288719541) (lf 1062975421309026468) (lf 3162443)) (node (lf 12013838499) (lf 106115691389089) (lf 139104396091627) (lf 10469629980))) (node (node (node (lf 1630343) (lf 15436636262) (lf 1630343) (lf 1630343)) (lf 1342130966160039970) (lf 1513254010252525584) (lf 974903)) (node (lf 1220629) (lf 8855301943827497287824) (lf 1826911) (lf 141304224555201)) (node (lf 990879889489035404) (lf 549472143243821082) (lf 9076870067985174806694) (lf 3285391)) (node (lf 99517145063587) (lf 6778560517) (lf 8855504637150434525356) (lf 13892911144))) (node (node (node (lf 112711552868493) (lf 15301640271) (lf 112711552868493) (lf 112711552868493)) (lf 3288719403) (lf 14698602707) (lf 8523833435)) (node (lf 1237015) (lf 819754100241744018) (lf 123710025113761) (lf 3227913)) (node (lf 14966579355) (lf 8523358271) (lf 132506789404841) (lf 1695879)) (node (lf 8412526040113757855906) (lf 110514274869385) (lf 140203773452463) (lf 1835180))) (node (node (node (lf 1695903) (lf 15302656100) (lf 1695903) (lf 1695903)) (lf 12819226791) (lf 1108007568553853078) (lf 139105067180253)) (node (lf 101715094462613) (lf 279253416822489110) (lf 13060772241828668530722) (lf 3277089)) (node (lf 123705863938201) (lf 140200686117039) (lf 16040960235) (lf 1245263)) (node (lf 127005875314855) (lf 1925325) (lf 132507057856689) (lf 131953475846196))))) (node (node (node (node (node (lf 1106053) (lf 13423263798) (lf 1106053) (lf 1106053)) (lf 8486285992611741450374) (lf 1925339) (lf 8892402629997261095088)) (node (node (lf 3288473609) (lf 126459138850916) (lf 3288473609) (lf 3288473609)) (lf 35737416622121) (lf 6241869851) (lf 139105000063196)) (node (lf 101715094446217) (lf 105015777091751) (lf 15504007331) (lf 3227943)) (node (lf 123705863905425) (lf 1144019871287656622) (lf 1941613) (lf 15436284006))) (node (node (node (lf 13221568645) (lf 125357211287616) (lf 13221568645) (lf 13221568645)) (lf 101716168319113) (lf 15906480269) (lf 2023603)) (node (lf 5570207763) (lf 97318390276241) (lf 8389369885) (lf 9445881521099197104318)) (node (lf 18143888236565) (lf 101717107875993) (lf 4353927054535982596134) (lf 3342667)) (node (lf 1351717) (lf 1153027620231119024) (lf 139104396091621) (lf 126454307012636))) (node (node (node (lf 110510650499205) (lf 1695944) (lf 110510650499205) (lf 110510650499205)) (lf 128654538793122) (lf 123709085556881) (lf 17114783959)) (node (lf 3556941829) (lf 3557187603) (lf 123710025162911) (lf 1157563658807279808)) (node (lf 6375612447) (lf 4094074909) (lf 7584161895) (lf 3219847)) (node (lf 99517413531813) (lf 1026932878649893058) (lf 69826572574767) (lf 131952670539816))) (node (node (node (lf 385041) (lf 16107823216) (lf 385041) (lf 385041)) (lf 7449468971) (lf 6241804309) (lf 17114816747)) (node (lf 100615985504407) (lf 32988906012692) (lf 1013431976714698912) (lf 3260687)) (node (lf 35736342749213) (lf 69823350956063) (lf 132506789159081) (lf 16107233392)) (node (lf 30239724216359) (lf 936859236700815496) (lf 62129856946225) (lf 17047060606)))) (node (node (node (node (lf 1204359) (lf 15033876534) (lf 1204359) (lf 1204359)) (lf 57727649128487) (lf 7315529805) (lf 1007735)) (node (node (lf 5436219409) (lf 131956831289446) (lf 5436219409) (lf 5436219409)) (lf 62126769446953) (lf 16846135515) (lf 572024230805094494)) (node (lf 828746454143238280) (lf 105015642742935) (lf 486445941139456036) (lf 3309867)) (node (lf 2617548835) (lf 1581121) (lf 68727060930661) (lf 92369446043676))) (node (node (node (lf 11074183301) (lf 139650862661696) (lf 11074183301) (lf 11074183301)) (lf 6789194545579406164104) (lf 778319) (lf 1859795)) (node (lf 10134659219) (lf 132503030833297) (lf 139103053766813) (lf 141304359002337)) (node (lf 88521223348365) (lf 106115288604825) (lf 128108608413863) (lf 3318163)) (node (lf 29139809902597) (lf 1153027619828400288) (lf 139104396091565) (lf 11544100904))) (node (node (node (lf 92919001391241) (lf 16107765872) (lf 92919001391241) (lf 92919001391241)) (lf 792728653582860428) (lf 132505178546321) (lf 16577650871)) (node (lf 86321931657349) (lf 417827) (lf 140202699579551) (lf 3227907)) (node (lf 6375858207) (lf 68723839311925) (lf 62129454227497) (lf 1409159)) (node (lf 125906229469349) (lf 21878128711) (lf 132507192090855) (lf 12215222326))) (node (node (node (lf 1216014783430770704) (lf 17047347326) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 11879702699) (lf 565269) (lf 68727731888189)) (node (lf 118209782145171) (lf 101716973625493) (lf 1153045214430625952) (lf 3227927)) (node (lf 106113677910173) (lf 8523341871) (lf 1080992019110232232) (lf 11275534376)) (node (lf 10847144907794660253730) (lf 1044949476249731208) (lf 508967238012370992) (lf 13423247412)))) (node (node (node (node (lf 1597603) (lf 138550679928886) (lf 1597603) (lf 1597603)) (lf 468400752277356552) (lf 14832771277) (lf 1007667)) (node (node (lf 11879456905) (lf 139654083887216) (lf 11879456905) (lf 11879456905)) (lf 11216124826914795094032) (lf 14698569883) (lf 572022031244836926)) (node (lf 2080595987) (lf 9076626847213796245654) (lf 1062977070778040516) (lf 3350935)) (node (lf 6644097059) (lf 35738289045536) (lf 13429788193594314408012) (lf 105563585773596))) (node (node (node (lf 1122439) (lf 1753283) (lf 1122439) (lf 1122439)) (lf 8560118009301034123400) (lf 1827023) (lf 2023543)) (node (lf 12013723795) (lf 132504104607889) (lf 139103053652125) (lf 141304358772929)) (node (lf 990879889489084564) (lf 864792845361676440) (lf 8781695141208057757862) (lf 3195245)) (node (lf 10773348921001831055364) (lf 1859779) (lf 130307497500845) (lf 13087604776))) (node (node (node (lf 7379382255801213173892) (lf 1753295) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1062944631225090188) (lf 1728595) (lf 8389615707)) (node (lf 702645114753925252) (lf 12148170899) (lf 141302345490653) (lf 3293443)) (node (lf 14966595743) (lf 4362592311) (lf 128108608659657) (lf 1597575)) (node (lf 125905692565637) (lf 8486466157489704943750) (lf 140203907735727) (lf 1409103))) (node (node (node (lf 1302663) (lf 16107880560) (lf 1302663) (lf 1302663)) (lf 11745452199) (lf 999917328870719638) (lf 563017030879117372)) (node (lf 7896026205551422750854) (lf 99517749035156) (lf 6778806307) (lf 3326235)) (node (lf 123708011454623) (lf 106115691372719) (lf 7315742763) (lf 12886147136)) (node (lf 127004935774371) (lf 1486246157188972620) (lf 132507192107217) (lf 15033860148)))) (node (node (node (node (lf 2483200005) (lf 12885549120) (lf 2483200005) (lf 2483200005)) (lf 97318121824393) (lf 15906480325) (lf 549504032302579762)) (node (lf 7674638256168252833928) (lf 106114751783081) (lf 8389369947) (lf 140203773386943)) (node (lf 120407060603027) (lf 101717107974313) (lf 1062977070777794724) (lf 3195211)) (node (lf 15235063971) (lf 141300197744817) (lf 132507057873069) (lf 13892812828))) (node (node (node (lf 1122313) (lf 16107724912) (lf 1122313) (lf 1122313)) (lf 96218878664867) (lf 123709085556937) (lf 8523800679)) (node (lf 29139004465171) (lf 1466419) (lf 1576312102422429726) (lf 141303419248833)) (node (lf 1302559) (lf 549473242755448858) (lf 1908841) (lf 3309935)) (node (lf 125905424130211) (lf 125907840344261) (lf 1957999) (lf 14362673192))) (node (node (node (lf 95118293049477) (lf 15302516836) (lf 95118293049477) (lf 95118293049477)) (lf 3288719399) (lf 14430134419) (lf 1040507)) (node (lf 30238650327059) (lf 1482805) (lf 141302345474257) (lf 3326217)) (node (lf 12819095703) (lf 35738356211759) (lf 128108608430249) (lf 1753223)) (node (lf 8412526037914533249156) (lf 128107132035271) (lf 8855513644349823500462) (lf 15302230116))) (node (node (node (lf 1695919) (lf 15436873830) (lf 1695919) (lf 1695919)) (lf 16040452263) (lf 9076798001593970114710) (lf 141304224653533)) (node (lf 88520954929289) (lf 531458844581576742) (lf 15504023779) (lf 3178789)) (node (lf 106113677893777) (lf 140200686117023) (lf 16846266603) (lf 1695896)) (node (lf 100617059360931) (lf 1794255) (lf 141303419314353) (lf 138550545711156))))))
set_option maxRecDepth 524288 in
private def p2480234 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18409d8159034e226c3e5862d0c420d541ab88190636078c4ff821093bb2464478866110861dac31682f3019a035450a48f18cc21eb45128661116e20bc1a181a711361f2c48c884310de26143b5862113fe22143c689dd112e0a3c1cc8393042205941ab81e310320c8447849ff8cc2226c3e58853108621bc4c286290a7e154444685b313fd27762d689dc944b198443d489b8cc2210c48c876b0c5a226c3c64a2385920d5c31e82fe94430b2450fc35705fd28760f182fe943707f418949dd8d72277250cc27d0719231e3168621002602bc463831704fa0c5245bc661116e285e35e8884942b0064509c1c10fcd106620c84170d1122de3308853108621bc4c28663142622dc4424a138cc21e32508c62d039e0ca41784a0f83aa0bda506c4210a39282e2aa8518941303bc18b4a038c5a0bc2390c63d10311c7639083f68b2f0fdc2cb871c93fb03ac23d49f783c608424fac03f042d056605a815893e303ac18a49e786aa0c4a48cc6611002210c43789850cc618a44fe889d140627c441789f713ce069c4fa89191119279e16182e9017a279a4fac1a703621f9c3e58061054a09624f8c661108621bc4c289f10cc227f44fa8800940f18ec4494a058c5228124fac6610682210c331886f113a0b0c4c289b905ce069c05e87e700c2096409e828513e928162b28518940719844294a018ab214624fec66110020b0c4fe49ff877e145a4fec7ad068e229a4fdc35513f30a141d249e78f1a05ec4f3813c93ef1984421886f13e226124fac165073127ce0bd8689084e04f24f8c5b90fcd261e07f822e916f22dc0c4898693df16e4344472383ea0c4a36ac3f70daa1c8a4f6c1e30a5127ae030825886d3079c1b482fe93d309dc0d0824693cf01843f3415982b2048a4f2c6290a0222dc34049e38786146a4f0c1d1046a146428d841f004e0f22473c17511cd23c60758317021a044401188f093bf03ac18b49dd8d121a0c33188b693b713fc32583d10aae14e246ac64311a9260e2a281eb042107864c18683083a26120eec1dd001607824ecc18505620cbc1d649d78b1e19ca4eac1d10469274e04c808093a3075c0e18018939f131c4e6c0e908f1272e2ce8602939313044e3c45d08e927160738080938705941ca49c1854202024dfc5d303fa14d2151c2b7054602024dec09904ea02024ddc0eb07a211ea4dcc2c306820b924dbc4f30a1d26d61eb855f07a526ce329867293071a24342859d0b5a260a44fc3d112aa18bc29c46978c820d8c2e28549113d1a5634b860f0d2926c632f8338935f184c30b8692935b175c150860a935705ec0be8824931b0a944c649a98c820db4180494f8312253a4d3c6b9125d269630b867493471ac447d49a187a211fa4cfc3450f15267625a876c9337140c28c49998e3e0fda4cbc2c906ae0cea4cac6490629264e3578991898a191c352498f86da20ba478c2d911e126360dd822e931705f4085498986820e624c3c43f09dd261633189838cca10224c0c2c305d125fe25a817d121d25f635883a912f70df41bf808092f307e40404977869e1f924bac2a9039608e24b9c17d022125c60df823492df13fc28b496d869a0bb24b5c1c105ed25a60ea89678b6a14624b2c1c105e1258e2d3851892c30aa42d7860c92bf071c154823892bb19241c1831492b7107c20e868092b307f411a49578cc21a024aac3d10c9611ea4a9c6590ce9254629886aa929f1af41d741f383e608ca4a6c1f505b20c5a4a5c37b0c921a8a4a4c4f30a8614424a3c019128b0ec41d983ea92870b4c1784941875e0e941bd86c0927f07e449bc93706ee24f63138318927709cc49cc155010124de1bb8310926b0a7c040489b865a226a499c1bd05e124c616a82f0925f16bc341492d87da0fac20a83ca9257112c35f860c92530d4433c49278c8e11e2492c2d71247032c1794921854a071c194822e923f247c15282a91055247e3e882b30fc524762da86829237072c2b282328e1b1d1c3864919877e147248bc62d0d0d24560e387de92270cb419787ea9223112c1f6490f889613ba486c6af1049242e3dc884d0ac6213a484c32b065a1ed2483c565065a073c11a49058c8e1a82481c2b30c152406318851a91ff0db434948fd80de0fdc37187470e3d23ee330868291f3045419d48f789fe156429a48f58b8a17b2479c4bd0d1d23c616d801891df07ac29348ed8b0e19ca475c4a70ce923a6068813691cf061c04048e588ae187a471c6430a4e186c18148e185920c0a375c49d0ce11b6e03786db0dd5237e02d809e91bb068410448db855a0eaa46cc2a90fa9235e0bb818b010123560f582fe91a716ac0ea851891a3190c44f48cf83620b92466c2c305cd066e12c82550336091a465c0d105e51cd622884ea8d97016c12c45978d961cd42cb48c986520e9a463c019040e02bc18b48c5800a01bc36687470dc5230e00286d18da21b3a460c6830b5e1f5245fc2c305c922f616082e69177037418048b985820ba245bc4ab0962102245ac07100e60e12459c00507ee1b3c3a187209163101c25d48af8cb219ca456c451056a182a455c32f075d22a632c83450ce5229e06282e6914b01bc14b87138dc21d1438948a3838e0bc2450c55d03fa08da202c4050031227e0f585270c360bfa44ec4af096e102244dc2f105e6032c06981bd0031) (ReplayFast.packedGroup 6 0xec41e44059806e016202bc03700ad1156219845488a710cc22940f5807203d207bc03901ed03ce01c80f28d9f09dc46e42078076081a2efc4390bbd081601d8204841300ec1044463876a118a1e3c3b1078d178621c85e089a710dc26943d787660f5a1e9c3b307a5178e21c85e287ab0ecc1ea40d98d9e036437a4aeb8b8a2ba6279852695cf0dec35b83ac95cb1adc56fc4c509d11bd61a486f50f3a052456587950f5a1e8c1bd86b7075a0c943b64a2986a627462538a609277192c1e885328dcf0f4451446d18dce01ba06cc93b0efe1b4436782df14fe24ec06c83a506462b7c1d586b70f1a194c1618349144a19cc17280bd0b0e069c558813d026e1de44f5825100b6017c4e84add858e0b140d788c288b7116c30f40d986ee0de4537805b027204f405880d90246002c017840715b92b7e49d878295a302342f746d192761dd456f86d10d9e0eac35b8ad08d9b1b340024ae3897a294a570c34905c91b461aa81250da12b7e407863d145e21645414add848e093a56cc045045d2b3e2c3825092771b3c49d8429159e202c19283a506f62b2c4374acf885204940a44a558b8a1a4249dc6cf12760c941d28a6f00b60ddc53f813906f229440648123080e2b3c0cd493b8d9e24ec1d58a550d6e2b444048acb10312b460928ad906da1b424e8c9d115a2020256dc34913652b66436814895af15442a9888895ab17ac2f885c3052223f24e8c11d0236102400c89d115a7090c1284ad1848208fc204811f00312b3e2c38ac4927729fc49d48f991f204da562c659069219ca52ac12510b20524407493b86aa289405e8137022a0b0c32c834906751d1605e8a248d9f1b3c3bb4727813224ea367c7450e4e1b3c4128ac50eed1c9e52a8726959b140c0d24a55869219643678a7f14aa207c565882e94ab1d544108a5514cd2b2e1a4863915062982564c6290a692b1e30d850e8e8b26ac39346c9800a06dc36487450dfd2b165628a2f103e2a0e252849f06920b0c17380c70182119c5414ac58c6e18e431d882f104620a407584c5124e11dc319862b12a3254418d4a8386921964161861f0ce60b940c98575116529561aa805b05860b9c05e88f90269237e287861b05d11c9e55c87968deb129c52a46cf90060b0454181251006207c0a4c3490cb20b0431e82e7145e119c0a4861e8af70abc14e80808293289406080c705820d241728193000a1b3c3a186f50db21c5c3938659093e12940a483f706d615ec08c833c88db28942368a2e8e3f014446f46d18c7a28bc24f814986921964160830106720cec51282e5032202a40a480c70713046400286d10de90e1e1c4807b070d1c561fb85cd0e3e1d1c39d46fd8e2a1cf437e4ac38c9e03c418a4ac18c9213244ae8abf8c5a1a9255ec48f09161a9255dc03900761dac324831a95730b0c5404ab781d611da55ac05502252ace329867095631dbc0d88784955f105c2118608955b06c44444aab8b56147a554c349151129560628a54954f116c07046f98a061472370c06f0dc21d1437c4aa58b56072c28f4aa380e601c41c64aa18bb21a8a23ec437086613b223bc4770c4a11f2380c7470e012a7e32583d108f92a7606e810c9537078c0f589db0fc11b9e39e86e69533161c12c47218c721c8254bc2c111a92a5631e880c91bf113c46f4a9385820bfa53cc5b10c1129ae5358a7887970ec41e54a91824a12ea547ca810f412a361a98a8b818a22f2544c2c1119d2a1e4bd808105360eaa30cc1b105d111a630c84690a212a16072847895071e5c540c353114d29fe24e8a2e94fb03ac23c4979862a0c4c073897894f7038c0844a798c161834211857d081129de2df869094eb057c0404a7383fa276c3c24a078c72281a538c5bf11e524d61d483af02be24d2537c37906ee0202536c62b0d4129ae1d883b307c929a6158893494cf0e041c1808094cb113427646a981d60442353c6a90c421a9a458c3fd1161298e21c84330c1527560fd85dd0a69013602689d494c3194c33a4a5f89fe292252ec2b30759296e06e84bd08f1296615a8a5780a608da52ac9a505cd294e329869294a3016c0bc813c949f1d143648004949b097c17f46dd8e861b72525c6590ce1292632285d30a65291e32285070c6924fe191893e89a311ec23e845d09a1291615283a6884b10940314a4386520be2520c7ad069a20ba51fc34f105d28f639383f6947706c42a782169473161c3434a3785860d041734a3585820c0a49cc317062a09f449c4a338cb20d1433a4a318622086c17a4a2f8692254a516c62f0a7928ae3108312945301541f54a23807e288a513c1b1117128961a488cc9447078c10a471385560a6c0404295852a1c4c03749ff8b7e18224eec7ad12330d1c17346e38dc601ba478c4f30a4922de05e82e6913b06c44dc415d82ba048a44dc66111361f2c45b882f113a214c48c862d0c560bc447882f6930b018412b48f18f1a21ec19080fd12aa288a44ec66111361f2c45b882f10a62464421886f130a1994331862d0c4223c444e89dd05de27fc142828f112e1f9c2d6844100c204ec0cd825502b209dc13d82790c0e0c6c2ad8a239032224c50ac1eb144527fe48c89dd05de23c433088430cc621bc44e88b7105e26143f38061027a05941cb866511e21984421866310de227448c89dd05de261445b882f0fce)) (q (ReplayFast.packedGroup 6 0x2f1631c835d0d212f0e0c9861e97830dec4ca4bbf894a16443384bbd863a0b4c5bd82f103b207540e28733019a1e425ddc2d70eb92e1627b8b84977313fc2ab8518976f217447e4bb594721dba5d9c45d0c692ec60ea87ae9343192c4d04b47863a0ebc5a383a8975f18b417b4bad85920c0239ac4c50e6a299c3534bab80be00d251cca390f152ea610b818f04292e9e2aa84ff11a61f925d2c2f103aa1f925d1c1f104292e864358017001a00543cc4b9f86ba2e761478341072528e651c8afb8efe2bec3b84af98cca198c3bf800d15f12e6e3c18adf0f012e662d38680972f198c3328b0296332e4c58c4b1b96362e562d785b917212e4e2d385b31723219c00b800d002a006258cc88910be16b400b800d16312dce5c885af16e52e463f185a70fbd2e3e34286630cca2c523f6c7ed0fa12e3631e87e897170d543514b8991361a125c3c28f0fa1237e0d888de970b06ac2874b8385a60c741784a3994722e0a57cc77f0cc6199457c4b838eee1af43c14b8186da1dd4169831d16f60bc45bf81c10ee128e651c87890d721e0a51ccb8106ba0e3c32f86390d1617942a9828f0d8a2d243498787097a1e04273877b07a2192c21d84750be218ac51c4b818f1a1abc3c1401d8422007410a4b7f819a03543bc4b7d84c61a425bdc2d3063a0bca5bcc2f705f20b4c19a4a178d62285a486c90d105d2dde5ba88970d7222125bac6af0d5a22025b9c5b511112dc61da83b70c692dbe43686b1103d2db6366870496d71af435d888096d321f40ea87dc964f192c2ab8b2696cf0a141084b6590b21ae44324b63850e0d641c94b618fce22345afc5b50d0d2d6e2448b5a9683197c0a68b4096bb05140a3869296b702a41c44b59886210bc3474b57859e06ac27b84690c3d2d5632f836f0b8e1a425a9c3b900692d2e3de8b4a96a316fc29a4b4f83a60be25a6c35d0d252d2e0068017002a1cda5a4c35d16592d1e1bc82a2968b0d541d24b438b8a18fc34745898b1213d42874b4186e21a4a59fc3bf0aae145a59ec07b00e20af259dc6630b421a1a59cc12302692cde1d783a906f21c4a581c82116052bde0068af686cf0d941b386d6962b1fcc58a4b358afa177a599c313062e057c05780f49663202c00b800d002a1d72597c27d040d2cb632f8a54965707541784b298a6614e413f85e0964f0f4427f89db0a6609fc2f082050afa066428c4b258b7e17b2591c35d0725295631f8a549643024c1294b1f8c8607ac2a284f30a512c762d78688945b28b423f4b1b8fb21f8c2d68b01801a2c0258cc0150e852c5e3f986890d0a16742d68665162b005c00a800d0eb12c0e00b8015001a1d523f6c6850cca1a242dc85a510422c0c00b87ec962319040f382fe8d3311dc23d869916212c4e16a8798962318bc2994afb96062bea587c2d7019a0bca586c0dd12e92c2e23b8479007a117422f801707692c2625e83cd08ed2c1e2bc8b05800a1c3c11e4b038d0a1a2433186650b720032580c015002e1cca57fc62f08e92bf6147839695f71a1434486630cca16e457cc017002a1de257bc017002a1d1a57ac72d097d2bce244838895e30d0c3c84aef8a36146420f83c895db01c415c4ac18c820bfa535c6450bb214ca531c87d0aa21f0252cc7bb118926a6119810704612666145858b11f9088e0f1830301ba042c111810c918f194c5298395072619d40a38483097e022c36d873090871764282858490830a9419783a4907f11dc23c864b07a920f6028844f013d20ee16282c7118520e631c8a0704021cf241bc4f70c3d20d63e1858f0f8d20ce3c781b10f4920c616083008a6f14dc311853a9037293c46186ff0e3a164c0db480584aa093c2cf85ab002e00340ef47ed802a1d523e9c00f118d00663b380188f6f1d8441847998ed2206a3bcc7490ef11d763a988048eab1d543f647598ea21f4a3a7c75f0f6d1d2e3b287988e8f1d2c3a347438ec61d0a39ec76b0e791cde3a687368e671d3c399472f8eb21cba3adc03107911d5e21a89a888131d7420447178eb61c5a1d9c03d07651b3e01d86ce87af10d41eb43d3886a0f4a1eac43507a91c963ae8724879f10b41e744098eae102200bc017081100360068408802b00542044019907e0062418c8390031206e42080188ef31de400c4805900a00623f6c81b00311f4e3f680188f6f20dc00c4799907a00623a3c79900311d0e41d80188e7b210c00c47378f6e0062399c7d300311cbe41880188e4b20d400c471790660062201c40300310ece1d98018876b0ed400c43b1876200621dbc3b700311b6638b86d88e231c5c388470b8e2e1c2a37bc7170ded1bce38b86f28dbf1c5c36f43f78e5e0fda037c72f00dd001639780048da71cf436947078e861c1a381c7430e051bbe3a186ee8e331d0c38c46e98e8e2662366c7470d991b963a3873689fb1ccc27e43f78e4a0fda037c6e900dd1b5e372806e800b1b5c00246d38da6001236cc6d9000924d601c893492f30c9c4bc49e194c629aa463c015118d251600689e08e2b10c438a41e187620782496c945125927ce1c18ac093cb0edc4f2489f8c96227a4eac4b713e526f62b38a58936f19144ea49b58a8626da4d4c3b3136925ae16a896a92eb0b244d449658ac625d2483c055120d173621885cc897f10bc25f443d885610f246ec43913791bd616a89648793) (ReplayFast.packedGroup 6 0xa3c1c94311927a0c424e9c15113a514ee325855f07a214ea5d9c5b5134529b633486471765283621a84370872191c536847e884f109c5064931838a24c2491c2d70656248a16ec017002a003420482dd16e1319e35a837b074d319632a858d0ce5318e0f1822e89ef13d427b4319865e0ac414f8a6f0102039c18c4c338b1e19e2616c64518c5128e2518c32817f0d4c17682e5017e030c30b82c5134a230c33984a3095230b24a7c32f054a253a4e2c64d1389318e2ee837d0d452566193895898c3044c0a9810e98bf0c9c0fe82370226043c0a982b498bb02fc4614c5b84c6097c2934c59862e18cc4934c578c36233a4b0c6b912c1313e0d681b51076313a62ac0bf05cd314e172861b0a2131460d688c2989f0b9c05f86cc989b19843568684989715544b7470b8aaa1c2a624c4b70b5a1a1a623c259049e167c1234c458b9e141449d4c4385660ca41184c4189fe276c5f1893a987f05ec455415786f619241d483a702ae2372606c48b157a30343504a5f8aaa297a61ec4c50d661a8261dc1eb0a55126e08e849a93e7039c4f94c3985820b9261bc2a90c092666149859113311a661e88698986b0d8c3208a9298630b0461883929867195c33a4c3185fe08341724c2f82ca042255fcac705c9055e0a98157157d306e0bf816f14de306a616c58d0e3930ae0d885129853153c0d88210984f069c1764c258516266447e86550ce52b761768add05cd308e011802f046930860e4805f04b2093c2c0824695d715045754c1f893a19d260ec3b90a192afe55f831498371c4c1d34c1994aa185429244d188ee11ec268863302c22b0a60bc215182b00fc0884bf58a2200fc5fa4c1381ba11da608c5050c69303e306860304ea178a606c37d0bbd302e0bf8c0985620eba603c6650d0930162d3868303c218a428b4c038386075c2024c0189fe14e241fc0dd097a20fa5ffc89b17312ff60e78a4292c7158c4b14bfb8cb2205a369c30305fe1b4c0a586f101c12fe613e827f0d452fde0da82e8938319045fb42b5856a27025fbc2c106c60c025fac3b907cd2fce0a980f297e3112c1f749cf8c66189c4e74bef8c2e1a424e2c32514de0c4c18a820313892fb61698321062d29e616c82db07611126157844914f12fae33886550cae28f25f4c3630c821a4a5f3c58f11512f9615683ae97c709fc10246f78a06234a08cc339067615dc08c86f714792f8624f8674920307544808b2a97b707540ec81c517b52f7e17982f905ae0b540ea8bdd83b21cca5edc791161e1cca5ecc79501aa1d725ebc0ef08be25525e9c0cd05ed2b2e164836d11a91cee23082d70c69045e08b8bb517ae1dcc2a987890ef614fc2a587870aa21e143c1844b0efa1dc42d5873b15961e3239dcbd30e752f2631c8bc8950701945414bd7822e154c2a585510a7e1e143c3878909fe234c3b84bd586aa1a9a5e9c6b30f052f4642c88fc979322144878852978b212c1e888709507033409e473b8ba6180a385c4ff11a51b2e444884f111e07545dc414985561b2a08bc117176a196439d87490efa1dfc3b982c306922a0451282e5145e19cc06080c70352127c2528a8311861e0c56581490c761c743c687750f021e1c2c5870b0f112e6e1d483af055625ea39dcbb50cb2045c3a4877f0e761e0c3c08b9b09de13a43bd878d097a131c2268081178a1dd418e82d30c9e29bc189827107592f1631c88fe8e7719643bb8783173613a43c684bd0c722d320a0c35b02820e52386c70d0e76173241bc2cf106d2e06168845a96ff09ac131821095ab196439cc34b11d505060a0833a8e6b213c43b89db111d0da616483688e57174433386a089ef1c7427b88c28e17174c39a46e9855a0362143c28706ca0e4a1b8c64d0a0e080429a4117976a1df45e281170ee61e0c56586b70f19045e5e281170f121afc3c141178efa19645df81170ce619d42c7858b094e127c3b887850eda1e0c51e81d50d6e1c445de83710f1a1c843ba8b7f16aa2e04164818d047a0ce208bc65906961dc43b681170b0e163c3c281d50f061dec35b8bb90f1a1e1c5c08a5486e304f417b805f05ae0b543bc411797a20d2c3b687710f061adc3c68bd3022d04fe1648738822f1df432c8bbf0ce2127c51e863916aa1ba43c187710efe1d2408b86d90e1604fc1b88b410e261a4c4ba84bd0eea1dec273831d089a2f22385c77d15aa1b8c04780890bda007410b877b0b8a078c0d987870f0a276c3c041178cb22efc338849f147a1c4431c8b55047a1ba4395870b022e2b5437184bf011e0224529868f042a0db42e281f097a706345c28b7f0f0a04f40ea805f05ee0b5c3bc411785a20dc408b833e97a30d2c3b686590f061adc3c686390b862e043484bc58efa19643bb8345178a1dcc51289b9145e19cc06080c70352104c24f86d90f062b2c51e878d0b161acc3c44bc58eee0d143be865916c619cc33a8413093e1e0c5e887890d661e3431c835d178a0e541c9857316ba0a3447e4bd18eee0d1432c8675094e1db424f867308262d8c3bf877d0e9219b42f2858b051e163c36186e907320e4c3b8878506aa0d5c1ad81d50eea1b8c5bc82d30c92020c0428b7f042a140c0f1831b034a08fc3c080f101012f3e32c858b0ce52f360d486cc97970d141a487ea979329bc1d24bc786da1a4239cc36d067d16562ca83f70e71))) (q (q (ReplayFast.packedGroup 6 0x34aa433ccdb0e39211e06982f88343068410245fb9a4621ac423885b087210cc2fd88670c061afc41086070d6621bc1428345164534de07183169a6718ec6938cc510c5348e42385fb10ce10cc21c86030d72216a640c2d31a6527c632789f0908f348c423886b10b610cc2fd843910ce1ae430482851a6e320469f886e9a8312d43444d3f87fe1004219843707f20d7469f4d37886617ec21c88670d72182414283ff080210dc1fc880b1a6e34fe1cb839302ca13ac25a834315ed34f633086ad0d0534ee0eb81c30e4932063248c809a7320ec1724d37886e10e41aa836310de1acc3534d35886a10dc21c847701ba0bf40f181eb10c6192c506caff0a79211e691834510ce216c5068d35108d283631c8a0d0d6621ba69ac85b1a6a21bc143842906ba231a69ac5fb10ce10cc21b84390d66182435382851a0d34ce19082f29a6307ac17e48478f7a159c4234cf3839233ca691c8210bf6219c21984391a46216a697c435087218a4310853c9a5b07040e987249a471afc6978608941b10d421b84390c6e18e431d863d10de218c40588570d4e348c5068629061e14f22fdc3ff08022c6c43385871a5a17ec698886a9a4312741ff8401086610dc1fc84a71a42216a698c85b0cb210cc21b8671093a1392696c8671a5a34c435f885a9a6310cc21c860b1a5f0ab43ec4d2d8b0e219c1ff87d9172a334445488209a570e14355447d831211f262ecc5d0e39349e31d863d1a4d34a605183029a4f218c0fe880a9a4b158c0e78c42990319843568c809a4719246404d2195ee347e0c184ea9a3b03543924a2d8c9628b268dc18910b52b061648ac09a33161c4544d17896e12bc00b4d1582ca0e5a689c0d105f1344624f88b2860b153c0d983bd19f90bf6182861305f9343e14283929a1b29fc3d84d0b8c36184417f4a5b94b61a4a618c34f0c7a30c2684c34f1005341e1aa8392955b1f1c55687fc9a0b1ff414787b09a071f04147888099ff168c67f4d018b72169400b480584aa16c44024cff8b6e005a2a4c7fd14aa1fea2a0c54119fe221c2a4888899ff15142a7888e8a831f0c3e385410f8933f62c7851299f71a0c2118684922f245c17b4cf98c1e19ca560c36d1581030e061883a99ef16d4332868699eb04e402d8a8699df0e8c08b4ce78e0a07c24fdc5c514aa27ec2f64c49824a2c3c6248bd8971312d45c44bd985f20bc416a8bd8959f2b3c0c1880e98931f3c0e98bbb19ce0bca567cc4919ea04dc08a87cf1986205c67787e906920b0c5fd82ad067a0b94339823b034e2b3a67acc490f9e330c40b8cef0e8a1fa2677c7cf19de2f9435f880e99df0ca43d9832b022e3126677880f03061afc62487e9075e0cac3ba4cf380be09625ddc2d5177533c61d783a9056e25ea677c2ad0f9d312653f8c49102d33b615983ae989312bc25b8c4919d7198c5984ce98b361462673c0cd03821d72624c6bb0d0a1a0c62484af0b3a2cc2672c59d0d0529d601b83af075209cc04b8a7499c71314542c45f1509338630b82e499bf32ac18981a504f20e2a66ecb71080a100c3354cdb835e06a44614cd9864a0c52370c6e102d5335e4d788d499ab0b0432181eb060527d614289f499a7175c3024b5183c62d42668c5b10b3e2e82667c62f0a2d33362a685ee99970cbc02781089993189c663c0d106560bca458c073116130363348c0c9377193c4dd4cc5886a10e429b4c2585263092458c03d1161317e2ae8c5e981b101c60640ed801e03b234cc6450d3130860058c20928b1e7447e4939994e24e2026c04d128931ae2ac8c6a9883155c6204be18cae2f823e9c0090fa52b4e2d18ad295b30a9c56c430d8c4e0c32651c649194530f63238c3c93fb193c4fe4a0b89fe282a5e9c2d717a52cfe27f8b3e907320e43904a098c9e2822622c55b1889312e2d38c4a972b16945ca4b938b422e4a486ca171219210e333884299871aec58e4a6b8a0a29aa580c7d916011d5e01e875687af00f41eb43d5807a0f52569c1c315a504b608a812d067e08ec12a4cb590de003465a4b61869e2d8444c4cc18342081a65fc48b09a529060c4817d148132f60698cbb839a0bd265cc5a50d0532de2c38678996b21bc00b80150e7922c62ef83d5089a13b427281811161188e311851898fb07f43268c0085630ac463e4cb38b6a096256cc1c915b101362b2804c980315646004c6f8b421a0a186c633061a11fa1e9c03d07a5015e6378057046932c625b8688995f18cc23a4cad8016008c61180310472146c13884ff041132ae18b815f062532a60de81cd0769329e01c803b062d329616b80cd05e9328e0fc8381062532861188025046d01161538045193f072411c472385b21c8a33bc6590ced32760fe831699371f941a487cc86cb18fc1b285cb0d2132660e88238992f194c52a4c95837a073439e4c938e9e24ce16a89329923163c4d94c8f883e0f2a646c5bf0a6d322e16c82db0ea932261b68b2c990f163c3c24c858b1e2aca641c63f15d503b616d8a6f01da0202640c439086e1a82076c0ed062931fe02a823898fb014c11c4c7b8b4e078434186290a3931e616c8201062d31de02c811098eb0434011811098e7009c1e54c7185b20eca0efc0090026077a637c231012e08d2636c353069a20b2504c2db141131ae27f81d1037e0ecc29c4af78f3e2bda634c34f127b) (ReplayFast.packedGroup 6 0x235a3cfc02912f9020601480808eff22441a788288e23342440b4491826604f424881228887011c1e0844307dd17ee51f889880af156427f8c6b009a015a21cc34913ad10de3098618886b00b421383c888530f0c1d8426596e61f942d5889480ff183c1a789d680fb21cc2da87da80eb0d7403a4029805210a43bf407586820e5201ac049006900a63ec871104ca1fcc410807510d600a42fd807d0c5a226c3cf88a316920c7c431880b1a5e0b2450e407d8e2209943f988210bf610d403f807d086e10e442b8631057e189c169880b070a0d5c17f86ab03c621bc29e87bc90af09943f9802911460cb43bf47bd9692218a3cfc07510d619846954725818a28da219c0890bdd0996388882100ea21ac1a082c3146e02f40628265101635143cf807510d610cc21b839502ca216c25a84eb026e1abc08a886f0cbe0cea132c711104228dc4dc83410bf60d5c1c9829305160992388c77f00ea21ac014885b129e1f6236cc17b108119ae0e6884687ff03cc23f40758cb217ec1ff882100522b543cf80750ce228bc2c787f30cd6217a03ac07510de0ffc4108433086e127442d86b71a3d10a60148d270c7618f44318857101603ac51640758bf60ffc410866d0bca10cc21b868b08521b043bf818900ea1fcc53f84e680eb0ffc41080290efe0cbc36c80748cd70ca433540758bf6217c2c7807515b61fca1fcc2a501b101d642f83ff104200a419485fb0b1e1794345866d08521b043298671093a129c3cf818300ea0be406680d512661c9203ac02900ea0fe40de81c7039a2a0c39246d9839e344c56a879e885310a442d466b839e24c43358bfc88531b643f983ff10421c440148329030610a41d747118f3e1c06253834b14c11b661618a810f3e1dfc1ff882100521f641528c3e88530a943ec43ff868a0ffa014c0290f790ffe1ff880b0bf610a432c82c906ae162e339859108030cec1c981410cea121c61243ff87fe10042c5885e8cd7329468e458b85a600a43de831f08fb073c17843ff8bf619641ff89d710bd0ffe1ff88630fe600a43de84350872156427f8cc51a6614cc0f181fd0c8a202c437836315250ffe20083ff0fe60b0c32c85fb071e19b42f28437087218ec3398141144a0b9433a801f08fa0d541ac858b073219ac36386a68cd7059424e8433086e139a2c5c5fb005210a414989990dc61214380861f09f606da23ec7f3058619642fd814108520cec1c984871331100632c89d70bf50ffe2fd8b4910dd099600f8429072a20c454980a3028602ee0c788c48157164433c40298052208423e83450bf600a4410828f0cd6202c031c357072500a62c587f308fa17ec05d820b07fe10041fc865900520d2c57b806310be163c338849d04ca216a031c0630b161fcc23e80290fb20fe41ff840106962bdc32c80bb041602ac2c38671093a13f43928931065633bc69044fd81aa017c09d40ab80c6162c3f9847d00521f6469683f907fe10041a58af700fe02ac005805f048e095a055c58b0fe6018c27e402988fa19642c587f30bf6018c339858f10be00a4055801b09fb1c94498832b0efd00a623e85fb0fb2018c2c7885f1a76161c335880b0592162c3f9863d00fe100421b8439031a0794392824715820bfc128825710de0d5401486a707422f7a055c47d0bf6196433985910cea2f3c214849f0e3a230c23e85fb0cb219ac405863d0ce6163c2c88bcf06d20b242148a3d07ee1c4411e833d015602a430f830303d613f22c5c58b08f919ae33588e91041162e32c83490b1519ae1ff8beb08fa19b4200866b0db217ec2f2838f051e1964219843708720e4c1cc867506aa059424e86a709ce1b1a62ec02d04a52fae23e88e910420d142fd88e910420a3c21b843907260d541ae8d4310dd23a623e865917d623a43f9858b858602ec2fd847d07fe10041fc86730b22162c51282e5145e02f40d481af093a317457b81371a361dfa62ec47d0852128c62e48e980c623a25f5c06308fa0d243f988e98fb234b45c146d9868a11f2132c18311d2045a031c47d00c60d243f982651a9e1fcc0508beb0db2217a5f5c2d71a951b662fd847d0aa610a42c78b85060a19c436c861517d60eec2864d4f8fe6018c23e80bb07fe10041fc849d04ca353c57b813710b6060c1a288209a9f129c23e426581961dfa031c47d0bf6353c3ec858f10be16442c38bcf0142004c214807f0802091c32c867500c61fcc161826505ca121c4334063801201d41fc82d7141e0754066806304ad353e457847c8953164425486789a9b09a41084995894e2aca05dc77f022a17ec23e83ff00fa048c0ac80a1017609943f9892310420a3c1a2839306aa0d5c1ae880b10de0c844ca426588fa19642fd82c30692289419e833b179e0b9400f819104ca2c126a5ca0f0fb128b621a8437087228b223ec85b08fa1dfa51cc18907512466161891888fb28e4410886b0d7a11f2691c32515fb05ec1d24a3990d6348c51c8d451015030e06182ec947321ac691880b10b617ec14783ff08020fe457e816507260d041a187f315ee12d451c8d4981a232026a2c3551a8a34aa6a3c0c105cd351621b84390cc2350e32486aa9a570d744374d239a4634ac4374d3f85920bfa695c3631a5534d610581169a5734d442b4d2386ae21ac17d82c90cc20e3c03f807d086e10e446a88630c8a)) (q (ReplayFast.packedGroup 6 0x33c021817902150cde67d8b0081e3169c22940478416011c55889b90eed011e10582df066e1ddc3c1863d0eea1e04297877b01e203bc01c83d10aae276c690820304020fb404080470ef114be3c080590f06131427f863d0eea18dc49384770c660d0418b852f0a62353c533878a8bf7183c309834102822d8c5e686e280b318e431b87210f1a1dac43d80eb00b217ec3e5832703fa361c50483170e4e0b6439e8049045e07243f345fb8c721c843c6876b10f603ac02c85fb0c330c946bb8203126d17ee31c878d00b217ec0be87ad1482184c45345fb8c7220bc02c81650bf6362c44b828f131117ee31c805902ca2cdc44b86c50c7220bc51f8d1b0bf5025e16d8d2680b31c8431c878d14760c9443d80eb0ed6044402c87cb1b0e013c43540598c721e343908a3b064a21ec075810d017a184c02c86191119016639086390f1a21ec51d80eb064a31d40868839139e082c088876b1af6016404b86390f1a1c84192838f0ed61f9c4ee80d91131273e1928379139e2b0a4eec6bd118920e605e86390f1a21ec39080eb0c6e0c9430984d118e20c5c41c80c913b928ee31c887b0f1a1c8431b8a3b112e308c5e487ca984703ac3b5832703fa15746118d84979318e46c6888d0c2606c46c886391b1a28ec44b8d8b0f1a21ec39080eb0d7218e443d872110a62f242ad8bd7188a227c25884ab001a20e26c5c6390f1a21ec39080eb0ed618dc6c787cb064e07f42ae8c231b15363e31c8d8f105d36462fd82e49b1f18e444e888c9b1b18e451d8b37112d362619381fd1846362259bc6390aaa13fc43d87210c6e36342d38b371416070c3f34d8d8c7217ec5338898966f13fc3b585a71896226c50580330e7a29e46934a3b8c7220bc3c6887b0e4203ac31b8b3714761f2c19381fd18ea3616504831705b21cf251dc639111a0a3c51d4b379b0a0d5431c878d10f61c840758637166e1f2c19381fd18ea36266c48c00966f18e44178b371a3617ec49e4d8b89a2362663883169b0b18e43c6887b0e4203ac6c38d850f95361e19381fd0621361631c882f051e36144468a3b8c721e3443d872101d610dc05e810b007e28ea6c2c639105e21b43078613166e346c2fd88991aca0b9c0608cdb1acd346e31c8d1a966f142431c882f0bca184c361889b166e0b9c06287e7150e2d7a59bc34d166d360e315892692bb039c4ae431983fa0c626c0c05b092135463348d509543199c5504d7f943a044a6bec1fd063208da6bdc4ff0aae276c49d805104fe02026bcc1d70a3935de0c28173010130de2ae8c36975719a426586a088a713fc2aa8c4b1276180c302895b013a114a4b3c0cf17551a660e58966885315641e8805513b61a641f581f701ca10a26b3c675093e359a6bac0150ef135ce422884d18a21b5a6b8c35f05160e4a6b7c179010135b60068015002e1d0a541c78f15061eba6b5c1fd064e357c04086311617177461e498b8a3a0f6c28c48b78c26014445b898a916303ac262847707aa11e431588b11616112c0c384ec8e3f1f6453242af855e05e438f4d698c0602743024d678c1e2f3c5df871c9acb0d3c6b1c61305c9358610085389abf329c431882092e307d44b84bcd8c260b9c172801f01822f326aecca710c60c4c18a820301ce02026acc0511ab1356e02880809ab305e40894d5790221c4440b8a6f1029308e024832703fa0c4418b8ca118461c9c0844d558ab201326a9c04918ea043c393802f045d354626586a49a9f198435786a09593174c2ae8ac8987b14f43ab853495932b2461e4aff8abe0f4457f85389a971764282853c97970b7c5e54d458d6219840ab4d43869221e25e5c341179620b269dc4af096e2cc2699c341068e1e5a584c0dd161116862d0851c9a5f18ec43a4a678c1e184c1728a670ce5328631881fd0a7232846384d2d83fa31c46004d2b83f20202693c45f0c6931c616d8c7099e3199c6784d2193b6113410180809a3f0d1c3d54cf5896233d268ec00d002a005c3a74d1b913624743f34d17802a003400b87b69a1316842578b009a0315444264cff801a076a08bca7f022d2b3e567881492971ad42e9894a99f3005400b800d0e9533d62d9895699e317644a54cc58a0618d263dc5d31879317e1a38b890f2d306e2d38682980b15844744bfd919e21ca52fc3d310ea297c43b4beb8ba6156c3014b9b869e0b9a524c55b14912d8600b872e968f154c4274b37950e2d82585c8630d4a1a8c26785d70101055e0ab894a95b700e401d8310950f221425a87ac918323044284a83895e16945a54a67834e299a53ac199040929be30789d694d3174c29a48b1807a13144c886a11162218a533c5870a3128fe1478398945b161c67c40298052345a50ec02914e927960148a6893a700a468049c5805233fa402c029100926660148cf492fb00a4678497b8052274a18cc029063125e60148c7a85bb00a416e40ed805203b24a7c0291835134601484d0927300a462f493580522e6a474c0291809239e01489c4856b00a415a48d780522d1a462c029166d0036014800c802b00a400a471380521c4a437c0291615005e014801690d700a4537472780521c9a431c02914cd217e0148a8690b700a44bd4857805224d2410c02912f115ee014857a901700a449c42a380520a8a0f0c02903c11fce01489e48fb300a447347bd8052) (ReplayFast.packedGroup 6 0x2cbe0fc822e95cb0be40de81cd0f6d2b7e17c81bd039a1d3a564c0cb01a61d3a175c1a705d505b602480cf02f204240b6808082f3013c0bc8108957705b46b74ab1817a30ba556cadb1a560c42537c4bd0cbe2d32533c1d9038a1eda52fcb2f17d929661908c810196034c3db86f50fb929062578d16947716ac51cc57b04b128b613b8cc0940f0e4c1ca828d0dc1279e42c87c113ce1e8c4fcc34d116222dc1b3c28706cd279e3e08859024a27624eec0850dc1276632f82c3068201d45b181410dc20d74045839293a312dc65a49cf806e356a4e6c5a70ac214624e3c65f0d251246248815b026526ee1db82811879264606580d30ea9262e0e987b693130d444e84977819e1d624a5c32703fa193402a855f12b208dc0d3828505ca0e4c15f89e686cf249c1cc8395051a0d9a493c16702d21b5a45bccdb018522c61638c54915b1c943d140c381860b9231bcb5f0c6e229e20e860e910f1a1434385af0d8921be3268c78908725dc3e648398f620d3c3e447bd8cbe1a42390c3410f991c7e1a087588c6f312c362891c8c270d145e587fe8c230d043d8460f9896169c1e48033141517ee32f82c306820d7419d452f863e07f41698507037a337a229c5071ac101fe3fa80478c6e18ec31e80471a5e281c3c3881301d621fc2628477007a0f5408b88b10d6e011c31d887f140e18dc3c38d2f0c7a204c07584c508ee00f41ea811711621acc447889108f218ac319862f0c2620a43bf8a810f4e22dc43188210d560c6c13f807f0bbe081c443857d0332262a08bc4c501d611e43158477007a1abc6a7899105021c7c4314059817a28da023c63d0c6e01640238611022e2a543ba87b30ea61314390852f102a114c19786b703122b94276841718121152297c4c50ba615743598c7b159222b4353862b04fa273404044538c7a045c401863700b22a543ba8611098a1d4c30985e508a6355c3578d4f06820b9c2ee80c50fb21e5425a8ade88a718f408b88030c6e016454a8775008e1ecc308875309fe15641a089b70fb2114c533881688a713143578d4f19ea2b7c2ec8452822f184402c86370a5e07f408b84c50bf603ac1938c588bf718dc29781fd0c22045c02c84c515fe1dea08bc52f0c22016431b8781064e17ec43b811706f61adc6c389d915b6039c6b545fb864e07f42e9855d0d6630f445686311abd045e41183410f0214bc0fe86370bf60f4c6008873022e29bc43c411790461e0408b83550c220d04307861305ce02f406287a102fa12d447c452f8c22011c02c860f0c2618dc3b787bf01d6131423b8927007a18cc3158c7b10de25443e3852f06aa0dec43187b51796020c17380c701820e4c1458141067226e40c88a58822f045c3c046118c2218f431b8059152a011c3d98775100e1c861e880550abe1b9c53583ed082a2cc426589c68c231e0c31b887101d61844390832703fa282418b82d9064e07f402c87b7000e218c56c87dc8e4718c40fe8d551a591c8602387c08c231e0c43880eb008e361c3e045fb80aa157c4ac8437834e26e208bc0470f7e07f419380590c6e361c56d872301c6039c3a78d6b15b21f6a078c6990ee1011e08b80f1008e016421b863d152a1dd440b818914fe2b9208bc04700b20dec31c843701e21adc08b83251471045e35b837b04161e043c584c513221a9c31685dd15761ef408b445389562cc221bc63d101e1e0c02380590c6e0dec1928adb086e21c40758cd906221864316863303c6252c4dd8b470c260b9c05e8109007e27e410a44378f06011c078805906f6350c31b80eb19b218cc4dd884a82af00c428d40f181e2016402386b10cc230b4105863d0c2218dc0ab844308a620442a881b1086e03143ca850f100e161c1e886891a76210c0d08d4a88a724743e7444386f60c9456d8d4482af03c402c80470d62198431e86370eea0dec6788d5119f604d600680171ae903c602c80470d62198454a878106f60c9456d8156808f016431e86390c2618dc02380f10886208c40184c519c603ac49384770c6618ac22e803d10de25443ec838310c6048c229852f105a29fc54082e709ce1e5c05e8093026914be2628d4f0bb21c82229cbcb0d5e317a221c0f1008e18f4309852f179617ec22180591072131410582df01d6249c3158c7b1ac6114c55645fb8c6e18f402c80470a5e03c441c8bcb041617ec3e788a7100d24de3338669002d229e1e88c41114e27244e248a7898a0f442ab89c908ea29ac66783bf166117ee31b805910721314075892708ee18cc315803d18f625441aa8863010624f443285fa90df17741c086aa9073184c43c834f17fa183c309834f10aa016431d8d65034e06bc0d4883914be0b9c06088c31acd20e65168bb88a5f03c402380590c7a18dc33086af0a5e131435085d90bba1c8401c80eb0fb22b7c25584b116611c8626286af124e11dc22e803d0fb22b7c258800d10dd14be07883410e4214bc439472180b21abc330891d0fb503c641280f1068221f4297c1b11ac5110e467881081e3209431e880f10e213fc02380eb068203c4441845311021554533420181d60f444dd8bd70aae276c54f8a6b08ba00ec1018201099e0ed40408443001903c607580590cc2114c4408b750ba603c2229c63d0c76184c1478553147e0b9c0b280bd021600fc49e8bcd175208541348ce68087)))) (q (q (q (ReplayFast.packedGroup 6 0x16942558af69b4f051c3704ba397522e8a6b3c7ab019a359a38ac4890e2936962f38392832b0ce40ca81ee8043008441d4da38d2e205a6d0c1430175367e1438395028e281a488c95b0795043e02a8911021e03ac1eb4d9d82fa03440894c8f924a3632607c0550ace112c48886b917e20f5c6ce81cd191e0f2c1fe8c0e9b3b159c02a8235047209c415a87d901d204426cdc6530f9e071c68988eb0f291fce35c85630b4e1fcc28b4977819225da6cbc6530d212fa632988eb0f4e2fa43f04c2f85a6193c0758bfd1b2e25346174d998a420b4c6ba83d711461f5402a891114aa1f8a6cbc2d30c9e03ac5fe89fd18e2253406980cb0769365606987469b271e6c5f487d49223159c4884d9187aa2adc42449ed8c9e03ac55b89ed17d923ae1a888ea9b1f07140ec80189377073c4dd4a1b8c9a286a011c02300622fc26c6cd8d038e06f40e687329b1b1ebc0e981c10e6d362e13188a496a32b045a88690933707144cd4d859ab61dc2014c131095e00a44e9824304ad32963d58ca505f224cc6b3cd670f5535ee01683c89aeb1a2c1c78d0e9adf0bc41798b0f005e07043cc4cdd85e20bcc587802f038233726b5c5ab0c1903be22f80ef08f1359e06a87989acb164c3384d6385ae1cca6b0c2d3063e0bca6adc2d3063e228a6acc65f16fb2df44524d578b5a1a226aac5730e29354613485268e5316e458146df8dbe1ca2453cb99114e312a6a7c5010a31352e25b8d478b721a1a697c2c71a8d343e059878298d7104463540bb803e20c405180ba992b034c0ec82f8986b0cb44998925192a211c39e425f8196034c39e40b38166221205dc393072a2a4c045825f017530b61ca808b04c62d743704c1982ce1b8a268c5c5183102ce41284d1016630d43fb880f06c60cb44258c2d1a5e1e8c1a18d0f065a24cc6984d2f865a03444928ae4985b157c2b38c2c986b134440782c1104a0d8c42c8831186a0d046974d458f6e34ee16b80cb05e9343e0e680491a1e08e2698c9250f6d065e0cb861e8b4314042d04d2f87260e54173825f0116050c627c0c50dc12b7e1968ade8dc71b8c36b8c4f018534b60688d5918c20202695c1c705f12fde1968be9838e344a478c54311e12f660638bf6978b244c3f58adf92662494335875493170cb40688b0f15bd232e0658732910f0cb4465483f886210bc34a42fd83a20bf231bc7e9065a228c0e388471775118e3ca8463161e06f40e6875c88c71e545878bd885fb06fc3ae410793160be2059c8250f82134440780b3110621c41b18a53097a216405c887f19ce212a059c85909a2203c3e08825017221fc059810710e10b2e53b853c820f20941b1876105fa197c4ba883f17d102ce42c84d1101e1f0441280b910fe18ac05987f70596032c06880d30f6e1f7437a8887020e123425c841d082e212c5e283e6859702cc3fb88710c66117c3ee896b13160bda05cc54b059502ce41287c109a2203c1b187610fba2a5c43f80b9017a02cc2318a2710f9118e2da863719c62ee423181c303ae100a05cc4d1101e1f0441280b910fa06c41eec341187102e6268880f0f8220941b18a9710fe1f7416f83310c4a18bc2da86370aae2ee44b78c550066070c1ee83b30172043a31bc62b0c6d296e52d883085fb25541e882fc980317146004d2181a600625a7c0d3169d346e07484769a13167458d4c1383d6152c29588e3079a304a67ac1eb15d133c612f826317df2fbc17f4511925a00cc1f540418366144200ec01d00812f760e28bdc99cf0f4454f82fd81ba0bf2506c1d30e8526be0e281d90e950bf632582fd0602078c30b89af0d2212f42df8a0c9043012c4104ce387a2192c2ab84ff164e31544e64597936a25241dd8596995f189c6574cdf851a05a41cb4cd78aae13fc4b44cc18196034c37a874698d7104c2894c558a7214cc0cc8be292cf023437045cb83c62b02165c36303d6235466b8d3111a20b2c166814d0b96038437686f112ce1b32288c3bd0a21279e1a287e4937707640e2873692cf1b44146801c89a3134444248218786075c4b344d198d60b4c4f3832709a200dc024804f1982193462a81fd10422fb465580e3010214bc4dd4cc19982279c19384d100aa0f5466f44d198d6134462a887089a31344660c64f10e125c61938cc107d624b4193890712e20f0c01d83b089a3279c1938c6b198213444384c2d91022d2443f4c018a4e18545a144d1864e03ac60084d1129a30b266fc4d110e111f6169832708f9330606580e3021d31ae4f38c6b0ec233044384c7993ae2202635c7f7104a22b44f388710c9e31e24acc1fd0c9a15646358958998307f4326832701d613445048d87129a354c1d949ed879a27b263cc3271802032463c4c7b80aa0c9c2b2897107da0fac1e1894714f2038c088809b101531e619380eb180213444a680cf076531c603b807907162b6a62fc68519f634243414c59889e0fb2591ca23022129661478b2289a303ac26849e794b21fdc4f3882498ab0c84169864d01d62ff4268886f185f032c616c0d307651b1611d81a48c6f247431b86c49847315c28848b7916222da600c64f01d613445fe810f07aa012c6384bfd8c9e03ac5ebc10f021a02544054a6f8c9e18cc5378478979b18cc5e4cc7113f92dd60c78528969b06ec1178299054e02025a3c61514a92cde1a183410f25) (ReplayFast.packedGroup 6 0x85c5d482150b7e161c0d381e30506006c5cf81a70b0e1fec164865f12ea06943fc8bb90fdd069628581b30c3e1bb455341219a661e4a00dc01b096a034448b401b8bca0e3c3d387911b520b2432f89750d26037425e8121096219ec2558af70a0a161411d8241067e0af424480a904b20e2400d84248243245c34380cb01a618a431686650e8e048400881a502c608fc0404283933a34d2124c249050602020a3c28f032a00846ba85e506ba065c3ca88090eea12d42a9865f0d262d544ec8397028e1fa44b389dd01a217c410b8587034e245a145c14316ba185c180419586860a2c1ae83951ae2171c145835d107e249c3838b490592197c0ca8ac08b8f0d74147834307250a2e010835d10121dd41a18393051e1ecc3e7828b0c6d149e2e381e717dd0a2e1a680c5004217941ae81970a4e22f43e787b310263064078881083d31b943e6402180420d0414540f18ab21a62010c02103d20c9c07885e506ba0a2c465865f0a9219340fe87f501d629bc18b46e58a7e151c2a68d9a851703c41ae83930516102e41f840a8b33038c3a3452786ba20fc62741e981e20d740f48341072624f414587bb081734544e341e981e200841ae852707260e5c46586110e42154c2f281971aea03c43c984b50cbe008429382fb0cda0d7441f81e916aa1a445ae85c312ce27742f8821717522e8c38286e503661fe42cc8b3b19a2102c58a41b38366142c5c086cc919735246608af08a4f17941478d051a921e3a078c02101e20d7439285e50a4e356c32f86930a9212f40fe87ef15fe1fd2293c68b071e1f345a482d30fc232f429788cb190103c6010834306ba0e4c2f2828f01e21c9468240f186420b4c64782f0804335d42f2835d032e00843b684b50cbe1df43368b550d2603c468a83410a4d34561ca83930116369a078c76f176a0a3c68a40218bca065c01080f11b0900861a1835d127a008205dc2e3017530661a68c189827190c609497180aa25c26bec64d1af933d63268cf48a8b190c2a24d5f8c92357a373c55f0dcd296e0238a5a99cf190467349518c9225426bec3231af933be1058cee96230dcc58849678856259a460c6b9118130be35c8dac98030c84617463f8c7e3002268c63f09a114be326852e9aa7001c6a94cf58ab23622656c1d1195905b6003816c8a8b151467a4b4d80222d326afc3271abd0c6632683189abb19346ae41178c92045a541c423150532863138ca095ff192c57f4a35808e28d24bec6b512f929960c38a6499ef0c844924cbd865a32f2391c6270e4533462578cf6999706146654831808e20c2549c047152525de068897681df193c0774613871e184a5d5c64717552a863228aa088a7193422942658a1209925ddc32b1a2509de2d78cd0834309dc0d04b4785a62eea0f4cb4703d133066a48321198232026cdc7f90ff61a6627f869881e314fc2a3854d0f0e1e1427f80f09b0b154c3b7461d809e08ba293cd850ee500863b7877d05f60e4c1ca82930516059c3b886d70042356c3b944a18aa60852010c77d0da21cb4383876f018a0b9c01086e30c3a0b1423981ed0942149c25f8c00881f17b42f7840f08792bae14980c382d20e62010c0c300420b9a1c8cd8d05f1065e575889507220e3c0cb87ff17960d744348d9b102e27064e08395117a368461c4d9b90d20d7462788910f16252c4284c4f8b8a1a4434a8393072a185c0a382930516313c173419787222bac44a878b065a065c1a187ab1923034417c81c70fc9065e64888170f160cb41ae886907260e546b882930fca071c68987ab02ce249c36886ef0e0e1cb40cb8d658b8a295434a865d097d065e105865f12ea2b041648aa7032e07ba6aac0d301961e62648c78b065a1a2c1c78c2f10f12bae575886518d30d745d2c345118f194c348839304c6231a575c35d068a2baa2f4c6910bd20e4a575c6530d2236943394a7380aa36722f3c7e9065a366a293c7870f0229cc3bd43918722179c3e48b9f112907a62e285270d2a17bc0f4814712cd179e1ae83910bce21943e389f9069e194c52c45e786ba31a43dd834f0ca629845df849f07260e545ae8c248723179c3e4889507222244345838f0d860d743ff865f0aa60a3c1cb878b10d235d4348869316ba171c25e8aeb0f5627740688217034e0be4190881710a2339c43c4aeb897a0594434812519be1b6c39884bf09d213b424084170975179e1c886530bce1f1c1a28a61050e26cc252849f06ba35543484a599b3e1a4a2f3c65314b21ec43b7835d13121e3c3488d490f660d1403185e7136529661a28a5887230e4457587c9112a1e2c3ff8697102e0b4c1908ba495d7194c5a487c710ca1ff43c480b9102a23ac6db4541894a35921c8caeb07221f246d18894872314842a08db507221f1c43288f5817220521c8c6530b8a324447a83910d2123d62c788f49b6b1f0c42e80b910212bae6da888b112a1e2c3ff82d306422bac0f1887913bf193c4ef4db5868a194c6dc8db51b7619cc4c4858f1b7b35243d24dbb93ae1e126dcc7fd0f1226246dbcd490f5136d64eb87f89b6716dc2d18b149b63146457785b70b46003260cc393072a0a4c1458c18918319b446087d50cc619944f78b61802a00345b04da995e227bc6d786851b521a0a6d7c6630cca2bda4f7c4b113dd36b62d789a70d1236ae2588af89b53)) (q (ReplayFast.packedGroup 6 0xc34c881500de1e5406f86ed100d037e40b87b3101218e41c788c70e22179a037c989050e205a002c6390f7a197c31c8693097a16fc34c800500de037c41f80b900060d9206fc003102a1e5435c84b5163a1f3a002c69900de18e441f8cdf050e02e400286910d2a185c32e830105fe05340f386d115e900161c386390aa2337c41f80030c2e185432d830105fe01040f381e50b9a1d0439f86db01be00121c3c5bf0c72000c34984bd06cb0d9435c88c1089613b4272816509560e5c142838686cb223c2e38ce710ed0a1e00188150f9e1ae44f78b1d095633ac4d3406f80de122431c828710a220fc05c89c7112212f41b24287868a20fc31c8287072a0a2c5034489907e230c40b406f868618e44c4883f102e02e44488cdf00060a1c1ca816710a201bc39f8365097a1a4c34a865b0b990d96673887885a31a640018789059e1e2c31c877d1749008e001869900460d9444486b90b9218e434c802305a20d94001835d0912217437287f9018a0d341738393072a185c0b4816716f91b96345869900460b441b2800311120d7424487c3064e1d8c1a18393050a1b94607884c8dcb0b4c1938c81032a03ec45044898006222435c84890b931e94297c4b5163a1f7a244c85d13f21fe43ef82d306421bd4178892514190d96168802306ba1a641b285c90dca14bc475844b0dda1e3c24487908a5f000c31c80c5069a221c1738393072a34bc0da861702d2059c297869104c635ca372c38f0362221c37288eb0dda34ca475c6b90f360e443ea46e58aa21ae4001852f0dc9221e062896c8b931ae42e4888711971e4c25a8b16910f000c6a4879b119614ba2e4c00311820d0c297c44b0d720e4c1ca828502ca243c27684ab097a1a542df83879a1218221b2c35d00060b441c387fd113a0d9434c80030f521f1c19385c700aa25cc075887686cb000c3e387fd107e03141a68393072a171c173816902ce252c30b8365111d0e1e001836785a60c843f182f103a624942e442d180461a640018789059f30bc3b840238a5e0e1c31c835d071e008c5e5883f0726197c616869083d3098c68a40238c72065c34c868b071e221c190810f004607a43d587c91122197c6008a7303fa157434883d3191907a6190868b071e07a4167836718e20b446c6817d01c60432443c83f0ffe184c44346fd8d220e4c1ca826301162d7414bc2970dfa05aa297c3870e4a23ac345838f05a60c840878023131222443e481950a5e038c65e879891d726243ff48c3868a221e31c88c68e63003c00387788ddb1ae44bf46e58362315c28785871a821e6a34cc6391ae9043e1908023021d1a5e02a895e8c6f06c4611461185a60c844f845e9894a16522e4c01903821f8a2e3c003109d0d9652a8365114916662b984f90a49165e3208b508a4f011c68744898ace2582231c50119d1114e27f85551416145c229840b80660ec21c8c5af1a810466209811886cf0e3c34582cf05f10b46169878f032a24e4024852f0b310b3e06880cb01a61e3c297874683d32fa43e2410f8c72065c169810f03d21eac6b787e483d32244434863900062e9c445855106ba197c1a18b6319be0e541b3816700de1cfc0f4861b059e0b4402088c28507034c0ec82f4821f262431c835d068a2d8c20540238d160e3c1c3828300461f24600887880470e1c141838f0c7235d40cb865f07221484345810f18020f5c0118d93021f18e43dd8c688047043c2b3802312e10e4647587c906ba18e4345838f18023662141c2830cbe18e42a5834307220d14445835d09e61a4c25e89ed10f10e4649883451ace3202141c283071318e4143835d08150a0e32f82830c72065c169800311d61f9413281d505ea032c06987991336158442842838cbe0e2431c8b5905050e2632f86390a96000c5ac88eb11160d9c279804106ba2e0434888c30b9220dc0d584590b2d0e1e3c583450efa0af631c835d118d0a0e1ae8a5883d31a442e68579136106ce43c80eb0f15069618f8a1a832b0c7c3268c9c82af003400b8b70828f055c57740218c72065a001c6390005006e4e783e68007006c0ca85e506ba065c14181a50366092400181e90cbe0d042f4400396aa0d74010819500060d0441f8393072a0a4c14586e0800717941ae8197003635d40ca8283004206940d98249107e12d432f8ac112ea2d5434986910a92078c06e8b41097a16fc0018293072e051c2c386870c5218ac31084791879092644380d1065a0b5c1c8402183660d740108195034a202432f8b550d2634541a087e9065a118a0d9c5e5032e0d746ba8021032a006c14181a502fa12d4345838f070e1ecc32f82c90f5e1d343dd8ac116aa1a4c34881e31a2a16fc30880d1027a04dc4b58a5100be045439b833f17a6046c11d8248834b17940cb801b0ede1dc40d285470a9a1e1c0788784834b00843ba85e5032e0d7400d8d75032a0a0c3b784b5158225d45aa8b4903c62d043c381b305260e5c0a385870d0e18a431081a485070e3c3ce876d0f1e197c349879116aa3454090832d038e07be49289331b2a0be20d9c77d000701bc36d86d10e121cc43788d6503de000c07041a592ce17bc2df85350abe1dea0a3c28b12ce17c200dc195004235d42f2835d032e1a2c1c7820b051e0e1c0a386970aa6149c41f8393072e059414589670dc227742f785f10106) (ReplayFast.packedGroup 6 0xbc4318814693df21fc35e89ef169a1a1434184ab0b4a33e25a6c6650cc633e253dc4a719090cee3f0878712461bd45a6833a935f191c3514875875e0ea41bc89e48e9721d45c1874a90eb1d2c18e8b5d124a1e1a3a5c787135e21fc3a58a7b10e92446069891107cd29ee07584c508ee045c1ea4a5f819629ea3a5c787064226bc32482d316da034417a874b14be2d725b6c89115aa1e9a4d7c9af19ee1e1a4d7c89310520b4c3c38005064226bc1784a5f86420b4c00980e314be0c523a5c0d102f206f40e6874a96bb2d343f0461d864e0b640fa861d1abd05e619380e305b605e46af44878ff60cb40e38d3b12660cee17c80d30e9504a643081198cb20d141ab82c90c7a0c0419d8141072a19cc33a80a9090e04a408c4b518592050461c80bb05cd2d360e981c10e951c360f2870d047915d651282c30cea104c023842108ce15d259dc2c315c12c963168cc69637186c1734b198b3616a400646f9938a1be258bc3930422085c0a2826913b9162e16186590b152c2e4ab85b50fc109865bf869104c2353251cc32114712c1e1aa88308aeb15d430f44219a5e108257fc4670c3d2af602a855f04691216242861e940313fc50049c9808e117423a89c9099602ca0aec49502b926c62ae8ca114351b4614482910da111ee22f80e508f5064663a8c7681c30c0c17f814b01c10296133801f13620cec34885790322029458244fd84ce007c1b68975158226c434880a3031e2c1a254cd71095223f41b084fc91fb2f3c25184a911fa309406140af81f202bc5f94a7394e60d2468f4a738ffe0d2c3c94a6f83c62a4a0eec1dd033230f2534c7290fa1296632f8bc688af115c23d47298b4a1ca2526cbcb117d28e61698bfc941b05144ee45998ce619d420985990b291b1616482ff0672078c3624a078d7625e227ec4a307260e540b38c2484c7153467e415184c6017c27e8151027926f63248313137a218a4fcc0470cc2343a4e3cbcb05d90dbe2c789c684cf0dbc19c82670d2127b62ae89e78c8a29a24ecc1cb0fa1271e670867293831d540e087d0937f07d45a6499d8ac635aa4c4c6490aba26fa4bfc665024525ce0fd8b0a92e31984343496d8c8a31524b0c6690cce0054091495f93ce1f424adc2d3063e32ea452c667182110061a286590801097632c833902820e4c12e88a492970dac0a6883092730b4c18e8312925f07f450d86310a71243e2d18d4e91eb01cc1538c2091d706fc11848cb831e1b22463c1b518a1230e18f8d2a91831abc1a18da8899b066c02d80808937133424d48438a0629b44e247f38b1e2c923a0c13b012204da39fc1c70e7e32a215ac2b505521cfe007800700221cca37ecb95163616743f146e58d5a24ba365c8bd10291a5e5c98b190b3a222232ec15507090fa602983e88bd31acc22584c509d913e65f0861509e613e433a85e90ce5196e3c78d5b0f21179e60f8d348b9b0d0440045c992b616cc4b745c786ae203a25cc4b90d09160e2c1827b0bbd055e20481568a5f0d5c40b44b99326191c67d8abd0971055e00a815689131eac259888288432f84459439190aa23f21c4cad50f510e1e5f08c6511fa12942c986788157129405542d196b2194c43442bd8ca62d6214bc0030fc50a1e2ce8af684c7001c02f81d31471079e1a881e6832f065c1a287c8832f073c19683451949037e41c88430ac616ac0e582a904b22aac05cc4211af501be03785c70d32043c460806f80de043c0f48003000a1a640cb886501be1ff41318557111e02e41b3881484c7000c432850916e61f8c4b481d50d9618c413182f081bf1a64002810f00de065c001886513f2037a131c32111e901be131806f0b8d078614b87e280df037c08786390006001434c81e10f760d7403741e18d72169c0f087f284c7037c08781e90006001434c81970f8e1f8c14b87250ff9065e35c8c0481bf0e24001835d0cbe037a087c1e9000a098c14388690f921f9408787ff13f20af2087c8690c72065c38588910172043c40b42bd850e098c3e488690c720d7432f8a58850f2624143835d05790b3e5b68ba2850f0d7414342bd8ca60af4329863914b10af631c8b5884c718e4001820b06ba098c4348393072a022c32f869116ba362a131c35d04c50a1e32980031312037a131c6531312082c00180de83d3000c00286990f1207a44cf85a70d721a246d5868283d3000c3c48699059e1df415e878a81bf18e437e406f87260e540b481671ab1008e19685670d2d001600280230f4a000c444869900de1ae4297406f800a008c1ae888b068a07a2011c003000a222434c87df1312222c35c8b1d134e27bc25586631ad90016011800306ba1a641688005050e037c0378263070e1ae41c883410d72232a1c8c2491b510e1e13187a904920a2e1a087fc84c70e1c3e3406f81be01bc1ae8023000a18e4001883f07260e5404582630516185c52686e0870f1ae43d783910f1d037e1a1806f06ba008c002800301bd0d963fd83d10fe90a5e19681c70dea249469082f8850f01bc1ae8023000a0b44143829706ca1f243d587e517ee184a1b2c345052f07a43e486390f5621a44e087ff065a3242131c08b0d222d74131829683d3194c31c883f14a61a440f48392850f000c1a180de83cf0d343ff40df907e18e41c9839502d2059c67888a480df0d74011800505a2))) (q (q (ReplayFast.packedGroup 6 0x24d600389348e9b001c3a648d7800e235a462c00711891c4e00387128763001c1d843b7800e0eda201c0070805251e0038946880b001c20243b5800e0ed206cc00701b121ae003886a8e4f001c3934863800e218a42fc00710bd216e003885a8af7001c2bd48dd800e2372151c00705451f6600387d88f3f001c3cf4081800e0202523c271040928ce5e680eb064a31d24c9c007098a264c532885a945b200c567879492db18b438f875505e20cac3bc471f92da1c7c037496d800e0e3c3bc86390d1602cc1db83b108060014001806f0a12006434b86b90a3a1a240ea84b515e1113e24e8a3287d3159c22783e88b07175c1be86a68a4314842c1412992da04a24b9c973025107760ee8128940328040944a1b957a04a24d8c9b1025126264c4812893db27b409448a5914a04a24f3c9e70251282e2908b34925f24bc09445c98b9204a22cbc5970251114e2298128832b065409441a5834a04a24f7ca1b0251276e63e812881e303c409449b78a423642453c8a7025125664ac812893433154094496f99ae04a24aacce30251183e307812890df21bc0944319863204a24a8cd5d025110a621481288403080409448f791ee04a2391c723025124ee650812891cf30dc09448c19b0e04a230cc619025122864a88128913f2a84094489197d604a243fca4902511b9e373812890c335f4094482999ea04a23fdcc3d02511f4e2908a2c8f8b2a7c094405780ae04a23b5c9a10251152629085488a7714ec094470b8e1604a23b4c52118191d9e49d81288ecb2ca4094476392de04a23b0cc4102511d7e62281288ea7282c0944751989604a23a6c8e702511d2659f81288e632ee4094437186e204a2367ca6b0251193659381288c9726dc0944645948e04a22f1c5210fa5177e44f81288bbb276c09445d992aa04a2101c203025107ee0fd81288a6314c409441f783ee04a21e8c3d1025117562ea81288ba7177409445cf8bb204a22b7c5cf0251141e283812883fb07f4094456d8c8a04a22b5c64b025115762ae81288ab31564094455f8abe04a22b4c5210ad9156e32681288aaf155c09445558ab604a229ec5210d9d081e29082068a7314842ef42098a42082229bc53d025114d629b81288a6714d4094452d8a7204a2282c533025113fe2e9812888ff14b4094441b8a0a04a2204c4ff02510f5e29083d687ab14842f1438b8a4215aa165c5210ad1084629083d4821f228409440878aaa04a203cc5210add01de15985630c1900f61d583a9054a0cca01dc347151500e605d8831006f050c1ca401188361152007c211010e084a003c0070c7a00f401c875f0ec211dc25e84c511fe1daa003c753000e193c3af40078ea60044003800f00ee00dc39e837b0e622b6a01bc0770ed21d44023810f0ea600f401d8011000e00e4007865f006e0d1c39987470f8a0c5c18886310c5a0d5403c86bb0ece2954165876480f3352c3428cb9095e102201bc753007201dc3b487510586004400780070f8a00dc3a482e7017a0314084817b0e8d01de3a9807900ee00ec00880070072003c3aa847f0d160e2c18d82bf05a61d4438f863916f911fe008800f000e1d543a9803b00721d3418b875305a61d440038011001e1c7c01c803b06220d5423f87488e9b043c0088007001e1cf433087550ea600ec01c87610d5e1d245f683270ea21d3444e8763123a1cca3f0c62d0d091f160088731864a1cc23b4c753000e2d1c18e8ca688ff00dc01c8395156228da087c75f0ed21d4c01e8011000e003c3f08751069211fc3aa8749021e1cf43b084c5156d11fe3f08751008e1d4c01e803b00721d241928317062218cc1aa837b0f8a11fa3f0c7530076004401c8bed0e611f16571876a8f4f005c123478794e619ca3bfc0b102b9119e1a588ae8253119c41489ef025112a65a28830825322443f081290ff60b0c254887f0f0e119c414818910c21d941fc87c50e971dfc0d782e4895312a443f846710521af4460887f02521fec25a874a8eff196459d8673035215d2233c7a7112204a43fd865905860e3c3bf804710c20b9c339867505ca031c2338bc30ae9224e58b83988f4f2e9c449866110fe1abc3f087a70b4a16e45ae47a7974e224c43f86af02521fec51b80c51a821e9a5d4c29d19a52e9e09487fb174b0d041ae865f0586011c51b80a5137127be4f787e096fb28dc4dc835d16f92d765ae86849713015407586a9127e35da27ec65f09f9288e19283a5050a1c4c073810914460c425bfc1b1117d2df632f80a496db19644eb4a7d8c9e29f2585c661161524660628918969b0154197823896171ac434249a78cbe1a3a475c8c70e392306342868916fe2d32254c4a91121223e0248c98902707d4475474b868e1e9a254c12906921fea19ec2c30679121e06982f686770d442544129867620a43a588130252224443f878716160014449889b0d5e2e244608487111e269c3f04487867620a43a5881306ae0b7c1c987e1051e121c3e24b0b90fe0cec414874b102604a44488b6d11261abc5be887f067620a43a58813025222445b688930d5e2c2a5b6c33b10522244001888f0d722db25cfc32b19dd2e4e31e88ff8cbe23fa5c1c49d14952dfe2dc87e096fb12c42558b4d18de33e25b8c49d0b0e2aca19dc33b06561e1a5b6c5a70d061a242588b4c96bb12ac67c414785f2) (ReplayFast.packedGroup 6 0x310a4f6c50703ee27b2506c5bf0a6d281e2b289e292fb25f41d389f9830a216a05ac0b50219279e1388a7493bb04943e0885905f2069c4498a63161e299a4d8c3210506073c6a2498185a60c8449f8ccb14d621ac518810890c3157c02a886092f718b466c494f810e10244f3494b8ada13fc35148ad881218d2441c3530ebf129c33c46e581ce06421cfc36d14a90bae13a82b883bf0b5416b87b682e7077c0b982a2806b1e0c01a87f7073e209419589230fba1bd41758106873f0e7c425448783a6121a1cfc7dd0f061d7c407863d073e1f0444180350fee1a6444d88850dca22042a98d0310b222b44b585c705920da442f839706021e8c0b2814301ba277408582170096069c5e987b691ff0f4423d48ad8fba1e0c3af880f073e220c01a87f70d32226c44286e51a0603443d1885f8686018a3afc0350fee0c8464086f505d519fe2d3875285070c841698282888713fc350439f8f0600d43fb832d1266249457282eb806a1fdc0698d30856f29ac0884167836204b6161834705c900e6279804700721b8c1ac8c5b072500e61ad8167072900d601c82b70072220c01a89f90d0603143d18039110600d44fc87dd0b4a16e409640bb8aaa13fc05d42b7946e209205dc6a30d4218146b4816104e6218c1c240a584de25ea01cc0350f0602943e088ad187e1e8c1a380391516203a01cc2c3065e30fc3d18347018a02ec440838f056e0eb41aa837b110a2cb401c42b7865e29ac49f81f901fe0bac11740bb8176203c19782b303bf04741d3837714d505264d8804f10d502ee1598c3f00761e8a052c0351106029405d8880823b0c941d483af056e21aa05dc783023a02ec4388981018a1e8c05d887d0416298c42580bd08de275461589490b0e1d7c5208688823b02ec1618abd05c902ee0d381b1140e21f2052c38f110602ec0d8887d0fba2ecc052888481771e0c01a888301760474442412d94821a1208ec38f05be0b0c17482e50fba02f40628abd0f46110c43e89ab13aa203c0968d17095e04dc528811d10bd04b610585a5025a216c02d814903be1242096c3ab113e0a144c140bb8f0600d416188ff05d21f7440780c5064a1e8c4a788c4806b220c01a8825121a2dac05d85530586197c3ee88ff101e029417480bd018a1e0c3d189ab14460d541cf886b14a2016c33f812d0265029647f880f104a1f7432f82c30aa6011c4a580bd05c603143c180a50f4626ac1aa8a229297220c3ee81b110fa16d40d388ff101e2094161855305ce0d1c3d1814910d6252c3c189ab064a348c1428713042a039c60a494b91fe203c3ee8883036221f42da81a705860b9c1a387a3029221ac0f18783064a348c18880e70e2523fe3ee804716aa197c4418acb158229641b688ff03ca170c4a588f51172289c0d3887d0b6a1cc442548f58586031c06280c1160a2bcc19f40bb8f821e0c4418035104a2dac48680470072171405d8a59101d22b615287dc9043037441840bb806a2094441890d16d600e405d8870878f0cbc1cf89e5061b039c18840bb865e2ac407582110cbe2cb45a18355097a27c41868310816f17140238a588073209401c83c7101e0afc4128047016e078c0fd82ff14d602ea05bc84b00aa1f7441282a5065e08bc4c681a7039222e43db80bd018a02dc3d189ab02110f1e19782d905b607f418c87b7009208bc0e487dc8073209401c81e303fa07ec4078a6b152602ee1aa88410fb900e6412832f0072203c05d8a1b109502ee412832f034e22e405e80c50f4626ac54e897480730cbc2ad831701d621c201ac047110635d44428b770d5a02ec01a887d00721f72167c32713dd00e642c80f10f82340c2a98725146e0d044dc8063018e030449e8b63073206a450682ce806b02ec44180471aea226c44287830a1222b43d187dd1a96208451b889d137202f43e081a7007205e40fe832714360b643db83c700be00d2456c783069a221c54581a70362203c42587c1064e07f450d48218fba011c6ba88850f0628dc44e89b9017a03143e0803910421e8a05dc883008e35d45bb8547110a1e0c05d887d09e61f7451b889d137202f406287c1034e1e8c01c8179104222b416c85870f6e143402f804916a500e61a0804710b2203c2e38038915b05e4193882105b21edc47a8cf3053205b4073808090430c9c0bc8ca31abe2a8418dc0711b0102ee0238d7516ee2214356831b0c9202ea18dc7dd008e35d444d88850f060c6c3e080bb115a0c9c0e585b51a96334468b85a1121e15941e4887119e623d4075822110c60c4205dc04710b2203c2e38a37068200e44dc4037806e02ea18dcacf051e082c02385471aea226c3c1885910e203ac51b83411372031449e8b630732069c3d18355141a352c66882151a2e078c2d0890f063629944108078959f203c2e38a96957b0d1c3ee87a30b6a24746588cd10cc6345a55dc3a904e2054c04c80808dd3034c4918018800f001c3744875800e21d2558c0071711288e0038a229543001c55d49bd800e26f2205c00708150fe600383f8899b001c2664453800e114a54fc00719b929e60038d2c94e7001c63d4a3b800e28ea18cc007063110a6003842894d7001c6bb4619800e1862430c00710c120a6003882893cb001c4f24999800e26624bec00712f925ee003897a929f001c4a74a65800e29e2524c0071805)) (q (ReplayFast.packedGroup 6 0x106634284ef09d2124c33184190dfd1d161c78b6f0bd318e42f44641871e10bc21880470c82269c5b746418c8221943a28cc30fad1f0604082a30baa182a3dbc18909dd1d162aa84b1089612ac2b786fe8c83045c3dd804707ea0fcc1f8806d00d601a4218842b0aa61d142f585ef0b0e0a143eb891d0d1221740d884b50efa25140c480c5075e22e4192880889fb190427e4575869215d212ec34504b91d7e2c7875e800f0e3c00342678cbe099a1fcc38f07f11e8e32c843884430cbc1104149865e05220b9c32502e5092610582488f3b190452c4783864621d22c1c6b50b05149e2b18aa489db1aec293403589da00d2273c4e7006913ae275803489d313a401a44e589ca00d2277c4ef0069061e0c380348317062c01a417182e200d20bac175006905de0bb80348983130401a44ad895a00d2255c4ab0069138e27180348313062401a44df89be00d2270c4e10069111e223803488a3114401a44dd89ba00d2226c44d0069112e225803489b3136401a44d589aa00d2263c4c70069136e26d80348993132401a44c3898600d2262c4c50069135e26b8034888b111401a44b3896600d2258c4b1006910fe21f80348d671acc01a417d82fa00d20c0c181006912d625a80348d7f1afc01a46b98d7200d2357c6af00691ade35b80348307060c01a46bd8d7a00d22b7c56f1395149e35686b90a4d1d261478ccc8e8b10bc21886510cc21a3c43647398b661d2208bc1b7022e03c43eb46ff802e00540068716822f00d402385e9022d1bb62a685ea8d8f1d1440446c18ad60f442964117908a21b433086af0efa21544c988450efa01544368661036e15b42af82df07a21b9c08b89c90d9e24b41e082dc8bd3197c5ac41b7806a17a4279885d0dda21b40db8865108a1f5c360877c836f17a4279885d09f6186c39c881f0d8e0d0417282e7003e06dc37f80c1149d1ce639c877c8e9722f4172801f036d1ce62a38431085a011c3a588090e720cbc3c147398e9620240c486ed10da1adc39c837f07511e0e61d87ba8e7317a430d873906aa23543dd89e5075d1ce639c83ac8e970624376886d0d6e0c9457389f30e731c4c3eb46ed8bd218542178431008e1a3a2f4c0470bd221742a186228bd3011c2f488650a8e188a2f4c7390f76211401a877d0ac601542258bf107da0f5c2f4886d0dda207c159892b0a2a2d32376c06f069e0d3443486ed0f3917a622586b3135a1f642f4474586c620fa39cc0470a96188a363c54b008e188c3be869910ca1f5c02384310c2a10bc347886d006a2114360c6b30b56112c2b0860d175215ec3ec84c909d91a662a5843108560a3c2f74623885a10c429245c7911622743e4459786da165a04cc97f0102026409c458b91d61652157c66d1499077e0d88b3a835706c405f4151868a018a0a0c34f1a5e30e45f080ab179e219a083cadd19b6031c69c40b386562d3a050c4bd02c500d601a85c70fed01061a482c30e9500d60a087c1008222042a980350cb21f7442c80b3104a2efc56a87a30f060cac5a78d13034e07045b485890f6e163c18280a1170a344433840b38282010401a8d03068a041c4078ab10f060c840a080d113b901063ee858b0f461e0c02080b3104a1a6444285c70fee041c407832105a62544157884a820f00d442c811881f30b0c1a7874a816701043c1858b0f461f7401a82ad02f603e43fb8047016629fc2b684ff0d6a0eac1bf885b1332294422480c912c2057435040f98f461f7401a866d0656041c6648b4f03be2a7a020c7830b161e8c0a087c10fba171c3fb8041071e0ab4195810701f22214565880e808303440a087c10a9618ec2f280350fba21644128659068a19cc33a84f917c2161c24e84a5170205440ef8a0f10fa319402088b3035620dc23289488b8f00d41a482c302821f0442c874a81671e0c2c587a30fba00d444280b30d3205ec003458b95aa00d2083c2ad06561ad44be40f9904a1f7416980350cda162c4a0818514d621ac1d38cf70d8219245e0893901f207fc083458b904a0b4c01a8c67110a194c179803501a21ce43d14359854e0a64040422194d607e44c3893e829305240874195854a23220a0c03515621e0c3ee8141104a00d44d58bf70db21fdc3a282c3006a0d2432c8355145e127447c40378582011c61c82e7006e0c020a0c0350cb21e0c1a28859032a050419683270fee203c2e38b50832b011c31d863d0fee21c440782d301d606520a0c0350cda0e3c56786c7006a19641a286730b0e2b3c520887d02821f74153829901020a1401a8a670f060d141c780630726203c1aa80e7062208843114141806a1e0c1a28659159e290443e88810cea19cc209858714ce216456d8559028208bc0278ae5101e171c1648400828318ec4408035071e1e0c05983450cb2290443e8bcf0cea127433984130b0e299c3ee885903c62b8c30e81f915ca26c404180710fee0b0c51b858b028202f41ac88fd17a21e8c2408aa100b605e459c4ae5871e18ec059861d0c921f746af88630c6218b416d86a30a3a1edc2908c5c95c7203c2e38d3e95b70e3c1188239009e188e3118a010a3218ec31486310a0602cc6af8bf904112b3e3c18a670fba0aa44258abd8ace31fa558cad50f4529d64f4825294cf00d43ee81a7038e2cec3fb4a6385b634da520cc79006928c60de81f70aba) (ReplayFast.packedGroup 6 0x262116c105113619943318629036e169c28c806f06861c844bc812109da17fc4f58b14840308043328663160616cc502881c840318a44b18105113606de03780030515041608281b70c5216cc28e841d122d04160db86290b66147420e866d14061a240828a1106560e8c5da41059136280c31481b70b66147420e8201082a194408287b512c6280418f882b073e200a100c89b036e16cc314851d082a0efc20e865114061a245cf881d020b18e40f4810506ba1a4c25e84e6836f226c3328663002a005c006896c83472c0c00a8017001a1c7a0cac6650cc616cc0b9c5b51601054e00b8cfe82631ec45bd82ef0bc626ea08ec173023904be3328663025a2bda08bc497093218d2080c02901a21dda057c5630ded00a60688771019a03540f487790f1a0704057878b0cc200a4077c6af0d0902be68c80d101aa03343bc81e90f1a02bc080878b01de0aa43c486f5045a266c64388a881df034406a80cd0ef207a43c6810101de1e2a080c1c1005225c2077c0d10ede02bc14283450cb20e640b285e6815f034406a80cd0ef207040f4878d04a209644f5823f0486068c09781310f4e24dc266849b08ba1a1c3c580af017734d43b740af8cb20d1416a81c11ab62a543ba83570d8901b60e7891480d301a442a406b82ee0202034c1010c7602ec15e8845020218ec1fa83f307e201b40358069086210b4077880902a62edc1008195103e0b444368101036e1fc43be87bb065a015407780af022e02ec0e78565120e08e4138820914f20b542818a6d0a360efc1ec84bb09c90b463be8101036e1fc405d886900de00141a88196832b03bc40481010c76045c05d80f305a21eec0ca885b085d0b46080863b086210b4100c54b1875065608b8101036e1fc40ca87d6820701540c48111075a03a44f240f3889a062c01a40ef81de04040db87f101e6040a0a9c697020103ce08081b70fe21f5c0e081d30e2d02be0578101036e1fc431d80bb05a221b4323847508be1cfc21487bb10ba154431140af820218ec05d80af0bd211d2057c201195e11dc08081b70fe2045c05d845d08be02bc01a84e9089610fc43284bb0efa03445dd82f5103e0cb421540af82a602bc0794201820206dc08187f08203080442e83910c8102be08080af05e90e46100811707ea0fcc1f8806d00d601a41c8884507a2155422586c707da31cc20e841f09ca13bc301860d098e2372363c55507ea0fcc1f8806d00d601a436383908d9f0f441f246c787a21a6622583e4885307643634201908a1df410088548833073c69d42018aae0f442ee84090ece09fc1008129898e04a2100c3d10f8a03a4094c081139e11341f6411787ea0fcc1f8806d00d601a41c8877d108a10a42628419176e045c3f881b7040204a220cc4290d66190208bc4290d66219408b881f108a1f5c20c85650aae10ae34c87ba883310a4359886507ea01a4036806b07e20fcc1c888450efa10c421581d50d9e0f0c025851f07d6161c20c85ea8d9f0fd4034806d00d60fc41f983910852191c3be84c5150a1bb438b8843133510a608b881f017621a4436834500dd045e422811701761adc21741298c8e0f44214855708121b3c23a81290ec2146428d845d083e005a08bc63b07ea01a4036806b07e20fcc1c883d10c7a202408b8ab70ef9190632088648ddb0b5c16a87168c8302ec434843108561902311c4f30c450af643484c5057a21b208bc3f507e60fc4036806b00d218e408b886c8d8f071438b46978a8613cc31d86228c8b114442d46418b1e1bb22f4c647085f0b4443644198a8e0f44422409b89d2026c27240bb817621945b2842f0832132e3318ce48927191c262872a885f02ec5b28865163a1f5a20cc4b1085d02ee05d88550bca106443686610c8e1abc26286a50d420a04505868288331064001881e883317a420c445389621a2220cc6bd10aa21b444d89a3098a124c2be89048783112c3064117898a0e42081c2d305e20c843be40bb908a0fd41f983f100da01ac0348419103e040c3f881170efa0e442b583d111fe272405d868b000a000c284895510ca1a5c22940bb82061fc420c877d07ea01a4036806b07e20fcc1c8856b07a2272443680bb176e155c39c86cf0dfd02ee20c881f02061fc408b87bb0efa0fd4034806d00d60fc41f9839110da226c2b583d1139210c421587d70e922e5443284ed0175040e20c881f086210ac26581030aaa157c2ab83c110c9132e20c881f0ada156c363886c8207040c20c881f07ea0fcc1f8806d00d601a4001800510ca1df420489cd0ea20e440e288ff0815040e081877d10da198406580d30e2e0b5432288550a0e106440f843108560f4422e86c10d9e21fc37f81f710ca1ce41e0c7bb051e333442e41038efa21b41fa83f307e201b403580690c82040c16b82d50e2e012c1c883d108ea1b3c1f584cb07821bfa081c86d0c821df433083f507e60fc4036806b00d2229431a864505e60e441e885d911fe11d408183b709960fb41f584150019190620c881f0efa0fd41f983f100da01ac034862f0c660e441e8845d0d9e21fc37f88650e722174218842b0e921eec3eb832d1145124e3428cfb085f12ac37f44198e8a19043f883f507e60fc4036806b00d210bc218877d07220cac0c4856b07520d5420c84b109561bfc33186830afa1a5443684c50d41))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fea185c77d030a0c9c319830b01d604240178bc886170b6416d86310efa06140398319029207f42ad83270ff61eec1bd830b0bc2042401784048f771df40c28319064e0e923bec319064e21ac0c483a4836f046440a418d830e05d40404043836e008444b8677102a19243c48877098a03ac23c862b0f1219dc40a887701d606dc01088970c92225426284790c662adc3be82c315021ea40be818d0032033c08580430096218c10888a08efb0b0c0db889515021ea401088970f1203240bc80f90f8d06360db8895031a19641618b9b018e10bc56241b78f4e1df45bb82df036d1e9e44d809900091df63be80050a122dcc341477d912e1e2434284b50f520d3443b884f058e1d141aa803710291d8625884ab17211d16262874110c60b1a3a0c187089a00d239fc50703ee1b0239ec6c10f8a078c06e8a348e57088c119471f889613ba38ec7470dea1e4238bc32f19d91bfe225860285c71bfc51282c105c613f237fc2c115c11bde1958afc853f0a7c53546ed92121ddc194876e83a3074450345a78b4e1a1a2e1c6bf03120eb22bac78f06461af43c1857502ee27941d342d186460acc16886bf074d0b4635f8574829b194c52986910602170c0a682d115e91b963f48c490f291b8e22283c88dc30b5c69346db87760fda36bc925169e1bd439e45c98d7217242ce889b0d051b56225817d09dd17262e486d1895e2742311c355152d128e44180bf0b2616342c78353094622c403445318a62181a1f7cc350f190bd635f8be48543034431142838ace112c1f7423585aa0bd2104c1cf065a002c024888f050608d415082088d8f2b543d646c58196038c4c04419865a106234bc0cf01921cf2307c4ed1136306a2e4cb1d0fcd15be2a58551111a226c5ff80870b9212ac3078cb5089615ba33dc82901c6256233bc34106ae00da01cc3410a8600e2320c181010118d628b84150c05188e0be81128bd3130c096458382ee131c01a406b88961314079858300d600d22f3c2d312b9178e48881128b772fd410b45b38ace0acc4f0459989d2105c01a459586fe216c4f2858b83160eba2bac86b03161e0a2b9c32909f30e9c1d4817713c913de0ea8730886b102439884350a39133627f88e689770964128809102a910061958d3484f30b241ab840082ab055413c449b87f6101c2dd44998af6182224bc1770316020223bc89b1239114e04c8b98809b10240e78559120e0134577444788960fb221bc4510069104e0c183aa84bb0d2c33b408b82a20e54045825c84f309e404043c18ace0f02163c647098a1a92053c047118e142c163861f014e0b9a208c413086d1036208840d18d614342f8820d1a15110e25584b1034510de2b9831a825303ac2ee83d108ee080c094443180e21b920edc0eb064a06240888a3300a221ac4f84195838a0eca0a9c6bf031605dc3e0412f8132306a096c56d0885041635982850af60e4c2648bd48133026444d810502a604b40e281c3025d054e44d81050132075c0ec812f8fa21c84037412d820a04bc04c812d13b21ed2096c105025e226c3318665034602640d3820b02a61fac0ed8777058604b41748797017a12cc030843082a7041404c81d50fa104be3318665113604140d18195013204bc0ea806f052e2bc425b86b90d1104be3318665113604140d18153013204bc10581db00de2cdc0f484b700c225dc218c17d027904be218812f0f6110c60e78bb080d301a42c541ab80d206aa0a0c06902810106034804081f301a407c403780d200da01cc06900710cee034833a823301a408c442f80d215d2216c069112510860348420885701a4368442980d2166212ec06904b910060348400884f01a427c43f780d222ca1c3c069070d0fd60348c1887e701a468a43f180d21b8a1d1c06909ed0e7e0348926872301a4370429580d20a5205fc069017d0c6e034859485fb01a41fb42d180d21b5215ec069147908b603486da843b01a438e41e580d21b5a0acc0691035054e21b8098825f01bc0e58720820b02640d3889b0cca198c310862d020a0874105812f045a2c540a982c30a962be4174812d017a36bc0bd8acb16620c940f28a23118a0564435867b0e810796192831719b20ddc0cc412f832a08040f2821d0416041404c81a70cca198c3168015002e003458a8153058604bc17480bd0ef21d340bd831a83cb08740828099034e226c33286630ca208b400a8017162a2cc420582c30c720db43a88b91162222e456089750f3a2e4c0f28b410b8623d2145c44709dd06660cc8206843b0414116821c84e30624274424393b607f450483d2843b065404c889b0cca198c32886210c5a18a400a801716962c5420585170ab2158c10e82291722295405b835506260bf2116c19504031af42294131831621aa082c1050132073c16f889b0ca208043dc85570ac204c43e3839f0f65080604c889b03aa07140ec81cf04021f542ab8acb0f9d08065bd82010aae1f52100c31d0bc61cca082c099038a065433286630c52145c20582010029026604c8629020a16cc28e8201883a05ce35e8688820b19943318629002a005c00683b102e61472052c07b15d9026608286650cc618a4100822d16061fac2d984270586147420e87d101320b9c05e80c50f2e27ac4c2813b014a04f204cc6631a661a2412c825709da2cf413782470026) (ReplayFast.packedGroup 6 0xb2e605879e857703440bd832b12462eec08482f3004a067439942b785aa358a153cacb0f5d0a7e16f8c9a8533195432b821c852f0b346944279811a04643e7422b811a0b243e7408f8bda023c2f5406d811a1f3c036822b04f21f42115cbbb04550a5631e854b11dd09be225803484d70b3422d426980da2802133c68f0d220dd425f425f81321a12122c64906f60b4c49c8225178108e604c88ac846f273c354421f8d7e0ea410f83a6841b06240ed83a9075e0dec1bc886b013a1d0465f84ee811b0834046422b95aa1e42112cabb074d087e0bb82a2829307f42af814884331afc1e0408f811e0a520b4c2a30755023604687e304561f7c10c87d502d208943f241698fa2086404687d50ee21f8c1a7806f0fce1acc3ed80eb098a360c3a2408d8fa2086416f87210432087c3e88b870aa608e410b893d042a09a451f8145046e28fc2a9808d02d217c43c8858700de1f9c12280410fc9091635784b512ad08e63e88219043e28fc042893d028a2d8c4dc823783ca34bc66d422b8432087c44e87d083db1494294826b03d908962768c04843f1ebc01c87708437157c39f42198f9a0b4c3b883210fa21f6c3ea807593e2277c06f8074841b1dc43ed81db0fa907d604c8c5e83bb08342f641bb871e01bc002829712be2bc404c84b50b4d05e62b2823882db1afc24b83ac82930c8c1bc886b13ca295a02ec56700b9049e093814880eb0c3c13e8081139e01d20a4c3211285049e6408a1304bd043e19082d317ad037e06f832105a63204178800501a20754578806e81bf0c842f380c38dae1f9a02ec055088d01162a18ae88073011401c864f01d60c9c02e8bcd13be07e40fe80c310160204110816104222ada061c04f00eb061c088405d8072011432780eb064e31d46a981870612202a022c0390c9e03ac19389f10c662f3423c8c75098e061c556403980fe208c01c83410686049c3fa403980720b640fa81bb0fb500e602281dd00ea192403f8823064e1f6c01c82db14c6357c15380c300ba069c0e38218818700241e5405d87fa107c02e8a7480731f6c0228075064e05e420583b1007208bc56c835910c60c3201cc7db00ea05e40228031064e087c01c87a11542044a01cc7db00ea05e406f887703fa0774439807f1046356c3fa80390526030c01c40df808a00b41dc81dd10e60c9c154810f157a05242798a990a190116022816d10ee15742b380de82db1f6c03a8649064e05b40fe8a63037618c416c89730e9e2b64431808101ce23020ddc075064e192453181791abe32ac56c89bf0e9d05b62f2804503ba01d419382cb00aa05b43fa85e7137e2b24461416d83ba179402282cb00aa1d5c03a832707ce11346af82bf05ce0b9405e81a718c205b2022c21b008a037c03a8d5f009e0c9c0dd4045864e0b6c16c874f008a086c1e980750c920c9c43180df125d086e03a8055044a08ac6af82db05b21d3c10d8d5f0c6201fc19381fd0c96286c49d81c9057508ae02a8327045606ee0fe81bb046d08ae02a821a844b01d419382251abe26f41f483d703f9089602a80750c62262410dc3d707d507760ee80750c92015433d83d714e508664dc87f483bb0f4c06f89da83770a9c3ed4045808a1f6a03ac1bb0fea01fc411834100ea01fc411887b03761fd4161835d0cbe18e4349826707e506ee03a812793161e8203ac07f104621ec03a87f508fa001203ac07f104621ec03a85fb024e28da0bcc049009e08643a7416d864e044c0c38081043e1f6a06fc16d0faa06ec3f7807f103a0c9c105817910a600140018509109e242c06f896482f301fc40e8179146d06ee06588c282f302f406281790f3505b60dd885303ba05b439782d90c3a357c15387d482db1f5411287ef03ba06ec429821b064e087c0b6422581a6256a10fc299165d05b60b6884884370124027872f04330b646af41bb80fe20740dd8b49109d06ee03f881d0376158c10d821882db01fc40e832701d605b4392879a8437212426289b683bb0adc0ee4219800a214a0eec29f0e5d06ee19388d90faa073439781f5037608c20e6c049193d0526193853f0a8e150c427884d01be25943ea40df81be072c3ea40df809e012407f872f05b6357c42984190fde01fc40e820b00de037c276897881ff0c9c16c81f5037e2b34409826f0552118c122407f829201fc1128327043603fc0e6407f80fe03ac115407f829201fc0dd87da80ff05241938189022600bc11580e300fe0f5c10c82cf13ca102c39783e7089a077210cc149064e07e410c8a6b043e07e4535832702210b3e1bc830c84570c9c11542b783761f5214fc1c90fa908ae49f82b684370524193821b009e21ac188422180aa04420a4c1490f060a7c110421f861e0e920e6c04f03b905260a481f914d60c9c0e68111009e087c0eec86b074907360a481f914d60c9c073830f13ca0e920a4c327078e08bc027886b04420e9203fc32710c207f418c807f045e0124027874d05b60b64397407f86320c9c03f804f045624ec3a6407f863205240fe855b064e1df4039807f05a6069436281bd039a277c1bd840480ff19ec0fe855b064e0c2c16789df06aa0dec18b81bb0a0e01fc0ee431783fa0c9c18589df059e0dec2ad831701c61df403983190292101401785e080ff16fc03f87bd0fcd17860c283270225101620283b70bc2)) (q (ReplayFast.packedGroup 6 0xbe20cac4ad056d054624580348067154c29f81eb03c6083c204873502a200cc43c88e909da0cda019c4090ad617742968851013219fc3a8803304fa13b43f786e10329083e2a8853f15ae34043c28873063215ac360853508f6177c28385d50e8603a40258c5901010546107815103d6154c0f18735081214fc16688230f020bac19bc3090fe90bae1608025000e05ec54742cd83d615ac0f181eb0aa2154c16682eb0ca6102429f85968633154468083d110e50c5e22587b6861b13dc01241c383860092185c017001a00541d9430991a60092166c53f059a21344398ad707a213fc29a42eb90f622342ee8852859b253c39a42cb8132247215dc1cb00490ade15b84b109110ade5d084b515ed0ab639189ee854f062435b83ac854b112c35984e48543063401a429f9556009213ec099114d09d66bc8024848723140124057848607f402b42718c8614ac29485bf1716342a136c4bd087613aa133c2ad004908ae2bd8804837b0cac0c486bd075103f63d280fd0f56163c32c8787041606f432d8794837b1db401580cb01a61d1c0de879b03120bec1948055044208ac07487a0845727941d7822f074a1adc50c40fd81fa1eb43b681858d620cbc01282a5148a27e41d740fd81fa1e543d0836d0d1617945c98b2d097a06143b641f58d7a0ebc0cfc2a50049061635e832f031213a41d4803509622a8c22a88570f8903f6105857481e709b46a840ef813212d45af40a582e21902046c44b0dc501b6524802480cb16d4012c0250fa900ae105832914860bcc16b8d8c804b1f6c07787d1004a1f9403680650f220a7c0154065869601b2012c77100ca1e4403680ef0fa202343e780fd05920d1c3e682b7124636345ee820b014a2354046856b07a215544d08511033e009439940a580ca1e4403683470f9a03bc3e88923056e36345ee832b01e602343e780a5075e0e9c535818510b609f414087e7159615ac1e881f50a6d0296032879100da0d1c3e680ef0fa2248c15b8d8d17ba02343e7820b06560b2407e80f30c7a029446a856b07a207d44f385370b7e237413a87bd0102273c44d809d0bc507d6314841b0d0633ec2de40fd80ca03cc0fa8355011a03f43e741f5811a1f3c1b6889a81fb12e418b406580ca03cc25781f50d0901963b880f301de1f440bd80fd04560b3407787d102f60c344ea810b00a2012c03284b5027908ae07981f50d060a8419b40fd81de1f44079822b0f9a07d406e80e904ce03f44ea8b0104e21a0c150c355011a1f3c2be89af062d09c604688310f9d099e07787d102f60ebc50e83a913ca044c1aa830c845703bc3e88771065605ec15d80d11afd07d607787d1011a1f3c31586210ca2226c1b68a5b0f9a2c943b841bb8aa617140dd41038a8e171431e8a550c2e13441808b090d2903ce07787d1011a1f3c35e86b70d7e1f943f387e301e614fc081855f0aae1ebc3ef8b93011a1f3c31e86530b1e2acc0fa84830d1a1034115814c83eb1a3c34885ed029e120c215872d04cd040e29f808d0f9e171408181bb83d60c2a081c5c50a7e03bc04687cf0f5e15943ef858f192e0dd41b9808e81e703cc07787d10d7a1f9435f87e30d6e1f9c04687cf01ef0db464b40f381de1f4435e87e500da03cc015834b0f2103ce07787d10d7a1adc35f80f307a215ac3f387e50ca61f8c04687cf0c7a03dc278862f081211d43ef84db0b1e307436740f78ece29c439e40f387a215ac3f1806d011a15343ef84090ece1d942be834d193501b6079808d0f9e01b415087cc81e71f6c3f380ef0fa203cc3f286b1020603dc3d74103811a1f3c03687cd15121f7c0fa8a8b0f2103de07787d10d6202343e7806d0f9a0b0417380c50f221dc40bd832f059503ce03687cd01de1f4453f86b7098a09c43b8406d81de1f443ea87710fb60cac0c4806d0fce1adc03584c501e6216c08183ad05d61a9a036c0ef0fa21dc40c487db0faa02343e7806d0fc61afc225858309de00d415184c113c216cc153855480db179407b87e50d161f6c3b887d5011a1f3c18c85870b1e16443ef834d0b8a06ec2a3806d0c7e0c243d7434d84d2193218cc0f713661f9207bc771011a1f3c31e80ef0fa2248c15b8d8d17ba1f7c2a8832b034e1f540c486bd07520ebc142827306aa085c4c1803f022203740af8301010203dc30d844d07a216ea15bc0ef0fa20cac17c82f101a60ada18bc36d0fcd0c460bb88dd074d0a8616082e5011a1f3c45e82c109f9029e32989b30b1a164c1728a61014e142c242821c84f31acc249401d803a12820cec34d07ea2bac6b8836107e103be07782790fc905e6196805502f103be0ce828501de12ac25884b516022bc43b8806f0fce1abc3ea82a10fc61bf42e8844b0c110a860ce808d0f9e0d5c164863d051e0e5401b87af02ca1f3419688bb044106ee04687cf03c607ac48387ae81df03bc3f381bb0fc61ae42298004837703bc00187e681df1984077419d811a1f3c0a887e500c62bc43d381bb0fce12d4077402b833a060c3e681250ee203445dd832b00562ad40d38bdb05421bdc3d78ad713e906760c187cd0d7e1dc4068832b00560ea2084c821021100ae0bd87cd17760cac49282f3092206740158732861b1ebc05e80d10f9a0c343ef808d0f9e1f6c3ea8a9b15250c360468a270f9d0c2e31f8309897a304a166c32f0441) (ReplayFast.packedGroup 6 0x9943d38687096a0d0c3d441e18d5e06e441587a7049d06e635e8189037206f419586bd03120ebc13981e1041e010c14586850ec215f42d282b915462dec10686e90ae20dc2145c0430cc6199433e8b91172a0a2c15c424f83c2093c3424291852e0a4440a429786ce1e2214aca770a6d0a4602180890f8d05660ac88828513115401a424f89561bf2109c98d0049078634186890cc61d82021c1e10086084c3d4878900761ff4197824e84e30a0429c41e1902a010c03f8788838f071c01240439056010c3fe81e10f11093e335824e80b7016c01242138f12084c196832f04bf1ff4021882a8427084c06887fd008620ac03f80bd04be22541a486ca84bf084c06887fd008620ac35e891f187d09261fc8024842b1b6401242138492043406e8213102a01fc10a42138426010c415891f0951093e4998925003109260bd82159056010c109c2490ff907ae01a84e9082e1152072c0e50219079612780248393072401241d5900600e43da41bb8b8a00020b4c9230f31030e19580c28223127469a408980d60224051c3150f15022603581eb059223541aa8ac1142a00042df80a302d2062404488990f5a1af40de8a870b9220041d5825f112e0a14614888c811300042df8a1503d62b0416488d500d6028c0b4818906aa0444044416986aa05a43cb882d022212d433086a7098629a434040a3807601ac16488d506aa07ac56080a302d222640de8800814701ac0f58ac1142a04440dd882d0cc2028a0ddc2c911aa0d540f5806b0c7a0c0c06e854b031206ec3ff832b054e0a1460b41bb942a07ac56082c900d623541aa80010b7e044435384c5037a1fd2088c90d0d6e20b204ec8db004901ae16488d506aa07ac5608a15000216fc56a806b004a1e343bb86b70d4e132438984130ed901ae16488d506aa285400085bf00d60274088813b83121adc0dc41118c7a00042df82c9142a23541aa836b0cb201ac04e8ad503d60c0c2a5879701a2044441585c1177e06ec30f813b004906ee22c8aa70de60af209dc5bf09e6148c41381d5141e25ac5e986270c5a1d5413886ab00be135c0ae813a822316fc2068822813b027402087ea813b062435b80898d4e13240128713075501ae56a82c911aa0d540f58ac10a9605a43d6849300822002000c1eb0c7a01ac04481110972000404e830301ba28545608169121a06241958899021a0344363409d8c360a52000c09d00010446000809d022106e619583f28223044416488d502d30d5c4c7411180d60224195818903d6152c25c8355075a0a1410a803f022203744714089811205a43f581b900d60624044800109720d540dd8801098a0b1c27480350cce19a420b8b148377000431e82951826185447941b98112000435f86b70ffa06ec40041698112000425c8363100202762628c128113022403580010c7a12e41aa82951826185425e84c5098e1a3c44b8a15105e062435f8168811307ac2a5809d09720d84044409d80d600040f5863d004a15140dd8295182613ec2628297105e0d2404e86bd113102762f28189037222644458647098a2a1427480350ed2105c5d085a30cce292416386a110b6148404e8b208373179444d82cb111a0b1c3238935098a216c1be839b0d4200d40498521141609520a5c2cb0049028e01288fb0d0a12ac39440018002151424c854b03d6028c0a58214814712640f5854b0372028c00e86df081d06e62a280010932052e147807d90f221cc411807d01321af434140018932000425c81eb0a9618f4471814b014614ac0dc8289045a1c6c1e741b9814617b42f78591087a1b7c00e40a3852210ca000c54b03d6126425c863d11c6052c14a84fb0c3615143368213042a0a44215828903ca1bc438180e10002028c0dc8d43117902261af828f0bde085404484a10039142e08c87ea8933142c24c88770fea143408c88228a2315ec012450d8a9601ac46883550656087a285c499004a21dc03581eb0c7a2a5c14a835509f60a5c1a7882303121afc46d429785820b9445e81af052d13f622585610c1913de2d185b7172113c653f87970daa207224cc49910f1136e0c4832b05eb0bd4012449989b612642788a15105513c63fe806b041e151444444999596225c02185451112126401244db83d62b04268c6b911360dcc34144bf8df2009225cc54b11a1128636e81e4893322545d9882a89272eec37b81a716cd01ae0358a150eed0a5e14b86d28923283c012406b80d61e243c081bb182613143c6406b862a1e2c31e878100d61e3432988f3182501ae35f806b0ef5121635b848489132b0434881e3141912162ca8572890721ac1d34315862a1abc35e878d08fb07a43bb447b898213a2156c14905590c5657d84b1062a2be422d44638b4a009222dccb900490c56255831488a7330c01244498b620092223c5a90c690c562588134844b089418a441988920092206c6b3098a1a9a205c58706321472202c8a300490fce49a802483b307642ab89e283a7074c01243f19ab600921f5c5b900490fa637a8024814f0b0c05343e796be0092078c0f100490f2e2d58024878f18ec478437988960a821bacb1d00490dce2d7802486bb1264012434d80721fa2045c34505920d5c04541cb8aca072c5a64337895635b218cc1d500490bae08c882e859b25bc012420f8656248c4988d8f0dd2))) (q (q (ReplayFast.packedGroup 6 0x2ef43ca82c906da053424f8191156500be3d6813b0f2e1db4035879300661eac072802f0cb20d144548119177e2f845e789d70b0e1e5415e87a504d20c8416989510f1e020c49e8b6306b608b209dc06b0f2604ec3b6419180661eac072806b0f2600bc2c3858f0f4a0c64398879a830b157c02a821b11fe251a096c3a1032101ae3b680330f5601ac0c28796820f062412441059a5e2f840558bcf020e0872035c0330f5603941a78d2f17c202ac5e7821d020a154c035410580661eac072834f01562f846978047117e196451282c3145e007c0c98afe81cb00cc3d5802f0f5204143c780e50f2e04b43c9834900de1eb43598d1908a904b607287970eda04140198197025a1eb20cbc005032e01ba096c1050f1e1db4196802f0f5215744f6820d039a071c69d874681cb04143c787a900661eac01787a10eda062407282490f2503961978a31025a1d1c06580e4825b034c0248112820b041409687930f52070424e81ef03121db20f7c40105e907063d48105025a1e4c0e0821f06561db20e0c02f0f52041413381c10b0e09143d6863903de1afc1aa86910b7e18142aa879a848b099c35f84ff048a191430441ef806619643d541c18066292c3d5410580661eac3cb83450f5204b43c981c1005e00143d684ff0d6604143d08bab04f207bc5578af6848b1acc27f894b113e1a9c3348af709921124100c44506b907be359840d098a0d544e184e8838300bc20b412d8f5200cc3d5802f025a15443d2879b0eda0d241e581ef0f2e01bc3d6844b0d662242096c7a9005e04b420480870382069c1e5851883df00cc3d5838f04ce062406c41c180662cec3d5412d841600cc3d587a510660d2417282ed18a611c401987ab0c2e0b8433a403380661e5c0968daf02870fac100412d8d7a048633686850d0612ac23182b680671e9c019806f0f5a04843578682824300cc03787ad0d5e00bc3d3803300de1eb409087a90ada19b43428cfb025a1a842e784f6825b00bc03787ad0ada0e3c24582b7098a13242be889f08360d5449e878f0ff625cc0fe838482431ab40968c4d0d0633ec245828680671db43d3838f024209143ca863d06ae0b2417f830103de1e3c019836902861a0c35786b90f5a000c3d441438eda07bc3c7858706e61ea414785f1072e03f60a18966805f00bc3b680fd038204840f7c1c7065a07ba0e0c0fd005e1db40e08795048b048416983210866249438e41c1805e09143cb40fd805e1e5c0e0863b01fa1ea46b883570592018c18083950526050c1c840fd862e00bc3cb806f0f5a03f43d5859d0b5a2bdc25584c3054a1e6a18bc0fd0f5600bc3cb806f0f5a1abc47d4255841a0f02122ca150f1d07261908a5e83831e543cd802f0f2e03f43d587a700de1eb4357876d0e8a1e8207ec02f0f2e1db43d0879b08da1e4c03a81190f2901d6169832100e901ae1478cdb085900be0e4806b005e1e4c18e879506522b2c3c740318d7e0c5a017c76d005e03f43d5806b0ca607243c982450f4a150c0c482f513f61ea2017c58703921e4c07e87ab03821ea42c787a512620aac5ef82d70e8e00bc01882f10c6214720e0c76d0b0e07243c980b304ce095406587470382094411f8a6b05e909560e4879301660be40e089230e8d09164988923192a1d1a035c7ad03921e4c07e87ab048a0ca418e878f00d61e52122c6b703921e4c12a82450f2909560e48793011212143c741c981fa1eac3b68185831228940638b3b0cb22b14124842f03521e3a07ec0fd02ab1af40a540fd81fa1ea426b876d0f1e0acc35d807f065e0dcc22984f9030a0ebc5518155087a09540e4842489af03f43d486bb0cda1db43d0879b062e076c22584ab0f2a160c15b8001054616744ff40fd8d7a135c07e878e89af135c3ca81bb0f5a23ec58583eb08c613de2558af689af1db41bbc325048629ac1bb8273074d1336140818c8327064c1d186c8897f0dcc1ba86831136198c25f844285e70fa44c882f2897f0c541958189058d101619484048977070c25f44b980722032254c0430f8d128618c80650a39126614d892508561d0a22dc66308b5040656a81010f2d0d7e1af8518804b13dc01241cb83960092115c22b004907360e68024892736cc012448799660092077c0ef004911de6a3802488b311dc0124105820a009222ac4cd004910f625d80248867121c012442b969e0092059c0b3004902be057802486b30d640124007800e009220bc70b0049104e4738024807b00f4012440f937e00921fcc99d00490fce48780248713149c0124023804600921b8cdb100490dae6a5802486cf28ec0124363923a009213bc27700490d864e9802486bf2714012430395a60092165cc4700490b1e5f280248573240401242ab96560092154c96900490a9e4208024853b1c4c01240d981b2009214dc96b00490a5e48d80248523248401242418482009211fc23f00490936126802485170a74012427385360092125c24b004909962d1802480bf017c012419b8336009212bc2570049094e129802484ab0954012406180c2009212cc5b7004909461288024849f0964012420f8b3e00920e0c1c10049075e0eb8024841b0aa401241e18556009200cc1b9112a1e2400c882b071235240db40198f120094195892301661bd400c41b9852219b43c481b91056078444b800500de) (ReplayFast.packedGroup 6 0x1a9c01444af899200a2251c6b7005112262e78028890b176c014437f86fe00a21bec37d00510e061c0802887070e0c0144477899e00a2236c5d300510dee1bd802888ab1a7401444538d3600a2221c5d7005110f62e88028886713fc014442f8d3e00a2216c6b5005110963568028881b15b401444018cd200a21fcc66700510fbe323802887cf1924014401d8aa600721afc2c10e95015e01c8056855b070c1af42098ac60822094c55702510136196804c852f071c14b41ff838607fa0ecc323055906e606d81b8839f10240ec40ff8ac603fa0bcc1cf02f10866159821887671c9c21e4391841a0fe218bc4ab062d00961e58024859f0c9416741a58ad623fa049c2d303490046049801086eb12741a2867886e704643e4436b8d0212c416e436381b606e43fe40a98d0a1a0c2318214808f19641ab82c10682011c1b183010152265a1b1c8cb143d0296052802e869f130c01443378d5e00a2130c65f0c720982112c31d05a6089449c43178d7a301a17fc53d04a50bae19681c71a750b863598028856f131401442b5865e07d2152c62d14550a5e0cf81e4827b04f4017405180a2061c0894137826e00ba10fc4c1006904c618e86bf11ae04c410f429383421612148c6bb097d0a1e257802e80c3018401742838032097a0cac195005d09e606d885084eb0a440cf89e903c909a6312862f0cbe1222120c2030a6508fe27d8b7483470f0c13a417596da1ffa097c2410b09036e35c80db09560dd206dc6b9025e036c35c84be81b7068c2ce86b901b608fc34484b504aa09a40148175000a34cc3f541a384d200a406d86b9034505d6134802902ea00143f58b7f0f6908fe06d823e8347068c2218d56847f09a40148005103905d6002882681b7036c35c84ca81b7036c35c8453096208fa06dc0db04f21ae43368453029612c415b8d6d018a0c541928a271661036e14184530d720c5425f8189096a003400b801507660ed458a80db042a27f40868b3101ba03a4583817484f309e4141c4b108a509e65a586b90566005400680170ef20624455426986e634f2122c017001a005409a8b4b0766017211fc4bf1629088e25584b11605085625584b11a39053e03780290d66221c017814f0b8d084e00c8212832b04940ca42138ffa29fc44a41f38fd629fc41641c1956620b20cbc047171905f64018003102905d615185c282ab17a4014414f896a1b52093c2fd0e1d04263f684b109562e5c534868281f305f401740ef88b6064419b8684811f03cc0a7808e805300a43c640c381320f9a014c0291002030c07780f9113219dc48640ef81f22264084888d08b603ba084c0f902962262077c0291002042401780c501de1f2c51380c2821303e444c889b0b920d8c3688897111a1a242c383eb196a120407787cb005220040d88109018622e406380c10b122e1436d8c2a821303e444c80ef0f96154c093889681f300a440080ef0f960d240618105151600bc0be815501f220ba077c1090bca05d407786c303822264014824910010426014880101de22641a480c302122a2c01741098052200406180ef11320d2445e80bd0582082c2548109111a011c0be8853041a088c02a82968213214c0618029100203bc44c84a3005e05f41a4820b00aa042425485670582011c17288bd034e02f4106872a821300a440080ef113205d4251802f0bca0424361417581de22640ba820b095207040148801018609240cb41ef87861b9a0e0c0ef1132030c0be8189005e0cec4174175805220040778899038205f40ba818d005e0ad4251888d03de214a0dfc1bf03e507be2b1805508960a0c1e0860b0a2a09fc11941c183821c5c41740ef818600a44008677105e243407741c1818600a433b8800830b15ac0c241978cee20ba084c17b065e030c0148801042a0d54549810903c6084c34b40ef818600a4400819f187e00ec01740c381861f2c40c80390f19030e0cb80c303de2234017823f038200a440080ef020a226211fc0290b9907fe0ff823f159907be0cb802910020d0406180291002065c0e081b10a9e072e147842c838300bc07cc897005220042e480f91131065e0618819105e065c44c878d105e24341bb4197805e1e340bd8155805220041a48105000e225a08ec5510c6d030e40c802910022b5444c80c3112e13b43c68155111a06c408e8887105d055656a88990186225c014860f1001049e014880109da15ba061c02910020d1c01488010186059c44640c395aa22640618155105d030e0148801116e28fc5b1839e805300a440c81270f1900a6014889901860baa0a6cd49005d00a63c683ef018620bc09388190f9600a40a68897051e217c0c1c0ef005d053601486b908b100a601480c3105d04ee0c1802e8187030c3c6402987de1f2c44685510f1a049c40c814d112e0a3c0cb802f005204ec44b889b06d612d4343858708c617c465a817d087604dc24a84e6832f053444b83ef0f960a3c3c6812710be20620c8c4b108ed05363c681271032134409dc119113103961c7832f12121ec2053c6390692029a041c355192d01ae16a8cc48067067c0e5402f806603942f2802f00421e5c03587950f361db40ed87a080d700cc3d580e5005e194c03587a50b1e19c424f8bbf0c720b241b6814c80d700cc07285e5005e00843cb87ab0ca62efc31c806b0f26)) (q (ReplayFast.packedGroup 6 0x5ec4358325074a0a74073825c85471d3416987ff018a0d1c15f82e684ff0dec25183ac84bb1864192886f04b9033e02f80cf027909760868c7504b908961f3837b044909be3e4885111161594204826f0f92214443c888b03fa205c20481f703a218f40f185d901ba23820e8c45f03a20ed20f7c78b10a2153444585530f92151c43c818583de0612137c6c110f109760648798846b04c401a86090916132c21741c18262181426f8606826304c40e2827682a30abc3da4131808a161c24e80db054204c435f81c0826301142c3849d156604c402282a10916036c4168151031209ba0e2cb71008905460228587093a2acc13c4131808a161c24e80db04b9011606d82e1017e04c42218235091612b41bc8045038a1e2a022c2e1026202fc11a848b01b6011422581f302a200d2098c2e1084604c40a9862b08020fe410f4131817e0b8411a848b095a13042c3849d01b621e413f882314fe04c43fa427f81b624a443c4235841e08d20a8c49706fa054211ac0db046a02fc17084230b0e35b413f85fd0aaa159c5a582a3136a06c458a813102a20eaa151c4231742161c1ba8b0284ff005c00a800d07620c2c34c4235817e112c211859b0ac22c641858017002a0ec41f2421f86160adc1f78474817f0f2c42682e10846081405f8153109102fe06d858710a2108c2be804508662d843f789b5090212b40da80be840b10041fc8b6082a70adc1f784c882a31afc26c8507092d04c6098849d0b0e01142948151040a054c06d853906fa2acc5658816840b1afc06d820506fe14ac151858a82a30e6c1ce821f06fe14ac1be86bf0896108c06d820f02a22a4400b801500b60b2c09182ef005d087e22586bf0b0e1274216821f156609da102cab30f91054e11a80db02a6161c24e8ab310a1054e0a9855d0d7e0114211840d04fe04c410282c7091e0552163c00d0616005c00a83b70a6d09fe206823502a615742fe86bf008a108c06d84070afe113454884c3040a0c1c29a42358d7e011422585550469054e0a9832b0d7e01142c3849d01b6099c30584e108a20eac295825d95661e2a0a9c6bf008a054c11ac2670c15054e35f84e1058d01160a9804504ba0cac18e838f0b7e08d437680010ee9054e022825d06520c742fb857d0bea17cc2df842301b62e8429f843302a6087c216425d808a16fc06d825d06420cb413f882d0a7e10cc150c3cb000909fe022825d065a0c842be85bf084608d413f84ad166200045a5427f84ba17d42fb84230b0e036c548848b069626cc22182a0846b161c24e8570838b161c24e892881af035c20181c504690116022813104fe0f2c12e85f70bf215f42fa85f308460014221818d006a122c4f08b6084ff011412e857d08462c0c245848d08fd097606d857d0846161c24e8135095a09fc12e882c84ff24a43c54045879617e42f98587093a036c2f2854f0ada082c2b581e304fe14e43ba87850c7a0114045878a808b16fc4168ab3008a10ca2b6c54f079616fc2c3849d01b615b429c87750f0a15bc3da882d000215c655984328adf16fc002876f0a8a10ca2b6c5bf01b617542b684428a9f17e42f985bf0b0e127406d854f04fe1754221856b0adb2acc29f454f831a153a2b5c1c70461153e26d85f70afa17d421180db006a122c5988ba102322c0a29fc7c90002205a29cc49705e914d609d83ae8a570dfc1be80808a53159c22586bf1205141e22184c088ff29f4411444187ce0dec262442d893a036c2c38ab310f10816206842d086608142208aaf0c1611dc26a84c888ef1034314840107f20c2c2824441886610b420682a3148e0dfc28384c30982141420083f908ee0c2c1e984410846180a102c433085a08141338aae840b127406d847f0ca210041fc801717420814523837d0cea10b41a5852782760eaa23fc47f086610b420681a1098613241be848b040a005c10785848a4b29943a643ed87ca31cc1f644b7896e1a2219fc65f067e2d6c349440f9056036c41640fb81ce03ec207452380b604e2290c4bd01ba1daa28ac60d09d605c428844ff8aaa1bfa157c7770a4213fc28a882d10560b8432988ed09fe1454416852110560b8432982af104e15440d882ed18a611c433a42af89fe1454416882b0ea6069c157452189fe1454416882b09e213fc28a8521105a031429181ab104d148e4158c270ea514862c384ff105614841e588268a4315440d88abe8a2b20ac2768b7f104e021c47444ff919a0314082882d096a13fa286c4e9056e208a27fc8bf0362030c41344fb8b0e0aec28c44f98b02093a27bc28518c5135e2df84c089a70bb417280c7058a0fda025c04b019e044a268c0c7138d113620d8489099214dc15b83d280a7014c226827180b6027a0acc0d5019a1d52099c4c904e2131205fc35318ca02fc0d588b1035a056204dc4e9013605c40404125841e0d7206bc12501ad00be099802e827304e4017417182e200ba0c0c181005d12d625a802e896712cc01744ad895a00ba0b7c16f005d016e02d802e80bf017c01740cf819e00ba06ac0d5005d05fe0bf802e82f705ec01740c9819200ba066c0cd005d0346068802e896f12dc017412b825600ba08dc11b005d047e08f802e871b1a2c1c644cf8d161b0a1eac68b07a9132e34584d280531aac01444c98d4200a2262c6a50051130e35180288983) (ReplayFast.packedGroup 6 0x2ac4638298842f0e0c561418187ce0602101c0db066e226c1f782b701be054c26284b10502197445a828882870fbc15b8153098a0a0432e838502be088201fc03f028506b62c78882830307e4101403f8eee006c01f8bc480eb0594065403f807e006c03a882b123e2074170844b0ace0954305820f0892110c581834f06f21dda03ac3530ebe032a01fc0cb003601d4170803f008503f6219841280eb006c03a80fc829f034448482f881fb19b40f9877701f2143201fc03f00eb20743bb820b01f203444848ab4807f163c56287ea803701d43b7807500361f2444d83370d0606440c08684803701d43da803f0196006c170811d0951006e065801b0f66047425487bf0f720adc07e401b894e0d4419d84a90f72112c0a782450a2219e42c381ad0c120adc1a7843d08860f5c5a5818d0036107438f4181895604862318b4a80eb060401f8075042e028a089c11d014501d60898181007e048419b82e10196087c00c811d051e09ac03a885f102d09ae065811d10a1087e00c811d10f104860898181007e048413581b9050621e410082b70b7e110c219853f156e0de4108420182ee0adc1f781530c56100423c8277043e03a41004045808a09dc1a784e484d70a3c13583ef056e0d0c138889b1a0e1312138c93d06aa1844297426b90f2096e44d80a8848b10cc65b84fe842f0d442538952823b0d443af41138196060401f8113066e091419b81e705c21d7c14141138196060401f825b07de0adc08e82170ffe226c1b18153098a0a040c68112823b0adc0658351094e04743f786790ebe161c0d6828284b70604065803f042e1fd2122c7ff042f06c444340fd86f2110c07e41ad8896053c1bc844306b90606090814282ef0fe421e815282cb163c233414f80f61572090cad5007d037e19b889b056e054c27484cd098900fe06f803f0edd037e01f80cb01be0c543c581211a6a05940b881810102096c1a2839507320d6c1468386823b06c408e412182421e2417084ad096604d41fc843d02a61e02090c31517ce1e2a080c0d50ef103f61c084c081bf00fc3bb40d382022de201fc0df007e03f43e4403f81be03e401f82e104f2112c2778035032a12bc069403f829e037c0a18283007e03f644d8337024100fe06580f90ffe034401f81a702ee03440658851007e069c17c8321102e2ebc07c8195096603f42c388790226137c0d6838b163e0f341f641ad88360f4415f4113856e00d40a9843b0b7e1d2207ec0d105f20c8440b863d051e15442f8852f05920da41cb80fd060100fe068855101f20a3c10b803f0226042c19080dd102e18f42978bac82ef04f402f83e505ed053e06580df0286154416f83410362072c12f80db029e21420a1c82d066e0422087c40d07f2113206fc10f01f2032c0a18177035a0a0c41a80de835b0b84225803509de12bc1a784b30262091421e835c81bf19b407c81ad01a2037c0d382f9064207261b987b281bf03444da840d02321ecc19080df05f207246c641b58dd604f20d6c66d10721ec41b781ad036a19e433984a50caa10820bbc7b90287043c07c814305c205dc22584ef006a04c4257851106ba110c4e78271010105de0bb80d1023232044034177819605dc0d887ee82ef1fbc08ec34105ca0bb408e84711349050e087828317ce032a087c7b501f2050c3f580d102ee20ac170881d0896043c2778035100604c425784bf06b905de065858f115e15442c787eb01a2043c4018b85060a18f407c8a4b093a127c252866f027a017c0bb84f30a8a09ac2e083f682ef207441181a505361d52087c32107ce043c21582f901c627020a1c7b50196050c41582e109e1050e0d8866d17960dba07ac5bf02a503be19180ef033e09fa077c37b09460c8c03f83e702ee125c0fc893f06260a9416d8441056e03d2065c569019600e43c240cb9022032c3fc80ef1116050c1a988bd0286032c06287f88adb0714272456b864a170a2b4c7c301de222c06580410ff10a2e14585110abb12bc1bc4555856e2ada2a7c3af0a730ea41bf829c8a5302f409b4357833e0c8c1d2414381de222c06587f906ae050c40880410a5114de41e85688a531e1401c87c286af209c09d882701de222c06587f9049201043e1404786ae30c41ee8047018e28da283c4af0539050e06586770ff103be0a18827000a226c19b80ee82930d54596814888f712ac0c4847a89f314ac2624499869e1102065c4991116032c41381438d7a0c5c22d81431ad9126656a80cb104e1e1419580d1093108d611a84ee89c310bc27544cb89d6071430444c98756137430444bf8b7e000421940938292024a241c24302de05fc14e8482891f05fc040448d874e0ea413984968917062c60442cb831a10dc040428786aa1312101c381062507261908a630392080c4e740d3887a0492065c0cb15aa1e146de82cb0197222c002842511120a1c245878501a6032c3a183e906420cb440887c3051e217a245c78511160014212888909320cb43e1828f1902204442f82879116001444d83370d061a1467d8463050e35b2212c425097d11fe09d809c88bf062435f8034885b18f401c8816884712bc68d440381a20be21f2c2d716250dd608a813e860f13e40f242ef8116201a0dbc8a90b1e06da165c11910210afe206848907f20a4c29b42af8a0a054c1e942a38546)))) (q (q (q (ReplayFast.packedGroup 6 0x14ca08ec16f091d044e295816f075104061d383af02fe14aa07ac38f029d03be492872e816304641a640a987d6048204dc68315061a12045c0cd020101ee169832105e500fe0b387ea807b022c3d9401b807e00f400d807b1136128c1d4814309821364342407b807e006c251852b031607841d7403f807a006c01f8325062900fe01e8315007e006c0c4803d1136006c25183ab053a12bc26283ef015100fe01e889b0036128c1bf803f062e1a0c3428cfb0946116c1b0830b042a003400a83ef056e0ed41ff403f80360cac01e889b09460e7401f825b08f60fbc2cc845b05b900fe44d82b7015100f604d807b003600fc01e84a3033e0eb40c4878a813701ec00d803f0946122c295407b803600fc01e832f0f1500f601f801b01de026c01f801b094602c402182b3007a05b42e183ad00f6110c26084dd09460acc30484c1069e0494089403d807e02c4021809b00360cbc15984a3007a125c221811c807b006c194832f094600f2058c09b007e006c06581650946027e0cf85268137026c04f801b0a56062c01f837f13ca0dec25180b108a213ac098860d091604c410c8355045219641a5825104760ce416488068163026c00d852b007e128c02180cb09160ca41a581748137027c00d852b031600fc1bf89e506fa128c02d80b1013611440bb84eb0262066a04dc01b094600fc1bf852b06fa027c058818b0196010c2a6858f013600d424e843b0ce217ac32880f4816327940c5818700b6279406580430b1e1964338849d0a4604f40588123080e126c0cd4175835a05d204fc01b0a56128c01f848b00360adc295818b007e0dfc4f280cb0946027c32c834b13ae010c0c3c4510469027e00d803f06520dec2298455069e14ac0c5837f13ca016c0aa84d50966027c113830705b9055602d85230efe04f20a1c31107510276228834f085e10640928b30807f00fc00d84a301be0274051881703120f9c1bd8325075a078414e82730546039c167820705b2336206fc4a30f661dbc01bc3e706f60c940c48036813b00fc00d84a30196050c3ba837b044a1dcc0aa8527035a037c065801b094608943b9837b02aa149c0d6809d0f1105562a884a3050a0a7413384af0f121fcc26041438036032c07e814302aa061c0d587e90ffa099c2b5418781fa128c0c383770fd106763a684af0c5a11020c3c1b106a60dba0aac37b02ce1fa20a1c01b01fa062406584a3028612341d58325053a09cc3f484af14fe026a0a1c38f06f62fec3f48439145900fe00d80cb007e1f2405181550285060620683f90912130a0aac0a301fa059c3ff41438f92006c0c484a302860eac14e84af098216fc0008489032a13a20a1c4a30a56050c3a0885082870adc43c411d898213241a7820f0227112409a40fd89460624195854e807f2b5401f40df8946062424b87890886130415b8780807f006c251838f019604ec01f80df0dda14e429a40df894604ec07e848d07560cac13380df003103f6251813b06fe14ac14e85350656037c00c84bf08a2106409284cb069e04d206fc58f00d32e0c69a403f803604ec25180cb00d200fc3d8876f14fe037c1d5829d095e13a201fc01b05f604ec25180cb007e00042df80fd0756141c26040fd803604ec251837f0a560a7402d83af0666037c1098537038101a609d84a300d21ec43b78a7f01be0eac13387a30951037e09d84a30a560df403140698276128c01f80690756099c55487fc80d3103409d82fb09460dfc295837d053a016c1d7833300c612b42598213045612fc22881a1024a0b1a031c05b027a148c064815d013500fe2a8813b0946163c01f83ab050a0a742f68045895e135a01fc58f0276128c1c7837f06fa0a74525803f093a0adc04d403f81b21fd201bc27f053a12bc073897b0881008e19284828037006c01183150072006c01180db008600fc0658315066e226c01b83ef056e131406f8355096a0fd419b82b71136054c1f784c5050216fc10187410102050c211832d079a0f1c1b24037803600fc0118315006e1fd4196842b124a324a01bc6771019008e01f801b0196008c15b803701460114021820d05c203f43bd4045806e00fc065801b004601a405185e5008a071c169831f042e06041ac80810226029402d8d61049e0794066849b0b0204d425981230a45011610f8772806f032c00d803f004600e40aa842d102e01141708043006e06743ff81c7065a214402a8063068600fa01bc81704aa1ffc1a0852f006d011615b818700860114100811d088610cc04082110845061e01c8817085a0adc1f78187033a1ffc0e3832d10a201541a18062830f03e412a84e90ffe06541a0803707f20a1a0aac02302aa0b845f3804282ab00e415b820b17ce010c10680fd05dd04760c3843681fb112c2b683c08047008c170804317ce21e2011c0230f0101a605187750416022c05185e5036d008e01c802310f10116106844b008a0f02031c06309ee2882011c0fd00d204740218023109101a607e8351094e30cc02180690a86091442440699866010c10680690cf21fbc2c383c081fb03e45f3804304d6150c07e81c5041e112438f820502aa2d82135c25517ce01a408c87e880d30d046978c6517c209ac2c9880d00d20f72135cd2f157e19e433988c7094a0a6212ac1c7065a100a10fc58f0a9a0d046978abf13ae) (ReplayFast.packedGroup 6 0xd7a103c7390009080e2ac8004840323dc00241f5940200120f8c4090009077e3b18004828f051c00241dd8e6200120e9c557000907162ee8004810f021c00241c1897600120dec01b085106de1c8800483630fcc00241ad871200120d0c3710009062e4cd8004830f0d9c002417f95de00120b9c5a1000905be692800482d30c0c0024165999e00120b0ccad0009057e15c800482b7006c18d414f977a00120a4c29f000904fe1328004827b146c00241378ac20012098c3c30009049e1e28004824b0964002411f8a2e0012077c5190009039628e80048197147c00240c18a06001205ac501000902ce1848004815b0f2c00240a98ac60012053c3bf0009024e2b28004811f128c200849880c3105c002403f97be001201dc40107f22c5200dc5090009005637287b306521fa2007c775000f1fa419586e4800b006c030803b012603e400a80cb000e00140538ab3093a00fc3f580d1026e0454065801b0c721544559803f0fd6127c5c286530a8202a413085130a1e2b1c1de847108ca13d41d180ad05fa0af45a0870f0e1208b411e800f011e26d40f840a98036194c0d384030642200c1b4879d027e15e4093823c814f018400d86530196001c2a0866d002a163405381b11796134446782c50841029e049803b002a006c00287eb01a2032c030858d0b1e194c31c80070a8205bc1b48acb00361e745c9871500362b043ce870d027d018601d809301f20054003801b000a20b425a80a70fd60b0c06581b10aa20184615846f05d1029e06880a7053604f409b8a6900be047c3aa40618196161c05387eb03620b0c17480bd00c1029e0688061827a1a1c0308b968127006c00a847c80a3074c06a82f6802b032c003801503be00ec09d80510126029c00a801b000a1ff413386bf004628b43ce8b930b7e12f4265844b0fdd029e19582f50031024e02880150036001c336803b027618e469a82130262099c35f852706aa365c2df860908961dea028c0150036032c003803b0276163c559849d1a6a032c003801b002a163c559803f093a05fc01d813b00a2024c3f7809b83b61fd2049c0d105a604f402d874c80a3006c00380cb002a163c31c8ab3007e05fc02887e90fea050c3f74051803600ec06580150b1e2acc1958403034e11ac131403f8aa230ac23888de802b00fc0518015007604ec00380cb0d7a0d8c25a8173035a1bf42748a27092a14a201fc0a3002a00ec44a82670d7e149c011803f0262058422f844b10a100fe0518015112a00c442840158076001c065803f036215442c4813b00a21af425a81730b0e0fac23182c3170a30ac5ec82e9077602f406083f7027a04dc240824d002a048c0ad852680a3006c01d8007019600fc0d880a30aa2162431c865f05862d545ec82e9017a03045ab8469160a187c279808f102e0c94151805110a1023e4ba836d16820cfa01fc0a3007604ec01f86bd096a05cc1f58b8f0656070201fc0950ffd001e00d808f007e001400380a70fd5023e003808f0342028a047c01b000a001c207803f0fd61ed405b8b930f3a20740b48822800f023c01d813b007e024c04d84a9000e0b443d8409b8126023c01f80cb0136023c00d803b027600fc1ab824902921fba049c08f007604ec01f80930952099c35f8007075e03943b94093811e00fc065809301371e8c3d84093811e006c01d813b007e09243b987e9065e1fbc5868220811f00ec04787c90d7a026a047c08f00fe028a047c01b007604ec01f8639000a028c0c5832f054e061c16081f506aa0c0406e822110a100fe00d803f007600143da807584aa11f201fc03b007e12a426d81650edd00fe03a80cb0b1e00ec09d801b000a2acc24e803f121203440a78137016a363201fc01b000a01d401f876f0ef6023c049403f8036001403a803b0dda0b7c372801b0ede1dec0cf81c7011e00fa03ac03b015212d403a40a9807604943e440758d7a0c5c0b987e1080a02a201fc55f0b9608c201dcad5014600fc01d84db003201d401f803b036e02cc19580ef012a0cac05981890d7a06f41f481c1075e090c492845b076a0a743ae808902be176410a41c18d7a05cc3f083af04960bc2077c3e901dd06de00d803b007e136c00c80cb14f6025419580b303120fa40fa89250e6d00ee56a803a835b036c1bb881482cf0d8c3ff403b807600fc00d863902ce1ffc35e836306ee1fa40dd87ef0d7a0ddc3f4801b02271fd41b2811282cf032c0b3803b95aa00fc00d8005031606ac01d81868357062403f83250f921af4121418b83121ec43ff891303e9061e0c487b3056a205a01fc01b000a061c01f818b0fd600ec0d0c01b000a07520cdca8d03a9062e56f87b4807f006c00280cb007e061c00d8639000a062c2f2807b02fa06ec40e81431045062e00d800515aa103a0c3c47d003505fe0658551003617144da81dd190505de13c884e811f032c00d86390a9a163c32984f30b8a325c0478b4282c3006c0b084d5071a0a041ae40a7814e032a04dc45b0136199405484b7169505d613d83d482df200c51c882282db0b6439b41698b7e1a34537853a82cb1afc19482b30a69050e1e8811386da2e4c4ba82690a41040608081e102260a7204ac0b306560fa40b44091838e067c1948573075e14ac1d98091012a0a5c2c08274824b00ac19483e91acd0486206841b0912)) (q (ReplayFast.packedGroup 6 0x29414180190ede023c1a08104811f1dbc0f98d34803300643c0406980d21e2a035c55b03e211b4120406995aa0014030837b00d21fbc2518181044101a6002806106f6076404784a3030201a453f813b094604b4275843f1a6a2d2a034c13b0f622c542598d34807f04ec01f406180c2028c514877280c311f409d87730f16017e1248046807f29fc69a40278262075c065400f8b0e084a002c005001e008619b8214801f0014007803f004206e406d800302fa09144ba80dd013207c412182610212064406183c90eb6138c013810b16f100860788004801f001400780f1066e103404c8065021e1a04255836a8037026467d40198436051a007c00501b603c40c1800b0506000c13887ea80171af40a540058016001400780870032205c00d87c9004220b43c5828f10be013612180d100ea096400683e48043002c01080048037082c00d400b95aa0014007804d001603f40688087048601d412c829b001a004c5a3400d81f2017c067802f095a12cc091800d167a0c1a009c1190ea9002e0268005001e002c19a80690ef607c40e981cf00c2004c06b823880d30014007804d0016004619a824307d2022c5bc400b95aa01ac2518087027610340f8810f00160b5414d80691a6a0042034c4ad09661d6c0e040118276128c09684eb002204e408b81c1082a2d2a005c0750946040409d800b00d201d439b865901aa017c0da407585ae033412c406b83a604ec251840d03e2018416a8239022e10041a784ad0a4613e2030c213024a074c0f88243027a06c40e7840d04de0ec418584010e75013600281f10406071c09e804d000a003c0fa820303e2071c09e841f0f02018409f813480c31034200845d00d6051c3bd400f800a07c4007827700430254051400f95aa00140f88021001e091c0be400f85be003a010c00500ea03bc030824300420444068829b04b20b5c3aa81cf1039044619a8b7907d20562077c0ef03a61ee4329813b03e2090c0898d35093a12cc5598587046a08643ad8257005e08ec1ba40ef827607c412180ef0b0e044c088876e8227090c1958402822304445594075800a07d403a8161105a0a840104075800a01d40fa8587132901d600281c703e2080c09e802b00e9027e0568148800b044c48c8004810f021c0f5809e8227001401dcad50ffd00160028113007608a40c2885103f60a0c0a087b8830b07440f58283030a05060a08711020905060a08268830b07ac14181970f6a1ecc41c8184845300ec08980050946043c110c15514fe0652087c1f109120fe409f810e82ab04ec25181548077044c00287e90ffe00ec28540c981921d620fdc087013d07ae21982e1015a13fa01dc13b094600ec0aac4e9025b04ec25184af02aa0a742958526807707c425684b3045600ec58a8489021f0a4c087411383f6001408981f7102d044e08981fb05c62142074c4c701d204b40f541fb8fde044e00281130287050c5d28268828705fc3f54113871e00140cb811303f6205c0a1807c83f70b8c0fbc0410f6502ee35f844b04ce02b4306404794fe02ea002c0470009027e04f81f108660b841108476813f10340f8843305c20aba002c09f000a074640b86771059001604f820303e22f2c32c80050ce5061616083dd1a5e007e45e80ab17c22f3c00f821d08421bbc0c780e082ff184c0374047808e0614197820303e2067c12d81cd02fd06163b9805d814604ec12440478416017404f81d1030a006c4068047104507463ba878b008e1dda0a3c40d03e20adc1e881d108e9027e3f587e902321ffa02ec05d03f60294029c4a3033e027c029852a80bb051c02e8ba510060b8c416405d84061fac0f4802104b602b402a844b00ba08342988232828f04ec0a3811382261fa20a3c20b0492006a089c1970225046e08d8162824327dc090404d865a013417581f70762073c0a34127845a10ac5a3400b848607c42c382350432093c00583b107420e6c09381810019058610181f1038e04f4015c329080a00ac1f482d702c20ec2053c0a7019507ee206846d03f500fe032824501321a1c34181f10486098410c841d0eb608a41d0803e84ef20b4123802084eb0fa449187371b1a211a0fac1c703e9091e04380b2801707c4072840707f602e41e4824f04ae002c13982468293052405c824e84e30d1c0a842638f6619dc3da420189da098a0fdc1fb0401043e08781d3024109be0f8852d17c61412135ca17029502a6054804284d32f2c0a840578ab60c7c02b426585a60c74116400589f60012131c27d000907460e88004830b0614002401b803609ba06bc0d70009011e00d80468307060c00241a38346001203bc077000901ae035800484c3128400241bf837e00120ffc1ff0009075e0eb800484b70aec00241d983b20012019c033000901f600d807c84b31244002406d80da0012126c2a900090916166800480cb0194002424386320012078c0f10009052e0a58004847b13f40024025804a001211cc2ad0009070e0e18004846b102c00240c381860012116c2ab0009015e02b8004839f073c002422b8926001207fc0ff000908a6243800482f305e400242278472001204cc0990009088622380048413082400241298252001210fc01b0821086621a8004842f006c364421588b20012109c30d000901360268004815f02bc002420f8036) (ReplayFast.packedGroup 6 0xb41d8808d036e181c17080370086006400b4043800a02e41e4825307fa05d201bc00500220fec20383c907aa01540df402d8022001412d8049005a0bfc1194025817a00dc3f54015800e2f2a008c0a3000e0094336899f002a090c56a865900862de433a876f0022022c24e8d3505a607fc0524043802a00941f881190ee900563b980a31572009418a8773133e0054002863b0146151c0828bcf015600cc5f0821d0e320f3a019c00517c2087438387031a5e134c11f8421041e031c58d81ec802b001c12f877b002a0b84056844b006604dc30184ad096610f409a40418cb206f201bca25105900ce17080ad026e112c11e8515095e1442012c0070eed008e02880b2802b001c23e400b800e200c02987b4800f002c132800b00ae0cac09380050112015c003801500160cac0488274802b005402b800b000e285c04a401580ae002c1958275038e2b5407a4007800e201c01f80150046002c40a8291102d008e00a8053001612a414887c90b9605ba00ac005001600cc195802500460052019c015004a179456a80050016090c003820b00f204ec02881a1095a34d2012cad5004a005656a800b05be005401980f7000900ce254800b000e090c02880ad04ce093c05c80e4804b0e3c0298a2c8017002c02b8025094600da012c00b004a001c1358850805712a406d87c8804b015c0058033004a06241c7802b06fe0a7406c402b820e07dc54680050a8e06242518527050a0a7425784c10b7e17bc21d8a7f09d500960198005000e0624251821100560dfc295829d0082205404e8451004a132a020ca8d008100ae0208353000e128c0158001100d009640a8443101a108c1654001800a00042df84c1069e12bc012884f06ba11442228081040a2d8405a812e805700ac54580de80830624251838f145a0104295837d14fe018a020c005094611fc29384a9053a0114000402b8312128c054832f008600ac52e4033801e2b54019402b8566128c003852b08a201dc30580bf09c1002e015800700162142015c02b0082001c3f7402b800a013c015804700b61efc05b84b880b70014005818900b606ac3e48817054e0d54081405b8bca0624003838f00b603640f080e90539016e0028083054d011e0238919009d011e005804f0276017402387c88057013c02b81890952099c06d838f005603643e44057800e1dea027c005009e17943d8800b0ffe194c3b981890a920d54153404f80561ec2019c005033e096c197817b054e14ac027805b045e14f40f2402b800e00aa00bc169002d00ae02182b304b6010c054809e800f002c003401b8c9e026404b40078056006c04a801b000e24643ff402b80361e2a011c1bb024d006e56a80078036044c003801b00661f2401580050946008c030402b800a006c01987c900be22541c781bb102e076c03e4007800a006c015854b02760e3c003832503b61fd406c8285053a0b3c0738b22800f006c01580570082001a02bc01b00a600aa018cacb000900ae002802b095204ec1c780330f62036453f827303c20a740aa83490cb202dc4d987b30b0e0c9443582cf01ce1f4c0cc810d04ae2d0c09580a0805700c422586bf095a16cc686401b8036053c00280570055014e0448004805700ac3b7403f9912001200dc78b003600fc3b9401b80a6006a02fc1370175014e09d805e803700143d88093027602ec00d8053095203dc3f440618112205a02bc0890ee9014603a8631018201441db404b848602b409b818b0196009c1d8402b829e024c015832902bd006e049819f04b60c8c11882b103f221ac08e83568033096c0498125014d003e00287e901121ec2002c005001e0b4c02583210459003e00c8005009600e4007805700c2006c01082010506000c138401b80ca00e404c87eb0f620d8c001833700361a041a184ab127a2c541aa818080c3019401c80990ab607c40e9820703ba068c0ef81a7038629941d88227034a11840ab806110462e9401040618fd61ec406d83631a0a000c2a9812080af060c007404b862a003a00cc00b001f001400c800f06420bec093400f8f162b540028019029a1dec002801900ae01843c5800f0096267c45740618946089202bc0050032053400c800503d2053c3c5804b800a012c12180d280970b4c2ad81fd00ae358418f81c5166500660028019009600e40308067018a31b451b815080cf1ffc3f584a703ce254a030c061000a006401c804b05f601a4043828304d20d0403581ef0f920a3c0e58399035e06a45ce8d2f028a336c36686fb0e0a05ac0338085174501ae01c806b068204143dc406b868200e409481050f7d01a63f781290fe9018600280190072050c025c019000a012c19284a3031209fc0f0819d0539012e02589190e021ffa025c01900960184002837b02f60c9403f806b07490186025801902f60014192855b03e218e40348061054609740f080eb074a197c1e98355061e0a52030c04100c101a600c8005064a05ec03487f480d710c414e406981d621bc63a80c90219018653f817b019e01a2025c01902f60014192804b054601cc038823710f1012e0e9801902f60014192806100960e3c0f880d903c2149408f824b027901a6192807f071e156c06c827303c21d34076816c80c3006404d800480331e2c3b98ab90ef601a43b9878b00c200140e9806b010e))) (q (q (ReplayFast.packedGroup 5 0x56003882c801f00140088009000218ec00583411a5e003c25c88790582007c1ee400f802200e4105800b0012003c33b8816801f00140058009068200042a3863b05860b9c06388bf00060fbc15b8d2f01562f845e7821703260874019818f0dde0f34070847517f62392005c7ff001600ec3fa8009089e0044002800901f2000400183ef056e139c00780eb005622a423c821107be0f642c38164801700443ff80b10013001c4118007001600243f580010022001404c85e5002a0cdc15b83ef02a62a14099848500da06340b981b1006a0f8c03c40158022001c00287b5030603142f281bb100603ac32780c3093a088c05a801b00da05cc0d883b900f20f6c22b84728017001c00487b50fd60004416801502090026004800100ca026400583370d05002e0088007041600fc0ea4009800e000441687eb002a002400280070022082c2a3863b15722f3c05580f9006603641e683590846208a004c007000220b40f9820b0fd6179426780070022001432985c50a8e066c07c80d9050a2d0c13685ee8003001c00080db05050006000800b02fe001c002803d050500060038017001605fc141803700120b8400c81c90002201a00cc1ad011a06da005c007002e1fac41680150016001c00880e30506006401b881c803300140038011050618ec32989b314c22ae45f080f9043e03646cb868f0a220d5425e811a8017002c003882d000e1fac14180070022082c10680d9033603e200bc0070506036c0128017017a28dc00382830032009c01680248033009400b8059000e0a0c00b8019004a1fa43d8817f000100960038025002d00660548011000a02b412d820d135214f41284017800e0a0c06d8007000a0a0c00b801902fe00f601b82110056212201bc01105c202b4145823c805b00140bf81670f62152c01683cd00561fd2016c0050c760d145f080408057155400840198022001c141801703e61fac20780190eaa2f2c64581ff031a00ac170850c805700140088007050618ec53086531366127c25280d9043e056c2888d970d1e15dc0738355097a058c08a833c8033001c00c881c804f0044054820d035a0c9c07f81cd0761005e003828301b6001c002863b002e00b4013802b00021fa440b8711084e0b0c32c8a2f15fe2892000c00705060b8405684bf006e0002015c027007a00aa013c00705060b8405687b51006009c25f8037889604dc301402d82fe001c002801106621fac20787b510062a3466a80f915390006003800505060b840008355152e04640b34027800e001414182e10fd61ed44018623000100660568137004d005e0038283015a02a412d820d035a) (ReplayFast.packedGroup 4 0x2b54001800d1ac20f9c02c804f1299003656a8001102e217c142804110a1002e00082df00ad001e01e80af035a00fc1d840058002011c024829b00ea014400285e5000e0934130801f02620ec2003c001008e090c17b80050bca01d414d8049000e00340098b468013014c00c40058002090c023805100ea0114056804b0046039405c8187049e05c42ff8601005e057401a4001800a0024000800300410016004800b06820004012803b001e00440628ab9110e0b9c3e481af0c3620ec5ce8a3f000a0e7a008c00100120094007800b068234bc0018011093a009c1478b9d039628fc1aa8145020a21e40ca8cdb056e0fbc1fc86fb005205ac2df8ad0804f28bc3e440118012010c000800b0682000c0088b9d020a21e415b84e70a5e28dc0d9802b017a00b41f080268023002400080250076003c005834100061f243df80ab179e00cc1e6802b00b5001e00880070099003600880070019004e003801280b7001c13140599aaa004202bc011000e2f1202ac00700f60042027c0fb0021012612a8010808f03440084045800e0a0a021c0f9002101060bc8010800b03cc002403f80220824002403d85d6004201dc63b000900e61968010805b042c008402784220012012c5470009007e03c80048037001c3da4019800e200a00bc3210021)) (q (ReplayFast.packedGroup 2 0x1c0028001001a000c56a87c9051e0d0c0298b6307260e645758817073e0d5400b82d307ce0c4c36e81e3003900360028ad50029002e0068045000a002c1a1806f006e05da006c045000e000400d800b002a109402a80310031002e56a8004800f000400380450016000c0108005000200e400380450016) (ReplayFast.packedGroup 0 0xb000a052c0008003066d000600080070036015400440058016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2480234 : (runProg 6 (evenMask 217) (s2480234,get4 s2480234 0) p2480234).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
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
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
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
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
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
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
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
  intro h3 h22 h28 h29 h33 h42 h44 h58 h60 h64 h93 h94 h106 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u43 := (R u60 (R u44 (R u42 Z2226 42) 44) 60)
  have u48 := (R u60 (R u44 (R u42 Z2235 42) 44) 60)
  have u36 := (R u60 (R u44 (R u42 Z2237 42) 44) 60)
  have u12 := (R u60 (R u44 (R u42 Z2239 42) 44) 60)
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
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480234 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4033,(R u1 Z5 1),(R u1 Z5 1)⟩,Z958,(R u101 Z1896 101),Z2904⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4149 u48 48),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1175 71),Z2276,(R Z3205 u122 122)⟩,⟨Z578,(R (R Z1364 u28 28) u155 155),(R u121 Z2519 121),Z3489⟩,⟨Z799,Z1597,(R u101 Z2736 101),(R (R Z3952 u12 12) u43 43)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4069,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1003,(R u101 Z1938 101),(R u121 Z2935 121)⟩,⟨Z387,Z1215,(R u42 Z2336 42),Z3258⟩,⟨(R (R Z650 u69 69) u93 93),Z1423,Z2594,Z3665⟩,⟨(R u65 Z849 65),Z1650,Z2784,(R Z3972 u43 43)⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u12 12) u36 36),Z4100,(R (R (R Z163 u3 3) u12 12) u36 36),(R (R (R Z163 u3 3) u12 12) u36 36)⟩,Z1053,Z2049,(R u57 Z3012 57)⟩,⟨(R u42 Z450 42),(R u57 Z1239 57),Z2409,(R Z3311 u124 124)⟩,⟨(R u7 Z707 7),(R u29 Z1501 29),Z2648,Z3825⟩,⟨Z895,Z1751,Z2807,(R Z3992 u48 48)⟩⟩,⟨⟨⟨Z293,Z4122,Z293,Z293⟩,(R u7 Z1137 7),(R u121 Z2109 121),(R u121 Z3132 121)⟩,⟨(R (R (R Z515 u3 3) u12 12) u43 43),Z1294,Z2476,Z3382⟩,⟨(R u71 Z751 71),Z1559,Z2685,(R Z3926 u48 48)⟩,⟨Z916,Z1851,Z2856,(R Z4012 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4039,(R u65 Z21 65),(R u65 Z21 65)⟩,Z969,(R u101 (R Z1904 u69 69) 101),Z2909⟩,⟨⟨(R u7 Z341 7),Z4154,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1189,(R u37 Z2291 37),(R (R Z3210 u94 94) u122 122)⟩,⟨Z593,Z1378,Z2541,Z3505⟩,⟨Z803,(R Z1602 u93 93),Z2754,(R Z3956 u12 12)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4074,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1011,Z1958,(R u121 Z2939 121)⟩,⟨(R u1 Z398 1),Z1221,Z2349,Z3262⟩,⟨Z656,Z1431,(R Z2618 u179 179),Z3696⟩,⟨Z866,(R Z1655 u94 94),Z2791,Z3976⟩⟩,⟨⟨⟨Z181,(R (R Z4106 u36 36) u43 43),Z181,Z181⟩,Z1114,Z2053,(R u121 Z3038 121)⟩,⟨Z467,(R u57 (R u29 Z1248 29) 57),Z2418,Z3317⟩,⟨(R u7 Z716 7),(R u29 Z1507 29),Z2654,(R Z3896 u12 12)⟩,⟨Z902,(R Z1760 u106 106),Z2817,Z3997⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4128,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1146 7),(R u42 Z2126 42),(R u121 Z3143 121)⟩,⟨Z526,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2484 u108 108),Z3388⟩,⟨Z772,(R u29 Z1564 29),(R Z2694 u124 124),Z3936⟩,⟨Z924,Z1867,Z2866,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4044,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z992 u28 28) u148 148),(R u37 Z1910 37),(R u57 Z2920 57)⟩,⟨⟨(R u71 Z362 71),Z4160,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1201,(R u101 Z2311 101),(R (R Z3233 u64 64) u191 191)⟩,⟨(R Z597 u108 108),Z1388,(R (R Z2565 u58 58) u178 178),Z3525⟩,⟨(R u1 Z817 1),Z1608,Z2767,(R Z3961 u22 22)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4080 u36 36),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1018,(R u37 (R u7 Z1974 7) 37),(R u121 Z2943 121)⟩,⟨(R u65 Z418 65),Z1225,Z2369,Z3294⟩,⟨Z696,(R Z1442 u124 124),Z2639,Z3757⟩,⟨Z879,(R u101 (R u65 Z1692 65) 101),Z2795,Z3981⟩⟩,⟨⟨⟨Z185,(R Z4112 u36 36),Z185,Z185⟩,(R Z1124 u94 94),Z2057,Z3105⟩,⟨Z478,(R u57 (R u29 Z1254 29) 57),Z2432,Z3322⟩,⟨(R u71 Z733 71),Z1516,(R u60 Z2662 60),Z3904⟩,⟨Z906,Z1799,Z2834,(R Z4002 u22 22)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z4140 u43 43) u48 48),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1161 71),(R u42 Z2135 42),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z538,(R (R Z1336 u94 94) u122 122),Z2488,Z3427⟩,⟨Z788,(R u29 Z1569 29),(R Z2699 u124 124),(R (R Z3941 u12 12) u22 22)⟩,⟨(R Z943 u3 3),(R u37 Z1873 37),(R (R Z2885 u64 64) u184 184),Z4023⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4049,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z997,(R u101 Z1934 101),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z368 71),Z4167,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1209,(R u101 Z2322 101),Z3245⟩,⟨(R Z621 u5 5),Z1392,(R Z2589 u122 122),Z3645⟩,⟨(R u65 Z840 65),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2778 u22 22),Z3967⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4090 u48 48),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1022,(R u101 (R u71 Z2000 71) 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u65 Z428 65),Z1231,(R Z2377 u106 106),Z3304⟩,⟨(R Z702 u94 94),(R (R u29 Z1469 29) u157 157),Z2644,Z3816⟩,⟨(R Z889 u22 22),Z1712,Z2799,(R Z3987 u36 36)⟩⟩,⟨⟨⟨Z190,(R Z4118 u48 48),Z190,Z190⟩,(R Z1128 u94 94),(R u57 (R u42 Z2070 42) 57),(R u57 (R u29 Z3112 29) 57)⟩,⟨(R Z490 u106 106),(R u121 Z1276 121),Z2465,Z3327⟩,⟨(R u71 Z742 71),(R u29 Z1555 29),Z2677,(R Z3916 u36 36)⟩,⟨Z910,Z1845,Z2843,(R Z4007 u22 22)⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z4145 u43 43),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1169 71),(R Z2219 u108 108),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z573,(R (R Z1340 u94 94) u122 122),(R u57 Z2499 57),Z3469⟩,⟨Z795,Z1585,(R u37 Z2716 37),(R Z3947 u12 12)⟩,⟨Z948,(R u101 Z1889 101),Z2889,Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4035,(R u1 Z15 1),(R u1 Z15 1)⟩,Z961,(R u101 Z1898 101),Z2906⟩,⟨⟨Z334,(R Z4151 u48 48),Z334,Z334⟩,Z1177,(R u37 Z2278 37),(R (R Z3206 u94 94) u122 122)⟩,⟨Z580,(R (R Z1365 u28 28) u155 155),(R u121 Z2523 121),Z3491⟩,⟨Z800,Z1598,(R u101 Z2742 101),(R (R Z3953 u12 12) u48 48)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4071 u43 43),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1004,(R u101 Z1939 101),(R u121 Z2936 121)⟩,⟨(R u1 Z389 1),Z1217,Z2339,Z3259⟩,⟨(R (R Z651 u69 69) u93 93),Z1425,Z2606,Z3666⟩,⟨(R u65 Z856 65),Z1651,Z2786,(R Z3973 u48 48)⟩⟩,⟨⟨⟨Z178,Z4102,Z178,Z178⟩,Z1056,Z2050,(R u57 Z3014 57)⟩,⟨Z457,(R u57 (R u29 Z1242 29) 57),Z2411,(R Z3312 u124 124)⟩,⟨(R u7 Z710 7),(R u29 Z1503 29),(R u60 Z2649 60),Z3854⟩,⟨Z897,Z1754,Z2808,Z3993⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4123,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u7 Z1139 7),(R Z2112 u106 106),(R u121 Z3136 121)⟩,⟨Z522,Z1305,Z2477,Z3384⟩,⟨Z754,Z1560,Z2686,Z3928⟩,⟨Z917,Z1856,Z2858,(R Z4013 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4040,(R u65 Z22 65),(R u65 Z22 65)⟩,Z970,Z1905,Z2910⟩,⟨⟨(R u7 Z342 7),Z4156,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1191,(R u101 Z2304 101),Z3211⟩,⟨(R Z594 u108 108),Z1379,Z2548,Z3506⟩,⟨Z804,(R Z1603 u93 93),Z2755,(R Z3958 u12 12)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4075,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1012,(R u37 (R u7 Z1962 7) 37),(R u121 Z2940 121)⟩,⟨(R u1 Z405 1),Z1222,Z2358,Z3263⟩,⟨Z683,Z1432,(R Z2619 u179 179),Z3752⟩,⟨Z868,(R Z1656 u94 94),Z2792,Z3978⟩⟩,⟨⟨⟨Z182,(R (R Z4107 u36 36) u48 48),Z182,Z182⟩,Z1115,Z2054,(R u121 Z3039 121)⟩,⟨Z469,(R u57 Z1250 57),Z2420,Z3318⟩,⟨(R u7 Z722 7),(R u29 Z1510 29),(R u60 Z2656 60),Z3898⟩,⟨Z903,(R Z1763 u106 106),Z2824,Z3998⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4129,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1148 7),(R u44 (R u42 Z2128 42) 44),(R Z3155 u93 93)⟩,⟨Z529,(R (R Z1313 u58 58) u154 154),Z2485,Z3390⟩,⟨(R (R Z780 u12 12) u48 48),(R u29 Z1565 29),(R Z2695 u124 124),Z3938⟩,⟨Z926,(R Z1868 u108 108),(R (R Z2880 u64 64) u184 184),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4045,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z994 u28 28) u148 148),(R u37 Z1913 37),(R u57 Z2922 57)⟩,⟨⟨(R u71 Z364 71),Z4161,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1202,(R u101 Z2316 101),(R (R Z3234 u64 64) u191 191)⟩,⟨(R Z598 u108 108),Z1389,(R (R Z2567 u58 58) u178 178),Z3545⟩,⟨(R u1 Z821 1),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2770,Z3962⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4083,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1019,(R u101 (R u71 Z1988 71) 101),(R u121 Z2944 121)⟩,⟨(R u65 Z422 65),Z1226,Z2370,Z3298⟩,⟨(R Z699 u94 94),(R Z1444 u124 124),Z2641,Z3773⟩,⟨Z880,(R u101 (R u65 Z1698 65) 101),Z2796,Z3982⟩⟩,⟨⟨⟨Z186,(R Z4113 u36 36),Z186,Z186⟩,Z1125,Z2059,(R u57 Z3106 57)⟩,⟨Z480,(R u121 Z1265 121),Z2434,Z3323⟩,⟨(R u71 Z736 71),Z1519,(R u60 Z2665 60),Z3906⟩,⟨Z907,Z1813,Z2837,(R Z4004 u22 22)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4141 u43 43),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1163 71),(R (R (R u42 Z2142 42) u58 58) u170 170),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z540,(R (R Z1337 u94 94) u122 122),(R u57 Z2490 57),Z3430⟩,⟨Z790,Z1571,(R u37 Z2703 37),(R Z3942 u12 12)⟩,⟨Z944,(R u37 Z1879 37),Z2886,Z4024⟩⟩⟩,⟨⟨⟨⟨Z35,Z4066,Z35,Z35⟩,Z999,(R u101 Z1935 101),(R u57 Z2927 57)⟩,⟨(R u71 Z369 71),Z1210,Z2325,Z3253⟩,⟨Z626,Z1393,(R Z2591 u122 122),Z3651⟩,⟨(R u65 Z843 65),Z1637,Z2780,(R Z3968 u36 36)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4092,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1023,Z2011,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u65 Z430 65),Z1232,(R Z2380 u106 106),Z3305⟩,⟨(R Z703 u94 94),(R (R u29 Z1470 29) u157 157),Z2645,Z3820⟩,⟨Z891,(R u42 Z1729 42),Z2800,Z3988⟩⟩,⟨⟨⟨Z287,(R Z4119 u48 48),Z287,Z287⟩,Z1129,(R u57 (R u42 Z2074 42) 57),(R u57 Z3116 57)⟩,⟨(R Z491 u106 106),(R u121 Z1277 121),Z2469,Z3328⟩,⟨(R u71 Z745 71),(R u29 Z1556 29),Z2679,Z3919⟩,⟨Z911,Z1847,Z2847,(R (R Z4009 u22 22) u43 43)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4146 u43 43),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1171 71),(R Z2220 u108 108),Z3187⟩,⟨Z574,Z1341,(R u57 Z2503 57),Z3471⟩,⟨Z796,Z1586,(R u37 Z2719 37),(R (R Z3948 u12 12) u36 36)⟩,⟨Z950,(R u101 Z1891 101),Z2896,Z4029⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4037,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z964,(R u101 Z1899 101),Z2907⟩,⟨⟨(R u7 Z339 7),(R Z4152 u48 48),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1182,(R u37 Z2281 37),(R (R Z3207 u94 94) u122 122)⟩,⟨Z584,(R (R Z1366 u28 28) u155 155),(R u121 Z2525 121),Z3500⟩,⟨Z801,(R Z1600 u93 93),Z2748,(R Z3954 u12 12)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4072 u48 48),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1008,(R u101 Z1940 101),(R u121 Z2937 121)⟩,⟨(R u1 Z392 1),Z1219,(R u42 Z2346 42),Z3260⟩,⟨Z652,Z1426,(R Z2615 u179 179),Z3668⟩,⟨Z859,(R Z1653 u94 94),Z2788,Z3974⟩⟩,⟨⟨⟨Z179,(R Z4103 u36 36),Z179,Z179⟩,(R (R Z1073 u69 69) u93 93),Z2051,(R u121 Z3036 121)⟩,⟨(R u42 Z459 42),(R u57 Z1244 57),Z2414,(R Z3315 u124 124)⟩,⟨(R u7 Z713 7),(R u29 Z1504 29),Z2651,Z3866⟩,⟨Z899,Z1757,Z2811,Z3994⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4124,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u7 Z1143 7),(R u42 Z2122 42),(R u121 Z3137 121)⟩,⟨Z523,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2482 u108 108),Z3385⟩,⟨Z758,Z1562,Z2689,Z3930⟩,⟨Z919,(R Z1865 u108 108),Z2859,(R Z4015 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4042 u43 43),(R u65 Z23 65),(R u65 Z23 65)⟩,Z971,(R u37 Z1907 37),Z2911⟩,⟨⟨(R u7 Z343 7),Z4157,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1199,(R u101 Z2307 101),Z3231⟩,⟨(R Z595 u108 108),Z1381,(R (R Z2562 u58 58) u178 178),Z3519⟩,⟨Z811,(R Z1605 u93 93),Z2758,(R Z3959 u12 12)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4077,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1014,(R u37 (R u7 Z1971 7) 37),(R u121 Z2941 121)⟩,⟨(R Z410 u137 137),Z1223,Z2359,Z3292⟩,⟨Z687,Z1434,Z2624,Z3754⟩,⟨Z873,Z1657,Z2793,Z3979⟩⟩,⟨⟨⟨Z183,(R Z4108 u36 36),Z183,Z183⟩,Z1118,Z2055,(R u121 Z3040 121)⟩,⟨Z472,(R u57 Z1251 57),Z2424,Z3319⟩,⟨(R u7 Z723 7),Z1512,(R u60 Z2658 60),Z3900⟩,⟨Z904,Z1765,Z2829,(R Z3999 u22 22)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4130,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1149 7),(R u44 (R u42 Z2130 42) 44),Z3158⟩,⟨Z531,(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2486 u108 108),Z3424⟩,⟨Z785,(R u29 Z1566 29),(R Z2697 u124 124),(R Z3939 u12 12)⟩,⟨(R Z938 u3 3),(R Z1869 u108 108),(R (R Z2881 u64 64) u184 184),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4046,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z995 u28 28) u148 148),(R u101 Z1932 101),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z365 71),Z4163,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1203 u22 22),(R u101 Z2317 101),(R (R Z3235 u64 64) u191 191)⟩,⟨Z599,Z1390,Z2586,Z3548⟩,⟨(R u1 Z823 1),(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2776 u22 22),Z3963⟩⟩,⟨⟨⟨Z87,Z4084,Z87,Z87⟩,Z1020,(R u101 (R u71 Z1997 71) 101),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u65 Z424 65),Z1227,Z2371,Z3299⟩,⟨Z700,(R Z1445 u124 124),Z2642,Z3810⟩,⟨Z884,(R u101 (R u65 Z1703 65) 101),Z2797,Z3984⟩⟩,⟨⟨⟨Z187,(R Z4116 u43 43),Z187,Z187⟩,(R Z1126 u94 94),Z2060,(R u57 Z3110 57)⟩,⟨Z483,(R u121 Z1270 121),Z2463,Z3324⟩,⟨(R u71 Z739 71),Z1553,Z2674,Z3910⟩,⟨Z908,Z1814,Z2839,(R (R Z4005 u22 22) u36 36)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z4142 u43 43),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1165 71),(R Z2217 u108 108),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z541,(R Z1338 u122 122),(R u57 Z2493 57),Z3445⟩,⟨Z791,Z1572,(R u37 Z2706 37),(R Z3943 u12 12)⟩,⟨Z945,(R u37 Z1880 37),Z2887,(R Z4026 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4067 u36 36),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1000,(R u101 Z1936 101),(R u57 Z2928 57)⟩,⟨(R u71 Z370 71),Z1212,Z2329,Z3256⟩,⟨Z629,Z1421,(R Z2592 u122 122),Z3661⟩,⟨(R u65 Z845 65),Z1638,Z2781,Z3969⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4094,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1046 u5 5) u22 22),(R (R Z2033 u36 36) u48 48),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z440,Z1233,Z2382,Z3306⟩,⟨(R Z704 u94 94),(R (R u29 Z1472 29) u157 157),Z2646,Z3823⟩,⟨Z892,(R u42 Z1732 42),Z2802,Z3989⟩⟩,⟨⟨⟨Z289,Z4120,Z289,Z289⟩,(R u7 Z1132 7),(R u121 Z2102 121),(R u57 Z3117 57)⟩,⟨Z493,(R Z1282 u93 93),Z2470,Z3353⟩,⟨(R u71 Z746 71),(R u29 Z1557 29),Z2680,Z3920⟩,⟨Z912,Z1848,Z2850,(R (R Z4010 u22 22) u48 48)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4147 u48 48),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1172 71),(R Z2221 u108 108),Z3192⟩,⟨Z575,(R (R Z1362 u28 28) u155 155),(R Z2511 u33 33),Z3472⟩,⟨Z797,Z1588,(R u101 Z2729 101),(R Z3949 u12 12)⟩,⟨Z952,(R u101 Z1892 101),Z2898,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4038 u36 36),(R u65 Z19 65),(R u65 Z19 65)⟩,Z966,(R u101 Z1901 101),Z2908⟩,⟨⟨(R u7 Z340 7),Z4153,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1187,(R u37 Z2285 37),(R (R Z3209 u94 94) u122 122)⟩,⟨Z586,Z1372,(R u121 Z2529 121),Z3501⟩,⟨Z802,(R Z1601 u93 93),Z2753,(R Z3955 u12 12)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4073,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1010,(R u101 Z1941 101),(R u121 Z2938 121)⟩,⟨(R u1 Z396 1),Z1220,(R u42 Z2348 42),Z3261⟩,⟨Z653,Z1428,(R Z2616 u179 179),Z3670⟩,⟨Z864,(R Z1654 u94 94),Z2790,Z3975⟩⟩,⟨⟨⟨Z180,(R Z4104 u36 36),Z180,Z180⟩,(R (R Z1075 u69 69) u93 93),Z2052,(R u121 Z3037 121)⟩,⟨(R u42 Z460 42),(R u57 Z1245 57),Z2415,(R Z3316 u124 124)⟩,⟨(R u7 Z714 7),(R u29 Z1506 29),(R u60 Z2652 60),Z3868⟩,⟨Z901,(R Z1759 u106 106),Z2815,Z3995⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4125,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1145 7),(R u42 Z2124 42),(R u121 Z3142 121)⟩,⟨Z525,(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2483 u108 108),Z3386⟩,⟨Z761,Z1563,Z2692,Z3932⟩,⟨Z922,(R Z1866 u108 108),Z2863,(R Z4016 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4043 u48 48),(R u65 Z25 65),(R u65 Z25 65)⟩,Z977,(R u37 Z1908 37),(R u57 Z2919 57)⟩,⟨⟨(R u7 Z344 7),Z4158,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1200,(R u101 Z2310 101),(R (R Z3232 u64 64) u191 191)⟩,⟨(R Z596 u108 108),Z1384,(R (R Z2563 u58 58) u178 178),Z3524⟩,⟨(R u1 Z814 1),Z1606,Z2764,Z3960⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4078,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1017,(R u37 (R u7 Z1973 7) 37),(R u121 Z2942 121)⟩,⟨(R u65 Z415 65),Z1224,Z2365,Z3293⟩,⟨Z689,Z1437,Z2630,Z3756⟩,⟨Z878,(R Z1658 u94 94),Z2794,(R Z3980 u22 22)⟩⟩,⟨⟨⟨Z184,(R Z4110 u36 36),Z184,Z184⟩,(R Z1123 u94 94),Z2056,(R u121 Z3041 121)⟩,⟨Z477,(R u57 (R u29 Z1253 29) 57),Z2427,Z3321⟩,⟨(R u7 Z725 7),Z1513,Z2660,(R Z3902 u22 22)⟩,⟨Z905,(R (R (R (R Z1787 u3 3) u33 33) u36 36) u43 43),Z2833,(R Z4000 u22 22)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4131,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u71 Z1158 71),(R u44 (R u42 Z2132 42) 44),Z3168⟩,⟨Z535,Z1328,(R Z2487 u108 108),Z3425⟩,⟨Z787,(R u29 Z1568 29),(R Z2698 u124 124),(R Z3940 u12 12)⟩,⟨(R Z940 u3 3),(R Z1870 u108 108),(R (R Z2884 u64 64) u184 184),(R Z4022 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4048,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z996 u28 28) u148 148),(R u101 Z1933 101),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z366 71),Z4164,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1205 u22 22),(R u101 Z2320 101),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u29 Z611 29),Z1391,(R Z2588 u122 122),Z3613⟩,⟨(R u1 Z827 1),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2777 u22 22),Z3965⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4088 u43 43),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1021,(R u101 (R u71 Z1999 71) 101),Z2999⟩,⟨(R u65 Z427 65),Z1228,Z2375,Z3300⟩,⟨(R Z701 u94 94),(R Z1446 u124 124),Z2643,Z3811⟩,⟨(R Z887 u22 22),(R u101 (R u65 Z1704 65) 101),Z2798,Z3986⟩⟩,⟨⟨⟨Z189,(R Z4117 u43 43),Z189,Z189⟩,(R Z1127 u94 94),Z2064,(R u57 Z3111 57)⟩,⟨(R Z488 u106 106),(R u121 Z1271 121),Z2464,Z3325⟩,⟨(R u71 Z740 71),(R u29 Z1554 29),Z2676,Z3914⟩,⟨Z909,Z1817,Z2841,(R Z4006 u22 22)⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z4143 u43 43),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1167 71),(R Z2218 u108 108),(R (R Z3183 u58 58) u190 190)⟩,⟨Z545,(R (R Z1339 u94 94) u122 122),(R u57 Z2497 57),Z3449⟩,⟨Z794,Z1584,(R u37 Z2710 37),(R Z3945 u12 12)⟩,⟨Z947,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2888,(R Z4027 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4068,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1002,(R u101 Z1937 101),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z386,Z1213,(R u42 Z2335 42),Z3257⟩,⟨Z632,Z1422,(R Z2593 u122 122),Z3663⟩,⟨(R u65 Z847 65),Z1641,Z2783,Z3970⟩⟩,⟨⟨⟨Z141,Z4096,Z141,Z141⟩,Z1050,Z2048,(R u57 Z3010 57)⟩,⟨Z446,Z1235,(R (R Z2404 u43 43) u48 48),Z3310⟩,⟨Z705,(R (R u29 Z1473 29) u157 157),Z2647,Z3824⟩,⟨Z894,Z1750,Z2806,(R Z3991 u43 43)⟩⟩,⟨⟨⟨Z290,Z4121,Z290,Z290⟩,(R u7 Z1135 7),(R u121 Z2106 121),(R u57 (R u29 Z3118 29) 57)⟩,⟨Z505,Z1288,Z2475,Z3359⟩,⟨(R u71 Z748 71),Z1558,Z2683,(R Z3924 u43 43)⟩,⟨Z914,Z1850,Z2855,(R Z4011 u22 22)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z4148 u48 48),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1174 71),Z2222,Z3198⟩,⟨Z577,(R (R Z1363 u28 28) u155 155),(R u121 Z2516 121),Z3488⟩,⟨Z798,Z1589,(R u101 Z2734 101),(R Z3950 u12 12)⟩,⟨Z954,(R u101 Z1895 101),Z2903,Z4032⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2480234 ok2480234)
