import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (lf 155653) (lf 127005875314855) (lf 6510288921) (lf 3211553)) (node (lf 9731940489) (lf 4362477613) (lf 1053968771944571042) (lf 3211615)) (node (lf 10330573015638421438472) (lf 12953542837) (lf 139104127590573) (lf 94568469331996)) (node (lf 123705863938193) (lf 125908377247941) (lf 208915598884956) (lf 125358553464916))) (node (node (lf 10000343173) (lf 128104447402149) (lf 68725718605853) (lf 3440941)) (node (lf 46730922074131) (lf 3557187619) (lf 108203214782563847118798886) (lf 3359079)) (node (lf 50031738724379) (lf 12148121757) (lf 1657385143260479536) (lf 116559507521576)) (node (lf 24741763391523) (lf 1794253) (lf 1720442135784439870) (lf 24741763391523))) (node (node (lf 92918464454789) (lf 1417261) (lf 139103053717661) (lf 3391803)) (node (lf 99516071190675) (lf 1387137825643986964) (lf 860201) (lf 3391859)) (node (lf 2080595991) (lf 4228341807) (lf 2056403) (lf 100067638165556)) (node (lf 88255274378863047984037892) (lf 1712209) (lf 3449251) (lf 88255274378863047984037892))) (node (node (lf 148437157003280) (lf 12819243183) (lf 12986944727638820388896) (lf 3408201)) (node (lf 30238650343447) (lf 100617327796375) (lf 8389501035) (lf 3473791)) (node (lf 53328528777241) (lf 1441187619047604256) (lf 1024123) (lf 138550679928886)) (node (lf 125906229436549) (lf 46734814781461) (lf 3195157) (lf 125906229436549)))) (node (node (node (lf 1335443) (lf 1035923583082487970) (lf 123159866671256) (lf 3211559)) (node (lf 11879587985) (lf 3288670225) (lf 13134550210374361710628) (lf 3342687)) (node (lf 88520954929289) (lf 12550840493) (lf 909415) (lf 105563585773596)) (node (lf 123708011454617) (lf 116561924366468) (lf 17249050875) (lf 1867876))) (node (node (lf 13221666949) (lf 792726454291169416) (lf 68725987057741) (lf 3375413)) (node (lf 15944596496389) (lf 3691405331) (lf 130857454854310) (lf 3506535)) (node (lf 87421711769747) (lf 1135012671697289372) (lf 1007735) (lf 126455112319016)) (node (lf 55528357404707) (lf 5436448837) (lf 17249050817) (lf 55528357404707))) (node (node (lf 92368641532036) (lf 11068532859376786243596) (lf 6510338079) (lf 3350935)) (node (lf 86321931657349) (lf 1387137825643986964) (lf 15638241449) (lf 3219847)) (node (lf 6375858207) (lf 96111964126363120197550110) (lf 1728691) (lf 1474612)) (node (lf 99517413499043) (lf 5436448785) (lf 3547567) (lf 99517413499043))) (node (node (lf 11678236816) (lf 16040452263) (lf 9445746396616225063072) (lf 3244363)) (node (lf 100615985504407) (lf 104465887019158) (lf 68726792478765) (lf 94568200896536)) (node (lf 53328528744465) (lf 141300197744817) (lf 1007723) (lf 123157785346106)) (node (lf 30239321546787) (lf 12544182333624451366932) (lf 3408153) (lf 30239321546787)))) (node (node (node (lf 2483101701) (lf 57727649128487) (lf 6376087579) (lf 3408169)) (node (lf 1812127763) (lf 106114751783081) (lf 128108474179749) (lf 3490145)) (node (lf 720660063086346376) (lf 16980074669) (lf 7449927727) (lf 125354795368476)) (node (lf 2886000675) (lf 5436383241) (lf 1153060609606910172) (lf 126458870415456))) (node (node (lf 22541666164741) (lf 1044931881915941000) (lf 51132995575837) (lf 3506485)) (node (lf 46730922074117) (lf 12550840499) (lf 7047274597) (lf 3375473)) (node (lf 1286173) (lf 35738356244511) (lf 1007715) (lf 102266124582956)) (node (lf 55528357437477) (lf 7315497029) (lf 3195139) (lf 55528357437477))) (node (node (lf 9887797112474236461060) (lf 3288719399) (lf 53332690051161) (lf 3473729)) (node (lf 117108257235077) (lf 1499191) (lf 7449960491) (lf 3441021)) (node (lf 12819095707) (lf 105015911309487) (lf 7986798647) (lf 138550545711156)) (node (lf 95119098552453) (lf 6510223377) (lf 3244301) (lf 95119098552453))) (node (node (lf 5435957261) (lf 3288719405) (lf 6778806307) (lf 3375445)) (node (lf 1253401) (lf 1531963) (lf 8389501005) (lf 105563317338136)) (node (lf 87046200935750735069642768) (lf 1613893) (lf 16980599019) (lf 116561118134336)) (node (lf 30239724199971) (lf 990910679573217476) (lf 3522841) (lf 30239724199971)))) (node (node (node (lf 4630683653) (lf 10920940888539839889416) (lf 53332555817045) (lf 3195179)) (node (lf 14161207443) (lf 864788446912544912) (lf 1062975421309026468) (lf 3424613)) (node (lf 972865490711117960) (lf 16980123829) (lf 7449944113) (lf 98967321215016)) (node (lf 11476983971) (lf 12101532535098593280008) (lf 7986733119) (lf 138553901154406))) (node (node (lf 2751602697) (lf 10994520702001000833058) (lf 139103322218709) (lf 3424567)) (node (lf 46732801187861) (lf 12282388643) (lf 7047274537) (lf 3482023)) (node (lf 8117288054694580748428) (lf 4362592303) (lf 811059) (lf 123156845821996)) (node (lf 29140078338053) (lf 14832738501) (lf 3285391) (lf 29140078338053))) (node (node (lf 918828891648401540) (lf 4228243495) (lf 12986944728738600517712) (lf 3227973)) (node (lf 7822122132367603810436) (lf 11437512784544503578646) (lf 16846282987) (lf 3359103)) (node (lf 35736342749209) (lf 35738356162593) (lf 2097368) (lf 1490998)) (node (lf 125905424130181) (lf 14698586323) (lf 3260687) (lf 125905424130181))) (node (node (lf 3288604689) (lf 35737416605737) (lf 15772459235) (lf 3490133)) (node (lf 10330320810210796666888) (lf 11585104749883086422042) (lf 68726792429613) (lf 125354526933016)) (node (lf 123705863954585) (lf 5704818693) (lf 16846119099) (lf 126456722931776)) (node (lf 10847144912193109418018) (lf 1777753) (lf 3326235) (lf 10847144912193109418018))))) (node (node (node (node (lf 141839281831940) (lf 127005875298467) (lf 15101272277) (lf 3359011)) (node (lf 10805715085) (lf 3288702993) (lf 1876069) (lf 3277151)) (node (lf 88520954929301) (lf 12953542829) (lf 1135037413930401964) (lf 98966515908636)) (node (lf 123708011454621) (lf 125907840311429) (lf 1711436586065690716) (lf 126458065109076))) (node (node (lf 11074084997) (lf 128104984289447) (lf 53332555767885) (lf 3457325)) (node (lf 29139004465171) (lf 3557187603) (lf 130857454854370) (lf 3408231)) (node (lf 10404224882845128286226) (lf 16980025517) (lf 1657385143260282928) (lf 1376296)) (node (lf 29139809902627) (lf 1925325) (lf 1720442135247568958) (lf 29139809902627))) (node (node (lf 92919001325701) (lf 26941055131685) (lf 139103053652125) (lf 3440955)) (node (lf 117108257235091) (lf 169328347856932) (lf 15638257893) (lf 3252619)) (node (lf 4228112411) (lf 4228341791) (lf 2056371) (lf 102266661453876)) (node (lf 95119098552483) (lf 6510223437) (lf 3457285) (lf 95119098552483))) (node (node (lf 1302673) (lf 11745452199) (lf 141302345474209) (lf 3424585)) (node (lf 1252017190694215698) (lf 105015642742935) (lf 7315742765) (lf 3539327)) (node (lf 35736342732817) (lf 1441187619047604256) (lf 8389615723) (lf 105565599039546)) (node (lf 6641602578041397330052) (lf 51132995510293) (lf 3211543) (lf 6641602578041397330052)))) (node (node (node (lf 10872832132) (lf 1035927981531652258) (lf 6376104027) (lf 3227943)) (node (lf 1204243) (lf 4362477585) (lf 13134568226422339960868) (lf 3375457)) (node (lf 119307817394327) (lf 12550840477) (lf 7449927727) (lf 116558702215196)) (node (lf 8265006124671624773776) (lf 125358017388676) (lf 16980599021) (lf 1884262))) (node (node (lf 13221798021) (lf 1044931881915957412) (lf 53332555702301) (lf 3391797)) (node (lf 29139004497941) (lf 3959840803) (lf 130857387704486) (lf 3539303)) (node (lf 102815008792731) (lf 1135009372759752860) (lf 974947) (lf 138549740404776)) (node (lf 55528894275619) (lf 6241787981) (lf 17248821441) (lf 55528894275619))) (node (node (lf 24740957921293) (lf 11611185293) (lf 1576312652513886238) (lf 3375425)) (node (lf 99516339658901) (lf 169328347742228) (lf 128108541542568) (lf 3375485)) (node (lf 10805829783) (lf 106115691405495) (lf 137454121795762) (lf 123157382692916)) (node (lf 125905692565667) (lf 794705) (lf 3383707) (lf 125905692565667))) (node (node (lf 1187857) (lf 16040583343) (lf 1859683) (lf 3260747)) (node (lf 100615985488019) (lf 100617260679318) (lf 8389501029) (lf 98966247473176)) (node (lf 53330676293657) (lf 17248559281) (lf 1007707) (lf 125356808634426)) (node (lf 56627600613411) (lf 12544200348022960848916) (lf 3424537) (lf 56627600613411)))) (node (node (node (lf 4630585349) (lf 10920688686960707141640) (lf 8255135771) (lf 3424553)) (node (lf 10134659219) (lf 106114751766697) (lf 1062977070778040516) (lf 3514795)) (node (lf 972865490711134356) (lf 16980074653) (lf 16040935598) (lf 126454307012636)) (node (lf 87650737709102135901454371) (lf 12101532535098593296452) (lf 8255299679) (lf 138553498501216))) (node (node (lf 1677795333) (lf 32438747504683) (lf 68725718556701) (lf 3522869)) (node (lf 46732801155093) (lf 12148170915) (lf 57731273498665) (lf 3408241)) (node (lf 51129237020685) (lf 4362592315) (lf 1007699) (lf 105564659515436)) (node (lf 29139809902597) (lf 5167947789) (lf 3227907) (lf 29139809902597))) (node (node (lf 9887797121271134789636) (lf 4228259887) (lf 53332690051153) (lf 3506497)) (node (lf 117110136316053) (lf 34638307581975) (lf 109412288176133265261609002) (lf 3473789)) (node (lf 12819095703) (lf 105015911309471) (lf 17248887001) (lf 102266795671606)) (node (lf 125905692598437) (lf 1728595) (lf 3162383) (lf 125905692598437))) (node (node (lf 2214731785) (lf 35737416622121) (lf 7181492323) (lf 3391829)) (node (lf 18143619768341) (lf 11584834533905444192282) (lf 8389500973) (lf 116558433779736)) (node (lf 88521357631641) (lf 5704884293) (lf 16980599003) (lf 1572928)) (node (lf 56628540203047) (lf 990910679573217428) (lf 3195163) (lf 56628540203047)))) (node (node (node (lf 4630814725) (lf 10920940892388331929608) (lf 68725987057755) (lf 3244331)) (node (lf 7748434236364146507923) (lf 1466419) (lf 1062977070777794724) (lf 3457381)) (node (lf 1269787) (lf 12953428125) (lf 7449747505) (lf 100066832859176)) (node (lf 12013854883) (lf 745549) (lf 7449862207) (lf 12013854883))) (node (node (lf 2751668233) (lf 10994736874783114616866) (lf 123709890928797) (lf 3473719)) (node (lf 46732801122309) (lf 12282388627) (lf 860261) (lf 3506545)) (node (lf 2214846487) (lf 4362592287) (lf 679987) (lf 125355869110316)) (node (lf 55528894341157) (lf 15906480325) (lf 3293443) (lf 55528894341157))) (node (node (lf 253969) (lf 7449468967) (lf 12986944728738600517664) (lf 3211591)) (node (lf 7822230220957683957892) (lf 11437512780695877238806) (lf 16040943787) (lf 3383707)) (node (lf 53330676293663) (lf 1441187619047604256) (lf 1900760) (lf 123157516910646)) (node (lf 99517413499013) (lf 14295916691) (lf 3326223) (lf 99517413499013))) (node (node (lf 5436088337) (lf 26941055115281) (lf 15369789603) (lf 3539285)) (node (lf 10330573015638421454868) (lf 12819325099) (lf 59930162339885) (lf 126454038577176)) (node (lf 88521223381137) (lf 6778560517) (lf 2072701) (lf 138551351017536)) (node (lf 100616656707747) (lf 6510288981) (lf 3391773) (lf 100616656707747))))) (node (node (node (node (lf 1204357) (lf 127005875364007) (lf 14564368537) (lf 3178789)) (node (lf 11879456905) (lf 35737416572945) (lf 13134568226422340206660) (lf 3293535)) (node (lf 84122774184073) (lf 12953542813) (lf 1957999) (lf 100066027552796)) (node (lf 106113677861009) (lf 125908377182341) (lf 1711436586065690716) (lf 138552693194836))) (node (node (lf 13221568645) (lf 128104447402121) (lf 68725987057749) (lf 3522861)) (node (lf 46731190509587) (lf 3959873587) (lf 1071984270166999206) (lf 3424615)) (node (lf 10404368998033204142098) (lf 16980025501) (lf 1657385142991847472) (lf 123156577386536)) (node (lf 55528088969251) (lf 1925339) (lf 1720439936224313406) (lf 55528088969251))) (node (node (lf 92919001391241) (lf 59926672416811) (lf 1826911) (lf 3522875)) (node (lf 99516339626131) (lf 169328347856916) (lf 128108608659625) (lf 3449251)) (node (lf 6375596059) (lf 4228309039) (lf 1859795) (lf 105565196386356)) (node (lf 99517145063587) (lf 663629) (lf 3482023) (lf 99517145063587))) (node (node (lf 1433745) (lf 12819226795) (lf 8302034753247350751392) (lf 3490121)) (node (lf 1252030385236402194) (lf 855784546461073558) (lf 68726792478821) (lf 85772107743256)) (node (lf 53330676293661) (lf 175926222913568) (lf 8389615707) (lf 116560715481146)) (node (lf 8412490009117514285188) (lf 12544200349672429731908) (lf 3227927) (lf 8412490009117514285188)))) (node (node (node (lf 1089541) (lf 1384489) (lf 6241869851) (lf 3260711)) (node (lf 1543675923) (lf 91880723694654925561987088) (lf 130307766132963) (lf 3408225)) (node (lf 119307280507017) (lf 16980074677) (lf 909359) (lf 1277980)) (node (lf 2617548835) (lf 21878325319) (lf 17249050861) (lf 2064508))) (node (node (lf 7231862348606289805445) (lf 1044928033423917192) (lf 68725987057693) (lf 3424565)) (node (lf 46731190542357) (lf 3959840787) (lf 1908841) (lf 3359083)) (node (lf 981871590655615122) (lf 1564735) (lf 974931) (lf 98967589650476)) (node (lf 29140078370853) (lf 7315529805) (lf 141304157438144) (lf 29140078370853))) (node (node (lf 42334217707533) (lf 8707655931444491223180) (lf 14967062686) (lf 3408193)) (node (lf 117108525703317) (lf 12148056213) (lf 7449976939) (lf 3391869)) (node (lf 12819112095) (lf 106115691372719) (lf 974951) (lf 125356405981236)) (node (lf 125906229436579) (lf 6510223377) (lf 3227913) (lf 125906229436579))) (node (node (lf 1140957193) (lf 1450033) (lf 6913040483) (lf 3342667)) (node (lf 86871620378770) (lf 104465886920854) (lf 7315693645) (lf 100065759117336)) (node (lf 53330676293649) (lf 17248559265) (lf 1007675) (lf 126456320278586)) (node (lf 30239724216359) (lf 12544200349672429617172) (lf 3473689) (lf 30239724216359)))) (node (node (node (lf 4630618117) (lf 10920940892388331929636) (lf 104576584825608357357961242) (lf 3457321)) (node (lf 12013707411) (lf 97318390276241) (lf 1062977070778040484) (lf 3539297)) (node (lf 972861642219094152) (lf 12953493677) (lf 7449976937) (lf 138548935098396)) (node (lf 11208532131) (lf 12101532535097922191368) (lf 7986864223) (lf 126459138850916))) (node (node (lf 22541666230281) (lf 32438613270563) (lf 105180088500219139439820828) (lf 3359031)) (node (lf 29139004465157) (lf 12148170899) (lf 860263) (lf 3441009)) (node (lf 10478164982626875818004) (lf 35738356211743) (lf 1007667) (lf 116559775957036)) (node (lf 55528894308389) (lf 7315628109) (lf 3252619) (lf 55528894308389))) (node (node (lf 86321394720901) (lf 7449485359) (lf 53332690018385) (lf 3522881)) (node (lf 99516339626117) (lf 11437260579116744491030) (lf 16040960235) (lf 3506557)) (node (lf 1318945) (lf 864796144299262110) (lf 17181769944) (lf 105565330604086)) (node (lf 99517145063557) (lf 6107603027) (lf 3211535) (lf 99517145063557))) (node (node (lf 3288473609) (lf 3288719401) (lf 6913024035) (lf 3424597)) (node (lf 48930482233367) (lf 11585104751532957909034) (lf 7315497005) (lf 1245208)) (node (lf 123705863954589) (lf 6778626117) (lf 16980598971) (lf 123158187999296)) (node (lf 10846928735012546469922) (lf 972894631594852500) (lf 3244315) (lf 10846928735012546469922)))) (node (node (node (lf 78582687194285503361908741) (lf 10920940892388331913224) (lf 53332555816989) (lf 3309867)) (node (lf 1220629) (lf 3691421747) (lf 1892455) (lf 3506533)) (node (lf 32437673631771) (lf 16980123821) (lf 7315529777) (lf 102265856147496)) (node (lf 8338730055520019054755) (lf 876635) (lf 1720442135784570974) (lf 8338730055520019054755))) (node (node (lf 9740061028098951421956) (lf 10994736881380318601250) (lf 139103322218701) (lf 3522871)) (node (lf 83417800140907063963435012) (lf 12550824099) (lf 7047258153) (lf 3539313)) (node (lf 4228128799) (lf 34638576148511) (lf 13651140118577370775602) (lf 126455380754476)) (node (lf 55528894275589) (lf 13758931085) (lf 3326211) (lf 55528894275589))) (node (node (lf 385041) (lf 7449600047) (lf 12986944728738600452128) (lf 3227975)) (node (lf 1237015) (lf 11437512784544503480342) (lf 1941613) (lf 3408255)) (node (lf 18143888220177) (lf 175926223028272) (lf 17181769944) (lf 125356540198966)) (node (lf 125906229502117) (lf 119860996235410) (lf 3457297) (lf 125906229502117))) (node (node (lf 5436219409) (lf 3288703017) (lf 15772475619) (lf 3359067)) (node (lf 10330573011789929414664) (lf 16845889723) (lf 139104127639781) (lf 138548666662936)) (node (lf 106113677893785) (lf 55531042021381) (lf 1711436586065690716) (lf 1736788)) (node (lf 127004935774371) (lf 53332287332377) (lf 3522845) (lf 127004935774371))))) (node (node (node (node (lf 1335429) (lf 819750800968704162) (lf 15101272217) (lf 3309861)) (node (lf 14026940553) (lf 4362477609) (lf 13134568226422340206628) (lf 3318163)) (node (lf 119307280507029) (lf 16980123835) (lf 909419) (lf 102265050841116)) (node (lf 123705863905425) (lf 125358554316997) (lf 208915598770268) (lf 1835104))) (node (node (lf 11074183301) (lf 128104447385737) (lf 53332555767837) (lf 3178801)) (node (lf 46732801122323) (lf 3691405347) (lf 127558852821158) (lf 3457383)) (node (lf 10404369013426501148690) (lf 16979959965) (lf 1657384043480219696) (lf 125355600674856)) (node (lf 29140078338083) (lf 15705260236) (lf 17249050849) (lf 29140078338083))) (node (node (lf 83572548509828) (lf 11068532859376786292772) (lf 6510338139) (lf 3277119)) (node (lf 117110136283283) (lf 1387137825643986964) (lf 15638257833) (lf 3187075)) (node (lf 6375596055) (lf 4228309023) (lf 1859763) (lf 116560312827956)) (node (lf 125905424130211) (lf 6510223437) (lf 3514795) (lf 125905424130211))) (node (node (lf 1433759) (lf 12819226791) (lf 9445746397716005191840) (lf 3195211)) (node (lf 100615582834835) (lf 104465887019174) (lf 59930565189677) (lf 92369177608216)) (node (lf 35736342700049) (lf 17248559295) (lf 8389615675) (lf 1523770)) (node (lf 1368103) (lf 12544200349672429731860) (lf 3277079) (lf 1368103)))) (node (node (node (lf 872488965) (lf 26940786663461) (lf 6376087635) (lf 3309863)) (node (lf 3422724115) (lf 97318524526761) (lf 128108474425541) (lf 3440993)) (node (lf 119307280490633) (lf 12550774941) (lf 7449960551) (lf 123155772080156)) (node (lf 2885984291) (lf 5436399685) (lf 17249050845) (lf 125359358771296))) (node (node (lf 1122313) (lf 1044931881915957384) (lf 68725718556749) (lf 3473717)) (node (lf 29138736029701) (lf 12282405043) (lf 7047274597) (lf 3285391)) (node (lf 981886983952621714) (lf 35738356244535) (lf 974899) (lf 100067101294636)) (node (lf 24741763391493) (lf 5436448781) (lf 3162371) (lf 24741763391493))) (node (node (lf 24740957888517) (lf 3288719403) (lf 1843297) (lf 3440961)) (node (lf 99516071190661) (lf 99517749035156) (lf 7315742763) (lf 3416479)) (node (lf 10671579287) (lf 106115691372703) (lf 974903) (lf 126455917625396)) (node (lf 99517413531813) (lf 663569) (lf 3178765) (lf 99517413531813))) (node (node (lf 3288473613) (lf 35737416622125) (lf 7181475939) (lf 3490125)) (node (lf 100066162565266) (lf 855784546461073558) (lf 7315693613) (lf 102264782405656)) (node (lf 87045020344130017658339344) (lf 1153027620231053472) (lf 8255266875) (lf 138550948364346)) (node (lf 56628540153895) (lf 119311307530437) (lf 3490073) (lf 56628540153895)))) (node (node (node (lf 2483200005) (lf 89464347790445215167578120) (lf 1810525) (lf 3522857)) (node (lf 10403111059) (lf 106114751733905) (lf 1044961022799544484) (lf 3391845)) (node (lf 972865490711134344) (lf 12953493661) (lf 7449976913) (lf 94569274638376)) (node (lf 12013838499) (lf 12101532535098593296392) (lf 7986864191) (lf 138553766936676))) (node (node (lf 1677860873) (lf 58827831877675) (lf 139103053766813) (lf 3408183)) (node (lf 46731190509573) (lf 12550856883) (lf 7047274537) (lf 3457393)) (node (lf 10478164982626875768844) (lf 4362592311) (lf 811091) (lf 1409068)) (node (lf 55528088969221) (lf 100344827939109294114897932) (lf 3260675) (lf 55528088969221))) (node (node (lf 95118293049477) (lf 7449468971) (lf 53332689952801) (lf 3547567)) (node (lf 117110136283269) (lf 11437512784544503578662) (lf 16040943843) (lf 3539325)) (node (lf 35736342749213) (lf 1581121) (lf 2097384) (lf 116560447045686)) (node (lf 125906229469349) (lf 5704933395) (lf 3244303) (lf 125906229469349))) (node (node (lf 5435957257) (lf 4362477615) (lf 15504023779) (lf 3473749)) (node (lf 18143619751945) (lf 11585104751532957909018) (lf 68726792429645) (lf 123155503644696)) (node (lf 106113677910169) (lf 6778691653) (lf 16846250171) (lf 125357211287616)) (node (lf 10847144907794660253730) (lf 990910679573102740) (lf 3277083) (lf 10847144907794660253730)))) (node (node (node (lf 9463472261) (lf 92919941079177) (lf 68725718605909) (lf 3391789)) (node (lf 29138736029715) (lf 3959857203) (lf 108203214782563847118798918) (lf 3539301)) (node (lf 32437539397651) (lf 16980123805) (lf 1657385143260479568) (lf 105564391079976)) (node (lf 1351717) (lf 181426532859980) (lf 1720442135784570942) (lf 1351717))) (node (node (lf 84122371432581) (lf 1053937981860438178) (lf 139103322218653) (lf 3359035)) (node (lf 86321931657363) (lf 1482805) (lf 7047258153) (lf 3359091)) (node (lf 6375612447) (lf 4228341815) (lf 2056419) (lf 138550008840236)) (node (lf 88253503491431971867082756) (lf 8707854109071898083468) (lf 3350935) (lf 88253503491431971867082756))) (node (node (lf 385055) (lf 11879702695) (lf 12986944728738332016672) (lf 3342663)) (node (lf 30238247673875) (lf 105015642841255) (lf 7315742821) (lf 3441023)) (node (lf 35736342732825) (lf 175926223028256) (lf 2056315) (lf 126456051843126)) (node (lf 125905692565637) (lf 1744981) (lf 3490065) (lf 125905692565637))) (node (node (lf 82209907429036952849055752) (lf 35737416605713) (lf 15504007331) (lf 3277149)) (node (lf 10330573015638421454856) (lf 9224227823600260169882) (lf 139104127590605) (lf 92369446043676)) (node (lf 123705863938201) (lf 11953940565911115702276) (lf 208915598884972) (lf 123159530176596)) (node (lf 100617059377319) (lf 5973385241) (lf 3178785) (lf 100617059377319))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x182495c505095517fe2e986c70bfd18b605c862c925315842c046478c8e01822ecc6af0bb1249e0da873a924b0a7445543e18a6e0f84244492385d20b9c074885e92430374176434f869e0d34034491f837606b4393482f852e20ba48ec53307c9220e1e585268c5b0b1431688830b01246e2b085a08b5f1b1c2d780028cb31b0c32c45cd8d86173248cc6a10d95245e16289158fc20f9a336c42d0b010e7e336839e92270ff4059891091b706d425e821c914303fc4588364896711b425988a111b6121a488c1010c560b12487c3cd072d20de17582e904ce20da172c2e5043e0b3a486c2cf0a920fd2485c68f08c1242629a85390b0a241e34d8486920b10941f349038a660f9a480c29d058523fe07080df0f6923661bb88d891fb14ec1f34833913a1856419861491f721e41f348f98afe1ffc293428d83f618d20c0c28d0302018247bc69b090921160b084608d37211434d48f588022392463c4030b56156241dc401118d17be41d85ee8be313ac2bf45eb8d8a17aa2e4c5c90be117562ea806091e718ac080449f88da127a478c64f0c7222aa2e2c5c50c2923be10082e68f77150c00480930f760bac13382e891db1edc10e46138d8a184a475c21d06c61ede3db861291d30f2c0b5839906c6239e3db866291cb0f2c23046698cd20e7a471c15f06bd23860b582870076087446fc10111bb185435c85ec91b71a5c30848d988da121246bc3770976122a46ac4bd005e0872469c3fd02d603ea097c097025d234605c88cf884e232a466c4890a6e0fa2465c3fb06ee0fb2464c32d05cd231e0b088be918b0dc41f648c3850e2142460c3ff117f00ec08048bd880e156245dc4c5092922e605983e88213042411448b789fe125233fc1fb05cd06be0d7821c8cd719fc2dcc39f0b7219aa097c14f025d22d634985ee91670d6c458c7b70bd51706316862f0b821714368869b0b0a14c42434897853e1f5a448c477098a22420c3c89703b2061a457c2af05d5061e1168495092e0eec012838882f305e40c348ad89820f2c1cb48ab8aa207bc16b48a9850213cc45448698ace0cfc2a788690afd22a62b3832f0afe229e3e3835c914b0d9c17d83289147121c298857e914312cc0f78214903f14d4297881e8f7f0a743df412d8a960bfc1ec814f0259227e0b5880d0afd227605982ca9137061414b836e8c8f17643578646913313240ec822c912f07641c28496912b03a40344893866e0d72448c1c709291b6636c86db0c51223e26c854a911b0a7c161488b8d9216c2444c3d10a4d221e2b0857e910b0a7c16486790afd220e36286d09103153c19b8509096e1e8243fc39500ee0e4a2d2c0b307fe0b1429d83e88b47169429485a290fb15b417a487b8a5e14d42d047b18a6214d424487b1058521e636886758d8a19d243bc54f067e0b6243ac5350b0121ce1ea841f07d521c6284851e90df11ec24a46678cce0e7a436c1d7059d21ae0ff835105c921a62d088678fea1b2a432c42508c1218e2d4855690c30d2c174485f83fe01a242ec7e107d1216e3f082c890b320941b248578a12128242ac4770925214e28084948bf71b3c2fd485186ca213e41282ca909b0eec1dc85909097158427c857e909310cc423c5670b0120c612488310afd211635c86d2908707ec15c82ea90831a6c2e2862f059120fe34d86b90ced20f60ff834d05d920ee34986d49073098441bc14d00d120d614881ff045d20ce2e2862e8bfb17242fe48318da6188e35c8622905f0a44034482d8a4e122c415c6b30d2f1b3c34b482987b20fca413c5e30be71b242f9461f8d9e187a401c4610ce7200c33947cb8f961a5a412c6270c99208e2f186198d92186234cc6c50d31208618c87488c1b1abc306481f8ff60d7240ec4c30aa9206e2ce88198fea1a2a40bc061073e175436486668c6b0b9c175815301d9172e2e58634902b0dc41fa48138a8a0fbc24b45cb8b96192c1af481188760fca407c4c30aad20363e383648f7f0cdc3df835c9017194c348c6930d2120262a9849107e9201e202855a900b116c366c6cd10071b3c3464801866e0d7a3ffc7c50d651ff63fa86b08ff71f8c2cf47f986c61f8e3f186d88d4b1b14352463d8b9218f23fbc42702ca116a3fac6db0db11fce35286c50dbd1fc615782e88fdf142429047ed82be0d923f5c6df0c731b1431c47e9855e080417384a7095211f413585128fcf0f642a547e582d60d8a3f1c6db0c9518ce2e486328c5718ac36785e88fc3171c31847df81860f6c1f947dd886616020c3c18700d11afe35f853c8fb7067c24a45db8cbe16fe03085bf0bb51f66216845a8faf06b416147d583760b0a3e9c1b505851f4614f8585058a19e63d286d08b8f171c33c47cf853e0b123e4c16b0f911f363e3835e8f971b3c32647c986be16043e3c64d0f8b1b3c36647c3880a1562350c6db0d411f062a8827903de0d6c3dfc2d70c961ef636d86348f77002c104809305d51ee6002800903c91ede362864e8f6b000c03085b10d9217522dac0030b6716d42d947b3890e1ec631787af8d721a6a3d6c29d058919562e486548f571b3c33947a980060e7c2d986c30cd11e9e21c85908f4b170431647a38ace15fa313c6cf0c5506062e986c70c4d05d60c0817500d11e860f784a10a720b5a3cfc1f30a1612823cec3c7085611823cdc28106b9) (ReplayFast.packedGroup 6 0x17dc01885d902d2244a356c3fd02c2250a160c54f03da143416b80a98fd6167a02ec0a900ba1e1437e876f01660cbc3e087ce80bb0a7402e87650dde0b0439888e104f2189c326889285830a7419388e10e0e189c0af864d1001017614e832f00ba252445688e10e6a25340d6864b05821ef431f87f5015602bc35649498dd223a64a688238c9a189c3eb405d853a09044118327115a238438580ab058206cc02e48e181660b12456c32f0f81208e197829d0de60c9c37280b9058a1f06313864d0d930a1c1ae40a981521e32356c87701be1ab2361c1b10d6f13bc46b46ad8ef6016c4a4461d80760a1c26088e885e7113c2d640a981520c9c17944d18076084a233c3c7102d017619782a50e16238c2a7856d0c961ef431f87f510ee252416b887d0b3e037c02e81e909a2104e001861d04750bce41180a985e602a44ae895b08260c943964413801a0cbc4a6864b0fea18fc3de813110ee037c070877a815302a438387650dde057c3e086b681530bcc00684670dea02a43808735115a238420940a98d5a0cbc15285a7129e192c3de87f50c7e21f443b823501be0384054877a88cf0bcc00686f508ce1c0439a815f11c21ade05684130d85119e197894d0c961fd431f87bd054a153c2b6887d10ee168411a80df01c211143bd84670d5b1f043be446788ce02a60af832f129a192c31f87bd0d5a193c2f58653129602a41fe86c8815309e438586b70151252e3bf894b0e1d0bce4ac82f292bb0c943a1495b864a1baa4acc3250e91255e092882701c5254e327865302d6254a4aac3630c9e194c4a9c5eb12a3180c34883fd007613041e588c107320f8c230494f929a1ce40b5828706c5253613c835c85e70b44179494b87fe1b224a4c33f0a9e0a9443b86db05ad22b619782a502be238c325864f0f7a17ac4a14823915a09044a486ef0dca0a94197854f0ada0a1c449864b0f7a18fc3fa887705ae0bdc17a859f03da07a408f811d09a208ec41180e2929325243b783230e8525264a4870306461c524a3c0ad02be251a4a4c0ad02be0cbc4a3c8e3128b193c2f588c0928702b408080fb006200d436d86a6915b1d1c19187848d8f00ec20088ac85e71c8c179877d0d8e1cfc39686e90e5e238418c873291c31c041fc86c88d8f0bcc3be88e10e821d8437687050d8e0c643aa46c7815a0fe413c815f0d8d238617986f50efa1f0447046db83da1b6a485c7630ede0c643a148e18f1a22fe41087728f830fe4364870c8ef70a942a7856d10fa0bdc2d082350d83104449942f38efa0bcc3bd87c107fe1b02442c5a90b4e1dd23e0c71f0d721caa3bdc6fd0d721bc238ec2330f691b6e0f488fe8d831b0438486b90e291b0605686db0ef615642d586c10f251b6e2ac86cf815a16a42d387750d83109c0b0883b079617ac48545db84fa149a234c5270c261ad2218c5db07190bce3be82f30e5e1c6c376870507fe09e40af83650c9e17ac05688be85e70bcc20983ff0dcd104e20983ff0dd1104e13c83ff0dfa1bbc152832f06ba192c32887bd0bae22ac37d846907f61bda179c2f30e021c1c37286ff04f20a94197803b06ba192c32787bd0c2622ac38984c1043a067c0d88711098611dc1ddc497092a0eec1c442f38d821c5c38e86e7054a0cbc47180ad02be192c326864f0c7e1eac2f580fb020200cc01b82f3046a21f2179c0df015a0a942de88ff04660bcc17a84130a6615bc1f38431073d1b0636486c10df91b26056815f0d871b0c197873104f21b1e01d83650d8b22c408046c386be193c2f588be8d831ba43778279054a0cbc1ae864b0ca2194c3de85d70d2222ac37d84690dee109c0b288e488d3169c2348555103a0f0425686f909de149a35cc5a90ab11ade152832f11c6057c13c864f0f82184c3c1803b08021dfc2d38555103a12b43c086af83620872353c54f05ad02a601d810101fe1a9c05488fe8d5b0a940f6823305ae14a417a46a780960f3c2e14693829e025c077468784ee138440b4685853a181416286270c6d19f623c854a8cdf0a8415185b48ccf13ac39346658dfe06d43884605853a0b622d7c29d05ad07062d785b50c0a19a427b81c08cc7100447046498ace22122dec6490b7917e632485f880071a1c001465d8d0e1a122dbc6af0b6d182e361860a8bcb1b0c2f246578d861972320c6c90ccd16c636485b08bc31b242f040618d8e018230bc6570c2d189632b86248c071b14331453d8d9e14f22efc6cf0c810ede34983b68b871a4c2e145dd8d26199203fc6b900fd007635c801c8baf1ae435b45d38d721a9a269c6db09a5105636d841483271b6c0c9453d8d8214f2269c6ad09a5105633e8414876f19bc1db41938c06064a03fc5dd00fd170e2ef807e80c3174c03045bb8bae018200ec5c30039000e2dd80028b6f16dc00145bd8b7a000a470c4c111c11efe2a787be92830adc174479f8aa21e7a435c2b710d521de1528876927f142423684a0927b179c2ecc5d900c1222e001888b0bc518b6219862c8c8f0a8c15081b30b690d2632383488b6316c4001493b808208a249cc51f0a4e141c1448816926f0bdc322c6570c8918fe36d863e9073022441c49358a72121a35fc6db0d7d24ce09285b3800616cc2fa48fd91fa0b12498c5810cf20b2a497c1d1045123ee47d8580925b1b9c0da86f88337066c2a545ff8bfe)) (q (ReplayFast.packedGroup 6 0x86a19ec33d05b126660b5835e932f0ccc3644995878211924c9c5710ae60e9a13dc27b0439264606e82e8868f09f41438732868b0d1c1a285d4931f19bc33441a5834a121a4c6c1b3131716d44be498983ce067c10a498782ca0d7a1d5c41908b50ea61d583a907d9108e19183250e010f1e1e3842308b1261619681ec86630564198835e9117222c0724983827a04fc2d048db8ada112446d4981834a11c41f086be92f715b41a0850d0b3d007600e87228c1b1414252432f8ada153c19782a506be192c3de863f0fea21dc16b887d05ee254c2d0859f01be038412d8191082204940fb860d0bed25de276866892e30ccc2d049538666253a00ec01d0f1925461ae864f0bd6184c01d83ff098225ca4a3c29f11c1249e30581f8924314242a6859c9227137c237848691b70d0c2d047fd8666251a24dc509129e0b4e3fe852080bb057c4b8401d803a01743b286f30eae0b4c3a3829f09361dc43a3831d0e6a06b413e88c10585126e3b2849b0de5231641282c2910b0ccc4a6458d8666238a24dc747050e126c39a81ad0b19126e193870b0156057c24d44d1850e17ca169c7650de60b4c19187350ab20fe42ab84ad06320c9413e87710e16057c4bb836485a716a42d387710efe05ac199828706c6193c2f5861300761304200897280bb007402e82d288af122434f869d0c66171c163853b1171017637a84d10166221422b86cf059618c431785c70f5e231413e805c918b1bd405984d1110a115c367891288af115c442855709862314136827d0e661cc439e829f11c20dbc314832d0fea253a462c557098612b405988c5035a1cc4397873d053e00ec1ff88e10c5218c431787f5116a171407e821b01ba079c46d82ec922717cc30886270595242e46088e091b70cb44a742ef83ce037417748c5913a230631785c50be5221618e877280bb1cec1ff805c8c57227431588c08fb702cc3bcc7cf0c4e19343b6c33306bd1b3e0d6892689a31344256828701661b3c01d876d064e1c1c0af895289a30a1c05984d10ef2057c367876b0e0e06d41938731113a13bc31787af11ad1de624d876b036a2142268c28708ae02cc268815f0d9e1c1c01d84c1064e1db639881ad113a185410e46cf850e02cc4854591835a17ca268c49b130214042c888510a7e1f6a24dc8590f9d115e2d4849b0eaa1d8c2d4845704fa13443994457853e15b444283fd0b5202cc22b86cf095a130c3bc803b0796142429286b10d7a1fd430b85c903da086c07e832d03ce248222bc29f0b5202cc22b86cf8eee06d4163862f0b8a00ec46d4457853e221405984570076244a268c88507fa16a419386cf0e11115e14f856d110a16a4162862f08ae1de426083cb09a1115e31785d70c521fd425b85090a9a149422b859c8937169c05982871216126c3b446638c961fd42d1449b82d60a1c059849b0eda198c3b5476d895a130c3b6850912a1126e059828702d626041fe897b0ed61404193885106ca1c1c0cf864d084e126c3d588c493031cc44bfc1ad10a125f619c833b0b7525ee0598663836a198a46fc8df11b5242e48587ce91ff19dc3d7848885a70b4c00e874911fe25e618c877291ff1bd414388ff0ea61d0c2ac855707f212b44bb8287064a0d940af870692db05ac1b248ff8dea25b43a482870ab2155c1fc84ad11fe25de32785eb0c2600ec4b949758362121a4b9c2af043a086c0cf81e7059e0bac04e80dd01f9024e17382eb02a6024c0764971815a23024b7c16b02be1c3a4b6c74112d70a1c192870502be02b44a9c94506c90b4e37a82d30b52169c4a949518796149435e86b50d7617244a849538ec61da40b5828712a60d92169c2d312cd25a641585208d5b1ab429249678b521dca4b2c3fd015a109c1f3496386661fe44a742d385a61bd24b0c2670411255623b84c309290b4e1698333050e169c1ae864b12a61fd43c8894f8ada07b2169c2870b4e0b4c4a789550e961e3c0d8895f86461ce24aec42707d9253e143858d8076130410e85c50ca223fa169c47709860b4c0cf858d09290b4e26182870b4e00ec260821d0b8a184c32886b505a60f2c3a583330646253a4aac16b066625524adc4a3094e09a42894943850e250a416c27d09de0f2c416494b86ee12224a4c41908460e7a4a1c88d1217189c32688ff86660d72456c4dd0a0a1482400c56d06661dee1ae87e303d91dbe23b84c310a50f0e1e683c30d011ab635d869108c11a0e2eb83cb0a490b4e23b82d289a311dc2eb82d38a4a141425141ed8a9a14242cf401d803a1e320aec6030d69017625f83771199013e05687148097180c36f401d80ba012c3b187650dde0c744858731053a02cc0d682c70c6218bc45a85c5003a0c74398827d02ba0ffc027415d85a61342027c03b01f9007618e8731035a0a7405982c70c5e18c445a86290f7a0c74398854f05b20b5c0f681e90076230418f870702ba23fc027801c8d03111c22488168c4700d40b481008be700ec260821c8097017437a88bf067e012c3b9401d86f20072025c77d0ada153c152831d11c218a43fa85a10f7a16bc0f4887701c2037c2cf862f0c46171431888b50c7e0b04283831f10fa0bdc20886ad08961a0434185f30c321764092823b04f600d402581ad043a145412446ad8ada153c2d082a505ee104443b80e101be1ab438081250ef6) (ReplayFast.packedGroup 6 0x2a5614c823095270c943824a918ee20a0439a47778eee0a0439d4a8f89d628e45454a8d8ee216a43c24a8b89d62a221a2c54f068a175422485a0951311b4257848693df27bc22d4a7f89d6158453f4a878a9a24fa062c0c5136d2a163b98a8385021cda540c4f30e5d29fe2be8a7d8a9a142436586a1049d24662848919049f11b425784a080df16d419982f506c2093c03785ba94f7119c28d84d2831f05b41ac82f5031e093c3da414f82d629d2076c14f01d900ce05780330201115636985d70d961fd4257850910e211542ce445787fe12fc22b408584560214116426b8402131c13582e70a8e129a23ec0b901561bca135c4c714f20804135847d094d29e61008a24911f10b4402409985760b9c13582eb013211f444785128ce719cc22c4a77898e156a53ac03b08020402539c72f035a1c6a1f4c3e90a6e1212538c3cb08b10a5e14b8291069e01a4537c0e905d915962108564883b1074223845894db03a408b414b8232052c08a4a6b8c1616ea534c1ab037a19bc2d880a381460b12533c1ab0b69158e0da848a89d3158c274857e94cb1a444724a63895e0b4a530c4eb110d297e21283fd1229297636588868d0f0a2c27886868e0f1c1c3b1481187b6204240cc5a11032116a52dc41f102d2966293815d82ba0e6252bc64f06b90b4e0f6850905a5083e14e86550c6618f4107835c8153153c25384a303ce141405485ae94ab03341fb4a5390ce07b2528c5870a6e23da527c4c90ab529360be80cd022515962b28580949716042bf83b5083619a2107c2d7041e0b0a524c4dd12a91ec625f81b506ee1ec40db47ff8ac215f43ff8870948f158427582870afe1f1c4494a458986156a478c33711e21424143881e948702ac0af88f391e60b2a520c2cb058602bc3374a3f8baa16ec2d88a3d8cde027c1624a3b8d2e24d649a82c2922b02cc48a86d70da218cc33a88fc922b02cc43a858111c214cc48a445786ee115a4d4c4bd135128e634c86d1110d28de0da848b0f6226ca51ac4bd036a0852519c3ef139a152a518c3390676205a516c4e1145928be13b8687102e28b62b1857e9457143428388168c8f0b2c32382c4900b20142c04a298fea246a23ec47d0a2522c61af88b101fd008601080270459289e1e584b510e1289626384a889cb13944434a238a1226024f7c9ef0d19236625788d894430dcc1c9483390661342366c6cd0b0d287e0f684eb143b219c44349199232221a50dc57d0d9a116224fc4af0a9a142424f493f895e24fa50cc0d303ba0ad250bc97d0436266c4934a15885a24a2509c887066e1f32508c509138d27e64fc8998901706b410e445f9016117a2e7c95507130e24249406180c2173c0284a0f8796117a339c67307c9282e2b48a0a92ef137c4bb49ed93da1a52506c50903da168c2b48680941715ac40b4a09819a0462503c68108620dd41c9458f8b1e0fca502c0d107ea009408a4a038ad61672233c3d108cd18ae059862a907702ac41d438980560e22500c4c70aad27fe405836293fb0f2c260852493f7059405c836513f3209416249f78ca627d634883cb13e127ce27785208fa70a743e949f187f611824f7c7ab07cd27b632a836493d71a6435a88708d0b02cc34249e98d3e185c2f944578166115a478c287066e23c444942b3880205ac143803b0796130408085ed0bd6175c327868f0a4a0d8c2cd845e851b0acc14649e7845608b4042804693cb13242ab49e383aa27860e2800a8c3b163c2ac45838802187215ac2cf121a0ad4159858293bf11dc25348ed91da0d922c1c3850015148e2c187ff0a450cd619a89dd82b60d7a3f0c7e10589276e1b0852713b3175c32849d7850213cc1b087c70afd1b16057885106ca004436249d5853a0cdc16c49d38fc6254a4d3c6270f56169202ec05d0bd6193c3f64861856e218242ec1b3134d115e0da84570a7214dc42e82c693a3079c4644457836a115a4e7c0290715139e1a782e705d2081444a446f89ce11ba4e6c2b913970aec00544b3836209f427784b293930a9c15485b0901b20342c34707862e1c1a4e3c887138b1ffc29049a989d606d444e862f0c4e1e942eb864d0da226a24e1c5eb0d1d26f64e184f913671ebc369857e930315fc465c7ff0a3d19e627581b507c315fc33c82c284270abc07f810101ba027417589b703ce067c10941b787f610942c086d10d3219d43658377097e232c4de89b307ca13dc272853b0a5a0f5c1f0839f130206dc2de49c389f225d24e0c4a7094626fe1348206937b0ddc25f89bb890a14dc1f244cf85ea0bdc26781250bf20e7a4d9c3d5083e26cc2c049b989e609f447c481b903611624dbc2af059d1fb614387ec8f9310943e447eb854a0cfc45587eb129d26d6406858093671b4433a83e493530a1c4d4852093630f5c1f449ad8cd626b2237c46f12e926be09d814708b50ab615683d70a790cf615280e1067926b6139881702b20cec1af427384e60ce41ae49ab8c3217524d4c66b0afe161c1b2835d0ac61594217815904ba205a1bec6970f560df40db88cc934f17540d185b0934b0a9445549a3867e167a335c285086b059c1b240d58cd610d2062c70f018a035400541af885e13c42be41a588e20692018c031035d268616b86db05b1267e0b385ba933b00c40db821c933708740c6821a9313262425242ef85de))) (q (q (ReplayFast.packedGroup 6 0x175c32789fd0b2e1b222e7cb2d09860e161c285ce965b15343c54385948a10141c24b2b8a5e194431786c90ffe0b14161897d104f029c2ff41418282209a594c5470402129a593c381074d2c762958b1c964b228c1614b238b92037407f44578f2e115c3c24b21850225b2493c1ad1065247e49385d088bf05ac22f835e8d9f247c36787168cdb14a433647b38f660b0a32fc65f07192c7e2968529084a21e258ec1b509d6121a4e7c0b311a521361f883f3109a273a2cac595162d2c6e3d784848b2b15342ca878a8133080426380988b2b165426380f1040202622cac5950e452166140885911c1285e53b878a8b2b165450b8b0996121e2258cc773118f231c3c34a178076165450b820d158a1e343c481b50c2a09f4587c31d0e6d16562ca8773161e15340788b17118e1e2c1c2c4c3070a291258bc54f0eb12c3e2a68b0f0f152c560d6873c9493221c0cf8a489627115c3cb4a178b2a1dca4f6c19f12a926b63be84570f11253e295894e92eb12f4243494f89de12f44ba48278122049441380e48b2b15343c58595098627b22cac9ad129e16524f6ca170f4a27b250bc4c10076153c2a6864f04e619ac4f6862f0b8a0a1c50b86c896232b4c10d45958b2a1e1a4d6cb13162226b43c04b11961615343c189ad962214a429788e10f4a193c3688929145a06bc4d64b1396122c424d6c41f13592c463c6854d0f16165458885950f0e169c143881d0aaa1e2425681b500761852588c78708062c3e3be8457161b1e24585c4c30b9d28d61438a3513a21b2230ac52f0c2a08722cac4010b2927b629782c3036a1e222ccc3f914891656143816b13da13041e585990b2a2762532ca650ca5231629788c506c92c26294852f0cf12c1e15b82ea960b131c403482b91b220ac28f49d993b20d8a581c5a70ab12b46305897c886b0a2c21a47ff82da0a2c1b2465f8b7a197a303c3cb096a10943ff41bf895e2b42001c0030c0e06fa580c4f315ff0a045084aef85022bba57ec18d0f692bee279857e816b02d41654af98bfe19bc05382c495ef13c42b549ed82d60a1c4f68a0e95eb17fc334480981a6101440382b5101207340f08af387b6002a578c28710012aee25e8aba95df13cc4e3487986ee13ac1f288790af92bb604f85fe9047207c411835c95c713d45714aeb8ac21ac435987f50f8a1674205858093b327642924ae9835a0b2a43ac2a510e92b9e34b88d895cb00bc52783f9132203fa353c29d066e1a9a571c279035a091a541c89305b71f1c44342a98552037c16d49698a121d24541873709de2a242578968810b071c26480848fdf2a2434c86b5095e13bc14087ee95c3054c555806895bf235c25d86990d6a2b6a56ec35d0f8e212a16ec8250f590b5616e852f05a9237601d83ff0436237407e48a38c5e1e943d786d111451fee2b087fb0d912b6e1e5851e95b31b4429c8699090d2b5e1bb8a0688cb101c2324ad5814e16c2569c92712f92b462848a96959f161c36b863305860a74484875c959b0a1c38c4acb8996156a564c2870e492b1e37585f30e312b1626084bb0e4d2b0e56184bd096e1e52561c727095e1ca2560c4eb09152afe055815f10a12af61ae88250fa5243e01c890e90eb0cfc35346098c4e1f1443a82c4816b02d4337437d81620df22b5c28904ea1a0222cc56b088e167428b845883f318240fc4abb879626e255cc3770f412ade27c81b110611576203855c8b0b13e41bb8584956b185c10e4ab38bb22ac62f380e4955f0cdc3ae4a29933228a43254aad8b5a156227bc56109ca221c2c084f70836205a452c8bd059a033c06580c1055e2294184800b040611fc132c15305ce06741328354914b002c101847f05ce22940ce45ff8366068c2da41718bfe05c253dc3370ec128de43d88aa8d5f12fc35749d58a9e2752306c1e70c1928be2a284929277011408844558a9a11523d0c1b10f4120b61458a2e8f43130441645518aa21e82146c00905191eee00287ba84130a5449d41998332082230ac6150585097e22983e48417010c44c823104be082a519c0cf03aa0b3a0a5c14b01dd205604e88148b97172c2d7451d8a3a29ea503c4eb146d277e10084c486970d2c15b82e69277074449d44c5898a277a4f5c4bb079610042b084eb0afa286c36886d30daa112430185d70d22147c23085070a1a05a45034835863a1cd2023c83503fe0a440238023045512a627789eb1511026625384a90a8e026431a45cf88ee128c4ad83a309aa173a1c2c4770812128c4ad84d909aa124c1c28a32808f0194023883495570adc0ff835105cd2aa615b8766951306ec2778a88929f100c2ad486790ce253a4a5c4b108da252a1e6c3cd02da1182553c4e514952a961ba837b0f51054e175815305cd233e3d588ce95331a6436889db86162a624ddc16b0796276a420c4ef0376210454446cd88020f2c36645858b0a1b4433a869913752a8e386831b86361cda550c3db13c615241674a99953215fa1dcc7c5082e161a1c5c3f507e60ee41c546cd82c210b43668460810b08ac0428298953f067c1674a9d89d626cc5454041852a01040e882308cff0ae433f40ed89e6221a04bc09701d92a6e2a6850909d612bc5318521065a1ac417386a103ce093a288c54d067214442cf49ef82ca109c4f74a638ac213ac5314a998ace1d9a54bc4eb138d) (ReplayFast.packedGroup 6 0xf2c28486ac80ab1c340b2825e807b230c3c5806f036e043407480e707f22d6408580850cfe002c01e82e1045a01060e88150807b003410680f105ce248c0f3806b008201540a88231005a09b4094837112fa12d41e585090b9a149401e815c82a307644a0412984da12d41e585090a4a1ac435087f5094214c40f6408585c608bc1308069052a250404288990015042e25684c90f1225041e58509105613ac193878c80df01bc3b94089822226ac59a817312e2217a037c1b7118601bc3c5810b0e920aec174832d0e1a05940448111106e20e4035812881130aec174832d05d607fc0028405005e011410f822500d20d4c0a88767013615b414f854507a60eec0444129825208c412fc4c90f120fe45ac870d026f109c56b4129833e0fe45ac870d04ce02e4213812907da0f9c1b9853b0a660b2436c87d8825319c433d86750fea18cc2fe868f059204dc2308535075e1f62085c2bb05d20cb417581ff000a10144d587f700d204441a98129005e087c112809b0a8a0f4c1dd878b0ece042c14f8748821715b4044c3f916b21e2423684b106ee14f435f86610dba19c41cc825f0b4101be0db88431186002c021878b021606dc421811105fa053417682e903fe151c14d800b02aa00344b4808907f210143c4846d0ece15b45ac874904c61c3422480b9084e23fc46881ab0ce219ec31f86bf0caa17f41eb806f026d02264f284c9046202242d68853053105360a68b2b06a90bf60db81110216210c46182b705d220dc41c8083001610144b4802d046213241c383a107460f7424082fd0a9525a60cf81d911ff2d643a4870d0f1212c41bb88d108da23fa085c8c30f1606dc421810b10d7010c005410b836e210c43589ab0222042c0b9885f06aa25c416f8261099208a400581d1128325a43c4486b935621ac4a0835300d11fde4d589d084c71fdc3b382630d151fde3be87f70e1927460b98068935701140bd811084c71fd4131485f90be0bb24b8c2b705be0d54130822e8fb3167c288850f0d01164e29885930941099e2138165103214cc4f742638ada25c20dbc7730f0e1c8c13188c316b22c1c15783f90f1a1e2c2b08425097224a40db86cb0daa1e2435087f50d221444133870d02ca1f6423083c308e6143c4d589d10941099e15780cb021626dc0f081cd0016039c3f888af04ce2d42583c30d0ece0ccc2b6832507f21e2c3868165084e2064191873704f20d8432586530fea1a44288859f08c2143c1e142638ee6098c3c349dd88662cf2131c7491186098c4ee4961856e2c1c4b082e893bb2d6439183f9079b1e343c58561084a24a436586d70da21b543fa86550cea1a4428889dd079a2ce42ea85bb034606cc2ff8ad507ae2412131c72304c62d641fc870d16ae059405c87790ecd2d5e3868427017223f4326831116ad23f631387ab11f9098e4618262961b09e4586426386261d9c578878a8333098c0cc4b59880a1df25abc70d0e6e05945a94b5584f21ce2447c165111d2d4e13c836496a3032c15782e9169204424d5c59f0ac21e3211dc9ab04752d3e142897c969b055c0b185ba969717fc05a49dd867627725a3c8270f9d02d605a82c2966f22343e7835d03662cda0adc15b08b5230e1358b47118527fe4ff88e49693032c18582cf06aa2d060118b40968f1e1c202877d080a2c2c5a287230f1a1e242b081b6968b0c8c391873715721e225a1c69b09152d060318048918709ac4614ad791a219d434788e491871d2456b87730f0e101439187b1080a1c8c3c68b3f16161d9c188877d0d9e1e2455c870102ca02e44614ad7880a1dcc3a48b410e4a2d0c56b879296870c9c1898739104a1d9a5a0cb410f621c8a5a0c72316820c4c3c64ad78efe2c2c3c784c115ad2d063b38b3f850e0f2c26089970c9a194431385d7111a149c0cf81b509ba25543c4410b82162cd2586c35d0c9619343fa862710f61f5a4c5c0bf0192002a3d8c77d0f622c32047c08f054202ec4c5497f84f225fa59ec0b90ac218b429d88fa904b06b44124b3b861e1d9a59cc561084a160436b86330d961fd416182cb011e0a8405d85b10b6a17544be844912352cde053818e904b22344128884966b05ec41b41d5859e07541c54b33818e035c0054b31870a1d224f7c0b913dd2c7e10082968b9f080414b822e8b2b06140bb8068870b173c1c28b2d0b2a1bd43e18b310ab2101c407878d163e1e1a598c5950dea1f0c40785591402101c3c3877d0f121c8c51ccab9161d0e1659685950b9e16a42d5838514721bd43c68787080a2c7e3be8b1f0f1128e651c85ce963b00941c54a398b521e341c2855b14ee12b43918789163a13ac51c43858b56130c1c28b1690a7074c4294a558a0a28d2220c44114a92cbe039821a965701940c5467d8cfa2c9a58fc3fb163d2c261fd877c955300fc08c418f82b6063a4e2c9c50afd28d614389fc8b9f173c58b4a098a9a153c3af492d864e1cba2e7c92d0b9d23de1bb88f6925b09ac596461586661d9a2e7c5cf125a18542038b2d0f1a1c8c5228b08925b173c2ca88c59606101c37a46158b2a1bd22e7c5cf125a1854297877d0e461e1c3b98789036a2cac16185c50f4a193c4cb8aa914691856202855b095a1c8c3c387730f120a1c0da88c50c2a05540b2802f14121c32496c5950a5e1b9c37b86f1125a0a1c161862f0f4a)) (q (ReplayFast.packedGroup 6 0x1d04143830d0ece030c2b683610c96194c3fa86910b3e25ec283846713e1049e213816501721de414389fb10a20d9415082a3036619342db85fb0bee049c09a43ed805a07141f687610ac20fec44743ed87da1d04209841d861a030a209c42702ca104c3af8a450eba0fec1e58377103214cc339441382ca0a1c284866306c50fb62138165017206dc34a86e308ba0a1c1e889fb10a20a84151898d10f50226044870c87a70f4c20985351155022604483ec8827142425b81ed07a61fcc2a843ed838a2ab21eec337041e1b8c48d4089811225621e9c6390dbe18ec2e981ef096e164c0f6408981120cdc18987670ada0b0610786e30b3e15b419b829d11d2265c4a182c10a0e192c0d181b30f7a18fc43b82f705ea024420943af864a0c9c39643a18196044a11ec3370a12168c37186e10c7a174c4404173924a142431c86df0b45022601687570e0a07141d0802d01122ab2047c561084a160436b865504e618cc2dd8af9167102261928741088e02242cd83270e5e29cc04786bd146902260b987670ada2094044872f0dc608f414c875c847b14044a9894313da1d7a0b9c2f1125a0a1c4a6817311d2208c32680bb054219bc28685070c3e186c334823d15c50e861fd802d0742030c1d783d306161d021e9c761084a158419c833b100a05b44be85d51672068c0d985ff0cde2b541e6c3d7122d0ebe18980c287430e843b0842512361b741d5c7c512510e861928741161a24b21c3c1ef10e90bee05c82dd85ba0d7a03bc07708c1071620281c50f0d0a560d886b70f9625320e2c1c50ee508961868766838b071401683f90e1a0894147c3370eb108963be8165084e29944c342098f9a24a20e8c91d0b3d071620281c50f0d073e13c8adc838b1c8c016877307f21d6419b81c5039e1df43c68561084a0c842c087370dae19544a641cf8e921df43c687b1079907161928313064e1d9c3a488250e6d023e32a863316a60b0c165816d011d067625384a3032a26fa0c5c07b02e105ee33b8531163504de3de87f5146d04160f081cd0015030e19b83330ea500f61c5802b07e900b601e81cf005a012c5278a770ab615642d6878906461e1c25687370f161df428483cb09de20aa025c2af0186012c05f40c38086034c16781c503ae0a5205fc0d3059e28cc4f0406f83f619fc23d826505f60672025c0c101ce0452016c773007a073c53b87870e92073c01e8a4f005a010c022804b100e0894113806f01ce03a4082806907162aac2a2854904ca002a037c84313960baa025c03d039e012c5278b09017d00b602581cf007a00b458487c30b5a030c07380e9149e1e243c5894100de14240688119031608240f3824f0d4a1b7c4a9808386221d9a016c04b039e00f45278137100e12b406180e701d21e24386878b128200b4037c00b03f601ba016c3cb0a1211b40b280d103a204640c5806b0106082401681e706e2093c35186a90d421a5c34886b1090a283c3ce841d0a4a137c2248277102d030e08a8843018603440054137839e00f4527804b017f1e24386877d02ca04da025c1cf007a02fc0178043008a05ec584804a82f701140218a4f100e03341c3838b044a089c07385450a92002c5708264809700f40e78a4f02f603a40348aab0ece156c3c484ad0f161df41bb83cb12a6012c1cc417b9086262c08989cb106d02fe01e81cf074203a405f8a4f051e01a40bd83ab02310a3e0ff878b128201bc147892f00150eae074878b131607ec037894087430454421898a870f033408a81131356010c4e68836817f039c05f811486ab10cc0db86d71251073e0e7878686a714d429887b2839f00f42ac81cf0b590bf60ed81c9052b2bcc1c5426181ba28141c541cf807a073c0a682610ee5053619282af01a6187418682cf07ee0fcc01583db001606540a982e706aa053403280490231098601e81cf061a1d9c1928261148a2d143be42618e460ccc3c5870d12a60a1c0b287f8839f1dcc0e787c30b5a1c8c3a4803d04c2291414a87670f120a660da8942852b073c01e8261148a201c2568789036a0a1c1e582950e1a05740b2869f0d7a0d9447689130a4a149c32680390a1a13b43138681016a25f4131429588820dc418787a10e6d099e188872c84c70d7c325864d0fea189c43d82c284c31e2c1438af10a121d9c51a86bd0caa0d940b2822f86261c320e7c723045e073c3a487b10f1908be117872284bf0a1c54d422f839e1d2458483cd0ef9073e391803d039e08bc3b38b3f0e9108be3a48a4506261e243be815d0e1a19ec46841cf8f16073c18987490e1a1df40b280b912fe08b61888736839f2bc43b3415d8c6619540ae870c836f1954319815c82e706b4427894c81130ccc044415d82a2028e5a582a3014505461398b4d06be2d3c1b24129885a1822085c8850e6d041e3e7876281130a7c32a86330c8a2cdc1af4085888e0eaa037c1c304520a3c14a8068807b1e1c0db88c3007a1e2c03780c1019e041c421800a80df2d644db819f039e075c4f187370f12039c23684b106ee1fc44578489043e088434c811101121b440a6884b00ab0c343c6403d836e00f408388430ee602741fc8b590e92262c38681650083109c47288fd0d1900f63b9806f036e230c01e878b0e92043407480e707f22d643868165084e0154042867f00160104118826d096a) (q (ReplayFast.packedGroup 6 0x221c49484cd076a19a4520819f03e507060e0866f013e27e20f9c4dd0ac207b4275878312aa1e0209ac70f12de03962198208811f038c00c808f0ece15b419986f50fb6251c0f9816702b218a43d287930fea1b44423897b035e107c09a408f81c60394196833706760ce4115808f0b5a1e4c3ad82b7079a2794500878f05ce1e4427581e712310f363928ac9066b0a540d181b305f6221c36b86550c6619ac51f42fb816613c427082d70c9a19ac51f88170f4a107c368892885af189c30482c5083e263a14ac5610166227442887a502ce1b4449481af145a296a115c0e301ca0cb419b833b0672023c05985ad14be0ff43b082b7052a1cac4f28a010f2e0ba4173822b0f310a560b5828712da2144362864d0c9e068c31385eb0c4628fa115c0dd03ce14244e7824f0ba617b2047c5ad00321bdc37e86ed084a0adc49486d70caa08ac37387ff011e2ce2115c9e514021be417386fb03ce29fa047c1b3011d039607180190dea07cc00c86f50b5a1e4c07287250ac22794500878f143e1e42072c6c913521fec326878f0a12189c3e2879114922272071c77d0032038c37b822b06220c9c3b4833301c908ae0598739050208ac3b383130e1e25bc0728abf10b225fc1b2832d066e0cec19c819f034e06ec0dc829b05461c94327875b0f1e1ed42f584c900d62aac5728a948457251c19987a50c9e1e6a105c5bf0d12112a072c70f12de0bec1af875b0c9619343fa862711c2227429a819f03da1e441358725035a06d439c876f0f1d038e072816b0fb61d9c105831106260cec19b832d07fa02cc115864d0bd21ffc59088d312fa1c042f280e284570ff4059862711fa2384213829b0e0a1c04590864f0bd608aa071c42701c508ae4c888d2841703940f9c16b07fa02cc1af89f90c96193432785350a760a7415082a30fea189c3d585eb0b4222e444e88d30892006c44541d5898e080411541c5889228aa072c0190de9038e07282a301c5063e2ff866f0585023600b8605011a05b202fc0a70fc2017a0b9c4c708fe05ca0b6c35d06be16bc03c825115f9056e27c8a12817f151c16740b5800e02d202dc15700b5006600c8786817b0a0440040b58992082a00cc773003202d42d687c2816b006404480b5080a1d2406980bd0a92163c3e140bd81a602fc1ed82cf03ae075205ac019011200b415f8405160a1d6419b80b502ca172c19b89870c961fd432885d70c9a189c3c581f30a120f2c25a85a30a4a11241458a4f00b61e2205ac405160a1e2c3868a4f064e250202dc5d50b7629a405a40198efa1dcc0b680f10826016c584878d066e04dc00c405b82da104c0788b0900b61e3200cc42512521b54348815b0da219d419b85610d961fd42cf86d70caa1ef444981c504aa02f42ea853b1392241400c83e480b7109419b829d01c624a436586d70daa1ef43fa86550c661a444ea86a7038a0cd43d680bb00b505b63be877307f6104c0c7816c83a313bc169418f866e059417d84270e920c8c093873682db104c0c780f102d9063e3a483250e1905b60b6822f0ecd05b62b68337053a0744314864b0d161f3c446876d066a0d7405d80a702da063c32185df0c721b744ea805b0d4d07f625d848483e311e427e8494817b0b5c05e82d883a315b414e83370f7a18fc3fa89d505ee236c2d080910822255a0adc44902b5038e05383cc80b7016c07181f1127907160b6836300fa1182093c28113fd02f605e83e70a66049c2cf85e704b6176205ec08d01c6178c2f385e10bb202f412d801903a1017e05389b080b716f42db85b10bce038c02f805b135e0d142b4894882e707f42534089838a2ab414a808902e61d2c06987750e4a00b43ad81c5061a1da4191873904f20f4c3c788850362192c32787bd0c2621dc06e88d5022905ce14a83df01121dd4392802d0eb60cdc0b987930ac20f7410786d70dc6221c494859f099a0ed4205866901aa0fb63e080a282e702243ba8725005a1d6c0b987910eb61c943ba8ac9066e0fb455e878e82e70cdc0b94295838a0a54556423d866e08f21e9c33707a50a56044877f0eea1c94016875b066e11043c784670e960a544af44678e4a1d6c19b8ac91579110604487750e4a00b43ad8337038a0f4e5228791047b0f4c11e408981121dca160c54907b60414167410b89e6161a044c1c5155a1c8c04481c5005a0b04220876701861d6408583230e91042e08587370f16201c13c894d148a12b432887890bae13bc441410b854a22ac3de864b0215110618687488583104c22087670ada0cdc160444186220a7419b88e90e6d104e0168758826f059409b408981121dca1f6c4c308ee06744ad84fd12a905ce1e9817287af10c4510408981121c8a09aca2b1416167a093c3d701c502260e28089024e04d4556413786be19343e28a14826b0cdc09a83ed130e19442eb84130e8e156c09b84ad050e1e0c52287810796149c27783230e69104e19b89870ca2175c32686270c961ef449286a70fa61e0c0f38781098611dc52a84a487db059419b8427050e098e4fb8362826f0cdc1e94135866e059409a89870c9619343fa81370c4e21ec2d087830ada1d9c1438263061a1d1a131c3370fae2af413187350f02067c3b74135884e0cdc0b2828706c6194c34883fb08b5049e04481c5005a1d5c1f6844708922ab42138165024e) (ReplayFast.packedGroup 6 0xcec17dc2950366068c17d456986120c2c380453386161c4227bc7ed0f8e1f7202ac72300aa1e321f1c28704e61b241b2833b02e1015602a878a87bb0a1c07681ad156a1b5a02ac28710021d9c02a8509096e0a1c4e384f30e6e1d241aa830f0e19097e56881f4810b228c1f182ca80ab01544db825f03ba021439587290e2e02dc25a8afe810b01544db825f03c207740e6808507ba1e640058af101ce25843b343dd80de0f74203855b095a0a1c28489c709e61cda12fc25f00dd0916143877a80ab0154373872b0e52032c28480b7096a1bfc4e382810a65015604282450f322bc402a4245848a032c27b85330e02154657883090ecd14ce2b087dd0d961fd40f683330ece0c2439b44f780de101c2ad84ad04f201da042c6fd0df60a1c25b8af10a121bbc04289c684bf0abc56584070dce1bf437d825f0df1133e25d82cf013a0fa2010c02113cd126e25d83a887d313ac1bb857f0da219d434c83e889030ffc58587270cce2b141bb83a90afe067c36889b70cea1a6404e83e8816f1584279871706420c2437f87670fba0ccc43340a5840a080c0bc81e500460462001c4bb09d60ddc3ee84330da20ea433a8699090a14dc23883eb016e029400185b5169a275a23cc4bb033e0ea2233c84b09f21116368869911b1110622084ef15ce1aca221c0450231110614089f2886f101c53b4423880e2912209c5a711790916037840d0489103e2038a4e881b101c50b4245848a0d6c1eec06f07a7101c1d5ca450f150e8642584f903622d0a1adc35700de15ec203855b09960a9c0cf84ad0ac20d6a032c2a7080e0abc0bf83a10232039c0118049001601941018b4905cd0ea61bb84eb13662b021adc78906620ddc2758a9915810cc63c4870d06ee1f7434d8ac0854f22944db427f89de126a137c71104b70c8439d424580de04d62038b030f19049638680f586421cda062c4c70fd102f604e8872810b0c2427986e880ff14942228417132901de2798a1080ab01543b3406f810a0d5c1ef806f00ee1e4a037c08500fe01bc3ad407f810a0d5c1ef808f0e96006437b825b026a0c2c3b481310ac20a9403f864b0c9a1ef431f87c510ee0cf417b85810afe037c206842f099d01fe042835707be023c3a580190dee096c09a830b0ed20a942b081250e720d741af833104de09fc2df8689017a18dc36e8877123601fc07a844b081e107c47d40bd8ac2177c3e2887d048a15fa037c085017a1c941ab83df011e1d2c00c86f704b604d409881250e720abc153864d0f8a212c3c781d700de0312153c35707be023c042874b00321bdc12d81250f361ce212dc32d06660cdc3b4875b05620c3418587930e1e25bc2b08433015a160436b85c905d203741ff80fa824b0c2412d83330ed102f6042835700321bdc1ef808f0e96049412d873904f20a9c3c983250e1e25bc05e42a786ae0f7c04780850e96006437b812504b61ce413c813506ba19343e284f313b5096e1918321026a1e4a115c7bd0fea21d4306859e844b0734437412586ae006404286f707be023c3a583330ed20c34184830b0f261ce4387896f0ac209e421989b481430d5c2d689e4810b02141ab83df00ee1e32042c4250ac20d5c1ef808f00ee028400c808506661d9c092830b0b021b9436a816513e9049609283fd02d610944724125884a03ce1d5868c810b0d5c00c80850de902863a88425003203cc196833706661d043b382b70b5a02844f282e70e9a079c1008a7f0e9d028637583330ece0cdc3a082b7065a0ba406e87190ea210940b583fd12521b5c2e480a081e71d442b080190f921baa050c03b01fd02162b087c880ef08ac1e98077010a0964050895f02be0d7c32587f50c7e1ef4079875b041a0c343b4856d054a21d419e887d12a625ec17b85a1046a04840fb844b0cba183a079c32304d61ce43c882811002089205ec35b0163057c056894481431c94056815f159225141b1408580ee0f4c192870e80ff02c405080f305b20b5429a82a70b3e096c3da407787a608ac186876700ee109c056833300fd01de1928423061a1d9c199856d02d60ff41af864b0ca61ef431f87f50d22236c2cf8085017a1c14152887710ea037c43e82f704b6064411b81250bea17dc2fc85b50bb225240588076817b0c343b3833306be193c30985eb08460c941d4826b017a1c4a1d4c423064a1bfc13c803b042501fe0b583fd130e01dc329869102d601fa03bc64f0ca617ac3488077020101fe1fe8461010a192c32687f50f560ff448183a900fd003e007806087a7023c3a4422b8032023c37586f704b208ac21383250dc9096619982248457006437b83fb011e006437b86eb064a0c8c37286e902ca049a0f9c259094101060b0804083e3141c334408f811e1dca0e2c4c903e1038e2218437074d01fe2cf81c50b41014e2b0816b14820b2c2e8897d015e19ac14280350c961934328889f0fea1f144948a4b085213a426680530b3a114c03f408f811e038c00c86f30efe1e140f983370eae0ccc3b382b7065a15842d6822b079a1c844f282e70f0228040f384eb12321e0a1e6c287036625b444f864d09c2189c3e28a4b147a17fa115c33906761584115828705161c844be89e514821e043d286d109ed08ae4b6889f0c9a138431387c51482292a0f9c561133228a4325864d088e1fd431387c50b3e))))) (q (q (q (ReplayFast.packedGroup 6 0xb9c06e81e70616130402788dc80d7003403586fc80ff255445684a480d701bc09a800d80aa0f7c006806b00fe1c6407c8b0b0ac2199c39388870d961b5c3fa86550c66167c1af88e1113a14340ac8167054206f451f40f98166158419c833b01f2130c23b8123085e107c0958887105a13744f68294825711dc26186d70da218cc33a88e1113a14ec0cf849706e2166445c40f986760ce43338727110e1b5c32a863301d7238444e82a1054606f421a87b480ff01fc1ef8b0b01ca1bfc2b086670afe1b5c32a835d050202da05ec3090e2d01fe2b083df066e120438d406b801a158403580b300fe1fec36485070c9a189c3e2860911c222740d7841f05462bd2035c00d00aa01ac2b084f7050e0d74325864d0c9e1fd43e286130b3e03b444385050a2a1374275808501d501ee190871080d7003402a849d00ae0ccc3b3856109ee0f7c585807a80af13ac14385610afe1b5c32a866b0da21a6430b8339066e12f40d2803b1621003602a806f089e015c373800d00d602f406788870846199a067c5610d961b5c3fa86550b3e246c1ae835f0a1a04fc1458170817b158405c84330c5a1f7410486090a760a8415186d70da2058c0ab864d0c6619d41ae82cb07d609dc00d87b480d701bc00685610e32108c1ad86670e4e1c6c5418719050209dc05b80030dfd00362038561065a0ccc19b87670e360adc17482e701d2039c1028203001601a40bc800d00d600fc4be8119019e032438c86ff0cde18b202bc05500ae02f4143856100de0d74325864d0c9e1fd431387c50c26167c07687dd035e221c2c08a2d0a0a13742758515083e0214388873b0cd203e459d8b47128503e621180eb84de1d3205ec2870ac20d74325864d0c9e1fd43e286130b3e221c28284dd09d6145437c8085898611dc4c4895480f714cc3a64057866e0a1c02a849d00de015c37680bd0e820214261847709820d5419d8339050e1584037844f00f610bc278880d031623e203dc07b0ac205d409140858e821d7427581b501d612f40428ace817b101c19b83330ece0cec2b082b10616108c2ad87050eba12b43ee84eb152e23e41d483770da20f3c1e2819f0cea28ac05e82ce80af0154037805701f1048e2c086d70da218cc33a82cb058a067c29d849706e20faa03dc0bb014e01ec20f812b0c4e1f14516818f0cd101ee037844f02fe0d5419d8333050e15842c086cb0dae1f1432a8617025601ec1b283d50b3601cc20a899b0b66048a0bac41f0256189c16b81b3059504ae037844f02fe0ce419b82870c9a1844105807b06ca141c0398641133607e202bc3330ece0adc19d8339065a0a1c22782e905ce0814101805701d201a4035835502fe05c421784f1101903ae25e8a0680af0cb41998767056e0b9c0f3833b06720a1c2b0844f06aa015c21784f1035e20343e2820f02e1015e1aa86e502ea0cb41998767056e0b9c0f382e9050e113c0bf806b00d203ac095800b00ae083e260820a80af00342b087c505ae03b42c0809d0dd2105c02b8138841719343088b2f06c905fe1aa856107c619343e28581145a107c51840f986660cb402a806f0e921d9c15b82e706ae1bd420382a708460b3418480a4811b059c33580350c9e17ac30982ef01f100460d7841f04ee056404640018ac20ce419d8001051625f42df868900221a1c44386cb0fea112c490408d8d0e0a2c2ea8619050220b432086cb0dae11cc269863304720a8447040118166107c046893080030cec19c80b30a121584000839b085e13c430485230dba0f24105892080030cec19c8295016605fc0b383650c9a193c3e282d70c1217ac51680010022107c2dc8ab101f105fe19d8339052a14242b0897d011a28c427084b5138d0236059841f0b021b5c36886330cea2384439801b0cdd01fe143833906760cd202ac05500fe1cac3cc823d0ec101fe02a856100fe1c6c394833703da1b8c36e86550c6618f43e280ed0fba1bfc05b8719120218141af87ad0276023205bc3210e2d01fe02a80b70ac20a1c03f875f0e9e0cdc14e820f0d921fec54186d70c9a141c27885810c4e107c48082c5104e19a203fc287047a12dc28487410ff6271c19c833b05f608f41aa87050a1212dc143856100de1bb4203817f00f6192c32686510fea1f142eb892100fe160203dc287138e13c4270835500de113c1b283e300f601cc29286bd0d662bac30b8669043a06cc2ff80a705ad02de05b83590ebd0de62798a8286b30a1c2b088931506193427987c50e7a1f741908712816f08f425b850915de1544397405580aa163c39587290ac202dc38c80b307fe2454217841f06f21b744a981ed0ece0cb415b82e901ba0d642d7437987fe245421780b3134e0de416b435986760d6441685ef01f516be25a85090ac2271c27085af14621dea2d7c167006e228205bc5090ac202dc2bf86cb0fea254c3b383090e2e12d4577458f80aa0b442c787990ac20a1c27b85af0e9e02cc1ff84c1007620cc48a81b3034610bc16b864d0c2209cc364866b16210b5e3e28a2d05ad16be389830b06421d9c39e8333129a1f1c07640e582be03922c7c055050e20043b3858f0f19164e18587148b1f0adc28484b7050e158427b8aef0ad2163c2c980b30ff60cb417482e701ba079c46e4593896e1424577830f0e59163e2b084f7050e1c0c3fd89c70672) (ReplayFast.packedGroup 6 0x2c39a84051021049609886f5093a15ec10682af001a0d5c0568123059e07340ee81e1065204944b04123801a1bd4056849d041a2b0c04c81230ece14241438a9712c61e0439d8155080a26dc0ed811303920496073800a824712741068ac30a120a1c54b83090e7502b6069877c813312dc580400d801a2cc4000400d801a026202bc7e311c5003602b800d024a0004296854d04b202b4192896f024609ac39286ff07fe0f2c4b284271005048e4b787910e260c8c1fe8427024e1cf2056c5a70aae1c8c2638b2c80af015c04ccb170001015e006830d0245003609280f100020e142a6854f001a1d043a7805701321c6202bc057024a0a1c000854d070a00343a787510a560f7c1ff84c100762c2c3a684eb06ee121452c869f0d3a1a641e786550bba1ad41b183950a420564286843080af00041c2800d024a15343a7875107be2c2c02b874c801b000458b80010a5204941ef80ad001a0314240872a801b02b4000854d024a003439440ad815a048e3b3833302460492056c12502460c2c0928001055e0cb417480dd05ce079c05685970e2a130457783090e0102b614380ad09822372092c0011662000458b80010dea04942a6830d0ece0ccc0b8828702c904960008b310dea00042a7852b0a520d5c09287611412058c3ae84eb0976055a092c00102da1bd40008357050e2cb40b18125050e165c3c68789097a2a5a0b8c16505020c8c39e826b0e2d059620983250e1a1e1c213816504c505b6596816784d61c8a0abc8f70be1049659684c106ae058c295852902ae1e3409289bd0f11058e40784230b59055e098878d0a521f7436b865506c2059429483df06ae1e1c58582a7033e0cc209ac13b130614d416c412b83ba0bf205ac1d9016900462a7801081ef0ae4132406d870a172a007c06d001d03ae25784a881cb061449d40e1870a181205fc30d04cd01be15182c480d70a0445380ec80071c8c11e87588003000400183df00bf2c2c3c5400d81e203aa000c06f001a000c041805f00d601bc22780010f1901ae006800300de01ac041c5a713c9008626481d713ce008405f818680d7017c3a4878d0a1212d45778737024a0c2430a80e480bf0034001806f081e1bd2001c78900d6000c041806f001a03dc09583ff01660ddc4d386370c9a1d6419b829d0d0a1eb402f80e10c6218bc2e387af097623340de816c825701bc00685a70f161bd4263855c81ef169c45e80eb81321e2a041c06b06ee000c07589a70dba1fbc4a980830e6d03ae462806e80d7000c035806f0b4e0034067ca010f1501ae00187490a1204ac191873680231ef43fa82d50b3e079c2828a248003004419b80008023158400881ed0db2251a001c00300d61e22008c0b30ac214240f686e30dba19543e2860906ba00441af406b8f1a033c07b84eb0ac2003444386cb0dae1b443fa86550c66180c33a806b01e20cdc19c833b01d602643a083770b4903ae075874e81ef01ec00640cf819e1e3202dc6550c660d741af828b04ee016a067c00d00f613ac006806f089e221c3c58a7707f2101c375809913ba1bb419b80ce80f7083402ec50909d615844438a8f037e1b2c14582770d421fd449f859f031a0cdc12f40038006003402e8767066603dc3cb80e50e2201ec3ca80c50eba22a412d407b866603941ab880100f61dda07bc78d0ece0ccc2b685f10d961b5c36887f50caa180c035c59f06ba0d7c28c851b07fe0ddc1f480f7073101761ab830900ba1e5c39d877701da1b5c32a836502be14ca02ec78d056215841ff805c80070034037806b0ece0034037815700061be421b87948007055c006806f081a0ccc2b6800d057e0834037844f0dfa04d436580cf0fea25ec001415792a61b743e281570f2e03b4424826e82af254c36e869711b213ac3c641358be21bf2035c30900d60c2c20681350e2a1c442338700827f1e64541875e826b142425a81350f2e2bbc39d41358a1204ac39f85610fba13ac222412b896a1102035c6fd0df21ba4275828108ce2a0c37d80c50dd9017623c84ce80ab0c4c18886ff0e2e1b3c1408abe801b0034391404f91e21d3a00ecaf10e790036027806f001a015401d83ff016603c42bd83df00d62c2c02e8767053e24440aa815f01f210fc00e405d86260c4402e89270e0101ae419805d0d9e0c9c3324055809e00341ef806b02562c2c566874f1002017402a876682570f7c5858325061a1d9c3fe80f995e21c4a035c4c1009e0034037806b01f204fc3a640f9801a03e402e83250e2103e61bb833700760ffc143835d0c9a193c1be8603073204d4095406b80760ffc26080f90e9a1d7412c806a81f3130409f80f912d504fe566803b01e215ec1ef805d0e0610fc189801d02aa23b40d883ae81f3130412c803b07fe01ae14380f880ab0c4c381404f80de2314006c3df00aa0034395806b009e2c2c58940b182b2267a027c00d00aa1cac0358751009e048c3b083df01622c2c3cb40b1850e0d7432786130c961fd431f87bd097a2674058813f0ece15b4152833d10ea21dc17b85a103d2037c360413f8162164a09ac28706ba193c30984bd133a180c32587bd07fe00ec1bb83990a2e0f3c40f89a0825712f432686970c961ef41bb83cf090a14e44d04123850e254207cca570bd6184c4b9404f8ea20a1c1968333066e1d9c3b082b10fe2)) (q (ReplayFast.packedGroup 6 0x26409f83090e7904fe47883090e5d026614384f3013204fa0c7c00d00221d2420182b70ab6291418484ad031a063c0f382e7065a06662b0824500d61cf20c7c02d00760a1c10d86130c9e1fb42b4809906161c4a0c6c72916021c5a0c5c385011d061e32a86330cd625f40bcca410bfe027c323415182be02ac5218911020206cc0a8414d82be02ac16e401180221e3207ac33316750176200816b007618c43d288b50c9e053c07f866b013e2aca008c78902f203d4016818b030e06f40d5828f0ac21c8c3ac84eb00ba0534443878b0b6a1b2c06f8010831705e407a818d005a061c0c581ab037a06ec2b083850f0e2664514864d088e1f144438aa709ca07020c5c3330ece0adc196872311de062a0c6c179001a100c3918a77031701743c5418789d612ec0bfc88715b22c920bcc1790f1105462f5866f0c9e05420bcc04b01e905c60af80ab109e0d7a07ac0f50f19059e45980fe82b709e447640f581ea1e2209bc2870d8e239c3f240f582ce05c4006805d01ea1c8c2018a1681eb1d24016813701ea05ac3c340f58eb21c340ad80f4826f1d643c38337026d059e0b8805d02ce1e2a0b8c1710e921c3418583210ece1cdc19981ce82e305c40164175855e1fc4175832d03ce0d7c3db821882e313ac16d87ec82db10043c3416580021df20a6c4eb1506284c13b80b0801b00343be40c38ac20e140db86d70dc6221c2c085650b3e0ed426683ed0cd101ee015800a80cb0ce4569402d805a0d5c37a812700f6293c03d802d0dea0194061412d850e1e2c042875881871d241c2835707a60062032c02d0dea05343a4838506ae006403285a70f8501963c68723005a1bd40a6807b0e9204b42b0850911e212dc1228aef01861cbc032830f0e0904b63a48357024e04b44034153964e0fc2096c49d095a0d5c2b08385003214241228af115de0cb43b382b705d20b9c07381990e6e054c0968417087616040aec15d0dad04b61f983f1019a0e04247812d0aee15e41d340858ac20cdc449864b0c9e1fd4309859f0a0a2a0c26e85150109055e21c87a7109a13742a2892b0a4101ee01686f5029a1d2403d815682c709e4142823a82af0e141ab80190f86169c3c6407b8f1200b43a4815700f6053437a8159960a1e2a03dc38500f5055e3c4802d0e46012c3a441538a8a1504187812c829b00b437a814d06ae049c1c2800106ae006420987850ac2054c3c0840f0846156c3908783095a2bc428482450eca2bbc0328735061e1c2a0a9c38500020d5c00c84130f0a055c21b815282af0e1400083570032104c3c2878302ae083402e4157870a00041ab801908261e140a9c721009706d4025414d805a04ae0068746824f101c598801882471af435986331475029624684ff09fa1f9c1d3408989820a1c2b084f3035a26e41ee8831078a003a032c287138e138427881b70d7a1b5c2928565079e28c2025c561097a19e42758539120e221a016c6f5005a0d5c0258065014a022400c854f14122c1438d4089880a034c209872b1542293c04440a5880a0d5c2bd8aad01a615842bd840506ae02940b18123149e1ca452980d3058228641f98717082e042a091c0c3066e0ac4436871a814b1c8c20280d3154202261f980890232118c45e408980860e2a032c6f5009600b41ab820d00ca029458b8088814b029420280d308261d84478879908461f0c3cb84c1024e1cfc0918124824f0a1c4a684ef0362193432786510d2e184c2eb848b043a0e4429340a5883a29ea032c6f50096034c2bd8405005a0d5c03280a502c61d7c19b82b514320a1c0f081cd0e7a0d7400584f30c9a0ee43ef41238a920fcc1fa838b08c6048a052c0d3014a101414387590a9e291c449864b0f7a01ac39d81250536152413082d8824b04ac1674123804a0462052c56101860cdc55784bd09d60a1c2bf88f906121b5c397861707420e4435740658dea012c202802d00ca02942b088f1050e12dc1698a191501029601688f1050e298c3ae406581a6030c19b82b1059e0a1c25b8509061206fc397875d09e6041429087df07721aca025c00d0dea00b41ab8757066e153c00c840700961c842078a770f021e0c257805d0f0a0c3419187670e6a2a4413f404b86ae1d5c2a780190096104c3c2404b8eae0d5c2a7801900961e0c2118a470f01012e4788756805b1bd4032800d06ae0294016840500961cac056814c805b1c843c2826b08261e0c2a6802c814b0abc00686f500ca0d5c2bd85610246034c3e18405100e0b3c404804b095a067c39386670b5a15fc02e86d10e521a64243812b08d61c5c052892b15dd048e1ab872104d61e0c2a68019081e1e0402ec54d00b9019637a820d001a0d5c03284130efa10140a6406580ca1e32056c4031605019637a857b001a0d5c03285ad010f2d642ac40658dea02b42bd800d06ae019445e816310121e0a032c6f5015a00340918789055e101c06982cf0ac215ec1068357024a019401e812b0a8a0f64052832905ce054c255832d06a201a4226850502f204640438465082e160436586d10fea1a642cf894f0e6d0496203820d1595048e203855b095a15842bd83570f021e0c1438a9709d6141447c857f054e1b5c368819f0c2e1a645608975072211ac10b81e7095502b609283570a9a1bd400c82af001a02b409182cf039a07740f080990e02) (q (ReplayFast.packedGroup 6 0x111c43a887710fa167c1c980df0322141c5524011870a05ac055817100b6117c4fc81bd0d2a1b8c22385350cde1e740f8859e8003015c001802d002200043b38723002e014c0b6803b166215b43a48787053e05ac4cc88b10c96193c31f87f50bd60bdc2d088db029e00cc2088091015624cc0a081e900d9014e00b85a7001a100c21c881d00361e9c26e850100a5006e2a085710ae6054a000c723061a000402a8749050e130401d878702d60f2c09b8583056623ac4ec801b013e068c284865e80ab15d42d384030f4e0c4440e84dd00a71304143835d0c9e194430985d709a214842848b150e9d004602b8003005a00443b380530e461e2414c874880a71c8c00bc05302da1304192803b12de0a1c475836302ce193c32985eb0c261a4408082130436005c3ac86db079e170c3c3870d02661182029c0ad0019007605588f2802300741868055062625bc00880530e45004600880be80ab169c2018555095a132c2ba805d00aa1c6202ec03b050e0d7432786510c26175c10d81e702ad0076186801c80af000c016832d06660cdc3b3805700ca09643ac835716621d2403584c90aea03c415b83130cfe2aac2ad82e900ba25bc11683f90e1a037404b8241015603ec17f85e9047e189c0e2819f059501ae041808e800300041c2812a80cb00b400183330ece0cdc3ac805704b22cc400087490aea0adc189805d0e461e1c38680ab056501762d384030f4e02942aa400180021c843a3831306221c2c39a815f015625fa02bc31304b21d24386822d05022afc0dd878880a72b14143803b12de0d94476864f036a19942f5878f0156053a00ecb3102c9004638c874d097e00ec0d8815a80071e34008801d0142000a027c1d7166626da001c01d00060d5c5564003803a00342b08011005a0fe400187670666013c58b872300a6130c23b84a3033a14144aa859f09ba2872029c3330f0e266432587bd0eb226943c5404f8e460ccc2b0804f098611dc251850500ae014c1c2859f0dc61954319827306be1f3c4468aed0161014e199878702d62664325864f0c7e1fd42f586130e92167c2d1870d0a5e1124190803b10fa1cdc1098233046e08d40b1404f866601743c3816b1332193c2f5878b0e92053c25c803b013a22c44db80dd033e05d2001c04f0006130c23b84a3033a270424a849710260af40294003809e2c5c001878a80a713542a58579164d013e2b0804f070a014c391805d098611dc25185050b3e1b8c32a863304e60d7c0bc80b080bb0e142b0878713321e2c325864d0fea189c3e2859f02f2143c525405387f21c8c032878706720cec1c282d10ac201741e6805280cb04c40328a1502ba1c8a032c72500760542027c065098611dc2518505009e015c035870c80af15840af835f0c9619343fa87c50b3e19b43c3404f87f20cb402b806b07f2013a02bc1310e461d2418487f10e6e037402b406580d601941fc896f0e1a0d7c325864d0c9e194c3e285eb0c261a44044807f0e4902262b08b2d0fea167c48d842d0b0e11843c584cd0a220f0a03fc74b00760c245aa821280cb0194035c30b0e91019619683f900ca013e38186ff0ad209e4027406592de0cb40358064809f013c06e87f10e9101ae50a87230e921b5c01d8b230fe101963a587250fe20c2406e873900af09e4027c96f0076228200ec011001a100c527801d001a100c008802d009e1d9c522829f06660e142b080570262019439486c91286192c32681a3036618fc3fa862705ee246c3e781450822027c4994065866601fa027c00d0806004400e8065148a0e14027807f025a1ca2027c00d08060044016801d00ca2914046844f066e013c3af406588062914016806500d6015c03f830f0e7901fe2b082450e45015e02b872901861c4a02bc561048a07b402b86fe80cb023415b844f005a0cec19c8065026203d403f872901121cf2046c4b509821ca203fc50915de1cda032c32d05a2013c3948713050e02ac3f6808d0c9a25f431380a2809f0ce41c283df0ac21424027864b0c9a1a843fa86270f8a24844438929145a13c4205866901aa182c05582c50a720a8425080a303e9013e39185090ac20a1c33589c709e213840c38a310dae1b8c494840b1241007600684030022293c0068403002200b40278767003a019438c8a4515e21d3a032c3330ac2019438d807f0e52130c23b80850c96224c2c68281016e1bfa03fc33303da200437182810caa1c5c2c683210dfd0196199806500fd02162a7822a80cb0a1c1ae864f0ca2184c2eb828708ee130c01d84c100ca134203fca0915e204b200ec04f0ece0ccc0068403002200b4078801d0e322b3401d8af109820d743a7864f0ca2130c23b86130bae2b1c032c21b033e079c03f401d8ece0ccc2b08011005a156c52284ad003a1ca40c681ed06421b8c37f86550b1900760088a450ab612b41ab82af0ece0ccc006802d00ca007419081dd024a03e406b80c711c6002c327847b0c2603dc0f3803b050e086a032c33304820662027c00d002200b40c7840300ca1c643a08a45009d019604c830900ca1c5c38d828106f10196184828700ca1cbc2a7808480cb1274279806b050e0cdc01d84c106161c140af87ed11da193c32881a10c26175c10d8527079e019204cc56114120264394871b0a120cdc2cf86e30caa224c14080bc8133) (ReplayFast.packedGroup 6 0x19a2002c005001313240c3400580021dcc18c80010036001404c8746800b000400d800500121c7c3a2808d0aae00740ef80010396002c04584c10aea1d9c14f85710ae60e9c047819f092201041258327077e1c241e080b90112041c37886310c5e00ec1ff890b0c5622d42ee85c501fa086412882890276027c1cb40418ae215cc1d3800101c60664384804101121bc203dc1910ab1006614f838501720b2431486310d421fd42e383e70a6e142425080a503da079c464875880130c74002c749003a0014000808f0a7e036403d84930032002438f401981fe12b400d808d0aea1d9c00e819f0abe150c18f872300321cdc2ac829f04fa142405989fd0d7a18cc16480b90e1902ce0c886f4803302cc14f82c70c5e171431487f50f7a00ec10c81e700310366391801d032a006c000808d0aea1d9c14f819f0abe150c06c8733063e1c0405c82c90c521ef43fa801881b3036400440198032037206cc01d032a15d43b3855f0a86068444b86290fea1ef400cc3870eb226141734009800215d43b3829f070a00740cf8347121600643784005800a00240f1408f8ae615c40d5408d8b52023200ec0d9003a000400d808f013306cc3b8408f81b21c8c00e853f0b1612641b885890aea1d9c1c280010132023c0cb8018811f04b43788709134e0c9c308808e825b0c7c18e86e50e02269c0d6827d02d902661b8809901721dcc37a831d036e1cda04cc29f0ab202e415f8127025a0c7404c8736825b0fe44ae819080830ffc05c804081b315cc2b8853f01b100762b985710a7e007406cc3a7099222da00ec01d0e920c642ba8767000215cc2b883a70e3e1d5427f87eb026100763a4801d0b12037200ec54d003615cc2b8853f136e162c18c8325025a126400c83a70706036200dc0010ee620842b88573164e14fc4c984ff0926132407f81af0e46006c2b88573164e14fc00e8197863e1c3200ec401007620ec00e85ed033e175c24c84dd144d006e0cb818d003506ce0d980f10e420c7c385847d106a06de13e81ad11822ba20d9c77d035f16a43e186f4835713fc1d341a78a1609c429241a3831a15620d0c5a901b9020e2b68082812f15b404b4135827a04d201bc401006d013e277804e814b153c052419d889e10220c4c1890f0d066621e8786832f10e43c34191880e1e1a0c7c5ab0f0d063620187868307060c3c3418b8b4e1e1a05fc1d3017d061e431817882f716a44f2417980021dca042c33f010905c64848170821316540ff8109107905d606982ce82d7159c0b54173830a110a072c2af107a03942ca834f05ca04420b8c5c1059105b630885f282d710cc2c2410587b60414409416984fa01da0b3c9e911ad05962a48595030a0d344914163869e0dba0afc36914de20ba0aec3070ecd056e07080ff092d055e224898308b505162a981448007158400140d7884a12ec1bb84eb14a2035a09fc13f01ee135c28940bf817e1e2a042c0850f15054e0ea878a82a305cc3c540b5893a02d20a7c19d0f15053658f878a82972ca43c541478b9e1e2a054c0a90f1505164ad878a828321543c5413f944a1e2a09bc9c10f1504ce273878a826325543c5412d893a1eea095c8910f150496102878a823b080c3c5411588fe1e2a080c2010f1503fe261878a81f7131c3c540f989561e2a07bc4a70f1503d6251878a81c311dc3c540dd901e1e2a06bc37707f6109443c817b07c903562b38afa818f0ffc48a40c587a20a2429340af884a211a04cc1ad10b501fe04c82c2801b0a7c17c400380fe000c057800c806309f4018402f805e0e62061c4eb03f900760b0801c813f10c40f78ab280df027c03740bf88ee22ea05ec42d021502de2b682f710fa047408f871c816300cc16140ad89f609241d9848a814b15b44d14037806e05a407f40998f4a0262051c30b0e1102861448275102d02663688a14812f0d0c17b81450b41024614f87d4811f1ccc1a38590811b169c0c54089870a0062041c34105ea095c2cf401988260062016c27d005901fe2748a4a80db052c08a406b832a065c1734065828e038202ec3ef145d016e275878080af02ac3d6405589d61b32001c66f058a027c0014053837a299a027c1bb11ad00ce14e829f0ea500b625e81b1042900864d68722802f135426d824c80230e2424a400d83720b2a001c5b50cde069c1614001802e000402b8003005a004400680210ece1d2402787870eb200cc0b5806d03ce1312027c9df00671e1c3c589d313310086019874906ae1d641888021150a13140f387be8067277c188802186ae1e1c3c58a8502d60f2c25a850913b1004600b800100ae000c016800d00221d9c019820d004204c43c3816b065e1d62019c56d16621e1c4cc864b0fea254c2cf878b0a0a29e2010c7590e920534386401182da1e243c3874907960044117400d801a02b40014017800600040068057005a03c400b802103ce0c34192876700661d6443a87bd0c96238c3864033851a013a00bc0030002003402b802d061a1d9c056816d00a600cc24e878700aa005c3c4405582d608341978a92802f0f2c0b58b170ada238c3ac845f0c96194c00b84470fea1a441c6859f0f3a195c0f84033864600ca029c323018a00ce2b687890e6e12ec277828103a226ec3c84017854a12ec1e584010ada238c325864f08be1ef431f87f50c06)))) (q (q (ReplayFast.packedGroup 6 0x1ae2003c78d16b205e4003877d031e1f0a003c0870efa00bc241857b05e6010c01284eb0186201c25680590e92001c39181b5003e00fa003c57b05e6010c24180c300b21d2440384ad09d61584012857d0da21a6436a86910da6175c0038155079603f44c0845d0892111c391856305120dd451540078af60bcc0218483018601643a48807095a158401284eb0afa1b4c2eb86d10d320dac00b800700d6044c00fc09d02e1005e2758723036a158c40a8170800f030c27585450166019c031806b02e2027408c8049000e008c00f820701f2141400b81070e4501ae0da872280b3034c02c836d0232044c035854901662d040ba405986da0222017c57b05e6010c0174025882e04cc012842d0e190096066817d149a046441480250092020409c8305025d00be2b087230f120eac01789210dba1b843e285d7144e13cc036402f875612dc284856100b200bc2be86d30bae2b6a017c42d0266114c228870d06e221c4066817d0d6a0464301802e80b313cc27884e10ad60164036ca151545016625b85090d061b4a021c01902b21424021805909e624a436587f5014a03a43b340598ac215f404781588087006420b842d02661f7c38680cd02fa29340b9806d0d26010c09c831b077a0162061c46d09d6158451386b30d2e1f14061857d06e204ce20b842d07ee0334386411d83061c3208bcb33153d03be0c8805281cf138457b40dd831e279203fc0e1075603740a28103026101d62b08074807f13ac01f86d10d3201fa01fc7a30ece0adc1a58861026604740738185023200fc005407f8ab612b42ac84eb0032121c235853100fe05f4089811901ce1c8c07782e101f214144e2827d063503be099803f00160d9c077407f8ab612b427584870a72120c2ac818f00d61d2400c804b00fe1bfa035c559003204ec15789b702660d9c1b6806b1552045a094c0ab025102960528758828723d44e18a7482830c643c6413b800204443b9403d848200f200bc0170e6d02fe05f8736825b09043dc41218482140a08fc2930e6d045e12081e480b3090402c4111862a1cda01ac03504f5042600083070ee501960a4806480531d54014871e80730f2c48782890072149a083c27d13e5030627785da815f149c12a851e80730e34218865b007202bc3204095831e025203ac4f307c101ce0d884bf04fa0f2c060401b83a61cda009c3cb0c82205c32d838d10fe0e5c03a801300e603f4432801a814711d405140a1814227f2081c4d501e903f6275888281df047417340e986061cda072c4ef0459038e53581f48037006c1bf40db888e280a06cc41907c9034612e81f281970a0c444400d853e0e7411b856f001a0bd40a1893281930c7c3b940c189de11a42f940858ada021205bc42d108902ce1ed80ee80fb148403e851e815f0ec41d6839880fb01f40c040a383d6215a04fc0ff028102560c68554811f1b4c2eb8a2680d329f4530404590ce035201ec36f03060caa00bc0170a2500a600c8178804f0a7c42040198032039c014802703b2071c0054027804e00640c880e70052067c0518b590f12278c1bb846d09621d24244869d0d32171c36888d10e1a0c1418f8767015e1e32013c01900520114013818902ca040c5278559007a16a43be878900c3035c3c640458052089c2ad40278052046404e819f0146293c2ad82210696009c065831f008a262a013c0190052009c07389e1149e00a4013809d0032039c0cf80a301b61f0c2d4800b008b070c0224053831e1562022c0b3151e1e3200cc83d0b2a011408b83f9008a101400c8190808b00a410f8045069e0bb200cc83d0b2a04443be88610ece210c4c5870d0ada109c0148027033e028c0058061012a12d400c87488053028c05b808f013e079c0fd80690052045c088809d13162d64386819113ca014c3c488cf0d4501a604f81ff016e01a204fc0b7052e027a034c0e905c6226c034408f811e042205bc0b70182079c0fd81ff0192028c4c585a9031e293c386878d0f1210b453f40c98b2a05cc44a81128183057c1148029808a0d3c0148922816f0d9c05b80e9021a20bc2a98230816f00a41744053950e1e22014c0b7005208a4118810905c20b7c1b78553022d00a64178177016e03a4088809d14da0a5c11185470146273406880c90052125c2a682af07f20a5c1118293056e028c02987430e9a1cb43a38703095e05ac431875080a70a5c0f382930f12028c28482b70536093c23686ab0d4618cc34b8a890e621cd42b682ad0a7a0b241ea805312ee236205bc2bb057221aa051c14d02a6028c0228227029604ca059c74d0f2e1dac39d84f30c91028e07d8146813f08a4084804502c5026638383010145023e148859480e313e403840778aa6061a038c1bb02fd018606080e701c900560008771002a155c047873513ca1c8413e80ff095a0c6403b8784802b00043b8801506321e1200ac781011e1cd42778561013e1d9406a86cb0dae1b4435086250d32005439080cf08da12bc284849f090a0e3c4c040158fea18fc2b084ef036209f425e89b9137a2adc4a7846f034a02b424589c70a7214dc038897b002a025c5158061016e0264210859b0829027e00083010ee1026608f81210f51023e00083150ee102362b387d0811700043b8408981a600f408c8b1d1219010605581b6803b0abc2a5401b8cb2) (ReplayFast.packedGroup 6 0x18cc02b802e802f002c0108019002e00fc3c2401780320084005813b0e920e140008773031e1e2402d80170e4203a43b284bb053e1e8c36586d30c7e1fd42eb8083012e01f428480ce802f002c09d80170e91003e000800e8033002c0008773154600043b9800b01d21d9c3c480190866007c3a480b909d6023200fc00b02750066006878c802f012c3c44015961e1e32007c00b15461dca006c0010ee62c3c005c78900021dcc00681b100161584007818f002e1d240d1849b0029005e0068789001612f4038400f801615843c48abb0019002e3c4800d097a09f40d8820d00021dcc007818f0016005c3a480070ab21bd40c6802d00761b0c34f8617042e079c00c8761055e024c31a812d136d006600b8749000225e200bc0010ee6003c0c781a3001a005c22b802e801700043b9800f031e003413e8789036213bc00580070ab21bd40c681670059002e0008773001a1e243a484b3000e1bd400b8041001601343b34017801a008c020802e801f00340008773001e1d24003801706321bf200bc0730f11003e3c4800d097a06c427783cb0246011a006c0010ee61e2400b872300321584006818f019e11b4257854d003e1a843fa8a8703da2484068814906021d9c54e81bf008a06a414180e2801b1e2400c80170002003403186d30bae1b4434c872309de12ec1e58a270a3e03ec0a8850501ea11ac2a38117090d003600c872300021dcc3c484bb0796035c006800f0052067450b40298ac21e242778a22801b1e2400c80d7079612ec00b800109de003401486f313d610b420d84290132158443488f9130211241418a2a80531c8c0068a170f12006406b8b58801b006400b8001001a0114030401980021dcc0a080178f12005c3a484bb00e1005e00c80170043000458c40178e9200043b98789002e00843958761079603ac013c0fb020200e409f402180021dcc3a487890b520f2c0758028802f1e340008773000e1d2403c87890b520f2c07580cf002e1b9a00cc74900321e340008773031e008c00386f508fa009c0678020804f1e240008773004e057200cc74900321d2400087730f1216a401183cb01d6033c390804f107e2342017c0070de900663c483cb01d601e40dd84ef0f0a0ddc0278adf07f600ba00bc789079603ac14e81bb0a9e13bc20082c300d60d4c31486310c5e1a3c35a86df0f7a22d43d780cb015e005c2458487068a0dec23880190b61008e0008022805f1a7434c850d0a0e17742e386910d6a0e4c02180cb071a10c432d8449078e1902016c02f0029007e3c484ef14b900362a786d30bae1b4434c86cb0fea1a842b0878909de142423684af151624843cf85210a3e036c00640198552037c0fb803714d5003e39080190ead002e25e827d09de08340dd83850dfa024403586290c5e18843de85c50f5e007c1248247015a002c0168031006a08cc0078051067a247a03cc4bb0f1101de21980c680db03d426a814480d71e9434c8934803b038400e4067822a066a032c0ff0206027a031c0d500c302f404c405f89b2144a02cc401007606d425e80ab02c220ec46f81430bd217ac21586970d1e244c2b58a0e808b0cfc022405381c203fc07b80f5026e09a428984d504490136182870c809303fc03f4047897a0302021c3d501b100fe41a808a80730064023402f80022a32012c0ab00470324386401f836211c411a82ab034a064c108824680270c5c386400b8ea2202c39540078002004c4b380070016004c00f8023004a1d24067813b15721c8a012c025000e002c009801f005228e40114029819e1c8a012c2bf024e156200fc013003e008e0c5807a803f002c0038013003e15b40848766803f000445f8001003e1b7434b8a89161e1dca00fc5090a9a167c2ce844901b6000400f84df09da03942778767067e008c0da894b0d321ad40504023961e00a200fc8d90d321ad45134017870a019409a8a0e8027002c00380010ee60184077400d8486112428e400b800e0f7c0098191001604ec0068789002e017a006c1790632002e005874900262cc400f878902f2064400383df00be2c3c28484b704fa06b44fe86b10d7a1aec31f86a10fea18cc05180db02ba0f2c14f809712f60b2405d80b9014e16f42da800d12920e7c2dd837309ea01341db401f8016001c009819107be1e2402f878d084a14241fc89290da61b542eb8691144e27f40738a7080171d240098789000e05e41ef805f0e4613242ab819100321d6414e83df00ee002c00bc78d09e6181a005c0190eb202d42648509023e006c1dd82310a8a151c23d810f021a002c04d811b01d21d9c2b680a5067e24dc37140138026000402987728027001c00b842507be03c400f805f142e2b1439383fb00461434283802509e604ec3a4838512521b4c2eb84f10ac21b2c36886d50fea180c348815708b2004a012c3fb079610942b0857d14361b443698449088e180c2eb893900720f5a011c3cb084a158401188cb0af9008e1fd83cb084a158400084f309e2138409d8749070a206c22484470ad61904292865b0c021acc35a86bb071a1f143018691121e28540b78864803f001c00b83df1612153421285610002142430383cb096a13cc27884e110361124079886512521b2c36987f50bae07b429282530ad601e40c040178f1a1ae40bc40078efa00043b98007080a)) (q (ReplayFast.packedGroup 4 0xb40818023003a00b4090800d029e008200ec023005a033c036855a8017006c011802d004e053c01380350056067c011800b0e9200b406780290ab62bcc07a8145074a136400f829b00ea1e3200dc17901d21d9c2b6800b0e920074011802d00361d8419f80a880371d24019876702f2006c26e8023012a0e143d180310d961b5c369871b0c7e1fd431985d70982020c04b803f016100c6011802d0f460214365401b803600e200ec023005a009c01b814e8017008c005855b0062010c00e403f80de031442e400b8072002c01f4043805a03dc07a812500bd00060328000803b0074000403f80a60002004c009000100ee06e800080730124000401b8036000201bc0bf000100d604f8000800b00140004031820a0002017c17b000100b60708000805304ac000402782620002011c0ff000100860ad8000803f19f4000401980ba0002008c0110001005e4098000801f2794000400d87020002005c1d70003001c37a8789001605e400c81110e9200040078059002d0006005817902221d241c28001001e005c3c4801f0a1212bc006878d0ac210b450a81bf00d213ac36586d30daa094422a87f50bae1a440ab807c803f05e4003800b004e1b9c00f8b0f0e55007e007801700aa1e2200cc759003e1d240bc800b002a003c00b8a150dae) (q (ReplayFast.packedGroup 3 0x1fd4319892103da0cb40a4800b00ae00f417883488017063c08e836e80131bd4587878d0e92002455180770ef9002646380038e920d5c00686f50802002c31387c500061e340128009059606b4391400d8e922a8c1e586f508020054094868d016d002e00084b50d1a1acc36e80010a9a142406d83cb144e14940d384f509c60a0c50688170d0204f4507400589e62602000c023000200b42ab855b01ea05141d184d500210006003817900160014011802d005e00042d48555029e04dc07b801700cd002e000800b0de90006011802d0aae156c01c80f5028a010c1d284d50002006401589cd003d002e00d800b0046) (ReplayFast.packedGroup 2 0x5e400183190f1a000400284b7000605a409d4005800a00ec3914005800200142168007021613cc04740078222000a002c0130007001c37a80090006063c3a480050f1a065c020800f0e4500160008009096a1424001818f0e920d5c2bd856109e603b40028a110d961b5c1e7826d04e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  intro h28 h30 h36 h43 h56 h58 h60 h63 h64 h92 h94 h100 h107 h122 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3923 u43 43) u107 107)
  have u67 := (R (R Z3924 u43 43) u107 107)
  have u33 := (R (R Z4087 u43 43) u107 107)
  have u97 := (R (R Z4088 u43 43) u107 107)
  have u39 := (R (R Z4116 u43 43) u107 107)
  have u103 := (R (R Z4117 u43 43) u107 107)
  have u124 := (R (R (R Z4144 u43 43) u60 60) u107 107)
  have u99 := (R (R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103) u107 107)
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z952,(R u36 Z2241 36),Z3470⟩,⟨(R u71 Z361 71),(R u56 Z1197 56),(R Z2537 u97 97),Z3752⟩,⟨(R Z572 u28 28),(R u94 Z1527 94),Z2797,Z3961⟩,⟨Z799,Z1755,(R (R (R Z3181 u30 30) u58 58) u64 64),Z4134⟩⟩,⟨⟨(R u65 Z63 65),Z1000,Z2339,Z3530⟩,⟨Z444,(R u57 Z1244 57),Z2616,Z3784⟩,⟨Z609,(R u94 Z1543 94),(R (R u56 Z2881 56) u64 64),Z3990⟩,⟨Z865,(R u101 Z1891 101),(R (R u63 Z3234 63) u64 64),Z865⟩⟩,⟨⟨Z179,Z1076,Z2374,Z3591⟩,⟨Z469,(R (R Z1309 u28 28) u30 30),(R u56 (R u36 Z2666 36) 56),Z3835⟩,⟨(R u7 Z716 7),(R u63 Z1568 63),(R u121 Z2940 121),Z4017⟩,⟨Z887,Z2011,Z3333,Z887⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u71 Z1163 71),(R Z2461 u64 64),Z3653⟩,⟨Z499,Z1381,(R u56 Z2755 56),Z3884⟩,⟨Z771,(R (R Z1630 u30 30) u64 64),(R u63 (R u57 Z3106 57) 63),Z4048⟩,⟨Z910,Z2126,Z3413,Z910⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z966 u67 67),(R (R Z2271 u100 100) u107 107),Z3500⟩,⟨(R u71 Z368 71),(R u56 Z1201 56),(R Z2565 u58 58),Z3757⟩,⟨Z577,(R u94 Z1531 94),(R u63 (R u56 Z2811 56) 63),Z3965⟩,⟨Z803,(R (R Z1760 u97 97) u100 100),(R u94 Z3188 94),(R (R Z4141 u43 43) u107 107)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1017 u92 92),Z2343,Z3563⟩,⟨Z451,(R u57 Z1251 57),(R (R Z2645 u99 99) u123 123),Z3791⟩,⟨Z626,(R u94 Z1550 94),(R u57 Z2919 57),Z3994⟩,⟨Z871,(R u37 Z1906 37),(R u124 Z3303 124),Z871⟩⟩,⟨⟨(R (R Z190 u67 67) u100 100),(R Z1102 u30 30),(R u63 Z2392 63),Z3613⟩,⟨Z477,(R (R Z1313 u30 30) u58 58),(R u124 Z2688 124),Z3868⟩,⟨(R u7 Z725 7),Z1574,(R u121 Z2944 121),(R (R Z4026 u43 43) u107 107)⟩,⟨Z895,(R u56 Z2027 56),Z3339,Z895⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u71 Z1174 71),Z2487,Z3665⟩,⟨Z525,(R (R Z1390 u92 92) u123 123),Z2762,Z3941⟩,⟨Z776,Z1641,(R u63 (R u57 Z3116 57) 63),Z4058⟩,⟨Z919,(R Z2141 u58 58),Z3433,Z919⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z977,(R u37 Z2291 37),Z3509⟩,⟨(R u1 Z398 1),Z1213,Z2583,Z3762⟩,⟨(R Z593 u92 92),(R u94 Z1535 94),(R u63 Z2824 63),Z3974⟩,⟨(R u1 Z823 1),(R u36 Z1831 36),(R Z3205 u122 122),Z4148⟩⟩,⟨⟨Z155,(R Z1022 u92 92),Z2347,Z3569⟩,⟨Z455,(R u121 Z1268 121),(R u36 Z2650 36),Z3826⟩,⟨Z652,Z1556,(R u57 Z2923 57),Z4001⟩,⟨Z877,(R u37 Z1911 37),Z3319,Z877⟩⟩,⟨⟨(R Z269 u5 5),(R u7 Z1135 7),Z2436,Z3617⟩,⟨Z481,Z1341,(R u37 Z2716 37),Z3876⟩,⟨(R u71 Z745 71),Z1590,(R u57 Z3014 57),Z4032⟩,⟨Z902,(R u56 Z2031 56),Z3375,Z902⟩⟩,⟨⟨(R u7 Z338 7),(R u56 Z1186 56),(R u57 Z2497 57),Z3707⟩,⟨Z546,Z1447,(R u56 Z2767 56),Z3945⟩,⟨Z780,Z1712,(R u121 Z3136 121),Z4070⟩,⟨Z928,(R Z2164 u122 122),Z3439,Z928⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z994 u28 28),Z2330,Z3519⟩,⟨(R u65 Z428 65),(R Z1232 u120 120),(R Z2592 u122 122),Z3778⟩,⟨(R Z598 u92 92),(R u94 Z1539 94),(R u56 Z2866 56),Z3981⟩,⟨(R u65 Z849 65),(R u36 Z1844 36),(R u63 Z3230 63),Z4160⟩⟩,⟨⟨(R u36 Z160 36),(R Z1044 u5 5),Z2367,Z3575⟩,⟨Z459,(R u121 Z1276 121),(R u36 Z2657 36),Z3830⟩,⟨Z700,(R u63 Z1562 63),(R u57 Z2927 57),Z4010⟩,⟨Z881,(R u101 Z1936 101),Z3324,Z881⟩⟩,⟨⟨(R Z296 u69 69),(R u7 Z1146 7),(R Z2456 u64 64),Z3635⟩,⟨Z488,(R Z1364 u28 28),(R u101 Z2740 101),Z3880⟩,⟨Z764,Z1614,(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),(R (R Z4042 u43 43) u107 107)⟩,⟨Z906,(R u121 Z2096 121),Z3386,Z906⟩⟩,⟨⟨(R u7 Z342 7),Z1193,(R u121 Z2519 121),Z3713⟩,⟨(R Z567 u28 28),(R Z1472 u30 30),Z2771,Z3954⟩,⟨Z791,(R u36 Z1727 36),(R u121 Z3150 121),Z4074⟩,⟨(R Z943 u3 3),Z2223,Z3449,(R Z943 u3 3)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z958,(R u124 Z2261 124),Z3477⟩,⟨(R u71 Z362 71),(R u56 Z1198 56),Z2541,Z3754⟩,⟨Z573,(R u94 Z1528 94),(R Z2803 u120 120),Z3962⟩,⟨Z800,Z1757,(R (R Z3182 u30 30) u64 64),Z4135⟩⟩,⟨⟨(R u65 Z64 65),Z1003,Z2340,Z3531⟩,⟨Z446,(R u57 Z1245 57),(R (R Z2641 u99 99) u123 123),Z3786⟩,⟨(R Z620 u5 5),(R u94 Z1544 94),(R (R u56 Z2883 56) u64 64),(R (R Z3991 u43 43) u107 107)⟩,⟨Z866,(R u101 Z1892 101),(R (R u63 Z3235 63) u64 64),Z866⟩⟩,⟨⟨Z181,Z1077,Z2375,Z3593⟩,⟨Z470,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u124 Z2675 124),Z3854⟩,⟨(R u7 Z719 7),(R u63 Z1569 63),(R u121 Z2941 121),Z4018⟩,⟨Z891,(R u36 Z2022 36),Z3334,Z891⟩⟩,⟨⟨(R u71 Z320 71),(R u71 Z1167 71),Z2477,Z3654⟩,⟨(R (R Z515 u3 3) u43 43),Z1384,(R u56 Z2757 56),Z3886⟩,⟨Z772,(R (R Z1631 u28 28) u64 64),(R u57 Z3110 57),Z4050⟩,⟨Z911,Z2135,Z3424,Z911⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R Z969 u67 67),(R u37 Z2278 37),Z3501⟩,⟨Z387,(R u56 Z1202 56),(R Z2567 u58 58),Z3758⟩,⟨Z579,(R u94 Z1532 94),(R u56 Z2813 56),Z3971⟩,⟨Z808,(R (R Z1761 u97 97) u100 100),(R u94 Z3193 94),(R (R Z4142 u43 43) u107 107)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1018 u92 92),Z2344,Z3564⟩,⟨Z452,(R u57 Z1253 57),(R (R Z2646 u99 99) u123 123),Z3792⟩,⟨Z628,(R u94 Z1551 94),(R u57 Z2920 57),Z3997⟩,⟨Z873,(R u37 Z1907 37),(R u124 Z3309 124),Z873⟩⟩,⟨⟨Z261,(R u94 Z1119 94),(R (R Z2404 u39 39) u43 43),Z3614⟩,⟨Z478,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z2696 u100 100) u120 120),Z3873⟩,⟨(R u71 Z736 71),Z1580,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4027⟩,⟨Z897,(R u56 (R u36 Z2028 36) 56),Z3341,Z897⟩⟩,⟨⟨Z334,(R u71 Z1175 71),Z2488,Z3666⟩,⟨Z531,(R (R Z1391 u92 92) u123 123),(R u56 Z2764 56),Z3942⟩,⟨Z777,(R u94 Z1647 94),(R u63 (R u57 Z3117 57) 63),Z4059⟩,⟨Z921,(R Z2142 u58 58),Z3434,Z921⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z991 u28 28),(R u37 Z2296 37),Z3510⟩,⟨(R u65 Z415 65),Z1219,(R Z2588 u122 122),Z3763⟩,⟨(R Z595 u92 92),(R u94 Z1536 94),(R (R (R Z2856 u103 103) u120 120) u127 127),Z3975⟩,⟨Z833,(R u36 Z1839 36),(R u63 Z3225 63),Z4151⟩⟩,⟨⟨(R u36 Z156 36),Z1025,Z2348,Z3570⟩,⟨Z456,(R u121 Z1270 121),Z2651,Z3827⟩,⟨Z670,(R u63 Z1557 63),(R u57 Z2924 57),Z4002⟩,⟨Z878,(R u37 Z1912 37),Z3321,Z878⟩⟩,⟨⟨(R Z272 u5 5),(R u7 Z1137 7),Z2437,Z3618⟩,⟨Z482,Z1358,Z2722,Z3877⟩,⟨(R u71 Z748 71),Z1591,(R u124 Z3095 124),Z4034⟩,⟨Z903,Z2064,Z3382,Z903⟩⟩,⟨⟨(R u7 Z339 7),Z1187,(R u57 Z2499 57),Z3708⟩,⟨Z547,(R Z1468 u30 30),(R u56 Z2768 56),Z3951⟩,⟨Z785,(R u36 Z1723 36),(R u121 Z3137 121),(R (R Z4071 u43 43) u107 107)⟩,⟨Z935,(R Z2166 u122 122),Z3443,Z935⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z995 u28 28),Z2332,Z3521⟩,⟨Z436,Z1235,(R Z2593 u122 122),Z3780⟩,⟨Z599,(R u94 Z1540 94),(R u56 Z2869 56),Z3982⟩,⟨(R u65 Z851 65),(R u37 Z1875 37),(R u63 Z3231 63),(R u65 Z851 65)⟩⟩,⟨⟨(R u36 Z161 36),(R Z1046 u5 5),Z2368,Z3577⟩,⟨Z460,(R u121 Z1277 121),(R u56 (R u36 Z2659 36) 56),Z3831⟩,⟨(R u7 Z710 7),(R u63 Z1563 63),(R u57 Z2928 57),Z4011⟩,⟨Z882,(R u101 Z1937 101),Z3325,Z882⟩⟩,⟨⟨(R u7 Z304 7),(R u7 Z1148 7),(R Z2458 u64 64),Z3644⟩,⟨Z491,(R Z1365 u28 28),(R u101 Z2742 101),Z3881⟩,⟨Z768,(R (R Z1627 u28 28) u30 30),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),Z4043⟩,⟨Z907,(R u121 Z2100 121),Z3390,Z907⟩⟩,⟨⟨(R u7 Z343 7),Z1194,(R u121 Z2523 121),Z3715⟩,⟨(R Z569 u28 28),(R u94 Z1475 94),Z2772,Z3955⟩,⟨Z795,(R u36 Z1728 36),Z3158,Z4077⟩,⟨Z945,(R u36 Z2234 36),Z3452,Z945⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z961,(R u124 Z2265 124),Z3488⟩,⟨(R u71 Z366 71),Z1199,(R Z2562 u58 58),Z3755⟩,⟨Z574,(R u94 Z1529 94),Z2806,Z3963⟩,⟨Z801,Z1758,(R (R Z3183 u30 30) u58 58),Z4138⟩⟩,⟨⟨(R u65 Z65 65),Z1006,Z2341,Z3534⟩,⟨Z447,(R u57 Z1248 57),(R Z2642 u123 123),Z3787⟩,⟨(R Z621 u5 5),(R u94 Z1545 94),(R (R u56 Z2884 56) u64 64),Z3992⟩,⟨Z868,(R u101 Z1901 101),(R (R u63 Z3236 63) u64 64),Z868⟩⟩,⟨⟨Z184,Z1080,Z2382,Z3596⟩,⟨Z472,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2677,Z3861⟩,⟨(R u7 Z720 7),(R u63 Z1571 63),(R u121 Z2942 121),Z4019⟩,⟨Z892,(R u56 (R u36 Z2023 36) 56),Z3335,Z892⟩⟩,⟨⟨(R u71 Z321 71),(R u71 Z1169 71),Z2483,Z3658⟩,⟨(R (R Z519 u3 3) u43 43),(R Z1388 u92 92),Z2758,Z3939⟩,⟨Z774,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u57 Z3111 57),Z4056⟩,⟨Z913,(R Z2138 u58 58),Z3425,Z913⟩⟩⟩,⟨⟨⟨Z35,Z970,(R u37 Z2285 37),Z3503⟩,⟨(R u1 Z389 1),Z1203,Z2568,Z3759⟩,⟨Z581,(R u94 Z1533 94),(R u63 (R u56 Z2815 56) 63),(R (R Z3972 u43 43) u107 107)⟩,⟨(R u1 Z814 1),(R (R (R (R Z1791 u3 3) u33 33) u39 39) u43 43),(R u94 Z3199 94),(R (R Z4145 u43 43) u107 107)⟩⟩,⟨⟨Z87,(R Z1020 u92 92),Z2345,Z3566⟩,⟨Z453,(R u57 Z1254 57),Z2647,Z3801⟩,⟨(R Z647 u69 69),Z1553,(R u57 Z2921 57),Z3999⟩,⟨Z875,(R u37 Z1908 37),(R (R Z3314 u120 120) u127 127),Z875⟩⟩,⟨⟨Z263,Z1125,(R (R (R Z2434 u103 103) u107 107) u127 127),Z3615⟩,⟨Z479,(R u94 Z1331 94),(R u37 Z2703 37),Z3874⟩,⟨(R u71 Z739 71),Z1584,(R u63 (R u57 Z3010 57) 63),Z4028⟩,⟨Z899,(R u36 Z2029 36),Z3353,Z899⟩⟩,⟨⟨(R u7 Z335 7),Z1182,(R u57 Z2490 57),Z3670⟩,⟨(R (R Z541 u67 67) u107 107),(R (R Z1392 u92 92) u123 123),(R u56 Z2765 56),Z3943⟩,⟨Z778,(R u94 Z1648 94),(R u63 (R u57 Z3118 57) 63),Z4060⟩,⟨Z922,(R Z2143 u58 58),Z3436,Z922⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z992 u28 28),Z2299,Z3512⟩,⟨(R u65 Z421 65),Z1220,(R Z2589 u122 122),Z3764⟩,⟨(R Z596 u92 92),(R u94 Z1537 94),(R u56 Z2860 56),Z3978⟩,⟨(R u65 Z840 65),(R u36 Z1842 36),(R u63 Z3228 63),Z4153⟩⟩,⟨⟨Z158,Z1028,Z2351,Z3572⟩,⟨Z457,(R u121 Z1271 121),(R u56 (R u36 Z2653 36) 56),Z3828⟩,⟨(R Z675 u30 30),Z1559,(R u57 Z2925 57),Z4008⟩,⟨Z879,(R u37 Z1913 37),Z3322,Z879⟩⟩,⟨⟨Z284,(R u7 Z1139 7),Z2440,Z3619⟩,⟨Z483,(R Z1362 u28 28),(R u101 Z2729 101),Z3878⟩,⟨Z758,(R Z1603 u127 127),(R u124 (R (R Z3099 u122 122) u123 123) 124),Z4035⟩,⟨Z904,(R u57 Z2070 57),Z3384,Z904⟩⟩,⟨⟨(R u7 Z340 7),(R u56 Z1189 56),(R u57 Z2503 57),Z3710⟩,⟨Z553,(R Z1469 u30 30),(R u56 Z2769 56),(R (R Z3952 u43 43) u107 107)⟩,⟨Z788,(R u36 Z1724 36),(R u121 Z3138 121),Z4072⟩,⟨(R Z938 u3 3),(R Z2167 u122 122),Z3445,(R Z938 u3 3)⟩⟩⟩,⟨⟨⟨Z61,(R Z996 u28 28),Z2333,Z3524⟩,⟨Z440,(R u57 Z1239 57),Z2594,Z3782⟩,⟨Z602,(R u94 Z1541 94),(R u56 Z2875 56),Z3983⟩,⟨Z859,(R u37 Z1885 37),(R (R u63 Z3232 63) u64 64),Z859⟩⟩,⟨⟨(R Z162 u3 3),(R Z1049 u5 5),Z2369,Z3579⟩,⟨Z461,(R u121 Z1279 121),(R u56 Z2660 56),Z3832⟩,⟨(R u7 Z713 7),Z1565,(R (R u57 Z2929 57) u58 58),Z4012⟩,⟨Z884,(R u101 Z1938 101),Z3327,Z884⟩⟩,⟨⟨(R u7 Z305 7),(R u7 Z1149 7),(R Z2459 u64 64),Z3645⟩,⟨Z493,(R Z1366 u28 28),Z2753,Z3882⟩,⟨Z769,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u124 (R (R Z3104 u92 92) u122 122) 124),Z4044⟩,⟨Z908,(R (R Z2112 u97 97) u107 107),Z3395,Z908⟩⟩,⟨⟨(R u7 Z344 7),(R u56 Z1195 56),(R u121 Z2525 121),Z3733⟩,⟨(R Z570 u28 28),(R u94 Z1477 94),Z2784,Z3958⟩,⟨Z796,Z1732,(R (R Z3179 u58 58) u64 64),(R (R Z4132 u43 43) u107 107)⟩,⟨Z947,Z2236,Z3458,Z947⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z964 u67 67),(R u124 Z2268 124),Z3495⟩,⟨(R u71 Z367 71),(R u56 Z1200 56),(R Z2563 u58 58),Z3756⟩,⟨Z576,(R u94 Z1530 94),(R u63 (R u56 Z2808 56) 63),Z3964⟩,⟨Z802,(R (R Z1759 u97 97) u100 100),(R (R (R Z3184 u30 30) u58 58) u64 64),(R (R Z4140 u43 43) u107 107)⟩⟩,⟨⟨(R u65 Z69 65),Z1012,Z2342,Z3545⟩,⟨Z450,(R u57 Z1250 57),(R (R Z2644 u99 99) u123 123),Z3789⟩,⟨(R Z625 u5 5),(R u94 Z1546 94),(R (R u56 Z2885 56) u64 64),Z3993⟩,⟨Z869,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u124 Z3302 124),Z869⟩⟩,⟨⟨(R (R Z189 u67 67) u100 100),(R Z1098 u30 30),(R u63 Z2385 63),Z3610⟩,⟨Z476,(R (R Z1312 u28 28) u58 58),(R u124 Z2682 124),Z3866⟩,⟨(R u7 Z723 7),(R u63 Z1572 63),(R u121 Z2943 121),Z4025⟩,⟨Z894,(R u56 Z2025 56),Z3337,Z894⟩⟩,⟨⟨(R u71 Z330 71),(R u71 Z1172 71),Z2484,Z3663⟩,⟨Z522,(R (R Z1389 u92 92) u123 123),Z2760,Z3940⟩,⟨Z775,(R u94 Z1636 94),(R u57 Z3112 57),(R (R Z4057 u43 43) u107 107)⟩,⟨Z917,(R Z2140 u58 58),Z3427,Z917⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z971,(R u37 Z2287 37),Z3505⟩,⟨(R u1 Z395 1),Z1209,Z2570,Z3760⟩,⟨Z587,(R u94 Z1534 94),(R u63 Z2817 63),Z3973⟩,⟨(R u1 Z817 1),(R u36 Z1819 36),(R u94 Z3200 94),Z4147⟩⟩,⟨⟨Z141,(R Z1021 u92 92),Z2346,Z3568⟩,⟨Z454,(R u121 Z1265 121),(R u56 Z2648 56),Z3823⟩,⟨(R Z651 u69 69),Z1554,(R u57 Z2922 57),Z4000⟩,⟨Z876,(R u37 Z1909 37),Z3317,Z876⟩⟩,⟨⟨Z264,(R u7 Z1132 7),Z2435,Z3616⟩,⟨Z480,(R (R Z1338 u92 92) u122 122),(R u37 Z2710 37),Z3875⟩,⟨(R u71 Z742 71),Z1585,(R u63 (R u57 Z3012 57) 63),Z4029⟩,⟨Z901,(R u56 (R u36 Z2030 36) 56),Z3372,Z901⟩⟩,⟨⟨(R u7 Z337 7),Z1184,(R u57 Z2493 57),Z3677⟩,⟨(R (R Z545 u67 67) u107 107),(R Z1393 u123 123),(R u56 Z2766 56),Z3944⟩,⟨Z779,(R Z1657 u92 92),(R u57 Z3123 57),Z4063⟩,⟨Z926,Z2145,Z3437,Z926⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z993,Z2329,Z3515⟩,⟨(R u65 Z424 65),Z1225,(R Z2591 u122 122),Z3776⟩,⟨(R Z597 u92 92),(R u94 Z1538 94),(R u56 Z2862 56),Z3980⟩,⟨(R u65 Z845 65),(R u36 Z1843 36),(R u63 Z3229 63),Z4156⟩⟩,⟨⟨(R u36 Z159 36),Z1032,Z2365,Z3574⟩,⟨Z458,(R u121 Z1274 121),(R u56 Z2654 56),Z3829⟩,⟨(R Z678 u30 30),(R u63 Z1560 63),(R u57 Z2926 57),(R (R Z4009 u43 43) u107 107)⟩,⟨Z880,Z1931,Z3323,Z880⟩⟩,⟨⟨Z290,(R u7 Z1145 7),Z2444,Z3620⟩,⟨Z486,(R Z1363 u28 28),(R u101 Z2738 101),Z3879⟩,⟨Z761,Z1606,(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124),Z4041⟩,⟨Z905,(R u57 Z2074 57),Z3385,Z905⟩⟩,⟨⟨(R u7 Z341 7),(R u56 Z1191 56),(R u121 Z2516 121),Z3712⟩,⟨Z557,(R Z1470 u30 30),Z2770,Z3953⟩,⟨Z790,(R u36 Z1726 36),(R u121 Z3149 121),Z4073⟩,⟨(R Z940 u3 3),(R Z2169 u122 122),Z3446,(R Z940 u3 3)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z999,Z2335,Z3528⟩,⟨Z443,(R u57 Z1242 57),Z2615,Z3783⟩,⟨Z605,(R u94 Z1542 94),(R (R u56 Z2880 56) u64 64),Z3984⟩,⟨Z864,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R u63 Z3233 63) u64 64),Z864⟩⟩,⟨⟨Z178,(R Z1072 u69 69),Z2371,Z3589⟩,⟨Z467,Z1288,(R u36 Z2663 36),Z3833⟩,⟨(R u7 Z714 7),(R u63 Z1566 63),(R u121 Z2939 121),Z4015⟩,⟨Z885,Z1957,Z3328,Z885⟩⟩,⟨⟨(R u7 Z314 7),(R u71 Z1161 71),(R Z2460 u64 64),Z3651⟩,⟨Z496,Z1378,(R u56 Z2754 56),Z3883⟩,⟨Z770,(R (R (R Z1629 u28 28) u30 30) u64 64),Z3105,Z4045⟩,⟨Z909,Z2117,Z3397,Z909⟩⟩,⟨⟨Z360,Z1196,(R u121 Z2529 121),Z3746⟩,⟨(R Z571 u28 28),Z1499,Z2796,Z3960⟩,⟨Z797,(R Z1737 u33 33),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4133⟩,⟨Z948,(R u36 Z2238 36),Z3469,Z948⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
