import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2487148 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3227973) (lf 286739) (lf 286739)) (lf 123705863905425) (lf 125908377215173) (lf 15504007331)) (node (node (lf 3288473613) (lf 3359091) (lf 3288473613) (lf 3288473613)) (lf 11879637129) (lf 13758931085) (lf 68726792233005)) (node (lf 7822230220957885309074) (lf 1450157) (lf 123709622509781) (lf 16577781975)) (node (lf 981886983952629915) (lf 106115557187741) (lf 139103053652125) (lf 3211529))) (node (node (node (lf 10000343173) (lf 3244369) (lf 10000343173) (lf 10000343173)) (lf 12013838499) (lf 15436792007) (lf 130307497681061)) (node (node (lf 11879587985) (lf 3408255) (lf 11879587985) (lf 11879587985)) (lf 102816082649251) (lf 14027399313) (lf 130307497500845)) (node (lf 118207768879251) (lf 12282405043) (lf 6376104027) (lf 16980598971)) (node (lf 121506572181645) (lf 139100905971869) (lf 140202833862875) (lf 3408153))) (node (node (node (lf 110510650499205) (lf 3277149) (lf 110510650499205) (lf 110510650499205)) (lf 11611185315) (lf 110514274869385) (lf 127008828350631)) (node (node (lf 1220629) (lf 116560312827956) (lf 1220629) (lf 1220629)) (lf 103915728511141) (lf 1744981) (lf 1144045712696983726)) (node (lf 1261021641035644936) (lf 103915996995749) (lf 68725987057755) (lf 139105000063164)) (node (lf 14966579355) (lf 3959873583) (lf 12986944728738600452128) (lf 3522851))) (node (node (node (lf 95118293082253) (lf 3457381) (lf 95118293082253) (lf 95118293082253)) (lf 30239724199971) (lf 15705260236) (lf 109412288176133265261609002)) (node (node (lf 99516071190675) (lf 1835104) (lf 99516071190675) (lf 99516071190675)) (lf 11879702695) (lf 1761367) (lf 679987)) (node (lf 32437673631771) (lf 135252212596886) (lf 105181121531399715726917660) (lf 3187075)) (node (lf 53330676293657) (lf 12953452704) (lf 8302034753247350751392) (lf 3359031)))) (node (node (node (node (lf 1335443) (lf 3424585) (lf 1335443) (lf 1335443)) (lf 8264866511433774596240) (lf 117111747289221) (lf 57731139264581)) (node (node (lf 5435957257) (lf 3449251) (lf 5435957257) (lf 5435957257)) (lf 96768164659336) (lf 8707854109071898083468) (lf 15906726061)) (node (lf 30238247673875) (lf 12953460881) (lf 123709622509721) (lf 8523849851)) (node (lf 51129505521677) (lf 139100906021045) (lf 9298154428528259072156) (lf 3244303))) (node (node (node (lf 11074117765) (lf 3424597) (lf 11074117765) (lf 11074117765)) (lf 15235080355) (lf 40136939708425) (lf 129757741858980)) (node (node (lf 1204243) (lf 116558433779736) (lf 1204243) (lf 1204243)) (lf 1053937981860438178) (lf 5839167571) (lf 69826438324327)) (node (lf 100615985488019) (lf 12550856883) (lf 6376087579) (lf 16846250171)) (node (lf 8117414157133615939724) (lf 9298023808194401632412) (lf 140202833862815) (lf 3522841))) (node (node (node (lf 10268844169) (lf 3318163) (lf 10268844169) (lf 10268844169)) (lf 125906229436579) (lf 114912455598217) (lf 135805189808295)) (node (node (lf 29139004465171) (lf 117659958689846) (lf 29139004465171) (lf 29139004465171)) (lf 8707709976289488486564) (lf 1531274456545771540) (lf 15906513073)) (node (lf 84122774184073) (lf 103366241173652) (lf 68725718605853) (lf 2089087)) (node (lf 18144022470681) (lf 8523309087) (lf 1585320401323032608) (lf 3195179))) (node (node (node (lf 918820095555379332) (lf 3408231) (lf 918820095555379332) (lf 918820095555379332)) (lf 1324114368627269666) (lf 5436448781) (lf 15906726059)) (node (node (lf 117110136283283) (lf 2080894) (lf 117110136283283) (lf 117110136283283)) (lf 16040452263) (lf 1540282755446259734) (lf 2023635)) (node (lf 10404369013426501148690) (lf 1531963) (lf 139103053766869) (lf 3260675)) (node (lf 106113677910173) (lf 55530505183301) (lf 1013430876934635680) (lf 3522871)))) (node (node (node (node (lf 1409359877) (lf 3195211) (lf 1409359877) (lf 1409359877)) (lf 8265006124671490523280) (lf 1026932878649892996) (lf 59930430971941)) (node (node (lf 82209907429036952849055752) (lf 3391869) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 58827026571307) (lf 1513254010118275088) (lf 16980484325)) (node (lf 47832447000599) (lf 1466419) (lf 119311307448473) (lf 8523833451)) (node (lf 10478164980977407000588) (lf 106115557138605) (lf 69825498701911) (lf 3457297))) (node (node (node (lf 13221798021) (lf 3359063) (lf 13221798021) (lf 13221798021)) (lf 29140078338083) (lf 44535120437257) (lf 129757741613220)) (node (node (lf 3422740499) (lf 123155772080156) (lf 3422740499) (lf 3422740499)) (lf 59926672416805) (lf 5839151123) (lf 16040943847)) (node (lf 819742003801809042) (lf 12550824083) (lf 14832853203) (lf 1711436586065690716)) (node (lf 2080595991) (lf 4362559535) (lf 140202699579551) (lf 3277083))) (node (node (node (lf 900803498022609028) (lf 3440993) (lf 900803498022609028) (lf 900803498022609028)) (lf 12148056197) (lf 936859236700815496) (lf 1108012517094375590)) (node (node (lf 46731190542357) (lf 1523770) (lf 46731190542357) (lf 46731190542357)) (lf 8707709976289488437388) (lf 119311307530437) (lf 130857723101360)) (node (lf 88520954912905) (lf 1499191) (lf 68725987057741) (lf 140204578824415)) (node (lf 18143888220177) (lf 11732696716321784971294) (lf 123710025179345) (lf 3178801))) (node (node (node (lf 148437157003280) (lf 3539303) (lf 148437157003280) (lf 148437157003280)) (lf 12282355879) (lf 7315628109) (lf 9224444023324234498218)) (node (lf 99516071190661) (lf 1369121227842879504) (lf 122610110881943) (lf 2056371)) (node (lf 102814874558611) (lf 846779546229620890) (lf 139103322218709) (lf 3350935)) (node (lf 123708011454623) (lf 55531042086981) (lf 6778806307) (lf 3350935)))) (node (node (node (node (lf 4630618117) (lf 3342667) (lf 4630618117) (lf 4630618117)) (lf 6644129827) (lf 179226167279687) (lf 13134568226422340206628)) (node (node (lf 14026940557) (lf 3506557) (lf 14026940557) (lf 14026940557)) (lf 10994736881380318601250) (lf 15101206733) (lf 16980484269)) (node (lf 10256777031044749778962) (lf 3557187603) (lf 977398781112287384) (lf 8255135803)) (node (lf 121506572230805) (lf 139101174472877) (lf 69825364418591) (lf 3227927))) (node (node (node (lf 40133852274697) (lf 3490135) (lf 40133852274697) (lf 40133852274697)) (lf 55528894341157) (lf 12101424440460528091144) (lf 13208337187768711561254)) (node (node (lf 10403111059) (lf 123156845821996) (lf 10403111059) (lf 10403111059)) (lf 11068532857727317475340) (lf 14295916691) (lf 17114718383)) (node (lf 1253401) (lf 169328347856916) (lf 14967070875) (lf 208915598770268)) (node (lf 10805829787) (lf 4362526751) (lf 1843297) (lf 3522845))) (node (node (node (lf 42334217805837) (lf 3539297) (lf 42334217805837) (lf 42334217805837)) (lf 125906229502117) (lf 181426532859980) (lf 7449976939)) (node (node (lf 46732801187861) (lf 1736788) (lf 46732801187861) (lf 46732801187861)) (lf 385067) (lf 990910679573217428) (lf 1007699)) (node (lf 972861642219094152) (lf 100617327796375) (lf 51132995575837) (lf 140204511707358)) (node (lf 53328528777233) (lf 106115489988768) (lf 123709890961569) (lf 3424565))) (node (node (node (lf 11678236816) (lf 3285391) (lf 11678236816) (lf 11678236816)) (lf 127005875364007) (lf 14832771277) (lf 68726792478765)) (node (lf 117108525670533) (lf 1450159) (lf 9076798002144061571222) (lf 1126035161941164210)) (node (lf 120407194820755) (lf 9224218816401005428890) (lf 139103322218653) (lf 3514795)) (node (lf 106113677893777) (lf 11953940565911115702276) (lf 15504023779) (lf 3522881))))) (node (node (node (node (node (lf 141839281831940) (lf 3227975) (lf 141839281831940) (lf 141839281831940)) (lf 123708011454617) (lf 117111478853765) (lf 15772442787)) (node (node (lf 5435957261) (lf 3391859) (lf 5435957261) (lf 5435957261)) (lf 11879620745) (lf 15906611405) (lf 13429720636300764741676)) (node (lf 7822230220957683957892) (lf 106114751766673) (lf 119311441764553) (lf 16577781943)) (node (lf 981886983952621714) (lf 139101174472891) (lf 9298167940976811344076) (lf 3195149))) (node (node (node (lf 11074084997) (lf 3277139) (lf 11074084997) (lf 11074084997)) (lf 15235063971) (lf 1646665) (lf 125909316706469)) (node (node (lf 14027071633) (lf 3441023) (lf 14027071633) (lf 14027071633)) (lf 129205167055019) (lf 15101206673) (lf 139104127393965)) (node (lf 100615985504407) (lf 12550840499) (lf 6241869907) (lf 17114816747)) (node (lf 6936696433977169445004) (lf 139100905906333) (lf 123710025195679) (lf 3424537))) (node (node (node (lf 10268778629) (lf 3162463) (lf 10268778629) (lf 10268778629)) (lf 12148056227) (lf 119311039013063) (lf 135805726941383)) (node (node (lf 15944596496403) (lf 117659824472116) (lf 15944596496403) (lf 15944596496403)) (lf 130304812916909) (lf 46734814781461) (lf 16040960209)) (node (lf 1261025489527685128) (lf 99517816152213) (lf 53332555816989) (lf 139104999932092)) (node (lf 14966579351) (lf 3959873567) (lf 1585320401457348640) (lf 3178789))) (node (node (node (lf 112710479126669) (lf 3506533) (lf 112710479126669) (lf 112710479126669)) (lf 56628540137507) (lf 1679437) (lf 16040960235)) (node (node (lf 117108257235091) (lf 1867876) (lf 117108257235091) (lf 117108257235091)) (lf 16040468655) (lf 1540282755446358086) (lf 1666398938913718322)) (node (lf 32437539397651) (lf 1107986125593821334) (lf 123709890978005) (lf 3195139)) (node (lf 53330676293649) (lf 106115489988768) (lf 1013431976714764448) (lf 3408183)))) (node (node (node (node (lf 10872832132) (lf 3457353) (lf 10872832132) (lf 10872832132)) (lf 8265006124671624773784) (lf 125907840311429) (lf 59930162520133)) (node (node (lf 3288604689) (lf 3187075) (lf 3288604689) (lf 3288604689)) (lf 11141415048) (lf 1712209) (lf 139104127639781)) (node (lf 47830433718291) (lf 1581233) (lf 119311441666201) (lf 8389615723)) (node (lf 10477894764999764770828) (lf 103916399599773) (lf 1826911) (lf 3260687))) (node (node (node (lf 13221601413) (lf 3473749) (lf 13221601413) (lf 13221601413)) (lf 15235113123) (lf 44535120453641) (lf 1062975421309026468)) (node (node (lf 1543675923) (lf 1245208) (lf 1543675923) (lf 1543675923)) (lf 1053944579064422562) (lf 6107603027) (lf 69826438291503)) (node (lf 118208171532435) (lf 12282388643) (lf 6107586587) (lf 16846119099)) (node (lf 8117414155484147122316) (lf 9298010295745849426076) (lf 140202699612375) (lf 3162395))) (node (node (node (lf 110511187435657) (lf 3342687) (lf 110511187435657) (lf 110511187435657)) (lf 12148121765) (lf 119310502109321) (lf 1108016365720846534)) (node (node (lf 46732801122323) (lf 1490998) (lf 46732801122323) (lf 46732801122323)) (lf 8707655931444491223180) (lf 1531270608053633044) (lf 15973843152)) (node (lf 119307280507029) (lf 99517749035156) (lf 53332555767885) (lf 69827243663455)) (node (lf 35736342749213) (lf 8523276335) (lf 123710025212121) (lf 3309867))) (node (node (node (lf 918828891648401540) (lf 3424615) (lf 918828891648401540) (lf 918828891648401540)) (lf 11745419427) (lf 6241755205) (lf 16040943843)) (node (node (lf 86321931657349) (lf 139654889193596) (lf 86321931657349) (lf 86321931657349)) (lf 1450033) (lf 12617996332616565440534) (lf 2023603)) (node (lf 87421711769747) (lf 11585104749883086422042) (lf 121510733455517) (lf 3285391)) (node (lf 123705863954589) (lf 55531042054213) (lf 1859683) (lf 3359035)))) (node (node (node (node (lf 2483101701) (lf 3244363) (lf 2483101701) (lf 2483101701)) (lf 1335331) (lf 1026937276964839556) (lf 57731139018789)) (node (node (lf 9731940489) (lf 3416479) (lf 9731940489) (lf 9731940489)) (lf 32438613270563) (lf 1513262256791060496) (lf 15906676941)) (node (lf 47832446984211) (lf 3691421747) (lf 123709622395033) (lf 8523833435)) (node (lf 10478164982626875768844) (lf 106115557138589) (lf 53332690001951) (lf 3178773))) (node (node (node (lf 7231862348606289805445) (lf 3408215) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 55528357404707) (lf 57729259970569) (lf 1892455)) (node (node (lf 10134659219) (lf 1277980) (lf 10134659219) (lf 10134659219)) (lf 59926672416781) (lf 12470404365078758055954) (lf 17114718443)) (node (lf 963857191877664914) (lf 6863008549520194945170) (lf 16846135515) (lf 208915598884972)) (node (lf 253979) (lf 4362559519) (lf 1008928926708973726) (lf 3326235))) (node (node (node (lf 1155085) (lf 3473761) (lf 1155085) (lf 1155085)) (lf 15369412773) (lf 972888033719779464) (lf 1108016365720617126)) (node (node (lf 29138736029701) (lf 138550948364346) (lf 29138736029701) (lf 29138736029701)) (lf 3288719399) (lf 121510599237829) (lf 15973613744)) (node (lf 720660063086346376) (lf 3691405351) (lf 53332555702301) (lf 1148555360443678942)) (node (lf 35736342732825) (lf 1581121) (lf 123710025179297) (lf 3244337))) (node (node (node (lf 1302673) (lf 3359083) (lf 1302673) (lf 1302673)) (lf 15503581351) (lf 7315496973) (lf 1941613)) (node (lf 117108257235077) (lf 11879702701) (lf 119311441649815) (lf 1859795)) (node (lf 120407060603027) (lf 1126003273486450858) (lf 123709890928797) (lf 3416479)) (node (lf 88521223381137) (lf 55531042021381) (lf 7181492323) (lf 3375425)))) (node (node (node (node (lf 2483200005) (lf 3457357) (lf 2483200005) (lf 2483200005)) (lf 87650737709102135901454371) (lf 127008023060679) (lf 13134550210374361710628)) (node (node (lf 10805715081) (lf 3539325) (lf 10805715081) (lf 10805715081)) (lf 102816082665643) (lf 14027432081) (lf 15906480301)) (node (lf 10256777044239291965458) (lf 3959873587) (lf 1008925627905540248) (lf 17114833147)) (node (lf 103914386186381) (lf 139101174472861) (lf 12913288357932669026334) (lf 3277079))) (node (node (node (lf 1188963496839159812) (lf 3539287) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 55528357404677) (lf 12101532526851584983048) (lf 13208364209366475784230)) (node (node (lf 12013723795) (lf 1409068) (lf 12013723795) (lf 12013723795)) (lf 11068532859376786243596) (lf 14698602707) (lf 140203773485287)) (node (lf 10330320810210796666888) (lf 1387137825643986964) (lf 9224371956933029675162) (lf 139105067180221)) (node (lf 10805829783) (lf 8523358263) (lf 53332690051105) (lf 3178785))) (node (node (node (lf 9887797121270329483268) (lf 3375461) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 125906229436549) (lf 1794253) (lf 7315742819)) (node (node (lf 46732801122309) (lf 138552693194836) (lf 46732801122309) (lf 46732801122309)) (lf 385063) (lf 972894631594852500) (lf 1007667)) (node (lf 972865490711134344) (lf 135801968320663) (lf 68725718556701) (lf 140204243271902)) (node (lf 53330676293661) (lf 12953551024) (lf 123709890896033) (lf 3473717))) (node (node (node (lf 1187857) (lf 3309935) (lf 1187857) (lf 1187857)) (lf 1035927981531652258) (lf 15906513101) (lf 68726792429645)) (node (lf 117110136348821) (lf 12953460911) (lf 9076770979996205891734) (lf 17114783975)) (node (lf 120409073901723) (lf 1126002723126591642) (lf 139103053717709) (lf 3522821)) (node (lf 123705863938193) (lf 117111747322053) (lf 15772459235) (lf 3547567))))) (node (node (node (node (node (lf 1204357) (lf 3375433) (lf 1204357) (lf 1204357)) (lf 123708011454609) (lf 125907571875973) (lf 1053968771944571042)) (node (node (lf 2214731785) (lf 3506547) (lf 2214731785) (lf 2214731785)) (lf 96768164659336) (lf 14832738445) (lf 15906726117)) (node (lf 7822230220957885309060) (lf 12953460909) (lf 119311441764505) (lf 16577650871)) (node (lf 1286173) (lf 103916399665325) (lf 8265136760400524181660) (lf 3162383))) (node (node (node (lf 13221568645) (lf 3375445) (lf 13221568645) (lf 13221568645)) (lf 11476983971) (lf 44535120453701) (lf 130307497435301)) (node (node (lf 14027202705) (lf 3506559) (lf 14027202705) (lf 14027202705)) (lf 129205167022243) (lf 1008921229187940496) (lf 9298226494919463764140)) (node (lf 118208171548823) (lf 12148170915) (lf 6241869851) (lf 17114816731)) (node (lf 8117288054694580748428) (lf 7084401006900703232156) (lf 140202833862871) (lf 3473689))) (node (node (node (lf 110511187370117) (lf 3211615) (lf 110511187370117) (lf 110511187370117)) (lf 15369281699) (lf 114912455614601) (lf 135805726941351)) (node (node (lf 29138736029715) (lf 1474612) (lf 29138736029715) (lf 29138736029715)) (lf 130304812884133) (lf 51132995510293) (lf 16040960177)) (node (lf 1261025489527668744) (lf 103915996881045) (lf 68725718605909) (lf 1139548160517701820)) (node (lf 999887088878043286) (lf 8523309111) (lf 12986944728738600452128) (lf 3260711))) (node (node (node (lf 95118293049477) (lf 3539301) (lf 95118293049477) (lf 95118293049477)) (lf 56628540203047) (lf 5436448837) (lf 15906726115)) (node (node (lf 99516339626131) (lf 1884262) (lf 99516339626131) (lf 99516339626131)) (lf 11745452199) (lf 1540282755446358038) (lf 2056439)) (node (lf 50031738724379) (lf 135252212498582) (lf 139103322218715) (lf 3227907)) (node (lf 87046201075363972919820304) (lf 1613893) (lf 1013431976714698912) (lf 3473719)))) (node (node (node (node (lf 1089541) (lf 3490121) (lf 1089541) (lf 1089541)) (lf 8265006124671624773776) (lf 125908377182341) (lf 59930162520101)) (node (node (lf 5436088337) (lf 3219847) (lf 5436088337) (lf 5436088337)) (lf 11812520072) (lf 53331750395977) (lf 130307900350637)) (node (lf 30238650343447) (lf 1450129) (lf 123709622493385) (lf 8389615707)) (node (lf 10478164982626875818004) (lf 139100906021037) (lf 53332690034775) (lf 3293455))) (node (node (node (lf 11074183301) (lf 3490133) (lf 11074183301) (lf 11074183301)) (lf 8338730055520019054755) (lf 57729259986953) (lf 125909249589412)) (node (node (lf 5570207763) (lf 138548666662936) (lf 5570207763) (lf 5570207763)) (lf 1417261) (lf 5704933395) (lf 1648378493627318318)) (node (lf 118209782145171) (lf 12282388627) (lf 104576584825608357357961242) (lf 2072701)) (node (lf 8117414157133615890572) (lf 9298023808193998979228) (lf 122610245099679) (lf 3195163))) (node (node (node (lf 13490069641) (lf 3375457) (lf 13490069641) (lf 13490069641)) (lf 11611185285) (lf 119311039013001) (lf 1108016365720846502)) (node (node (lf 15944596496389) (lf 138550679928886) (lf 15944596496389) (lf 15944596496389)) (lf 8707709976289488486540) (lf 12544200348022960848916) (lf 15973843120)) (node (lf 88520954929289) (lf 846776247694688404) (lf 68725987057749) (lf 8523735135)) (node (lf 35736342749209) (lf 8523276319) (lf 123710025212113) (lf 3457325))) (node (node (node (lf 918828892453707908) (lf 3457383) (lf 918828892453707908) (lf 918828892453707908)) (lf 12282290339) (lf 7315497029) (lf 16040943787)) (node (lf 99516339658901) (lf 35737416622125) (lf 122610110882003) (lf 2056419)) (node (lf 102815008792731) (lf 102816351084699) (lf 139103053766813) (lf 3293443)) (node (lf 106113677910169) (lf 46734143692805) (lf 6913040483) (lf 3244351)))) (node (node (node (node (lf 4630585349) (lf 3260747) (lf 4630585349) (lf 4630585349)) (lf 2617548835) (lf 1630279) (lf 59930162274341)) (node (node (lf 10805715085) (lf 3441021) (lf 10805715085) (lf 10805715085)) (lf 58826892337187) (lf 123709085556937) (lf 15906676909)) (node (lf 47832447049751) (lf 3959857203) (lf 1008925627905638600) (lf 8523833403)) (node (lf 103914654638235) (lf 139101174472885) (lf 69825498701855) (lf 3227925))) (node (node (node (lf 1122313) (lf 3424599) (lf 1122313) (lf 1122313)) (lf 55528894275619) (lf 57729796874249) (lf 13208364209916567371846)) (node (node (lf 10403094675) (lf 105564659515436) (lf 10403094675) (lf 10403094675)) (lf 11068262641749675245580) (lf 14430150867) (lf 17114718439)) (node (lf 963870386419859607) (lf 1482805) (lf 14832853147) (lf 208915598884956)) (node (lf 253975) (lf 8523358267) (lf 1144037465621479582) (lf 3391773))) (node (node (node (lf 24740957921293) (lf 3490145) (lf 24740957921293) (lf 24740957921293)) (lf 15369281669) (lf 972891882211819656) (lf 57731273498697)) (node (node (lf 46732801155093) (lf 1572928) (lf 46732801155093) (lf 46732801155093)) (lf 401455) (lf 121510330671253) (lf 15839396016)) (node (lf 7969714099905612644488) (lf 3691307031) (lf 68725987057693) (lf 140204511772910)) (node (lf 53328528777241) (lf 4362477601) (lf 123710025113761) (lf 3375413))) (node (node (node (lf 1433745) (lf 3309933) (lf 1433745) (lf 1433745)) (lf 15503646887) (lf 100344827939109294114897932) (lf 68726792478821)) (node (lf 117110136316053) (lf 106114751783085) (lf 9076798002144061571270) (lf 1859763)) (node (lf 120409073885339) (lf 1126003273486450842) (lf 139103322218701) (lf 3449251)) (node (lf 106113677893785) (lf 11953868503918762827780) (lf 6913024035) (lf 3408193)))) (node (node (node (node (lf 4630814725) (lf 3178833) (lf 4630814725) (lf 4630814725)) (lf 11208532131) (lf 14362935495) (lf 13134568224772871192612)) (node (node (lf 11879456905) (lf 3359103) (lf 11879456905) (lf 11879456905)) (lf 102815948431523) (lf 15101206729) (lf 139104127590605)) (node (lf 87421443301523) (lf 3691405331) (lf 1008925627771322520) (lf 16980599019)) (node (lf 121508719730843) (lf 103915996946589) (lf 12913288357382577635358) (lf 3326231))) (node (node (node (lf 1188989885118226436) (lf 3359067) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 55528894275589) (lf 12101532530700077023240) (lf 131407143526599)) (node (node (lf 12013756563) (lf 139649520484396) (lf 12013756563) (lf 12013756563)) (lf 97318390292645) (lf 14430134419) (lf 140203773485231)) (node (lf 10330320810210796666888) (lf 1387137825643986964) (lf 1810525) (lf 139104127525053)) (node (lf 14966595743) (lf 8523358255) (lf 53332689952801) (lf 3359011))) (node (node (node (lf 95117487743109) (lf 3391845) (lf 95117487743109) (lf 95117487743109)) (lf 8412526040113556504708) (lf 1925325) (lf 7315742763)) (node (node (lf 83418980732527781374738436) (lf 1753174) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 909359) (lf 990909030104334484) (lf 811091)) (node (lf 972865490711117960) (lf 100617260679318) (lf 68725718491165) (lf 1148555360443678942)) (node (lf 35736342700049) (lf 12953551008) (lf 123709622460577) (lf 3506485))) (node (node (node (lf 1140957193) (lf 3342703) (lf 1140957193) (lf 1140957193)) (lf 11879637157) (lf 14832738501) (lf 68726792429613)) (node (lf 117110136283269) (lf 12953460909) (lf 9076798002144061472918) (lf 17114783959)) (node (lf 120409073868947) (lf 106115557187765) (lf 121510330736797) (lf 3547567)) (node (lf 123708011454621) (lf 125907840344261) (lf 15369789603) (lf 3178821))))) (node (node (node (node (node (lf 1335429) (lf 3408201) (lf 1335429) (lf 1335429)) (lf 7084274890716363292816) (lf 125908377247941) (lf 1876069)) (node (node (lf 3288473609) (lf 3252619) (lf 3288473609) (lf 3288473609)) (lf 11812520100) (lf 15906480269) (lf 16980484331)) (node (lf 1237015) (lf 11879686289) (lf 123709622509769) (lf 2056315)) (node (lf 51129505521685) (lf 103916399665309) (lf 9298167940976811278492) (lf 3211535))) (node (node (node (lf 10000375941) (lf 3391829) (lf 10000375941) (lf 10000375941)) (lf 12013854883) (lf 57729259987013) (lf 129757741859012)) (node (node (lf 7674638256168252833928) (lf 3539327) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 837765199746654370) (lf 1728595) (lf 1957999)) (node (lf 118209782161559) (lf 12148170899) (lf 6376087635) (lf 17114816699)) (node (lf 8117414157133615939732) (lf 9298023808194401697964) (lf 123710025162911) (lf 3490073))) (node (node (node (lf 13490004101) (lf 3277151) (lf 13490004101) (lf 13490004101)) (lf 99517413499043) (lf 119311039013061) (lf 131407143297191)) (node (node (lf 46730922074131) (lf 138550545711156) (lf 46730922074131) (lf 46730922074131)) (lf 6936768500368374268044) (lf 1531274456545771588) (lf 16040730801)) (node (lf 88520954929301) (lf 103366241173668) (lf 51133398294557) (lf 139104060407996)) (node (lf 1318945) (lf 8523309103) (lf 1585320401457250336) (lf 3309863))) (node (node (node (lf 112711552966797) (lf 3359079) (lf 112711552966797) (lf 112711552966797)) (lf 1324087980348203042) (lf 6241787981) (lf 16846266603)) (node (node (lf 117108525670547) (lf 2064508) (lf 117108525670547) (lf 117108525670547)) (lf 16040452267) (lf 1540278906820018198) (lf 2023651)) (node (lf 10404368998033204142098) (lf 1107986125593821334) (lf 123709890977949) (lf 3252619)) (node (lf 88521357631641) (lf 46734412161093) (lf 1013431976446263456) (lf 3506487)))) (node (node (node (node (lf 872488965) (lf 3162443) (lf 872488965) (lf 872488965)) (lf 8265006124671624741008) (lf 954875284611965060) (lf 59930430971973)) (node (node (lf 5436219409) (lf 3375485) (lf 5436219409) (lf 5436219409)) (lf 11812503688) (lf 53331750363153) (lf 139104127639725)) (node (lf 47830836387863) (lf 12953460881) (lf 123709622493337) (lf 8389615675)) (node (lf 10478164982626875817996) (lf 139100906021021) (lf 69825498701915) (lf 3326223))) (node (node (node (lf 13221666949) (lf 3539285) (lf 13221666949) (lf 13221666949)) (lf 1351717) (lf 57729796874309) (lf 1062975421309026468)) (node (node (lf 1812127763) (lf 100066027552796) (lf 1812127763) (lf 1812127763)) (lf 59926403964941) (lf 6107619411) (lf 1648386740300103726)) (node (lf 118209782210711) (lf 12550824099) (lf 14967087323) (lf 68727732019293)) (node (lf 270367) (lf 4362559543) (lf 140202699612319) (lf 3244315))) (node (node (node (lf 13490135177) (lf 3408225) (lf 13490135177) (lf 13490135177)) (lf 15369347237) (lf 972891882211819716) (lf 1071983720075411622)) (node (node (lf 29139004497941) (lf 117660227125306) (lf 29139004497941) (lf 29139004497941)) (lf 8707709974640019669132) (lf 1531274456545656852) (lf 130857723101360)) (node (lf 119307817394327) (lf 103366241058964) (lf 53332555767837) (lf 1720444884832075870)) (node (lf 53330676293663) (lf 11732696719620588290078) (lf 123710025212065) (lf 3522861))) (node (node (node (lf 253969) (lf 3506535) (lf 253969) (lf 253969)) (lf 15503515811) (lf 5167947789) (lf 15772442795)) (node (lf 117108525703317) (lf 35737416605713) (lf 122610110881991) (lf 2056403)) (node (lf 120407194837147) (lf 138001260044443) (lf 123709890928845) (lf 3326211)) (node (lf 123705863954585) (lf 55530236715013) (lf 7181475939) (lf 3277119)))) (node (node (node (node (lf 2483134469) (lf 3293515) (lf 2483134469) (lf 2483134469)) (lf 6644080675) (lf 56630687899719) (lf 13134568226422340206660)) (node (node (lf 11879456909) (lf 3473789) (lf 11879456909) (lf 11879456909)) (lf 58827831877675) (lf 14027432137) (lf 16980484301)) (node (lf 10256632915856673923090) (lf 3557187619) (lf 1008925627905638552) (lf 8255266875)) (node (lf 121506840682651) (lf 106115557073053) (lf 69825364451415) (lf 3211543))) (node (node (node (lf 40133852209157) (lf 3473751) (lf 40133852209157) (lf 40133852209157)) (lf 29140078338053) (lf 12101532530700077023300) (lf 13208364209916567371814)) (node (node (lf 12013707411) (lf 117659287601196) (lf 12013707411) (lf 12013707411)) (lf 11068532859376786292772) (lf 14698586323) (lf 16040911023)) (node (lf 963870386419851410) (lf 169328347856932) (lf 16846151899) (lf 1711436586065690716)) (node (lf 778271) (lf 4362526767) (lf 1144037465621446814) (lf 3490077))) (node (node (node (lf 24740957888517) (lf 3514795) (lf 24740957888517) (lf 24740957888517)) (lf 99517413499013) (lf 972891882211803272) (lf 1925227)) (node (node (lf 29139004465157) (lf 1638472) (lf 29139004465157) (lf 29139004465157)) (lf 7449485359) (lf 990910679573217476) (lf 1007715)) (node (lf 972865490711134356) (lf 1396146124410372118) (lf 68725718556749) (lf 140204511772894)) (node (lf 35736342732817) (lf 175926222913568) (lf 123709890961617) (lf 3391797))) (node (node (node (lf 1433759) (lf 3211631) (lf 1433759) (lf 1433759)) (lf 127005875298467) (lf 14027432133) (lf 59930565189677)) (node (lf 99516339626117) (lf 12953460911) (lf 8191327264458147414166) (lf 1728691)) (node (lf 102815008776339) (lf 1126003273486385306) (lf 123709890863261) (lf 3482023)) (node (lf 123705863938201) (lf 11953940561512800755716) (lf 7181459491) (lf 3440961)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3211601) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 11476967587) (lf 15436677319) (lf 13134568226422339960868)) (node (node (lf 14026940553) (lf 3383707) (lf 14026940553) (lf 14026940553)) (lf 129205167038635) (lf 123709085524113) (lf 139104127590573)) (node (lf 100615582834835) (lf 3959840803) (lf 1794139) (lf 16980599003)) (node (lf 121508719763613) (lf 139100905971885) (lf 123710025195735) (lf 3375385))) (node (node (node (lf 9731907717) (lf 3195229) (lf 9731907717) (lf 9731907717)) (lf 10773348923200854310916) (lf 119310502125765) (lf 131407143526567)) (node (node (lf 7748434236364146507923) (lf 100067638165556) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 130304812884139) (lf 14698569875) (lf 140203773452463)) (node (lf 1261025489527685140) (lf 169328347742228) (lf 53332555817045) (lf 139105000063196)) (node (lf 10671579287) (lf 8523358239) (lf 1585320401457348688) (lf 3457315))) (node (node (node (lf 112709673787525) (lf 3424613) (lf 112709673787525) (lf 112709673787525)) (lf 1368103) (lf 1925339) (lf 7449960547)) (node (node (lf 86321931657363) (lf 138552827412566) (lf 86321931657363) (lf 86321931657363)) (lf 11879702699) (lf 990910679573102740) (lf 811059)) (node (lf 1269787) (lf 135252212596902) (lf 105180088500219139439820828) (lf 3162371)) (node (lf 53328528744465) (lf 106115489988768) (lf 1013431976714764496) (lf 3522869))) (node (node (node (lf 2214731789) (lf 3482023) (lf 2214731789) (lf 2214731789)) (lf 11208532105) (lf 15906480325) (lf 59930162339885)) (node (lf 6641530511650192507012) (lf 11879686289) (lf 9076798001593970114710) (lf 17114783927)) (node (lf 981871590655615122) (lf 106115557187757) (lf 139103053717661) (lf 3178761)) (node (lf 106113677861009) (lf 112713432342661) (lf 15772475619) (lf 3195205))))))
set_option maxRecDepth 524288 in
private def p2487148 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2052562c06705a12b0e172822505552b060df8182957f215c3d34abd8dda17ec486873e923b10143164777923a1e8a3bac7d90fb61dd43bb889510c21cdc36b8618951b17e45464abb86420d8a55cc28b0c5218b423f8025081d252e0f7894a956f186455ac6d70e652ace0f089270e652a862b48aa09563035419f4831913e20c2557c32906e92ab605a853502fd2aae0ff830907c1267e1be899e955301c41e887ef8f1621e43f74aa7837a2a9605080788f27000c06e875f11161e4a551c40709ad2a8625b84dc953f0e543a14a9d8bf2277a54dc255081a18b254cc6870d952a5e35885ff0c952a562cf84bb09e92a4e0918078952324bc53d4a8f896e135a546c2450c512a2e17c807895131a14543c5fb0c4d2a1607984da95070114201845295031bb43aa4a078e36281a53fc3fb09ad0c3e18789c0901f028417180788ec31d84407845894fb22343b14a7b8e121cca53cc315067a29de4978732945f222444a42118e8e1d0c3438697145d082e10580730421197e32c865f0c2d29d60e085390b6929ce25484e494e310ec044843694df035419c86e1099529b636b86db0c3629ae48c833694d31ae417c86d294cf0ba4171828c93df2254414c88910511de63ec87dd0eea1de444a882d13dd2996354874e94c71b6c39a4a5f94be01e4530c16d06e9297e14d837294bb10043134a5b895615142664a598e0a0d8252bc41b09fd29560b8899494a717f43144a5190221162527c38506e91ede3bc87b6949b0c841a44a4b862a0cf2524c5a50dfa1d5a523c2410509291614e837891d70eec1ba87210e4e23aa521c1b906e929061798078947f0e3c3a14a3d84e20d7215dc2b50576197414c4a3b8de6136251cc0e5069128de4b68a3591ea0d1a519c4950bd128c638e8a2f8e3e1182516c57f07361d0a294c5290a4a1712515c49d0a2617a2514c28d043a0a3a513c27100f128964aa84ca94470a741644a2185f20a3250fc301049e0a3a50ec9550679286e122828a943317e4313469f8d3e18a2504c24714111ed644987b4942f17e43164a158d2218a2509c3010d321b52508c5df0bd206f41034a0f8dfe0d82506c47f08fa1cfa505c275051528261cf8346940f1ad43aa4a058e361cfa3ebc33f0ee71dcc3eb4a0381c20d2a500c72706f527fe20d870109f51dce3b9897893fb1c2433e873293f712e426d49f9924218e24fbc55b13eb1c3c39a49f3849627c6180828e93df13344f6c6d90e6927ae373862893d30d844f3c6e506e927961c8834693c721fc44b49e186160a3a4efc4010c5927761358288916b22d414749db86260cea4ecc6ff0ea9275e19d89d59232186a243c321068d01a616382c9090e01a24e9c86110fe20aa4e8c271139f0d743758364939b09b4195835c9397215c44c49c983da01e24e3c2f704e20a324e2c2450c591ee63be87b88f9b21fc3e649c3932e18b24e0c2f700f12176449885c937f0a3c146821d04b926f6121834693771dcc42785c893731a643a049b7896e13624dac45508a611dc20949b38aaa064a4cbc6f30bfa265c26d49b18952132a4d7c5a50dfa13e24d6c55b0e6d1eb644687ac935703a44ca49a992da0d2a45ac301061622d24d3c69f0e81269628880e302b1268e12782848f9322343e449a18b4614ea4cfc323068d267624e8454933712742f449998a2223624cbc0e30015265625c80be90bf222442f49938eea20a4267499186161b324c7c50b11b92636129828a8f8b0c2c369426784ce1e6c43c87c493171bd43164989838205fa4c3c07108b21e1c4c2c88d1021260e1f284da89a31bcc268862c930315cc26c497f8afe1d0a493c92707ad215642b885492fb170c4bdc8911126213a4bcc7f507ad25de25a84fa92eb0c9c074834890d7222443547e98efa1fa244ec89f113925ce1a3834901d223d24b8c7210df125be2fc864c92db0c9c4b5c325001525a60df80b90261259e2c885c292cb12d427c4963914620d6444883492c31df43ef495f896a13d24aec14112b71f5c4acc8930f41255e339873291031b8c39a8881113e223a307c60f112a1dd43ec8829066e184c263460f8e6a1ce436d86110c1e0cdc2638955925a1f724a9c0e3097213624a8c00b0bfa2536316894d0c51253e2ad8734929b11fc207494b840201e24a4c8810dc5251e254855b0991251618581ed07c1250e038803d0f0a222c3bf494181f60d323c7c06105a11dc603887710f1d24fe2aa85c2927b08e419b493b844a09ea49cc25f051124de1858286926b1a5412c862892670c34024828c92630c5439b8339125f241444a492d8ef220b2495c315067124a616882cd043e0aaa493c7f5124b224c4484923897e1be2490c85b10cf227c43347e1913e1f8248fc30d051e027c36a42238446181248ec8890fed1d9e00180710ec622343c3476580061d9c3b2491b8c3224663ed891790fe218248ac315066d244e189833692230c4c19c47f98efa1fe2487c893104d24362b2857508c1242e00184590eca221c40949098ae21cfa483c3950e8124163ba87d89207128c18686d28edf000c3b8876e9203027c14448ff8e1e1cca47ec8930fad23ee18086cc91f301c4178878511161f4247bc24b068d07ee195836083d707ec0f5807891eb090c128800a91e709d414648f18a8616342e148ef8802135a476c2430015) (q (ReplayFast.packedGroup 6 0x12a43ea87dd10622afc49685ba979b17b431c45bb978216ec2644bcb805206b253cc39914f11e2614985f50f112f2634b846096c312b42644b218052002a3d2c0f701ca002a3c8c7910f4928e61938a3894f31d0c3a3871d0e3e1a8c2304a5f8b161d5a3bbc777028929460df80b9026d280637784d893cf128c36a478f87161e3a4d0c7711095227e194829d048209b411686e706bd224e17e83d8911b0a74408846091171cac29d488989ee13e4380841e910f17ec37c4885865228023e1c3310f85012e02584a1014d220e18b83190ec921fe241847f09b921e6395882306e921ce01f80a690db1c9c1ba4857896e1cac0bd8563134121262f7894890871bac4f3483f8be2252241ec331097204740bb80be90731bbc26d46538dee1372327c64f0dce194a411c17d00151f0e197800a847f2d543b287c3102619ec11f481b8716297a40bc70f14f11fc638f8b208f671fc43d9479d8fe21e7222cc84908b101c6424807080072124001476990f21da23ccc8870f311e5644387949007221c401480d911a29423b1c88d0ec5202e446883e8fff22343ff4783911a1e0a3bdc88b0ef51eae44587aa8ff7222c421421b8ff6086a00fc7fb003d1f3e3fd87ce90132224404478d91261e323e0c85710711efe42b880c88eb21fc23a478590fe1e12048c87f01211ef643f886c8f2321fc4054661913e1982296c89f0a591e2644f87888dc72214371478d91061b8a330c8730cc114b641e852c8967208c2594475903611d222cc81708b1086e3e0821a8f131ef410d47858f7e086a048c791012101c63c680708ef71e14038476d8f1201c200fc77b003d000e3b680028ed31da40014a5f8652297a576c56f15d927a619489e8964312dc5904a838a222a0a51ec32914792636027898c94130c94504493b85ca24ea556c2e716c106660cc8aac978f127c03c4bc596121cd25e1c7010836192a5e0c4a902221392587c41b161d1e2e3c5807094fb000c53e879689fb156c27e4bbf8bf218a24c2c459130a21123b1c76300052ef601f82849777162c3ae47eb913e1faa5dcc12d06c11d7e001823f0ebe222c3e14bb78b4a127428385de971b15345c68b0a9293227c4a44a41860e290243bc29d06e5204639483728d5b11643568811111a21da5dac04302b51d6e024875b02ba1214013806c97671c14097836097631bc43ab4baf8a6614bc3ab4aff95fe0ce25d6c483090a0b325d5c735175324bc19f4ba78de20d82517c329071628ba5d2c329145f1ca414f83728fb328bc3ec4ba38d661d525d0c47909061b425b6c6950c61089e11386f8969f16642cb89868f771eec03844258b7e109427147bb8f0a222c3dd4a818e0225ba3f7c695049e18c227ec0d916d913de27b86e909f90f3e1e787ef00e11e2e43c878a86ef1ad45408b4e86e30ddc3788370945f28bc4fa4b9f8a6614d41ba4b9d8d361b425cdc24d051d2e6635a86d2972f071c1ef4589830a16225cac0d916812e4e02680a697231acc34486d08fbf1fec3ef8336971f1c2439a4b8d8db21cc25c5c12109f12e2625484c8970f0094316462b88fa120c3154b8586c20d7c0918a26970709c41af4b678e122d9a5c0c6d30daa120c331846096ff00b40814b7d8a6214bc27a4b7b88fa11e42274b79809e05723bacb150eea0cda5bbc12702b51d6e02480a68eb31d6c372875896eb1a142fd862896e70ca44e5c38106e920b641689cb0e712dc625484e696df00941424b6d96ce0ce25b5c5f9169d2da618583e096cf1f64517873496cb041c2c584f896c717e42fd86c096c319b41544b5f84aa18a25aec241053a0b1a5adc29d04592d66186804d05192d5e257858d09c52d56445875f00052006443880096a704440a04b51809e0a325a7c6fb0d6a192a5a6c6e516971a5c39f4b498626033c59349bb89f613f425d85b4912326ec4484b4785fa0f6a5a2c09b004205440284b4381b212a45a0c339167f25542644b3d8e1e2cee2aa87349033206422c4b3992b604ea59bc323070a0d3259ac25f06cd2cce0a1877707ad2cc6154837a965f0354596c7a702892c9e09e87a7964e1e9a595c3131653035419c4b2790ae1f7419c4b2586260d5a591c6e909ad2c862b4853a963f15cc28684de86bb0d7413f834a963b1534254870f16072c0c5854b1b86420d2a58cc34b0dee136a58bc6e506bd2c5636d86df0e6e2c4e430861896230e1c1a34b0f809e114a586c5f30bea242a585c54d09912c2636c84c8960f0434084876695cf0fac5734b0589922c0e416885711321cd2580c33b15ff1b842644afd8e6e2bee4f784c895f3217c30b4303882e18e217ac30305ea01e257bc1d50b91278e35386d090c3278c43047a993961e9a3d1c8890f451df63be87a88f0f1e1c0384af592b60512579c4770da92bc607d834895df02d40c14aed8dde17a423b84d6859f019c16748f7892201c440e888b0f090e7e1cf88f695d711ec23c874692b3094c1a3481390261162413c959104d2ba625484c695cf17b430b4ae5824e13ea2ddc5bb027d2b8e0f0813e958302e45604ae181b22b6a56fc58b0b812b761f589b095b7153c56cc3eb099d2b5e38d88e895ab093c3144ad38c4e0f942674ad1825a0d8a567c0d509952b36093836095970c2c36a4ac9829a0a12563c6a30e8d2106136835e902b21043b5c4590ed6) (ReplayFast.packedGroup 6 0x344e2c88d1183b6343e384855512f92cee3848b3a95a30cb45684d0d84aa342e122800a949f0c8c5274d0991fa249419b86db0e6d258e36c874e820b105c2c881050dae1b744b14d078d161a742304d0583722a92681c6971a031a1c2304cff8e5611824cdc50d133533f6584873099f70e744a04cf98e1619d43994cf789961b7430b45438a86163c2e145f18bde17c21b2c30905ee01e4091836499eb047c4d24977824e1c14282897699e72c4c4fe4ca98a9232a2678c2390cfa0cdc36d873284f31c0c13c4cef96aa1ff41fa4ced8246056a675c15d03760562674c275051a05740ac81bb1515339e26c84d701820f944ea833e99cb0b542e485c3011e06dc3b642d78b4a1bf427a42d385ae0b4c31b4ce384ea1c0c1af4ce187d6132a66fc04f051d281e37d8a0699bb013c22a4cdb846a08f4441876301920ce266cc3370dbe186a66bc2350ec90bc611c82f099ab160434b8744999f07e46674bc38d6217fc5e14cd38d6217fc3264cd186022b12667c1e900f12b562fc869515a933360fa83e2999716943a94cc98d6a1bec3aa4cc782de14ea662c04d08a122464488738998308c464c47d1876e0ee43b8877b0fa233042a0855110320bc4661c70b0cf21cca660c77b0fa21cd439c870b0e1a261c34082f0997f07841eb4cbd838e0f8265dc02300a12c2e2a68b3e93db2494487854d13da2c2a4aec111062603544ae8b28997308d419b4cb78222105c65b84e70dc21b741ab87e50c7132de41d88370fd21ef41ab86df0c7132d62a685c299670d5c37084e6930303ec4c04cb181de137a403c617100e10da650c70d16ae328439a4caf8bf217f413d4cad8dd2136a655c54119531c3439a4ca78e6a1ccc2388541102532961eb83b9076e078c4c34ca3838604da650c925106516362c9858d130d327e3de882a9837162c60d4b3996720cfa64ec0cf03a62bd657a833e99370cfc19b80d3110532663c3876d0ec6220c0628338976306ec0de8bb098ff07a463f4b3f81aa2cfc44d889512c220a457f4b3f81aa298c39a8b290db22cfa64bc25f0c75303e1908c0e992b0ef41df898699270f9426e4b03895215345814c9189520354585497d92fa1cd2647c021005a0a2a646c02500620a2a155c24d00ca0b4416386690555322e0ea893e98bb3174427497b92f61ce2644c0ab022d321e3cc8116990b218439c4c838b22164c5544c8181ea2c625d8cbb106c1312e62584e898ff0bd41ed4c7d8bfa18b4314869d081d26ee06084da826313ec27a81c3016604c2389c4fb13761bdc5d947118e221c4a63dc4a909c531e61f7888298ef12d426b47138e26261a63ac6dd0c6931ce2ff86f898e303cc26d802502b131be2b484d898db100c5424c6b8dba1872634c6d50d960b8c3604c678c5231965068031081d318e0678c618f4e04fa62fc1db0b89317648784c890d716442df41058c6a21bc43587c11146138c36c8c14820304040028104938331741ee81e913820f6a62ec1f906120f8a62dc71d0e813166487883298af1f043ee49d393a6131a62ac239067d209e0e984c9104e04fa629c9490fa92f5e2728bd7027d25661ca895898a30c944204c4f83aa04fa626c47d0c61312e3e0886e9837306c3a94c4186962c641938325188131262fc8650988f1bdc26c4c4595ae2faa621c51109b53106206800a987f0dec1b9838102fd30f618980d5161630ee4aa833895f703442ad8afb13ed1dde06987d707ae004c3bb4c3585ca30d23c1c0d30f0605143d088fd121e0cec00e8ace987308f419d4783802600543c14877865e21da61bc33102e20dd261ac22505512a2e1868a8a9867092c1918385068d29be47e890f14dd30c619483608f07289419d405b831a064c0d9805b0f061e1a5b2cabf10aa04fc5b285c2985f06ec0984c2d893a115a615c57301de13623f2c7bd0fc930a60178410978f178c2f485a9178d20e641c847d140109e61af836104f22a4a613c4af0962242a612c32b065a002a087c10f02161d9a5cec30709362e72611c401183e18b2610c7290dfe2e8a60fc6f309b5249e4938738983b1af43aa4c1b8d4e18d260cc305072e0f7a60bc917112e1cca60ac5910e9d304e4978336932703442ad899313ed3046182839107c5303e1c98348981b09645b64c0b8c2e1b742634c098bfa24d2603c4ab0a8a2ff439a481584b2262c40a4c05825a12f44ff4c0393261cc20b0c16103920632600c3c307821db25ffc4bf064e1be24c9c99311292ff644a8829098d2fee2fc893497f312b42654bf788ca204a4f2c5f3129121d635987230ea517c640985f10ec9205612c89e48d071a0c22c88748abf20542af4bf58072051252bc70114ad2fce41884e697e307743b647198db21c5c38c846b10312fbe03384888ff71ff43fd859c97db1bfc190835e97d71a4439f4be9879a0f2c3c34be79106204a41fc1dd028914fe29f85c28ec320643b0876f0ffa0c7c41f83f688d7132423584ca94fb035449547bb94fa046a0f2c7bb03c92f96255853f09912f8e1fe862695df06b457781a88ee71dcc4954bd597aa13ea5f0c7bd0fb52f7e1de83bf0ed92f7624887611039201e42e880697b7219430d4bd9816604ca458c1e103a622c25ebc8310f3d2f5609785b509e92f4e12d891c92c71d3c4b184e297a30fac30d4bcf8a7e152c40c45bb8222))) (q (q (ReplayFast.packedGroup 6 0x256619089589cb70e0c3a04e5187423942566c70506522b3272cc0cf1221395e25480d90991395606280d30edd394e20b84e29b5f0d7c6d789ce9c3b387419f4e5181da2932727c4b9001527be26389ef0e61393608384e89c970a0c0ae4e49823e0d8a723c705159939162bc838f0e8d390e10f834c9c830e241a44e05849a381271fc24b069d303e07d8c0e9c7b16445cb85c293f317b420b89f915cd38ee05583569c730bbc4c34e3784a624da71ac80d05da0bbc3c34e3392c22452718c5810ada1182535c23914d538be0da813e956f1f6c4828917112a2ada262c4c50e6938ae381827706bd256e4ad813e911b0e2c14e888d1c5605b41b84e2d96aa1dfa522c0d5115522360038a450716019c4464b5b84de2d6a715ca4116b938a6390897e9c4f0fec2be84d69c4b033c0e987d69c471d0424187429c4323f44928a630671387e19183489c3b035c4414e1b92b60cfa522c38b02ea1cac3e18a449c33035426440c7818e2d8270bc57915ae1d0a70ac6f11a6511ee369847b0d99384e6f284dc9c2308dc4414d3d920a34f2707c6850d661b42706c54d099d382e18583de9c131a1c3a34e078d661d62702c06505a10b7616e874e9c071ca415183729c0319f46c14ba38e462e8a580c90f160137fe33e82390e1e292c49787369bfb0a6c1634dfb8e5605d41ba48118cd22042680c74119aa15b46804df98d0e1d025c5c4bd171537de11e823e9beb1e2c3cd811a9be719ec2a887389be31c2467c8a7b0e6a19ec2a089869bdf1a4c34284609bdb0ebc3ab8deb8e4e23425adc32f0c0209045ad4b438a9e2d0a6f4c7290cd20dea6f3c1751115379637986269bc7307c3134db994ba10042888c1e97632b5c47bc5690e7d209e0688826887b00e421e44258dfe2ec2046c54d0e121cd4447889d182a20c42548591112a20a4263889910aa109416e8a73036a170c2df808d08ca23da275c4af09d536763828db8990b19546424c7f872e31fa668c6f31b3931f60038c7c8557001c1554bd58e0a2f52446c32f1119301e34d8cd086ef1bec1bb47898e1a301a18fc31f0f1136c617f8db09b571bac6d54ae78caa2b9a6f0c6ff1705332e37e8cca95cb1c145724be38bf22f8a6efc69317c530ae2878c2a95a31c145684d8f8e0a363a6eec691143120f6071883c99ff1ca467f4c9f8a2630b2569c6e50dce2fac348853d15a5209e2ad882690c717b4254841707d618e464f84ca8f7f105c25485ed0caa0fac30d885b10c620c43df892d09ce10ec2658107006a03040ac4ddb8dce25326ecc28f05c209ea6ebc0f104a20d2a6eac85b0c35374e0628766887b123c0ef843d0f231e440a1413799d604da6e8c29f06f1373e20084da8f4f1e9c6274dcd8d1e1d02627c111189d372e2aa87389b9324bc39c4dc78ac615bc2304dc587de08f430d4c2b8dd230aa6e1c8d9096a23726e0c5ed0caa186243cc3310012001443c4c759062219c63a84e69b7f039c4594dbd84ea1c0c6244dbb8612348a6dcc04d007e107c6c7800a977b0c245de4db781f2002a6dac0d519c136ce194835e9b6309345de4daf8e0a34726d6c401150d36ae37b835909fd36964e3827105ee369401182869b53258442c4da784aa10343184da580ea01444e34da3976601e26d0c09d00a20a2a6cfc3291705367626b84d9005e02cc0054d9b8dee13d26ccc39b13812d1e1cc8b469b2f0c246cac03f051d2f36300826f0c99198632a8bcc852f0a5c3304d93897213726c8c3e50c59363e25e812d09fd2f4632a85ed17a1363624781e30b91362e24785c69b130e2c0b881aa860719542f683029b0f33e4653498b804200944c5834a99770fa41f7890a900f0fac20b86550bda201a533c2e914ce32ec1434d858e121d3a6c1c3eb1815360627386e38f821b8a6bfc4a90ab6034457e4d7d8f82218a6bdc4170222312c31a4c0b8e6e2254414885f181535e611c833c982f1c3c60b4d77897223d437b834a912315540ed88909ad32a6c2068d690bf635d62be8d738ad611826b8c409006535be26d84d908fa1042642cc8515cd35b61438023051935ae17f803f1735210619588409ad32a6c07c8d678de613726b2c4b9016613726b1c417086d3586336837a9abf011c20284509abb09d41b14d439a862c1268ec0b91a39356e0238d5984aa0a3a6abc47f0da931760ed854f18b9353e3398a7a946f28e46a78a36937b0c944de4d4f81ee353a416c0d10ab620b42644d5581a2354e2ad8b049aa31c84191838906e9353e128834e9a9b094c50a4d4b912a217c30e4d49955a22126a3c47f082533f6496889519f935161c08ccf07b1350e3708d15067932462c88c9118b229ca6a0c7710cea19ec40c4d3f89b203a40054d3d912a27f269dc84d106229ca69cc4a901a2156c69bc67d15f934d638485911a4d34ce35c8754990b153464244c38e62225442f861d0986220262ecc5d0b8534c633986d49a4b0cb46924d2f873a0d3a692cd2500f134b603c83e1037a1d5a695c7a9027934a633186c09a4f15540ea897c9a4b04a41b04d23809a0a3a690c389072a23441da88d49a3f1bfc38288e90b22237268ec1bf0265346e0698037028934662d087250ead165e13b836289d720c438485970a5a13ac0d981169a2f00942094d158fba2414496889517890276143809d051522a606c80cf1151) (ReplayFast.packedGroup 6 0xe3c34887409b0b0c5478b491b8db61b5c48d48359062393441a4c4b8606105c6254c8789421152389c1270e250e8e07783a30afe28043a14b21836a1392355c3210d56391c46e48f188ce23c44c345978e0a049c3898e4702b2165c20f4a558e0a049c6128360914710042274597808a30922c7c08f0b8d14fe77988b285ff163c29f4105820a23a2055c4b10156139a08bc2ff00f1041647088d5022e0c8478581170b2e04144cc898f076a234445185be8d5739442dfc08d11cd04164728321083e235c52a88dd0a2a105c07a83490696094c4718655020a1aa43558a3d116616fc69088e68b7f15542df4a5586421c140fd8f0716423c22451c389109b29344de8f06822f045c46a48359062219c27186dd1cf218e20a5c04301d63b2208bc5970296231447288d91332141446b88dd082e164408b810709d220cc4188835124a213445183b511a21c444598e2911ce29ec5c78d85077a11c42a083bf1b151c4620b859109d220d44518710822f236428288dd0b22045c4738d11116628f607783b514aa234208bc8d90a0a23742cb88e51332235c77f88b3076a2344058c591082e0d4409c80b1114a1f0442a84e909c6075c25883bf190d02c651e83290b22105c1a881390e220efc1de89cd139e0d8412f86e701621e6c3c5807b03ae01e4426883d10ce002c33088e304aa2852058c4171912045c05884b109c620ec41b89610f7a0cf4330822f142a238a388c1db0b22105c2748831109a150c0eb8467077e0ef44c387110d52305277fce6d1e29362e354898703c6362a52aca551dfe273451381e71e313bfe02481f302a5052e0a588e7011a2374768c3b5159a2342764c1531797079c7684b21865a3bfa0a5c4c11e3e013c764811f0246052c0a7898f0b223bcc45983b511a20ca4390838f009601e4138837305420b7c151800b050a38c45e5404b809e2a2c0258a2916420a3a764cf1f009e1304764898f1a3e3bcc4598f0302a6037c0758f21939a002a78dcb5900f13c0e0f981e7144d3b2678f804f0982263c2c88ef311663c6c1b18f0304da3b22513ca27139d3c7e78d84c11c8e145278ec26d00153c6e1948f149e33054c021800a93a717b41f589d30c353c062ad8f009e2f314c48a45bf8e1216445c7897d194222640e781e310aa261c24685be9d9b1c847664f15876a234257fc8fd121e2bfa714c38f1c521452643cc8717bd3c4e3cd81169e230bbc1eb4f0f8ada069a72bc54f1cad25fe1d1897e83b3164413a87030e9e1a9c1af86f50c99075e0ec8d8a8397072c0eb876c9e1b0c6408b4e1d9c3a0cda55dc47d1bba1a442078031177d165e3818597064209d455d8f0b823e052c784c8f506953c1e0708f0581e2002a2cbc8d50b2e141428888f3883a09d438186510dea0d7a2cbc8e911c2165c45988f3131e164477948f38d5a14522cbc5970d5b049c75e45978a2a013c479812303ce165c0a942dd85ba1ab43a74f03829e0d8272ecba51cd23972779c8c511b212a47794a558652047c52a45978e06037c0758c250b2e002a780c0d90e1213f43708b049dff12f409680bf14ea363a77ec34b04a235ba13bc60104ed3bee011803108a13be607480fd00153bde0b880be9deb10ec538803a9de7036462e4ef1805e18b2777c06303592a162068a849ddb12845cc4eeb8246283a1b2c27506c93ba623d84609dcf09d41b2828c9dcb010c0278d6e96272c4c3994ee380860572770c727186d27260ff89c89dbf025c0d24edd89b63b6e0128d6e9db322ec34d868908c13b5e71888b29dab04840ac469f849e1a7a315c631004a103c31584770bc11a36350868d08c13b4e0ab815d024a012403c4ed183e601e2767c56b1d293b361c687409d97000c43d4ec982a63b1e07580df0015352e1f28d4b0e6523ce54588f2948f36c417f8a47001532c62bf8cb0814b02943664ec58e4a3a52761c62f0d421a342308563151d09de13b8650943709b450d4ec1910e3a5275fc6a70b161d6275ec275139d3aee29e855509b23ae607788b29d6f2ff45c74eb5984a2ee40054eb39a321182758c6b50c9d36de0738db69d5f1a4c2304ead84ea3aae6b68c249d531c8c443443f89b210fc26e4ea78bf22a6c61286f89d4b246430e4ea38e4a3a8674a862c9d3f069c0d581bb012a083a74ec38f06e9389e25a85031c4d3a6e25e86f89d33140474a8c76946715bc2868a329d2f156c5a04e95880e1182749c5fd0df13a4620386a10c613a3e35984609d1b002c737c57d1cdd3a2e3a18e230ad21182665c6b519953a2655b83369d0f02cc07f4e858aca1182741c40309bd3a0639383290df139fe2be840709b939f63ab87550b6239ee35c8078978f07ac5e34c7f98fe0f724bfcad712fd39e612f89ce9cef1ad43264e7583c2050a739c4330c3139c62e485210b39125625a849492af22544ab491b92360cda737c0f90812137a67fcb9f08c1301668682868bff17e42038cff0df10ffe13a8507180a106c54a86510bfe180423083ff001539b61c78e289cd7135c01784d89cd315a42bd84609853135c26c8a0d1851399e48b86169ccb027c052828c96cf2d9c19b44958a0623ba1ffc3ff092a113a731c4050015398620084de9cbf2364459857f11cd119e2e184670b8d397647388bb0e421a643a24bd58c021bcc20d850313fe257c5ea852f19a1)) (q (ReplayFast.packedGroup 6 0x2d7c207845d093231a27a2c691157a189a7a1c705024e2b944e781fb097a002c138894b17693c362548351106220d44a48b710b323c327a0c55b17fa253a3a5c74b0c69110619088d70a26013c24e844108aa23d4210828f03b31c140ec471384a60d2c78385fd0e253cfe399889510be2b9c4714f3d8952394a79dc691157a285279cc5450e69218e32a88629e6f02d41bd421f91ce3c1c390821f06e53cd65c2804904020572616c021005e30b2295c52b095a05a2799c2ed17cd3cc629f88e09d3f07743c34a538492294a25fc1711d3e362405f80670dde12fc6e84f09916626f43d24d9d8056103a5d6c7a5116516fe45d85bf116514fe3a483d3098214fa51ac6950da924a625e812d09f116fe44687a48a7f04147978a35118a0eec1da88ab03c2239c384854d171e25f446585bf11a2226c2c58d1f06422ecc3fc8d9f06c20d7c420807907ae04b413a8d9d05d614fa398c3eb1e121cc2242cbad090a2e8417389289c73160471c4a359e6234841da83bb1e62232c4688d5111db0c8447680b514690e7e190839e9e633cbc46240118022250a797c79911a938e634e87449a5734ac59d4be7998638e240dc92519862f9a3c7c81b060e1e3a796c25f1e5700d4144411b8002046a5f3c8fd1c420ce42a28be695772fac55d8ddc9e53388c7934e1196523844558468f8d1e0a7c1644f27973e16121f8c3f1099d2c0647e8b008f3323643cc810511c222ac58588e69e4b12a44a4479991c223643cc853d0a9e0ed446888b3147f1c8451f4ae387e62b3a3ccc1051156238446c80d503c22bfc3fa87a1109e0efc1eb8ae30b860eec67285910f32046c714c3191c513c8e1178a148cb319644094f218f5e05a278fc18f019205a271ac3b91c6934be0768d2e9c6b38d46524f19927a19f46e44a838dde1cac3948a829e2f118c2484f0f81e6265a61dc0cb18762fe24eac9d51225041608288e894070c9c5014d3d9a7a24f2637c4b718dd165e07a859709723bf61a582531df9336e3c3876d19b63872785c2310ec529d653a837a9e13225442f882918d6131a782c3bb11953c0e18984fc9def3aec4624ef381da22ca2dfc5bf11b9041608288d4842b0854134410587760412512c0db07e6289461c4ed181b60fcc61c8ec992aa133a714c0cb1c5130e606d8c389d7726f4783834f06920c9c47a4bf981962fe273cc231046e1e4a388c38f0e2137f612789ea820b041446542f385e637f2733c88304620cda731c5691d293906202863096c3032c5b049238662248a6e8c33102e237442304e29895a2d02511c2471445366e4da803108a5362e124825b001534463758d9a98bb03644884a839d2a137251ec7210e8528ee015841091db0c8c72046ad86621ab2388c1751e1d163e41586d71ccd022e045858e8d5b12f477b46ab9ade00c426d4105809623a2058c3210d5a11042cb404b91aa012c190810501621aac356c04f008603d41a5824304a6393c6b746ab816201240258321020a1ab437486ab01c2047c05f8157069206e40ca820c8d571c1447086ab11b91ab602583211de602c402580430642002c0fd81491e1102c60258321020a11042cb80b10642338a2cbc0f50696375c47640b1820a012c19080b10b2e1c142108dd70d591aae2c8832111ea236435588b3069612a40608c5c8d5b11042298d8b1369165e0588105009611042cb84211e060c840ec89b504a20a3a2cbc1270b2e07ec78240b1820a012c35688e10dce0c84388871311ca238c05889a58caa235a058c8d70b22105c05888350182209456e88d88e27094c1a580f112991c4638288dc8d5b041402584410642076429fc8f5051d1106070811f02b10766545812306c102c667581591516041c08f8c4b04be23d4142404b91c22354025810511ce1c24058870304ea1ab44e788dd024602340ec88d9114224945c78b3b0a7a22cc07784df14761934328841d08820a34407815c8163239c4728ed111ba16440588d11116502c647380b1020e023446c80ef0b221c2429f86e91d762e3c4be888f038e20c40ae84e9009e105c46b453f91ce023446c80ef0a7e05740218049184a2e1229fc8e70162048c0f980791b3e3c52058c08d147a2362025c8d5009609d438183b51b662342025c10500961ba438284211c52231447288dd1166347c29f80b111ae1c4408f8123009e1c4a388c04f134a31c479040b1876a1c4405888d08e272a2c54187129ca3013c726c40108a538a60258f150dca1bac6eac38f0e861d044088e309b17286c73143a396be103c313404b820a0e8c027804b1da239342108d8b02463c546cf8c8700f1362e0278cb183f605644d28a6181e6002a389ca290015012e1d18105009e38a478a83291b3e1c841c78a6100f207cc02543a3820a107c38988c50746393472888dc8747362c082841f0e26231473c810519620f941d188e511ae237445d85ed0caa105c2c88239106a375273cc8c511ca235c46e88d91e2a1efc1948d9f0e420e3c117823914c22a2c45d80790d321e3a6c5c1051b1639e4764842111c63c0e0278a1b08a610140058c251de7047c1b04ec9820a238c027812702b60d844e786f7184a09c427c8aa71ab539e6082841f0e2623744628e4d1ca33c5447288d711661c44058c1070161393646e85910a7d38a608f80df02b1362e4718f150e42) (ReplayFast.packedGroup 6 0x8c4485427780761a543a483d3115604140fb83b511a20ca41c5888d0f1e28bc6fd8ec70dda11845d5862f0816002a03fc8d70e12012c462803b11b21d241e988ab020a01fc1dd88cb04ee17ac36f84fd066e22cc3ea890503ee20c444a8a7b0ce60534319841f1e86237420b8f3d16e2162c083815b139e09fc315427780fe235c02588c511b21d241e988ab020a232c0a68633083e3d0c46e84a907da36143c48eb711a2155c249804b118a23643a483d3115604143ea888f067e0cdc7b980db1106131445d407f91ae1d241e988ab020a09dc46c804b118a1d241e988ab020a142446e803b0c0e105c1dd874b0dbe17cc2fa833716ce1f543ed89050a8a155c41887cd112a203422c8b711e7a0ef453d87970f9616645a783b50d06322414c82ef0fae01fc15a474b9156012c462874907a6041446c850911ba12a41dd88cb1b0a23441f6849311b2012c462878918761d241e988ab020a142446e84a90faa2094447833f066e131c7b980db062e155c45d8765098b330c4094493882e20c44338b711e7a041c3a68c97139d0fb620b84a90e120fb4249883112922dc479e8317063216643b48f1289271f5444784c5067d10de3a6863484ef3c140a6c8e51ea623cc13a8ce904ee273a01dc03b0e920f4c45581051e0a23947a988f319d2013c4728f5304ea10dc674814d139d10de4728f5311e633a40ab82778086049c08f841d04ee002a133c6b10d6e252c48685e883b33a143a3403b9e0a012c3a483d31156041421b88e711c618cc01d8267009e12747a8899d142630b42108c2503b1099e01d88ab0c66012c46c88c50e920f4c08288d7083e3d1c1f58f4311ba1efc20b8267047a08d440288251dea2fe4716403b915617b4319804b11b223143a483d3020a144c28488d711ba3d1c1f5841704ce2014412885b087629c45fc8dc50c3600ec11a8e2c84cf105c3a58266886f3c1431988d90e920f4c4558105086e124c027899d0842049c786449391561c2402588c50c66238c3a483d3020a235c20f83eb1e7e3d2c7a1867511ba1efc11e823518761e2411f44379156238c384804b118a23643a483d3020a16e4289850911ae237432a83eb1e7e099c20b87890cf619d4402843714e220342494d858e2a3612388c915067e234406080d9116607dc72287111a05357637787290e563a5426b421f8e520dea058cc6f0ae2340c500890880973c1419a821f0e920f4c45588d90162143c025425b81e2096c1a54d538f6a064a426c0bf0dd20d82389c67b0c2d11061c48c5a843f0ed446883bb118a22ac465821f11660e1c426421f876a23441dd88cb0646338c1da88d10776232c455821f11ce1c241918e4711ba3cc425484410982354c7a080c11ea20fac38988e28363244446540af836202bc6fa4547877e3de406881d31c221ebc5ef80550316064c2a381688e071c0c6ae4d5184561812476c3b511a223b46a84f819de22532356c12d0d593bde77b88aa803f033400f49d38caa274a773c7031dcd3dfe37f8b8497b70e2c5ed401f87de007a650c541194137563908dd491e7144c47948ed871223b2753c7031d4d39f637f8e7c87ff1c0c1ff49f98caa27e25eac70317a92eae1c58baa98770c6461d43658e060d92587c50b161d04a619681288d1f0e343474c6d8a2231b2643c04d190d288e1c28a229efb1c6c3a14e9d8e423a72740c6ff1d0138ae1958e2a98631bfc61842778e0609da71fc3911c7d396e3908e5a9477120451d469f8bf21a7a7bdc70311c93de60658f7786320ce27bac12f00f1005e4b087b91c3a0ce40c580171105087e194872d1a42293410f83469ee7227c1948709129e2e3c459853d03ee0e2c5178dfb1ee611825edc88d1bf60dcc61b829b053e002c0f5846100ca2f6a2dfc8b3070e22ec2df8e3e9ee7019c76381ac9ee301940054ecd8d323b327b7c91112aa2b727b6c6650c093dae40d83ed14dd3da64fe823917513a7e0e68e9e8927207c2494ac78aea2b1a7b3c579147d2cd659a863a9bef20bc4148961112a2ca45588a7b13fa33e418b83191bed3d963848b670e6a1b7c44a885f0c353d8e2ab89869ec3074c06887a9129d2fc60e68bf09ba307ac0d44bab82e237440d34a5b81aa15145d580d50a8a1cd444d889512c220a45948a5b1ebf00744414dd18ace15dc6e8872908c11ea63d4813e97b715dc0d64413941a104a11dc6d30daa1a1c360401f80ae08ec01b801f17b524a601082848f4b094c0b583210696030442087a51166253c2ad889510522e2446e85070b4e30b4494800a981b0c84129834b01820d1c09c83d308463d6413687a51166074c4a7855b113622543dc8829031a133c0af83e50c6218b460686850dda30d41bd83a882d72a2c6918271050d04a6094816b017d348e5458d2300f13d7661b88f49eb7020447c4eb58e0a210475a4f59991e36827abc2531e753d562ba873e91e714244794f5384ea1c0c6478c2506bd3d46289804f133a0564093842083b307644df4c5b842215d42b284611a06316a6eccdd919193d3e027851305160a3c1708a8b12963d36092815a9e9727f433e889510be2b9a7a4c04902b93c364e7815b04e2252a633c6e50dce1a446338f4484cf17b420b84a906a2219c4a48f0d0cc20ef418b82668e971b5c433874b10693d1e47284230caa238c3488f45157a)))) (q (q (ReplayFast.packedGroup 6 0xca46718a591d6a23940838251106a10dc46c474b84a210de07e834a829b00ec46b813b11c2239c471813911ba146c68984371e6222cc46288d90f9622ec073c963111a15f40338e6f01cd04ee78a8f0511c61d2c45288c50652239c01d87cb117604ec472870316b6041c096800b049a0534459878f871626020a6c78f007504ee01d88e711c6229446287cb11761d2c38284e10b72235c319841f128223646e1850109f6041c096813b11662234746896282771f2c1de83bf03a6033c09d80cf03a6053459c494191c600ec3e588bb0e120fac59f80d51e023cfc53787890a7a155c45986750f42250464a81c717e91d2e45288c511ce1d2c46b4981980e258a4a0c94112c70e2c1948a2f1bf611824a0c88d0716019c60381a9049a05c4005404b8472012a3a5c03b11ba250446c832902721f2c45d874b11ca1c0c0838d1d0f1e22cc1c58573145e37ec1b884610536019c6e8478f83a6033c09f87a111fa08fc19f474b80761f2c45d894111b20ca42dc874b11660e2c2b98a2f111a37ec2308c0700ce0934073c00b01ce36223a5c4170caa17b44a081d3019e1d2c01b814d046a1e3a3e5c3bd077e27f411c889b0f961fe44b083d719362fc24a0c3eb09522b3c3c48df6921b09b47ac409d8e0609d40968f7511ea0272452c32911ce235c67188e5086e237475a8a59020e20d446c8dc30a0203f477e48358e1200ec7a58f610b7d10de1948ce311ca19542f68417186622ec4fe888f10ce10dc41a48a1870e25021fccd5d1219022e38481e10b2225f42a08551082e0fe4354808b18291ea606787a916752026349862688731cac74a408b914e228445287f9124a215465f8cc301150fe64098987100200e424785c710b221443be88091a360fe421c45ff865217fa4a5c3bd077e2f7c00b889b14f6330c6548681130d243625a8a95110e3a62315c62b09b1122624d848891e703146fa489f877e0ef464c47cb93fa0bbc44d876d12c2326a09dc23f0fea1e841eb813b0f5f00e447c423f846a08f411c823e8117022c47c47978d361b523c7c5ed082e195438880390e9500460f087f50f42213c65f8143027e022c008478d90263254441876500720314596423f91fa249419c8a7b19f232a418c823e8e970514596879f0dc220c4433843709c51c461de810f17be220c630414d8caa17b402583bd077e1c2401b803911f22f7c7128c9b0396053455b46599cd634fa315ce6b01ce002a2ffc38715e1166607d8d771301148e1908af089d7148425784e2829b19ec0a644c589321a6c5f741cb9936220c629414d8dc23a245b386750a46157a025c67d19e5011650988ba8077053411788ab0e920f4c082803b0a1e072c0258401008a270a025c1cb009623140a6822f1156238c11c835b9176013c4f841cb829a08bc455874907a6041401d850f06b62dd46e381cb0bfa18a426282870d922a2c0f785e8898b09b4782435b86b63c52249c0ad0f190d6e02588c5029a238c11c88bb060208bc455874907a6041401d850f0776232c44f832907da3cd43748d6f1dca31c41ad828487db038c53042778802277c7878c22839709dc4a9800a829b3c14455803b0e920f4c082814d0ae2143c4a981cb0532013c00583ed08172a2c51443ed83de33b20e5c8ab00761d241e98105029a15c42878953039609dc00582451e75072e0a6803b11561d241e981050ae2143c4a980b1039603cc37282e39082002a14cc0f31d0509de2068276839715c46148909096e340a0a6cf05039622ac027874907a6041401d850f093a26740a68457006229542108f5319d109de07984de839722ac3a483d3020a00ec28783b5077623444658329039622cc61580ef1e69072e46b83b511a222ac1dd88cb159a23741948ce311ca105c02588c511ce1d241e981050076143c13b81cb0a7a254c14c80f3001627340a48a1a8533143c79a86e909b1072e1de83bf07760ed45c78b67111e226c18b83190ff225843dc833f1c3a035c3d78bdf03961d8c1eb8797010213ac0b4818e84ef235c1da88d111560eec4658acd11ba0ca467188e5082e012c46288e70e920f4c082803b0a1e238c2f6865504ee14f42a4855d053233e464a807b170a0ad63748ce6853319542f6888f11362254433896110be18d470e86591b8109de5c78f6516ce223c1f483ef062e0c6458a88830ec619d4409879709d5099e2ff841e80ff00c4005403b8e920f4c4558105007601fc4738267045e3cea133c07f11ce00ec46c804b118a1d241e988ab020a1a4455e87110faa1f7444e892d04ce144c24e86270daa1b2c1f282e30d4e252c51585e70a7a15e42c588b301b2258c266426780fe239c01d874907a622ac0828691157a3cec7a28b5f18ce103c22e84990daa1b2c634827d04ce3124284841c829b144c027899d14163d3c210407f91561d241e98105007601fc02285130776232c0278a1b0016047c7864045808a101464f407f87760a64455804b118a1d241e9810511b2232c03f814d0be600ec38486df09fa22cc10b86dd0bd608bc46b83b504ee234445d8acd046e237420b82b50a8a155c5868d9118750ad65c78e291d6e223c3b2876907ce1e6c275881285333c14455804b118a1d241e9810511b201fc0a688d70e120ed44688acd11ba124c3ea888f1ef229ec39a8f7308e2151445d8cc3046e) (q (ReplayFast.packedGroup 6 0x226c3fc89610f720f5c0c985471eb5072e12981cb0f4a22cc38289eb11ba19cc254882c859b236479888e311b2239c34788c51e0a131446e8001093a0ffc01d80d51ed222ec18087090e920ed41df83bd11a219bc4598711071628bc033869b059a1b3c14d86c08cdf03540e9894f0ab6226c3fc89610f720f5c3378cda898b00ec06a8f6911761c2425483bb1e022cfc0a688cb116614f46fb8acf07ca1314388c3b512c62342347c8d90d1e00041da83bb11a2232c1918eb5176609440b5468f91ce2374254803b0e1235544598a37070e3c52133c3bd077e0784133466f8102064a2acc6f30c02196229fc38f01fe002419880b50df21814337837a886f05a40c54267819e155459d8e2111361fd44b087b907ae336c04089b283b32cec0678ba8812312746438a1080033c54000809103b2099c1dd88cb06cf12d4194870512e21c841b9866f1d15099e0ec874d118a00043a483d318b63cba0eccf15086e099c000838d0e4202440ec84b50e920eec465870506523a9c4b88887083e17f43488367025a369c005436786521c141b384ff186a29d221bc26700021c840ec857117d5099e3a688c5007600041c788b3019e074c1c688bb0122138446b88e304720cfc3ee87db157e1edc48b83bb1c4a04fc46583bd05de041c1948703015e23940c582b31b81076678a80010e9a23143a483d31e5e236446b803b0e420e341c788bb116607644718f4518ca3cea0ecc0d504720fac64e833f00721f743ed892d122e36d426786dd0956156430e86771929024678a88dd00021cb4390826711c214fc46c80910e8614f472f803b03c216442e188590f720eec465832906ea057c0c680cf0f1e2312048c26711c200ec0ec88d711ba10740008389071a0e3c46288bb11660eec4658dbd11ca16440488417019e07841df83bd086e0cfc11b82310e2102460f0803905de123c02a81d70122214a21bc5910faa1f74418889d10aa138c47886d914c9099e000872103b23d143488f3b141a0954484840e83b33c5401d800111ae2374471874d118a076447081e10d1e1d241e98f2f0e5a0eec4658267056b397445d426791ae238c1dd88cb065200ec09c800111ba1d3446281d911c20784347872106ea347438188e50caa17b43a483d31e5e14fc28d872d055a08e421b88b31cbe0ad4133468f871a0e3c45d88b3047210da0eccf1511c61d3446288dd0002076446c868f18b51e766db88a48d1f0004390803b11ae0e341c788bb116608e40e980cf193a0cfc3ee87db157e245c09f811111960ca448486731a06370425b8f7b12e217ac739861c83b300ec46b8001095236d44178961156208bc11c88bb06021a641c68ac70d1e07623a6c0010e9a238429f88d90f1e0e2478a478f8f1a3c123a6c74d1e291e3619089728e9b110400046a181f6022c0d3817111e913ae0678af488e30cc400544378b22033c57a833f006e1f743ed8abf10aa245c09f84670a86171c08585f1086a10c430d426786521c842bf838f1d3a1d141b98d1d102230d41b3400180023c1209dc4ff12d214ea08dc6930c61022e19188a080030d4409d88e711ae00ec1da88d1065200042708705011623646e1826711c2078416788c50f5222cc08d88bb111a258c6db8e7e823707841de83bf09d61a8444d8a7b171e330c21b84710a821e7479987771666046c3c646a183c21fe43be8cbf028a050c17788f289d70ef41df803700722f7c3b88437113625846608c9a886f29ec5c7836f8a8220d2167c253086e3ad2045c3b511a20ca401d808b1166072c462878f167e155c2a280d513861e841678039107d0b3e1de83bf13e22f7a0e5c32904a62c42045c70900763d840838a58800304ec20e8dbd11ca235c01d88dd076a234419483bd077e181c473894111b22434462808b11c2000445d824f039622cc2b9838b111a258c6db86a100ce0b3c5ed836f0355072e20b81d3019e072c0a28b2d0f3e1e8436f86e11062219c49284e309ce29ec3a681070ce627ac59a41cb819e074c1de83bf006e00e43888317067224143fb88f907ad000620b83bd0002252c2758961039607745f88c9b0abf08dc118889e83971df40008d1b039513ae41d889b171e13ac2af41cb877a1fe43be83d702860bbc5ef81cb021d252e0008417077a00dc01c8bdf0396043c44f87650faa12c45f941cb91061c2411885f5066e072c48284af112a157a000c1d3019e00040a28b2d193a1e8c18b82370fee3c443884001819e074c1de83bf076a1c2401b803917be1e2c388894b0f62000411885f502d212bc0e5490d827600ec1da88d1065204e4129834b01fa03a4486800a928300ec1da88d111ce1c242548d551166250446289810f1f22ec127878e93032cfc2ab854501aa0ef41df87091302270c3d0814503ba2fc44f8c9871c2224bc66149c381aa3daa4c0c3bd077e00dc01c8bdf130e384444185f318a5250660688e68abf29ec5c78cc308e2157a452c88d071606b45d58f70906b1a0433c881884cf12d41338dc707f31ca444342678a0212d463b826707f105362a284ab160904ee7828f15065200ec46b813b11c2078447188e702721d241e9814d106a231479787cb096a22ec3d488b3111a0e2c4b180670afa36dc35681ab035a002c0b6820f013609346b847a98e0a343c3d4858b020e13fc381841e906b) (ReplayFast.packedGroup 6 0xed2007c00f0b7d0ed62ad87b5124a06344a7815f0e0e293c45e88b9149222da007c55b01a2003c02dc3d70fea243c4928b09129d003e2ad80d1076a226c44a877d0f7220a40a28193099e021c007846f00b50ed62ad80d1129e1ce4584882f0efa1ee40a28193010e003c239805a86cf3d8436c8826859b27b44278cb485831c3479c426b9ebe2ac2116c26b04590afe2408d9c856b0c54629892a840f046c06d8237067d072e4f1874e8237399c3b240e787fa046a022c6871d09010602789f280770c8472340019e0a039c0208045000222ec01d82bf0af628c44d3403b8082000445d838d1e290006000804101ce011401d82bf0ad239a46838dac8077000402080e7008a00ec24a8e690e7a36b201dc1cb118a00ec000804101ce011415a88e103c2100421188dd076a23441c788b3019e1a44318822f1c4a0cfc17782ed0fba0efc3bd8855040d0afe02087430e423c5215ac4010ae214342a388ef096e099e6838626808b011445980411dfe039a10fc6df0c3907661d0878c808b039c020872d076a23440ec82b503b2238c02281cb118a238401d81d3019e0ed446880e7008200042118239067e1f5c3ee82ef05da0efc42a83670ef62374103c81d04cd0766471804503962314470803b03a6033c1da88d10652039c0208001084604e43a4838d117608e419f87d70fba0bac17782ed077e21543bd881d040e099c0ec821f1cd21cf433586cc84cf16442e384670921087e1948721098223746e181d90e0a13647358bd50a7d081e01d81d3019e1f5c17782ed077e1e1c3d6833f0fba21543db8abf076a039c00084230a0632742a1813f11ba250c0858057086d076626088dd1b861c144b84045830a238c02080e700020f4c2b8850d03b202c424e8c5b018224244cd85df0ce6340c34c81bd096e135c73583e5184a081c4628045074a0cfc3ed89170c3a17ac2f68f7b12e1081e000834502d5076628685710dde29fc51840e79e0a000446c80e7008207644598f310d222af42bc8ddf14622faa0ecc8d91e62236401d80d103a6061400080e700821a441e9849d18b62af436a86cb142a377c313822f058200c461281d9118a0e9455887210fba2fac3db853d0aca0634230815f1ac107660208f5701cf3c1401d80010082039c1da88d1039623141e987490f3212740228329040e22cc0ec849d118a0ca4390813907a6061471282eb0daa340c34385650bbe0244508859f0a72108471580751661072e476804081cf236447180010e920f4c07388c50f32141c46e84a90395011646288e3047201120e5c0410002108c01d83b5077e0ef4468832903b222ec0e588b3040f0e3c7228dfb1a0507661948699071a2e945638cff0e8d072e11c8ab11c4a32743ee82ef125a2b8c4a140e7808223646908c5b1e61010678280e703960004020840111ce00ec10388e103c21c241da88d103b222cc10f859112fa14f447784c509bd087e19484c111ba370c38284951c4e0fe46b941d9876a234419484bf118a00ec10381cb0002010420088e711c20784260855503b2033c59d8d13045e388444d88dd1b861fd44b087b90e0a125431889df059a06341fc84830dda22ec0af8cff057e0dea073c8e7008200ec10388e103c2072c38480010a0623742c88d1312fa22cc29e84011ad2039c1228db71b26002a073c40109a2277c26e85fd1b6d010647180410076239c25f88c50f9622ec0e5820711c20eec46583b504ce234407388b2808300ec47384bf118a1f2c45d81cb040e23841dd88cb03c21c24000813907a6140c46e85911a260ed44be83bf077a22cc468853d111a0e2c38883291b6e087c1fd8067001606ac0d6800d02da083c03d80411be22f7c019889b110608bc3ef44bf9e0a239c10388e10642072c00083b511a217fc4598d1311ba1c1475a8bb31b3e0944691421f840e23844738d131166164401d81e10e1204e41e9897d076a14f425f88d0840f087c4628001039608fc103421f8002072c10385470802143410f88bb049e3b0a11fc5470a1a12744518a5d047e1a146e345478a1a1bcc2fd8dc711dd087e0e58001040e1004286821f11361fe44b082cd116615cc58f88ef098b36dc37989c4859b00ec0e980cf07ae0cfc177855e847f125447784210972362c54e421f83960004103840111ce14345c78a7b0a7a19cc6f288ee840f3c1401d88e311ce0b3446287cb117600040e5850d076a0efc1de88d101ce22cc0e980cf040e0f5c712823f0fe9081e01d87cb117622cc1808001093a033c0e988d106521c2409c874907a623e403d8081098a226c4538b8f14f614f433986cf0d4e1d3c2c585e1040e06ec0dc80770e061b0414f821e898b25843dc833f0672064c0c5823d063215244418f20859b3c1447182cd1176072c12584c4859b3c1419088e713fa225442f889b0ff219f40e580010a1a00ec3c6859919c622cc47281d30bda0f5c17582cd045e23d41a2861d0972260a262c301059b0c841a5828701fa03a478e41cb91b23cc447382cd039623621ffca531b16390400541cb8e12000401d83b50776234446581cb118a0ffc45984c51176093c18086950e220e2c56244c58076035426281dd05de0f5c3eb87f5046e38842ab881a898b00ec1de83bf0e122f7c3b88a5b1c2220d454843ff807603541de83bf076a1c240e9894f0ab6))) (q (q (ReplayFast.packedGroup 6 0x11618a8b40801f003c2af401d941a1a7450c400f810e1bfc03781e103ba074c02280d5003a12a43a7800109fa2b5c00788b311c234643ab858b0b52042446883b114fa0c5474f87710faa1f745a0880b0fd620c44968a73136211ac38c83e50ac2252429285eb06d608640878a2504ce238a084c4e102720e3c61b81331861021e03781e103a613f445988e111960ebc7b388d080df011400e871101aa12a43a7800100de1e843d188fd121e1fdc5948a7d13620f5c13582d50fda0f42037c04501aa0074254874f027e051403788d1076229f418a87730faa1f743c18b41010e1fac496810f0ee211ac38c89490bee08644c3852506d501be00e804501aa04fc08387111862232a00ec00109fa2b5c25f801d03c2238200ec8dd0c160424022800109fa2b5c06a849b0f421e8c47e890f15fe1fdc7bc8ab1165229f45f2854b0a9e0f5c18886e1062e234445982d5159e0e3c6fd801d04d6242c3e987ed0cae0f44230806f1c720bc4471449b808a13f406a80010a3204fc0a2849b05aa021c3b88df515523de418c84ad1c52281c3ea8bcf11ca1c5c4f2449b8eee0f5c3fa88fd1ef2131459441098c1613f402283af076e0ee406a8b2b0fba2afc09f8109125a2f9448287f70f6e0c4c596800115ae0f5c46880870f0e1eb40b4830711660e3c24d460b800213f456b855794922382262c3170f75126e68082108743181437c4045808a13f41d088c48883021c4a143a18742110408380010dfe2b5c254849b0eae22cc2c5860a88830c8450743a180022b5c26084c507421bac46583af11a20e246ea8c5b1e523df21d0c00108820e84458800115ae12a43ab858b17ae034445943a195ae0e846808f7c8883000456b84a90eae155c2c584410c17074c0688bd6888322bc1d7844111a1155e1d08e16898b04444654045808a237224dc3a10c15011627e80450aae000456b83af117e1bf473e87570eaa16ac359846109361a5c03984c4899312ac2644557875e155a305ccd51efa1d545d78e8e8aaf000456b8a490dfa0f4c09c88cb1cfa1d5c3aa85ab0d6600fe1908a59025a00fa240c05d05950c1e2a7818c808b003c022830711a2231400784c10646120447383890422375479344818902239a27ec00f11cd12061c48e22808b0c1c52488df1186233c1c48e230e8201147be43078e361c9c469400f8002003c47440f7810e2cb2007c00f01ee1e3a15ac49b060e1e5a07bc7a509021c9c46883b107661c1c39388d114fa241444a87330e6a155c3ee892d062a13f406a80f7095226c415a865b0c1629f44828895058203544c3868303ba3ccc3b940f78e461c9446e88b301ee11823a7c1b70e9d14660d78e2e89031e942408b3f0a7a156c37f87550d661ae43ab85a914923464260813908c222cc2cc81eb093214623d2c00f11891e66160890a8903178400784810f1f231458588e08e9f06bc0da8bd68903234439384810e161c3400788c511961d3c1db83b903ba3d8c59f474f918a232c25f871181aa2cac381c11112b5131654586d4890312041db88ca89032344393800f098a1d5c2c58703077206bc0da88bf090203542548bd68e0723443938703098b16e400786fb118a232c25f88e501aa2cfc18984a9029a24442ab87d5106225242f984c48e072344393800f00021c0c39986730e211d3606a8bc118ae2442388c7570b52166454589e68e0729243ab858b0e062aa403d85988e07226c4b0888f10622f0459588c2801f000400788e88d1f16a43a8820b94821b4207bc5a5010712642bb805f8eb2179435c81ea801f020c378868f0e0e1b9409c8ce306be003c02f842104be1304472851711ba2384581854d01821cd41a5888f04fe094c6cd886711c60c0c46b405f8de21b941b08de10e461c947ba812d07a604e401fcbb308c23ad447a8a8b0936017c01f834b014e03dc105400f8d1e020c00786f10dca0d7c6f0884111a21c8c39284610932150c46e84a915f62eb4459834b0aee07ac13e85e50ea211ea2a1c6f11bc22ecc54585428d1f003c337c8d10bc30ebc46545998eae1d542d48e7a8107020c2afc00111d1152603181a48107003c46883af07660ec4041454781a22c0a29fc66b0c090b361288b1a81072344000853f1166074c06889f70ab6226c44a88990f7220a442a8193031a2e240b284bf11c20b342e4859d0106268229fc8cb0dfe2344387853f11c207842a68a5f12f9150e1908eb51b4609446ca453f8a7e232a1fcc7570eaa34642d483f88a7f1bfc260813914921d5c3aa8d190d721acc2d481eb08c201e424c85770a33018c2f485190a572a2c5c94437825a29621fcc6b90d6607ac03c84610aee018c57743b58a722622152c323070e0dd40b683731bf6061447083b505420a9423081eb00f215dc77743678eca01ec3b642b38aae0efa007c00f03a610da02dcaad0ea9003e21b855b01a2016c00782d505de10dc2ad836905660fe40da836685670b542ad80d111361ee40c6819303660acc3c387ad0a5620b2262c00107722f044c2859a897f292446e448194922322237c07908cf05b4459443780020ef47848323077a0eec1b98e43076b0c8c1de83bb076a0ff67ae88b287f30b045f383bf8d021ce21dec38711650eee39388e8876b2eb41a6400f8b7e0ed43fa800f05aa0f5a1dac55b01a2000448789ed1712) (ReplayFast.packedGroup 6 0x1ae436180790bca026c144825f0556139c37086dd07a20d5a155c83b106e1fa43de83570dbe18ea0eccb6b199610720d9c1e10d420ac2087c3f9021d022e045800f11b222ec0d9857f03b219cc50241d9801e23640ec88c50f06238c11c857f0e361bfc16c88d1122a1f6c48b873f1a0612dc1558d030e361d543ab8a070d721b0c2d588e5084201e42f68dc10c3a235c1f28cc485b3003c46c857f071e3df20d9c8bb01160d443a488e70bfe23141d388e30cfa08e40d982d90e0e1c9c24488d0836708e433e800f11b214f42b9857d0ad6342447084610fea213c0f083f90cae32fc78c873905de0bb455481b3036e1b6c36f86e1111e226c44a852d0b8a258442f8c9b17ee187216cc08b1176239c2ff88c5074e238c11c867d06a21d2416c81e107f2043c46e82b70fba241455b8abf10aa1fdc44a8cbf0e66330c39c82ef05da2aa40db870d0aa206d4406881f0286171c21a8490856f078411c867d001e236449e8cf1067e0adc36f83171136225444c80c101a60bbc176877d10be215464c861d0c3206d40db83e509be140c0a185c7086a235a16cc8bb11ce17fc46282390cfa0b64468870f091329dc48a42d991ce22ec2ff88c5047219f400788d90aae122446e42b7847219f46788c9b11361fe43e783d7056e0b645f844898652238437f87550d4e1ad435c847311ca07ac51988d706c219546e08417020e31d442d43a7811622ec47385ff118a003c46c8489074e1bb437787070e4e1c9439188d11d2a13740608db71256091448289570c5d122600788d911ce17fc462853d0ae615f42b588e108c212244688b7513ea08bc719889a874f022c45d88e70bfe231400788d9074e078424488d10e1e0fe433986790b2623743508cbf0eee1fd447e8925039a329a350c6810cf21c3c17782ed0b1a25f42a083b3130d164e6b48c250dfe12d424a8ea70df2221c20f85fd001636dc6c78e130b563a52244c00f11b2239c2ff88c51ad207841a8874906d2122446e810f0cf21a041588cbf0eee1fd447e8925039a0ff6409870d194d073644181cc85631a0433c81e105de0bb4158858d07fa1f543ee8831157e21542e385c30a822aa440681b5103e13a40a1842b09210ff60f0833719361b6c409854112f9043e0f0810f0d4232fa087c1e105de0bb41fe810f0faa241441888950e66320c55486d916410ff636d86e10e66223c4188c8316422aa2087c339066e034c0628231021e32645aa85930efe1ab41fe87328d5b223c44d889910621df442a84e90286171c215803c891312d474085fd001636dc35643f98e1e1ccc559889b05de0bb44b083b3125624543c380d3018a3c2a031cd69184a1bfc25a84951d4e1be4443841f0bfa002c6c785ab1cfa118474a869300c612221d3c8e11176239c2ff83d30f220e9c37f83f88f23238437f87908bff003c46c878d0bfe0c8407d88d1069635dc38788f504a6238c33e87a90e4a1c8c230857d0f2e17b467188e48f5304a400788d90dfe1be42f587970ae615f42b5819d08c22654335812d0b661d723cbc8e3045e352c26e408b8f2e022a3d2c23912251e5e00788d9119639b41524783830a003c3968e5f0e362faa1fec70d19861ccc39c86db0aa20ff2350c7f5124e2acc3bb88fd0aa2150436d870b07fb204c0e6c339018a046a045c1cd1176232c473808b118a07760ee81e1197e1fd447e8925122624446618231046e03143b2876f194e1c3441a890b0aa2249a0eec3b9076e0bbc3e8892f03b9022e00788d9054a0614393838707fa022a293c67d057708e46e041dd922608c40ee41cd91960734152c3af11a1073646582a511ce073445d41dd922608dc64c41cd838e003c46c88e10ae61a8446287270c16266c46b81dd039a238a0eec3130cfa08e449e8e890faa1f6c32a87e1122e23941ab86fb0f050736470800f11b215cc0e3899b0c161d243c886fd0df6237447288d7082e071c00788d911c215cc35088c5062607740e68139076e0f5474f87710f92212c15d83570fce1f0427384e90a4e166a15dcd690d4223141b4825f04c636841178245122636dc00587db02e21f340d2805305751e46393874e8d430e1c350478384be1e0a3c7c5ed07ca18723c1c7550b321ad45ac88e51b82235a3a7c7551a321664359830d0e333abc4f3466f92323702152c2a50cdd1c0e2c586a71af5196e38189108bef29a45e342a5919617dc00788e10c1622ec46c82a5118a0c4c06280d3076e0ee432d83d716661fcc3fa80350fc223f41ab891304be08bc145465b85d60bbc3b6831302361f543ee87e1157e0d5c0a1825f006a0a32305c8d9020e044446e8dc30a0226ba2fbc8e1001e236439382a5118a24443ee8abf027e044425f42a58e921c9c07d82a48ac308f466b42ab8b5e331a0b6c75500ca0aac17382c6822f223461b837306ea002c14d816d022e38122a4c8dd0272041c68e8bd917ae071c0e985491165157e69980788a9703444a3454389421b5201fc3211bc21bfc5d783610eae1d540e186b300f200fc2d9452591ba150c25f44fd95ce235a133c6ff04cd131637e8267940a099c681449b8dfe1662239c6ff18423aca21dc19308e61cda1f8c6971ea90f463f2863a85e31ad43ac42d58ce6279a135c54b07e1099e2d5875684331e4421d41098d261b2a043ca37116501be24c869b0d1d)) (q (ReplayFast.packedGroup 6 0x74c2f68111002e0ab420b8655196e099404583b9047e328421e8d41015d022e1f78037043100fe47380170116238c00788d904960c04465806911ba044401f81d3019a23842aa83af11a20e1459b80c11df204fc5ae87a100a6354a066c017001e2364180803f030a0f4c09c80cd093a14345c88b991b8e108404840cd802e003c46c8301007e074c12588dd1196235c20e80cd06ee2392066c111082e19541d68cb70f3e097c795814281630ebc1bb88d111ca1c9c2f686550561022e00788d90496022c05881d880d3239c465801700d2231400b80cd120a2444067810f1165033606688e10dfa1fdc44a8cbf0fa20ebc6f6807b11a216c4393855e821f1bf41d78ded11a216c4393838b1dc222342af8d6b0015033637e85a51bd902c637687250e461a3474a862e80d3003c12588d9096a1bf44658301007e06141d788d10e4e0e141918b370df203f477c8229045601a45ae8093051102be2aa88910e72249c247888f10ce0b4c1dc88f881170c041258bfb0d2a18c43668e9114a61b5420086b904f62404252403f84960ab445985bf073a33ec378816d12d9005e066808b002e02bc00788d907a600fc38d86ff0e920b5c1d287570eaa281c3598e69140a311468184b70a723a046a88884807f003c46c83d302720c8438d86ff18a23be41a5825104a635dc37c80b1021e146c01f8a05087e099c7b6410f8e360c8437f8c511df235dc1a5825304a202c401f84d8816315c41f880b109ba143420840af91ce005c46e808b116622ec00788d9019a0d443a483d3027202bc462810f11c222cc06781d3001e23641e981cd0a1a235c20e826711ca06cc37687270e4a1c8c468846112561f6c48b82b70a4e238a15bce95101106ce24d830d05aa06cc47182390cde0cfa133c2751d6106ce37f874e821f033c0e98555021e38840d98978839b22cc06788dd0272073425386ef096e126c18684a305aa099c2ef858b059e238c11c82f1056e235a178c33f0fb6245c3ea883115ea138c214842d0c3d0b3e251830d1c1e1c6215bcc871dda10820e6c1cd0e4a1c8c6e3846109ae1264576847f142229a42ef8aa713cd073624d830d0946099c2ef84d7039a16841fd8e8f1205099e29e8dc71842383c4688dff11c5073624d84a30dfe177c26b8e6b0b423094760841108fe279a057c6ff0f1a31441d4872718621d5468e8d48802f022c0668017001e236438d8e7d061a0b5c1338e690e7a1acc366409d93ea24bc495401791ce138445981d31176003c46c83510e920f4c15588e10aaa073428188d7013a23140678e210fea1e84427851907ae04fc6c682ed19ca02bc5548017113627d204ec4b50dfe1e3419083a91bc21c9c740809d0eaa0b3c420853e839b22cc473800f055623842aa88d9096a074c45d86ff07a604e41e888c5019e38843fa83d705d6073446b82f1092a238c33e8dc9056d0bc65d7858705b311e45c041cd9c42213c3d08b651a3633943ee81cc8557138446c82ab05b20bc420f43d1896a138437f878d075230c43938e810a4a210401f8cd0875b044441884e90b1637b20eec0cf06261e9a066c0cd011607721d3c245050d0d361898c6083bb22cc0e988cb001e23641a688c50626033c0ee88dd022231821a9c3550cc10d3638d800f11b20b5c465838905490b5e6fc8e8a83bb1c6c37e84c50ad239a468186b310ea1b342d88a8a82ef04441898c62819b022c00788bb119622cc47381d302ee238c06688c5019e1e940ee87dd11c22afc305813e819b239c0bb88e3117619f404588b311960b5c2aa8739113221541d788d10e4e033447286fb0d6a1d742c58c8a819b232c04588bb11ce05dc47182d7116619f42aa873911360ebc46881d3124e0bb417783b90ef6207444c88550efa0d341a98111189e050c066844086a71c9c46e86fd0eae1d542c585ab0d66171478b8460869b17b433e85550e72225442f889b0efa074c49382ed05de19546e0801f1122185c18bc23308622c1c0a142d79196003c46c83d30272238416b88e50d6a240c1788377083a12742868a111b8e1c8c66442f18b4a0bc216bc8b311c2003c46c83d3027218cc16b88d7093a143416c842101222674227856309aa2e04023828313510b6637e85a5176e21d46e342d78bda195400f83af1bd608fa158c7550e061d5a155c8d911ba370c28082d6847f003c470860b0e92074c1db83b9097e105c65b835304c608fc01c81430f3e20c463a8ebf09d108fe3c5876d108e1d9406184b11b022f5c386859a82ef22ec04588b311ce232c1e9823f118a0eb40ee80cf12221f543f0831303a6003c470860b16920ebc1ab803511a2097c393874f051a0a2c4218a8b04aa09140bb800a847f003c46c88bb1166074c47388cb07a6094c15586730cf21a0411f8b75177e15543188a530c5223942068e9500161bd428f80a901d2204c71a834d0fe61fd43fb83a90fc224943d1882314c62654083813f06ae033413187648557094c0e988cb047e155439c888f113622643fc877d10aa0f5c17588910b86162c245800f11b22e643698ded11ca1a9c37386fd13be237446b8111082e050c21a8c74847f003c46c825316ea08fc0ec88e0847f1bb475141d9801e236411f88d704a62dd46e388cb0c160764472874f0dce1bf44f5862d11ba3a5420b82a50b42215c3ac8a8b0d4e) (ReplayFast.packedGroup 6 0x2dda0a6c70d02990e7e1c089c0873b0c5469e4387894201d43698d290a850dde18583e10dfe2aac4e48e151efd0dbe1c183da86cf0e046664363808635621a8c26d074d0d1e25a850509b10cfe1178b6686770c9c4d541c9821a072409f42f1869e0d1c37a8f8085bf153c57b42bd857a0b7c15442e38a9a3c6216bc73506de1cca16ac1d509d50b3e0628f7685833de43cc4215809e141438281271961041666182b30582204a038c4bb09ea2a542d581048027044406a8313104a20bc3f0883112c21df41ab8b710676050409f851905b6004c042894300e2105c3e38214856b0c5438a8948856309546cb42ab9d5a338a133c4bd024213ea108c21105ae1c747344249896212bc6138cbb0e2506d618189211b8104661ab81b50231051e0a380b3185d08fe3918c1c845709dc54d8d0a8023004447442299d12246c36f8b1284331c3c4a4420f8072077c0a141eb819e313a0f0c22f047222d20ecc58b18f50736497893c83671ca421c419d921e24945e2419b89421b4a0cac67d0e61060e18a893c82db076c1eb4167864a0d2a09bcd670c5d04b637f835e82530344627411788222c8a087c6fb1ced03ee22d845f0d4903360028009023a0974070815281630c8421b40af804a376204ec13702b1024607d80cd012235dc26e40918dfe0c8407d834b019a0244124862300fe12e4087409181f60c841a583490dfe033404883fb022e01fc6f080b11aee04a426c80790a061444225850d088e04b413a827d013a029c0cd80ae825b0d8c1468d1d1dbd045e37f832101f6020c1a5409181f60c841a5803106920e1c0668a3b0822116c0588090821f13747548ec50df1033606680fb1aed0336291819d0afa15ac2b986ff064203ec0878117001204a423089950e46033409686f9013a19ac3ae41178dfe0c8423087230df2180c166800a821f15f42b586ff06423aa423040f7837604ca066c72318e502c607d8c0f0dfe0c845268de1069606540cf8bcb03d635dc128824309b213740058995025204b4107851b0142026c1fd828d04ea0274057c0af10ea1182057c7250a7502762d9853708be0e82048c6ff0642069456083608117094c1474083843a08841af405b8dfe1c9c02d888480df1a4c36a406989b63b3c26c405f86623cda01fc32d1771005e7358c248023005c00886ff00be0e7c01f88c480c70934240403f801e236438d803f071a23443a4897f1166033c0e9869906022814484853d1cd223845c888750916162c2e08da91255017e4738017002201a4462805f03a6033c15680630e4e02444684063801e005c0088069118a017c0e980cf00c61bfc3ab80af0b16234403788e10aaa38844278c8a80df0ca437f87550eae162c3598069118a003c46c8dc7093616a42398361020e15243708c6080c71bfc15588e10aaa027446887270eaa1d5c73e86b30b560ad4230405f802e004400788d9027222cc031806f11c2078402f406f81161c94391846100de020a045c6ff01161d5c05885a91b6e2f640fd405f9166018c00b80110116234403488c5001e23641568139019a1bbc392872308c215f434d80910182280426e83fb08ee146c347805e81230ecc1d883150121033600b80111166022c46883b3076201a446283150e1e1bfc00788d9055a1d543ab86b30d72162c05780c1018a02c4470897d0a7a15042a880cd00f201ec47c878b130e32fc55987b10cba1fcc0b387eb06d503362d781c1037a118403381a481631bfc3aa86b90eae126c2b981eb1a3216a403081a51582060c05e8360815f0ecc1d88315002e0ab4048c77301ee23e2031c00f055623840f088d9096a005c180801100d2231437f82ad011623441d880910766018c37887250e4611842be869b1c4e235c05780c101a6031426e840908ee0d84368812d0d72002c7ba821306cd02be18a87730f5e2c9a031c0170022022c46883b3076201a44628315001e0aac47081e10dfe23641568e7d0eaa1d5c03d86b30b5623e42308cbf0ee615f43fa80d300c623f464c8cb911c5024600b8011011623441d8800f055623840f084e100d2231437f8351055a041c0da809100f62e9c73e40919bea23e4062877281171c9c194838b12c61a6c08b40698dfe003c46c832104960d2c07e80e905c5004600b80111196003c46c871b007e0e34152403f9b9a3a2a008c8cb00d2237408888e7001e236400b83d302720c0401f88c50626004437486e50df62394210808b036608bc48987d50fba1f8455f835704be0a3401a816d021e0242045c313002e0c04088800f11b204e446b80cd082e238c32a80af196e22cc1328263016223840f083b9087a31840458dd28163195465b825f0bda105c1898111001e23642b981cd18c202c4060803509ba0a141f2822f13a9073600788d9038e0a942b9888d0f3902c659382190182324a008c313002e0c0446e81110162108c0d9822f12261f5447e87e106ae0edc1dc83af1bda097c468858b16b21c9c2cc801111c106ce1898111001e2364143828f04be00d41ab87e30fce23f455f8911019e22cc087816d9cea2382087c49d0a1a15cc2fb40b191ba003c46c813911ae107406680b111c503361278695143e247c318840d00a100fe00b88cb001e2364125803f0dca0ebc4688385166e03f4074887700150246180849d0a1a02445c88dc6815f))))) (q (q (q (ReplayFast.packedGroup 6 0x194420e48c9864e3a6a461c7c306e922fe2fd83a2917b15544bd893e8cb3001400480e90cb21374286841091731c145c18da2916f09cc51048b58cfe19dc119890a84b7094c003804306c6096c145835d85f209ea070c0e1023e0d72103cf79040d05560e18154916315c439f48af88aa11dc22948a795161b42170c44104a618b4012802f06c621040ae8ceb05c22a92452c62708ee1b2a451c6290d9a0ba45b148a18b421afa44fc565111b15d4230488783e2169c2f34885861a0e1a441c3211dd521b61858b80857b0c8c1ed83dd061e290c0dc872906e2267c4de82bc82c7058c0b2890a90b30f6c1ee81f1061d215e28385de90a707c41028078908f1f7c5f548418882094c4c68ab8907f127422a483b9232149a41bc6d30daa198c21e45dd8bba0f82413c39718fd208e3878930809b0134144481f95161b4a40dc9130fb6241448b8895156a187219cc55516cd0c661bf83da815b15843068319129202b419c481181ea1aac0ae8edb16311e9e10281f10f4d202e5ba8ea0901312dc2b188ee8fdb058c061818c8fcb0e4c51c44318a8a10c235fc5250d7d1a2e200868b15421182346c523096a1a321fac3f51002204a04ec34712a60272388c31506720f0c2dd871112ba0f040f2c08503c91f7e3ef87e511a91fa652288d88fcf12642f447e594621a44376830b15e6189a243c395090d1f7e0008ad681ff061407f47d78dfa169428484f48fa70e5439047cf83e201e23e5c25314051f2677c834a8f7b094c5ba47bb84a616fa3dac44114b91a3620d868c8f631bf42d288748f5f15d43a347ad893a1b52262c53704de13123d4c45508a611dc23047438ae21d0a3d3c079061e163c36946db8a26080c2f442b788b60ada295c0730a5516e628586da8213125c08442998a220a6228ac5b90a2914762dc851c8a2f16e428b42098b720822106c5b90419161e2dc85868b0b16e42c245838b72160a28dc5b90a3512962dc84a48b6b16e42da45b38b7216ca2dbc5b90b6d179e2f388e08bcb179447045e38bc623822efc5df11c117a62f488e0840308044704205840a23820f7c1ef11c107c60f888e08b3f167c47045678ace23822b2c56511c1158e2b188e08bb317644704203840623822e9c5d311c1140628088e08a13142447045078a0e2382289c51311c117462e888e08bb7176c47045d78bae23822eec5dd11c1128e25188e08bab1754470449f893e238224ec49d11c1173e2e788e08b9b173447045a78b4e23822d4c5a911c1168e2d188e08b43168447045a58b4a238224cc49911c115be2b788e08aef15dc47045758aea23822b9c57311c107de0fb88e08af315e447045cb8b962382287c50f11c115c62b888e083fb07f4470450d8a1a23823d1c48318991a2e3458a5c8bef1a742fb479f87061c82262c5230836131213bc51104ed1a0e18783e08b870c2c5a8458d8b92170c047858c874f0e9c341479d880214444cb47998012001c07f4391939209c456489d085fb0bf41c883da85eb0dfc17a41318a46106c0984797823e30c23c8c0491efd1e0e174827a8eff0cb47244777848609bc49b410f8a6e09bc0874773864a090c1a5475d89ea1d6420f849a84330c6c10c474f83fe3d22398c04312711c8618583da86bb0c844e889c906ba054a155c30b05550a8e1518078875b11f423c845684ef100413b83ad048a0954210800b096a038c26d471981b23a5a389c5fd001513462008c2309a21372381c52509361d52380c4410df11bee0b2818c8dbf07b418746db8836099a360c6910bfd096e190825a8d7f126c3a945998a0616621b7c72107060dbc55783dd05ee341235dc07f16dd1ade18586870a8a1b32115c5110455085610a841f12ed1ad609189ce8d632a4c0a546ad84e601e2350c02d01fd1a7e20b8b711afa2b9a17ac3dd07b607b417a422d865e0a84116468f896a148c37c459580f2290c1ec41af8b2a06bc2e1468d8a0613d2337c4a1198919ae35c87588cbb156c06c8633067a1f744828cfc8c671b6c3708afc870f18cc1c342ab85562392087c10f11c902be31980ae803b00744724651950223922acc55911c9193e54b88e4847718cc11d464d979a2392325c6331ed9192634f88e48c8f285c4724645957623921b2c36511c9190e4b788e48c833ab4472463f961e239231ecee711c9188e75e88e48c3f295c472460b95aa2392302ca1911c9180e5e188e48c03334c47245ff977e23922fccddd11c909e613c88e48bef2f8c47245c5951a23922dfca9d11c916664ff88e484e709cc47245938c8e2392137c26f11c9106e20d88e48b1f1adc472455f8d7e23922a4c6bb11c9151635888e48a7f18f447245378c02239213ac27511c914b632488e48a4b1bec47245238e02239228cc633127509ee319827a89d7193c47244c98c9a2392262c65111c912fe32588e489371ad447244898c8a2392240c64311c911fe32088e488e718fc47242238c66088a225c6330c0911062fc88e4884318cc210443d8c661b0220fc633083d10e62c784c6886f0c8c1be886c886b0c4c5ca44318d0a1b2a204c5450991061e0c3814287f71b944dc43a1809e049c1d089d113910fe637f871b0ead0fc626984d502b90fbe1cc8dcc87a3345448843b38a9a27d21d8cdc918b9053e4e4814f13a10eb62888e50874f158440943a18a16) (q (ReplayFast.packedGroup 6 0xa446b803b04da09c40a48279001a1384210802f016a235400088e9110605ac0488a8b00f20944250866f1a8e1b52014c149003609e400684e1084200bc47188bb016a2354468800111d2108c20b802904be09c4136830310d221bc42e87c116ae01fc4628883151601e4048804911b2145406f89f917a202ac45a4091864202d446a800111d2220c37f83ed01220b343c68d771636002c1d4811f132a1c6c0c086f908be088a03fc30310de1f04434885d10e2258432a84170bda08e418a82bb1b8a0cf433f8677015620643b78293043500a60a4801b001a1384210802f11c622ec05a88d5000223a437f877f00520c841958c25118a010c11c828b00fe00b44e786f109c21bfc083812312762364329891b0ead00a605a88d5000204b4474401b801a1384210802f016a235400088e90dfe07ec46b801b06be02d446a800111d21bfc3788c2500860a2c01489cf0eaa048c73d403b816a235400088e912663dfc61289cf1ada048c545401b84be238c00688bb016a235400088e9082e0c0c434886f121e21743e0803b1efe0c3425180a70a1e236425489f907d62b745e88f3d0cfe19dc26380ab003608cc290890a8077097c006830310d221741908c2506b22314021821504722f4446c402f81de09c401d802f121209f437a832d184a0d6468680431de2054a01dc0ef04e202d446a800111d20ddc7bf807300750dde37a88d3184903be07780b511aa000447486ff0efe3434005836780860a2a017c27d001a138437a832d184a0d6454d8d0d00861454316802f02b109f605a88d5000223a437f8f7f06c20124186811f1a1a0a3a13cc0b511aa000447486ff001a13841948c311b3e1c9c09682791efe041c091825f04ea0c34210814f11ae09f41b188e284fb000447486ff04f90d962508efa84f3309405a88d5000223a43cb8f1d02590956017815c8293095413c8149001509f652f8c4a82930c040a44279816a235400088e9065a047c5074255816a235400088e906561e44004832b04da291c7bf42018b4215942f241a18372213206fc7bf10c608bc49c40a784020124053815d01be06842f4421d8dee1ba45c242158a1e03cc0ac41fb809e144c41f414f8cde00c4691414b97fa0eca01dc66f1a461284545814e801b237438281271c8e1bdc0068509184a13e45da85a70402289a006c8dd159a234401d81270c46085412a82790002273c1388e470dee1c1401f81fb118a002c46c88e9001a010c0a588b303b609f410e84f902b216c45bf816a84fb153c06c85ed04be0c442858925083e0fac32a8ae11b56275c412882f105620a42c5823510ce1ee448b88510c6e0c1c0c985c10cbe11a40b1425591ba049c31189cf04e2391c37a8705007e09e40fd800104fa142c00588e311d2107c02182551b5616ac1b3815306ca37bc317436784aa010c553828e84fb391c37a8c25043a234c4714279816a235210ec1271c8e188c37b841f15c9053e31286d480530c3410084a3005105260218b9a81df09b41a886b5151500a6014887281c31c246a140df8eb617a205ac14911ae03840fa80b501de233a05ac0e10722052446b88d9016a037c76340b581c207d413c8391016a343447185ed11ea23140a488d7009e08bc1bb88f102460c3c1b388d1062a33340a7839b072e239c45d854d0e1e19f4261414f81c2052446b804f06ee048c187836703ea057447883a1199a0e6c31e40e1872202d447a88c50292235c1d088dd009e08bc45980e111a2053c46c80d914961f744968e570439053e1c8814911ae13040a780df1231053e0a488d70a221d3c13885c281c302d40a488d70722038403f800b029e00b4288874f195a367a0a7c391016a22cc47a814911ae013c5bf837704fa053a1bbc9d11392054a13ec14911ae0e8446e88d909520e4405a88f5118a041c13e85911cae3164272427d809e08761018513123903861c8814911ae037e10e85c2816b052446b83a111ba013c1c8822f0012038467a832d023e231446c8a0f13a223a44e4892102a6247c06080df016a239c4598e57105e258452588d1070627a20a4c3910292049c4e889311392054c0168eb4829f0ddc4744149829209f40a781230d0524ee20b8b711afa2f420a4c149123a271c4e4414984fa047c2118391045e09e401180490292309446e800b170a091437488e31ade1efc46c427d93a22724498815b072224ec4e7827d03c924ee4e889c91262054c2118515139a0fb2498c39104fe273a492c98f11ad0e461c88b689243013c289815a87231b7c1c8491d923a0f8248fc08d12312476676830e8e9f27243a78a9302ad246e29785b292330fb446c46418ab6067231ec99911a2237458e88e686cb00bc612427986ca18f4024864104f12436064856119c904de12a840d026d242610081ef00f1081e492820702090e9615683a485db0bbc176876c9207143424e85e892031e9c2f248f38616022a478c51316f123be0bd837091db12c408984e491cb0bec1398286804f069c01381a891c309bc00548d384aa24723c1c30b0b861b340278a290f0522d600d88b4919f013c288815c83cb080c1f04141827e07940a043cf845219d447e885d124a0cdc66c8c7907f90b6e1aa82db019e24443ee8abf039205041a68085079d103e24c840e8ca308143d381f1093a01e42c7827309d6) (ReplayFast.packedGroup 6 0x2364462826d04e222ac474802900960084080813d11ce062c46e8d3500d222cc25c8d690015062e75a88b90dea2a6a09ec847047615ec2524101804223a4158800b1d6a12e403483e1014608ea034c8e71156237428d8d35116636dc6a280690c5623445ba853d062a0cfa025c26d1ab6002c04188d9080209c475a84210cde01e469286e713be297413f86911c9a239c286813d07c100a647488d9118a09c412f88e307b6012c473839b07320e0c45988bb11a2033c11c871514961f543ee831f0f6e00a446b8387047600841f08079092e07540de81b914621fc468184610e7e195c29e8193031a015c1494029819e08e452587db122e1f743db87d50fd60c542f686550576007c014867708da058c1b582af197a062a025c5ed11d209c412f819d11ae0084080804b0075067601088e9034222cc4748885033906861c0839711a20e7445d419d87a6033c69a8b3b11ba226c75a88b912c2011c18881e1067904f64558ccf01ee06ec0de88b31a6a2374382850309f104be250852a8203235c20f80cf1a6a15540ea8d0f167623746e1858b1a3e223c44d889909fe219c3be8855020e198409e842b0b9103de37b86e9097212d407b83608107020c47388c504e204041f08425199e01e445980a301360a3c1178d310cb9040604188e71156231406a8271004215341f08ccf033a22cc42782df091620da01dc03b1175020e26088c504e222ac6cc810100420dbc4688d9911660c5413880830dfe0f841fc871b1a5a028c04d86d5051e340c11785ab025b029c46e408381aa0dbc4688b4711763664459827111d208ec1f080a300f206ec0de808311c61a444518d0d065a0682041c54f062a17b411c8a4b014e1f543ee88dd056a24b438284a715b213fc27c844311ad008604187cf07c1002600d814901de0874462802111b200343f4812f0011012e32a804a8013231445589cf06be041c38286ff11ba23a42548009025a234438a820911ce324413e839715f622ca104c39907c2071c104400986be1c1446e84a911561bfc47489cf020e36bc46288bb00120f8411181c70a7a082470c839b0706209441788b311a20ad44b087b90bea17cc5258193031a08dc149c05902c500261af870511ba12a445586ff11d2273c08388c511ce3244384800904fb0f640fe8d55116500261af86ff11d2239c38489cf020e2314455870511ba32443728daf07c2239c45588dd01ee07f400488b3075635fc1bd8673155a1b32111c7050dfe1b9437489cf07c206ec39f88470446340c2db853a84131c1446e88591a3e2f5a097c1491d5500ee1cb88b2805308e44eb4021843a03bc0a4801b001a008447389cf005209f4196832b184a0a4c09786bb00760f842bf82090ae10a4e19682cd139d09f64e788b907c206ec07b80791b4a0a1c4e780b3001200141af86e704fa097452e869d0d1509f61cc83fa805323145ac88e7010601cc03d89cf098222ac46b802911c617b432a827d1b660d7c46883110dee0cb46128133177a00b4018822f0d5600ec278853d07c239a472f83f9038e195c06788e9067a275c3ee83e9078e0f243db86fb130d09f637487050a362f64099821b800a35ba041c20507c100a63488e650da9008610e80ef0292003404188bb118a22ac4e7810700520d7c37b8c25049a36c4142803500420094023803b09b609f428d8f7509e2086c13cc66b11d1086e10d88271165086e067821a8053020c45d89cf11561ba438286ff11ba23a41ed8397116634d4149827904fa136c014828c84fb17641f0402989a6009413e844900520a1a13ecd6f049e0a1a13cc9cf04f21434166800504fa0a32166c0f707c10a4e3cc80b30016093449442799cd63a1c26c412d86520dfc6d98daf1085020e46288ab055a020c4718279065236cc6d786e516e622cc06783291b5e1b941bd89cf020e04b447488ab050e35b414683511a1a00d4059829300a21004656821b0a190a4e55680751cca0aa46f486ce84f3273c468808311c6231445582871ada0a341178d0d184a0d7c373827904fb014404d83e084f329746ef84010ce61a146b2881708c2033c13ac56b1165020e13a88dd0e0a181c15682871ada020c12e42758c0e0ab427089cf07c203dc002800904ba0a1a111c9cf07c203dc10281bb000a002412e828502d6014210ec0ef0292006c00688ab06422fb4474821d045e092c12988f5048622ec47185ed04462364607878d1df212e4459837d072a234447387150cfa09d439b88951132217c42a861d1b820f9446b84db0a1a0d7c68f8c8a84eb1e341ca88e7181e22cc25c853d0aaa136426e86590bba355a111c0ef043a23d456888dd04a6238c12588bb17da23a400688ab09521f9445980d10446293405989ce84470df41ca88d111ce156c38a8d36843b0524143421b83aa34aa03fc07f115508560df853a82930c2c07741238b46179208fcef9163503be46a800d01bf0044455407f8022235201dcc250ca600b4494402f8fba1f6c496891719ed00a61808859058a1b5200dc00d1156006c008c0010021006e15588d4801b003413a803a801b052445d80b511aa09e4468800111d200342708421005e238c00d802911ae013c01d827100fe231411c8315012201cc7bf821d184a1ac445980a718da2362053ce5701b22872048ca8b1a4601e41b289be80ff))) (q (q (ReplayFast.packedGroup 6 0x3b8a372c71710911b8e02788f28dc30af418c40af800e02ba36dc3131a79098613087848d7715144c846b58b1e09cc321406f893201ba358c7c306f507361dc83b7062623e40e687d08d4b0c4c465405b81aa156c02d84ce8d470f14468469d8cfa0fac06a8239043e36d437086dd1d4a35e210fc2390cfa20bc4158961122e087c6bc469b81aa1c4234cc18311a103de6c38df301ed19be1f5866e8d2b0d2c07683a88d170c54387854d11010d661ac828c8cdf036412e414f80e6150c337814f1a8d1a2627188d0860b0c1445d43a19bfa22ea127c24f11750dfe1bf88ba855b0e8445d427d855a09f2105c20b11750c6618c88ba8cd73b3445d42f585ea22ea330cc091175197e52088ba85fb0bf445d43ef87de22ea32cc8fb1175033615680cc81f70ab407d4653946a22ea179c2f3117519263f788ba8083010445d46458c9222ea31ecd2f117518be4dc88ba8c17182c45d462b90ee22ea311cb47117518861568c348c03306445d45f3902a22ea2eec8931175172653c88ba8b8f2d7445d45b7855a2ab22bfc9a3117515c615689be80c3018445d405d80ba22ea036c2ad00d90a7e14f88ba85870b0c45d456b855a1a92032c06511750a7614e88ba80d70ab403542a9855a0aa2165c2cb1175019e03388ba85930b2445d42d185a222ea1d4c2ad07510eae15683aa8a8f1a2445d452b8d3622ea290c69911750b1616288ba871b0e3445d4385870a22ea126c24d1175090612088ba848f091c45d425784ae22ea180c3011175092e12588ba872f0e5c45d438b871622ea277c55b167d138e51188ba898f35dc40844c38a12178a12ec70f0ab6133c417882912c22254525825d0c1a26b212ec829112a209411a823d0e1e0c544d689490cea19ec12e448780ee07b476942c78a0a0b1a14dc29b11750b1e25a89531cd6002a0adc2c7117502ce0ad80b302b91216101846d982222ea234c6f318da1e72221c9090fcd10de07a8d8b16310e6673885c6860b1a8c1cc8305090a29e2215c6e309c510962cf85e2881f12743d344038d2622921fdc5a50eb1096612c88ba87f3282445d43d98d2a22ea1e4c6e50dd61b9c34788dc867f127419f424f849e337a1bfc30506fe0f7a1e3c3b50a5e179a1dfc5f9108e398c17243b5893a1b6a1d9c7090cfa1cda19cc31306710e861bf872b03fa159c0ba802711850e762208def14ba181474a86010a8a148c20e84ea8723373c73084b7090611821c3c7d912290dde49a88ba86df07ac0678e1a86d70c545a14365849e22ea1b0c6d308f6027e2528e6500ea027c1acca2904f50d4624e85de867f24242f3432b8aa20efa18ecb6d11750b963ef8644859b105c418886718363cf215ec30511750ac62bd8b4a855f0dfc45d42a78aaa317a149c5550525095622a89b508a6028c12a429383b6249a13ecaad054e0b94264426d873222ea08ac765022a1db20f1c50112bd073e0e781e30f0d097625684ab121508ee00d88ca8447127420740a5814a1292031c24500c508761978db70ca5082646c8211073623520e0c4dd0382137a0f0c0091195070625a851a836b0df415e41a1880603f426d419d8a7207042d9418b896a140426c416b8a1a20220a4c0f5119d047e4b488888203097c20e84e1023103de385870d102502c618e8e3a81231f7c38040838a0231da034c7270e05018e2fe89de80b720bc4b08b2a809715a438f84b7185100fe2b48a8e806325d44de88f51df20d3a004c14901de00241388021005223a400b800904da03bc00d800d006223742c8803f11ce1c24025811f011a2362025c03f11ce22ac46e842104be08bc125827f04a622ec471867d036a235c0258c0f1a4e22ca025c5171b3500fe21088dd04be2564243839511c609fc128878d149a236428b80c1136a218c46b4031802e03bc01880b111e900c619088b91b2e3ad2014c01701de00c401480b11d6a23d46cb4029806200a42c5807301de005c1908a0f020e052400482710042006c3e9825f001a23745ec85b31c7e0f8404d808b11c603ec625854311ad00c607780170fa6239c0a4800904e200841908a0f0dfe09b400688ab00f2368c69281bb037e237447a83d9086e047c1c988d111b222cc3878546805303bc00b801b0fa6239c0a4800904e200841908a0f0dfe097c00688ab00e60f847038757199e026c17e86ef0e0e1c94459808b117611842aa88e30cfa1cdc4478867005223745ec8d7f0606236446b887f0a8500a637f80ef0eae1bbc0398149001209c4010801704da003405888f5023e05ac28e875c802f0024077814900360034014808311b209b413883e10e42333c07b842500f2028c04d804b002e150c0b582c504ba00c4048806908ae13bc2104017918a020c46c872104e20f8466780f7084a01e4051809b0096238c2f688ab1166033c01086ff04da097c46b8655002e3ad401f80690b560ed408089d90d4e1acc31b846110e2258403188bb00b608e409eca4b11a1018e1bf806282031c6c39187270ea211845ce83aa80d309c41f0842500f2333c39086ff07f21d5c43a87250e4e11841d5806395861a6c031401791ae1bfc28d80690d66005c3ab86f10e4a283c2308bd91071005e46e858b1236312c0838017141d01a64ec87590e4a16ca025ca350daa0a3c34886211d020eaa014c00d0036052407780090106) (ReplayFast.packedGroup 6 0x15b4459410b86fa2162075c59f023e14ea034c56f154500fe14d88530bb900a63c688e9007e01fc01487b10a12169423084990bce242435c83fa80531e3447480690052232a034c07f00d2108407581fb11ad03ae034803f01d6118424c88dd00fe1e34474801711ce105c32a80ef0a56045c4388961021601dc35c820a822f195420b85ed0c6a1a9c18086d08217242429585ed09320c0436886a70c6a21bc3e0810b065217940ec88d8821715bc2bb870311b103be11c883b122501a63c688e911aa0ebc03488d081d71e344748ba3002e239c3c688d500fe237407788cb11d21c8c35986e70a4a10840fd88d701d608d4131891317c20c0a075c6550bda0c4c32b80eb0faa1f6c48b85271b8a09242a389490ce21c3c14f88d081d71e942a38671053e0a9201fc78d11d223542d0803f01d622ac00788d90ac614341a840eb893a1e3447485a10a2629a419f403f8f1a23a42d0872508b6181c01388d90ac601fc287803f0eae03cc08b403f8ac626da013c8d707d6130401387d5100a042c06087e901b222cc0fb8567024e23740fe85e5091603ac3c688e9007e19546b140eb8306234439580eb02ea272a0c1c183072e0af42ec41fd8ace168429c88e9034e1e341cb83810d31049e2cf84c2821720943ea88d707d6005c473892b15ba234446e810b11561a7400788d5099e0ab42ad88b2821712ec2cf85091112049c0d8402791ae0fac00b88e7004e22ac085853d0ace22cc06c81fd043e23a43c682f504ba234210fc8d70216159c45980d9004e22ac2988533007e107c32a85ed0fae23741668f6f0dfe232a0fec0d90cfa08e43bf821f0fb6133448b8c6a8217009c455810b11a207f410182b5073e22ca15ac01711ce19741bf41fd8e56005c473878d11d2168401f85570caa17b446e84a9059a1ba437f8de7119622cc0f2c55b0869042e00b88e70e1e0c54085878d11d21c9401f85570bda3c9446e410b804e0286455804b8616079201fc7251141009e1f5801711ce1a7400788d50012232c02d88b303fa180200bc0a111d2005c38f8565108e0bcc2e48a9f007e009c45588e3118a236411c804b11a229f43ed89170216235c5e88442821702844748027115600fc46c80170e3e15941798a9f118a012c4688a7d0fba24b43ea87150fd2211c471851f093a042c20785ed056a12a415d88dc8217108c41883150bd21794283858b11ba12a44d88a73021611ac51286e50ec100be01787dd0fb624b448b84cb0c3915e62c786cc8577167c42b412381a2033c460402785e6080c013839b024504f647188dd100e235a013c0270a12005c2b282f3076a1c7c54f803f0b92211c45988e3118a237446b88d90472036456e882f0096258409e412385e6005c2b2874707c60c3c364812280970bcc1c18858804f005c2b2884705e6172438f8a9f007e080c1da87510bc6168c187845b0bd2128c29c80271166238c46288dd11ae236411c80d915ba20bc1f18961070604f2013c39b0352009c035403f85e6005c2b28847007e0ed4287804a807f0bcc00b871f0e860e0c51688b3116219cc2b28a9f0b92211c05088e91156238c46288d10472033c52587db122e0aec46b850d120600fc3c7840e8577033c11c8a4b0fb6245c15d8443878a08ea179c0a105e506ee38f873e802f028447480170f19051e0dd8147031604d2194c50f0885005e00b8d0306160fbc36a88d70932118451886b7116219542ba88e2802f005c2bc83291165176610183e28af315e41cd8e088aeb1a1c22e88be8653005c19488d10d0e396a1f7c30b0f590ca600b86870e3a241c46283151162236406c873f07de14f419488e30472180c46b849d10d90ca618a80d90bf63c8c19e87dd125a133c1f28a88802f340c23087af070623441ca80a111d20f1400b88ca85c717bc33b861884030c3c3d640a1814208042ba8a0484030b8c23080a10aca2812050c0a11a0616842b282010bbd028617180a10b422f2405085cb1409028605085d704031d643618a0481430b8c38d87570eb21ba435c80a100f208042ec81b9169a14ec230420185c60802050c2e306521c6c3ab87590d721bfc35f80a101360d62100c5e504022232194c89f0bc90b8e35982e30eb10c4600788d485c71a1c3598a050d0e16a42e688a6840f23f4103421d81aa12a43198b4081d70cc4197800b01d6087446a838107b903ae1e980eb05c60bce3c688e885c71bc4375875681d7087407583310652010c11fc15d02a613c465140238dea008c5c3421d97960bcc11f81f70f2e238c47383290646231411c83110cfa232c40d82e31e320f9429e821c8f2f079c5458362847f08fc7188a3e8f2309cc264423f97961bac3c8823f11d10bce1c58065049a0bca171c8c511ce236417188e28f2307d43c6c00111a91e1625a85031b9d03b606080ed15b622ca304c8a111d1132e36e86090995180e1f5833d13ae1f7436e892d19c101c6285804f0c06148c20d80710f51197633e82390cb906562a681948eff036462a476d83ee22ca3aeca5106e11d6e13683e289bf14f42aa8eb909bd1d462b284248e9f101431f422b880208ac07184b918851c4612289dc8e0b148c2dc470398ba22ca2b9c57311651c060fe88b28df70c9474944378802144407a89fb086d166625a8598849f0af412745b9898a16e400546ef81e2)) (q (ReplayFast.packedGroup 6 0xf8e24183838ac6118217dc663002e120c1c1856b08c2158c46c82fb06221b143318017077d0bee241866308c214cc17d43bf8496047a17dc6c505f60ece1fc802087071b143318483002e00341d982e9070611842b188d906230c4445543b384960a1a08fc28f19be280c021811f12a10e0e429846c85f7198c23086c5002e092c14382e9051e1b0c21e878d0f4e1ddc244847308da15ac3238bff004a002a125c2530ad6092a10ac70107260f8a0c8c0170322080c1c982150a1e1622155c8e711ae238c46283b310c2149a10ac3930b1203d426341ef893a1f120e1c1ef0bb6207a0dfc39f099506ee09d860908c1066e09d84e2829f1b4c14784a300a104fe1bb84cc82770e5c1c58460805f00bc1cf8ad702630e84265402f827600bc6818990805f04ec0178131061e066c369807904e613ac22288b682631c7c09f8131038606fc0a787f1037504c609884b7037712ec2904131805e06ec2908945026106ee2d6861e829f070c10a413b805e04fc2a2813b092e1b0c0dd8460827704ec3908acb0e761a5c09f839507360e0c017814f0262144466e4131805e0aac00b82fb0a0604c217dc13f108e1c841cd826d002e0efc47188dd047622ac11c836e829f0aac2a284610902164c29f84b70b8610fc37c80b701fe001c199413b8e420e541cd8383005e005c09d841b06d504ee0178acb0d8a1c8439d86970b1e151409f8847072a09b400b844f029e04ec66f804f1df615c209dc46100f2145c29184bb0b5a116c09d425985f615e209fc13f0ad215ec35b8460827f1c841ca839b070604fc36085f9045e0f9429e88d911a2231406c8ec9149504fe39083950a7a0e6c1368383005e005c2908523083614dc28588ab11c6236446888c503aa048c53e8315047201145968b010fba129c01a87a1109e24b409f84cf020e0f9430f84510b16096229bcb7d16f61592290c721072a0e6c1c1836b002d11d622f8077055223ba22ac58f0b263c6a227c44f1a2e115222dcf750c3d089e29b822686d7236446e88d106d623121f4c67f0aa601641f48474877f23141ca8210805f00bc11d821107061a8a029c0170fbe0efc348801d0a8a014a182c30b0a5500be18288d7005e1692172c17506e900be22d82e5002e238c46c823b06160c4c0178acb0b3212942d480a30eb500be189830b002e23641f585210b520e6c017852b0fd100be29082390ce600bc4ed45a98472036450e8ada8b4b1f4c46245a1918a0e5477b45998736045c3a3452b83ea0f8a182c6b7060a11841ca869715d62b2a182c8d7118a236417288e308c21a5c2958305071a0af457586d48a57005c34b852b15c220bc4b0877e8a570e6c29587468b0f14f42a7839b0e8d0c3625a8501070a07f418688888b0b142c210458194ba014a2bec275136d15de0b5862a8a4b1f844188cb2826312d42cc868d0262070c637852489f713ec0e185248adb126c03c456787f2132a1d2c3c70da106160c283a4875306141d4420d830a08322b2c1850b09157e0c28586875706141d54103830a040a036c18500d905fe0c2817e830306140c041a3834622ca0d4c1a9116506960d288b2835706ac45941a7834e22ca2abc577116515262b388b283cf079c45941e983d222ca030c0611165067e0cf88b280cb019445940f981f222ca0fcc1f9116507ce0f988b283eb07d4459438f871e22ca1c0c38111650e6e1cd88b287270e4c45940e581ca22ca033c0671165150e2be88b28a571604459417582ea22ca0cbc197116505be0b788b282e705cc459417182e222ca292c7490b6910f63a4843c89c71d4c47444cd8eae23a2265c75511d1130e3ac88e8893716a4474446b8a9223a2234c5af11d1117635e88e8888716ac474443b8b6223a21fdc55f11d10fe635c88e8878f1acc47443a1893623a21cfc52511d10e5e39288e887171c8c47443858dfa23a21bbc6ff11d10c362818964829f0c340a74351801e1a6a1a1cd771df909262a7824883ef1c5c0fb433f8a260cfa194c72b12450c1622e830485eb11045e942f384a6337a166c3010ca50ade1868542856b0f641d042ad9df221fa115c46904550a762ae843a852f2eec474425d8b4223a212cc48b0b81095e06b80c91215058e0c6819300ae058a12ac239122624bc1d9424981a207540c942218a26127410183c6824f08842608919024d091e22e82b6843f1384211804f124a337c105c30f03da3d3202ec0730cbe017412682d084131464165416b871622ca034c16b0a1a10045448461056e1bcc03441fd8b4a23a20c8c30b0bb1059e3788b1681ab033c06a82091165043e0d888c4814b2374262841b0a463c1c027898f0c7e33ac12a85b90d5a3232029c0a50d95010625b850f0ac61362006c1fd11c6082c1fc824711ce18f44598167018203d446c800d11aa1ddc24282bd00a6010446b40538ab62b644158829122e22545738b3d0ce61a22006c20b07f2239c123863d1166059c07a88d90ab603040fe88e3001a232c00088e900820c0408788d7054a0c941c2829d0e4e138c2e383790ce6014c0af8ae703221ee443241678416091c0b3420b84163c1c125834a841725b412b830100860a3a0fec2590cc23c1c1a586f506ed06b60d688b283ef19dc14b41d98a0e167c2f341839aea22ca093c2211b6e02dc1a186a0823f03d42878c40822f) (ReplayFast.packedGroup 6 0x19f409e88d906da235c2838132827b14042b7813c86db03442ad83eb18050d5e0148039070a13341dd84c3061a060419dc3ab057a0eca186c3dd07b607c4407418180521c045b4413583c239643ea87e106260f4c1b483bb099a0e1446e811105b60d5a099c30b06d902860508028807300a424d830f007204cc1f04039893600a4187803907c20fa4429403991c600a41df858b03fa126c1878039061a1c3c46e842d1a72236412e83690302078418d8139026a235c222833b07c223d442985cf0ba6112c2f68655196e105c12f842b050a129c5a28edc88970e7c2ac83fb0f21111646283ab08732e5c0bb442d91c600a40fe849b061e0efc18681e111ba1c041ef8393118a0d4446c85731206238c0f0802911ae03bc126430d91ba078408883d311a206d44628313127a1f543f0835705b605fe380803f87020f7a01cc1fd11c600a41df88dd03c2126c187825d0b160bf418688c5019e1d3472c88d90faa1f743ed8831157e245c01f88d10072235c286817f00f20fa61fc81ee82ff081424f886d0bd100e60888b5311da13942748039085a10a436e8c010ac2186a01fc3bb055e00fc1b98371066205fa1dfc49b00521a0c10188aa87071c3438583f4861b1c0401d83de84f3041c088830d11b9061e088818716a504f60fe830d028e178a006c00d115500a603f813d11c6143c01488c501ea35dc26c84db1dca0e0c1f88439121104f600b88d511b209e446c8445027a0e1428481fd1716238c01488c511ea08740cdc6f107761a5475d413d8012239c47188cb0052231409e855b03360fa446b419b91ba108c1df8455083a195424d825d073e0e843278a8b1dd104f646e84a911c619f43b68ef311e2235c20e844f0896115429e85e50916126409e839f0742066a22ac3eb095219f41df89ef0caa1c1c155444b8b16126c2e885cb1516112c468831b0e1e11542f68417085511561d086d2889f1bbc0ae8157020e1a7c1cf83a10c9a13ac005827f1405112e1de834f034e05c447a444591c6111446a436d893a0db43d64445888a09e446c42c18582244a13cc00f1155086e0b58279043601e2222c00d0052231221fc377170510e62e7845d09850fa624e81fb08420cfc22a881e843b0e1410e43e387421962160c235047a33e416043838ade0e0a1dfc4a90cfa0fac21c8e00867f01dc19f43b188d619c21afc16b11a10cb61dd857684cb09e410d826503590bbe3fb889502da0bbc3e842718776159a099c0b506ee07c4429827113a20d7c0b3832d027e07f4099436d804e177a19fc49b067d0936185824c86bb1c041a1c38107b90c7e131831e864f1c7c47b430587260c120cec3bb0986132c1c2819c863311bc1ba424d874211ec126431183f201e217dc6f909960f1c2254279877609e210dc3bb04350aae1d0839f09c509e60b5846706e90996030807884ab080c2f341cb891616f40e5424d873e04ec098423b8dea2f4c4b64221891a0fa210ec1fd099906ae221851a82b7019407c86f7049a0c04168815b10fe151c1b6846104ea06aa07ec4bf01fa107210dc29b06e508560038c8f06ba0d8a0f2c32504f5078e25e88d30015074e3a78704837f2444466419982e2069a0c8c0270d99004e25480131c3103f60fe838509c5030e0fe838503c5009e2418017004e3b642308def0cae199c33186650cd2238c07e81e5118a064446a821506460874465822111ae0664271858b0b9e172c0fe88dd043615cc37c84a7037e165c32a85ed1156074c00f8111196e35ec5eb826304ca1abc0618eca843723642c48311077a3bcc3ae815683330884241802708c2199c33180fd042a079446280171bde19a4374832309860dec1b985cb093606641de8589043605fa110c483004e118433180fd093a130c24d881e843b0ddc265421591a2064446a80090bc1064607e819116d1079607e801711ce009c6f788e30906118433186671db219cc29e80290472047c3ba88d70caa06fa07ec01711ce009c6f788e31db214f43c6811f01fa231412a82ab0475009e0f2878d023e085407e88e3004e23120f2c5330a5e079409f88ca83cb005c473856311b21524299852f0ce614f40f288dd070a138c17d83b11189079629784c30ac623642548549002e239c17d81e51189085608f801711ce19cc29e8def0a5e14cc2b1854911b2085446282fb01fa130a10ac0d903b21f74482892d112a2e2439b88dd0e120e1426641d99222078208fc01711ce19cc29e849d023e231410a8def00d214cc29a822111b21fa44558823043a234446e850703b2221c429830f0da60b9c1bd86f511a61f0a10ac01711ce047c46286730a7a08542b180fb04421fa415e88230632234210ac48308c2198c0f740278ac6009c46c41918b9e09e442940fd81fa1214241801706160854193858903221a141c14327802e117c1df80fa81fb03f446c80090062232c125c37d0d45053e00b88e681fb0bec07e830b04a6022c4c5814e81fb03f412589a511c5092e339853d002e239c47188d70e12360a08fc2fb03dd03f607e82fb0906005c18581ef042a1b4c2c485db08be11b4125856b023e0a3c3238025029d03f617d80fd064e03a418581ef0686175c36940fd81fa1bac3bb874b001503f61f186650cce1a1417d843f099207bc20e8501096a089c00580fd1dba1aac4f0443f8c9e)))) (q (q (ReplayFast.packedGroup 6 0xca040c8e3045e274c25384a901020572019c4c100522b5c75d81310142238c0aa815b0a2a0e1426584cd07f20f1c22184ed09e201e42308153012a28340ae8a03069600cc4b5415d95ae090c1a082fa82b700240ae8159041a01d40ad834b03ca0a120adc107045e23d449d812111b905566758515070a10ec266413585020a0c09a40ed8a9e030478380ed042620bc41587b9122e0884573867702c503de04780a10052013c07b88d9133203d40a48c6f19d6340c15b820c81ef013c014808f15ae002475d81310142076c260807305f22a2c057827b000e104c07b84970d8e1b24261873f08d2159207bc4570b0a1142057c04f01ee0a2c08e88f480e7153c027800919be0d641a288f500ea01dc1fc820d103e130c05981530916162c4c781071a761702038c0f500522b5c004813100e21a5c6818aa108220944057407195ae1cfc193813d1cd201cc1e38070827b2b5c39f857b1cd212941d2413586960d9c4b640f78006013c146828b15160d1447a8341019a06e40de80bf0dd21332047c01111560284001802911c603dc473808f03c103de46280f711b22b5c1088185026208e40f089130fb6245c3ea886710622b5c2f6813511ae19546e08dc504420b8c339873f1cd20f1c265838511ba0c0c26182630b16309c72941358bda2b5c02785110162108422988af07ca187433983270e7e118426a83c70d9a130c17c8a8b154e055207bc1e1118a0c4c2d48b4311ae237415280b1870a2b5c13880ad81621332050c8d5014200a405681e08163110c21d8d03056e01e2056c3af11a20e3c05683c71dae28f2056cad70e5a132c375819d11d5028646a80df11c600a400188d511ce078404780a1077a0a92050c8e703c23aec047c8c50f4a0c4c4828f190fee22542a8854119f238d2001c00311aa2b5c0f0862f071a0a92040c38511b901ee1cf84bb0886106c27f40718996130c1c285b2803307cc0f380788007235400888e711aa00a44718301115600340f088c50626000c46c801900e219cc33a867b0c220cdc3ee890511fa1edc42a87f7112a0ee46558819194a1ecc1ea83af0fa223440478081077601ec46b815b0aaa3c7c4d9407b877632ac0f08655073e0e84271858b054e01ea038c00d118a0784455807111ae144405680a109be0f9440d40ad801a23140f08739111e226c44c87e112c221544898911045e08f411a818e80e3003446281e1062601c42a885550a82028419b890511fa225467c807a80e3003446281e106261ce40c08c128033000c46c81e1115602b446b8511003214f42aa813d0549006600188d9015a08a433d8675001a23140f088ab0032223c44d88990fc21fe44b087b910aa244c488822f047a08d405881db02da095c0e6808f0269006646b804f0cf619d433988d903c20c4c18089f519561cd407b88d108b21c1c36b880310f6056c0ed8019045e08d41d3828904ae097c71087f50fc621a46528b25022601c200cc33714da1f741fa87b701ae00644d9415b8a2204f42a1827508c20f1c14f86710d9e1bd4250821a815b08a433d8675001a23140f082650aaa1504397881302b601ec447889b12c202b4489415b8cf619d418988fd079e24443068493074d01ee3fa8ca50fa20ebc03d88d1043605ac0ad87c284cb08a433d8675001a23140f0830104ca223c44d88990fc21fe44b087b910aa244c488822f047a08d405881db02da095c0e6848f026b020409a42658cf619d40f08cab04d2099471083cf046a095a132ccab04c909a64fa88d1195619ec33a867303c20cb40b58269045e0e9c16880a900ca002a134ccab079e09963fa884f194a36343e84229801a23140f08229045e08f411a80a10e72223c44d88990fc2258442a8911031f02c40ed890d0525028600688c5046a08f411781e111561554050888f11361f844b080b1122102862aa8eb90a7a23fc07b88d10ac20cb40b580a90016056c0504181801a231411a823d045e078439c888f113622643f0896110aa244405882931b1a0732058c1e111560c043c980a90162097c1d788d1065a002c02182888007003446281e1062622ac180854d0302000c3088337120a225439a86d90c1d000e2a681e106261ce4447889b112a1f844b0882910be244c7bc8c39045e08d430980030ed22ba43e3879b0232097c14483b7009e13f413441818a9a003446281e1062622ac180818111ae013c0c786750cf60994447889b112a1f844b0882912263de461c822f046a18543b4828915d21e6c12f811884cb15340f082c119561cd407b87d50fba241422c86d71006219c42a87f710f6329403883d5076e1632038c8d711ba1064038863505a61aba0c7c54d04521ce411e8235113622644b088551ef215843b183b7039e339449341818a9a0c4c1f58ed11c521e240c086750cf60e9c2f889d483031ce460588950dae2be209ec16b1d72311c05041358a52063a098c39f026102860508264826717ac2f6839f0df102860f9821a8053005c014403991a2237446288cb06a22362009c8dd118a232c00988d88053239c01488e30072130c0508181061a04f446e813505fa0df4468870f1a72236419d850d02650cee014813909862da40f88853040a203c533413589860c344628135067504f60c080a10272238c014803900120e142668707072e0e2c230835705fa) (q (ReplayFast.packedGroup 6 0x2f74410881d0eca1dec119829504c100d602e8003000223541c981e1007a00d447a80e51c3d00d61918393006a0d3c49b8bad044a0dca04ac00300ba239c00087d311a902360f080030002235402e803100ba000c00088d5012a239c4718709015e1ddc78384c1011a029446b8195045e092c1a740af8616000c471867d015e00c646c824b006102be00188e3011a321446e892511ae013c66f8a2911ea3c1c76a40958272000c00088d500ba0cd42d0405d8006017447188c50db60782038c3c503c101764738003000223540f080030f3e1a8a01ec6a3000500a613a8539034d00161c2839708861332001c00500520bf40014029918a02bc04a8005000600a447180710012033c0ea85551196043c3ea87dd120a2afc3db889503d6063446e815f070a00f446883bb055e18ac1bf827106ea13340de8331088601e40058ed900b900f606781d5136615540c683130e1e1fb44118165053a19cc33a83e3101a1dac2f68781043212cc3378b2f1da201f401e40b981f2002a057c8ab0006001401482bd00ee02bc0ff89c907f21b34369847b058a0d6c25240af857a0f82056c3f90d9901c60028071000502867968b24812b239c0028003011f09b456b862e80e300ec15e83da800b000c002824c806b1bc44de8bad0691007e0f48310800b000c0388005036a2342002c07111c600a400288ab011e239c001830b012a155433e870f0e6e075444c8855003e0f1c18586d309162b7c261401f80e2238c01480051156023c47381e100060c2c04a85ed0aaa19f43878737111e08641e180a111b2075444d87b90fda129c44a885f0efa002401a88d70caa007c6e0861704660f943b480ad015e1a9c5d084610a5e130a057c65510ce17b431b863508520d540a140ad894e135c26e851b018213840c68165096500d6038802900060c2c04a81d5011e238c2f680350ad6118c23d82ad10fe1a9c10980c103ee058a01ac6cd0daa0fe41ac8035089a11244dd81448143155433e870f0e6e2254414889b0f721df40ea80d106da3834124814507e601541e08942812b0e4c1ed408f80061f4c038408986160eec1c0808f07be1bac42181f906e6067418c82a10b6d01c64718005000600a40388095118a08e42f681e111ce22ac04e867d01de15540ea80cf0fba1f6c48287b7125a245c44a81930112187439b805700b213041c14095812a23140f088d701de239a04ac42301290276462891303c1025646282390bda0c2c45581e111ce19f448987d50fba1f6c482892d122e225430e83e50112130404a80c1018a034c04e88d10702023c1ef86e91086065c26e409d8e1e1cdc2a8831f19dd025647f88d10702023c1ef8385038e196c46e408f87760e0413883df099a06f418840898fd22e3446c4071800a000c1e9802911c601c404488c5047217b446b88ab03c2195406a81d5062624f416a89d7069a1f54214886706a50226001808187361c82038cad7118a08e445581e1010208441cd836f00e102064558ad704721fa446c89db0b7601c646e8385015a2b5c2b3400591c600a4001800500e202042f68305036a235c473855511a21954185867d0e1e1cdc447889510ce217c6e08ae70c2e08bc46c83e5190203d42828a030ee623740058731060502060388003072a01de1ed86df07b901c647188c5000a000c01488d703c20c2c038807711ce19f4293855510b6217c41888950e6e1b6438788d1128a2aac03c83f904e2130c1c2858b1ca6237203bc8e3118a00a41898003061601c42d488d90472001403b8dc10ce62aac09e407791c60c4c535407180e214ac47383810cfa149c60b88d0800b000c039804f016a0c2c2e18b6906b228a428c81ed07f21b34325800307f2130c185847b0d9a0f6c66f8029000a0e5447a80fb0ad616cc1c583851191001600180b511960fe4261830b0d9a0f6c66f822f009e00a446285710626001403b83ab01f60eec13886eb187d01de39e8d030532110c09688d880e707d45b4407183ea0e6c1ee400380062352019c781108a00f42ce80890b81000e04780a1000600a4471803300e2076c46b81e111ce19f46e585551136225444c877d10be215403988ab1122322c6c683af076e162c46883bb055617b432a8dc10c2e007c18b407391ce19f46e5889510be078446b807311b203d475d8d7707520eec191834b026608bc4488619085e1872039c67d1b96226442a889510be076c57383af127e0e7c1d088d10b160eec271407181be013c04780330142000c014800900e223644cc80f51d76052404e8ceb1aee0ea410683ad1516102c63683bb16b2321c2af8073001611fc296832880e70c8c004804f19be0a341ac88f50a3201d403b837b041a02e40a94071811e07841d788d100e601c475d4073877604c2038c08f0006028401481db03c200cc47388e30cfa372c44d87b9075e234419183bb009e01c4004807305f22a2c0578ceb0a32142c1bd8a511a0a054a038c00903c2076c0608f07060e0c94121815f03360a2c1378519075e0dec468403381be023c07b803311b203d46bb807105f22a2c09a8ebb00122b5c001808114060d2c37584cd154e08fa040c8f50682033408e81b9017d00ce07b88d70052023c56b80091d760e2409888d10142000c0ed88e30a9e03b40408a0306961bac4b684cb099a010c1fc823f154e) (ReplayFast.packedGroup 6 0x1ac03c816f0351021600d825104a609cc13789c900161bbc14880f1048a010c28a830f024a054a041c0cd042101c6185824511c206e2033c38105c900760aa82bf05a1006e00d808300a5006e00d801c805309cc11a401d80ce00a40388335010a026400e40858052021204cc22b073e007411983a1048e12fc264813b083a141425a868f044e09f419980e31716136c221826908c2042c338408587760e7c1d08233097e007411581490c9a021420e409384ba158c2f1408588e21a3a014c01b0051020e115801d8012007202ec0fb01f2070200ec05d01060e7c473828100fe00740428d0304ba1332042c083073e01744738099012601fc19a82330292026c048801d1a061f0c042833304de0a346d040858ad202f405b87f1035626da00ec281003a188c1cf82330442396c13e8084813708cc0a484b71c9e340c1104099818e0a1410c8d03096e2a840938090812701744738083073e231414082330292033410882130d0e073425b8bff04290216140823317620ec42304083805200be017878c80bb1cb4014824d00fd00b6727839704ea15f4005851b02e6110c29d40298f1a239c384802d00e208cc12388cb00960174033822b06160a3407184b900522cec4478899113a215435183310106157c299853508be0ca434783c9083a3054353837b0c4213aa041c5550e120d1c26e808511b900a611981f5005209d40d38295010603da014c0bf03ea0a3425c80e3061608ac11988cb048e13740858029052a118413f854502a61b3c52884a501320692014c1f501c600a4351405d866a0172042c10b0b2221ac0e58d0e810709fc1f8405d8616019c1198149048e09a409a8287051e239413780491392002c035807901c6047441e817902ae134c0d283ab1c1500b601688e6805312dc1c081750052222a016c06700e20cd43848093045e232c45589130fba1f6c4828abf0f9a225404d80a111ae0ce412c86730216069c01387370106147c25b855d11ba13740c38177005a03fc1e583cd010a00dc0c480a9130e017415c425984b2214c11980f701f60cd4110899115960c2c1468e4f0a8a128c0e680790ac6168c0bc85e3111614041d5843911b9028611788cb1226241444a823314f6330c339868101ee028438081b3878a0d0c46840a181f6241444a87d5113a1c241198cab078a0b744688591036623743e1868e8137353c142409380e21c2446588ab0126396448288951676396448288950fba2afc3ea87e1042219cc39b8211004e08cc134830b04da026c46e85010849026e08880a1030d024e4658233026a03ec134827504320c2c179826f0512014404d80930d460bd61c0817503510bce119813501f609a400586a305e30e0443c4215855a002a000c21500010b8e657800085c31b8c000405380a6000216ac713000108ee11d800083c7078c00041d383a60002169c58100010b362ba800081cf039c0004247848e0002034c06900010b1679180008047008c00042c18d6a0002115c22b000101be0378000856f1e1400042b5886e0002156c6fb00010aae3888000854f0d94000424f849e0002150c64500010a7e15a800085330e440004295873a0002148c2f500010a36686800080c7018c000428b85e60002048c09100010a163da800085070b8400042818fbe000213bc4030001096e12d800084db1944000426b93be0002134c80b00010996218800084c31ef4000403180621d7a09bc1370001095e268800084a71f2c000425190820002125c8d3000109161b18000848709dc000423f9512000211ec7a3000108e62fb8000846b190c000423388820002114c60500010896178800084431714000401d803a000210cc5bf0001084e3238000842317fc000420d950600020d9c1b30001022e045800083ff0b340004109821200020fcc649000107de1d1800083e70ffc00041ed9aba00020f5ca53000107a66dc800083cf253400041e5950a00020e6ce95000106f624a80008373301400041af9c6e00020d6cad30001069e6f78000833b376c000419b9bc600020cbcde5000106564f5800083272a1c000418f9abe00020c0cd4d000105b663e800082cb17cc0004163988200020aec8470001056e6ef800082ab0c740004149953600020a1c57f000104f64c68000826b18b40004133848a0002098c405000104b601883f6822b1a4c0004113880e0002085c625000103ee206800081ef189c00040ef8c520002076c631000103962fe800081bf17ec00040d587b20002069c691000103361298000818f10040004071918a01c400080f508822a6c3e580c58ee6002a038c0010f7600042208a9b04a636841378070817f00042828eb903ea121c0ab8ed3061e04841398c0481732dd4000407192da1f22033c60b000100c63038000800706b40d3806700ca05c40ba84610172002a000c0710006000446a80310dc101c64688071000502e6394862a815f044c08a40a59b7e02e204acb7d09f613d2046cdbb1171021e023845280bb0a4414a8766807b0e4c0434031806200f4001805d03c2042c3514055876a047c1f7403d8f1a000a01ac30b081e0f82018c0030002235402e81e10062000c4718095006a27f444c8855112a20a444d87b9112e155404688ab03aa1c2433e80d1105a0db412482df05fe031c0d7863304d61b7402b80550922))) (q (q (ReplayFast.packedGroup 6 0x2007c003006201940148003118e003c00a8053093a22b40678b6907de07bc0e381f110a6081401381a705ce0ba415d842111be063c32d88cd10b2289c0b383ab1a3a1ac2014c0590052018e00182b500c500a602c80010006090c02c4001816a000c00a82030a26003c02788f1000200a2031c06308420054289800f076a12745bd82550a5e1622031c0150a260ed424e806680b3018c00180318062108402c40698566026c0824059802a0fbc013805880c7018c032c01500c9019e4438027040101960018261035e07bc174843c80c7015c00788ab11b2156c46c8b3f1189016600a849d00a6003c1f483ef031e214c08a806d0bca04bc2b64031802a001410e838b0062118202bc01500d100f6004810e802b00541708057007a237c00a800f118e016446d8e5701b220bc4b088c7016a06fa02cc0030486005202bc015016a0054007803d11ba015c15a88d9095215540da88d10e1e0ad446c80cd04a604f414581f305ee19cc17180bf13dd015e46281e104560c4c46c80a7045e0c2c66f403d91ce005402b800f002a08ac46c88c501b2013c127821f03c208bc189833d120a225459d83850079015e285804f04160a2a01ec003016a01dc18583ab04e20d6200ac003001e016445681d5002a237c02b8421019a08ec6dd834b007a030446d85170a9e2e2441788290efa214409488cd12ce10fc1bb8d2518a2002c098808680b3015c00a800f019a06d401e88ab11b223740f088d10a9612a418d870f104a25246bf85eb0ce603ba01ec0cd00c600f437a87c880af003c00a88ab118a07840ee88dc802b0054473403389560924267805700b200cc3ff812c802b00540328321019a0232032c065002a13840078423036a22ac46588d911a21c3c06881d50aaa27dc4c9897d029a190444d83e5109e1ee40b282df049205842328057078a1fec0964065802a140c25a81a1056e03a416a803d819a09aa00ac009001e1554211803d118a22a445588cb11b2075461e810f0626016c59786d9095a12ac3ee8905069a00543db8895021a092414e818d025a01f43fe88010f5630040b440559676226c4b081b0807b0adc06081bd001e0c2c4628025000a0b642af40259676226c4b081d8801f003c01283b5093a15244364025807a003c455805300121c04034849d07de047c0d385e50b3e009401c405381aa0fba007c073001d013606385111d7207a411f8298801f00f40074047861e02b403c400f801e00d647388c5161622aa018c6ed02b50096178828d02ea0bc422f8381004a11d4005830f008e0a243108370804b05d4395845f07020394116832f06320c24026862106f1003e00788d88037037c230400f818e08fc03180a50306031c12b84dd09720a32001c0090006003c001801700361e34001802480371e3400d8003061601bc23081a70d75006e465878d0d46231447380031196006c46c872b009622ac59587dd125a00c4375852311ba152c03340318036236446588c50006012c4558b2b0fba24b43f482c1006214f401385310a5e004c2678acb07ca128c2eb80ed00f213e4095828c8063239c4628031000609b4465801b11b208cc194828d00e204d445583e5057e016c17a40318616000c465801b11b212743d68055004e069c45589010576162c3a688dc805f04cc0b640298166040a012c0cd046604d400d80350616079c012808a801f0e84007849d021209940dd401d81aa0072007c00f04660e8413b813a801f0e7c11983a101f9000e007800304660602007c00300a6231400780290036236406c854f11960c4c01780030106340c1b58233049601ec01884c50176002a014c8c5005e000c14088cb0466020403f81d311ba00a416289128053006c46c87d510620192007c01b11b200a42a788c50006232c00788dd095210d2014c003071e08e400d88c5005e0e7c46588d904660a84014824b001e020446e807f003202146818117012e01aa042c2810466084407b8745045e0f9429e891312aa2ba2041c211045208bc1f28ec9067900c629184bb012100be0178002801f08cc1258523098a078c04c800a8007006c46c80830f1a235400788ab00060e7c01480a08007239c04188d500362364007878d073e15344658233118a0c4c01888d71c52000c10387e3109e0ee41db8d8d0f160e84054879b020212fa001c01b11b22314473808311aa232c2a683d101b203043c6801b11b2003c4558029054e006400182a48063020c46a801b11b2003c45588e70f1a00c404281d311b9021600d88d9118a081c419823300ca056c09d4065873e08cc1d084bf082a0a5c63d4031810623543c688cb118a0c4c00d88d9001e22ac473854d0052074c15388dd09522d0c1e88e290032030406d800311a21a2c1c382170061000e0b5800301e214d40d1806500c21f0c10d408380362364473854d046602f40da80cd010600f409a88d1010a19cc1f2870f11561cdc06888951052383205ec0bd049903c611e8582817f0f9409a40bd91ce1c24462801b11b2232c7818b0b115602de0fa81b281530e7c11983a109910286066808300360944129826f00160a441418043048a14540508dd7044a0c8c1d482c2814308cc779801902a61b1427984be812f08cc1948175001606a4099826f012e0a1a04dc801025900a61cf83fb00510266198809080d7) (ReplayFast.packedGroup 6 0x1b24155401d800200540058041034e1e34287801d03360a340e68953078e06440e18e4a803b005400580410a1e02e413481cd183d002e000800b11ce1e340ae80d31cd215ec06f83c705a5002e00a800b01ea003e001801504a6096c062400b802a002c0608eb901e6038c16a800111aa23140f0828d122203bc48282ef01a9002e009801f0016076c46281e106260bbc48281d9066e035c064822f0462046c05c876f005a147c41a8293117a06dc176400b802a000c0088013003e0014260804d118a078446b800b11ba105c007888f113620c44b08913003a2442007c32b0022330c65083fd1c6a1e543f987f5106223f44898911046e02ac06e400b80060054026841f070a12d428281e504ce15f416a800f0015007e00180150026001406a800903c20c040fc82a7075e009408980fb017203bc468800b027600b437a883d02fa0dec14d851900f20124144400d801a00460088012803b02ac73c4015800201fa009c00111a900163c68001801200040258013003a000600a80030026001400080cd035e0c2c1b083f904f60b8c00f800703cd007e00280010616022c066801f0a36058c5a283e0803f000c25a8013070a00140668001017206bc185802d06c20e5c1fc82ad04f500560028001019a0c2c045802107c201d45a2805100460d2a009c8cb000a06d4351400580260014025401380122314002801711ce22ac46580150052004c27788d88027000c4628005002e239c72c87d50fc2004c000841f01862374185801e8053001445580130e0200a40198039006b07f410e813b0932155c2f240338006004c01488d1000a005446588ab0002235c20f83d3018609e446e8417006600f43ee83c307822afc0a04033915609e400b88e7118a00cc3ea888f013a08bc11880b91caa00b447f851f106900ce00188310a4a0f0c27384e904c612bc2cd8e55109500560028015002700140258009000a053c00188c511960c4c455800111ae001420f8013038e1c0472c80cf0faa1f7432d8867157e23740198035006e236402d8719028a0d3436e843308520d5431c40378a02051c27b40358b3e17540d38aca8067009c2ed8aca80271c2446288cb1156000446b80331cb2033c3ea87dd120a2afc4968895006e237401a88d900b626b420481c900260f941f381f90cf20f2c4c34035919600d43514037800620c4067841702222d4c29284e70392004c1e5803704c612c43b3403580060014280830b00de000420f8035004e158c0c88acb08c21734394866d1a2213dc4b4837a806b12d4280818b0bd207b42f18e6b01fe128c07585a700be0a8c23040338616232c002817f0d4500a6002835c803f1cb41e9811108722c941d5836905b5005606a81ff053e0a9c25180470936133437680ee802707445fa400f826609a2002c00500260a040ae800f027e14bc0ae80d3010200a456584790ac9003e00f80058026001405a801c800b002400188c51156000400988e7083e232c0078555019e075472c865b069a1f7446e810710aa0e141858005034e1b3456583c7091611842e084770b16065c27f400f91ce004c00780010616022400a88d0805b069c0e680ec802b1c3c46288ab11ae2c2c46c80150066241444a87330e6a19cc29e86cd026e07041e381cd005a039409980ee80671c3c46288cb1226043c16782370462395408d884b05ae226c44c877d10aa0f0c600848f03be083c0888398803b000c000830b16d20d841fc89c8801f00ec007801c806307dc23e80f68027004c000803101a6057404085871cb600cc00188c511a20c5406c84c1083e14744558b2906d601143ee84a7125a06b404a4033816a007a018c01311ce23140188009000615345c7800111ae00cc44a882916c2223c433870911960c2c01a80d901c205345828e0d045e08dc11886dd07ce0a1c485825f0d5218ec2138636806b1a8c0fa803e8063004c0188035002500ce59f88aa806302d4260800300020c2c15381f901aa0a1c15f8208803b000400e40138012004a014c2810002034c18582b10daa129405183e0804b039412080ee8027004c00fc0030002034c0ae830b0daa11e404f40138026236200ec2bd00370a9c00e40138036004c462801f11961a8c465800111ae239c1858139055e2cec44c8855111e1f8418980250672035c064822f04620a1c3b4876304be1e6c08c8be90b22075a00fc0130616006c47388cb1676155444c88551c7a23746e186a300061414000841f003e025437386eb048e2e7c2af401f8a0a0c2c16381ed01ca04cc1978a29045a01242ca401b802602dc4654013918a004c47388ab019e0152009c8c50d4a239c4658709002a006c1e288d10702004a00dc53d0a8609d45b38461045e02e200ac0c1014a00f40728133120a255c0774013800201740e087c30226004c23080b91c060a3400f819880270834172400f80060c2c000803b01aa07e415382d101f60b24030851900a20a22000c00f016a003c001800101a61e0a007c001002e003c3e98000801f0004040800f115623642a7801300020054040800f011e108c270800911b2153c45588c503aa048c465810f15fe0c4c1a687dd109e2d04597810d0f6e24b401940138012004a00ac0090002034c72d86a31195003e06380010502034c15880f7064e006a000c00100c6003a000c00f00ae)) (q (ReplayFast.packedGroup 5 0x1dc006c00f000d002e0068007801200140098011000e0a04069874102ba005c46288cb06260054012806500a2076c03987dd11ba1edc1c280b100ba09c403c80190016057c15486f506f50056002828101a61d040ae8ed7033e01e41e380b9032600e454c828d088e01ba008c013000e232c33582a4800f0044465801511ce2314003802500ca009c02640078026001446280711066008446b801b11ba015c2c583af11a20eec00e84cd000e04cc027401d800a0eec26684c3003a1bac2db828d02e20dea00ec0050776133426186eb032a16dc0d3817506f5006e00280750069005600f80228023239c465802d0182004446e80150026001402088c5005a0094019803b0626235c01483b9003601c44348833109e0edc2738d8d015e1dc4021803f10fa2204015870b0d5d006e01d81f90602006c1f2816b00da234200ac01311ba010446288cb005a00dc01280330076108c01880710fea1f8c1db8015045e244c3ee8905125a225400e807a802b001400980e7027600e446588c50172118401e828905d60be454583d7002a05bc23481cf038a1d8c083803f164900f60098061075e23440ba837b0dea092c3e14031807200ec06a82a703f20c040a183e500c201b41af82c8805b004c01d88c51c4224443fa8905009222541f28cab0e6a1ce40fc870b0d0238d2008c4e1119600b446b801101aa0a9c0fc830100d60a1c03082ca805b138401c8045005a012c01e8a8b051a018a008c013118a00ec02f803300b60c4c03887e3109e0ee41db8d8d0f161e1c3cd8763007e004200fc0d503f20c0400f402f80ce000c16a81808017002c018401b8016006a00ec06900390066005802e802b006400a407b95d2007203cc00b0599000600083a880ef3bcc00a40758eda0052039c001030901c6103801c80df02cc00a406d82960072035c00b057d000e00a825b0005019e129801480cb317400e406399be0052030c5190005017e1e8801c8023004408c405d860e007202dce290039016675d801480af000c79e801c80ab002c0f340539e0e0052028cb430039013e005819c809b345400e404b99d60052024c7790039011e09e8014808b263c00a40438bea000a020c4a9003900fe1318002807b048400a403b8a9a007201cc04f002900de065801c8067036c00e402d82b20052015c63b000500a620b8002804f156c00e402581b20072011c00b03f2088c0ff4021802a0cfc0108a8b004e1eb2010c0150006127428981fb0bbe07f4210401f802a000c153804300560824144401d91b2002e00e8001002a002c3c680f301c60b541f6850f051a09a4077856304ba024c2ef890902a2) (ReplayFast.packedGroup 1 0x9000e002c0078003005e000402c4003800e00141dd8323001a019c066800300a60b540f58055034e011c01c840b00c205ec1bd400f800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2487148 : (runProg 6 (evenMask 217) (s2487148,get4 s2487148 0) p2487148).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h31 h44 h56 h58 h59 h60 h64 h84 h92 h116 h122 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u120 := (R (R (R Z4162 u56 56) u60 60) u124 124)
  have good : Claims4 f s2487148 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3635,(R u1 Z15 1),(R u1 Z15 1)⟩,Z802,Z1752,(R u121 Z2529 121)⟩,⟨⟨(R u7 Z337 7),Z3833,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u84 Z1002 84),(R u101 Z1938 101),Z2773⟩,⟨Z489,(R u120 (R u84 Z1221 84) 120),Z2250,(R u121 Z3039 121)⟩,⟨(R Z649 u69 69),Z1529,Z2375,Z3352⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3691,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u65 Z845 65),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2574⟩,⟨⟨(R u71 Z368 71),Z3882,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1060,(R u120 Z2056 120),Z2798⟩,⟨Z523,(R u121 Z1265 121),(R u37 Z2278 37),(R u121 Z3138 121)⟩,⟨Z696,Z1545,Z2411,Z3433⟩⟩,⟨⟨⟨Z180,Z3746,Z180,Z180⟩,(R u84 Z891 84),Z1848,Z2636⟩,⟨⟨Z440,Z4025,Z440,Z440⟩,Z1113,Z2117,(R Z2858 u103 103)⟩,⟨(R (R Z570 u28 28) u44 44),Z1319,Z2332,(R (R Z3206 u122 122) u128 128)⟩,⟨(R u71 Z746 71),(R u31 Z1564 31),(R Z2457 u44 44),Z3486⟩⟩,⟨⟨⟨Z287,Z3780,Z287,Z287⟩,Z928,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2722⟩,⟨⟨Z469,(R (R Z4150 u60 60) u124 124),Z469,Z469⟩,(R u71 Z1161 71),Z2170,(R u57 Z2928 57)⟩,⟨Z602,(R (R Z1390 u92 92) u95 95),Z2353,Z3318⟩,⟨Z777,(R (R (R Z1657 u92 92) u95 95) u128 128),Z2483,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3654,(R u65 Z31 65),(R u65 Z31 65)⟩,Z806,Z1756,Z2544⟩,⟨⟨(R u7 Z341 7),Z3861,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R u84 Z1019 84) u116 116),Z1957,(R u120 Z2783 120)⟩,⟨Z496,(R u84 Z1225 84),Z2256,(R u57 Z3106 57)⟩,⟨Z667,Z1533,Z2380,Z3385⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3710,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u65 Z853 65),Z1822,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z387,Z3951,Z387,Z387⟩,(R Z1072 u69 69),(R u57 Z2067 57),Z2817⟩,⟨Z531,(R u121 Z1274 121),(R u37 Z2291 37),(R u121 Z3149 121)⟩,⟨Z702,Z1550,Z2418,Z3439⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3756,(R u84 Z184 84),(R u84 Z184 84)⟩,Z899,Z1857,Z2640⟩,⟨⟨Z446,Z4042,Z446,Z446⟩,Z1124,(R (R Z2140 u44 44) u58 58),(R u120 Z2901 120)⟩,⟨Z574,(R (R Z1337 u92 92) u122 122),Z2339,Z3211⟩,⟨Z759,(R u31 Z1569 31),(R (R Z2461 u44 44) u64 64),Z3519⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3786,(R Z295 u69 69),(R Z295 u69 69)⟩,(R (R Z940 u3 3) u20 20),(R u37 Z1909 37),(R u101 Z2736 101)⟩,⟨⟨Z476,(R (R Z4166 u60 60) u124 124),Z476,Z476⟩,(R u71 Z1174 71),(R (R Z2195 u44 44) u59 59),(R u121 Z2937 121)⟩,⟨(R Z625 u5 5),Z1447,Z2361,Z3323⟩,⟨Z787,Z1724,(R Z2487 u128 128),Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3663,(R u1 Z37 1),(R u1 Z37 1)⟩,Z810,(R Z1761 u97 97),Z2554⟩,⟨⟨Z360,Z3874,Z360,Z360⟩,Z1027,(R (R Z2034 u39 39) u56 56),(R u120 Z2790 120)⟩,⟨Z503,Z1235,Z2264,(R u57 Z3116 57)⟩,⟨(R Z677 u30 30),Z1537,Z2388,Z3395⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3716,(R u65 Z71 65),(R u65 Z71 65)⟩,Z869,Z1831,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u1 Z401 1),Z3973,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1089,(R u57 Z2080 57),(R u120 Z2833 120)⟩,⟨(R Z540 u67 67),(R u121 Z1280 121),(R u101 Z2307 101),(R (R Z3179 u58 58) u64 64)⟩,⟨(R u7 Z716 7),(R u31 Z1555 31),Z2427,Z3446⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3760,(R Z189 u67 67),(R Z189 u67 67)⟩,(R u84 Z904 84),(R Z1867 u116 116),(R Z2644 u116 116)⟩,⟨⟨Z453,(R (R Z4062 u60 60) u124 124),Z453,Z453⟩,Z1128,Z2145,(R (R u120 Z2909 120) u128 128)⟩,⟨Z583,Z1341,Z2343,Z3251⟩,⟨Z769,(R u31 Z1579 31),Z2466,Z3545⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3792,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R u84 Z948 84),(R u37 Z1913 37),Z2748⟩,⟨Z480,(R (R Z1205 u20 20) u56 56),Z2203,(R u121 Z2941 121)⟩,⟨Z631,(R Z1494 u95 95),Z2367,Z3328⟩,⟨Z794,Z1729,(R u57 Z2497 57),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3670,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u1 Z830 1),(R (R (R Z1787 u3 3) u33 33) u39 39),(R Z2563 u58 58)⟩,⟨⟨(R u71 Z364 71),Z3878,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1049 u5 5),(R u120 Z2051 120),(R u120 Z2794 120)⟩,⟨(R Z515 u3 3),(R u57 Z1245 57),(R Z2273 u124 124),(R u57 Z3124 57)⟩,⟨Z685,Z1541,Z2401,Z3425⟩⟩,⟨⟨⟨Z159,Z3722,Z159,Z159⟩,Z882,(R Z1840 u44 44),(R Z2618 u59 59)⟩,⟨⟨(R u65 Z424 65),Z4010,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1101 u30 30),(R u121 Z2100 121),(R u120 Z2841 120)⟩,⟨Z546,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u101 Z2317 101),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨(R u71 Z733 71),(R u31 Z1559 31),Z2435,Z3458⟩⟩,⟨⟨⟨Z267,Z3764,Z267,Z267⟩,Z908,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u37 Z2703 37)⟩,⟨⟨Z459,(R (R Z4137 u60 60) u124 124),Z459,Z459⟩,(R u31 (R u7 Z1143 7) 31),(R Z2166 u122 122),(R u57 Z2924 57)⟩,⟨(R Z596 u92 92),Z1381,Z2347,(R (R Z3261 u95 95) u128 128)⟩,⟨Z773,(R (R Z1653 u92 92) u95 95),Z2474,Z3566⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3823,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z961,(R u101 Z1933 101),Z2762⟩,⟨Z484,(R u120 (R u84 Z1215 84) 120),Z2219,(R (R u121 Z2945 121) u122 122)⟩,⟨Z638,Z1498,Z2371,Z3337⟩,⟨Z798,(R Z1737 u33 33),(R u121 Z2516 121),Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3645,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z803,Z1753,(R u121 Z2532 121)⟩,⟨⟨(R u7 Z338 7),Z3835,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u84 Z1008 84),(R u101 Z1939 101),(R Z2776 u56 56)⟩,⟨Z491,Z1222,Z2251,(R u121 Z3040 121)⟩,⟨(R Z651 u69 69),Z1530,Z2376,Z3373⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3703,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u65 Z847 65),Z1818,Z2577⟩,⟨⟨(R u71 Z369 71),Z3883,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1064,(R u120 Z2057 120),Z2799⟩,⟨Z525,(R u121 Z1268 121),(R u37 Z2281 37),(R u121 Z3142 121)⟩,⟨Z699,Z1546,Z2412,Z3434⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3750,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z892 84),Z1849,Z2637⟩,⟨⟨Z441,Z4026,Z441,Z441⟩,Z1117,Z2126,(R u120 Z2888 120)⟩,⟨(R (R Z571 u28 28) u44 44),Z1322,Z2333,(R (R Z3207 u122 122) u128 128)⟩,⟨(R u71 Z749 71),(R u31 Z1565 31),(R (R Z2458 u44 44) u64 64),Z3488⟩⟩,⟨⟨⟨Z288,Z3782,Z288,Z288⟩,Z932,Z1905,(R u101 Z2729 101)⟩,⟨⟨Z470,(R (R Z4155 u60 60) u124 124),Z470,Z470⟩,(R u71 Z1165 71),(R (R Z2191 u44 44) u59 59),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨Z605,(R Z1391 u92 92),Z2356,Z3319⟩,⟨Z778,(R (R Z1658 u92 92) u128 128),(R Z2484 u128 128),Z3574⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3656,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z807,Z1757,Z2547⟩,⟨⟨(R u7 Z342 7),Z3866,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R (R u84 Z1020 84) u92 92) u116 116),Z2011,Z2784⟩,⟨Z497,(R u120 (R u84 Z1226 84) 120),Z2258,(R u57 Z3110 57)⟩,⟨(R Z673 u30 30),Z1534,Z2382,Z3386⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3712,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u65 Z856 65),Z1825,(R Z2590 u116 116)⟩,⟨⟨(R u1 Z389 1),(R (R Z3957 u60 60) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1075 u69 69),(R u57 Z2070 57),Z2824⟩,⟨Z532,(R u121 Z1276 121),(R u37 Z2294 37),(R u121 Z3150 121)⟩,⟨Z703,Z1551,Z2420,Z3441⟩⟩,⟨⟨⟨Z185,Z3757,Z185,Z185⟩,(R u84 Z901 84),Z1859,(R Z2641 u116 116)⟩,⟨⟨Z450,(R (R Z4047 u60 60) u124 124),Z450,Z450⟩,Z1125,(R (R Z2141 u44 44) u58 58),(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨Z576,(R (R Z1338 u92 92) u122 122),Z2340,Z3225⟩,⟨Z761,(R u31 Z1571 31),Z2462,Z3524⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3787,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u84 Z944 84),(R u37 Z1910 37),(R u101 Z2738 101)⟩,⟨⟨Z477,Z4167,Z477,Z477⟩,Z1182,(R Z2196 u59 59),(R u121 Z2938 121)⟩,⟨Z626,(R Z1472 u30 30),Z2362,Z3324⟩,⟨Z788,Z1726,Z2488,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3665,(R u1 Z38 1),(R u1 Z38 1)⟩,Z811,(R Z1763 u97 97),Z2557⟩,⟨⟨(R u71 Z361 71),Z3875,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1028,(R (R Z2035 u39 39) u56 56),(R u120 Z2791 120)⟩,⟨Z509,(R u57 Z1239 57),Z2267,(R u57 Z3117 57)⟩,⟨(R Z678 u30 30),Z1538,Z2389,Z3412⟩⟩,⟨⟨⟨Z87,Z3718,Z87,Z87⟩,Z871,Z1834,Z2594⟩,⟨⟨(R u65 Z415 65),(R (R Z3977 u60 60) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1092,(R Z2086 u33 33),(R u120 Z2834 120)⟩,⟨(R Z541 u67 67),Z1282,(R u101 Z2310 101),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨(R u31 (R u7 Z719 7) 31),(R u31 Z1556 31),(R Z2430 u103 103),Z3449⟩⟩,⟨⟨⟨Z247,Z3761,Z247,Z247⟩,(R u84 Z905 84),(R Z1868 u116 116),(R Z2645 u116 116)⟩,⟨⟨Z454,Z4063,Z454,Z454⟩,(R u7 Z1135 7),Z2154,(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨(R Z593 u92 92),(R u31 Z1352 31),Z2344,(R Z3258 u128 128)⟩,⟨Z770,Z1606,Z2468,Z3547⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3801,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u84 Z950 84),(R u37 Z1915 37),Z2753⟩,⟨Z481,(R u84 Z1209 84),Z2205,(R u121 Z2942 121)⟩,⟨Z632,(R Z1495 u95 95),Z2368,Z3331⟩,⟨Z795,Z1732,(R u57 Z2499 57),Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3675,(R u1 Z43 1),(R u1 Z43 1)⟩,Z833,Z1799,(R Z2565 u58 58)⟩,⟨⟨(R u71 Z365 71),Z3879,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1051,(R u120 Z2053 120),(R u120 Z2795 120)⟩,⟨(R Z519 u3 3),(R u57 Z1248 57),(R Z2274 u124 124),(R u121 Z3132 121)⟩,⟨Z686,Z1542,(R Z2406 u39 39),Z3427⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z3724,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,Z883,(R Z1842 u44 44),(R Z2620 u59 59)⟩,⟨⟨(R u65 Z427 65),(R (R Z4014 u60 60) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1102 u30 30),(R u121 Z2102 121),Z2843⟩,⟨(R Z567 u28 28),(R (R Z1312 u28 28) u58 58),Z2325,Z3193⟩,⟨(R u71 Z736 71),(R u31 Z1560 31),Z2439,Z3469⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3775,(R Z270 u5 5),(R Z270 u5 5)⟩,Z910,(R u101 Z1891 101),(R u37 Z2706 37)⟩,⟨⟨Z460,Z4138,Z460,Z460⟩,(R u31 (R u7 Z1146 7) 31),(R Z2167 u122 122),(R u57 Z2925 57)⟩,⟨(R Z597 u92 92),Z1387,Z2348,(R (R Z3262 u95 95) u128 128)⟩,⟨Z774,(R (R (R Z1654 u92 92) u95 95) u128 128),Z2476,Z3568⟩⟩,⟨⟨⟨Z334,Z3824,Z334,Z334⟩,(R Z969 u67 67),(R u101 Z1934 101),Z2770⟩,⟨Z485,(R u120 Z1217 120),Z2220,(R u121 Z3036 121)⟩,⟨Z641,(R Z1499 u95 95),Z2372,Z3338⟩,⟨Z799,Z1749,(R u121 Z2519 121),Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3652,(R u65 Z21 65),(R u65 Z21 65)⟩,Z804,Z1754,(R Z2537 u97 97)⟩,⟨⟨(R u7 Z339 7),Z3840,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R u84 Z1017 84) u92 92),(R u101 Z1940 101),(R u120 Z2780 120)⟩,⟨Z492,(R u120 Z1223 120),Z2253,(R u121 Z3041 121)⟩,⟨Z652,Z1531,Z2377,Z3382⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3707,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u65 Z849 65),Z1819,Z2586⟩,⟨⟨(R u71 Z370 71),Z3885,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1067,(R Z2059 u103 103),Z2804⟩,⟨Z526,(R u121 Z1270 121),(R u37 Z2285 37),(R u121 Z3143 121)⟩,⟨Z700,Z1547,Z2414,Z3436⟩⟩,⟨⟨⟨Z182,Z3752,Z182,Z182⟩,(R u84 Z894 84),Z1851,Z2638⟩,⟨⟨Z443,(R (R Z4031 u60 60) u124 124),Z443,Z443⟩,Z1120,Z2135,(R u120 Z2889 120)⟩,⟨(R (R Z572 u28 28) u44 44),Z1331,Z2335,(R Z3209 u122 122)⟩,⟨(R Z754 u95 95),(R u31 Z1566 31),(R Z2459 u64 64),Z3503⟩⟩,⟨⟨⟨Z290,Z3783,Z290,Z290⟩,Z935,(R u37 Z1906 37),(R u101 Z2732 101)⟩,⟨⟨Z472,(R (R Z4159 u60 60) u124 124),Z472,Z472⟩,(R u71 Z1167 71),(R (R Z2193 u44 44) u59 59),(R u121 Z2935 121)⟩,⟨Z609,(R (R Z1392 u92 92) u95 95),Z2358,Z3321⟩,⟨Z782,Z1712,(R Z2485 u128 128),Z3577⟩⟩⟩,⟨⟨⟨⟨Z35,Z3658,Z35,Z35⟩,Z808,Z1758,Z2548⟩,⟨⟨(R u7 Z343 7),Z3868,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R (R u84 Z1021 84) u92 92) u116 116),Z2022,Z2786⟩,⟨Z499,(R u120 (R u84 Z1227 84) 120),Z2260,(R u57 Z3111 57)⟩,⟨(R Z675 u30 30),Z1535,Z2383,Z3388⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3713,(R u65 Z69 65),(R u65 Z69 65)⟩,Z859,Z1828,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨(R u1 Z396 1),Z3958,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1076,(R u57 Z2074 57),(R (R Z2829 u39 39) u56 56)⟩,⟨Z535,(R u121 Z1277 121),Z2299,Z3158⟩,⟨Z704,Z1552,Z2421,Z3443⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3758,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u84 Z902 84),Z1862,(R Z2642 u116 116)⟩,⟨⟨Z451,Z4048,Z451,Z451⟩,Z1126,(R Z2142 u58 58),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨Z577,(R Z1339 u122 122),Z2341,(R u31 Z3231 31)⟩,⟨Z764,(R u31 Z1572 31),Z2463,Z3531⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3789,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u84 Z945 84),(R u37 Z1911 37),(R u101 Z2742 101)⟩,⟨Z478,Z1184,Z2197,(R u121 Z2939 121)⟩,⟨Z628,Z1490,Z2365,Z3325⟩,⟨Z790,Z1727,(R u57 Z2490 57),Z3609⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3666,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u1 Z814 1),Z1765,Z2560⟩,⟨⟨(R u71 Z362 71),Z3876,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1030,Z2048,(R u120 Z2792 120)⟩,⟨Z512,(R u57 Z1242 57),(R Z2270 u124 124),(R u57 Z3118 57)⟩,⟨Z681,Z1539,Z2392,Z3415⟩⟩,⟨⟨⟨Z141,Z3719,Z141,Z141⟩,Z873,Z1837,(R Z2615 u59 59)⟩,⟨⟨(R u65 Z418 65),Z4002,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1097 u30 30),(R u121 Z2093 121),(R u120 Z2837 120)⟩,⟨(R Z544 u67 67),Z1288,(R u101 Z2311 101),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨(R u31 (R u7 Z722 7) 31),(R u31 Z1557 31),(R Z2432 u103 103),Z3452⟩⟩,⟨⟨⟨Z261,Z3762,Z261,Z261⟩,(R u84 Z906 84),(R Z1869 u116 116),Z2650⟩,⟨⟨Z456,(R (R Z4076 u60 60) u124 124),Z456,Z456⟩,(R u31 (R u7 Z1137 7) 31),Z2161,(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨Z594,(R u31 Z1358 31),Z2345,(R (R Z3259 u95 95) u128 128)⟩,⟨Z771,(R u31 Z1614 31),Z2470,Z3563⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3816,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u84 Z952 84),Z1931,Z2758⟩,⟨Z482,Z1210,Z2217,(R u121 Z2943 121)⟩,⟨Z635,(R Z1496 u95 95),Z2369,Z3333⟩,⟨Z796,(R Z1734 u33 33),(R u57 Z2503 57),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3689,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u65 Z840 65),(R (R (R Z1813 u67 67) u97 97) u103 103),(R Z2566 u58 58)⟩,⟨⟨(R u71 Z366 71),Z3880,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1054,(R u120 Z2054 120),Z2796⟩,⟨Z520,(R u57 Z1251 57),(R Z2275 u124 124),(R u121 Z3136 121)⟩,⟨Z688,Z1543,(R Z2408 u39 39),Z3430⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z3733,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,Z884,(R Z1843 u44 44),Z2632⟩,⟨⟨(R u65 Z430 65),Z4016,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1103,(R u121 Z2106 121),Z2847⟩,⟨(R Z568 u44 44),(R (R Z1313 u30 30) u58 58),Z2329,Z3204⟩,⟨(R u71 Z740 71),(R u31 Z1562 31),Z2444,Z3477⟩⟩,⟨⟨⟨Z285,Z3776,Z285,Z285⟩,Z915,(R u101 Z1892 101),(R u37 Z2710 37)⟩,⟨⟨Z462,(R (R Z4144 u60 60) u124 124),Z462,Z462⟩,(R u31 (R u7 Z1149 7) 31),(R Z2168 u122 122),(R u57 Z2926 57)⟩,⟨(R Z598 u92 92),(R (R Z1388 u92 92) u95 95),Z2349,(R Z3263 u95 95)⟩,⟨Z775,(R (R (R Z1655 u92 92) u95 95) u128 128),Z2479,Z3569⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3825,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u84 Z997 84),(R u101 Z1936 101),Z2771⟩,⟨Z486,(R u84 Z1219 84),Z2221,(R u121 Z3037 121)⟩,⟨Z644,Z1527,Z2373,Z3339⟩,⟨Z800,Z1750,(R u121 Z2523 121),Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3653,(R u65 Z22 65),(R u65 Z22 65)⟩,Z805,Z1755,Z2541⟩,⟨⟨(R u7 Z340 7),Z3854,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R (R u84 Z1018 84) u92 92) u116 116),(R u101 Z1941 101),(R u120 Z2781 120)⟩,⟨Z493,(R u120 Z1224 120),Z2254,Z3105⟩,⟨Z665,Z1532,Z2379,Z3384⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3708,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u65 Z851 65),Z1821,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z386,Z3886,Z386,Z386⟩,(R Z1070 u69 69),Z2064,Z2806⟩,⟨Z529,(R u121 Z1271 121),(R u37 Z2287 37),(R u121 Z3144 121)⟩,⟨Z701,Z1548,Z2415,Z3437⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3754,(R u84 Z183 84),(R u84 Z183 84)⟩,Z895,Z1855,Z2639⟩,⟨⟨Z444,Z4032,Z444,Z444⟩,Z1123,(R (R Z2138 u44 44) u58 58),(R u120 Z2895 120)⟩,⟨Z573,(R (R Z1336 u92 92) u122 122),Z2336,(R (R Z3210 u122 122) u128 128)⟩,⟨Z758,(R u31 Z1568 31),(R (R Z2460 u44 44) u64 64),Z3505⟩⟩,⟨⟨⟨Z293,Z3784,Z293,Z293⟩,(R (R Z938 u3 3) u20 20),(R u37 Z1907 37),(R u101 Z2734 101)⟩,⟨⟨Z473,(R (R Z4165 u60 60) u124 124),Z473,Z473⟩,(R u71 Z1171 71),(R (R Z2194 u44 44) u59 59),(R u121 Z2936 121)⟩,⟨(R Z621 u5 5),(R Z1393 u95 95),Z2359,Z3322⟩,⟨Z785,Z1723,(R Z2486 u128 128),Z3578⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3661,(R u1 Z36 1),(R u1 Z36 1)⟩,Z809,(R Z1760 u97 97),Z2553⟩,⟨⟨(R u7 Z344 7),Z3873,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R (R u84 Z1022 84) u92 92) u116 116),Z2029,Z2788⟩,⟨Z500,(R u120 Z1228 120),Z2262,(R u57 Z3112 57)⟩,⟨(R Z676 u30 30),Z1536,Z2385,Z3390⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3715,(R u65 Z70 65),(R u65 Z70 65)⟩,Z864,Z1830,(R Z2592 u122 122)⟩,⟨⟨(R u1 Z398 1),Z3963,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1086,(R u57 Z2076 57),(R (R Z2830 u39 39) u56 56)⟩,⟨Z538,(R u121 Z1279 121),(R u101 Z2304 101),Z3166⟩,⟨(R u31 (R u7 Z713 7) 31),(R u31 Z1554 31),Z2424,Z3445⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3759,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 Z903 84),(R Z1865 u116 116),(R Z2643 u116 116)⟩,⟨⟨Z452,Z4057,Z452,Z452⟩,Z1127,(R (R Z2143 u44 44) u58 58),(R u120 (R Z2908 u116 116) 120)⟩,⟨Z579,(R (R Z1340 u92 92) u122 122),Z2342,(R (R Z3232 u59 59) u64 64)⟩,⟨Z768,(R u31 Z1577 31),Z2465,Z3534⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3791,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u84 Z947 84),(R u37 Z1912 37),(R u101 Z2745 101)⟩,⟨Z479,Z1196,Z2201,(R u121 Z2940 121)⟩,⟨Z629,Z1493,Z2366,Z3327⟩,⟨Z791,Z1728,(R u57 Z2493 57),Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3668,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u1 Z821 1),Z1773,(R Z2562 u58 58)⟩,⟨⟨(R u71 Z363 71),Z3877,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1032,(R u120 Z2049 120),(R u120 Z2793 120)⟩,⟨(R Z514 u3 3),(R u57 Z1244 57),(R Z2272 u124 124),(R u57 Z3123 57)⟩,⟨Z682,Z1540,Z2394,Z3424⟩⟩,⟨⟨⟨Z156,Z3721,Z156,Z156⟩,Z881,(R Z1839 u44 44),(R Z2616 u59 59)⟩,⟨⟨(R u65 Z421 65),Z4009,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1098 u30 30),(R u121 Z2096 121),(R u120 Z2839 120)⟩,⟨(R Z545 u67 67),(R (R (R Z1310 u28 28) u30 30) u58 58),(R u101 Z2316 101),(R (R Z3183 u30 30) u58 58)⟩,⟨(R u31 (R u7 Z725 7) 31),(R u31 Z1558 31),(R Z2433 u103 103),Z3456⟩⟩,⟨⟨⟨Z264,Z3763,Z264,Z264⟩,Z907,(R Z1870 u116 116),Z2700⟩,⟨⟨Z457,(R (R Z4111 u60 60) u124 124),Z457,Z457⟩,(R u7 Z1139 7),(R Z2164 u122 122),(R u57 Z2923 57)⟩,⟨(R Z595 u92 92),(R (R Z1365 u28 28) u59 59),Z2346,(R (R Z3260 u95 95) u128 128)⟩,⟨Z772,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2472,Z3564⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3820,(R u71 Z330 71),(R u71 Z330 71)⟩,Z958,(R u101 Z1932 101),Z2760⟩,⟨Z483,(R u84 Z1213 84),Z2218,(R u121 Z2944 121)⟩,⟨Z637,(R Z1497 u95 95),Z2370,Z3335⟩,⟨Z797,(R Z1735 u33 33),(R u57 Z2506 57),Z3616⟩⟩⟩,⟨⟨⟨⟨Z61,Z3690,Z61,Z61⟩,(R u65 Z843 65),(R (R (R Z1814 u67 67) u97 97) u103 103),(R Z2567 u58 58)⟩,⟨⟨(R u71 Z367 71),Z3881,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1058,Z2055,Z2797⟩,⟨Z522,(R u57 Z1253 57),Z2276,(R u121 Z3137 121)⟩,⟨Z694,Z1544,Z2409,Z3432⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3743,(R u84 Z179 84),(R u84 Z179 84)⟩,(R Z887 u20 20),Z1846,Z2633⟩,⟨⟨Z436,Z4017,Z436,Z436⟩,Z1111,(R u121 Z2109 121),Z2850⟩,⟨(R (R Z569 u28 28) u44 44),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2330,(R (R Z3205 u122 122) u128 128)⟩,⟨(R u71 Z742 71),(R u31 Z1563 31),(R (R Z2456 u44 44) u64 64),Z3483⟩⟩,⟨⟨⟨Z286,Z3778,Z286,Z286⟩,Z917,(R u101 Z1901 101),(R u37 Z2712 37)⟩,⟨⟨Z467,Z4145,Z467,Z467⟩,(R u71 Z1158 71),(R Z2169 u122 122),(R u57 Z2927 57)⟩,⟨Z599,(R (R Z1389 u92 92) u95 95),Z2351,Z3317⟩,⟨Z776,(R (R Z1656 u95 95) u128 128),(R Z2482 u128 128),Z3570⟩⟩,⟨⟨⟨(R u7 Z336 7),Z3830,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u84 Z999 84),(R u101 Z1937 101),Z2772⟩,⟨Z487,(R u84 Z1220 84),Z2222,(R u121 Z3038 121)⟩,⟨(R Z647 u69 69),Z1528,Z2374,Z3351⟩,⟨Z801,Z1751,(R u121 Z2525 121),Z3633⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2487148 ok2487148)
