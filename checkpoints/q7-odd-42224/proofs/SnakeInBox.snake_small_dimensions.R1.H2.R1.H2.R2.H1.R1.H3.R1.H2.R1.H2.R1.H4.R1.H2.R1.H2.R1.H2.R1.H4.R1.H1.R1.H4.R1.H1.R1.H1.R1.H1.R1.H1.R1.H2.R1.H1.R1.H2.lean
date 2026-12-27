import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2478454 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 138548666662936) (lf 155653) (lf 155653)) (lf 24741763391523) (lf 1153027620231119024) (lf 129757741613220)) (node (node (lf 1433759) (lf 109963645616186) (lf 1433759) (lf 1433759)) (lf 468400752277372964) (lf 1925325) (lf 139104127393965)) (node (lf 118209782210711) (lf 12819243183) (lf 999917878962077846) (lf 572022031244836926)) (node (lf 4228128799) (lf 106115288604825) (lf 9298154428528259072156) (lf 3260715))) (node (node (node (lf 4630683653) (lf 98967321215016) (lf 4630683653) (lf 4630683653)) (lf 88255274378863047984037892) (lf 117111747322053) (lf 130857387475110)) (node (node (lf 11879587985) (lf 138551351017536) (lf 11879587985) (lf 11879587985)) (lf 8560118009301034123400) (lf 15906480325) (lf 139654017663150)) (node (lf 119309428007063) (lf 11215841098488869093392) (lf 1008925627905540248) (lf 3187075)) (node (lf 14966841503) (lf 35738356244535) (lf 140202833862871) (lf 3211591))) (node (node (node (lf 9740061028098951421956) (lf 116559775957036) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 125905692565637) (lf 179227241136199) (lf 128108541542600)) (node (node (lf 46732801122323) (lf 139652204838996) (lf 46732801122323) (lf 46732801122323)) (lf 1053944578930204834) (lf 123159329734800) (lf 7986798679)) (node (lf 87421711769747) (lf 1499299) (lf 68725718605853) (lf 3211535)) (node (lf 53328528744465) (lf 96114251527134608856825886) (lf 123710025212065) (lf 3195229))) (node (node (node (lf 42334217805837) (lf 126455917625396) (lf 42334217805837) (lf 42334217805837)) (lf 127004935774371) (lf 114912455614601) (lf 1941613)) (node (node (lf 30238247673875) (lf 1884262) (lf 30238247673875) (lf 30238247673875)) (lf 130304007577741) (lf 50583239688212) (lf 68727664902236)) (node (lf 3394345040695296950284) (lf 64875347238950) (lf 123709890977949) (lf 3277083)) (node (lf 106113677861009) (lf 9371806279240076607646) (lf 13060772241828668530722) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 98966515908636) (lf 1204357) (lf 1204357)) (lf 55528357404707) (lf 1153027619828400288) (lf 61029808365639)) (node (node (lf 2214731785) (lf 125356808634426) (lf 2214731785) (lf 2214731785)) (lf 97318121824421) (lf 5436448837) (lf 1135037413930401964)) (node (lf 1253401) (lf 12819226791) (lf 122060220711062) (lf 140754602934462)) (node (lf 4228112407) (lf 864792845495894168) (lf 69825498701915) (lf 3326257))) (node (node (node (lf 11074117765) (lf 109962437656616) (lf 11074117765) (lf 11074117765)) (lf 125905424130211) (lf 117111478853765) (lf 57731273498665)) (node (node (lf 1543675923) (lf 123158724870216) (lf 1543675923) (lf 1543675923)) (lf 32438613270563) (lf 15906480269) (lf 974931)) (node (lf 828750302635278472) (lf 106114751783081) (lf 6241869907) (lf 3260675)) (node (lf 35736342749213) (lf 35738356211759) (lf 140202699612319) (lf 3162443))) (node (node (node (lf 92918464454789) (lf 126455380754476) (lf 92918464454789) (lf 92918464454789)) (lf 1368103) (lf 15436792007) (lf 1925227)) (node (node (lf 29138736029701) (lf 1753174) (lf 29138736029701) (lf 29138736029701)) (lf 59926403964965) (lf 6107619411) (lf 8389615723)) (node (lf 120407060603027) (lf 837769598329962642) (lf 68725987057741) (lf 3326223)) (node (lf 87046200935750735069642768) (lf 106115691405487) (lf 141302345441441) (lf 3211615))) (node (node (node (lf 95118293082253) (lf 102266795671606) (lf 95118293082253) (lf 95118293082253)) (lf 127005875298467) (lf 128107668906181) (lf 68726792429645)) (node (node (lf 30238650327059) (lf 139654889193596) (lf 30238650327059) (lf 30238650327059)) (lf 1062946280693907596) (lf 14497259716) (lf 17181941996)) (node (lf 414348759850450956) (lf 12282290327) (lf 123709890928845) (lf 3326241)) (node (lf 8265006124671624741008) (lf 4362584096) (lf 57731139018789) (lf 3187075)))) (node (node (node (node (lf 1089541) (lf 116558702215196) (lf 1089541) (lf 1089541)) (lf 55528357437477) (lf 55531042054213) (lf 4353927054535982596134)) (node (node (lf 5436088337) (lf 139650460008506) (lf 5436088337) (lf 5436088337)) (lf 101716705222821) (lf 7315497029) (lf 69826438324271)) (node (lf 18143619751945) (lf 1450033) (lf 123709622509769) (lf 141304359002305)) (node (lf 10805829787) (lf 67074370527258) (lf 69825498701855) (lf 3277119))) (node (node (node (lf 1122313) (lf 126455112319016) (lf 1122313) (lf 1122313)) (lf 99517413531813) (lf 125908377182341) (lf 7047258185)) (node (node (lf 10403111059) (lf 138551887888456) (lf 10403111059) (lf 10403111059)) (lf 10994736881380318601250) (lf 53331750395921) (lf 67078128943186)) (node (lf 7969822190145161576584) (lf 106114751733905) (lf 14832853147) (lf 3350935)) (node (lf 53330676293663) (lf 69823350956063) (lf 53332690051153) (lf 3293515))) (node (node (node (lf 92919001391241) (lf 100067638165556) (lf 92919001391241) (lf 92919001391241)) (lf 30239724216359) (lf 44535120437257) (lf 7449960547)) (node (node (lf 46731190509573) (lf 126458870415456) (lf 46731190509573) (lf 46731190509573)) (lf 486415151055323172) (lf 51132995625029) (lf 8523833435)) (node (lf 981886983952621714) (lf 3557064724) (lf 51132995575837) (lf 3277077)) (node (lf 106113677910169) (lf 106115691372703) (lf 9445746397715736690848) (lf 3318163))) (node (node (node (lf 918828891648401540) (lf 117659958689846) (lf 918828891648401540) (lf 918828891648401540)) (lf 1035927981128999074) (lf 7969930299079227113608) (lf 13429788191944845590604)) (node (lf 10256777031044749778962) (lf 3288719399) (lf 47834326425623) (lf 2089087)) (node (lf 121506840682637) (lf 101717107974313) (lf 123709890863261) (lf 3309861)) (node (lf 2886000675) (lf 106115691389089) (lf 468429893160960036) (lf 98966247473176)))) (node (node (node (node (lf 4630585349) (lf 126454307012636) (lf 4630585349) (lf 4630585349)) (lf 29140078338053) (lf 55531042021381) (lf 130857454854342)) (node (node (lf 11879456909) (lf 123158187999296) (lf 11879456909) (lf 11879456909)) (lf 6789194545579406164104) (lf 14832771277) (lf 140203773485287)) (node (lf 17593863929864) (lf 35737416605737) (lf 123709622493337) (lf 141304291885248)) (node (lf 12819095707) (lf 105015911211163) (lf 12913288357382577635358) (lf 3195205))) (node (node (node (lf 22541666230281) (lf 100067101294636) (lf 22541666230281) (lf 22541666230281)) (lf 125906229469349) (lf 1630279) (lf 128108608659657)) (node (node (lf 29138736029715) (lf 125358553464916) (lf 29138736029715) (lf 29138736029715)) (lf 129205167038635) (lf 123709085556937) (lf 974903)) (node (lf 32437539397651) (lf 1532085) (lf 53332555817045) (lf 3178765)) (node (lf 35736342732817) (lf 69823216705583) (lf 53332622934096) (lf 3244369))) (node (node (node (lf 900803498022609028) (lf 116560312827956) (lf 900803498022609028) (lf 900803498022609028)) (lf 56628540137507) (lf 468418346611163144) (lf 16040960235)) (node (node (lf 83418980732527781374738436) (lf 126459138850916) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 97318390292621) (lf 50583239802948) (lf 2072701)) (node (lf 18143888187405) (lf 12349513892) (lf 105181121531399715726917660) (lf 3277079)) (node (lf 106113677893785) (lf 105015911309471) (lf 6778806307) (lf 3178861))) (node (node (node (lf 385055) (lf 1490998) (lf 385055) (lf 385055)) (lf 26940786663433) (lf 876621) (lf 139104127639725)) (node (lf 118207768879251) (lf 7449468971) (lf 531472590289027094) (lf 572024230805094494)) (node (lf 120956816408716) (lf 101717107875993) (lf 139103053717661) (lf 3260711)) (node (lf 1351843) (lf 141300197695665) (lf 130307497435301) (lf 109961363914776))))) (node (node (node (node (node (lf 286725) (lf 139648178307096) (lf 286725) (lf 286725)) (lf 29139809902627) (lf 1153027620231119008) (lf 1062977070777794724)) (node (node (lf 11678236816) (lf 116560715481146) (lf 11678236816) (lf 11678236816)) (lf 468396903785332744) (lf 1925339) (lf 1135037413930598604)) (node (lf 819742003801809042) (lf 16040468655) (lf 122060287959190) (lf 140203773386943)) (node (lf 6375612447) (lf 864792845495992488) (lf 9298167940976408625308) (lf 3309867))) (node (node (node (lf 4630814725) (lf 100066832859176) (lf 4630814725) (lf 4630814725)) (lf 88255274414894044026257412) (lf 125907840344261) (lf 1908841)) (node (node (lf 14027071633) (lf 139650862661696) (lf 14027071633) (lf 14027071633)) (lf 8560118009301034107016) (lf 13758931085) (lf 139654017630382)) (node (lf 119307817394313) (lf 11215908654132681342992) (lf 1008925627771322520) (lf 3195139)) (node (lf 8191210140627843104918) (lf 35738356244527) (lf 123710025162911) (lf 3227975))) (node (node (node (lf 9740205143287027277828) (lf 117659287601196) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 125906229436549) (lf 127008023060679) (lf 128108541542568)) (node (node (lf 15944596496389) (lf 123159664394326) (lf 15944596496389) (lf 15944596496389)) (lf 1053944579064422562) (lf 5839167571) (lf 7986798647)) (node (lf 102815008792731) (lf 1499283) (lf 53332555767885) (lf 3244303)) (node (lf 53330676293657) (lf 96114251527134608588390430) (lf 141302345490649) (lf 3277149))) (node (node (node (lf 9887797112474236461060) (lf 1474612) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 100617059377319) (lf 128107668906183) (lf 68726792478821)) (node (node (lf 47830433718291) (lf 138553901154406) (lf 47830433718291) (lf 47830433718291)) (lf 130303739076749) (lf 121510599237829) (lf 8389492828)) (node (lf 414348759850500116) (lf 64875347238934) (lf 139103053766869) (lf 3326235)) (node (lf 123705863905425) (lf 1581121) (lf 1876069) (lf 3309935)))) (node (node (node (node (lf 1335429) (lf 100066027552796) (lf 1335429) (lf 1335429)) (lf 55528894275619) (lf 1613893) (lf 61029808365607)) (node (node (lf 3288473609) (lf 126456320278586) (lf 3288473609) (lf 3288473609)) (lf 92919941079177) (lf 6241787981) (lf 1135037413527748780)) (node (lf 18143619768341) (lf 16040452263) (lf 123709622509781) (lf 1153061708313116862)) (node (lf 6375596055) (lf 1531963) (lf 53332690034719) (lf 3162431))) (node (node (node (lf 13221601413) (lf 116559507521576) (lf 13221601413) (lf 13221601413)) (lf 99517413499043) (lf 125907571875973) (lf 7047274569)) (node (node (lf 1812111379) (lf 125357748158536) (lf 1812111379) (lf 1812111379)) (lf 32438747488291) (lf 8707854109071898083468) (lf 1007715)) (node (lf 972865490711134344) (lf 106114751766697) (lf 6241869851) (lf 3285391)) (node (lf 53328528793629) (lf 35738356211743) (lf 1008928926708973726) (lf 3195211))) (node (node (node (lf 92919001325701) (lf 1409068) (lf 92919001325701) (lf 92919001325701)) (lf 25841275035683) (lf 1646665) (lf 7449976939)) (node (node (lf 46730922074117) (lf 138552827412566) (lf 46730922074117) (lf 46730922074117)) (lf 26941055082509) (lf 5839151123) (lf 8389615707)) (node (lf 120409073885339) (lf 1482805) (lf 53332555702301) (lf 3178773)) (node (lf 87046201075363972919820304) (lf 106115691405471) (lf 9445746397716005191888) (lf 3244383))) (node (node (node (lf 95118293049477) (lf 105565330604086) (lf 95118293049477) (lf 95118293049477)) (lf 127005875364007) (lf 128107668971721) (lf 68726792429613)) (node (lf 47832446984211) (lf 1062944631225090188) (lf 14765695172) (lf 17181941980)) (node (lf 88521223397517) (lf 105015642742935) (lf 139103322218709) (lf 3178789)) (node (lf 2617548835) (lf 35738289045536) (lf 59930162274341) (lf 3219847)))) (node (node (node (node (lf 872488965) (lf 117658213859356) (lf 872488965) (lf 872488965)) (lf 29139809902597) (lf 46734143692805) (lf 4353900032388126785574)) (node (node (lf 5436219409) (lf 109964048269376) (lf 5436219409) (lf 5436219409)) (lf 97318121808009) (lf 7315628109) (lf 69826438291503)) (node (lf 17593863946260) (lf 26941189365801) (lf 123709622509721) (lf 141304358772929)) (node (lf 10805829783) (lf 67074169061402) (lf 69825364451415) (lf 3309887))) (node (node (node (lf 22541666164741) (lf 1376296) (lf 22541666164741) (lf 22541666164741)) (lf 95119098552453) (lf 1026937276964864197) (lf 7047258153)) (node (node (lf 1237139) (lf 139651399532616) (lf 1237139) (lf 1237139)) (lf 102816082665643) (lf 53331750363153) (lf 1040503)) (node (lf 972878685320454280) (lf 797232803100295312) (lf 14967070875) (lf 3178761)) (node (lf 18143888220177) (lf 34638576148527) (lf 53332690051105) (lf 3342667))) (node (node (node (lf 110511187435657) (lf 102266661453876) (lf 110511187435657) (lf 110511187435657)) (lf 56628003282983) (lf 468418346611163204) (lf 8255299691)) (node (node (lf 46732801187861) (lf 1835104) (lf 46732801187861) (lf 46732801187861)) (lf 486415151055323148) (lf 51132995624981) (lf 8523833403)) (node (lf 1286173) (lf 3557064724) (lf 68725718556701) (lf 3326229)) (node (lf 123705863954585) (lf 140200686117047) (lf 9445746396616225063072) (lf 3342687))) (node (node (node (lf 918828892453732493) (lf 123157516910646) (lf 918828892453732493) (lf 918828892453732493)) (lf 1384489) (lf 8560262138234951729288) (lf 13429720636300764741676)) (node (lf 10256777044239291965458) (lf 4228259887) (lf 52232641372183) (lf 69827243663455)) (node (lf 87971467575436) (lf 101717107974297) (lf 139103322218653) (lf 3162407)) (node (lf 441375855776923683) (lf 141300197744825) (lf 486444291670442020) (lf 100065759117336)))) (node (node (node (node (lf 1409392645) (lf 1277980) (lf 1409392645) (lf 1409392645)) (lf 55528894341157) (lf 11953868503918762827780) (lf 130857454854310)) (node (node (lf 14026940557) (lf 125357211287616) (lf 14026940557) (lf 14026940557)) (lf 8560118009301034123428) (lf 15906513101) (lf 140203773452463)) (node (lf 88520954929289) (lf 26941055115281) (lf 119311307448473) (lf 141304291655872)) (node (lf 14966579355) (lf 12550758555) (lf 123710025195735) (lf 3227973))) (node (node (node (lf 40133852274697) (lf 102266124582956) (lf 40133852274697) (lf 40133852274697)) (lf 125905424130181) (lf 56630687899719) (lf 128108608659625)) (node (node (lf 46730922074131) (lf 126458065109076) (lf 46730922074131) (lf 46730922074131)) (lf 129205167055019) (lf 123709085524113) (lf 8523800679)) (node (lf 50031738724379) (lf 1482915) (lf 68725987057755) (lf 3195149)) (node (lf 53328528777233) (lf 69823216705567) (lf 53332622934048) (lf 3342673))) (node (node (node (lf 900812294115631236) (lf 117659824472116) (lf 900812294115631236) (lf 900812294115631236)) (lf 56628540203047) (lf 468418346611146760) (lf 15906726059)) (node (node (lf 83418980840614172431630340) (lf 1867876) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 130304007577771) (lf 50583239802900) (lf 68727664902236)) (node (lf 51129505521685) (lf 1499191) (lf 105181121517887267174711324) (lf 3326231)) (node (lf 123705863938201) (lf 140200551866551) (lf 7181492323) (lf 3309933))) (node (node (node (lf 148437157003280) (lf 138550679928886) (lf 148437157003280) (lf 148437157003280)) (lf 26940786647049) (lf 876635) (lf 139104127590605)) (node (lf 100615985504407) (lf 4228243495) (lf 531476438915268630) (lf 572024230805094462)) (node (lf 120957017759884) (lf 106115288703145) (lf 139103053652125) (lf 3309863)) (node (lf 11476983971) (lf 141300197695649) (lf 129757943210180) (lf 116558433779736))))) (node (node (node (node (node (lf 286739) (lf 92369446043676) (lf 286739) (lf 286739)) (lf 55528088969251) (lf 1153027620231053472) (lf 1892455)) (node (node (lf 1187857) (lf 117660227125306) (lf 1187857) (lf 1187857)) (lf 468400752277372936) (lf 15705260236) (lf 1135037413930598572)) (node (lf 963870386419859607) (lf 11745452199) (lf 118761685827734) (lf 140754603065566)) (node (lf 2080595991) (lf 864792845495992472) (lf 1826911) (lf 3178801))) (node (node (node (lf 11074084997) (lf 102265856147496) (lf 11074084997) (lf 11074084997)) (lf 95119098552483) (lf 112713432342661) (lf 7047274597)) (node (node (lf 7674638256168252833928) (lf 116561655005256) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1400875) (lf 15906611405) (lf 1007735)) (node (lf 119309428072601) (lf 97318524526761) (lf 1794139) (lf 3227907)) (node (lf 1318945) (lf 35738356244511) (lf 140202833862815) (lf 3260743))) (node (node (node (lf 9740205152083120300036) (lf 123156845821996) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 6641602578041397330052) (lf 14362935495) (lf 128108541313192)) (node (node (lf 29139004497941) (lf 125358687682646) (lf 29139004497941) (lf 29139004497941)) (lf 1417261) (lf 6107603027) (lf 7986667575)) (node (lf 120407194837147) (lf 1532067) (lf 68725987057749) (lf 3260687)) (node (lf 53330676293649) (lf 96114251522628260181950494) (lf 123710025179297) (lf 3342685))) (node (node (node (lf 9887797121270329483268) (lf 138550545711156) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 127005338443943) (lf 119310502125705) (lf 59930565189677)) (node (node (lf 30238650343447) (lf 2064508) (lf 30238650343447) (lf 30238650343447)) (lf 792728653582860428) (lf 120960776315076) (lf 141304224653533)) (node (lf 414348759850500108) (lf 64874877337622) (lf 121510733455517) (lf 3178785)) (node (lf 123708011454617) (lf 35738356162593) (lf 59930162520133) (lf 3342703)))) (node (node (node (node (lf 1335443) (lf 105563585773596) (lf 1335443) (lf 1335443)) (lf 29140078370853) (lf 46734412161093) (lf 61029808136231)) (node (node (lf 5435957257) (lf 1523770) (lf 5435957257) (lf 5435957257)) (lf 97318121824393) (lf 5436448781) (lf 1957999)) (node (lf 13745439023113) (lf 16040583343) (lf 119311441764553) (lf 140203706269886)) (node (lf 6375858207) (lf 67624193450011) (lf 69825498701911) (lf 3211583))) (node (node (node (lf 13221798021) (lf 117659019165736) (lf 13221798021) (lf 13221798021)) (lf 125905692565667) (lf 125908377247941) (lf 7047274537)) (node (node (lf 5570207763) (lf 126457259802696) (lf 5570207763) (lf 5570207763)) (lf 58827831861283) (lf 1712209) (lf 1007699)) (node (lf 972878685320454294) (lf 97318390276241) (lf 6376087579) (lf 3293443)) (node (lf 35736342749209) (lf 69823350956087) (lf 1144037465621479582) (lf 3244363))) (node (node (node (lf 110511187370117) (lf 138550008840236) (lf 110511187370117) (lf 110511187370117)) (lf 30239321546787) (lf 44535120453701) (lf 7315742819)) (node (node (lf 46732801155093) (lf 139652339056726) (lf 46732801155093) (lf 46732801155093)) (lf 59926672416805) (lf 12470404365078758055954) (lf 8389615675)) (node (lf 120409073901723) (lf 434212) (lf 68725987057693) (lf 3195157)) (node (lf 88521357631641) (lf 140200686117051) (lf 9445746397716005191840) (lf 3277151))) (node (node (node (lf 112711552966797) (lf 109963377180726) (lf 112711552966797) (lf 112711552966797)) (lf 819750800968704162) (lf 128107132035209) (lf 59930162339885)) (node (lf 47832447049751) (lf 1062946280693858444) (lf 120960776315076) (lf 16980476124)) (node (lf 121506840682651) (lf 855785096552431766) (lf 123709890928797) (lf 3195173)) (node (lf 2885984291) (lf 4362469408) (lf 486445941139456068) (lf 85772107743256)))) (node (node (node (node (lf 1409359877) (lf 123155772080156) (lf 1409359877) (lf 1409359877)) (lf 55528894308389) (lf 55530236715013) (lf 4353927054535982366758)) (node (node (lf 9731940489) (lf 116561118134336) (lf 9731940489) (lf 9731940489)) (lf 101716705222793) (lf 6241755149) (lf 1648378493627318318)) (node (lf 13745371906056) (lf 35737416622125) (lf 119311441666201) (lf 141304224555201)) (node (lf 14966595743) (lf 549473243359428634) (lf 69825364418591) (lf 3350935))) (node (node (node (lf 40133852209157) (lf 138549740404776) (lf 40133852209157) (lf 40133852209157)) (lf 125905692598437) (lf 954875284611965060) (lf 57731139051561)) (node (node (lf 1269907) (lf 117661971955796) (lf 1269907) (lf 1269907)) (lf 129204361732267) (lf 1513254010118275088) (lf 974951)) (node (lf 1269787) (lf 864788446912512144) (lf 122060556427418) (lf 3227913)) (node (lf 35736342732825) (lf 34638576148511) (lf 53332689952801) (lf 3178833))) (node (node (node (lf 110512261177481) (lf 105565196386356) (lf 110512261177481) (lf 110512261177481)) (lf 56628540153895) (lf 360328107062231048) (lf 7449960491)) (node (node (lf 46732801122309) (lf 138553498501216) (lf 46732801122309) (lf 46732801122309)) (lf 486413501586505740) (lf 46734814781461) (lf 8255266875)) (node (lf 51129505521691) (lf 3557064724) (lf 68725718491165) (lf 3211543)) (node (lf 123708011454623) (lf 140200686117039) (lf 6913040483) (lf 3195235))) (node (node (node (lf 253969) (lf 125356540198966) (lf 253969) (lf 253969)) (lf 26940786663461) (lf 8560262142083443753096) (lf 139104127639781)) (node (lf 87421443301523) (lf 7449485359) (lf 531476438915366982) (lf 69827243663423)) (node (lf 120957017759898) (lf 106115288719529) (lf 139103053717709) (lf 3211559)) (node (lf 11208532131) (lf 141300197744817) (lf 486445941139210276) (lf 102264782405656)))) (node (node (node (node (lf 2483134469) (lf 138548935098396) (lf 2483134469) (lf 2483134469)) (lf 55528357404677) (lf 11953940561512800755716) (lf 1071984270166769830)) (node (node (lf 11879456905) (lf 126456722931776) (lf 11879456905) (lf 11879456905)) (lf 8560081976655523119240) (lf 14027432077) (lf 139654017663206)) (node (lf 119307817394327) (lf 35737416605713) (lf 123709622395033) (lf 141304157438144)) (node (lf 12819095703) (lf 104466155389082) (lf 140202833862875) (lf 3293509))) (node (node (node (lf 40134926016521) (lf 105564659515436) (lf 40134926016521) (lf 40134926016521)) (lf 99517413499013) (lf 179226167279687) (lf 128108608430249)) (node (node (lf 29139004465171) (lf 1736788) (lf 29139004465171) (lf 29139004465171)) (lf 837765199746654370) (lf 123159329734856) (lf 8523800663)) (node (lf 10404368998033204142098) (lf 1482899) (lf 53332555816989) (lf 3326221)) (node (lf 53330676293661) (lf 69823216672815) (lf 53332622835744) (lf 3227987))) (node (node (node (lf 24740957921293) (lf 123157382692916) (lf 24740957921293) (lf 24740957921293)) (lf 10847144907794660253730) (lf 128106595147973) (lf 16040943787)) (node (node (lf 1237015) (lf 138553766936676) (lf 1237015) (lf 1237015)) (lf 130303739125901) (lf 46734747664404) (lf 8389607532)) (node (lf 51129505521677) (lf 34638307581975) (lf 123709890978005) (lf 3195163)) (node (lf 106113677893777) (lf 140200551833775) (lf 6913024035) (lf 3211631))) (node (node (node (lf 1302673) (lf 139650191573046) (lf 1302673) (lf 1302673)) (lf 57727649128457) (lf 181426532859980) (lf 139104127590573)) (node (lf 118208171548823) (lf 7449468967) (lf 122610110881943) (lf 572024230804963390)) (node (lf 2214846491) (lf 106115288703129) (lf 9298167940976811344076) (lf 3195179)) (node (lf 1368227) (lf 141300197630113) (lf 129757943210148) (lf 123155503644696))))) (node (node (node (node (node (lf 141839281831940) (lf 94568469331996) (lf 141839281831940) (lf 141839281831940)) (lf 29140078338083) (lf 9445602264933327044768) (lf 61029942616135)) (node (node (lf 5435957261) (lf 123157785346106) (lf 5435957261) (lf 5435957261)) (lf 468400752277356552) (lf 1679437) (lf 1067481769849749676)) (node (lf 963870386419851410) (lf 16040452267) (lf 999917878962077846) (lf 140754603065534)) (node (lf 4228112411) (lf 833265998702641304) (lf 53332690034775) (lf 3309873))) (node (node (node (lf 13221568645) (lf 105564391079976) (lf 13221568645) (lf 13221568645)) (lf 99517145063587) (lf 125908377215173) (lf 57731273498697)) (node (node (lf 1204243) (lf 117661166649416) (lf 1204243) (lf 1204243)) (lf 32438747504683) (lf 14832738445) (lf 974947)) (node (lf 119309428007049) (lf 106114751783085) (lf 6376104027) (lf 3252619)) (node (lf 18144022470681) (lf 69823350956091) (lf 140202699612375) (lf 3342663))) (node (node (node (lf 84122371432581) (lf 125355869110316) (lf 84122371432581) (lf 84122371432581)) (lf 8412490009117514285188) (lf 15436677319) (lf 128108407095464)) (node (node (lf 46731190542357) (lf 126458199326806) (lf 46731190542357) (lf 46731190542357)) (lf 59926672416811) (lf 5704933395) (lf 8523849851)) (node (lf 102814874558611) (lf 1532051) (lf 53332555767837) (lf 3293455)) (node (lf 87045020344130017658339344) (lf 106115691405495) (lf 141302345474257) (lf 3162463))) (node (node (node (lf 86321394720901) (lf 139650057355316) (lf 86321394720901) (lf 86321394720901)) (lf 127005875314855) (lf 114912455598217) (lf 68726792478765)) (node (node (lf 47832447000599) (lf 2080894) (lf 47832447000599) (lf 47832447000599)) (lf 1062946280693907620) (lf 14765719765) (lf 140754468831452)) (node (lf 414347110381682700) (lf 12819292311) (lf 139103053766813) (lf 3211553)) (node (lf 123708011454609) (lf 4362584112) (lf 59930162520101) (lf 3252619)))) (node (node (node (node (lf 10872832132) (lf 109961632350236) (lf 10872832132) (lf 10872832132)) (lf 24741763391493) (lf 55530505183301) (lf 4353927054535982596166)) (node (node (lf 3288604689) (lf 138550948364346) (lf 3288604689) (lf 3288604689)) (lf 128104984289447) (lf 6241755205) (lf 69826438324327)) (node (lf 18143619768329) (lf 8781505959783715651750) (lf 119311441764505) (lf 141304359002337)) (node (lf 3468267126628559306774) (lf 67074370527274) (lf 53332690001951) (lf 3244351))) (node (node (node (lf 882795696314450053) (lf 123156577386536) (lf 882795696314450053) (lf 882795696314450053)) (lf 125906229436579) (lf 117111747289221) (lf 57731273269289)) (node (node (lf 1812127763) (lf 1638472) (lf 1812127763) (lf 1812127763)) (lf 10994736874783114616866) (lf 53331750395977) (lf 811091)) (node (lf 972878684850667656) (lf 106114751766673) (lf 14967087323) (lf 3326211)) (node (lf 53328528793625) (lf 69823350956079) (lf 1843297) (lf 3260747))) (node (node (node (lf 110512261111941) (lf 139649520484396) (lf 110512261111941) (lf 110512261111941)) (lf 56627600613411) (lf 44535120453641) (lf 7315742763)) (node (node (lf 29139004465157) (lf 125359358771296) (lf 29139004465157) (lf 29139004465157)) (lf 216197523944275980) (lf 1744981) (lf 8523833451)) (node (lf 981871590655615122) (lf 434196) (lf 68725718556749) (lf 3227925)) (node (lf 106113677910173) (lf 106115691372719) (lf 9445746397716005126304) (lf 3293535))) (node (node (node (lf 918820095555379332) (lf 116560447045686) (lf 918820095555379332) (lf 918820095555379332)) (lf 1035923583082487970) (lf 128107668906121) (lf 68726792233005)) (node (lf 10256632915856673923090) (lf 3288719403) (lf 1761367) (lf 140754468831452)) (node (lf 121506572230797) (lf 106115288719541) (lf 139103322218701) (lf 3260709)) (node (lf 6644080675) (lf 106115691389105) (lf 486445941139456036) (lf 92369177608216)))) (node (node (node (node (lf 2483101701) (lf 125354795368476) (lf 2483101701) (lf 2483101701)) (lf 55528088969221) (lf 55531042086981) (lf 128108608413863)) (node (node (lf 10805715085) (lf 117660629778496) (lf 10805715085) (lf 10805715085)) (lf 128104984289417) (lf 7315496973) (lf 1648386740300103726)) (node (lf 17593863946248) (lf 35737416622121) (lf 123709622493385) (lf 141304291885280)) (node (lf 10671579287) (lf 12819325083) (lf 12913153249393756520478) (lf 3178821))) (node (node (node (lf 40134925950981) (lf 98967589650476) (lf 40134925950981) (lf 40134925950981)) (lf 99517145063557) (lf 1026932878649892996) (lf 7047028777)) (node (node (lf 15944596496403) (lf 123159530176596) (lf 15944596496403) (lf 15944596496403)) (lf 102815948431523) (lf 1513262256791060496) (lf 974935)) (node (lf 32437673631771) (lf 1499317) (lf 1810525) (lf 3326217)) (node (lf 53328528777241) (lf 69823216705591) (lf 53332555735073) (lf 3211601))) (node (node (node (lf 110512261243017) (lf 109963242962996) (lf 110512261243017) (lf 110512261243017)) (lf 30239724199971) (lf 468414498119122952) (lf 7181459499)) (node (node (lf 83417800140907063963435012) (lf 139653010145376) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 486415151055273996) (lf 51132995510293) (lf 8255135803)) (node (lf 51129237069837) (lf 12416622757) (lf 105180088500219139439820828) (lf 3227927)) (node (lf 88521223381137) (lf 140200686117023) (lf 7181475939) (lf 3309923))) (node (node (node (lf 385041) (lf 126456051843126) (lf 385041) (lf 385041)) (lf 22542605918217) (lf 745549) (lf 130307900350637)) (node (lf 100615582834835) (lf 4228243499) (lf 531476438915366934) (lf 69826438225983)) (node (lf 990879889489084556) (lf 106115288719513) (lf 121510330736797) (lf 3227943)) (node (lf 11476967587) (lf 141300197744801) (lf 130307766132933) (lf 105563317338136)))) (node (node (node (node (lf 2483200005) (lf 139648446742556) (lf 2483200005) (lf 2483200005)) (lf 55528894275589) (lf 11953940565911115702276) (lf 127558852591782)) (node (node (lf 14026940553) (lf 1572928) (lf 14026940553) (lf 14026940553)) (lf 8560118005452542083208) (lf 14832738501) (lf 131407344877742)) (node (lf 119307280507017) (lf 35737416572945) (lf 1008925627905638600) (lf 3162371)) (node (lf 14966579351) (lf 1564735) (lf 123710025195679) (lf 3342661))) (node (node (node (lf 40134926082057) (lf 109962706092076) (lf 40134926082057) (lf 40134926082057)) (lf 125906229502117) (lf 179227241021511) (lf 128108474212521)) (node (node (lf 46731190509587) (lf 138552693194836) (lf 46731190509587) (lf 46731190509587)) (lf 1053937981860438178) (lf 114912656949392) (lf 8523800631)) (node (lf 10404369013426501148690) (lf 1532087) (lf 68725718605909) (lf 3162383)) (node (lf 35736342700049) (lf 69823216672799) (lf 53332488618016) (lf 3178845))) (node (node (node (lf 24740957888517) (lf 125356405981236) (lf 24740957888517) (lf 24740957888517)) (lf 10847144912193109418018) (lf 110514274869385) (lf 130857723322538)) (node (node (lf 17044108140563) (lf 139653278580836) (lf 17044108140563) (lf 17044108140563)) (lf 97318390243469) (lf 414377900465750036) (lf 8389607516)) (node (lf 144131132739452940) (lf 34088551759894) (lf 139103322218715) (lf 3244315)) (node (lf 123708011454621) (lf 140200551833759) (lf 7181459491) (lf 3244399))) (node (node (node (lf 1433745) (lf 105565599039546) (lf 1433745) (lf 1433745)) (lf 216195324652584968) (lf 1794253) (lf 130307497500845)) (node (lf 118209782161559) (lf 7449600047) (lf 122060287959238) (lf 572024230268092478)) (node (lf 2214846487) (lf 101716973658265) (lf 9298167940976811344028) (lf 3244331)) (node (lf 1351717) (lf 869299194036617376) (lf 127558718357668) (lf 1245208))))))
set_option maxRecDepth 524288 in
private def p2478454 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2abe041888d155b050c1ce82d902e51e461e0879100f51d163f0874495571b64267889f154207944cf8aa98a6e2a8a553caa10a6e2a964b28aa392da2232550c6d9099e15fc0f2832f00a601a454fc0a5093215f42988172953b077402a838707fd2a6e0ff835095331b64267853712da2a5c3fa80cd06a2136c27081ff0d5a102c36d86610bd6180c4444a978afe267c0b681cf01060acc1ce4a958cc21b6a43ec6b310f92a4e0ff829c933f15fc547899f094a15f2548c96d10d220944ee888a95032a04444499f8afe2a3c2be84a702e6267c1744a8f8a622a0c0b94a8d8d6e1ae44384581814a129c034858095170f342024a738a2229ca544c381081126361e682b911e20e74193832f13192a1e366888c950b130c26c4a8380d625e2540c6e314d217ac1a645e58bca1ac253fc6af09aa17c20f2c1d903ca15fa53eca6311cd29ee34686fa94f306740414a778a5e13fa53ac3d1079e020a539c7130b42174425d8a6e92b7256c31b862b1061256e414862d11590f7e198895a87bb0f741ef808294e303fc0984a6f92fa1c22536c051014928e629b834d040e086436f86e3069e19bc0608a3894d71ae443c4a698dbe299e35684d894cb130c27c49cb8cd6236a2c1c051010515fe2c1847f0afd013e02789ca94c71b1c36f4a6181ba140a52fc0dd0b0a140a15fc65d057d297611d85fc844b089415b82e48b0f13242c384f494b71b1c37e4a5980d2075c0bd4a578fd21c7c003479b8fce1e6a52ac0e70229294e13380570541294607081148e6b1f9c39a496386ea258a527c0d3069d29362bc84ea94971b34524c54d0dbd291e1bd8358948b031408c4a438f6611f2520c6610dd928fe28684e6947b158c29a4a3b8966116251cc6cb0d9223da51bc0cd023111ce02b8472946b176c2ee88f69467151426d4a29806228a2515ca2b14631ab426d4a2f81ca03844804a2d842a0d42505c411141528ae27086db081619843004a2984920a12513c0e7144b1b141b14a238876184a510c32f143f0c9c0414a1d836e16fa3a0c74100f5286e18c83ec943313ac2058456942f01b4175413b827623da50ac68113e1284e0de83ec9423130c26d4a0f818e27f243ec6b910f91eb63d6847c941b06d41f44a0b8baa17b2504c1c3022527b605889ec940f034c502c54713fd280e2f886af09b92806208895493ff104427049fd836e27ee01f811893f307640bd49f78c7617f2254c4a902f527d608d829893e7083c14347af8f861cae23e872b0f5d27c603682ec93df09441d9836093db065c0a849eb807e04524f4c42b0bfd279e37089e58d5617ba4f1c2b905d526fe31d89be93c3270c11d829f0bfa17fc25080270869277e22186390c3d2776361825506c1276e31d829a93b317bc35586dc93af18a412a828093ab0954317828293a7158c27549d1819a0d524e7c531029d27360f083310702101a1e2c07b078a1e463a287e10f21272e11d829e9393001c06c871f0fd21d2a116c241045a003a4e3c4270c7217fa4e2c42d0909270e11d84310bfd0af634c86750c361c1c32f85fd04c209941e68235057927060ff834c937f08a42fe49bd809a10a423940a181420c0c04147218e421ea423e49bb81fe25c24dcc5d50bdd26de1b1836101d6096c12c8900936b1fac39149b3889218f422249b18d8e1b724d7c08b01120faa4d6c64b0ca217b24d5c4c309ed26a622b808d08a5269e0eb8701839a020a37fc7010d4a1bfa4d2c6d3071d262e195898a93471afc1db836293430c9414c49858a3a26124cfc2b31319267638886e89337110c28449998f5611f24cbc63d1139265632b8394932716843844991876e228a4c7c341124526360a180829317089414c49898e361baa4c3c57909cd26160ed812a92cb0f244b249838b1a1bf24c0c325010525fe1a3800e92fb0f541eb808292f70a840fa82a292f30d1c1a2800e92ef08fc4bac67d0bf91e963f087a492e71c1c4734971888614124b7c6c70cd61b724b6c6cd0dbd25ae21385fe92d30f4c38349678d720d824a9c95301e125961e5808292c7098c4b0c3cf06d9257e1a0800e92bb0ca413182a092b70ca404149598452003a4abc51d11a5255626184dc92a71d543aec7eb0eb92546425832b113d253e33e86e8929b151c270477d8fd61df24a5c5d50c4a17c24a4c4270bf5251e0f288d2928b1c3c44c47818ec21f843c049438a3a079409849418a3604ba3bcc7e10ef1247e33a891e927f066c0a7493d876e1bf249dc07b08fa1d043f587aa927315b427349378dd21bac33c88fc926b15e43754933886213aa498c5af07c61bc438d492f8a8e24b60de85ba92570cf4494c33b001d249e2c685ba924b08bc121800e92470d0c00749218af21bb248fc67b0909247612a8610923715c42b084849233198436e49178aa61b7a48ac6c306c9244e03482ec8e931e9c398c07b0e621d22488c1d103c2020a487c54d0b752436106834c9217086c1a6490983aa079c0414907842a0d320fbc2ed05d207dc161490583860fa2481c5d502d308442f7413782d2058c02f8139026e2406003807b0e461fac3a048ff800e1c9e393872491fb158c47dc575090923e620b88f7800e11f439287e70f5923d636686dc91e70e6417448f183be1012477c227046e003a476c0ed07560d8a272c42709c923ae46d862511c1) (q (ReplayFast.packedGroup 6 0x17618d805d05ad2b2e26384da95931a0433c84848f0304f43c082ae958f1b4c37d839505f21954562c07b0fc61a52561c5850b992b0619e800e957f19540038783055d254e057895302792af618c83e695770edc35f89a315730d84559c25115652ade5138795073e2ad62c28708854f0ecc1534ab3849a28ba558c41309c12abe126820105051d263a48440955b1afc1b042a784a20a9c1b086a5071d2aae34c86189553233c319882e952f065c05881068fa71b1c52d83e907ce1b7c0c185270b2e023c39887d293331a6432f4981865a26023f5c32b07020ffa341c431005a1a0c176439987320fd417447e9894a128625084ea8093012405247d7864e0cbc3eb47e78bae1ac23f0c5d90d611f5e4b2808302860e723eac6e30dba15042aa86c90f591f4609981290a1e041a3e7c805042a205a3e3ca5711fe1dac3d6866904410af631d82bc8f2b1b1454b472f8f2a1cba3c4c7950f111da63ca87688ec71e543b1475b8f2a1d6a3a9c7950ea51cf63ca873c8e6f1e5439b447d8fa211f203dc7d100f5001e3e880068f3b1f443ce47c18fa21f3a394c7e10e511dbe3f0876e899b1f9c26647778fce1dda3abc7e70ead1d3e3f3874e8f471f9c3d147438fd61d0a3dec7eb13311c8e3f587228f631fac3e047998fd61e623a6c7eb0e991cee3f5873a8e7f1fa439f478b8fd21e2a3b9c7e90ee51d1e3f487c68bc31f5c2f047438faa1782266c7bd099911f63d8847c80f71d1c03d473f8e7e01ea396c74300f5001e39680068e531ca4003472f8e5e001a4dbc6c1136d23b636288ec920718a448149bd8a3626f24f1c67913c526e631289b892bb0dd44ae42bf860e0afa552c5d50c212a8e35286de95431c4c2d085cc8caf293c32b881a953f110c30c4a978986039c27b4473888611ca3a2c74500f52a4607889b5800e26d43aa4a598e26234a448c6b311cd195e32b889f02de22443d9c7b314e9195e52c865711be1fca32bca910cad1c8e3918006952305bc3ec4a8f80920a6252cc89f02de2a3c1bb83ff14b229d2547c16f0fb2195c43c4a8b84aa0a0a32bc1530cae2232540c83314e718cc46d4a398a8a1b6a38bc5af0e2d263636386da8fb32a0c0bd47b380d205ea38fc00704421c7c3f4876a8f5311f43d487e90fb219ca392c5850df9195e36686b9069e25b426986b1069e030406a834d03de001c39287e70ebe1cbc3ca87b30d9a14fc2a7898d08fa0ed432b8a2b827a0e4a50fc54512d9267e33f8677090926363668363071e0e441a7834d03da02bc0c280d50e4f04f400387270ebd1eae23e86950f561fac3ee498586620ca420181cf0105250e29787089237020c07d812c82df05bc29b88f3867e2a8a448c3ff06ee171e46f87fe8b03085446d41f78cb21c1a0b7ca3902de212a0d0c3cd11cd05be0d0816f03ee23cc32185810b8e237c3fc45c78a6e25b43fa80cd06a213840ff8411145622222c0c5810ff203342e3891b05722a0c54d82e48b03171c48d88910b021c4c4c648f383421fdc46fc0cd069d06860b788af113e07dc29b896d111a293c0d0881a83cb16542c9893a8343068419783270db2133c0f2808312ca2ab20d0c6d9099e079423686d9099e07942c081a1153d224648d82b915060ba20d0c1a112c9160629b86610db61ab436384d90822246c33b88de8aff29fc26c41f7947207dc42542b7912201ea112c5b9089a13d20fbc53712da223444f86d9099e15fc0fb8aa5065e0c9c04181cf156507de44f82b70db2133c2bf834b03ee2a5c0ee806907fe2a3c0b983870afa051c11284a513e208cc00742b7913e1b64267857f03ca267c54780690afa05cc24c81470b02011c252800f056e0ba20fbc1f712c9071e03d81c711231cfc3f48764834301a4479817282df28e444f8a1f0342212c321816f1552171e1978327010625940a1839d0572246a0b7c1df0a6e0d2c0b7838708120ffc38985c71545200e03f807d07c1171e0ef896500d214dc0b9839911e60b9433081ff0db60d4436380cd100505be29b84cf0db22a8c2b081df0b8e259448d82b9073a05bc4bc823305c9171e25d80550b0106860d0884a88db1c4c54541a18db2133c0f281a1151a29cc43e41a18c862aa42e3832b064e0cbc0d086d9099e0794559446181fa168c28041a18a3a1b6426781e5073e0fd41f78965010625f443c81a1033a17444a1846108da14dc4b68a9111220d8436386fb049223c6346861c8b8f171c321ca4f1035171e55486d9099e079454088f10b8e0ffc1c0851d12360ae41ce816f0286051c4bc82e5004a08b4016898508e211d408384430c852a7e29b88e712361b1c15c86db073a19840b782e88edb1fac3b645078886141a540c53712da1b642678a81153b25944464a818a3a079425d80530b0214bc2e883f30265287e51c889f1542212c36c84cf0afe2a9454e8a81039e287c5528a9d154a14dc4b686d9099e2a5c4464a81954a2a7429b896d0db2133c2bf8a81064e2aba54cc7210f2d2a065528a9d0a6e25b436c84cf06960ffc1c38a99133e18fc5404a9d8db2133c2bf834b03ba0cbc0348a9d153d2a9629b8aa503ef1b64267857f00fe0774197806902e614c42be8481094a23cc0fb4aa194722a844254aa7806204aa550c6d9099e227c0f28aa715422aac1938ab095672ab40414ab18a6e25b436c84cf0afe) (ReplayFast.packedGroup 6 0x1e1c19142df8d6621f440f884f05be05ea2f2c81b109605ec16f88790d7229fc47f87ad098a179426c4b319036212c0bd806b12551f26598889e8ce711f43ed87ad0f7a290c35983bb01c601dc01c8119022a023c5a28285050e1f2433982c9041e2cfc3974b69811e0462595c4c509b11f265a688ff098e1ac42ea8b2a81c71ef43e48a430ed20eec359893b03960ee44fd811302321bf401985970986255407187e096cf0ee4348c6910df52cc63668b230dba1b7c249853f16622c9c49d8b65863e06fc1f64b318cce198c46d884b047e0be2592cb310d521adc35c86b5071e13741d2873f164a1d243da803f096e116216fc06906de29d416f4b63835e039408b47af807e115a2abc7af0aad2d860198a430e421d6c3cb841d09ba255435484c716c203cc0c4818507212d8601c803316aa0ed41d9893a85bf0d6416f83fe96bf1ae443e871310e52d76086828295431ae4546887d10e62a844364b338bb22cca5adc6390bf92d6606f88329227244c53a49f396ae23fc01989f296af0804126828096ab0d84559836296a709441b04b5187a60dbc2014b4f837e1cb224bc20105520b44167849700c52d360198217050d2d2e35686d50dae1f0c5214b4980d600ba5a3c8ff168b0a1c0f5828481bf037c47243bb8d660eea5a1c1b702252d061da8362967f02bc1c940df917a037c3754b3d86360a1a59dc03903660462550c51115412ce635b89aa966f1ae442840df81be223259ac3bf077a1d02599c2050bdd2cc601c81bf0231037e06f87fe963b06f41f445598f8615621c4c281002e0a1206fcb1301be031c1c48a09158e0be45988b1d113d2cc640d884b02f60b8c3764b1d874e2af21c4c0cb0176031c1c486b3163a01dc01c81c1022e2ccc59886330c6e18b419b88af11b6238443c83b706c2039c12489df11912cce03b86d3012616f42df858909a6150c19b881b10f205d41db89dd026a1bec4ca87aa96631b4c143828503d60cdc43c881b0e460edc12a81750fba1bec09a86950caa0e5258ec0cb16612c6e01f8282928b1774309438987122c822c5c58b0b750e2606383e303860e24319894500720c7c14381ff05f10e261f183ed06320e2417c4945818e02ec06581c307c60fb418c86ed05f219840ff89450d4e1aac1c48a7f0bea23fc26b841708221ee425a85be87130e2437649458dda0be433085ef0713212c11f82e302f6205a17cc359066e0e2206fcb1305f2037c5688a0881bf037c50448d78e221c5446b48a3928a228a504c8e70fcf1c3c469427d8916122427040df81be1a9c35484dd0f861f9c59081af141209f258cc6ed1573212c33e88da84fb0e940d783eb13f6046458c827b04fa16f437684b50cc21ee42f7879b08391f9e06f86a90f861adc57f87e71641282601981188fcf070c4fd8a090e7e1d143da87cd096a16642de40df95fe1f9c0d789fb022604640c4818b01be061401985bd0b76150c25a87b90f6e23fc3de86d5055a0e524cac9950d611f8652187210e5e1e5c3f0841c8fcf2c840e187e714130c5c1d183ea8fcf070c08c803313f6282457f873f0e821d143cb875915721f0c3f386d50f792ae626184c701e60e8455c47e795fe13743e187bd0fce107258bc41d12a924c624884e08e5700cc011828685f31acc36983bb05f20e9c37e86fb1636283458b89310f7e1a4c348872b0b2e1f243ae87bd0f86131c58e47c389b6123c26e472b8986255426d848f0ab31cac3e185588f7f2c5c39f87450f7e1f342cb84c312aa136c247855885f30be45688b3296571dd43e48b2b04bd0be617c8b33913e2b1e38a88d285f31acc1dd86d3158e27ec089811900662aec59983b90df62b9417c8691072a2bfc05780f30eaa1d743de813d0a86253424485be96671b4c39687a30e8a1d6457f8b3301e6130c2c684f50d621be4304843e96671d0400284c7161e137435884170bae1ef2563c6b30da62b1c596c3b90df60be41c74ac78d660eec36987450eb21d043ae81b715fe2cb426184c7027a2b1c079811500662cc2563c3b713ba2b1a598cabb165f0cdc43c4b2d95fe136c35885430b661ef432886f896571b4c1db8a270dfa2c5c2cb46a18c721a82594c31105012c9e0d683a507d12c9639f87450f2e1d6420e8001006603cc08a4b23862e0e8c1f34b21913e2c7e38888e6963b04f456343bb8da62c341dd811296370c7c0df83ea963306b40c58112962f131429384da962b1bc42d7871a9627237c4314b118986131c4da80f287771b4c0c583ba961f1cfc3a087970e46131c26d84dd091e1072586c18103061bf2585c2b703952c263698591077529fe10285d914fe1ac2583c4dd08321c8a582c67d10952c0e346861a96030e7c1ff4aff898a14e426d43bb87761bf257ec4230c7217ea57dc6750dd92be61d38a0c95ef2a6420d4af58812100c1e88a2095e710e4346861895e319f43764aef875e0ec43964aed896a1c843da4aeb8da60e9c4c14ae98cb21a7a573c0c70a8e136a572c6d313052b8e20585f08d43110c4ef861906161a84136865903ea17f2570c0c101aa23da181c3030d3d2b7e20885f095bb14e42a18a4295b712cc2578ad293071af44c14ad98e5a1e8c21f4ad78d86095431485d50c252b5631a841114052b4e2c4859112752b4601c8acf83820462566c2a90bba07ca16bc0330505))) (q (ReplayFast.packedGroup 6 0x146c2764b8d971a003a30bc617088d302e3638a4892b308ec4ac446588ca1112604c43b0d7a163430786ab0df1301e35983ad0df9301633e899c980708344114c0181a628425e5cbcb06c92ffe51886da97fb085405c835097f71b2433186dc8a7b14f42c485ba964f175c5934bf987022fde198832914ea020c5fac0fb06d92fce07b894097e303fc28785049773082c10f80bd0f8d15062a08bb897df14f42c485b88837295c3cb841a97db0de407d813097d70bcc2df85bb012606343964be98096003a5f3c20b043e1c8c5f2c0bd069d2f8e10588fe97c3034c5004bdf842a17d25eec1cf03ba020a253c17502e6129c03849df93be0c2c54f4a8983b22a225edc3d3080610040ca80a097b3006420f4bd7811a02242de4bd596fe13d25e9c1450a692f4636486670db92f3e21d84fa979b09441268900979709dc08a4103833e040a5e4cba90dbd2f1e331820511ed2f1608a8bc38176032c3914b7996f2045a5e0c0b711fd2efe1d68aac97672ecc1f34bbd83b204b25ddc53b17731b2c36f4bb78dbe1b742498bb58a761eb25d9c36104ea0d325d8c1a507fd2ebe1f383ed167e0ea40e2893a975b0c7c5d5c1c507d92ea629b84e6974f02e41a74195832a1c225ccc1dd039e29d45cc4ba5875e2e8e1d8893a9743102c2754b9f846601ac17682e50cb60b0a5cec1b7121d03be05480ee973708f40074b99944210025cbc5ff0bfa19ec21a4b81970217ea5c8c6cf17212e5626184f497270a14018813097231b4449d4b8f80621162280c0dd0a012e362748027025d2e2e2b184e6971310a42744b87818a27f25c2c43909f52e0e3548b5495c314e42a18ae0970300b421a4b738e5e1e7a5b5c5630dd52d9e2c685b896c30774198840896b303345164b4589d20cf419d8b4496a3121421889d2968f08e45234b458862003a59fc3ab166306c41f44b2586ca0d8439481890eb203c2579c7230f4210f2560c21f06a12a86369888e94ff0eb41b14a0384262daa4aac43d0fc31e8c3d647c98226297c2dd479d83d618423c5c033018604623bec0c5069d072e33281ca8ed3132426588f68ecf0954142476386b208f41158ac08e7b1af42c686f88e571af427a8af30df119ce335816886170c2c13645e5871e0e44327813d0ec6290a24bc53f0dbd0f0e32886b087670ed41d9872c800b223400288bd16261ffa1ddc55314c508be2a286de800b2d6400286330c6e18b446d88af11c223d43308b5b048608bc56042ad898e13720e5c5d702d1001644687ff117a0014589417d88061024197897c800b00143ff40f382fe062c2dd40e3874a05f41f440778efa1f7434a4005917a2d6436687c9164a23d400280770dbe032c05d824b07c61b342a2853f0a9e2cc433387ad01c600e418d8b4681c71da424b40778d9a1b7c002824b11ea0f8c36685450a7e153c03b86670f5a2d8439e808f00722d1414381150592083c59f88fe80ef2e34071834b0f52192c326864f0556072c03b80850072045408c8091011e0f0c43e80f283970f8c15680330232072c3b3875d14550ab61f1872b055a1d043ae8b808557131c3584005849623d4366866b0cc619a400280bb01960aac2f242df85fa0bd414042ab8cd619a433186cd0a8a14fc26b80cb01761ef43d687a105be29fc47f424b8d9a245a002c8f50cd2198c00284db098a1aa415587ad049624ec071c3bb1711001647a86690cc61b342a2853f16e20f8c33987ad170600140718b8511fe00e45284005800a08145018ad509a22a843f0477984460a0a16fc6b70d6a0b7c2208b510f5e2a8239ec7bd16c21d9c39e81ca8ee70bd43d540e396e21dcc1f180e317122e145c5893a8ee71a9c35486b30d722dcc5c3472b96ce2e2c5c240f3850a0a1c5a280f308b6134439582230ed61dcc12f85db0d6103ce3c580010e5613744aa86af01e61d643d28779087a097c347860e8f17088c588877109ba1e7420e43c3971a0a141248287168a0f8c1a583c30e56255422d8b8504aa239c3c58995915e23244ef88e08f17233c462897d13250f0e111876b0f16295c26380e1015e0f0c4ca4b8d8d662e0c5354b8b87662d525c4cb85168303945a04b8797062a843584b8590f22e0e5a888e696ff1abc30942ad8e8201ec3ae87230f2604f42ef82ad0d620e5435986b907852c965ac86cd164a1b7a155c03909c204642f5808f050d092e15580bb019623fc10285d904950aae26d84e116e21abc26385eb11fe092e12582ab03e51da63d687690176032c47f82a90726061c1c7476996c21cf60c0817d82fa0e4224bca430ed21cf43d6873103960c4c5b080bb0196125c47f4b618232044c4fd8b60964b2d645bf8b25113d2c9e3d685d911fd2c965b28b23164e153c29f85450aa61b3449d87450c9a193c3318761164a02ec5154b25964a1d143b086b11703131c5154b7f91ea2d625bec4390a112dee2a28a6296f30d741424b77862e0ebc1f347c98f9222325bac06b02f52dce20889eb13f613740bf8b108f931f243ff491392260ffa5b8c419042e280a5b7c10101051f263e48b1311792db61a68b6b8e822d7e10187228f932d6445e86cd0f9223d436f85530a8a124c29f8b5f16620f8c40d88d314861c4c47386730176032c0ba872f026a0aa41c94b5f8d9a192c4698713066e239c43c8b5f10fb0edc37d484f80f6) (q (ReplayFast.packedGroup 6 0x2334678810097b7237c4604a458e222f6a47dc54511c9040646f88bd0202291227ec6750c010da635a86b7118d040635c8cdb199a224427e887906d21a9413383d306ea0db408083df069a1b7c0ff8537053213ac013898e89fb1ae443c83691122333466d88e506ea099c1e9836d0e2233ac38485a709fa23ec2734ccd913e1ad447086b910f233d4469836904e61a940e18cf3069e0fb406480b9069a1b7436f82cd0a76333446d4cf58d6a336c47086b910f233cc67a834f018a239467c8cfb8af2206a67cccf70d4e13ac20588db148217b267bc8db0c6222ba67ac36904ce110c31e861e99e70da44c9c63b1386263a4b4c5670dd50da641986b906d222444b483d310f125a61b4896911221c4c4c98cda99e315ac28584e692d3237c4b44cef95ce206a4b4c8bd12d231fa676c4b50b7125a64b486b90d4a21e41a18341001e10c467086de99cb14dc4b64969912225a467288e499d303144fe88ae99cb0da4671834b0b022b8c40d496991220da467288e50d721adc35a836912d233a467749698e2233b446888c310e60f4c4b487090d32169c2424cef915e2e1c40d4ced8aea19ec3734ceb8d3225a2674c6b70d6a339e47086391292232448f8563198933964728ce38e2224d2670c53709d5332e3878cdc86d3237c1b48ccb0d6e232445e850b1791332e1b488911996239445e8cdd8ad61baa665c70f11c90da61b48b6d91be22f2555c5e316310da6419836918fd2a8e21484ec86d31ae41b486a515462264439833f110e0d3c06480b901c62d945918b6c9547227c0e18aab0d72337429b8aa3199533760e186b919ba1adc35a8637007e0fb418f831709d60fa408b840b0312337e3a4845699bb21b41a083431266003a665c5e310f60d041a18a1b001e2134218824119821802555c6b70d6a109c55588c70a1a13a2555c5e30c72252455583ed06323302555c6a50c7224644a4436986d220ca522c6b511c10da64698369148a227c1a586a714e622bc60780c511b6160440d8ccb0be1291635c8aab113222a4439803f06820d0c0078431148a293440a4aab913e1ae44578879181e0d041a180c5001e206c2188a4c903318dc45743699066336c28686b506d21f3c46c84e7145a15e406288188f9f143461e43698d72224466d850d088625c427f80dd0b4e2aac53983690f9e233c10a84e70af22054571c0c506a10da643584e70aea121434c83690c411f3e0e186a7022603144c384e9102e1f3c5714aab8886331431c85751556121266dc6b711912f6e5ed896899b322dc2b9881099af062408b4cd5846a17fa669c249073e0db2668c40b08b52f263528bc88207040c27f4ccf8b7e149c2cc49db82e605ec298815092b325644ed4ccd97f6082c3e34ccb88162932664c3110545331e05c872e998b14342724a45836a2912661c43908ad330655c88e4997f1c6c3774cbd8b76122c2de4c1f917e307c40e4cbb874e0fa265cc3a107cd32de39787a6996b07643f54cb3817203243974cb18656195a657c43b09e924060f58900995b01ac0bc4cab805613aa654cbcd06c9329e0ec83fe994b14dc53141fb83f609b2651c0dd09f532861068354993f094c1424c9d87422c7264dc0430e6a1cb25d5c31d175532660e28730992f09541af4c9584663172649c231148d2e0e3918b35170532462788612991f143c27f4c8d882217d2645c215050532260548364990f0c7449d4c8581c20d92641c5670909320618686a296c32d844b2898498ff0d2c63ec581069931ee4e887fe98f3130c07384f898ef1a9c1b04c7581821c8a639c48f0f55106e0548bcc881f103c20d45819066160443144ab8aee12aa638c6c7130531be31488e098db236c31a88ae98d71ba425286ea98d300f451d409782ea05e404b8070955b0edc5564c67819a136a632c0cb16e11dd605d8aca84bf1c8c3ba825e98c70f241ce4c618ae61baa4aac9550c1d0b261c9834d05921b7262fc54509c1317603582ec98b71bf417f86f898b3070462bc039022d315603d87e298a70acc1724c5183ba019c0bd4a798812100c180809d14f1313e2a486e2989b1b1c5fd89b10dbe19a429d893a9897084c10188fe856f0adc0e44c4981ce11025cdc22b1735311e361825506c9311635f8a7e960709245814c43829605e2620c14b0a69308e1c0805102512e7e0638c408d0710bc341468b807628ea342c68509021a2a341c02b0d052e5e35e8c22951f002c5cb49e180162e7a06fc27301bd013e02789e0937714544dd49df8c72277a24bc6cb092d0af638882bc94170cb454746278c4e282a46bcac91095228e46b88a287470f9c1f683a3038a1cb2620c55309b530fe29b84d8987b109c2744c3b81ce2d0a61cc107026130de1338c2e80ab0cc402a4c358cfa0bb2547c233151d25562c6858912a9013e31f804e986718fc2fd4c3188621802617c63b0c3d30b633a86e8930b26142004c2b84c2186a614c4b3038a16fa613c4b30b79288e31385d514453096259845a881f103c20a88f6984716344c186ad09e9308636386f8983f15dc2b28484983b13a4273849f086d2dfe5bf84f898370cf44774c19876e2b9260bc5370dd530563da84b498271afc59a87410b221bf20cac08312fa0654203405580aa0a8a608c1c507ca0e3c0f682ef1201303e0e189fa88c7186c2318620981b) (ReplayFast.packedGroup 6 0x2e3443d4d8d8b1a208c41583ad172d34be0848724972f0d84681860d0dfd1c962c68983172e1ab44ee84f71a5e21ba090cb2307060484392889d118e21dc28a84470672142444585850da6301a392cb230e4a362c4498515112d362e6c5851510e236244164d8b90da20a46c4c3ad13b91c9659183830242112c28f84470e4a360a6c3c86f1a772dec43d472596460e0c392882310560eb45bd88351312142429b85851a751c9619c87251b0b0eb41d388689b0721ac4138255155a360619c887e9aff10444a5472593ba0ce4284872510d135f660e802d09d135ee00f81eb13912b865e88ae10dbd35d610d8354964735d44734a039646280a6bcc42b169309045a44d75866e35d44694d539aa622d26bacd75113d35de45c885f149e205a6bac8631976347a6b9c40b0be9328e315843b1945334e38d8cd29ae332ec4424cd38dd61ba42b3891e9947328c66947258da61c926b7ca29026135b668280829ad72f5c14248e391c622ea6b4cabd1091359e5c68d11898608945424d0f9a1e344269fccbb111d346e36389b11842343468d864b1a7e13da69bc1431a6d344e5f28d129acb175431486729ab7024c2de4d2d96f6219258bcb7b1141222618f872c81df340c2c68b39098634bc1d883af1a5622242a1853901de2f5c6968d5b127503be29c85430c5a10ec2c68287050a0854109860d0df21b3c56e87ad0eb61e6c0778b169a1716f404983ea95df06941f6488987620c7c6858aee8f6f22243db834e9ac71ef43ee86969ac3132c05484f89abf098c14c470187d20f9c0478315056d075e0eb870099a713d435686af0dfa334c3094d5d8096075c38081289ab71a3c39e4d598a1e216a65dc34f069a1ede00f83a70da60e4465d87b707cd355e19f88829aab10ec22b41d780a2075a6a9cb7b1195354621e861483af075c0944d4f8b1a23226a6c6d31119352e3478ada9a9316cc1f44d47895e16e2471cb7b11c5351604881c69a870f9c1f4831f056d35062a28d2a9a7f2edc685c7571a1534f65eb82869a7730a42dd85b90dfa1bfc0d884af0d262e4269cc73d0c121ac269bc1cd02e526ee4dd84849a2f2f946898b771a2d34d618c8abd041a286c5bb83b1050e022415b4d2f898616344c186ff0d9e1b443498d2f1a6134ce42d8813149e22d2698c3eb197a2bb418b843b0f5534be0d881c51a5b2e443a287c30eb203ba576c3eb197a16f418f8aec9a570ec42c68a11167216ec07781c50eae2bba694c49f0dd9349e2b38174935319e44d44d2587d206f461f88109a4708f44214d218a8e300268fc33f111934760dd8c269a37132c1a7834d0426080c4e44d198f8a1f942ad847b0d29345e68a83ed07d20c7c5774d15835206e43964d1398960d32562c6cf158934462dd8cbd0a721ef2687c6cf07861cf2686c3b11661342e077834e9a0716345ca4d018b1a260c5cb8a850b721b3c368843f09121f8266dc64b0f5530fe5bd881c97b70c645094a058a8e28142bf80bf01a2081447f4bc98e5a2bbc18b83ea971b14dc4c44ae18a76152449d4ad58e3624d2535c411042a17c42bf8ad50bae1764570457f882215fc4ff4a0b8e36253a4ddc67513531c6c374474b94ae1d2a49cc91f11b5224662d87ab0df11a960bd802f0af610ca117c20b0e45040635a88e10d7221e4080889119b6168449c80ff0a26140a080c6b910f2336c4488101045e099c35283d306ea0db407f87fe8d4f115c4d480408d4b24e466d8a6b045e0de41a183411376013c5af8cf7113e0de444883db073e1a9c45e86a511191a9e1338891116e22a400788cf08220f743538a0b043621125afc0ff0a1e2e32027c267009e263a117c22f106529ae49c8cdb01fe08bc68088328d4b1a941a780d501820f9c1f48bc906991ede0558bc8845f1ae443c8939045e22441e9837719b603fc1b68961049226ec40c812900620a1418883fe8d5303fc287812c8c6b2884425422f820229ac66d822f0a261ffa117c89f0c6a336c53586b70d6a1a9449c850f0a2a22f411788d5115218dc1a78b5f0dba1b7c3d087b70926135c2208453135212da117ca6b0c6a24e466d850f045e22f231accdb14d61ae4354893917b6143c28a863497b71aa466d8a6b1272143c1a7834d042a233c45c80c116be312c5ed833f11111aa62f186d919b629ac35489390a1e0d3448681ff1982180420588bd187e212a31ac87510de18d44364a6b9272340c535889119b61684684c0ff0a05340e6818d0784e631fa681cd0311a6341c117c22f11c9341e36c85e30d520d3448681ff19821804425840b187f30fc5784d05808e075c0954d03917a1ae443c8cff131d25861bb891104d62582680c37904ce0db267fc43109d133f63a4845897f3099c5fc4cf984ce2fe41504cf58b4e1c32679c49f0af933c62188ceb8482180231ac2150c6933360138c1c9997012c5a44975846a25d2608c50f130d160e096813301fa160a4ccc2b9133108be352822e919b1a6c4664bdb8d4a2c8c0718741063e0e8a5afc34f069a007c0608b5e8d4f1a9c2f84bc9836230424d9c053010524e608087fe809f18ec02747738c961dca31ac6a70c6923c6124843911e118d631a8ade820304045b648cd8c4226cc30d4101919a040466d850b179204041a7850b018a24e440e48cd919a2db46658100919b1acc5ed86b30d6e)))) (q (q (ReplayFast.packedGroup 6 0x204a1d7c3af113220bc5918873075a03bc40a88b71a2e217455e884507762354443844b0a2a230c4ee88d1115216544bb88cf155222641d68a6b15da2dc438d4aed875a29ac06880bf179a0e0a535c31f03720faa4bbc63912ed22a61d689dd098613d41b0843f131209343d085371b06034450848878a3e22645918873116e13bc45486371b120eb455e88451a2e217450588cf08220ce444386d3155a27bc0718cb9063e09e466f43af875e227a502c0d306a2136c2638c4a93ff1bf44ee86ff0b721b3c3688361095e34ba1d7c0ef16460ebc43ac805037a208c1d683e890db302c43d4751836232621d7c0ef16460ebc69283ad1b0d0ebe07783af075a2c8c084875109de163428f844b11b220440de83ad180e1b3c3688aec8ea303bc3a888c890c3299c37d47518ea20ebc40bc3ad16391d4628a8861075e04244368807101e18dc408834b1416205c5c6875090db0eb455e4861875e20e643186a5875a2eca1d7cb2310de202c0de8547125e16442c688710a2a21b431b8c291792281443a8a1b1646282c41c40ef964604240a980ef0a1e1a94439882f1132230c1d683af11aa296c5d9859510ba0ce444389ef1a851a9644f80ef0a1e2c8c1d786a51077208c41688350b1a2182352c1530d4a20ec41e88778a1e232241dc50f10e22bac19c88688d4b143c26786a5107620f61d6858d180e1ab436786d113ba2efc47684f50dfe094456281c51a6120ee1d6850f1766216a352c10910e2214443d858d1a350ebe56a80ee824300ac21b40ef81de22645918873105e0eb40908abd108a2ecc3b1885c84eb252c35240ef90662c8c077886b04ea0edc43f83af067221521d7cb2310d60ef41df889502a604241d78515112e1634392c3b10ca314dc2a2898911410ec62dd8d450b710ebe44a8b17112a224c31b8a6b19a6226a13ac0ef112a2c8c43581210ca209d44498515112e2b946c042758c6e0d6419e833b13ba003c121823d113621dc41e40ef964609d41d68d8501de0ce442840ef96460eb443783af07620424392844b0a2a21c42c684c301de20ea392c3ad10de2dec43d886d0c6e29ac669887484eb0484591865104ea1c92430c6c7180d09d613a85150896042446c833d06b20cec0078abd1a4509d613a8725867a0d6419d800f157a08f4420427586b20ce44958243047a2af413a465196460424392886b10aa22544ee88610896145444b8d03087e1e8c3ef865090c30d84128824913ba22741b1889502a6147c44984ef0c6e218445086c70a8a28e452d86fb01e6192c3468adb0c4216fc21c8c69038d218644a88930c6e29ac44d8361049a0d8c4308a0b1079218610683510182035439189890eaa27fa392cb230e4a1814430844b0a2a349c43788b50b1a301c36786d106c223b45768251038a2b12693c5151a4d32de65b843e9a4f112c3028b2308c6216c5d9887090c32c8c430886f176621624ffc53701e603c2471c543117714e459348ad96f62392430cb23115a21823a8c4110afe27fc26c8205042e131c394875101ad22b65d9886290c321444368b7b157a18dc535887b1072282c43a472596460424430844b0a2a22b446c8725117523663928462915b362c4634861964621e443089dd117521864ad8b2310f2147c27788611a4e2774471486193ba21844568a6b11b1349e08489dd115a35a41b1836115e2094412685371a1f30a407987410e5a360c3ab800101e1048609088d287070eb41b0430b892617d2155c14b1a4d049e30f861903ea0c2a090cb2307060484302812710d6209c44a82ab0a3e225c2258d03087e1e8c3ef8651076e3602680c08f1ab519462c689830dfe1b3c1b082510d290aae44a8b2310d61454449863706720cf419d887f001e1b4c1db8aad13de2c2400886fb049209343468621087231a43988bcd18260aac6c1865115b921de2088211039615fc2f885430a721aac63b8d2f0df5049e09388328d4b10442fa857f0be2124c29c86ab0bae176463b87ad0df60bf43bb825c824f04843028b23024e13bc2c6851f08961a941d683b1075e21bc261883b9a0610fc56c87a1038a343a352c12709de147c35281208e370d841b180eb1799106e20d84da8d4b181422588bd08c7340c4c1843f0d9e1b4468087a10a861ef2093cb230706049c19c8d84824f0484591838306ae0cec19e8127024a2c8c38d8463116a003c28a8abd0d4a2102231c339107621c428f888506c21b4c12486fb0d1a118a41dc3570672049c0928515157a09d449586a58a6209de03586a484eb31b4695883f107220ec1b08d410da609dc13a8c0710ee116a38dc357024e049419d833d0e36003c55e8841141614c238dcb7b07ce0c6438d884b129e23926c9cabd107d2b166038ac50dfd364620c85f099e718cc1f58281050e06c40e282510e5a1cd4021801516e114c6035817b02e600bc2988cf29b071c8c26383630152136a6a0cc6d108e20fc69588310be21aac6034d2b908e104441f441b8b760d841b181b1038a106a43bc5b507d520c62c88589082217c42bf86ab0bae150c2d986fb0f7a0fac16f831f0e810486591812109de163428f844b1a5620c444e88bb10ee0eb46038d010d9e1b442a186ff06c234be12887aa9a572c8c1c18d2b1b051bd635886f50c2134ae59181211b1a2c8c0848d2f075a21bc6958d411b1f) (q (ReplayFast.packedGroup 6 0x3c403c807501e6304c3678adc88670d4406a80c11416226c31884110afe238c2f8422181de088428f844b075e0eb426b8109177e0924219872506a219943284725977e09241d6844b01aa1946234880b08c623b40e289b688d3015c1a58d331ae20d141a3800f046601ac01789e308d2109414f8485024a0aaa219c41b0b1a1dca0ebc12503ae10cc1928a148443145427783af09ae03bc0848a4f188a2efc06e824908360d34332822119761942110c1ff177e3114162834b04e6042411080a70182131c26e840b082235dc3db83451996003a332c011043e25e43db422183d617cc00386310ee20882328c80f11020d141a3800f009608cc13b81251342075a2f9c3ad0be601e403a8591036203cc60383eb0d9e0c843c48adc8be703c43aa87590eae1c8c3d2825704b2110439689af1475106e5df8c45058a09cc2f1867d083607ac1a78b3f01aa030407882210ede1d6220dcbbf188a0eb4139835101aa030465f853701e603c43aa875918ea095c3a281c507d6106c2df44d7875e042426b889510820eb41a78c45163a0d3405482070432272226bc3af01de042442588d10ca2147c44b844b0b1a348468189ab01da03ac392889b04360d4406a875f077a0ec42a1853909ae2c9c4a585f3087e19943f0475f8b1a0d8437f875f0c1a265a392c58d135603b46908d030c7e1d7c1de87248ebf16341b086ff0ebe183444e46518a2a224c328889b043618c42088351191a17c42bf80d5018219b445d465191e20ef41df80ef04e62354527834f069a0d9440680d5018207fc1038651000e23fc4c4877b0e5a159c2bd825d0966121431585bf09fa022466848f191aa0d8a46cc41104e923562778109069e0d3406a80c1040e1ca43ac80f10ca203ca468c3ad114d233e1d683e9069e06c406a80c1188a0d3407882071369231e31d88e0918b0eb45df83e7069a09241888a92900f293c669880684eb18c413a48c386fe08c61188358916b047409281d711530c9462948a79a1a0f9c18a831d0e820d3c06a8c751133081c1a640ef81de234a439c62f08762f52435ca5f0df903be077889e901716341d68c070d5a1b3c368836111da13d437f85bd05fa1834258c6950f561f94258873084f300b400740ef901609e407784e70a6e298c472480b964609e443580ef10160eb458e88729017261c428880b0672361458e4887963a206a435cb2304f203bc4358887104620d4445c6c7075a298c6a48c06910f1a9443d8875994a139a435c279164603bc4c38875164609e407789870d4a21aa439c987103521ae68b880a90bb130c26380f09077030456548398d622efc12d8b908ebf0d8468188f10dfd140657885670af601ac12089e30909058612a862d0c2a245421c8500810f151c0698a0509b61d7c39684c7037604fc2df808702c109e613c889e90630954552481589ae2c9c2f8480584aa2ab2350c5910836117617883608837024c1c1c07b0f0e0c8213cc279102e0eba13cc81b075e0eb4591838304f220ac416858d1b1a20ec6b3846284f30e0c1d783ad1646042413c841b116a31c445f441b9a9e0eb452d89dd11962d4c41c42798706201413c88b515d60ce44414279870620141d78b23075a042413c841b0b1a362446288c70c66205419c833d06760d8444286a1001e09243698abd114e013437d88430d1a01ac310861b08ba00ba40ac6330b1a16441d681ff106233cc18f831706320d8c3a288430eb20cec11e80f1014e003a20dc3ad0dfa277437f86ab0d5a1b3c368836104a220e446286330a0e205420d48398dfe1bf436886cf11b220546884279875a04243b9858d1b12231c13c8abd114e25dc4214383870620ca379c6cf0de625523b9c3ad0dfa1bfc35686cf0da20d844c482fd0a6e16e42dd84d909121d445214507842e36421c1c8bd100a0ebc1d680ef07060ce4283858514c20d8a2d8c2850712010a13cc5911b120eb431b82788a0f0eb452d8aa1180d0e0e1d78d89100a0eb407783830b620ce441c858510ba1dcc283485d9b12222c53089a290730eb460386d306c6222c06e89708ee703741b145b18ee60ce444085b114be268a3b9cc6d021213bc6c483390b621a862c883ad04f309e41b045b19a9a301a1c1cb231b120eb41c186a1157a21243b9892a870713bc1d681091416364c6c483ad0c6e20e42c8838304f3094412688450b6616c41f5831f04f233f2422cd0f06c520e61d68b8d13fd20be17e8360902b150c3d54805906620e41d74773809a35e21d7cb2310f103be59180ef075e143c4028873105e226440a88c3075a2774535885d0b26211446a86c713621bec53183e709261dca422c899075a2af442289a911fa262242ec873075a277451286ff01da0d84413c2fd158920161d7850f0a3603bc591880510d6209c40688971126163468e885d077e0ef44438c0b1141221e44b886b110e226c45489890e621f942c685370ac615d42dc8485095e19245c886950e7922a612a8a22910f26242b18575137521762c68d1d144a260c37f89ff01da0d8417e883d8a962e42402c3af0a36143c0778b23100a20f4411882d105216341d681bd180e0d8447683eb1a3a32f41788b90907b2c8c1d7850f01de201441e81bd119216341d68c070d5a1b3c36884f51a621bfa41ec1bd10e216342dd890f1b1d20164058805107a) (ReplayFast.packedGroup 6 0xfa41a78807069909a61348273108a1b1c37d80750b5e11841f382f50fa51186531853f0a9e1b1c52d86fb07ce0fa42ca82f50be6023c1c1426984d22392135c6cf0da21ab42ac4269906e237c13488371066345c36380750b5e1ff2134c837074e223446f86f107c61c6441b88330d4a21e468b881b0d8e01d42d787ff03b621243118a810c5a206431b88e10a3a09a42618a630a6e2b0c39542698a3a23844648995068e110c07f826904d6003c2308d6c9093206c69a8a63109614dc3ec4837906e2392423c537150920de41b86c71066218c5318b771362153c29f86a119b61bea3fec7fd0df921161d383ad1087223441cc33f10f120de41388331b1221e2413c33710c51dbe0d6876e856f060c15b4817835a2d3a405c03f05090cd61598334900f05fc0e647fd96ee0fa40c18d428fc32e6c42547c380a204ca3dbcc3711c11e26049808b08b11dce2618cae8edf06fc3a04761955a2c0c37d475f83d62ab239bc02b086901d637883e3099e01d2394c27d09691c9601f8637050d1bce33186da8c4b15ec31245598ab228c203ac07511a5118e19b8d8480eb118c03a86a1874e1a0619c888c88ab115422d862b0881118e482846280eb01d443146658e622b4c3dd8cec8ca30bec30846258cf61bb203ac075113d011627085bf0232023413e8451096a011439b87ba8be72f44643457f97ae045a298c215041a1ea2262c4c5098e04f2280c67905720b9a26ec57b09af1a04376448d868a14044bf407580ea123445b88bf111632ec6ab8d86891b01d4077848d11be1ff2246c8df16f62002234c017019a085401c803f04062c3a03ac8d3171a03bc65d80750ff6220c48283ad067e21ba03ac0ef19760d3c06687f5067e01d43f9446381de1ffa20dc6d10b121bf2185c48f06150ebe1018b10859715045dc42ad967e2f446438bae84ef012c2188b48839b007c1b180a9039908de007824306b108c601e8bcc81df03bc4734221840e1c8c5d58740839b0f9c1f481cd06c108761f68d1311110736178808f120103be46980ef113d01be33c82b913c60b9c196806e81df03bc2198b23039a0874432888b10a107360e68b2310f22b5411042278fd2121210ec3af039a133c08483ad069e2efc6228b1d069a02a46bd41d78e822f9c1a641638b7e024c1a687450e7e1d8439c813f02c60594067848d059601920e6cb2303ae07344378895111622fa0e6c1d701de2c8c44f82771b0e073410e8d52839b361c1138231075a349420d8c4512f20374025806b046634140e68530844f0ab42348d2d08c6015c1ac812f044e08dc07c800e84ef09dc4368817113d09de13b8b16855701ac119857e84ef34ec13b82ab0a2a11a2118c463046234b2234cd2d08c60d64696823903fe09cc1d68b7b1162236446e446386fe34b213bcc3f055a106c4bc804b00d608cc45a82768557147c22582ab1aa509de61f82ad083609dc4bc441b96f634fa156c3ad16f6229c4264277846614c20ebc1d71179095e0a58567195907360d281cd07d6020c1888c5283af227c0eb843301dd08861d6888680eb08741a780d500e9075e0eb8862843b0eb412b836083af0ebc1d681d701de04246228bbf01ba087445382571ae2210c6998345068e106c110800f00ea012c119806b0a6e04ac4f18179034a052c1f584850622285212bc3ad0b1a202c15588ed1a061bfc0e2843b104d087627783af01de042410e841b04422e3403ac3ad177e311441d80f301e201d43ac82570e8a09660e283eb012616fa110c0d50cca0d4210ec4ef075e311406e83ad177e075c07782730212087422580570442233c4238971109218942ea825904ea01d406084c701d21f0c41c86b1038a1bcc685427581aa2b02110c63f118908761d68bbf188a087446788471a5620fc31882ad04ea087c2f9421d875a229c40341d781de08840eb843310b1075e44f821d075e088407781d70a3e112c15588c310b5075e10e80ef11860ebc1d6821d058a0884077827303ae20240de8547125e0fac35085be83af1454110885709de0ebc1d6821d01de09cc0848a0b10be104413a81ff08c6214c4bc804b04ee04740eb44638c6210441d686d3155a2c2460386fb03d60bf44d6884515b62b7422d89af0e6108761d7822101de087428f844b055610cc42d42ab875a16345cb8462843b0ebc110851501de0aac27783ad04e6042453f821d08670dfc212cc1b06b1087641b885710be104413a8209043a01d426380a909b90aae1d680ef0556109411c837f06b1109658e8808855713bc084815314fe2e341d680f3084a0aac1b04425838a30a41f5831d107d0aae15584db0d5a217437d875905fa1d12155c0a901e21d543ac874d0e8a035c17e802110c108861d780ef09ae088444a83ad1976220c6228bbf163a03741248811068a0d1c007804b046601ac280802f13c6075c28a8469084a202c24281a50555075e119804b00d600bc0eb82768443135c1d780ef02120884219851f112e015c2c68d211a0626ac406875f01da0edc1de83b110fe14dc1a28347001e08cc0358cad005e278c0a58425090910ce16280ef04e604242778515112610cc0ff8a0b11361044503820b043e2034156800700ea1dec1b189a306ca0ef443f825d068a0d1c313800f0cc201ac2bfc95105d90ab606082ac80eb1cbc39487230eb2))) (q (q (ReplayFast.packedGroup 6 0x3ac5354ab18c9a1ac23b2c6a50ec92aa646f86cd020225b45fd86dd0926155c2f38aa58a521ac2550c6e30cd61b7c3648541043e082c5f287c6953f015c287837901fe04ba549cbd105a2125c3d64a8f8402083c47b4a8382021b4c3584a7f81f21412535cc6912761d042578723006e1162530c409080207844b248d1909623441ac4a5f82962a0c0bc40f186ca0d840c480f0934b2cb400f83b713462ab44d286fb015207ac55f4a5b9716121243ec6d310f9294e0628c3a89f3039c26184f90f2a0d94513824d04aa09440c68ad9087e00e45e287a094772d046544a2381962ac2405c62f10150aae16282aa8de71b243794a158b1a13ea453c6dd0dbe124c45387a894172f4437185490f5928165ee82b318c52806590893493ff11fc241868681eb03d409449d989862ce427a80eb196d26ee27b84f501da2b624dbc6f90dfe0bcc5c849b597a22eda466c265119926be1d089dc935b0e8455e49ab8c6626a6108866b13b1268618c8832858f1b3436e838f01c60f9c17782c70705062e0c58806932f1adc21d862b0c2512560c08cd685a712541694989891e17b234bcc550d2d261e05686b092ff08641a649778742289a4bac3a9062a0f9a4aac72d102b2054064834e927f01d445e492f81ce232a48bc42f0aee13aa480c56518851a0e035802f0d060ae417248f18cee17f2471c3a107d10cb603f832d13c123563d686cb176d20561a780b901d11e060fc83488e03087c5f145438b522f4a29cc5430a7220522d3c99f0c0104f62d3850280eb01d409e81b50e011c3e51388c88e031c041f4413d827a1c0448288d2827b04f43878c61103504f609e8b128edf125c35585d50bb61b7c46a86dc8d372f0c583413d866e04f2262c69b11c104f6340878110f61ae4380836306c22d041f483e701c2042c17881bf0ede1cc43ae8b4b072204f4262852b09b51e0634088790d9a1c0435c8b4106c60d841c8838f07ce125c36e80e105e207c432782c70f0122d6063881a91331374242465d8cba0c1c34f487f8a6e037a422cc6b0dd2196424247bf8d02218a3b2c49711ed1c063808b128e6f2a7c470407580ea239a380c3370d020e8443c463b8d6e2e52251c533127d121e243848485a3153c231406385a60b4400e806288c719bc371426b922e1ab45cf42698cd21b8a0d6c41714d101d6359826916261acc251863b08c60f9c03a83e9035a16bc13542f585522692135c08f0d661b6444686d30df60bd4135810b066e268c43c463b8946189e57c888c8c170c54396426b8d6609ac3df86fc8a3b08344e844a386722c4a230c2fd0df50a963138b270be22f1c2f640ef89461cda03cc0070bc6221c07780791a2e218c42283e7157a0c4455c884b047e0b9c1528339134a223215bcb810bf901e60778007110e1ffc15b8833149e218c11c88c306fe0ce4425888d074e0f9c188833d08c218ec4708079165d11865478be905450ade07787ff000e20cc15b888d074e015c31f8a4f10c608e41bf8cc907cd0ade19c82b710c50c864ba884a856f293c077c2b7110e001c077881b109615cc57842b78d6603bc2d7884507ce0c8418a8879056e1bf43698d1e8373035410c835481d3226447f4007917a001c46d40798da61acc1f383e9062a06a468a875713462ab437d860b10fd001e074884500f2001c3ff81b90d6620cc42588c308c2218a0dcc1b901d2211407785af06431acc1f486c30e01072619c88628373211403c80070ffe20cc0dc884b118623620dcc84500f2001c41987ff01de16bc0dc88af11b2015c28e837f07d2069409941b987ce0fa40e481b881d301e443c400781de16bc003832110f1001e07786b30c6616bc53588791b12001c37d86ff0d561b441b183610a0e062c12887450f9a1c6c2cb40078eca1acc3198a6b0d561b3c1b183610a0e094412686950fca1f8c39880e9000d1d9635985af0dfa18cc5358b7707d206a43a2807b0f9a1f8c34a847b0bae165c283871a8c4f14fc59543218d662ddc1f486c31a8501e603c88da84fb034c1aa41b9835206e420886310c4e0c5468a87490e6a114c35388b501a209f20e4c4111402056c5424079908a03bc2d7833710c6241c46c86a507ce0fa41a6808f0416087c10d8a570eca1e140e480790641234611e833d11a1189e31382cd1afd2366527886281df1acc37883e301de01d43fd48d58a9e1ea2468c00f045708ac42548cf997a30542de48c58a7622ee3378667148522de09084ea916b1cfc3da84b6914f192c2ed860e8ec31afc3b0489d869a2e9c625486b8da621ac4d14457899213da20ac41508ad226e31f896a846300dc118488b804e04ca444c4930bc9221e359826890ff217435846c382fe0d8a0c2c18506c50ade1f483e7011e0ada110c219044117ce18a85f282c31b0c0b048738c623232164c6cd059118a6361862888e718f4239449b8932126c377416385e6058a38dc6c50e3509ae363826a90db1b04439483186ea33e2037c48100dd001613980048c5318a441848618d7a340a239c51508e5217e08083648ee71b043b9484d8a362e22424c6c11445211e31d8cd4906f0784611480782020d8a3fec5e319811f4e1be83588243128c09041fb860a07ea38cc3790c4623ac5298cf689bf1abc26f46a581820d3a134c26911c91566035802f02f6102c4234461988a) (ReplayFast.packedGroup 6 0x20c2167c2fb04fd0afe3eb8a2105b2050c5694291888629fa147c50d0d3d06ce48881308233046408a81b3145d08be54f844717e106a61d281a907d1086e17b82ce839b0e041fa8bf507bd064607f828f07ba0db20bfc17f0399053e1a585e30b0227441a585e30b020d444198b170696178c2c0814f0baa2b7a0a7c0d510662c5c1a585e30b020954080836513ba06244eb8c8b05e6022c64d414d8872110c63c88c8814b173c4694067911a066c0158978808f1df4431402b91ce198444f822f029a120419f802b073a0ce41cf83c912ca0f2c431814f11ca064402387ff0efa206c4c682bf19c1011e46980091222011c42687d1097a0fbc0528c0b00ce206a0c8c86310f2002448481910ffe14640238cff0fa20e0463e41918322142c387419189ce14dc4c6414f829a0ce4431848300e724e448588d68057227c117814d09061204004802b0cf2086c526814f010201f40c8807303320a4214ac8d3158e3372148c4eb05b61b94202833305220a5401742db872e13ac37284028437120c01588d71272198420584290672218c10d88af0c6217d2015c33910c60b6c218802d00561a14172832b18f90b6e47388e5194a13aa0a6c22f113e0c1c00488fd0dd60cfc0a683f312ca0f2c1fb8c510672206c431877d0ffe011c3e8414d873a23f427587e9086200b401584850d0e053451082e4845f239c44f8307067e196c47e84a10cb623f4242822f103632ac480422f8cb623f443c86eb0e2a2b1c0088661158a13ac46d8687081600ac21482b305b60ce44578cf7097a218c5ef85ed10661aac2ec839b0ffe0314117439b922229b44b287ea845f1afc0db81130232038401d822f145e11844b3430791ce23940fbc6611361066e330889f111a11b40fb87110e262394469819b060e2dc440d43078cb61fa4242868905ba2402113c4a910c5066e38888e5079a19841ce819b0e1a19641138b811035089e0a5822683370d1c1a2800f079a0e7447286610336128c15f84eb0a6e1b8a15fc431005a009c3428a210d0507de236889f079a07dc15f839d0e1214cc11342bf913e0e6c1e681f706721c1c252834510c60c1c15f82db05ba10145698911103612a63be87fe894b12944a1848488db072445e889f0cc2293c40d8347172e23940b784a9068a003c0358ad30286288423688d30a8a28e432b86ad03b2319c3ff446d83be11b2254c8e5079a19845cd88d30e26077c0fb84a90d112e6e2a286e2972f0f3438881f70dd62e362528c829707154c37147d5869a0d3c3ea8219017a03a25c0c71311a62dc62a686e296b708444394b5381fe0ddc0964b5182021ae45a7cb2f10c5251621e89449697239c2cec59d11a5121e46d88bd0816121c20f4b498d9a1b744b682c90a5622ea255c42f09552c362c88b0d0b752d0e28684fe91c303145a1410382061412351c6c70f2d181630286a286071814181465d8c0a1972466c8cd11c127de4fb88e095d3181457447618ec22382595cc2b11c1049e09388e096472fe447043698c0a0da2027c04f11c126664cc88e092c32584470499393262382423c84711c111ce23988e0906320c4470495992b2238258bc60518dd266e4cd88e095fb30bc47049df93be2382395c72b11c1271e57e88e0937f2d6c470495b8c0a256a4b8c9bf11c123ae4e388e0857b0af4470469f92e22382132c26511c1098613088e08887110c47046998d322382133c26711c118f631e88e08c7318e4470426f8c0a09ba34ec6050d3d188631088e08c3b1874470461b8c36238230fc61f11c1186630c88e08c8b181434e46418c0a23aa224c605089109c63028270897f181432044478c0a111a22ac6050c8905fe0bf83e882b7056c08b440d881a115224ec49d097d2a2e140808b0505275601f8a8a88a300fc39289d508a20a0a2bfc1c10afd2b060648ac096231c443754b0f815213da530c38114c2100c198896495270d3c06a80c115252a865fd8541069e0d3406780bd1542082c2aa88f6936b015c07f89b512c624424d2c6d3134928a61bb83ff0622288407d812914520db2351c65f19021a8c1ce8081139d2c1e0448458960707641c080570a2a04ca576c41f0042008c1a9411d922204744b14add8296025a0cbc19707bd2a4e0748a9294e3015c1c082a2845f0d441178b3494071c043d641ab8a8e06aa4dac51514e125362048403065e259249ec38114c120562b188d68fcb143c2734797902a26d23a3cbad1405058e2a68be50a82058a243c4fd13a6121a390c6cb0a761b6a348c6d31279162634a87e50b12164425887ab0a9216fc0e08730891306cc62b445185e21d2204ec07d013a30e200cc5470d72031c08c8113129a2bfc51885bb15ba114404680e50032122420e87970e8e1cfc3908599077a1a42575cc65050e0a0401c824d17050aa62ec824d055207ca0d5c1ab0b752b762a38a1c95ab102420183d107bd222606e89ea82ab27840258d5e81c71b341d086b906c60e4407183e90dba1b7c057852b02aa222203bc3b70d7e1b1c556824d072a1bec32a8077055d2b4e502817680f301d403c4ab1869e1b7c24981010eca134c5584acb884e15e46064ac595f62d42561c9d309092afe25985b8918b1b7c46286dc94d7070401c85bf01260a1a436c6370d6e095421d886d132e161c30a858f0bba176c63b836505fe)) (q (ReplayFast.packedGroup 6 0x2f34011801f003a059c22d406589961d74264813f1896130c3a687990e7608c400b83650e46036c59884f116ae2f64032845302cf059c2db815e80bf0efc1de873f0f0a1ccc59a83ad0b1a2b643e886bd09960d742d8803784f60c8c1078aaf0e45004e35c858d0006006c30283bd077e0eb41438b350e7e01ec39987850fc6017c1b28283050203ac19180370fa2010c35680130e7a1a5432a82d4806f163403d87e3006e1c8c2a584f50d5a1abc39e81f30caa1a522a5c58d09e2113c2dc85bd038e2fbc2a58b910f7a0f0c4db405f80060ef41df858d0d720a1c03d87e30036181436c835d167213dc27d86ad0996132439e8ad90d2a11e432a805e850f16345598d3c80bf000c1de83bf075a1634118828715662cd439f8bcd0f621e1419189eb00be0b524f5c1c70ab616ea00dc60500060ef41df83ad0b1a1ae407384f709f615fc1b286ad099610e456c873f00f6092439e87850fc61a3430e862314da00fc5e689eb003e006c34a82870caa192c16a832294db163407386b909f610e400183650492181427b86ad0e7a1a3430e83bd077e15fc03d87e30ef61abc512c25d03d6188c34a864b0bde236c4c1c8c7106518162c686b90c0a039c27b84fb06ca1ab4306873c8c0b000c35c860504aa18b436886f58dea0d92368c58d0d5e1b4427a46f599221bd2302c60500060edc1d6858d16721dcc06e87bf1a42227c41987ff115e206c1c0805703b204a2368c6ab0c121cf2302c003076e0eb4076888d1066181445e806712f208ec618460591b60d1c37888bd00ce1bb449088fd0c0a0ae4258c90b109503b600183b70f7d000e513858d0d7228944c186ff01da03ac35686d10d9e1a341b084f504920bf421c860d0c3a12c431185b914da1cfc03d87d117221ccc3bd848f08b608c4020800304b929b62c686b913061b4437f86cf144a03b41b082fd0d5a13d430684b10b72092434684390c3a188c5368bd716e12e0604885b894db16344c186ff0d5a1b3c27a843f0f4629b25b8cc7308b52d0e2c68d6b156716346804767863e1d9a4a2c21301920d42283c0e701ca1cb451787a3128904661268119156602dc08b81a71799137e1b1836101c20934391441981a2106426f8506966323fc5938205049a07ca47cc6f316661b6c35585ed0a0e23e2596c911026505b60b68a0485af085c16b4103867a040a207c6dd0d561b24365834f0bda1b8c5c180bd091e103a3e3c6690cc615045f283f687931f1c1e44b178d921b7456fc64d0c96183a534c37b08491b9e35284970dbe29a437186c909220d3454983f6871f15ac37342ef967e2eb4396831707520f9a0f6c38f07ce0fa41a6834f174e0bbc0f68817003e23fa307c62b0876183a56ec3a102fd2b561be823786760cf411b4ad39176313a554c261001d2a8e2e684990ba124b62c2892d0b411f5e2c687d682770f5c4be83df03ce102209cc13902752a861bd8401080607541ef43a5874a2cc254fc5a109fd2a5622186469523110c53b45af8fce16ba53fc255007e18bc4058aaf041e0c4c18d8a2e8c9f077c20242c799720fa404782c68a6310ec4248249171e0a620c3c5a10e1102ae00f82030a62193c1c9838f030e02ac393498782021c042f386b1015a0d3a2f0c47d11ee17844c34a6d8fbe1a5250ac4930c961ea22d7c5af0dd5280e2af856f090927d61be812c93e70df40998ccd09d127662ae84e48f4b1e943e649d7876e0e424eacaad134630641268a90848b00240068244938f03f409449bb8976079c2e849b5928e04b24ccc5171879255631c89488b97110c5a140a38b9a028c2e549439716139c2d6856a9213168438248d38ad61baa43ec957128e174a435c6bf13490fd635f83f4803306dc00c48318d8a27623f5c6bf10d51f5e35d8ca28fa31b144dd47c38da62cb23b2c3e319611b0e0c086c28c5f18bc4ea42a988fe2b72104c2090551061635f818487bb0e041ee47618d8232ba35ec6bd142907861c081e085231454148471d8d7e21f2348c6bf0d211c561bb89b48e270dd456a46858a362a8a2d7c56b19b1147e2d7851e8a4716bc29141e98b5e07a22bec5af0af914862d785208d0716bc38e44c18b5e130225ec5af097916b62d785ac8b5716bc2d545d18ba2234a2e6c5cd11a5172e2e588d28ba7174c46941e383c6234a0f3c1e711a5074e0e988d283ab0754469459b8b36234a2b0c56111a5157e2af88d28abb157446945c58b8a234a285c50b11a517262e488d28a27144c46945118a22234a25dc4bb11a517062e088d28b47168c46945a58b4a234a2cfc59f11a516862d088d28ad315a446945718ae2234a2b7c56f11a512e625c88d28adb15b446941db83b6234a2b9c57311a5170e2e188d28a331464469456b8ad6234a0efc1df11a5145e28b88d28cf719d44a4465b8cf6271a2ecc4430c3d173e11a89f6894b2fac2a48bb489470d341fb88f4894319e44cc446d895e15242df4461876e1d82214c1c307da0c744aa43f794061ea21fac6fb0df20ef40f243f3886213ac300853715290fbe3eb82e487bb244413189f512c50c1611a82e7060a0a6c14c863f00b10f2e672817a82ff04041a6834f02fe0d8a1e4c34d0416007c5fd8aa113921b8c2a7876487372aa41a64397857219dc175430793e60a1401c872c83c307843e142f78a3630f216dc63d00ae) (ReplayFast.packedGroup 6 0xd041bc831102aa003a15cc1910373242c46d4191850e095c504819103721a9414f888d069a081c47f82b9057f2cfc41c42b9844a0f9c1f681c50e5a0ea441c4191850e095c5048a4f1036239c36c80750ffe133c425806f0ffa2bc424684dd10f214dc446883b069a0e940ff87470bfa1804419863f081610d41bc8a85065a32540c888c8853f0d341d2820711fe08941d14287949e206c13a86e90dd6159c13fc90b127109d64b488d70dd1095e26780788463078c25d85d0844b0c743054073923e17f2037c1ef00de22f4527881b00ea1ffc039884b091a239437385370a8a076c3ec406f869a0d3c03781ef95ba2232037c1ff00e6212c1f1806f03de00be4bc843100d600bc4808397090a19fc2558a1713e2027c19a41ef909605fc1cf81d680df007c03985e3103602f40f788330e3e01bc0f58bbf11cd07be689817f07520eac68a821c80df206c0ff8073109607bc47287fd15e230c403788fc83df01cc2f182730e3e1df43ff86b9043e07fc44d88af0bc6212c33085cf088e150431581ef03d6265c30888c9142a24b4647421f8dc6082e29b854d01171464273407390960d2c46d822515ba223403988e5069a05fc0ff820b043e16041cf808b117a075c40d87c7081d075e1a28347001e01ac48b8901090a0ae4172839d02862602045c34d043e082c483834f17f601d424b86a5079101ce56e888d11b6212c045881b068a01cc45e8075000e239c1a3800f04ae01ac118889880e724842bc8a5f00e5022e1128add111a09d442588db149e1df41a6817f117a1ffc0ff83ad07520eac50481d714260c4404580930a0223f426b848512f2274c342840b08b622ba13ac84b04ea206c5278937117909d642588db068a24d445e8075000e239c1a3800f04ae01ac46b86ef0af61214118c4a113c608cc0a74225950233dc11288c9046209d444683a104fe289c3ff427f869a07fc1d086230d72015c13f829d04920d8213fc31115de04ac13dc0dd100d09d6118822519ee2a04425834504f609fc40d8a4f04e909fe3ff805706b60d1c007823300d634dc4548107134e04aa13dc07504eb22f45c48978846308944648cf71502188c425834b07c60d6c118851b0a2e1ffc1c280e7144e070c1d0888d10be045c1248031053e08cc4bc4231844a232467b8a810c82236c42588bd00ea293c13a87ff000e206c4ab805711ce23344d38231111a25e41198558846318c41a683a1041617a41f488310b662a12112ccf7044a1454286893f0ffd0896311864119ee1a7c06e85d90492217a0f9c69911cd06ee13085d882cf146409fc56b09cd02b636783c28047076440d40038d72163407681670212008c26782251842302c00183ad077e0ef41d885490a7602b206cc81b10960afc44640ad869a0d3c4d8801f0c96290c3a980d9015a2c3a011c01b11ca04fc01188bc827f03b460586b90b1a3084363816700060edc1d6813f0a6e152429d8545112a204444181d90fb22104485834d0432081c1a78bd10bc21da43b0416781da1ae400183bd077e163413d8c2118161a3413f81bb0ff6039c2bf823110be13dc27d807b02ce092435784390c1a1dec3f18273144a18720ddc27b003616340dd81f3004509fe3ff86b90b1a09ec6108c0b000613bc118844b027e14845d4427b81da1ae400d8003077a0efc2c684ef1002039c3ca8a530afe217c27b84fb117e01ec35687e30e7a08c4306844b0a42139c60f86490d2908c62c680e70afe13ec1de83bf15b21b44303860d0de9089600d88e483e718ec542844d0b7106ee3ca85451001059e35c858d0006006c1df88bf10561fec09f8637007e039c08a81170afe13dc1b285b70996116c0108bcc82bf0ce4412415d86fa329a09fc003077a0efc1d6858d0d7226342dd801d0b72192c0e384af01ce115c49d406586522442011c6c700060ef41df858d0d72130c2a288611a7218ec00e8ad88037004c4198003075a227c001839f075a0edc302801b0d721ffc1de83bf111a163401185b9003a01ec3f18065117a019c37688fd0c921a5439e86ad172212bc3e84065803a130c26c82250fa1008e29b80231036151c45e805f80ce1bb2011c38103b20ffc1ef814302e900765c085ba8027006c30286d900060ef41df83b7075a163435c80130c6618dc02f8b350e7e01ec56c87d10f621ed43f18b950b0e1ab439e8695004611e432a89eb096a16e42de853702ba007416a8b1880bf004c35c8003076e16345598bd700be1cf435684f706ba007413f405f802616345eb8ab30d72000c30286230d1a017c13f83b70039017e124835d170a187200ec1ff003a08343df401d8c66188c55c85fd14e5004e2c6860500060ef41df801d050e004c03d87e300461cf43568b910fa2124c6a340238c961a5200ec58d0d72006c30286d900060ef41df83b700be2d0c5eb835d049a2ce427b84fb0d5a132c264873d003a1e843ee843f0d2a347455f8c2508f23464011872e803b2f5c3ae87b10e4604fc011801f003a309421f87a30fbe1a5423c8065012216ec0af855a80cb16e42de81bb0ab5017e2c683bd077e0edc1d68b350e7e1e1402f806509ee13d4075835d006e0e241428723089e07bc2dc85bd0d6220f40e3406580f61f8c39f87850f621d74396858d0d5a130c26584c90e7a00dc09f869508f219544f58065050a))))) (q (q (q (ReplayFast.packedGroup 6 0x206c0208155117a1464254406f805e23940aa88bd00de2e2c49c406f921601ba088c02f11ca01bc0aa88bd124209fc020802f11ca055445e893502a616bc2b58c410b86167c4a1406f80de1ffc0df8111111906fe03787ff02b3055445e802f11ca01044698a090da605620b1c56b0dd905661d381ec8223212c0aa88bd005e2394020856b0dda235c3be8a5f103501be0208155117a1464425802f11ca15ac37684d70cf2296a020c02f11ca055445e81010222058c0df87ff02b2010403787fd10f2248440d81bd14262c7417981d7106608741d28d1e83af09cc31f88c7115e08bc46481e308761e241c14041837e1ffc0eb8a130082206a0ebc10102aa22f40df87ff02c606a40888159118e18fc45781e3044a0c54223802f11ca0d3c1a6822103ae02f44648c111035078e59f81b110f20fa41178189031a2f3c46441bf805e23940888155117a070c1f4834f07da0bcc062881b0af206fc5788429109505660b1802f11ca04440aa88bd0212056440d857918222b2c57888c9088a22bc42581a900820c540df8225069a075e3bb87350f3609cc2f181ff040e086447f8487069e1a9c054843b0f6e097442f8878837f2cfc1d288428083058c01788e50222055445e857915e2212c0d482731822232456588af0212178c1f683e7036207141a680410e5a0e8c1d4884280831cd43cd810103fe081c10c88ff090e0104265834f08b602a42da84f6835324344194159822200bc47281bd14262c740d4883302b2344c4258beb0a6e2bc20d4c111005e2394190834d17ca284c103821911fe0a7c11282bf1119058e0888155117a058c45781a905ee1ffa0d4c11102aa22f40b188af084e00bc472834f018a293440d416382c613bc311811102aa22f422586370c56111441987b70351058e311802f11ca04440aa88bd02c622bc40c862b1066264c0d4c9c310f225e40f741639192109c6738cc50c5a23f441986751865044646d890b00de21e468f88db02222c7450982f3062201bc43c8155117a1df40d48907069a1ffc1c1883303fe0de438c834101260d0c0078b5f109a012c46488af053214c4133411180de21e4425802f11ca055445e83e3103615e468f838b1976241c1a688e7106607fc49088d71716274c2a18981131e2784196802716ea098c0f48125053100be0aa88bd022200bc419816311b606fc48586c70d9a212c037834d11ce223443c81ff07b6075c40d854d0f8e1b8a0dfc11102c6236c36e8663069a261c5db4163869a06fc3668163111906fe0ff802f1066055445e81bf115e18fc21389190c0506fe0ff8155117a178c01788330222040436f85370a76152436e866113ee18ac0df87ff0fca232458b843b176e1ea43cd87350432107c35341bf82021b7408886df0a9214ec0178797069e2e9c0648a150e3e28d43ce416383fe06fc0b188ae837f00bc4198155113622f20b1c101069e007c36388e70d961ab40ff8163103600bc41983e30db204443418155117a06fc0e181b10ffe09dc425820703c627241f380a9073e0a1c4648ab509ed0a1e2878cff12f109de13b897883c70b3462785f2837f1b2c01788330222055445e83ed07d211b41cf82f303ae212c156883882c704442a681bd0dbe0fb458e86cd02c60634487402f87c61b64088868302aa22f41398c7f063a243443c884b069a07fc0df86c70d9a239c44683db0e121614017881b037a243a0dfc34f069a07fc088890d109609cc63f8155117a0f8c36e86df1492124c29d881b015600bc446411182aa22f4191881b0ada0ae40df8287022218b40aa88bd0646206c0f187ff007e15b427384eb0a16102c6aa88c882230ae41438155117a0c8c40d883302220b3c36e89b10d961b24473834d0dc607fc2ab848b091e226c457844708a610ec464850b153d0b3e2b6862b037f22bc28b84e482230ae41438155117a198408886230c562524457411182aa22f415c85e3050e0c8c40d81e30ffe04045d3834f069a03240df871f0cde04420dfc56d0bba07ac27386130a2e142c457843b119104460f187ff02aa0a1c15c8101174e0d3c064834d0bc632cc38f88ff0f4e1e7c3dd88bb059a2bb436583ed07ce1b7c0df8817021604442948527096e0bfc17d84f708b6354215cc32303c60ae43ff4287859e0a1c44642cf91ea0cd40aa88bd0cc20a1c44680e310f20e5c1a18341001e33c4167884a872f0c8c0f187ff0736236a143c335050e0b3e41981e30ffe268410683ed157a328444e8111059e205a19ac1550646078c3ff83350573236c1cd890b05710cd645e88c713860cd433088f5070b25e44464335938227da191c1e309510c76486806e83c7078c0aa88bd0a6e15a42b6855d090a0c744798878863b192440d806f069a0d3c3ea8219040e02f4337854111ed078e0aa808b1179074e0f181d30105086e071888c8323270430041599066268455e8a1b041a32846898159043634520aac15511ca2a4c0c842e58476003a0c8c19105732234143c06f107106460aa888711ce01bc43c88e500ea1ffc50f81911192144c2d08d088323055447286cd0202130c1a786e7032203042a7853f0d62177c25142578ede1ac20c8c6cd069e035455888f482ab01d43ff834b050e095c5048a4f1036064446d82b9109601bc43c833f111a0d341d286a503fe1c042c083a30686) (q (ReplayFast.packedGroup 6 0x24a21d2c8e7005e227c602890d10950e8e4a4842713a6247a1cdc075113e0e5c37585370736284447380c7103630b45c6899c8737000c29b8573116a28421cbcb1f00062b1a1c1ca730492095431b899483a7255c0e98423097211d42e885a513650c8652c859d06410de65e888c50d962b4c5d7436d846a212a1b5c94714b2101a048c091160d0ab65dd8975055a0d9e2a4846286a71ca42dc401d98b600743a0433599d6212a196caf510950c9635f83bf19510c8e25680a4864326ec537430d8a8a1dd439088f886130c34184861a85e30e04178891107aa0ca4200431d86fa251c563840285eb11bc02c42f1880610241eb83de82e30f8c0b888df012d05c61ba832b046a19f45788c3502e2244a172ca99083d0aa601d84590122045a0dcc50b09fd06a60d881c50e81054617f865081db282c4bf80e8812f00ac04b88ae815f1b4c4eb4097917a0b940578097117a212c07681158372218a076c42702a102be45e8579147e2cbc50080998006232204bc8bd08422932015c02b11790256369810113460e4417a86fd16120d34057852d04321c9a038c85101da216a015c89f005601c404a844b0af222dc4fc4071913e00ac172884b00e20256431857915f618945628151012e27140a4892880e315e4500886300e2045427540718af2218c46d87ff150220cc19b803f042221e400982590e4a18bc0f482f106361d2450c402b913e24842bc884b0fd200ac57d8ac5012e05444e28149001e025460889f900e20d0454b8837035102562bc87e900562b1404b8afb02a227140a4800f028a0aa42fc85f710960c740bd807100fe026404a83410696338c1f083ff070e07f414e431d8af2112c49a87e902a22b142fc85f703ba0fec1fe8059054606a20a8c57915f62b0a015c9ff0af213ac2258ce30af2048421b817b02f200240e7802b02a10c56033892085f71b4c23042e5852a227a16dc56d03be32ac0bd42cf836e151c0668019145a2b04022406580ca2982160c6eb102a1ba215fc5110b42061c4dd897c84b306bc1df82588573153450e42a18c661ae412a862915ae321421e87a109be1c8c17f820506ca2a2c283405386fa014c596429f87aa1c1a145c48311ad07be39181ee85131b1c4d886630cd20d3453189870bce2a943d642878a2e276213fc653078509ee1d4882e82ff0f940bf425981ca06142c8818e83d715cc37540d780ea0964079872d0e9e1d5c42e84d909b6008405488ff01ae07ac1a6400780ea001a08ec573023909de56386ee84bb09ec094423b835e162a08cc6f30db619a452141158676291c19e82788187045c08a8b4113de0d9458580c3023106463668919032108ce46b86ee845f16143b0422990d60d3200fc6c90d961eb200ac015003e0a0a112c4d304ad03d61ef829301e90886188828483eb1ae4316891c83df2cd45aa41ed8a9e24c20f4c6371635078e2b5851709cd075e46b86ec837718f40dd41cd8986163439541bf8a3226d20d9c48f0dc1055628585048263142c273411d8fce1baa088c81b193a223207fc1ff1ae503de1928d5e80df18ac457404986f201240df81310526046c0f14049809203fc0f44049823a01240d980f702620b9402481e106f204cc0ec81a5039a04c40d980f7023a09e40aa811100de11240f6826707be0a8425f8471095a130423f8481001e08cc0eb82210e2216fc2a385451039075e1e78645061e0cfc160411d83f204c2088c04906f2251c0994049822207bc0244111826208a408e81ed06f2099c1ef82a100de12fc4ab83ff073e0f4c1e388c90222239a024c11d03da0de413383df054201bc098800f03ae08ec024846b097d07b61bc8131051207a41b5826312220ffa024c029009105661e988e682ab07b445e81f512ba2444098806f06f208bc112825d047600a411981e9043a037407d83df01060a84024824906d627340aa84bd08fe12042d5869d0e1905564648155107e22ac459896f02b107d6098837903ea2fdc4bd426787a22fd212ec1ef001d0896037822f089207bc4ae891106f2146c4de8bed001e0f7c4bd41ed80de04c41bc81ed0e2a089445e837917e6257a0d9c37903650896224802d117a146c342821d03c211c424c84c084430f4c1bc8709080e16ac4a341ed844207bc0f6800e844301bc098823b097d08764a38519026507b6098822903d907be07b81e883db12fc03741b392c606ca0f4c37912c6244409441bf82620de4145805114ea0db2098c1310e2601941ee4155887618ac35a8b7e826306fc131813106f203ec1ef891106d60ffa098c1bf04c624441bc815502620a340f1c05103af29d41ff41cd92220de40f0891a837f0de40e6829900a229d41ee83fe82b322bc47287d7158d055608e837902aa0f7c0e680fb051a04a20aac11d06f20ffc53a805105320dac094411195ca2232060c52f0b5501be16d88af00de044422287b711b62324591826706f20cdc1a1834110c6003c008804b053207fc0148353018222f46be811d07fe0d9c09440c1898610445f080c109b2206c29b853903be05ea088c37901fe0d0c08883370682013c4b18961117a218c00788db16a635742898a071035044607f89610d5101be1bc8cf70c56013a017c155117a00bc47280410ad601bc04587fe80df056401788e50082055445e811100de058a088c88d0222) (ReplayFast.packedGroup 6 0x19e41888307109504ae1cf87f701c6039c04f8187112d018e497880080c3095455688e7007a1a344d78255155a277402d806100c6251c1cf809f03521c2c48685a501d705f4425406381c62034450809f03d5018602d825513ba2ab44d7803d0d1a018444f8a4f121a212c1cf894700c6027c38585a502f9018e47488c1158e24da030c05b13ba0e7c12a8aad00c2038c474831d10cd018602d86b904aa0d9406e89dd076a0e7c55689ef135e00f4346862d013e1c2c2c2812b0b4206a4450889701d6130c3b9806304fe18ec449884b0c12255c35886d7071a089414081c5151e0694030855102c907165538284835327741cf803d0d1a26bc12a8aad00b6027c38585a10d720d9406e812b0b0a18b44a381a9119621943b9837d11620dac4ab8311172506a64ee839f063a218a095c8bd0a32227c4a389f510c5027e4518a591141016e35c825513ba2ab44f789af007a18b40d481c50496088c084836501ba09cc0fa889f14b222f44a3851900b627d4404405b8a3215b42e984ed0256119c04f802700b5092e084839f155a27bc0718223103e0a7c43381f5869e0d341098203073507160d486b904aa2ab401e862d11ce09541b280dd13ba0ed41cf8aad13de26bc34682230ffe321407381c503ea212c5e88307044b0c6c34b42238d9a150436e86df0c9615546b141c5912a225c28585a10a0506a635c89dd04aa0d9455689ef135e00f40d4824b073e071442588e70d1a227c0faca590e1616842d28a210c9e1fb40738812838b0b445e884971ac506a612586b913ba0e7c4d7803d0d1a09543168161035206cc14f881a836726bc44f41a98d9a06a442a896d121a08941a741a9928e296438585a502fa212c0bfc90d10c505f6510840482c3095455688e681c70e844c840a98152024e101834c807b024c000803d0a261ae40fa81610d5616142d086f911cd02361be817c80c71ba4375855f159100f601e808d00c6218c071889e807b232404680930002251c35c862d04aa00f4457886312ae0df41b280dd02590236031808d119102a61a6834f04260e0a046c6b9011a22f426181f5121a1aac12b408d8c5a1ae412a803d0c52236c00088af084e0a1c486834d109607fc2d3406391ca018c43183a5113e26bc3404063800209cc017889f158e0a5445e814f078e236a01ec43b0c29000612a862d0d7224540fa861513ba06242ee83a30752000443680eb09e600f418f83e50e7e233a01ec389050a23fc5eb872c800318b44ee83a307520e841d681f50bb617743558255122a062435c86150c52024c084803d000206cc031403d87520eb40c482550c5a1ae4046803d0e8a1d6407880a9069d023635c817f07120bbc1a78c8911fd00061d483ad04aa00041f281a905020e243b682228003095401e874500f61cc43e687590ee21e9c1e980f1087a00042278778807b00f43b340638632284c1c4828500c6071401ec08d007a0f4c3d2843c80c71d1403d873f0f9a1e0c3ed87330e720ac4021844f00c611dc2cc85b909260b4a031c67100c50f4e66785bc87a30a0454582f3109d0e8e1d181f50bb6177435582550c5a1ae4049810907a20d3c1a68c89002a312c3918bb70d720d3c644875501e2000c486884b11ce2394602889e87a3227c1d2c3a301262b54431429f8fa605740ff8b2883671b745dd86df175a124c49d410d8e220df4201840112220744050829e8217143c2828c3d088d024e3ff83c903660e8c12a862d0d72321448a81f50c2a277407285dd021a0bcc1d2843d007e18bc53f81ff01261ff40858c2508161802085c2f301ca042c607884e8127095431689150ffe1ae41e48615190a07d42ee89dd0d560e8c2f1809287930954073891483671ffc1e483a30bc6095431686b9190a24540fa861513ba1aac2ee80938c5a095408682f301ca024c21e87a10f4e1c8c3988033002a2da2049c2f301ca0954316862f14fe024c085884f07ca27ea049c03f011e024c4fd845b002a1cbc52b879f0ed6088c066841f092206ca1e4c3c911ca15ac1e7c13111910f2647283c907461ffc12a862d04e622bc22a862f03fe24542fe8a7f0ff90f261d185e30ffe22f446480750a22227c56381610b360f0e49c86e8874b1e843d387230e62005456843a38c52236a086c80b07122bca085c10d021600545bc82f3145d0e6e64489c88707322459240db802a32243a580da8277296409d8aa08643093441842c794ea1002156c3a1058d09462a480aa847f08fc4254243848618e44f440d786c2035c1b142358c7e08d4538416d868a05b45ee8a050566051c0b583ef04f213aa0c7c513128e27ca079c591077e03cc0c286c3031d074e32c8621152a186a056ca73073602b4017886301c7038c34040ad8706092412a86230736206415688bd098618cc31b86b9049a0944056861f0c3610e40e98545150a299451980eb00421cbc3cf841d09222e6a0e9c4c50d32227c52c814d0ffe074c4ab8321090902b626186b90492239c0568a650872187a156c96b055a0e8c473800313310e8e4a4819b0cc223d2156c02f10c608fc4cc82ad109502b636386b906ba1bec35880ad0d2a1d0c3ee439b90320e0c31188e5074622f41cd87ff074a000c1e18863005e227c1cb83c78dd219d450186ea878722f456a8079113d0e9631183a510c60cf449285ff0856))) (q (q (ReplayFast.packedGroup 6 0x6c2e3401780361ffc00b88bd1626006c3ff8017117a01d40ae4017802e02c6058889e802f025c00d87ff19c6239400b888d16c20ce41e68a5910c6043c086401799c6005c47240458d9a23d436f86670cde0b242958556802f005c00d87ff02ae04cc431401787c6005c04b884b12a20ffc4be80690795005e00d87ff04e6069407a88e5028a218c017889f17ba077c0ee83d5002e22f4022888d0d9a1e5c0b0404584e6006c3ff81a501ea23940a28863005e227c0ef8017117a2f741ea809702ca043200bc0cd06a2151451b80170089059600d87ff028a218c017889f03be03d408788e482c3006c3ff802f113e0ca404b884b021a22341a6896d11ea2eec5d385490cc20fdc1558bfb060a236a0a2c0f511ca05140aeca69113d055e04b8424828b09cc19c8337111a04de156887881eb03d4058c3e3005e02c45a740f58de2025c44f8b2117ba0f544c2409781ea0dec431801b0ffe2db404b801b0ffe03d41bd886307c60e2c033892111ca04dc4bc413b873e289c1e7413787c60aac42582db021f0d345dd834f040e02e465988bb01d9025e26780f506f6218c080837510f20f8c446810f012e280416286d3076e09d41cb83fb11921bf44908585058a15e436c87fd159228f40a2814913b628fc45b410f81ea0dec431888d11ca006c3ff810f109604ce1a6834f1692081c10c8cc6821f03d41ba887900361ffc195810f0ada077c0ba8135079e289c057839f11ce2964202410f81ea0cac162837b10c61b341ba88790202006c3ff8153069a0d3c36f8bbb03fe02e429b8549168221ac47a88e70cc217941fb82e713e20e7c3248bfb090a236c2e7889b09ce197467a852081eb227c017886306e221e4058c89f005e218c19c801b0ffe227c05881c311c62232058c02f10c6006c3ff8075117a15b409888c912ee1a0200dc01b06fe0e0404ac863006300bc44f401b826e227c0ec80f511ca006c56385731512100c0ba819907bd006e07a88e5026e227c06d88e7009221e408781d902a6006c4648031058a02c41ff83df06620ca407e8d5d094e050c44683b7012902c60248879073e097404a8051153900c609b889f009221e435c80b101ea043c47280db11ce006c4648b03115e143c45e81d90212054c4258cb5073e09744038967083600c40288965111a1b4c38e8b090d220bf44a9839503e2195456d82af0efe1e0c3d1840d08f903d609b889f009221e40ec80b10db203d443181331096254465a8a89073e09743b2811f00a222f44be8717037d04ce09b889f009221e407a88630d7202c4084815315260d3c45e851b0a1e242c1a688af088a232446d8219040e27246448d61049210ec57e40f5826e227c0ec88c30fa6212c5a388ef11b6272c07a815d151204cc09d896f11cd04ce36c8717079a04ca09bc02f021d04ce47a888c816302c446d813310c608e41ac4133805e227c0ec81e1025a04cc025802f113e012443c80dd03b2201c1cf8cb507fe065c25340b1826e076c09680dd016200bc44f804902ae21e2058c13703b604cc028804b025a218c4618359094e02c44774137821e04dc43c802f113e2ef406e8157900e0e7c65a84b0826f012419b889f00830104431412b9602201a087c42510c504361f1884b12a205b41ff40f98af2158c2ba856b0a1e0784085896501f1042e1c0808103a2160a07cc50f0b5a020c040850301f2273c1ce82bb0909038e159884a80cb019449e40db8e220bc204fc2fd05fe259a03dc18d0315016e485854d069a1bcc1a782cb0dc5013635c89af13de27741cf83b500b600dc0b0807b0366027c02688fb12da239204fc109007a1a34388870b0b0a305c1d8404d80b600dc03d81b30d7218b4026825513ba0e7c14f8863021207d2026c1090d7209541b280dd102207d4404837d013e204c436880f12820134495409f8a1e141409784e908be111a03dc9af113e016c03d8a4f1496027c06d8864813f277402d8037149605841cf810d11c901ee02d803700f6027c4d7889f01b705844ee839f007a1a343888706813f1ae43168a4b04aa0d9406e89af007a219445088bf06fa023c425809f042223740858b451196146c43688b0813f042412a836501ba27741da8aad13de0a041418acd044a0c6c01880db0daa1954325812907260b540d28157026d023e1be876280f71ae402d8a4b02c200dc0848255135e0d341068215109602a4436807b117e237417b88b080f7227c60288da806f095455688e7006e1ffa031c1c70112023c142403780c61ae4316825500b627741da839f06ca2ab44f789af007a1a34642807b0e16161401b83b501c61d0434b875d08f61b5432a8a2a80f727741cf803d0d1a01ec2c2870c80f7016c35c8255190a27741da8365155a27bc4d78b2100f616ec47d862d13ba016c0718cbd0b761ae412a836501ce32144f7803d11ca14ec04f40e3807234045bc409f876a0ecc49d84cd04fd01ee12a862d006f0704087807b0e820a141418787006d018e02d89dd073e095455689af007a1a34525806301c62284590870680c7016c52588e502c2016c4ee839f007a1a34388870b0b0a1ffc0db85bb00c314dc588405b93ba0ed41cf86b904aa0d9455689af007a1a34316805b00c204ac47386b906ca2ab404f870b0b42018c2ce86b913de1ffc642899d0dd631ac2e08485080a) (ReplayFast.packedGroup 6 0x20cc19b8879007e016c03a889f11fe1cbc39687a70122031c40d801b18b231243454091807e29544fd84410121018611b88bd001a239419b88790d7201d444f80091066236c5398c6506720d6444681ff067a0cec4f7800f047a212c104808b145e2aec51d88e700c21dd2045c03916790036597800d0103002441980658672013444640178d7209543168c85007a005c032803385062a2c16f80330a0e0d92032c255190a083c10087230f42019463b835f0c26039c21e406584020954642820f05fe0d940728a2f06360c1a00bc255007e18bc53f880b155e083c64b831b062623fc24a872c801b22f403a889f001220cc084800d103601940ef80170a6e0ce40024073807e07a414282cd0db9005e00b8a7c80cb005c473804796f622f2022cc59179a0c941af4017917a01d435c800910661bc400b88af103200fc02d80451192039c3ca8a55022e032c0c1804718b22f3451d828506be0bcc3c8404780ea227c52c8ab6808b22f40048833001a206c00b88af007e016c40c8075113e01140ef8a590b42011c2098a2308b614dc191405b81762942023c075113e29640048833007e1ae4023808512fa061a023cb55073e12542028bcd044101160048833117a005c457803f103201d435c81090a8a148c5b187751446011421c868b179a07a41428b5506ca0bcc5178201109d01161ad81090205005e03a889f0d720d6c0048833089613e44648017008a0394023833b13bd011e2a287750d720024419807511b629cc63281ad061a0a944e585eb14d62f341e88b54808b15143ba800910660d9412480ad049a265446d8c6518b206b437988f704762f3200bca59057d003613588bc801300240e4804511ca00343ff8017103600bc0238057949e22f2023c89f00120cfc43c8065072e232406d838b00ce03e43764045801a1ffc0228863002e206c023834f01a6087c45e404b94b2239a023c009039200343ff802f113e0e040048017103609cc02388e7079a012c335805b12a20daa025c34f002e206c00687ff005e227c02388e711b6034c45e82f7041622bc06780bd00120f341c085410dbe1b24025801f12a21ea45d8846c803f19bc074801e8097002400687ff070204dc4bc4047801a1ffc00b881b149e22f45318c0b0a6e022a022c3390011003600483390275002e00182ce8013025c0228017103612a400480b3001a025c02380b110f2223400b881b00160f7c07e819f033a232400188e70e122c7c057400d816223bc3c0400b801600240598097070202c414c81fd00e5002e00480b301ba025c1c0804700ae02c443c80f5111a005c40d811b0096047c0078c1d067607e44318a4b11ca2e2c48f85fd052e04aa004c0970702011c02b80b110f203d4446801710360024006800b03fa07e452588e50182014408580810a1e141460e844712b102064648003072e0204473410b812e011c0588879001207f40fc833b10c6223400b881b0182014452588e5070203d41f183df0652254414b81d1025a143c23288c90c3e000c1cb88e7121625f438388db15d217f2060c38105320f7c0e881288013025c1c080b1001201ce21283488013025c07a8837008e015c44680171036002452588e5021a01cc46487e50a1e042c282850311fa30744a18447057901ce00b881b111a2d440238057115e02c443c8a4b11ca025c1c080f509de000c1cb844511ce25f438487070d1a020414b828d00e6187c46d85d50c1d02064be8709032a101c04081230182139a039c3df05260a5c2d48072821b005c40d888d008e02c443c8a4b11ca025c07a8381025e143c4648003072e0bc4473405781ea025c0a9810d0166055c3ff838100ae25020abc153021a0cf409dc13b10c5054e04b801710360cec4318153070212a20a9c0f503f2226c46d833b10c6005c40d81fd012e1df43ff8057131612c2086c0b1012e29a41a44047821a011a09dc0170efa206a086c097021a011209bc04b0439043644680f5012e005c40d834f018a1ffc1c081bf01ba043452c89a311cd043604b80f5069e005c40d80c50ffe251c1c0821d14f206fa07ac10d01ea218a099c5130b990436534809681ef324c42540f5917a005c3214047802e206c04b88790092011c3ff40b1812e01243ff80171036011e19b8046815f292c4724097913e005c04b80af022221e2057c02f104d025e44f802f10c6005c40d888d012e239c1d38433141a1ffa04bc09711ca00bc4318273084a0dc409b4097805e218c3f388d3117a01d421987fe802f02c400b804594d2218a00bc04511ca005c00dcac703d5005e02288e500361ffc1f18017062a2db200bc01b0ffe005c47386b302a6025c43c83b7083602bc1a6409787c6006c3ff801711ce0114472817111b6242c4a8884b0d662c2404b8ba711be1f0c1a688bd03fe1c042bc872d021a02145ee84eb09ce098c07b829b004e0bd2022c01b0ffe005c473809702a604ec5b0888d008a0d345dd8a630a6e02bc099887910962e6408640af869e02e406483b7015e06143af8726808b025c09d8b61111a03d41f1815303be01144a88408827703d445e80170db2006c3ff80970e2e15b40ef8157111a0cfc0ba887902860f7c09d83fe82af005c36c871703be03d445e856d11ce025c0a98045021a21e40ba8145826a02ba086c3e3109625443d983fe81eb)) (q (ReplayFast.packedGroup 6 0x8c638188e681e71afc079422d8c6e1142104c6c5041108ae1de845c83a719d40e942298d6e2b7a112c6bb0da1088e360860e84431b1c37d414f8012053a027c375009d087e4ab8230843b0ddc133421b80122a02107c0090b01026e04d849c8417071444a420981ce0d92103c51909d9080600e886283f71bac374828b140502a608080a8823715d408d41f5958e1baa0f8c7fb0efa21620f5c5a111cd00ae06280cd0056206a0a6cc250299078628c855d09cd05ee0bd881a83bf02bc08841db83f6197a0eccac7078d02ae52780d9069e0d344b688f5092e153c05541d19196000c43d41c98ace206a0e3c12b09d107161f181bf800e02520ddc565103506ce114834e835b0edc3f541a988560cd20cec0c50337059409841338b3604ca063c0c7018a21620b8c17110c5064e42c890b117104160c98131020906664288c030699062e0038863005e062a0c3c879072e2322000c0f30002061c37b89dc832f18cc0974195805e218a0c5c86311ca05bc45e41878762316c34986ab02a21bfa0c2c1010d7e21420c1c101166d026604c887882fb000c416417181a635d20b6c203049a0d445ae885e82d310ac23941658ada206a030c6b900c104de50d8975063204da0b0c1df103501fe359828880a701fc029411f813a047a0aec1bb0522003a0abc317193d054e3788716806718b412a86b90065053636682a715c104f6108866b13cd03b631982a104aa0b5a074c0ed17a203a400f8bb6827723d4366896d04a20d3209cc20d15c504de3a88378825f0024419412d867a01e4007412b845609e2094c4cf000d048e4a7884a823f08d4425402b858a00aa08ecc351095046e26b884a822333c4425410d858a0912085c8471095040e4a6884a81fb28a442540f991e2212a07ac99f1095037e116884a81b70e6442540d78cae212a034c0691095034615a884a81970b7442540c185c2212a05fc2d9109502f6193884a81770b1434440b185c6212a057c677109502b6162868680d701ac425409d8656212a04bc2eb10950246174884a80db01b4425408f8cfe212a046c2e710950206176884a80f308f442540458482212a006c32f1095001e00680070089018601e89dd04f60eac34b404591ca0114012889e80bb0dcc46840458ffe23940048833008a236c53989a90051016e01487fe808b2b543ff4029811e212a012c33700330ce4009c21b10f1001e45e801d003200343ff80091066001c012889f15aa2674473833710f2004c4648339111a1b4c34889a308c2161406e899b0c8d009602286ed0a6e1d8c1b988790d72023c44f800910660ce44468c9d074227bc06b4007917a007400687ff001220cc012867d1592023c44f800711ce1d8c1b988790d720cf449480110672223408883a10ace01ac1b1817b01ba0694092813d07d6232418f88ed0e350096330800d0ffe00244258045113e2b541be89ff0672223402d81d90fa60cec1238029004a05cc4f6812880b70024419800d0ffe2b5446d821114e622f400e881b0a8e279402d805d1666072c2fa8419017e105c19b88ff027221e41d9839080b7136c3578168808b212c0048833006f0ce444683370089007600c800d0ffe22f400e889f006e01e44734045935a21e201bc7e7001220cc00e889f0dd21bac08e86610a6e280c2af881b0cea196449c88d714e6242438289a1042223242c28a11066e21cc14080d1064221e200ec00910662b541be8ac7063a251c46d833d0dd21024330801d148a2c444be808d1406212c5ad8659115e24244ab809c803b0c741be8ac7128e102418086e900121bac501867906720ccc19b88028037019443c4019866e020443c400d917a0034472801b003a2cbc46d8009106601d444f8109002e212c4a78ac7072e00dc00c888d091a206a00ec00910661ad43168075113e1754632833710f2095400b80ad190a081447f801d11ce2c844ce819b04ea27bc5a0881b0e5a031c59d401d801220cc40286808037002441988bd001a239419b887900b629cc46d8c6500c201d444f809700361ba456383f9003a024457382111036212c62e892a803b002441988bd001a239419b887900ea227c00d86e9158e1ae402d8a73133a239c46d8c6504b21bb429b8775008a03741cb88c902121ab435780ad040a1c8c00e85851336148c281401b801220cc45e833710f21ae402d8a7311b631943308b3300361abc26184c70bde17b446488ff0822135426887b9115e2f2c0a680dd0a0a1424288858515a20d4a00dc009106622f400688e500b6236c030801b0422212c46b80af0dd609d4677855e815f239445e8075113e04240048833158e0fec37280df15ce1f6440d401b801220cc45e800d11ca016c53988db00c201d444f810900360fec372833901bd006e19b88790d72002441986610bea105c0568b3318ca01d444f86eb0a6e1dd426d8b270d36031c292881b11ae0ce400d808b111a08ec4f78740815b00244198c6500ea227c2f885ef0822105c330899d0dd21bb404888e7158e14dc263825914d62bac5aa82f3109e072c332409786ae0182048c075113e0024419899d0dd21bb44738ac70a6e09643ba84db14d62f345ae804480b722f400688e5066e21e435c8075001220cc49583390022090c44688af103200fc4f78b4100b609345578aad10962c844a7405b8012) (ReplayFast.packedGroup 6 0x227a01ac33b09ce13ac28d812102f604b40924025814200d4012804b11a6014c00e80ac80a7012c2018053047a170437540ad804a012c14b81e701421024012811500190286004802501420dbc01a80250096234c0c182a111b605c40c940a38dd231ac0cb40a1814600d4012804b014225cc375856f032e1ba2051c035004a012c05086eb0abe028c422823c8147012c11d85c101d5028601a80250096234c050801d070d028601a80250096234c1f888db06fa060c05080a30266144c14f8aa30332053c15940a3830600941be8199004a0a5c02580a1043e111401a864703060df446983f1073e236c0a786190d1a07cc051825d051e029424d80ac8143060c012837d006a012c469839f11b616140f582310dd609740cc80a11179053e45e814f0401060e0128035009607ea051c445030622f41b08a4f0492208401e861e8143060c0508361172a293c12484391042277431040a1905a241c42d4053880610040ea80a0806b23940978053034200d446d8211069a209a01ac02511b6012c01a824111b616140f58a8d0c6621e446480e709ee1abc339403580960e7c0ac8297056a18cc43c890b144e218c46480070a1600d405142b582b207ac1cf870f10f106860978053004a012c0d0829300a6068419b886311b6009402981a10096056411d8635020e085457141a191b6009402581a10482012c11d8635080a17142e0890710c6139c00341a191b6009443c8297010a06841cf863307c61ae44468b4113de213c5a68b5484df001c43140538ffe0094029807d10f105de10e834104dd041e0b0840480a72394097817700a61ffc46d82bf12161464012894706b6012c43182b5067a27d411d81eb020d0afe00382ae80a705dc3ff88db004a0a5c485835b057e218c19e8052857f0a5c335804b117a2d6c45784bb031621f215ec485057707cc4b94177804a09fc3ff804b128e0df40bb42b5847a173434685690aba00f4159c1f309090abe0c788da855b12ec43e42ab800e09fe46d812f031f241c431407d8096251c1bb81590805014e4a3851913ea01f4029818f020d0416285810482b7039c0ad8a54820b07ac14681050b99081e1bb827e804b04bc44f82a511b606fc0f08633004a28242b5838f040e198446b840b042217d2012c8e5113e009404a42698aaa09a2152c0750ffd0a8612e86ea8357146415541a5899e06fa0b9c17300d625e20bbc409080608dc31a4143813a0dd41ff40bf828602fa080cb6b0785002e47080c50202002c2a38ae706a228c458683ae81970334267810915a2084c10184690e5a28dc47f81a510fe20ea043c14b051205dc4b280cb073901ee043807b035504ce2af894702650a3e12e86ee80a7146c029422b979a0a14115884e85070aac0b284eb0a2e0a82036c24b00da05ea13fc32d039e077431a82c683af077404141c3829205e208cc6e90dd631ac145827481e316542c981e50e6219a44c48118802b18b412a8c89002a03c421e86130bba2c92078c7a70eb603c20dac1b7124d004641a86b9036a039410a801112562192072c03f01c203940738283045a10545e641b581ce232c06e88b101da0a3a008c011042a08144328339145e27bc4474195906a18cc62c803901ba039c0708195036a0a0a0cac0e701ba0d7412a84df0f4206520dac8350c66081419c872f111e1e9c026819591960a3c2208c69116101e60f5824080eb01e4152807504fd01e6084819506760cf4007807907c6075a03ac3e300ea082c0e181b4854b0f8c03a820b0212065419d833d09d609e40eb427f943604ba0ebc00905f1065e32c80ac82d307cc0ed862082bb05a40ae40ff9716075a016c19511ca03fc3508197038a00b467d88d309d6139c09085c902f500b60e28cfb120a1ffc37681c519f613ac27387e9024210dc0bd802d024b04941ac41978d4223940e28339163a15ac27385190c4e1ffa07fc00901fd04fe67d8a3e81ff239413f81c502c619842b5851711b604fc1f182f909da065c07f427f91ca04fc3ff83e3038609fc4938537055d09fe09f87ff038a0f8c13f8af9056109fe0e282a504fe0ce4442427f8a1a139c548827e854b236c09f81c511920f8c28682a483c72f6c097413f827e0ab40f181c507c60cdc411831914260ac667d82af962a1baa09fc1c50a3604fa156c1e3075a26841f341e3838a146c5c583e309ce078c2ba848505162c5437442a585f213a40ff82a48557059427342a58816252a150c12102f506d60da8164853f07ac12141b983d606e214cc835007a21ea14bc237046a020a149c1590481067e286819e84ff0a3c13f85ca851b142c0f58502851301a40bb424580d205ea05fc177017e0e7209ec16509d900d629b813c80430b9449d803500422b3a0cfc28f0b96067c5c582448503141413fc19f048909ee0f982430c4207ac222427583921212135c3d90286068a133c09b02f505ce0b9881a82ef05dc40d417982f2206a0bac175103509762b9881a84af15c440d42518ac2206a0e7c1cf103501a6034881a80d701ac40d41dd83ba206a036c06d1035092e2bb881a848f15ec40d414b8296206a0a1c143103505060a0881a82d705ac40d41498292206a0a3c1471035091637885ac84871c1447342418e12239a11ec70b11cd08ee2d288e6847316a4473423787ae239a11ac3d511cd)))) (q (q (ReplayFast.packedGroup 6 0x1a0201bc011067a0cec00781df1266064c099402d87c6133c43c8037103222bc0168681003600fc5b182a711ea05345dd8bd10cde0082016c339150e00b201bc01112aa00d633088f500cd00b6008823f07e624aa014c03f01ce12240618117034e014a012c15b14c500760af88208037178c008c011003a009401a8c0b00590046155812d003a0094045801110aa006c58a82c0803700d400e803714963602008c011011600a44314011802212a401a4011904e02fc45e87ff025e0044431801b00be21e401286b3003a236c12c8003006a06dc01f811701ba27f405b878b0c66022c464822b1a3a31a42c28b7c80bf21e400e8025000600740cf80248023007401286b311b600d405f808b00be22fc40088a110f621940db80f7106a0964319878b022602dc0ca8bcd00220d9202fc01d004a302c01ac0bf006a082c00e80250562017c01a8037025e009446d801d16ee2eb46868c4c80bf00d444f4037804a00b44504035817e22f401a833700ee33ec097807f11b6086c0708862806b01dc36c8035017e007401288db0d6604bc319805f10de00dc5fe8215145a05b402d8cb318b229ac54587c506160d7420d855a806f02fc01b40e197422f7a02fc05f00ee022c67d8025006a236c097863310f204640c38691134604fc275858501ba22bc2058509007e330a02fc3e300be01da03fc07719f6290203bc8e500ee01fc41340778556239403b812e80ff236c03f802480ef21e401286b3006a236c00e8633000601dc12a862901da0b5c64281e90d1e0694102853b0a9223da03bc03501c6009435988db003a0964319808b076e1c7455689a30d2227bc20d824d01c2162403b86630bae1c9c10b85ee81c7223401a810904e6022c07185370349038e1f180d901c6019c04840e382f605d40c1806b028e24a41c34091839e077431a89650106038c0728090806b02fc01a87ff01fe22f201ac035038e200401288db066e01fc3f841c78116007401281c382a6081a01ac03505561ffc07fccfb0116008c0bd88b719f6146c07f4035806a04ba0d0c1bb09d500d601a87fe8307060c1ff403591b6022c01a8029120e219201ac1a10556341c04581a50a6e139c01a8d58834b298c01241a1803a0094001887881e3133c13740bf899e0aaa01dc0bf0c6900de0038858803b00dc45e803b01e205840978025006e0714045801d0db21b1c0c5826f031f02ac06b414f8316001200ec8e5031e03c40b0808b006e236c563801d04ba09dc107866111ae21cc4578957029e17320c7c8db025e00dc3ff88e516b20802078c037117a00dc00388d8807706fc01bc03b011600dc0b280f1006a0252078c2a501e100de01b812f0076068428c87ff113e00940c788da8343009443a8036831f28345fd82690a822d945bb8ba281e300ec44f4037806e00ee09788db011600ec28c818f06fa0cf40e3835880770684078803b0a2e09fc5c4833b09ce14dc007896d068e223201dc12d104e1ffc43c81a50a1609fc09788db004a068435983390076150440289ef0e3a09a45fd87aa8077220401d8884834b009443a81a181162394563856b16d608ca078c161050500ee07880e711b6009435986c714c62fec134854102b61ef4448803b03ca0fd459a82fd06bd03c607388db004a1acc31886c70baa10ec4248223055213ec12d868f01e10666071830e830709144b240a394ee0a0427f40a18106038c1ce408b8146022c04b8025005a227c003829511c9022e0518097000e133c46d812f0422086c01288e503421ffc0458183036e0664597802511b604bc3ff80030142067e464819f115d060e097800719f60cdc43c800304b2232409f8183115d0686012802d113e025c003837d067a0cdc19d835910f209e4001887709d1066646d8211036e009429e878b0c66072c481894b0cda1eb457b81e913fa093c5e04197809a223a0c1c03f045a2862090c409080207744b2409781d6218a042c8e5010309740fa405f99f6017a02dc6b302da25140f74037804a00b444f4025804a048413f8037008315344b68680806f09fc597805b025e236c3198121006e010413f86b906760ce444686cd009a27bc5a0808503060d64495806b032e198404b808107f202f415d82c2832f1b740904193849610bc2754183808209fc0b8c33d0fc102161f1839f052e0d8c1b0808501c22f344278b4c82d706ec0a7c53302e9016e020827f00b600da072c16b073902c6058800d01ca18d2099c1bb090904b646d8907025d049606b816f12da0362089c63304e62b440088112824304844728125000d04ae0f9861a824304844728125808200dc58f82c08243048443188db025e085413e88bc8243239401b8b1f0082046208ac2750dd5010602080a391b626ac0974041825e09cc08a8041006e00944728007163e1ba43758b6b014623f419b8973048608dc11a85ab03a607f4136411b839e075a024c82b009221ba075c90d025d039614b81cf080502c6200840903ba0a5a029c79106c5010601b88db025e08440208d6511c9010658f86e90cc226e201bc009025e01040298037113d014e44f8053004a0694105804101620cdc43c8c9d0d0102c608d8cfb006a13ac37682f9051602c409581c30909010644f8041004902b603a889e814318cc01f80e5022d014e09788e5055e0cdc15780198032) (q (ReplayFast.packedGroup 6 0x16a046c1ff18f501c60398195030603fc007819303fe0234047834d00e1023e05f8019052234a409a408d811a1fcc4e88850811b0bec1a3885313a21fd2043c019037d0046008802e810700640034073803222f2023c8e50032011a035c01904dd019e0a5808703ba073c4b280a080832a4c08787fa8063302c45f8801106a283c458402f82b6110c093815e8033006419b8097006100a61a08343010500660208019005e01ac03380770052111403988fd005201cc046811709d502362b1802c810707bc007407381da05a2020c019005e059c0208019162a0402035c02f0a1e04644958067812a010600c814d00320a54018802f0082017c0758070808300240208031005e143c02f8067121a208c0d6882480cf21440d6885280830f8c1c58067003201040c386e880b305f44114041805e143c08c89788063006403980310032043404a4031803200c40868131030a01041a6834f10f22694446404183ae042a018c10d10c5006600c803100820164017807d01762394020805900320564017833f025e22343668a490322008c045814501f9014613d815b0255010605d88e500320d2c02c8095005e014404185190096251c03580f5008101ae5a5855d0b990106035802f069a07fc0f08040810704bc5dd8083069e2234525813a81070f8c1c5815c80d701dc0174051805e0e040ca80f703ca027407182a3053601441328261052e020c488800f016a02cc11c81a280b3239400c80eb03ee03a4046402f822200bc44f806b029a1ffc05d801900b203a404780af0efa01641a08343090a003c0dd81ee80d7016403587ff00e604440f4816b02090446413805880e70d040eb8111124501ae3ff801900b201ac47281f70d8e0d6c0e98ba7028a22bc0978073041a024c39283550626032412f406b803200bc0b88059113e1df40b2806a82e31ffc00c81710d4623920b8c8e5003200bc01a805901d304444c740ad921a20d202cc0e900b202b43ff416b8116056c0cf81a5158502b6056814d963e0402098cb1f024504360eb81111255016602c88e481d30534074833d026103a60468009029a03a40ff810d069a1fc2086c10d03f209e42758cfb025e04e609c8862829b1ffc046814d067a0cec00780c303de04b447e414d8012053404680e910c60416017890d00570d3c015882881d303a40b881ff0ffe0414431416399f60752082c35103aa031467d40e983ae058c0eb809b10f2075c088892b10c6000c0ea87ff0a6e138c67d80c5036e1f2446440a78c6e1eba02cc6d9003203ac02c80a7003202340f2834b070e0d2c04a80dd809612a4058405980b202ee075801880b3029c00c808d069602541a584a9009605340b280b1020a0e1c222819501ee0164554861e814f037400c89c1003205ac1a6890d021e08645dd87ef01d2065407b80a7001e02ec595416b87c612a4097834f177604ec0aec88d00ce042e0888978811b0064046803081bb00c400c408d811a239205dc1950326039432c80dd0175023643c808d0216052628c8874828b2064097410b821602320a0c5370fc9042e00186c70dbe14dc3f288c881c7039407c811681a3008c0dd80d10fca05d40a28884811b023447240d1829605ac29a408d8032270404680191362198405b890d038d0236472808d13820062046c019095202341a280c190f206cc446408d80320d2c0ae8009070e0304311810b0816030c071800f014e016c0b2816102ea05ec0a4814100d2045c31a808301a2023202dc12f10f222bc3ff803f184a016a085c3e3006a026a060c0f9016e039408b80c3001e06ec0a4817502f205840e781dd0182054c041830908010166085819501f2045c04e80f7037605240ba81cf03ba01640418265053905760e9808f015e022c24281b918160682010c53703690066413801880230574008401b80360082080c01b0201077e0ef801083b3076400841a9835200420f7c933002107a64c9801083cf1f3c0084045808a00420f2c36d0021047e08f801081bf037c00841d7960a0042091c12300210446088801083ab2aac008410b8216004208ec11d0021074e4aa8010839730b40084191832200420e3c983002106e61438010834f006c50a41a58cf600420cfc65b002106564638010832727dc008418392e200420afc9bf0021056e31c8010829b23ac008414789ca004207ac0f5002104fe00d88a681f303e40084135856e0042099cc3d002104c64928010825b13f4008411999fe004208bc9c50021044e00d87a881ff297400840f793860042057c0af002103b633a801081cb17fc00840e38bee0042070c01b0839023e047801081bb10b400840c38862004205fc5fb002102de2fe801081371804008408b884e004203fc63f002101ae0b0804f82f601ac4c74025809e004200cc8e510c6009400c407785ee0042012c863004a1ffc02fcad50021010600886010bfa27140b4861704f5009601288e4805b0044499892a804b009400c88628053004446389c3125500960978863005a0044020899907c6009419c8879103222bc44686b9007e27bc01488c903720a3421c80dd0552030a012c879008200444cc8a630a6e04c445788c9007e0092016c02d002205940b0817b0262266443c805f0096026c46480a5144e2d2c1cf84eb0576271202fc16502c205d409a86c713ae) (ReplayFast.packedGroup 6 0xa540084007804200cc003814d002100ce010800700420cdc00b4021802200840388131025e04e43ff402f898608945418d1e804300843ff801110c603ac45e80cd03ae075429b89d109c207fc205809a804300440f388c90ffe218c07581630042075200bc1e7013100464728039005600e401780170022010445e88631192154c6004017802e255c099402f807200440198ca5005d00e601c8011095209ba020c017009614440f589bb052e01e201dc3bb117900e600b85170265005e00b88e4805f146c0a34017802e00ac008802f0067015c137402f811615343718661013607fc1a68862805701dc003401791ca002c015801706d21ffc19b8011036e15341f18a4b173a2324493858f001621e4097803d01ce325c62c82ff00a500ae1138010802f079c003801103ce00aa008c01700be23940088017005e00cc5498862806722f44ab8032805f002c0088017025e18b44ab816107c601dc0178377117a218c06b83110c6a087407d8d6e805f21e4008801700ee04bc4ab802703160292013c00b100a218c02388bc802f00440138017000d009e4728011025e00bc431820d0ffe2744013403382ca051a017c161002e218c013800587c605bc0508004804f22f400bc08b0a2e04f2008c01100be025c00b401d8a2a2d4a00bc011003a005c472401d8016004408f802306ee081c0a9815907fe02f40bb8634802f005c2a2811f00460f8c00e8125004d0076011801707c60284431401780ee22f2008c0110252239400e80eb0022005c50f8852803b007400b801111ca00bc225854501e220ec4b687f5104a03344e88bff18be07b4109820316e60382017c07f013a07941ba829b00aa098c53a811b02850076005801700220f8c004801d10f6065c41a401d8a8a009c4b688690fea00644124017867e0074008800b001200bc019880110f6005c41a40338a8a007a017c00b10a21fc400b8820803b0cfc4728011003a0e1c01983e302de028401780f5012100ce0058011003a0e1c22588510fe2208401e868d007200ec0ff80328073002c01c81fd04e100ee267808f01ea00ec2be849f013500e60ee81cf0236259431a8198805f019c048803a803b079403f805a8023004445e401980161ad4316894502da095401e89dd188e321404f8189145e1c8c47f803903821e3414284a50d1e0f02008c01111ca0cdc534808b09d614dc0f3834b067225b4005801d10d21fd41e488848023004400c88e4803f24341a786e30dbe1fbc05c80c9003d0066431808b0322347a008c00b00120044400887b106a095410481e71195004600480190021009e005885110420134429401983ce0064012c10f121a1fba00cc00b10a21fc441083c910b5004600480190021003e1a381df001d0066045819107c60572008c00b10a21fc4410825503ce2144104885a8017020c00c81bf002200940058027003200bc1ad8863149e2434024402f83ae075429b886300e6034c270840b1536026a013c09700220094005802f004602040ea8343048e037c0eb801106ee0064013809b0a3e222c21a4025810e009400c802b8ffe031c1a78862804b002c0088019038a010402280190ffe22f4012851d104d0096012802b104101163ff801903aa14dc0e4824706860d0445e800f008a1214096840b10c6033427040418022002c017c09703ae06a44c7400b8106021c00580ab10c5002e005801110c6239400c802f152622f2017c019117a0f8c0b78023009d002e04388e5044e004400581590032218c020804b057602bc034802f117901a6025801101660a4a020c863003201044318073006315144b680468017002c47283bb00e5002e043800b02c20044012803100d2218c00c88e5038a05bc00288df0fdd01a600c88bf10563294002403180e623940b08019038a218c54980a0801700640088087001601a4012803080d322b40348019010e0044012805080d30cfc008400b810e00640088025001600640088087004a0cfc0288b7b00d1014645f8bbb00a1002e0f88c0b10ca200441a89d10426002a034c15b0d6621944008835111e033436981cd1612232c1a880cb0e6e0ee453d4051917e2164415888302760d3a01dc10300760ffc4b2806901b60a22008c01100a202c400c80eb04dd02c600c81bf00d72b1c0914051810601ac02880ab8032015a028c08700d602ac00480eb00a102be1288257090902960b0804b01661732028c01102c2012c058838700a202bc0598267014902ce0b0804b0476091431a8297020d0146128825701ea12140f981db00a102be4ab804b055a173443e8297169612e415e40ab803206fc04b801110c623941f18161003222f406b83e302de1b1c055812e814305bc06b803b801a259401d408f829605ca008c0870106004202dc0e5016e102c330854514ce28e2008c01100b60064046c86300ae01c658f8c6b0396045202dc8e510c601cc2a28a4f12da2a4c023c3e302de223406c80d70122019c07a4011803206fc00c8007008e004443180eb03ad00be3ff851d025d0046023802f10f2000c46480730022218c097890d0dda14dc079883b025e042401381ff008a0d4406a89d50709009e37486ed0032026c077849f086a047401383f907fa271c31a402f90f2000c464804700e201cc017814510c61bb402d840b011a026a02dc5371076))) (q (q (ReplayFast.packedGroup 5 0x58400480bd001a18d45b785a302aa09ac0a7400f8ffe00ec062888902a900261f1816101ae066c45e400390c604bc00088c9095221e40cd80268003000c000803280070004001800910c6003c4728a4b1a3d003e0ac80eb001604bc011800700de03f2004c00300020024431800b07c604bc43c834f007a311c4ee804d01262f94067818905fe23fc3c783c08013002c084800707c621e409788af028a0134623803d04aa277417f818900c60f043c8879318d212cc3e0843b07a5000e001886311ca043c3ff400380062364431803111c9000e0058003000e0f8c097827311ca22f422a8035017e030c4c7400387c621e443188e5025e1ffc005804d00310006000800301d603c2001c00b0002000c267800703ae0754004886308aa015c1238134800722b4000c8bd0002000c003801b115d000e0078863000e000c07581628023001c457400f8012003c45f8c0b00020cfc028400f8012000400780150016001c1bb844717e2004400b801b8016001c2238bf106ee1f5c4644017800e243441440158016001c1bb844717e2070c60588b10fae232a008c00b10ae1f5c42d400f90c6003c00480110a6e007c056401180520002007c00b00120004431800708aa1ffc097895b0efa0044290800f09cd00460058447005206ec05180f509c602fa007c00b0a6e1aec0038a631162232c60f803f08763554604892716ce19242c38693035e12bc00d4001917a0004431800901d6002c00381d511fa11544e080f8800704bc67487fe800300240088001001604244318c0b10f620d400182550151000600580110212002435d800707c6256c431800f117e2294437882b13ba095401e80010dee0efc1de868f0a7615240318c271275003e00586bb000e256c08483e3001e21ec0e880151069003e007890d14c6050402c400f80161aec003895b004604241f18879000606cc068800f104a221400ac1410001003e0368345001e1212008c0090022001c00a8c0b116220045c38834802b002c432882110a2215c3f8803d05722e743498d4a8023002c003895b10c60044458887b10020a6441a816d128a1a4c4ee8c4704aa28bc37b8d01101500461c3886310f2009400880bd0236054c08180c0802306cc44681530241001e0038021002201ac0758200800f001c0158007002a004403b808d00ee218c02b800b004622f400e802f11910056003801700220234084803900161ad4225887910c6000c097820d002a0d4201cc00b0d6a0424008844b07c6048c0ea818710c614dc43c812f117a13bc316803d009a1a4c000801515fe01ea00bc011002e00ce04b8130800f004400381d88043) (ReplayFast.packedGroup 4 0x16005862d0d6a00dc18c8a1b03622eec5e88bad06ce2af446a81370e6a001c005800912762e940ab825305fe00141c486150dbe010c29b833708761f94438400d838a0002004c7ff000f01d4000400580161aac366815107890006000889e80070254000c001066e21e4005812f00ca00060008003000a01f400080050006002c0258007088e22bc09788790016095401e868d001223240f5851309fd002600586b506c2265c1cf86af045e08f2002c8630952002c4318003000a001c000812f04e622bc3ff845501d6002c0ac804b020e0c4431a8725047607fc11e80f9060500160008003025e09cc1c38863121a0372001c001025e000c431890d0009000e001812f000205fc00586c70c5a1ad4003800910c626c42a08a63115e344c0d3813f0f96088437c843b031a165a004c6c70db2251c1f18863035622f40c5818e800704bc00180010ffe001409c80010109001603588e4800704bc431890d0016218c0038003025e18b436386b5000a26c436f85410926044c09f81a70452193411086f90ff20544689859509e6122439640058016218c0038003025e00040028165115e1ffc21d8ba1014d00160b080051179000e097800110c6000c1068355152623243ff819d1179000e005800310c61b640978001000e111c00888c9001e)) (q (ReplayFast.packedGroup 2 0x4003800f11ca04bc0018a1b17a22cbc00583190c5a0f9c0c0803d04aa25d414280890d2d003e472800900060ce402e80130001001e4728009029200160018005021a001c0f18000800f00140018cfb0059001647280090016000c0978001000a15340de8a4b14c61b7c50d8bad0d92017419c806110d1) (ReplayFast.packedGroup 0 0x34004800502ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478454 : (runProg 6 (evenMask 217) (s2478454,get4 s2478454 0) p2478454).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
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
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h56 h58 h60 h64 h74 h89 h94 h120 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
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
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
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
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2478454 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3958,(R u1 Z5 1),(R u1 Z5 1)⟩,Z865,(R Z1654 u94 94),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u71 Z330 71),Z4053,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z992 u28 28) u148 148),(R u101 Z1892 101),Z2799⟩,⟨Z538,(R u71 Z1163 71),(R Z2218 u105 105),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u7 Z713 7),Z1437,Z2380,Z3522⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3981,(R u1 Z44 1),(R u1 Z44 1)⟩,Z887,Z1749,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 Z368 71),Z4077,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1021,(R u101 Z1937 101),(R (R Z2856 u103 103) u120 120)⟩,⟨Z582,(R Z1205 u56 56),(R Z2274 u124 124),Z3318⟩,⟨(R u71 Z751 71),Z1554,Z2414,Z3644⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4008,(R Z162 u3 3),(R Z162 u3 3)⟩,Z909,(R (R (R Z1791 u3 3) u33 33) u39 39),(R (R Z2694 u120 120) u124 124)⟩,⟨⟨Z450,Z4139,Z450,Z450⟩,(R Z1074 u69 69),(R (R Z2061 u103 103) u120 120),(R u57 Z3013 57)⟩,⟨Z626,(R u121 (R u89 Z1276 89) 121),Z2339,Z3384⟩,⟨Z776,Z1577,Z2465,Z3743⟩⟩,⟨⟨⟨Z267,Z4029,Z267,Z267⟩,Z947,Z1851,Z2753⟩,⟨⟨Z496,(R (R Z4158 u56 56) u120 120),Z496,Z496⟩,Z1118,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R Z674 u142 142),(R (R (R Z1363 u25 25) u28 28) u155 155),Z2359,Z3446⟩,⟨Z801,Z1605,(R Z2511 u33 33),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3962,(R u65 Z21 65),(R u65 Z21 65)⟩,Z871,(R Z1658 u94 94),Z2606⟩,⟨⟨(R u7 Z339 7),Z4059,(R u7 Z339 7),(R u7 Z339 7)⟩,Z997,(R u37 Z1906 37),(R Z2803 u120 120)⟩,⟨Z546,(R u71 Z1172 71),(R (R Z2222 u105 105) u123 123),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u7 Z722 7),(R Z1445 u124 124),Z2385,Z3551⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3987,(R u65 Z67 65),(R u65 Z67 65)⟩,Z894,Z1753,Z2651⟩,⟨⟨(R u1 Z389 1),Z4107,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1028,(R u101 Z1941 101),(R u57 Z2921 57)⟩,⟨(R Z593 u74 74),Z1213,(R u37 Z2281 37),Z3323⟩,⟨Z761,Z1558,Z2424,Z3661⟩⟩,⟨⟨⟨Z179,Z4012,Z179,Z179⟩,Z917,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2700⟩,⟨⟨Z454,(R (R Z4143 u56 56) u120 120),Z454,Z454⟩,Z1083,(R u57 Z2076 57),(R u57 Z3110 57)⟩,⟨Z632,(R u89 Z1282 89),Z2343,Z3390⟩,⟨Z780,Z1581,Z2480,Z3752⟩⟩,⟨⟨⟨Z287,Z4034,Z287,Z287⟩,Z958,Z1858,Z2770⟩,⟨⟨Z505,Z4167,Z505,Z505⟩,(R Z1126 u94 94),(R (R (R Z2167 u74 74) u105 105) u122 122),(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨(R (R Z678 u30 30) u142 142),(R u89 Z1381 89),Z2366,Z3475⟩,⟨Z809,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2557,Z3866⟩⟩⟩,⟨⟨⟨⟨Z35,Z3971,Z35,Z35⟩,Z877,Z1726,(R Z2616 u179 179)⟩,⟨⟨(R u7 Z343 7),Z4064,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1007,(R u37 Z1911 37),Z2821⟩,⟨Z557,Z1182,Z2254,Z3294⟩,⟨(R u71 Z733 71),(R (R (R Z1470 u25 25) u30 30) u157 157),Z2392,Z3610⟩⟩,⟨⟨⟨Z141,Z3994,Z141,Z141⟩,Z901,Z1758,(R u60 Z2661 60)⟩,⟨⟨(R u65 Z424 65),Z4112,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1049 u5 5),Z2026,(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u185 185)⟩,⟨Z597,Z1225,(R u101 Z2311 101),Z3328⟩,⟨Z768,Z1563,Z2437,Z3668⟩⟩,⟨⟨⟨Z184,Z4017,Z184,Z184⟩,Z922,Z1831,(R u37 Z2712 37)⟩,⟨⟨Z458,Z4148,Z458,Z458⟩,(R (R Z1098 u30 30) u150 150),Z2122,(R u57 Z3117 57)⟩,⟨(R Z651 u69 69),(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),Z2347,Z3417⟩,⟨Z790,Z1585,Z2486,Z3756⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4042,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z967 u67 67),Z1866,(R Z2774 u56 56)⟩,⟨(R Z515 u3 3),(R u7 Z1135 7),Z2185,Z3211⟩,⟨Z693,Z1422,Z2370,Z3495⟩,⟨(R u1 Z823 1),Z1638,(R (R Z2565 u58 58) u178 178),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3975,(R u1 Z39 1),(R u1 Z39 1)⟩,Z881,Z1732,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u71 Z363 71),Z4072,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1017,(R u101 Z1933 101),Z2843⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1193,Z2262,(R (R Z3312 u120 120) u124 124)⟩,⟨(R u71 Z745 71),Z1487,(R Z2408 u39 39),Z3633⟩⟩,⟨⟨⟨Z158,Z4000,Z158,Z158⟩,Z905,Z1765,Z2676⟩,⟨⟨Z443,Z4134,Z443,Z443⟩,Z1058,Z2048,(R u60 (R u57 Z3003 57) 60)⟩,⟨Z605,(R u121 (R u89 Z1268 89) 121),Z2330,Z3372⟩,⟨Z772,Z1568,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3691⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4025,(R Z189 u67 67),(R Z189 u67 67)⟩,Z932,(R (R Z1843 u44 44) u164 164),(R u101 Z2729 101)⟩,⟨⟨Z462,Z4153,Z462,Z462⟩,Z1105,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3158⟩,⟨Z663,(R (R (R Z1340 u74 74) u94 94) u122 122),Z2353,Z3427⟩,⟨Z796,Z1591,(R u57 Z2497 57),Z3810⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z4046 u56 56) u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,Z976,(R u37 Z1876 37),Z2788⟩,⟨Z523,(R u7 Z1145 7),(R (R Z2194 u44 44) u171 171),(R (R Z3232 u64 64) u191 191)⟩,⟨(R (R Z703 u74 74) u94 94),Z1428,Z2374,Z3503⟩,⟨(R u89 (R u65 Z845 65) 89),Z1650,Z2586,Z3948⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3959,(R u1 Z6 1),(R u1 Z6 1)⟩,Z866,(R Z1655 u94 94),(R Z2593 u122 122)⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4056,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R (R Z994 u28 28) u148 148),(R u101 Z1901 101),(R Z2800 u120 120)⟩,⟨(R Z540 u67 67),(R u71 Z1165 71),(R (R Z2219 u105 105) u123 123),Z3257⟩,⟨(R u7 Z714 7),(R Z1442 u124 124),Z2381,Z3524⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3982,(R u1 Z45 1),(R u1 Z45 1)⟩,Z889,Z1750,Z2647⟩,⟨⟨(R u71 Z369 71),Z4078,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1022,(R u101 Z1938 101),(R (R Z2857 u103 103) u120 120)⟩,⟨Z590,(R Z1206 u56 56),(R Z2275 u124 124),Z3319⟩,⟨Z754,Z1555,Z2415,Z3645⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4009,(R Z163 u3 3),(R Z163 u3 3)⟩,Z910,Z1799,(R (R Z2695 u120 120) u124 124)⟩,⟨⟨Z451,Z4140,Z451,Z451⟩,(R Z1075 u69 69),(R u57 Z2067 57),(R u57 Z3014 57)⟩,⟨Z628,(R u121 (R u89 Z1277 89) 121),Z2340,Z3385⟩,⟨Z777,Z1578,Z2467,Z3746⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z4030 u56 56) u120 120),(R Z269 u5 5),(R Z269 u5 5)⟩,Z948,Z1852,Z2758⟩,⟨⟨Z497,Z4160,Z497,Z497⟩,Z1121,Z2154,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R (R Z675 u30 30) u142 142),(R (R (R Z1364 u25 25) u28 28) u155 155),Z2361,Z3449⟩,⟨Z802,Z1606,Z2541,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3963,(R u65 Z22 65),(R u65 Z22 65)⟩,Z873,Z1712,Z2607⟩,⟨⟨(R u7 Z340 7),Z4060,(R u7 Z340 7),(R u7 Z340 7)⟩,Z999,(R u37 Z1907 37),(R Z2805 u120 120)⟩,⟨Z547,(R u71 Z1174 71),Z2250,(R Z3262 u123 123)⟩,⟨(R u7 Z723 7),Z1447,Z2386,Z3606⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3990,(R u65 Z68 65),(R u65 Z68 65)⟩,Z895,Z1754,(R u60 Z2655 60)⟩,⟨⟨(R u1 Z392 1),Z4108,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1034,Z1957,(R u57 Z2923 57)⟩,⟨(R Z594 u74 74),Z1219,(R u37 Z2285 37),Z3324⟩,⟨Z762,Z1559,(R Z2430 u103 103),Z3663⟩⟩,⟨⟨⟨Z181,(R (R Z4013 u56 56) u120 120),Z181,Z181⟩,Z918,Z1818,(R u37 Z2703 37)⟩,⟨⟨Z455,Z4145,Z455,Z455⟩,Z1088,(R u57 Z2080 57),(R u57 Z3111 57)⟩,⟨Z635,Z1288,Z2344,Z3412⟩,⟨Z782,Z1582,Z2482,Z3753⟩⟩,⟨⟨⟨Z290,Z4035,Z290,Z290⟩,Z961,Z1861,Z2771⟩,⟨Z509,(R Z1127 u94 94),(R (R (R Z2168 u74 74) u105 105) u122 122),(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨Z680,Z1384,Z2367,Z3488⟩,⟨(R u1 Z814 1),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2560,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3972,(R u1 Z36 1),(R u1 Z36 1)⟩,Z878,Z1727,(R Z2618 u179 179)⟩,⟨⟨(R u7 Z344 7),Z4067,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1008,(R u37 Z1913 37),Z2824⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1183,Z2256,Z3300⟩,⟨(R u71 Z736 71),(R (R (R Z1472 u25 25) u30 30) u157 157),Z2394,Z3611⟩⟩,⟨⟨⟨Z155,(R (R Z3995 u56 56) u120 120),Z155,Z155⟩,Z902,(R Z1759 u97 97),(R u60 Z2662 60)⟩,⟨⟨(R u89 (R u65 Z427 65) 89),Z4113,(R u89 (R u65 Z427 65) 89),(R u89 (R u65 Z427 65) 89)⟩,Z1051,Z2029,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R Z598 u74 74),(R Z1231 u120 120),(R u101 Z2317 101),Z3351⟩,⟨Z769,Z1564,Z2439,Z3670⟩⟩,⟨⟨⟨Z185,Z4018,Z185,Z185⟩,Z924,(R (R Z1839 u44 44) u164 164),(R u37 Z2714 37)⟩,⟨⟨Z459,(R (R Z4149 u56 56) u120 120),Z459,Z459⟩,(R (R Z1100 u30 30) u150 150),Z2124,(R u57 Z3118 57)⟩,⟨Z652,(R (R (R (R Z1313 u25 25) u30 30) u58 58) u154 154),Z2348,Z3420⟩,⟨Z791,Z1586,Z2487,Z3757⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4043,(R Z297 u69 69),(R Z297 u69 69)⟩,Z970,Z1868,(R Z2776 u56 56)⟩,⟨(R Z519 u3 3),(R u7 Z1137 7),Z2188,Z3225⟩,⟨(R (R Z699 u74 74) u94 94),Z1423,Z2371,Z3498⟩,⟨(R (R Z833 u25 25) u145 145),Z1639,(R (R Z2566 u58 58) u178 178),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z3976 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,Z882,(R Z1734 u33 33),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u71 Z364 71),Z4073,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1018,(R u101 Z1934 101),Z2850⟩,⟨Z577,Z1194,Z2264,(R (R Z3315 u120 120) u124 124)⟩,⟨(R u71 Z746 71),(R u89 Z1490 89),Z2409,Z3635⟩⟩,⟨⟨⟨Z159,Z4001,Z159,Z159⟩,Z906,Z1773,Z2677⟩,⟨⟨Z444,Z4135,Z444,Z444⟩,Z1064,Z2055,(R u57 Z3010 57)⟩,⟨Z609,(R u121 (R u89 Z1270 89) 121),Z2332,Z3373⟩,⟨Z773,Z1569,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3696⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4026,(R Z190 u67 67),(R Z190 u67 67)⟩,Z935,(R (R Z1844 u44 44) u164 164),(R u101 Z2736 101)⟩,⟨⟨Z464,(R (R Z4154 u56 56) u120 120),Z464,Z464⟩,Z1106,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z665,Z1341,Z2354,Z3430⟩,⟨Z797,Z1592,(R u57 Z2499 57),Z3816⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z4048,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z982,(R u37 Z1885 37),Z2796⟩,⟨Z525,(R u7 Z1146 7),(R (R Z2195 u44 44) u171 171),(R (R Z3233 u64 64) u191 191)⟩,⟨(R (R Z704 u74 74) u94 94),Z1431,Z2375,Z3505⟩,⟨(R u65 Z849 65),Z1651,(R (R Z2588 u113 113) u122 122),Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3960,(R u1 Z15 1),(R u1 Z15 1)⟩,Z868,(R Z1656 u94 94),Z2594⟩,⟨⟨Z334,Z4057,Z334,Z334⟩,(R (R Z995 u28 28) u148 148),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R Z2801 u120 120)⟩,⟨(R Z544 u67 67),(R u71 Z1167 71),(R (R Z2220 u105 105) u123 123),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u7 Z716 7),(R Z1443 u124 124),Z2382,Z3545⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3983,(R u65 Z64 65),(R u65 Z64 65)⟩,Z891,Z1751,(R u60 Z2649 60)⟩,⟨⟨Z386,Z4105,Z386,Z386⟩,Z1023,(R u101 Z1939 101),(R u57 Z2919 57)⟩,⟨Z591,Z1209,Z2276,Z3321⟩,⟨Z758,Z1556,Z2418,Z3647⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4010,(R Z164 u3 3),(R Z164 u3 3)⟩,Z911,(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R Z2698 u120 120) u124 124)⟩,⟨⟨Z452,Z4141,Z452,Z452⟩,Z1076,(R u57 Z2070 57),(R u57 Z3015 57)⟩,⟨Z629,(R u121 (R u89 Z1279 89) 121),Z2341,Z3386⟩,⟨Z778,Z1579,Z2468,Z3749⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4032,(R Z270 u5 5),(R Z270 u5 5)⟩,Z950,Z1853,Z2760⟩,⟨⟨Z499,(R (R Z4163 u56 56) u120 120),Z499,Z499⟩,(R Z1123 u94 94),(R (R Z2164 u105 105) u122 122),Z3198⟩,⟨(R (R Z676 u30 30) u142 142),(R (R (R Z1365 u25 25) u28 28) u155 155),Z2362,Z3469⟩,⟨Z803,Z1614,Z2547,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3965,(R u65 Z31 65),(R u65 Z31 65)⟩,Z875,Z1723,Z2613⟩,⟨⟨(R u7 Z341 7),(R (R Z4061 u56 56) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1002,(R u37 Z1909 37),Z2806⟩,⟨Z548,(R u71 Z1175 71),Z2251,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u7 Z725 7),Z1463,Z2388,Z3608⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3991,(R u65 Z71 65),(R u65 Z71 65)⟩,Z897,Z1755,(R u60 Z2656 60)⟩,⟨⟨(R u1 Z396 1),Z4109,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1041,Z2011,(R u57 Z2924 57)⟩,⟨(R Z595 u74 74),Z1220,(R u37 Z2291 37),Z3325⟩,⟨Z764,Z1560,(R Z2432 u103 103),Z3665⟩⟩,⟨⟨⟨Z182,Z4015,Z182,Z182⟩,Z919,Z1819,(R u37 Z2706 37)⟩,⟨⟨Z456,Z4146,Z456,Z456⟩,Z1089,(R Z2086 u33 33),(R u57 Z3112 57)⟩,⟨Z641,(R (R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58) u154 154),Z2345,Z3413⟩,⟨Z785,Z1583,Z2484,Z3754⟩⟩,⟨⟨⟨Z293,Z4038,Z293,Z293⟩,(R Z964 u67 67),Z1863,Z2772⟩,⟨Z512,(R Z1128 u94 94),(R (R Z2169 u74 74) u122 122),(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨Z682,(R Z1392 u123 123),Z2368,Z3489⟩,⟨(R u1 Z817 1),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z2562 u58 58) u178 178),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3973,(R u1 Z37 1),(R u1 Z37 1)⟩,Z879,Z1728,(R Z2619 u179 179)⟩,⟨⟨(R u71 Z361 71),Z4070,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1013,(R u37 Z1914 37),(R (R Z2829 u39 39) u56 56)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1184,Z2258,Z3306⟩,⟨(R u71 Z740 71),(R (R Z1473 u25 25) u157 157),Z2401,Z3613⟩⟩,⟨⟨⟨Z156,Z3997,Z156,Z156⟩,Z903,(R Z1760 u97 97),Z2663⟩,⟨⟨(R u89 (R u65 Z430 65) 89),Z4132,(R u89 (R u65 Z430 65) 89),(R u89 (R u65 Z430 65) 89)⟩,Z1053,(R (R Z2034 u39 39) u56 56),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z599,(R Z1233 u120 120),(R (R Z2325 u105 105) u125 125),Z3353⟩,⟨Z770,Z1565,Z2444,Z3689⟩⟩,⟨⟨⟨Z186,Z4019,Z186,Z186⟩,Z926,(R (R Z1840 u44 44) u164 164),(R u37 Z2716 37)⟩,⟨⟨Z460,Z4151,Z460,Z460⟩,(R (R Z1101 u30 30) u150 150),Z2126,(R u57 Z3123 57)⟩,⟨Z656,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2349,Z3424⟩,⟨Z794,Z1588,(R u57 Z2490 57),Z3767⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4044,(R u7 Z304 7),(R u7 Z304 7)⟩,Z971,Z1870,Z2784⟩,⟨Z520,(R u7 Z1139 7),(R (R Z2191 u44 44) u171 171),Z3226⟩,⟨(R (R Z701 u74 74) u94 94),Z1425,Z2372,Z3500⟩,⟨(R u65 Z840 65),Z1641,(R (R Z2567 u58 58) u178 178),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3978,(R u1 Z41 1),(R u1 Z41 1)⟩,Z883,(R Z1735 u33 33),(R Z2643 u113 113)⟩,⟨⟨(R u71 Z366 71),Z4074,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1019,(R u101 Z1935 101),(R (R Z2853 u103 103) u120 120)⟩,⟨Z579,Z1196,Z2267,(R (R Z3316 u120 120) u124 124)⟩,⟨(R u71 Z748 71),(R (R Z1497 u94 94) u125 125),Z2411,Z3639⟩⟩,⟨⟨⟨Z160,Z4002,Z160,Z160⟩,Z907,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2683⟩,⟨⟨Z446,(R (R Z4136 u56 56) u120 120),Z446,Z446⟩,(R Z1070 u69 69),(R (R Z2058 u103 103) u120 120),(R u57 Z3011 57)⟩,⟨(R Z621 u5 5),(R u121 (R u89 Z1271 89) 121),Z2333,Z3380⟩,⟨Z774,Z1571,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3701⟩⟩,⟨⟨⟨Z261,Z4027,Z261,Z261⟩,(R Z940 u3 3),Z1847,(R u101 Z2742 101)⟩,⟨⟨Z493,Z4156,Z493,Z493⟩,Z1112,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z667,Z1358,Z2356,Z3443⟩,⟨Z798,Z1597,(R u57 Z2503 57),Z3820⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4049,(R u71 Z320 71),(R u71 Z320 71)⟩,Z989,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2797⟩,⟨Z526,(R u7 Z1148 7),Z2203,(R (R Z3234 u64 64) u191 191)⟩,⟨(R u7 Z707 7),Z1432,Z2376,Z3519⟩,⟨(R u89 (R u65 Z851 65) 89),Z1652,(R (R Z2589 u113 113) u122 122),Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3961,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z869,Z1657,Z2600⟩,⟨⟨(R u7 Z338 7),Z4058,(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R Z996 u28 28) u148 148),Z1905,(R Z2802 u120 120)⟩,⟨(R Z545 u67 67),(R u71 Z1171 71),(R Z2221 u123 123),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u7 Z719 7),(R Z1444 u124 124),Z2383,Z3550⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3984,(R u65 Z65 65),(R u65 Z65 65)⟩,Z892,Z1752,Z2650⟩,⟨⟨Z387,Z4106,Z387,Z387⟩,Z1025,(R u101 Z1940 101),(R u57 Z2920 57)⟩,⟨Z592,Z1210,(R u37 Z2278 37),Z3322⟩,⟨Z759,Z1557,Z2420,Z3651⟩⟩,⟨⟨⟨Z178,Z4011,Z178,Z178⟩,Z913,(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R Z2699 u120 120) u124 124)⟩,⟨⟨Z453,Z4142,Z453,Z453⟩,Z1080,(R u57 Z2074 57),(R u57 Z3106 57)⟩,⟨Z631,(R u121 (R u89 Z1280 89) 121),Z2342,Z3388⟩,⟨Z779,Z1580,Z2475,Z3750⟩⟩,⟨⟨⟨Z284,Z4033,Z284,Z284⟩,Z952,Z1857,Z2762⟩,⟨⟨Z503,(R (R Z4164 u56 56) u120 120),Z503,Z503⟩,(R Z1124 u94 94),(R (R (R Z2166 u74 74) u105 105) u122 122),(R (R Z3205 u122 122) u125 125)⟩,⟨(R (R Z677 u30 30) u142 142),(R u89 Z1379 89),Z2365,Z3470⟩,⟨Z804,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2548,Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3968,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z876,Z1724,(R Z2615 u179 179)⟩,⟨⟨(R u7 Z342 7),Z4063,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1003,(R u37 Z1910 37),Z2817⟩,⟨Z551,Z1177,Z2253,Z3293⟩,⟨(R Z728 u143 143),(R (R (R Z1469 u25 25) u30 30) u157 157),Z2389,Z3609⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3992,(R Z87 u74 74),(R Z87 u74 74)⟩,Z899,Z1756,Z2657⟩,⟨⟨(R u1 Z398 1),(R (R Z4110 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1046 u5 5),Z2022,(R u57 Z2926 57)⟩,⟨(R Z596 u74 74),Z1222,(R u101 Z2304 101),Z3327⟩,⟨Z765,Z1562,Z2435,Z3666⟩⟩,⟨⟨⟨Z183,Z4016,Z183,Z183⟩,Z921,Z1825,(R u37 Z2710 37)⟩,⟨⟨Z457,Z4147,Z457,Z457⟩,(R (R Z1097 u30 30) u150 150),Z2117,(R u57 Z3116 57)⟩,⟨(R Z647 u69 69),(R (R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58) u154 154),Z2346,Z3415⟩,⟨Z787,Z1584,Z2485,Z3755⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4041,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z966 u67 67),Z1864,Z2773⟩,⟨(R Z514 u3 3),(R u7 Z1132 7),Z2170,(R (R Z3210 u94 94) u122 122)⟩,⟨Z687,Z1421,Z2369,Z3493⟩,⟨(R u1 Z821 1),Z1637,(R (R Z2563 u58 58) u178 178),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3974,(R u1 Z38 1),(R u1 Z38 1)⟩,Z880,Z1729,Z2630⟩,⟨⟨(R u71 Z362 71),Z4071,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1015,(R u37 Z1915 37),(R (R Z2830 u39 39) u56 56)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1187,Z2260,(R (R Z3311 u120 120) u124 124)⟩,⟨(R u71 Z742 71),(R u89 Z1485 89),(R Z2404 u39 39),Z3632⟩⟩,⟨⟨⟨Z157,Z3999,Z157,Z157⟩,Z904,(R Z1761 u97 97),(R u60 Z2667 60)⟩,⟨⟨Z441,Z4133,Z441,Z441⟩,Z1054,(R (R Z2035 u39 39) u56 56),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z602,(R u121 (R u89 Z1265 89) 121),Z2329,Z3359⟩,⟨Z771,Z1566,Z2450,Z3690⟩⟩,⟨⟨⟨Z187,Z4022,Z187,Z187⟩,Z928,(R (R Z1842 u44 44) u164 164),(R u37 Z2719 37)⟩,⟨⟨Z461,Z4152,Z461,Z461⟩,(R (R Z1102 u30 30) u150 150),Z2135,(R u57 Z3124 57)⟩,⟨Z661,(R u89 Z1316 89),Z2351,Z3425⟩,⟨Z795,Z1589,(R u57 Z2493 57),Z3773⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4045,(R u7 Z305 7),(R u7 Z305 7)⟩,Z973,(R u37 Z1875 37),Z2786⟩,⟨Z522,(R u7 Z1143 7),(R (R Z2193 u44 44) u171 171),Z3231⟩,⟨(R Z702 u94 94),Z1426,Z2373,Z3501⟩,⟨(R u65 Z843 65),Z1642,Z2579,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3979,(R u1 Z43 1),(R u1 Z43 1)⟩,Z884,(R Z1737 u33 33),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u71 Z367 71),(R (R Z4075 u56 56) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1020,(R u101 Z1936 101),(R (R Z2855 u103 103) u120 120)⟩,⟨Z581,Z1199,(R Z2270 u124 124),Z3317⟩,⟨(R u71 Z749 71),Z1553,Z2412,Z3641⟩⟩,⟨⟨⟨Z161,Z4005,Z161,Z161⟩,Z908,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2689⟩,⟨⟨Z447,Z4138,Z447,Z447⟩,(R Z1072 u69 69),(R (R Z2060 u103 103) u120 120),(R u57 Z3012 57)⟩,⟨(R Z625 u5 5),(R u121 (R u89 Z1274 89) 121),Z2335,Z3382⟩,⟨Z775,Z1572,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3742⟩⟩,⟨⟨⟨Z264,Z4028,Z264,Z264⟩,(R Z943 u3 3),Z1848,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z494,Z4157,Z494,Z494⟩,Z1114,(R (R Z2142 u58 58) u170 170),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R (R Z673 u30 30) u142 142),(R (R (R Z1362 u25 25) u28 28) u155 155),Z2358,Z3445⟩,⟨Z800,Z1598,(R u57 Z2506 57),Z3821⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4050,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z991 u28 28) u148 148),(R u101 Z1891 101),Z2798⟩,⟨Z529,(R u7 Z1149 7),(R (R Z2217 u105 105) u123 123),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u7 Z710 7),Z1434,Z2378,Z3521⟩,⟨Z864,(R Z1653 u94 94),(R (R Z2591 u113 113) u122 122),(R (R Z3956 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478454 ok2478454)
