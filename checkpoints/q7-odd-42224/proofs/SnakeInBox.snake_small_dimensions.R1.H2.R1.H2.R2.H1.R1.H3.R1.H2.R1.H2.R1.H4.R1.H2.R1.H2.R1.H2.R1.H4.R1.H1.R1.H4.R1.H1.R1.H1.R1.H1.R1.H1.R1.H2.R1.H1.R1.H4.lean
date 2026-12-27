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
private def s2467953 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 98967589650476) (lf 155653) (lf 155653)) (lf 99517413531813) (lf 46734143692805) (lf 127558852591782)) (node (node (lf 3288604689) (lf 1736788) (lf 3288604689) (lf 3288604689)) (lf 129204361732267) (lf 7315497029) (lf 811059)) (node (lf 17593863946260) (lf 3691405347) (lf 119311441666201) (lf 3244303)) (node (lf 53328528793625) (lf 8389140525) (lf 69825364418591) (lf 3227987))) (node (node (node (lf 11074117765) (lf 109963242962996) (lf 11074117765) (lf 11074117765)) (lf 56627600613411) (lf 1026937276964864197) (lf 128108474212521)) (node (node (lf 15944596496403) (lf 138553901154406) (lf 15944596496403) (lf 15944596496403)) (lf 97318390243469) (lf 53331750395921) (lf 2072763)) (node (lf 1269787) (lf 34638307581975) (lf 14967070875) (lf 3244321)) (node (lf 123705863954589) (lf 69823350956087) (lf 53332488618016) (lf 3244397))) (node (node (node (lf 92919001325701) (lf 126456051843126) (lf 92919001325701) (lf 92919001325701)) (lf 1035927981531660455) (lf 44535120437257) (lf 68726792478821)) (node (lf 83417800140907063963435012) (lf 12819243183) (lf 51132995624981) (lf 69826908110942)) (node (lf 3394345040695296950284) (lf 106115288719529) (lf 105181121531399715726917660) (lf 3178801)) (node (lf 6644080675) (lf 140200686117051) (lf 6913024035) (lf 105563317338136))) (node (node (node (lf 112710479093893) (lf 117660629778496) (lf 112710479093893) (lf 112710479093893)) (lf 97318121808009) (lf 8560226109437932765320) (lf 1957999)) (node (lf 118207768879251) (lf 11215841098488869093392) (lf 531476438915366982) (lf 3195139)) (node (lf 6375858207) (lf 12550758555) (lf 139103053717661) (lf 3293509)) (node (lf 24741763391493) (lf 141300197744817) (lf 129757741613220) (lf 126454307012636)))) (node (node (node (node (lf 1335443) (lf 109962706092076) (lf 1335443) (lf 1335443)) (lf 125906229469349) (lf 55531042021381) (lf 57731273498697)) (node (node (lf 9731940489) (lf 126458199326806) (lf 9731940489) (lf 9731940489)) (lf 1053937981860438178) (lf 14027432133) (lf 974951)) (node (lf 88520954929289) (lf 1482805) (lf 123709622395033) (lf 3178773)) (node (lf 35736342732817) (lf 8389042205) (lf 123710025162911) (lf 3244381))) (node (node (node (lf 1122313) (lf 125356405981236) (lf 1122313) (lf 1122313)) (lf 56628540137507) (lf 56630687899719) (lf 128108407095464)) (node (node (lf 46731190509587) (lf 139654889193596) (lf 46731190509587) (lf 46731190509587)) (lf 1062946280693907596) (lf 123709085556881) (lf 1925307)) (node (lf 102815008792731) (lf 531454995955236886) (lf 68725987057755) (lf 3178789)) (node (lf 88521223381137) (lf 34638576148511) (lf 141302345474265) (lf 3285391))) (node (node (node (lf 110511187435657) (lf 105565599039546) (lf 110511187435657) (lf 110511187435657)) (lf 26940786663433) (lf 468418346611163144) (lf 59930162339885)) (node (lf 30238247673875) (lf 16040452267) (lf 50583239802900) (lf 572022031244836926)) (node (lf 87971467575436) (lf 106115288703129) (lf 123709890977949) (lf 3195197)) (node (lf 3615787041520735256611) (lf 140200686117039) (lf 59930162520133) (lf 138548666662936))) (node (node (node (lf 385041) (lf 1572928) (lf 385041) (lf 385041)) (lf 8560118005452542083208) (lf 876621) (lf 1648378493627318318)) (node (lf 100615985488019) (lf 106114751783081) (lf 122610110881991) (lf 3285391)) (node (lf 12819112095) (lf 4362559517) (lf 9298167940976811278492) (lf 3227975)) (node (lf 55528088969221) (lf 141300197695649) (lf 61029808365639) (lf 94569274638376)))) (node (node (node (node (lf 2483101701) (lf 125355869110316) (lf 2483101701) (lf 2483101701)) (lf 125905692565637) (lf 117111747322053) (lf 57731273269289)) (node (node (lf 14027071633) (lf 1835104) (lf 14027071633) (lf 14027071633)) (lf 3288703013) (lf 15906480325) (lf 8523800663)) (node (lf 119309428072601) (lf 12349513892) (lf 1008925627771322520) (lf 3277079)) (node (lf 53328528744465) (lf 11658900736126495326236) (lf 1843297) (lf 3277151))) (node (node (node (lf 22541666230281) (lf 139650057355316) (lf 22541666230281) (lf 22541666230281)) (lf 127004935774371) (lf 127008023060679) (lf 7449960491)) (node (lf 46731190542357) (lf 4228259887) (lf 5839167571) (lf 8389501021)) (node (lf 120409073885339) (lf 104465954168998) (lf 53332555767885) (lf 3211559)) (node (lf 123705863938193) (lf 69823216672815) (lf 9445746397716005191840) (lf 3187075))) (node (node (node (lf 900812294115631236) (lf 123157785346106) (lf 900812294115631236) (lf 900812294115631236)) (lf 216195324652584968) (lf 110514274869385) (lf 130307900350637)) (node (lf 47832447000599) (lf 8781505959783715651750) (lf 120960776315076) (lf 141304359002305)) (node (lf 120957017759884) (lf 833265998702641304) (lf 123709890928845) (lf 3162431)) (node (lf 93469629776035) (lf 140200551866551) (lf 486445941139456036) (lf 100066027552796))) (node (node (node (lf 1433745) (lf 117661166649416) (lf 1433745) (lf 1433745)) (lf 32438747504683) (lf 1925325) (lf 140203773452463)) (node (lf 819742003801809042) (lf 106114751733905) (lf 118761685827734) (lf 3178761)) (node (lf 14966579355) (lf 8389091381) (lf 53332690034775) (lf 3195211)) (node (lf 88255274378863047984037892) (lf 1153027620231119008) (lf 4353927054535982596166) (lf 105564391079976)))) (node (node (node (node (lf 4630814725) (lf 139649520484396) (lf 4630814725) (lf 4630814725)) (lf 8412526037914533249156) (lf 125907571875973) (lf 7047028777)) (node (node (lf 1812127763) (lf 1867876) (lf 1812127763) (lf 1812127763)) (lf 3984712917445207425036) (lf 15906480269) (lf 7986667575)) (node (lf 972878685320454294) (lf 12349513892) (lf 14967087323) (lf 3244315)) (node (lf 87046200935750735069642768) (lf 35738356244535) (lf 53332555735073) (lf 3195235))) (node (node (node (lf 9740205143287027277828) (lf 116560447045686) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 127005875298467) (lf 1646665) (lf 1941739)) (node (lf 29139004465157) (lf 4228243495) (lf 5839151123) (lf 16980484317)) (node (lf 1946378261) (lf 104465886920854) (lf 53332555702301) (lf 3326247)) (node (lf 123708011454617) (lf 96114251527134608588390430) (lf 6913040483) (lf 94568200896536))) (node (node (node (lf 95118293082253) (lf 138550948364346) (lf 95118293082253) (lf 95118293082253)) (lf 468400752277356552) (lf 128107668906181) (lf 130307497500845)) (node (lf 10256777031044749778962) (lf 35737416605737) (lf 120960776315076) (lf 141304291885248)) (node (lf 2080595991) (lf 3959840811) (lf 123709890863261) (lf 3350935)) (node (lf 55528088969251) (lf 4362592305) (lf 128108474179749) (lf 116558702215196))) (node (node (node (lf 5435957261) (lf 138551887888456) (lf 5435957261) (lf 5435957261)) (lf 10994736874783114616866) (lf 5436448837) (lf 974947)) (node (lf 18143619768341) (lf 3959857203) (lf 119311441764553) (lf 3195149)) (node (lf 8191210140627843104918) (lf 4362510381) (lf 53332690001951) (lf 3342667)) (node (lf 125905424130211) (lf 1613893) (lf 131407277777063) (lf 125355600674856))))) (node (node (node (node (node (lf 286739) (lf 100067101294636) (lf 286739) (lf 286739)) (lf 95119098552453) (lf 55530236715013) (lf 130857387475110)) (node (node (lf 5436088337) (lf 138552693194836) (lf 5436088337) (lf 5436088337)) (lf 102815948431523) (lf 5167947789) (lf 679987)) (node (lf 13745371906056) (lf 3691405331) (lf 123709622493385) (lf 3260687)) (node (lf 53330676293663) (lf 8389140509) (lf 12913153249393756520478) (lf 3277139))) (node (node (node (lf 13221601413) (lf 116560312827956) (lf 13221601413) (lf 13221601413)) (lf 30239724216359) (lf 954875284611965060) (lf 128108541542600)) (node (node (lf 29138736029715) (lf 139653412798566) (lf 29138736029715) (lf 29138736029715)) (lf 130304007577741) (lf 53331750363153) (lf 2089195)) (node (lf 10404368998033204142098) (lf 279253416822489110) (lf 1794203) (lf 3277089)) (node (lf 106113677910169) (lf 69823350956079) (lf 141302345490653) (lf 3309933))) (node (node (node (lf 110511187370117) (lf 1490998) (lf 110511187370117) (lf 110511187370117)) (lf 1384489) (lf 468418346611163204) (lf 59930565189677)) (node (lf 83418980732527781374738436) (lf 16040468655) (lf 46734814781461) (lf 69826908110910)) (node (lf 88521223397517) (lf 106115288719513) (lf 105181121517887267174711324) (lf 3244337)) (node (lf 2886000675) (lf 106115691372719) (lf 7181459491) (lf 116558433779736))) (node (node (node (lf 112711552966797) (lf 123158187999296) (lf 112711552966797) (lf 112711552966797)) (lf 128105521160357) (lf 8560262138234951729288) (lf 69826438324327)) (node (lf 100615985504407) (lf 11215908654132681342992) (lf 531476438915366934) (lf 3227907)) (node (lf 3468267126628559306774) (lf 104466155389082) (lf 139103053652125) (lf 3342661)) (node (lf 55528357437477) (lf 141300197744801) (lf 1062977070777794724) (lf 1277980)))) (node (node (node (node (lf 10872832132) (lf 116559775957036) (lf 10872832132) (lf 10872832132)) (lf 125905424130181) (lf 11953868503918762827780) (lf 57731273498665)) (node (node (lf 10805715081) (lf 1753174) (lf 10805715081) (lf 10805715081)) (lf 1053944579064422562) (lf 14832771277) (lf 974935)) (node (lf 119307817394327) (lf 3557187621) (lf 1008925627905638600) (lf 3277077)) (node (lf 53328528777233) (lf 8388976669) (lf 140202833862815) (lf 3277149))) (node (node (node (lf 22541666164741) (lf 126455917625396) (lf 22541666164741) (lf 22541666164741)) (lf 10847144907794660253730) (lf 179226167279687) (lf 1925227)) (node (lf 46732801122323) (lf 1062944631225090188) (lf 123709085524113) (lf 1794235)) (node (lf 120407194837147) (lf 531458844581478422) (lf 53332555816989) (lf 3227941)) (node (lf 106113677893785) (lf 69823216705591) (lf 141302345441441) (lf 3309935))) (node (node (node (lf 110512261177481) (lf 109963645616186) (lf 110512261177481) (lf 110512261177481)) (lf 57727649128487) (lf 468418346611146760) (lf 13429720636300764741676)) (node (lf 47830433718291) (lf 12819226791) (lf 46734747664404) (lf 17114587327)) (node (lf 120957017759898) (lf 101716973658265) (lf 139103053766869) (lf 3244349)) (node (lf 11208532131) (lf 140200686117023) (lf 55531981545509) (lf 92369446043676))) (node (node (node (lf 385055) (lf 138551351017536) (lf 385055) (lf 385055)) (lf 8560118009301034123400) (lf 876635) (lf 1648386740300103726)) (node (lf 118208171532435) (lf 106114751766697) (lf 122060287959238) (lf 3293443)) (node (lf 14966595743) (lf 8389140539) (lf 9298154428528259072156) (lf 3260743)) (node (lf 55528894341157) (lf 141300197630113) (lf 61029808365607) (lf 98967321215016)))) (node (node (node (node (lf 4630585349) (lf 126455380754476) (lf 4630585349) (lf 4630585349)) (lf 125906229436549) (lf 125907840344261) (lf 7047258185)) (node (node (lf 7674638256168252833928) (lf 138553498501216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288702989) (lf 13758931085) (lf 8523800631)) (node (lf 119309428007049) (lf 1507509) (lf 6376104027) (lf 3326231)) (node (lf 53330676293657) (lf 11658900732827557789724) (lf 53332690051153) (lf 3293535))) (node (node (node (lf 40133852274697) (lf 102266795671606) (lf 40133852274697) (lf 40133852274697)) (lf 100617059377319) (lf 14362935495) (lf 7181459499)) (node (lf 29138736029701) (lf 7449485359) (lf 6107603027) (lf 8389492828)) (node (lf 981886983952621714) (lf 104465954168982) (lf 68725987057749) (lf 3227943)) (node (lf 123708011454621) (lf 69823216672799) (lf 9445746397716005126304) (lf 3219847))) (node (node (node (lf 9887797112474236461060) (lf 125356808634426) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 468400752277372964) (lf 114912455614601) (lf 139104127639725)) (node (lf 47832446984211) (lf 1450033) (lf 14765719765) (lf 141304358772929)) (node (lf 2214846487) (lf 864792845495894168) (lf 139103322218709) (lf 3211583)) (node (lf 1351717) (lf 140200551833775) (lf 468429893160960036) (lf 102265050841116))) (node (node (node (lf 11678236816) (lf 125357748158536) (lf 11678236816) (lf 11678236816)) (lf 32438613270563) (lf 1925339) (lf 139654017663206)) (node (lf 963857191877664914) (lf 797232803100295312) (lf 999917878962077846) (lf 3211529)) (node (lf 12819095703) (lf 3959791645) (lf 69825498701915) (lf 3244363)) (node (lf 88255274414894044026257412) (lf 1153027620231053472) (lf 4353927054535982596134) (lf 109962437656616)))) (node (node (node (node (lf 9463472261) (lf 100067638165556) (lf 9463472261) (lf 9463472261)) (lf 1368103) (lf 125908377247941) (lf 128108608659657)) (node (node (lf 3422740499) (lf 138553766936676) (lf 3422740499) (lf 3422740499)) (lf 97318390292621) (lf 8707854109071898083468) (lf 2089213)) (node (lf 972878684850667656) (lf 1499191) (lf 1810651) (lf 3277083)) (node (lf 87046201075363972919820304) (lf 69823350956091) (lf 53332622934096) (lf 3260771))) (node (node (node (lf 9740205152083120300036) (lf 117659958689846) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 127005875364007) (lf 44535120453701) (lf 1958123)) (node (lf 46731190509573) (lf 7449468967) (lf 12470404365078758055954) (lf 140754468831452)) (node (lf 2214830101) (lf 106115288719541) (lf 68725987057693) (lf 3195179)) (node (lf 123708011454609) (lf 106115691405495) (lf 7181475939) (lf 98966247473176))) (node (node (node (lf 112710479126669) (lf 139650460008506) (lf 112710479126669) (lf 112710479126669)) (lf 97318121824421) (lf 128107668971721) (lf 139104127393965)) (node (lf 10256777044239291965458) (lf 26941055115281) (lf 1761367) (lf 141304291655872)) (node (lf 6375596059) (lf 279255615845777434) (lf 139103322218653) (lf 3178821)) (node (lf 55528357404707) (lf 4362592289) (lf 129757943210180) (lf 117658213859356))) (node (node (node (lf 2214731785) (lf 139651399532616) (lf 2214731785) (lf 2214731785)) (lf 10994736881380318609451) (lf 6241787981) (lf 974931)) (node (lf 13745439023113) (lf 3557187619) (lf 119311441764505) (lf 3326221)) (node (lf 1318945) (lf 4362510365) (lf 69825498701855) (lf 3178833)) (node (lf 99517413499043) (lf 46734412161093) (lf 130857454854342) (lf 126455112319016))))) (node (node (node (node (node (lf 141839281831940) (lf 102266124582956) (lf 141839281831940) (lf 141839281831940)) (lf 125905692598437) (lf 55531042086981) (lf 1908841)) (node (node (lf 5436219409) (lf 139652204838996) (lf 5436219409) (lf 5436219409)) (lf 129204227498147) (lf 7315628109) (lf 64877763379250)) (node (lf 17593863946248) (lf 3959840803) (lf 123709622493337) (lf 3293455)) (node (lf 18143888220177) (lf 3557138461) (lf 12913288357382577635358) (lf 3178845))) (node (node (node (lf 13221798021) (lf 117659824472116) (lf 13221798021) (lf 13221798021)) (lf 56628540153895) (lf 1026932878649892996) (lf 128108541542568)) (node (node (lf 46730922074131) (lf 2064508) (lf 46730922074131) (lf 46730922074131)) (lf 792728653582860428) (lf 1513254010118275088) (lf 2089179)) (node (lf 10404369013426501148690) (lf 531458844581576742) (lf 1810525) (lf 3293473)) (node (lf 123705863954585) (lf 69823350956063) (lf 123710025212065) (lf 3211631))) (node (node (node (lf 110512261111941) (lf 138550679928886) (lf 110512261111941) (lf 110512261111941)) (lf 26940786663461) (lf 360328107062231048) (lf 68726792429645)) (node (lf 83418980840616371454885892) (lf 11745452199) (lf 51132995510293) (lf 69826907979838)) (node (lf 121506840682651) (lf 101717107875993) (lf 123709890978005) (lf 3309873)) (node (lf 6644097059) (lf 106115691372703) (lf 13060772241828668530722) (lf 125354526933016))) (node (node (node (lf 918828891648401540) (lf 125357211287616) (lf 918828891648401540) (lf 918828891648401540)) (lf 6789194545579406164104) (lf 8560262142083443769480) (lf 69826438324271)) (node (lf 118208171548823) (lf 97318524526761) (lf 531472590289027094) (lf 3252619)) (node (lf 10805829787) (lf 4362559541) (lf 9298167940976811344076) (lf 3162439)) (node (lf 29139809902597) (lf 106115288670369) (lf 1892455) (lf 138548935098396)))) (node (node (node (node (lf 1089541) (lf 117659287601196) (lf 1089541) (lf 1089541)) (lf 99517413499013) (lf 11953940561512800755716) (lf 7047274569)) (node (node (lf 11879456905) (lf 138552827412566) (lf 11879456905) (lf 11879456905)) (lf 1417261) (lf 15906513101) (lf 974903)) (node (lf 119307280507017) (lf 3557072917) (lf 977398781112287384) (lf 3211543)) (node (lf 53330676293661) (lf 11658630516849915559964) (lf 1144037465621479582) (lf 3342685))) (node (node (node (lf 40133852209157) (lf 1474612) (lf 40133852209157) (lf 40133852209157)) (lf 10847144912193109418018) (lf 179227241021511) (lf 7449976939)) (node (lf 15944596496389) (lf 1062946280693858444) (lf 123159329734800) (lf 1144052859522465978)) (node (lf 102814874558611) (lf 105015642742935) (lf 68725718605909) (lf 3309861)) (node (lf 123705863938201) (lf 69823216705583) (lf 9445746397716005191888) (lf 3342703))) (node (node (node (lf 110512261243017) (lf 116560715481146) (lf 110512261243017) (lf 110512261243017)) (lf 57727112241161) (lf 119310502125765) (lf 13429788191944845393964)) (node (lf 30238650343447) (lf 16040452263) (lf 50583239688212) (lf 1153061708313116862)) (node (lf 990879889489084556) (lf 106115288604825) (lf 121510733455517) (lf 3277117)) (node (lf 11476967587) (lf 105015911309487) (lf 59930162274341) (lf 94568469331996))) (node (node (node (lf 148437157003280) (lf 139650862661696) (lf 148437157003280) (lf 148437157003280)) (lf 8560118009301034107016) (lf 181426532859980) (lf 1648386740300070958)) (node (lf 118209782145171) (lf 97318390276241) (lf 999917878962077846) (lf 3326211)) (node (lf 10671579287) (lf 3959857197) (lf 9298167940976408625308) (lf 3342663)) (node (lf 55528357404677) (lf 869299194036617376) (lf 56631493189671) (lf 100066832859176)))) (node (node (node (node (lf 2483200005) (lf 1409068) (lf 2483200005) (lf 2483200005)) (lf 6641602578041397330052) (lf 125908377215173) (lf 7047258153)) (node (node (lf 1204243) (lf 139653010145376) (lf 1204243) (lf 1204243)) (lf 7315267629) (lf 15906611405) (lf 7986798679)) (node (lf 828750302635278472) (lf 12349513892) (lf 6376087579) (lf 3162395)) (node (lf 53330676293649) (lf 11658900736126092673052) (lf 53332690051105) (lf 3318163))) (node (node (node (lf 40134926016521) (lf 105565330604086) (lf 40134926016521) (lf 40134926016521)) (lf 127005875314855) (lf 15436677319) (lf 495455339820105770)) (node (lf 46730922074117) (lf 4228243499) (lf 5704933395) (lf 17249050861)) (node (lf 1286173) (lf 101167352037526) (lf 53332555767837) (lf 3260711)) (node (lf 106113677861009) (lf 96111964126363120197550110) (lf 9445746397715736690848) (lf 85772107743256))) (node (node (node (lf 9887797121270329483268) (lf 126456320278586) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 468396903785332744) (lf 128107668906183) (lf 139104127590605)) (node (lf 47832447049751) (lf 26941189365801) (lf 14497259716) (lf 141304224555201)) (node (lf 4228128799) (lf 864792845361676440) (lf 123709890928797) (lf 3277119)) (node (lf 24741763391523) (lf 9371810785588751483038) (lf 486445941139210276) (lf 105563585773596))) (node (node (node (lf 1187857) (lf 126457259802696) (lf 1187857) (lf 1187857)) (lf 32438747488291) (lf 15705260236) (lf 131407344877742)) (node (lf 963870386419851410) (lf 864788446912512144) (lf 122060220711062) (lf 3227913)) (node (lf 14966579351) (lf 8389091373) (lf 53332690034719) (lf 3260747)) (node (lf 95119098552483) (lf 9445602264933327044768) (lf 4353900032388126785574) (lf 116559507521576)))) (node (node (node (node (lf 11074084997) (lf 102266661453876) (lf 11074084997) (lf 11074084997)) (lf 25841275035683) (lf 117111747289221) (lf 128108608659625)) (node (node (lf 10403111059) (lf 139653278580836) (lf 10403111059) (lf 10403111059)) (lf 95119232770189) (lf 1712209) (lf 2072811)) (node (lf 7969822190145161576584) (lf 34638307680279) (lf 14832853147) (lf 3326235)) (node (lf 88521357631641) (lf 35738356211759) (lf 53332622934048) (lf 3342691))) (node (node (node (lf 84122371432581) (lf 123157516910646) (lf 84122371432581) (lf 84122371432581)) (lf 819750800968704162) (lf 40136939708425) (lf 1925291)) (node (lf 46732801187861) (lf 7449600047) (lf 1744981) (lf 2089087)) (node (lf 6241394717) (lf 101717107974313) (lf 68725718556749) (lf 3244331)) (node (lf 1335331) (lf 106115691405487) (lf 6778806307) (lf 100065759117336))) (node (node (node (lf 112711552868493) (lf 109964048269376) (lf 112711552868493) (lf 112711552868493)) (lf 92919941079177) (lf 128107132035209) (lf 1135037413930598572)) (node (lf 87421443301523) (lf 35737416605713) (lf 47834326425623) (lf 3162371)) (node (lf 4228112407) (lf 105015911211163) (lf 139103053717709) (lf 3195205)) (node (lf 55528894275619) (lf 35738356162593) (lf 129757943210148) (lf 123155772080156))) (node (node (node (lf 3288473609) (lf 117661971955796) (lf 3288473609) (lf 3288473609)) (lf 96218878664867) (lf 7315529805) (lf 974899)) (node (lf 18143619768329) (lf 3557187603) (lf 123709622509769) (lf 3162383)) (node (lf 18144022470681) (lf 8389140533) (lf 69825364451415) (lf 3211601)) (node (lf 125905692565667) (lf 55530505183301) (lf 130857454854310) (lf 1376296))))) (node (node (node (node (node (lf 1204357) (lf 105564659515436) (lf 1204357) (lf 1204357)) (lf 99517145063557) (lf 46734412128261) (lf 7047274597)) (node (node (lf 2951695242168969035784) (lf 125358687682646) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 129205167038635) (lf 3984911095072614285324) (lf 1040503)) (node (lf 17593863929864) (lf 3959840787) (lf 119311307448473) (lf 3326223)) (node (lf 53328528777241) (lf 8389042221) (lf 140202833862871) (lf 3195229))) (node (node (node (lf 882795696314450053) (lf 123157382692916) (lf 882795696314450053) (lf 882795696314450053)) (lf 30239724199971) (lf 1630279) (lf 128108541313192)) (node (node (lf 29139004465171) (lf 2080894) (lf 29139004465171) (lf 29139004465171)) (lf 1062946280693907620) (lf 123709085556937) (lf 2089147)) (node (lf 87421711769747) (lf 531458844581576726) (lf 53332555817045) (lf 3326241)) (node (lf 123708011454623) (lf 34638576148527) (lf 123710025179297) (lf 3244399))) (node (node (node (lf 92919001391241) (lf 139650191573046) (lf 92919001391241) (lf 92919001391241)) (lf 22542605918217) (lf 468414498119122952) (lf 68726792429613)) (node (lf 1237015) (lf 12819226795) (lf 50583239802948) (lf 69826371108926)) (node (lf 121506572230797) (lf 106115288703145) (lf 139103322218715) (lf 3178813)) (node (lf 3422904355) (lf 140200686117047) (lf 1876069) (lf 1245208))) (node (node (node (lf 253969) (lf 126456722931776) (lf 253969) (lf 253969)) (lf 8560118009301034123428) (lf 8560262142083443753096) (lf 69826438291503)) (node (lf 118209782161559) (lf 106114751783085) (lf 531476438915268630) (lf 3260675)) (node (lf 10805829783) (lf 4362559533) (lf 9298167940976811344028) (lf 3211591)) (node (lf 55528894308389) (lf 141300197695665) (lf 61029942616135) (lf 139648446742556)))) (node (node (node (node (lf 1409359877) (lf 123156845821996) (lf 1409359877) (lf 1409359877)) (lf 125906229502117) (lf 11953940565911115702276) (lf 7047274537)) (node (node (lf 11879587985) (lf 125359358771296) (lf 11879587985) (lf 11879587985)) (lf 3288703019) (lf 14832738501) (lf 8523800679)) (node (lf 119309428007063) (lf 29140413874196) (lf 1008925627905540248) (lf 3227927)) (node (lf 35736342700049) (lf 11658900736126495391772) (lf 1144036915530088606) (lf 3211615))) (node (node (node (lf 40134925950981) (lf 138550545711156) (lf 40134925950981) (lf 40134925950981)) (lf 100616656707747) (lf 179227241136199) (lf 7449960547)) (node (lf 29139004497941) (lf 3288719399) (lf 123159329702032) (lf 2072701)) (node (lf 120407060603027) (lf 855785096552431766) (lf 68725718605853) (lf 3162407)) (node (lf 106113677893777) (lf 69823216705567) (lf 8302034753247350751392) (lf 3252619))) (node (node (node (lf 900803498022609028) (lf 117660227125306) (lf 900803498022609028) (lf 900803498022609028)) (lf 26940786647049) (lf 128106595147973) (lf 139104127639781)) (node (lf 47830836387863) (lf 16040583343) (lf 121510599237829) (lf 141304359002337)) (node (lf 120956816408716) (lf 864792845495992488) (lf 139103053766813) (lf 3309885)) (node (lf 11476983971) (lf 105015911309471) (lf 486445941139456068) (lf 98966515908636))) (node (node (node (lf 1302673) (lf 116561655005256) (lf 1302673) (lf 1302673)) (lf 1400875) (lf 1794253) (lf 140203773485287)) (node (lf 118209782210711) (lf 106114751766673) (lf 122060287959190) (lf 3350935)) (node (lf 12819095707) (lf 3959857181) (lf 1826911) (lf 3162443)) (node (lf 55528894275589) (lf 1153027620231119024) (lf 61029808136231) (lf 102265856147496)))) (node (node (node (node (lf 4630683653) (lf 138550008840236) (lf 4630683653) (lf 4630683653)) (lf 8412490009117514285188) (lf 117111478853765) (lf 57731139051561)) (node (node (lf 1543675923) (lf 126459138850916) (lf 1543675923) (lf 1543675923)) (lf 7315234853) (lf 14832738445) (lf 7986798647)) (node (lf 972865490711134344) (lf 1482916) (lf 423388948615282714) (lf 3195163)) (node (lf 87045020344130017658339344) (lf 1564735) (lf 53332689952801) (lf 3162467))) (node (node (node (lf 40134926082057) (lf 109963377180726) (lf 40134926082057) (lf 40134926082057)) (lf 100617059360931) (lf 15436792007) (lf 16040960235)) (node (lf 46732801155093) (lf 7449468971) (lf 6107619411) (lf 17249050845)) (node (lf 2214830107) (lf 855785096552431766) (lf 68725987057741) (lf 3309863)) (node (lf 123705863905425) (lf 96114251527134608856825886) (lf 9445746396616225063072) (lf 92369177608216))) (node (node (node (lf 86321394720901) (lf 1523770) (lf 86321394720901) (lf 86321394720901)) (lf 468400752277372936) (lf 128106595147913) (lf 139104127590573)) (node (lf 10256632915856673923090) (lf 35737416622121) (lf 14765695172) (lf 141304291885280)) (node (lf 6375612447) (lf 1531963) (lf 139103322218701) (lf 3309887)) (node (lf 29139809902627) (lf 1581121) (lf 130307766132933) (lf 109961632350236))) (node (node (node (lf 2214731789) (lf 1638472) (lf 2214731789) (lf 2214731789)) (lf 58827831861283) (lf 1679437) (lf 139654017663150)) (node (lf 1253401) (lf 3691421747) (lf 123709622509781) (lf 3326217)) (node (lf 14966841503) (lf 8389091357) (lf 69825498701911) (lf 3293515)) (node (lf 99517145063587) (lf 1153027619828400288) (lf 4353927054535982366758) (lf 117659019165736)))) (node (node (node (node (lf 13221568645) (lf 105565196386356) (lf 13221568645) (lf 13221568645)) (lf 30239321546787) (lf 125908377182341) (lf 128108608430249)) (node (node (lf 10335994003) (lf 1884262) (lf 10335994003) (lf 10335994003)) (lf 130303739125901) (lf 53331750395977) (lf 2072795)) (node (lf 972878685320454280) (lf 30239992635415) (lf 1827035) (lf 3178785)) (node (lf 106113677910173) (lf 35738356211743) (lf 53332622835744) (lf 3178861))) (node (node (node (lf 92918464454789) (lf 125356540198966) (lf 92918464454789) (lf 92918464454789)) (lf 1035923583082487970) (lf 44535120453641) (lf 1941613)) (node (lf 46732801122309) (lf 11879702695) (lf 51132995625029) (lf 69826438225983)) (node (lf 6241361941) (lf 101717107974297) (lf 68725718556701) (lf 3309867)) (node (lf 2617548835) (lf 106115691405471) (lf 7181492323) (lf 102264782405656))) (node (node (node (lf 95118293049477) (lf 116561118134336) (lf 95118293049477) (lf 95118293049477)) (lf 97318121824393) (lf 7969930299079227113608) (lf 1135037413527748780)) (node (lf 100615582834835) (lf 35737416572945) (lf 52232641372183) (lf 3187075)) (node (lf 6375596055) (lf 12819325083) (lf 121510330736797) (lf 3227973)) (node (lf 29140078370853) (lf 35738289045536) (lf 127558718357668) (lf 125354795368476))) (node (node (node (lf 5435957257) (lf 125358553464916) (lf 5435957257) (lf 5435957257)) (lf 102816082665643) (lf 6241755205) (lf 811091)) (node (lf 18143619751945) (lf 3959873587) (lf 123709622509721) (lf 3211535)) (node (lf 35736342749209) (lf 4362444829) (lf 69825364451359) (lf 3342673)) (node (lf 125906229436579) (lf 55531042054213) (lf 1071984270166769830) (lf 138549740404776))))))
set_option maxRecDepth 524288 in
private def p2467953 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb9c5264a378dbe1d6a50eca41147214941b886af097a0c241f68351146e28b43028621143928e635784bd0ace0c240d782ef00b228e451d4a419482291e35784bd0ace01c40d782ef00b2052428e856508e212541ae88c2947b0e1c51e88149487031c0148116947b1abc25e88690372290c51e8a4705ce293a528ca4b00e5293e1b886af097a159c526c07310ae292e094836305360522524c3b70eab1d5403647038f521c0a523c6af097a21a451e81b9145a28fa522c4df0be9290e51e8a41877e28fe1b88856947b1abc25e856703720bbc02480591477024c24585650a3a052251cc1af00960d441f64a378d5e12f42928371146a1efc41980b7121613340e983f90d6618fc2e685e310a528d62b38a2d028a067c039827f06c5211e34388469467079c4084a2d8a3628b4518c4950ac928be17b897a943b21444198a1d10a528b62b3851b0aca125c0a48937926e0aa2515c68b0d1a20ea514c85110b615dc427456b8126125c02c856a944f0d341fb4a258b0e13f42774a23886213aa510c4b1098d287e3548474943b1a3417b8a1d121613342e686b2943b0c3426189f10b93131c2e48684898719fc26185d29437039c2774a1986660cc4071891e837306ac0dc8566942f05cc0394a158a3213aa509c0c709c523ee1f883f702e623ea508c3c5078601ca507c1eb03be1fe23fdca0f0c3218343fd4a0f8fe6183c43a4a0d85e223ea505c68d1085282625884e4940f191c44c456d88e615922b3c56d08de159a4b8c04512e128164aa888a9407031c500c56f09dd27fe0fa8283054927f614181d093f704b40a549f9809609aa2b8c4b70ae213824fbc0590352054236ec7b10dba00123afc7af0ebd27d6068810293e7032408146f58f5e1bd24f8c5330d6523fe1a088fe93df0d1c18c49ed86fa21b23bcc77908d927ae10d833893d30bdc19449e789f224ca4f2c4f909a5278e251844892030cd419982cb1201278605b810693bf16fc2e088b493bb14cc26449d1805227424edc0cd019222e24ecc1e7121526a61ff89a893af133435983f90c7e17824eac30f0d0613224e9c2210be9274610d8256939f1aa44e6c6ab08e9272e0688699064d272617789c785ce01ca4e2c1870b411bfe37f806c938716e42f849c189ae0fe422349bf8b6e122426849bd80c60aaa4ddc0e1013d26e632d8988936f08d419849b5858619da4d9c4b1099126c619d8312935f083c18b49ad892617824d5c0ed0669211e34688468ee71dcc23649a98b72173a4d3c0e709e126960c98100930702744c149a38a6a267a4d0c5d30cfe132a4cfc3ff099926760c3899b806e041a4ccc063035605424cbc0e7068a0cca4cac06302a1264e05b84ca932312640a8498f821209924c6c69b114d2596493869d12c9262e20d85e08eeb078412c46e988da1ba43ba498980c60ab24c3c223074e0c924c2c2c5039e0a2a4c1c16d0265260601b810292d319842138602803f25a410582690bba177c248801f084525fe073833492fb10c430d860092f71a5c112832492f3182c112825292ef0894308825492eb152c26b497386920c423aac7030f521d524b8c20b04d11c2604780728187001406186dd0f621c224b7c21103fa002a4b6c69f12d7106c23a49698416107c2ef496781c601ca4b2c8b7082213424b1c08f058601ca36fc6df0ede11b24b0c5b90ba1257e3d986e092bb10dc30f843292b701f403d83de92b318b431785ce92af05c4290858c92ab12c42714953888e01fc2214951833a01ca4a7c67d0d89253634983ab064d24c6284893092971a742a7493784fe24da4a4c4150bb5251e21884f4928b04b404f49438cb611d24a0c77108d924fe1e78072927b187c433493b86ce2162319c63306b524e61d5886c926f04a40394935825a002a499c56109a524c60d68116925f1a8435388a8877f0ef41df492d8aee1b12495c2e500e50f461e88332925308cc1e6832e924f1a7434f8474924b0de41b2880492470f241e5807292430eec199491f846601ca48ec37d0f91246e1bc837d102d24660fc8268922f07ec18b4915846a09a2489c8e3113d1dae3d4876a922310c4278490f882a177a486c22f0669242e17b830e92131a34483c2f7064923b647680d8877f0efc03948ff846623fa482c22f065d240e160890182d201ca47fc3c3065d23f6283888091f70ba403948f983f2002a47bc34b062523d6284889091e71aec478c69d116d23be25884ca91db1c3438bc7b30e2d23ae40a82eb10d123a629a84cc91cf1c3439dc7b30e7523961a5834d103d238e2dc86070ba523860dc88908d9f1b3c43148df86920d2c3f847358f521cd2327c64f119d23761d586c491b701b423686ff0f661dc246cc653116d235e2c883d70d7a1b6a46ac535031a1672078c16d013a03c2469c5770b3923460ff82130015233e32a8474919b08942f945498ab2152423a48cb8d2e17cc34083289193016415647078eda1bbe03686ef0e0d068e0d181b500e5231e29d859c918b069c0dd807291870ab415481cd051523062a88474917f16e445ec1e30ba122ee0038009042d22e6002806d0dc21ecc37f46e5800a1b8e37286e2916f152c2ae8474916b001423686e30f5e1dca1aec35d055122ce35188b18d4a11d2457c1f7040e002a2a7c54f0ac611d2456c8990c0e227a455c1f70015) (q (ReplayFast.packedGroup 6 0x1b9436184b50cce19943bb8684958b05540ab86c495731c7c0cd4ab78d0e02dc17c830f03ce07940eb836f15822abc5428ab71336040455c83ad0d86199c53d8ac381321b8a55bc0b70d0e2a1456082f9061e079c0f281d703a60db418d8ab7155e1bf403686ff15721d0439b829d0c3200dc17184b504ae1a14264822d0a6216fc3c14abf860a2afa560c57b075d2afe0ec85bd09861a1255ec1d903d20a7425a8abb8d0a172c2654ab7875a2ada55cc6ff0eba0a7425a84c9099614c42064ab78d8a165426683f91132178432b8814956b19842fe4ab387361b12558c39707d92abe259852709910ebe1d786c4955b104c30d85da955728dc2054aa987ee0fc41e289c8954f086c06383389467077c5194aa5884e19842fd4aa38d3a1a7c4ca8474954310b42704a9f8af6036a54ec3a3074a1baa54dc4a50dbe1dea54cc39b125918de218897d0bf60b3433b823d0c6e072c2ee4675815602fc45a42c3858619d254bc527152b14c43bc4a938946127c543492d8d2224b2548c6eb0ed210b2547c697044a182c2dc85f4951b185c1ff89a0951701b4381873f0e3609e4544c12306b52a1e2b9857b11b52a160188a838322041a540c02b04a929fe34e869f119d29f625a84c88ca7196c329847494f71b0c1ad82b70c6201b43d5866893ef185c4fb4a79800a1cfc13c48ed813223b40914a7783a60c5a53ac3ab0d260bfc4a68a6f064929ce35d8a718d3a1a7c4a14a6f8446087c4ed4a6d88021332535c21f03aa0952383c707085d29a60f1825894cf1a4c1924a6582da027407a492b85da24aa52dc3bb06860fb44e480e306652506175834d07d91ece28d855f143d1ec617d82fd0dc91ebe24885670552124c26b4491892a124426b409382520f3c1b1403f807e024a3d4c2e705de1e5a3cdc5bb0d091c062b985770ef21ba438086ed0f3316f43424797877e01cc09483628f2b0bdc19347938dba1b9439487730c8a07c23acc69914b51bb63ac86ec8e731d6439c47278eb21c9a38ec7590e391c4e3ac87128df71d6437d46f78eb21bda236c79508d901b63ca806c800b1e5400247618f2a1d82392c7950e491e1e3ca87928eef1ea43bb46e78f521b9a25dc7af09751cce3d787328e571ebc395470f8f5e1c3a3b4c7af0ed11c163d987048f071ecc4a0429d8f660a723c0c7b30f0d1d763d9875c8e931ecc3a446f98f661be22e2c7b10b891bf63d886fc8ea31ec43a8472f8f621cba38ac7b10e291d963d887648b8b1e5c2e247778f361712382c7990b8912ee3c084ba8e031e0c25d446d8eee11b2036c70500d91bf637e806c8dd71c0403640058dd60012373c6e700091bb6376800494330d1450c48bf8c1622fa4dfc551137d25863038960929b0bfc4a64a638b7217ca530c8550c1a212a52fc6d30b0e16c2143c389050e1f8a52ec4310bf5296e25880d109c51c0e381806c949703644afc00512be1c32520c6d3112124de34388a68eab1d541da4287850e28fa370ca4114210a1e1438869028e0eec5254287850e28fa14ec6e100090a1e49b8869028e0c2452d83ed06a20a1c0a8820303ea0a74005812d06c5296e52083be93ef0ffc2234937828e27dc49b8a3e938f089412a4937938e24da52cc7fd14af185444c4a5580fe09624fbc869028e0dc44fb88568daf164436b49f793ee0efa528c53313a9240e0478902949f1a042e84a4b8d520a1c0a88063053a11d40988362850f0a1c4e3c9c702a1290602c81508edf11b43b787b10f3e192a51cc681061d271e0318a40850f0a9c4c4828713991e7600285c50dda1d643ce4937938e27dc49b8063053a28e249bc9370299290614f8a3986c604c450f4a3580c611d24e3c2ad00b20ab4153805f04fe0a0c039800b0252037404f4285850a07424b7c6590ca211d2371c123000a1b8c38c477188da19a43b887b30f49051e1c38147102915ae17882e907e2067c0394147828e28ea2b3c495092e0aa20e6c61510c9051e51c8869028e073451f448b816e27520e6c6af097a146c2b28497039a0b9c1778073033e04a40a4421983ce22620e6c6af097a0eec28d830914820fb41a08a410aca125c24a82a9131207342458a3512de0864156801d0ad5051e1c3814710290d761e088a6828f051c4e38567147615241ae89d786e2212a1aec52506e21efc05b89d5099a074c1ff89d710a5051e434856706e2215c1c481470fc506e62c0857d11b5051e0a382ef05ce1abc25e81b900e60efc52541478d5e12f40dc8a4f028e0d741df4a4f8a4a293a523c4c3098d159e1c38567102929060d78a348e3f1c7c0364a2d8b3610ec270456786e2215c43486af097a159c5168a4105de0b9c039819f14a128b64348a2d0d5e12f42b38309148e28d40d7805907da146c0a483510aca04b44ff84951312294e101800a945b21a435784bd0ace06e4516851b00b215940a4848b025a15ac01e849500160a0c1544a47948e0efa51ec06d032e1c7e37e87b10e3d25be0a482ad025a25ba1aec05906ba05224e3ca3d138d293e31f86b2949b19842ff4a3d947228ee1c487e2947328fc2a4c6a90a91051e2928549050e1acc1b1863f028e0aa2279c43109e528761df8856938f0e1c4348a3d102a1abc25e8567148228e450e819f138e290451c8a4106e21abc25e8a3510ad28765208a3906e21abc25e8567143a) (ReplayFast.packedGroup 6 0x229c0a8814b0d0e0a84090884305fe0eac31945c587ae224436988a70d0e250c1398add0062041c08180811322095c4d8884305fe0eac06482250d8617143afc6310e2e2a22398c36b10d11c9e04081068b0712cc263419b955e26cc542899f0f061df43c784a50b42166c0c0858481971e0c3c787790e4e250c34388db03360eb44cd8101020e1b140158583096223bc065878a86b316ec55e85cf097e1a1417f830706b20a7431a87310cc608b2139c9430d0e2b743af827295bb0eb4332c6650d8509ce55c86ff0dd6266c08081070eba1c3c01582730eee10340018adc84e716ec13985d0960f26bc40a42a180b20cec50882a0960b06040668104960700dc22342a186320a841f64a5f81f6095241ec68d1456211c41e8a5f106d2c0617f8ad095ff087c1d5832495cf16f45734afd8c36177257dc0530ff92be627e85b091af256c46b4add91de036a464c8c914211d7e17f83ab064a088c10f86c50ebe25340648add13b61bfc381802b0e2e1e440838123030e2b4257bcaf50dca1dd6015877495eb075410f825295e70c94537832695e31ca40f94aef878e0cec1f8418f831e1baa561c5870b652af601581e904b129c602f8026932309640df825680a7014c45249438d0e2b0a467c187020109ce0ec827315791bee1d4832684e70c1c372405391021f1c1398857131a014c30a86bb0d3a1a7c467889880a7014c05a80b1016e20b435d8a710d3a1a7c18b881503a60d9c43489b11322253453a80fb0a830b6c12c42718062061408340538d761a7434f805312860dcc40a40538d761a7434f88cf113218fc53888150d0e2b0c0f189a112c2174420284090cfe16f42dd84c900a6150436086c507560eb433487a70f5a1ccc377822d05b6094a029c527150a1e0c3bc86ff0df60b5413880530531297e27e8a5e95db1a2c4aa499188ea26443e84aeb94e6201a139c27310ad2ba61d983b10dfd2b9e0ec85d095cb00c446bc18f020d09ce13987c68e8f074c12945418ebe13243a3854088d7094c008825684e711ac13980b111ae0e5418b8ae506ce21a2572c7e3102a05440a5891700c60834005812f15c31a7423a4adb901e083c44740ff84b203fc1ef48d7816216444c686bd0d0e235c56d8031032204145728ae10c2a186430786db136221dc44c889f10860bfc1d5832501a2086c4be888a95cb01a416d80850b3e16842b984c10a622b944d887e31086052c17f83ab12f6048436186330ee12b963ea8aa3100d2b8e031892695c329dc12c4adb8d7a02d456d86da95bf0acc3614ad7806e095256ac5270b3922562e085f48aeb15d42ce427388d609cc4c646d58da21b5444a46cf8d9e21b2566c47b08f21332563c8151543195c44c4a958056041a3ccc0050e9d18ce31986848f171de436f86ed0eb60c143cc840c8f0b120426647418056006412c42738d0e2b0c139839b0d8a1b0c4af83690ebe235c20386670cca1d042c1878f0e2e1e0c3a38683096a2b1a3a3c4c908fe132a3a0c4b111de132423f85418dd21e2c2a044078ebe1bf438187850f22160c25888ef099211fc2a0427384e62a142034715853a1cc22e2c7310f1e2b44116427384e6101e43483958daa2242139c68715862abc139899b0202041c0158a75072a0eb4361892d056e1994203835b0d060c1418384c90dda2a52203caaf0132036c38687170f06048c29888e908f216821cac6ff15aa1bac3b487030e222abc1ca80db096215dc27086850d8217a421643958dfe000c25a877709961a1420285bb0f0509ce3438aaf15860c240c38273075a1b1436185950cce0adc33282b3099a132434184b514f6048c38c871b0e2a1ba43a38407090612041ca86e503aa0a62139c687155e2b0c37f86eb0ed209cc34182ff060a0c1c26484cb053a14c42ca840108121e0c56686c10cc62a82139c68715861c0c38886ff0e2e1bf43a38741030e2abc1848ad70cfe12c425a812315ba036c4c0810300560a742e28adb10ba1f544308adf049a07245518273100d2b7e2e28adf03920e5410d822110ce25f443289a1080a1744321878295bf09cc0e182e304a52b761d5897b14f52b6e53a8ad99362210a56bcaaf09921a1429885950f0618bc3604ad5860a0c1c14e4ad3827a1322568c3ab13961b143af8582959f12cc34246378c3618da3c0c2d304a511ae235878115912b3637e87030eb61c4420680010056036c0814ac990d22ade36888a688d711ac55b80b710592ade3438ac3156e00c45428103020e063c56483ab01921b143af8acd103e1b544134acd85f20c3c0eb81e513960a74565c78f0b052b2641a86d510792b1e0918a7a95872b141d78100956f20b417c830f03ca29d4421446b8f0211aa4afc2df031e0f7a3c4c17f02be04023c0c36510591d7e259851309911c8635e85910db517b62bb80da88d711ac41645c583aa0e52235c31b0d0e02dc17c830f06de075c0f281e7156e1c8403480670062040c0838081010617ac34284c90996171423f86190892095c2f6822d0e621e04382846b0a8117ae25884b512be036a2e2c6870d0a1324265847f081a1d6c3af87890a8211ac28985c50d82183c2f582568e431c844cd8101075e1ddc1d686c50d86199c53d851515850ebe0af83ae8eef1bf437f875b053a12d426484cb08fe1032390cac503362ae43908723075a))) (q (ReplayFast.packedGroup 6 0x1e5e1b88375100103ce04e80f285130eec1988233045e2e1417582f10f2e1aa41444b8d8d1e0e8c5c5c6670d8512b624684ac97130eac4964b878ef612925c2c49707d92e0e28a812497031a4c57486ff16ff15ec362404b809609b25bec193133503ce0b680f296f7141c26c48f38c2e23ca5bcc267011a09a25bbc0bd015e1f0a5bac38906f621aa47cc20b11f12dce3438b7187421b120b2c1650e112dbe16382cb03a126b624c89ac96db0d241894b6b83ce0bf4051830e8a5714ac2b9859c962316ec588433781c60cda5b4c0e709f613c25b3c5250d752d9609d813f0b4124561a289148903174c2e8848108152d8e15885a10b3a02140b086ea96c31ccc3754b5f8082002a52ec1dd0dc925f60f385d4892f067c0d7807280cb052c0a4849700c90b364be82cd14b9289e0d58a2696bb01fc03d859e96b72c4c2704b5992f6089434085f296af198c46d4b558852139a45cc223043e22e25a9c52516692d46299859c969f19040ec88b4969b040c5a5c0a5016a0a72586cb0d02092d2605086e4873f0e7c1ce825504ae07a40ec82df13b61bfc5a3c88f06512d161128b4387421a4c4834b418356046259fc5290ee52cf628987709677149426948f387fe23ca59cc3a3166f0e9446d4b3587f2135a599c187118d2cc624f88da965f025c06b4b2d8e1e035a595c20d00152ca611c8338964f077c12c4b2589621382591c2570052047204dc09b01ad2c861fe8442963b031c2764b1b8a96134a58cc0af133919d629385310ce92c5e3768762962b15dc2cd4b0b83260f7a4c3c1af05e20fda479c0b7130d236647988d914e525b64b684d695df0df41b5881c95bb0a743b3842a95a307bc1874ac385ee0e841934a3984020c424c3c1e71472261a55dc42b144b1da43b9498783ce174a4b3c4d5091e134a4a1c02b015a041a321c34314220cc4199823b12cd18ce3218632917b12dc25c88b4911f0c04181829c907b0344195478f844a095a3b0c6910aee1b023afc64711790b36166823c8e83173c33f84c68e6b18bc34247318da62b0a1dcc53309621a442bb89dd09c603e42ce43a787520e9c37540cb90ae2bec4238afb019618541dc472f896a132a319c5bb1179032e42b8afb108e032c3e3415382a6057c2ce45c98e761e94334419b8056040a065c88115f6066c39880cb07730dd457f4307855e1c7213ac307043b12d434240cb86ee032c32386410c8a087405280b504ea1722150c2bb0566094a13ac6470c8a1904299852d098a02d405287830ee61d9c1508abf0dc9087606586450c820ee426484b30cf609d43b9821d11b6250c56e43b98d62032a150c68b0d120a842178aef160620f2139c20f0bc1032e359837506ee14cc296853d04e6032c05280b5162a2bfa13bc2b30ee1032e18483b9019601a403380310f0611b43748103020e1c3439f872d0e3602044c8825904ae09e40f980010e82048c26588ef0d06036c190835a81970f5c065827715ba2c6417f898711b50ee65738b09077218cc0188773020e1b940408307096a2aec12c463396120ee41eb80cb15ba2c6458e88da877319e433d86870d1a2c2c58d427384e6131457f83598b76173a139c30906b209cc03480670062040c08380830102095c13b83b90c660bfc568832101921e3c3af86c28c67095c12c89910c66112c25f874103e61ca439786dd045a0c1c2df86848c6718cc0008741099623bc33f80db0e221dac39a842b045a198c2f8463383e617ac39684cb0ec210321dcc27704ae086c12c8991018e0f5c18483b90e8223bc2258b19044a229c319875190ee222c4be889e8c67223c4398a25110d0ee60f987290ea21b7418384b5019202641dc863284ef1a1c58b8a0a84e70f5c1398b1714162b7413b8b19163f0bfc4c34b1d85fe0e9c5794add96321bee17f80cd0df519b64c08153133509de58b83d715721bbc083899b0eda1d8c3d6802b081a2c6441e877711de087c2e18277085617d4336863486b30f5c57385bb0b9e12fc1ff8b1b0d0e09cc56e8031020e02041ac825696372c5c41e868505fe2c664218b1795de229a58acae711692c4e33f85f495e31b7457842758062133408385cd0102096210ec275014a02d4372830503b216f410e42758992133458486830cfe12d42e686e5043b087413a81c896231dcc2de86e48e631cc457d4b0f884e13d257cc58715f12c3619082568337066c42b4b0b87fe26044cd84cb02a617aa0cdc19b0f8d232646483ec961310240f489a096030bfc2e24a8981de01ca0cdcafb0336211e1b8882c90331bfc036829d0e8a0b8c4c847e786d60dc440f419b95f6066c44047a385fe25ea0cdc19b0e61192e1d586c28b8b0eac1ad419b8b8a0dd41bb86b11602066c05a80a50c962bfa38ec06d0e8a0b8a325c6b106ee0dd432285c885431a1c42387e710320a840a845c98fc620540a882a110861a3417f8abf0dca1dcc25985c88337132426686830cf612cc25a848115122a143bc846d0e3a1e8c325819b08122b0437688db02460eb413a835a960317141ba864115ff205456dc9af11311716359837506ee14cc296853d0b8a2a2405280b515b61b4c3f18815114e1de40a886870dda0a841828aff10852b6e3b986e515ce2b6c18b4a8991221b4c45387830d0e250c3c789b11602210a2e2c5c50982224436987e3102a) (q (ReplayFast.packedGroup 6 0x2dc33d89dc890324dc34d86a7090219e64418371109912062408a3b1825120649b868917fe120444b86150cf112065ff893718262244353848117a6226433cc67903ce174c1fc84d70abe22ca240c4810d16305e1b8884e97ff24dc35186a50d362ffc3538a3e97ff25ac09a8bdd09ad12061848679087213e4218891109d6295c44c8219018e15bc5ff80b3178a12042e8875d0c8a1ac43be8c15894a166a511c4fd1445304e49b8c118d362292601c36510ad24be4348c03125d303e0638104925f1a1c4974c0d92d6135a497c37d06ca24bc42c4c0b86ca1fba604c689113d301e30c8876980b13e45d34c038d3624da600c68b11152ffe33e81e7061d23ce3ff8879113623cc4414bfd82ba04125fdc3f9141d28ce10d8397065d283e29284d88b0b283c51987e88a271684289858497f30c241ddc3bb11492fde450837d10cd258e4b1884497df255c2774b7580c62fba4f6c91b10d60e1c40348f996ea1f941be87d4915327b44544269816e269200fc61d11f2007c1344bf587d20f8c199454b9132152c43b4423804626b42114bf3884e111a2a5c8f3110111ce239854b17b92b1e56388a497db1b6c35d4beb8b3a11ec2cf4be18e1e036a5eec883170a1f92240c67909012f561ff899296c300942124941835625025abc0a301661bb25a2c2eb050d2b4e21484e0818b1b9c38580c494cf22e419449ff827e04ec2ce401b8292006c02849ef83560fb24c5c57712a9261e0f38bce845b2d8411648a382762b4a11ec5bd0391073e0e7823c910b031c273487b867e0c4a36cc0390dea1baa339c2250645159e10089ee892b13742fa432b87fe175217ac1e704a90b4618180c906510a0e17f8a668483261c1df856a846320a430a87ea811f024c5ef8bed04620a0c5eb89cf105a07ec15282ab092a0bd4047815081271aac1418bd717ba116448989cf08ee11c412086a70126262c5ea867306560b442b381fb05560bd40e8863f00ea086c44c8881113e229c43485b907461a3c1d286b30a5a2d5c2f945679226090435389cf08e219cc1688be087770df4416432b97ae0a0c12080930d4e273c23889130d5e11643558bdd0ce60b445f081fb054a0aac169863f092a123436c88691132220444f88a70d1e27c4448832b02f60f7a168c3bb05a109064e7847105062f5c12087a90d4e159c33982d1077e06bc0a842d185062f5c3d482a50396273c2b382d1092e0542120c9cf05062f5c120887b110a240c45181f513160aac0948bea914709043fe488593fe1ff243dc24105062f5c1b1812910f509061418243110a090435381d103f62d12442c91305062f5c15281fb17c1090615f824090f7262c3fe460985a6086c129432b8b6616dc2b7858f0d8a13f444288a30c1221ea191c32b0cfa0c8a17ac2a503a20afc17a4bf197e22f7e5f68bdf12252fc6141823903a207ec4164bef8ace05425f6c28317ae116448987a9054a07ec5f683d702a222040a3882c97db0a0c3d48bd7054a07ec0e98459122606cc0d58881105a22443e380b714a12fae24a814c97d312c406884e497cf1a0433c832497cb280c3624be381560a7222cc6a1114a0a0c5eb891717c61164154863f105a2f7c1df81af0d6614940a84be38506245c3d48be112271a84452445997ae1aac1418a1f08b2072c24882aa88b31aac1418bd717ba244c50f855f04621ebc1b1812908b205424b1c37d106911664b185fd09a6135c22c8628846308c44fe498b925627fa489c9170d56287c4c586a10506018c2af849109ae1ebc15583f90f52074c452891310520df443242198ffa08644164be1905a2f7e1be8868968b229c4168869113e2d144214bdd83fa25bc155498b83fa19644c54bd997b20f7a5edc2f713952f660c9891d0f752f5e3558063143d2f563fe88990c16227a5e9c8990c2e21da5e8c03513c5299e1d58a668adb11c42b64bcf949e0c3a5e6c0b516112f2e0528a7c877b0ef41b14a55810a29525e4c53309992f1e36282bd0d812f160c88bc3806204125e0c06d0f552efe0e982a0977b09fc1524bbb812e0412099c16f0265285e1fb83f10582023450b4bb9812e036a5dbc7030e22036a44ec89d074220fa5dac03702092ece0f281d70dc92ec61a183328e3f1c7c0cc4baf80c605325d6c1fb16552d664a7897a93fb07d44fe4a698c2e29a21cfc2250d2e00dc1cf8b5897470bdc34b82250651259e4b389ce95871a4c5614b59844a1a5c01b897b065625dc12b830103d20b7c16b89da956b086c55a465f8066278a32ec65d08e2197a4d4c69716b120f634c883c808b082c022428986820a224b8c3411745007e4b8801e859b186c16646098c1226a236ac65310291b3e36a86ce926b05440a5805f12692eae3778a969753081c18a4ba7882a1352467c0d1119d12b620181ef0ba501163108419008a12b42f14b79846a2de2025c2f100952e9632b82ac88ab13d422a84ee957715dc2b98aba92e318844b84ba38ad6261c5084b798c3a1802134cb79009e09a25d0c233079a0cc25cfc5630d7515ae2b583ee973b03b427a4b9b894606542d04b998946167a5cbc12d029d2e56251844a87fb0ff420188b497270cd40b983309723255c27a4b8f87ee0fbc1e48496970b157c2a6847496271354269848f0849118658984e4808b011420c84608f2f1e5c417836d102d) (ReplayFast.packedGroup 6 0x5440a4856d18c604c423a833914622d7c4de4c63872e31363628baf8ade13d2598cc4d103e3064626886310da1fc440f801b10ce183c5d788610aee318c42f85070ac22174214876109ce15c45e886630cce135c49683f902ba2cc42214c6390c621b443384b118761a8442482f918bf1d842f48684975f039c280843518be201c34e869f180213d423a89570ac62eba630c19d0291317e40f8c5d86da316e3508848989b313462cc82706ca1a844284c4d914e05de0bb80e7189905de0bb88908e3f01ec38f4c5782ba2d520bbc177114d31563f084290fad314e411837b0fb131464128c4f86f61f6a0bbc177189b1a84625cc491532215a624c825188f0d9442749b3874a15dc4d98aed0b3a2cbc0ca870f1539310e1bc881482ef310c19a801b06660b2c28084350d420f540bb84f498873104088801b0a0210d46214c458736215a621c69d09ea255c2a74c418d4230e661c8c3f86d219ec40e4c3991e61f3a619c80106fe1f3a5afc2c5047d262e446898b1105006e43d801a93fb1fdc54c87ee922b031c57648d996ea0e0446c401b90d2224400d882c90b715dc57680c706690bb611a892d072e0cc2099cb5f0229006e1b2801b11521a8442d401b803630cc1bc82ed122a27f40998c0a93fb1a845fc4915868a08d4365850b101627f419a804d0c3e037c529891485db0d1411a85e5063603dc25e850b0872013430f8c3904d60b941768b9300e530ce1a2823512fd035e0c58b98803721a444885e5063603dc00d84390a02141c06b8831104a208c2bb84b118762bb421687670eda1c4c04d8c33187b16745f585270f05026e3b0892d0c5e0e9404d868481af035c47c8c198d4219ea06bc01b0a0e140406b88a9137e1b4c1af837d011e22342bb8c2115da002c063805f180205446198c18987715dc59240d78036229c283888106ca140421c85e5063603dc350884f1452035a61cc379101a15dc06bc4b115da138421687670eda1c4c619859d17d6149c3c18761125a18bc1d2868505fa035a619c3db1259006e00d8c33186f23e441783830f9d30d61c488a49867006c35088f3103a0da43e749a38a6a268c52380a90176076437243618dd62a7416b83de80370d8400d8c0a96eb223454c885880370d8400d8b751062208c27d8825186315dc4968c2f86be0f6c60c841c96eb0d845fc441d9842116435486ab09ae002c20e847491b3203454c880486c3263400d86a106c2207441184fb0ceb2a6441243618d42006c1b04609822215840a8869d0d3e30a426b896b092610921b0c6cb0267249436d88d8807b00f41b28bd31096214c030c3ff03ce19d200dc01b0222044c0998c0b00c2023c1afc91b105e0e044004061897a308428580e718561aa43558bf91042002c41784750c320e04030880102a20524247835f06c2009c19c8b7503a61822615c7eb06fa1ffa24cca47113504ce00d8111097a142c07386a109322ca4004869d0d3e04cc2a744998036044425e850b01ce30ac34e809f025e11d42b1815109322fb2492c925103a0d9c4004c2b803604446154c2d801a002a615c00b18531a7c34e84750ac601840a846758ba6291c54685bb0b7a19d2523c3ff148e267a613c401098d308e0c1859c98172bbc4df882e803712f428580e7003500f660587ea80372fbc19a8333022a08ec11c803d07aa01bc0b7801a807b0f3c039803d0112308c005405180de05a408a801d803a0142612cbc70ee21b025f7c10b17dd308e09681489843037c4a2442182a2009c2b18420983f08ec1e683388a9f153c0a54c0182222fbe0d48900926f03b404f8957173924be0768bef013d03be346884301de24bc49b83c71802039c5d84c1d9392205202dc05b02a1306e1bd87e2983314942ce4c17807a06a408b4c13883e1352604c70708912ffe247856495f3107c10885e09243039c4904a4d8826177a48cc22f1231015e1058057004d28ae024807281df03bc3e34a238082046a505c21b084e293248ec91d0f812576301895d0bf926fe18489bf0fce0df442449bf8e6221aa33dc67b11e70dec1b287d2918b14cc45248c1982e2232398c36510b11b4e42f837d11051b2e42f8365109919ee424836f0fa903be0778c088bf31a24345888881df1a3442180ef126e24bc1a08235078e0cc22d6c4d3089a135a2a5c5610fc5122644c861310ed1206208847481df1ff44978481091224dc07783d7028e1a94351873081df24bc49b80ef078e282a077c489126e1a24353867b090224bc49b86d301de16b460085870d9a19c42a588c515f116b636986a51802161c36686a308ea161c36984f70bf216b433888c481df1224240892f07ae24dc369868d0d461a9407786cb078e0f2c1e48a2b08ea01cc46285f9095220e40a385b281df24dc35286a30912120449783d701de051c398c8c1110103be4978481126e300435286a30d4e1a3434484890cf603bc421467b86e22152077c6d30b0e1b3433888c50e6203bc23a45ad89d616b42538434891312044978489126e1b4c344868b0d1a1a6c42288a1111a0f1c2c386a50d9a1a8c3388475118a17e451188f28bf313dc4df44898d121a2c34689370da61a6c35386a30d4a2114450888d10b211d41e385870d9a19c446280ef0e6215641b787e481df12a4246848900e6176c07785f90671120644884811826)))) (q (q (ReplayFast.packedGroup 6 0x23c0054133912204cc434454f96ba095a28cc33f105512364158379102504ce43d8132883b0e0c3f1413382661074625409b813630f220ec133083a302a228c6cb104510760998c3901ce006c34e869f09de255c2c6819d0a9d0cfe1b28854826721ec09982c786f620b2099c451067e04cc00d86a1058e20bc2b6882306be1aa45c2841c858f115c2bb82c7018e2bb44968c2f0da50b1e4a282c688af2fdc415433f867e11463e786a111f10cfe099801b067e20ac41280e7125e1a84163433f82661a845f7801b01ce24bc5fb82c7983e0d7c5f8800b00be305c039812918c104ce4488869067e0b1c0998313181504ce19f8133097a0b1c2f2801b08a20c4c2468674867f0b1c09986a1062630dc00d808b18623002099c01b058e0cfc18d80f7011604cc22b887b1045115e045831b01ee21ec412882f132a24b2099c6d306120df460081330ffd0cfe163833f0d420c4c00d881d1532022c412433f858e1a84365830900360c6c07b808b13fa04cc624408b81ce046c08c808b12010b1e4348457058e0cfc2f2801b0a32208c40e8a99104a114607384508a33115c4df8457058e006c246c6cb126619ea228c4f1086a13bc26984d50a3211442c6816b022d115e19f84571059117e042859e88af306c163833f0d420d7c354813506fa1b4c5ee841c858f21a416385770962284c22b4133987615dc49683a5074626cc1ec85310a4e117c5ae813311b5117e307857704ae17bc3604457858e0cfc2b68a9908ae2074350882e88af15b454c84570ffe1a843f7445781ee0c6c61d857715da15b426d85e5086e006c496860f072e0e9422b83d9091a045c0bd859f093a117c1fc88ef017e02ac1868b2f04a61c34110829c891b00a44f5825688af10a454c884b0d4221e2163c88b058e0cfc416444f8ae62b52163cc1b0036113c22b8c03058e12343cf83cf0bca039c1be89130036241419c821b134e11442ef85850b72181c2fa458586ca214a246c01b0bca2414163892f0c990b1e3cf801b0bca241449780e7067e045c0ce81a900e60b1c005823716de0ce2163c07306fa0d94163833904360afc162848d0fde216430783790bea20142dc805f15420ab2246c48d0f4200342c285e30ff2181c31245e38c1e0de42f88810891b10642f18467091a273a163c903058e0f3449287a180be0a923cfc01b0bca241449780e70f3e010c326800b03960ce41e78c028c9b010c073864d14551e7e2f28905125e039c08b817b033a06a403983650f3e002c11b8339079a215a3cfc02508ce1274500859e88af109c4d3444f80361794482844f08ae269a327c64f1149113e00d85e5120a24bc0738117033a06a4039844f0c9b002c11b8339079a300a312c3790be316e41be89610be2238c33184050c9a1e843cf87b1159e1b7a227c4f1089e1894013805f188518962f286250422310a482c435134d006e00d88a683eb07d449582648adb15dc2b648fd86d20d943e74057808205a417282030466099200dc01b1121011620c8057008922a648a8950803721ec00d417789c219fc3628a330be9006e00d886882d3010448a8951022904ce3318760803705a400d817711fa04cc06380e7120a22a4415882116aa2092454cbf717de139c21483b586fa21e2099c17702d20ed400d8435115204cc482c577180104ce6058133120a20ac1be88a0920b23e459b4133868a24544948c21127e0d1448a8905123e067409948a991522cc23f0c7e1166e313c273837b18a9314e6298a290aee0d944124c5394621b141cd884b16aa213a5d7c4fb10492cde41087cf104a10a40c687610cc6199c496857101ae2fac59b4b3189f6314a596c397125924de2148446922b011c598416982d224dc2808baf180215dc48a8b2c980320945f7c37d11192ebe5ba8b5f86f62d7a5bac7cf06fa1f92596c3b5009a14041a28b2d022924de25e801b086a142c0738baf126d2d7e1c1882e926f0ed425e850b132e0e5c362416982d224dc28080c715662bb44454b318352045233ac675103924de0b4893707692cb60d4819d123e0e5c3628ab38aee222a48fc91f065d24de280804d068a24dc628857711aa1f8a49bcbef02290f563618b8d0cc62a1a0b4c3b5068a12f428580e706660cd4165822f003610d449b800b008204540b486a107a91f86415837b0fc128c655988549153039c1a2833517de24dc117813290db198c54943b590f60ed22b6c53311510ed600d8b310ada207c436886310d60e244358867063603dc1b88a3110c215dc4968761178e26f433185370a6614a43c1885f0ea6141c1da8c5710b928c607b80e709f6140442f84350a662ebc4decbc70b3a262e2cd8ac51063020c51e456d91222cc461b8b3100360c6c07b856d106220ac3f5882f0c1e262c4128577125a0e944ca88230a0e208421484e117a2139c25c8b2d1539265629989b2931720bc07384fb0a02208c21a8533175e22a636283db0b3915b65988c2b166222a400d8b310ada262c36985070ff6006c4c586d30a0e2fdc1be888d10f215dc2148761125a15c45e886630cce0e9446d83db17d5262e45484bd063603dc1be888d16ea262c0638379125a205c4d98525139e30044ca456d966213ec3698b3111522cc41be801b0a021fec1af8c0b0a0221e4030889b086a13ec0738093180224dc005805f0422) (q (ReplayFast.packedGroup 6 0xc944a783a1064a2f9c1298a4f0ba60b7c16b86c30c5a10140dc4463844a183c5ac867317ce29120e6c3a1044a25ec5ac867313520c04181815f0cce036438687110f3e0a7204dc10f00360d3c23185e5013620d43f8885f1022142c43084390aee255461d80d5125a0eac1d8832110922a445ae845f128a095c42d81cc88bf020422f4811803620d408781110a02217430c885f10220eac424894510b6219444e800b011e201c0f18a4711df14cc473c6a110d5227630c885f0842201c0f18a470a6630a443548118c32217c2f2881110ca22744738807062e074c0fd8a4700161494299809f025e0544435869d1469239e1ff81e30c66291c2e985310a4e2f9c47786c2913b217c1ff800d0842201c0f18a47151a174c29885270d022c4404b83269023216c4d78945100e2124480837510d5026e04d87fc8e672a4c22141bd87fe175452385d3090a149c2dd85bd17ce1dcc36182bb0e6608aa04dc4630bca006c07b81bd09b615dc285843910220e841d283a3107212c44aa8c3b085a2a443b3876d032a1c4c04d4811925a06f2210c20d062d06f600d834f021e044c08881bd07420e941d18465107620e44a28501106e186442d889d1022200c047800b041a1082408c2d903c618cc5348a47006a2eaa210c21700be108237ac84b06ce20220dec46300360d3c48281bc8ceb223c19241bd8cea03dc0de850b10fa221c21c83170c2a074c0c182df05ae0b644068b73041a07ec2bd800b0dd61bfc04a870f01b20c9c340888f093310242e941838c2a0f7c12982590306065411186eb0dea00e40078b08837b19d4087811101ee14040de441987fe110c22385970b260f7c1278a46842f017c0a88149004e14745ff41bd97a604d418b81bd10de21fc10b8499051a07ec5b9800b0ae615ec04a8419128a027c213884d02422f4417f8283163e0d6c361821f0c622a2a24cc87f03a6179440582d914d218cc5b983df04a600d42b9857b0b2e088c46d87071641085e18b81d30bca008410681511016149416c863317360f7c129818304461c1c5b98a870b2e2c820dec31717a612640de828d03f62dcc2bd8217001602544a2809f1096048417f8283129a2c7c1ad86c3043e036431888e704f1085e0e982171082002c44d894506d6214a10bc1d3042e149455142179736291c0058945013e1a744298121025e11d417f8b1f06b611dc3618631150d06f60e98bd3042e06f440882d907be094c12c8183032a088c5b985950dfe2464017800f002626844394919853a223c25a8327012e1322408cbd3102220244208b7289330c5c0e98bd3004208340a881490a4a147448c891f0702126443c491f9022291c40449198ac62b82482c9af062e084c0ff810f1202002c4a288a506d60e0440249018d3a1a7c23a85630caa2fb233ac10f107620e428088370cea20fc30c86c511b329dc420c57b0ae60ffc2e98a470b7614c42ca86c30f060f7c15082df0dfd19d64d78317042607fc33a44638036118c2bb88d910ce2dcc42048ef84461dc246cc4630aee006c1a7810f11b220d43f8885f044a12c45ac828312aa212418e894510b621942dc868491b3118c00d80f7125a0e842328839132a06a2231c01b021e118c4338889108214041d084351899118e00d8463110a21742808860910b03dc442850110761fdc455c60f07421f82442c8370fe60e843fd87e088c7006c1a7810f0872118c285446587420e6c41944638036118c41a87f110be08941418849128a216c232886490b7234418b46759006002c1b3809f025a20ca231c439086a118c33a87f508ca1fe233ac01b10b60e8433a485b803603dc30886750fc308944bd867313520c0c4a786670af603643868711111e1e7e38182df08d519d641c883f08cb0ffc53b88e288c70c5c10981ff001610665c8809e85db26bc40141f587420e6c41989af10060e040d4c6a1108904ce589802509a9006e00d88a6811708445384045868a022c442804481170134020831504122c4a022c315175222aa00dc87b112221a402281330036022c20c834505da3002045c045186e01140458133068a006c23180c701c606a4023804d00e62e8462941a988c6038c06f8345023e06a40398233174223640fa82e514a60992231c34502322454480408b811604ca022c869003604cc0228419068a0bb44454419846a0d1407389ab121a288c0054177809a10543108462808b20b460d8133008a006c477893302ed08be1fc85d482ef0d14026888502ee2094411857710b62bb41178233018e05a40054177868a0134048857715321a844268aed018e046a048c6a1188d01160998045003610d44d38345012220ac41088250c0e10a42bb817681230d143508c470aee2a64518884b14c21e7a022c1330036011433a808b086e0244414837b0fbd024602683450c42246423284630832002c06f811d01222402045c3450036022a33ac133003610d44d38c51068a15dc3f080c7165a0cca022c133003619d4022882912070d94350885291df0d140454045868a013444286211232002c04584370089221606f811a8ceb04cc1a2801b086a269c33a8887112e21cc2bb87a18c1a1e7e21481768ceb19d433dc6570db6193233ac01b086a269c3508675188e2a641bc88048c9b252c35d46258d4224920bbc88502ed17c64e8811c8bc7) (ReplayFast.packedGroup 6 0x13b420c88970176024c44340bb8a6a06340c488d50b420f7c16b86ef0efe1c1c20c86ff10e62f4c22880bb0ce9106630a8419093113b627689af00720dfc40a44ed858e00e224cc4a5080a11f43a040398fc600e40548ab316e1060e04a800a807300e43fe404383d2126201cc039110100f634083010606293c36185d30c5a0ff201cc03d015201840c1804301ee136c45583a116e615bc2b984ed0872024c450889713e2185401c44ed8ae6136c45583a117a613b443c887313e200e632286c30c821dc436f827700d2088c378825708d600e2276c57b0ade0e8426d8451064a0c8c18180c70d8603642768711084e2f4418b8bbf0e05010e07b84db11560e840d4804316e612342b780928087136c07b81a916e6010c43c836b1095010e2bd88ab0742186422889af00851236450836b10a9060e07b80a9007a0e84030848d0c1210e43508b730ade15ec0c180938862024c279418389b622ac42a894d018e0bfc26d88ab112e0e8418b81d30c4a060c04f82df024229ea049c0c7012518960e9889703060b645d688128c130e8430488730c4a212c5b98a031299189607b891f062e074c0c182d9175a2022304cbd301ee136c45586a116e615ec1d0845105062364429448d803603dc26d88ab091a18dc0d4885506ce26bc409448d89b603dc4d781a90dea22ac1d0861916e615ec02184518446087c00085950b260f7c16f8249181100065cd80010dfe0c9c4478683184d010e1418805062e0b643a3403d815200f402143bb925a20921a7c2bb0649010e1d08904807b0eec3fe80a909b6006c1a783a100c203dc455803d00860cfe2188093018e2442049c32304361b0c3308602808720ac19f848d1586247c04980c70016010c08d403d8152189401e83a101ee208c228887f1586241c1bc891f13b2087c405809701862f7c616403d815218945e983a101ee136c43a8609007a20a41ff870b110a1b0c444821b12d118261d0882110e6241c0f389d9030602ac05f82df117214662bd8b728353247c42d40a98036210a030c0610152146443140a9815213ec2838061003606a441a87f10faa218442e857701ae24b41d583b307622124377806d0f5a1d14304881f0d4221ac1c5853b0d661b04403862d135e0c5c171866910ca074c4bc46098712239a0d4c01b015213ec0308609035224a444541a9831a20ec2bb8a991066231c0d446098fa224a43ed40a98152218c03085198fba0e0c28c889283130b7c0c483de8a33218c350836910a102a6054886888af02f44ea84c9096a2eca05dc0bb080223a2054c061003602a43e587f50a6a0dec22b87eb0fe60dfc3f489af0ff2184c53b8a468153018405487e305db0e0c45240a980c20bb449480611116140417683a10a3206341ef82df05ae1824437853511aa16842bd86ef0dfe1dfc2528acd017602a445c86748c130bb41d08519031a0f7c16c88150c320bb41d08c41135e06341ef82df06d21a84426885311aa268c2bd83608a33140462082ed0a321f343eb86190fb20e844d787df10820c5a28cc3670d421f4a176c01b10721f440c6837b0a6a206c46a857b0aee20ec28088370c322e6c1b089a3107e0dfc00d82ec80c3018430488630a32224c1c0837d101e209c189810f0fee0dac42847f7862e116448045198c12218c03085190fed1826434806100361824477892b125224be27d888a92030834480492b89f620ec4228a9910660c4c18b810f128a0e044018459165523be477892909f63002477c9631035182603085190626006c03084fb013624a430448318d3a25b2304c0911049146628386088047008c212409b90762a6428c406180c2218c04d883111260df4189882690630184431809b0fef0c4c62c41bd91c606f2030c0610ff9115e3f683a10a0224b43fb4061813624ac22b806104230c4c40f4061803620d41d5884907620ecc42f813501ee018428088610aee23bc0b2c59d1062166a030c85f0a16217430c806110ca1a84435814713e227b431f808f123e002c108805f05560ab40a8814f04fe0592495c09b0036115c1d0892b0626206a495c01b08ca0e841be81a888af026c1898456923f03844a24457803603dc22b8835103e247c280892d10c1247e4838223043628bc433879510be04d442e8619123e21ac29989f10d8a1b0c0a9862d0cc22a4c30185a1084e2f4451e491f90be217430c806110ca317433d880688af247c22b49298aee2dca48fc501120b24b4365c8250122300222bc135003603dc22b883910460de4365880b011e1e5448386d3018e087c312887f13b2025c061800d120122262238443049216641ef45979736054c3838447088609241ef85970d89115e22b8bd30c32208431283b4910b0c94191894f018e15bc58784188fc314c42938b1088af0eec22b88210c4a00f222bc01b08ae1f84312803d105218a45b986c3154a1062420cb7303a62102385c3ff148e267c26381d903d212d4060c6e70e16030201ec6a10079189636d86250cae19323f0c81b06fa0d9442285198d4220ca22bc01b08ae10e4280892d110a222222bc7fb0036210c28584db01ee14643f0845690eb1f84415887500c2225a28cc0f70fc21a8428c40019736054c37f86eb12321c3c00080d88137026c4484901928a002a3cfca770f3d22762028a21102312142ea479f8742))) (q (ReplayFast.packedGroup 6 0x202a045c0010072006c434811303da08440458929180222341a5831907020804406408b8422038408d808b0696030208dc3a111f211945618463018e010402f8203182e067410b40e1883a0d7c244804d0632046c0fb820701c2002a108c835108a0df440d8311063208041c088028227044c43481ed83da0dec1c1833f105d07b61c1837f102d044e08981ed11ca08420f6c86b0a661f5407b89bf13e227b41c3863f011e26f42bb8861123e002c0c6c05f04061462089c41905ca044c0c68929111a0e0440641138a02107408980c19472022e07b882f0f9e14cc0f68aef0d060c0c48f808f098e002c06083f90082022c414411386960444089882f0f9e11442318aee883b10743f283810f9910761af848906320d7c10381f70412074c12183a1083a0e0422b8458883b21e420e889a89130d2c1af42e586122dd448d86df08ca118c020805f04060b941848b7512361194228846288cb0df43984463923e178a228c203042d106641a884506220df440d831904020824401883f0c8e27c2188c34b06fa206a0cec17b033a0f7c03982d317790006000886885bb181c4e142278c26291a000c00111ee00e20f6c3a1125207b2000c001105907b60ca81db064a119419340c18d060c0426484c7081203020edc57b184506f61ef85a105661062000c0a9012202a41d08001013506560ca83df010a1682035c0bf15a1000601c8227000223dc411400190d201ac0548227007200040c6c929067e2092000c06b00720cfc05483a100d60a341138039048600043e7818d0a6a23541ef84510b41000628082271042136c05483a100d600e412180f70cf620a41ff81bd00021a8440e40018c260ffc1d0828315822dcc36181bf057625640008a93152e112c4ad86ee80d702a4113803900d624a447b882480d702a4113850100720b7426d83a1048603dc18888f71002208441483ff037a076c0f6806b096a025c265431191ee0e84193894f0ae61a044008821105200f430983ff052e173a01ec8211052184c01e42dd80720b74619820906210b7626d80f708c60b742928a7f17d90b761d0815305ba1194192868306020c0c26384c9002e01aa16ec19517360f7c16e880888cb122426484650c11122604b80d908cb1c4438182bb0d85118e01c894d08c61a8440e831186960c42231c209041607e440e8457923e002a113c22710be0d94350884c844f118c0548039044e119428588611876115c1d58c5a88cb0bdc07b84db0a022174232848910ca0ffc0ee81ef091a01ac4a68c5a8a3323ac156448d81561cba035c6e7053a1c4406c806b00ce2e02244c67b1831119618780bd017e02ac3ea867b10ca184c1ff8a470fc2174a113c227015202464948090844f140426d80a908c61abc01c80f708ca122428c822706ca1232113cb4315860a3412180f7044e02ac25a84cb07fe244c2c2451983de240a113c1bf044e0014309872d03e112265a18ac30a02136c17b8365061e02fc0558489091b1a84425448981ee1224113c3a10a32036438687110e1e0a743b58227045210bc375895b13c511965a18ac307420a3432b8465037e0c345f6852509e6054c26680d900322464386446596862b0c1d082f704860c3c05f80ab17da14940a980d90e1a1c445f182270e0606541ef84190b41118e40a837918b9115e2bb89070d8e115c2f7893c88af15dc48386c708ae17bc433441d87fe06f21ddc61d113d06f630981bc867f0d2c51c42e58216044445482e5177900e601c8890839b0e8430784630399030e308842916b5026e5f2879480c3236c25b8516807321a401c80610036030c04d83bb1252223420e888d06d60cfc42743bb908a20ec1c187d1125a119419fc7b309a50bb633487710f5a1284377409b81360e84061803900c21a8449987e306d228a436241a987420eea04dc0c30036026a012c0250015030e01c80610c4a030c3ff83830f96134c2af854d08ea1aa41b587ee8187189401c80c300c2006c0d4424597ca0c9a0d4c6f505da06a2118c245007906a611887e3035203dc2cb83a10e821c2c246833f1626108422c474189aa0e8448f83170266009419f88a100160e0448b8812835306a438589af08b11c2e1c0893a88b3205c1b58804846303dc2cb83a10f9e20bc415870b04620d7c57786c5123e11642b7857b0016024c27584ef001a208421380c717a20c8c193830311711c2e4178c1306be2bbc48f845900151bd642284d309aa123c1b589cf1065189601c806111e2134a061c01b01861894378c9630dbf0df4494888c8ceb158441845978742118c45540c380360c2401c80610c4a30ac26d830912c6165c1be8b5f0fca0de418484bd01ee205c44d81e71216302c48f845915862d0c0058097043e0034061459781ee22ac26984d50a4a0fe420a837d074221e430c8ac31686088c2cb462586f600e403089330fc5182625884b501b113ce0558a7c88af241c61d8a0b0d8d062e112860f0bee232c2138b1c824b14d405e845709921c6437584b5031604942d08079028100e601c886889db08945314499898a2c442e940bb844a0a0a01cc01b0072063405d87ed0fea0e8429a83df11aa16841bf84518af62b7c20cc08505c301b43a282e081772204030803901520e840c680f70a6a06241ef88d50b420b5c2b7857b0aee1bbc455877f0e0e) (q (ReplayFast.packedGroup 6 0xcf601b82d914d10cae01184d686231aac4b541138d26044a185cbe512990c1601184d885f712dc27142e58806111a162c68703b909d632285ce84d308d419c415b84020c5a0acc15b02b2253c193418b8d2e062a128c6130655091634b8244813703bc04d41738c2e0e7a049c6930125030e34a80c280a305cc02840cb8486032a122c60b09d9089e3488c3a842f03bc4f4416b8d2a05aa109c3431241084607787948407171c56340238926008a0e7c2c5039d07fe2ab8547143d07d6447832683bb22941be81dc83db2a9c08241dd914a000c416838303ba1f8a0d4c1a9188907761c0836b102a06a442b418f8a7a07d20bfc17f031d06a604781a883b7023c49a41c5806e095a0d4c317041a002c2a48bd7172d03a60748127013d0666023811e80d301a40cc419596f2227a0b5c4b115a5000e001889082270a0c55a86c280cf07fc2ee400387ae1af425e8003105a29dc35e83d7097a019a06dc0b51529019e0008003022620b406d8067074205ac1c081c1108905ae1d0816b032a14cc0c983a3074a0e844f8856d17962bfc2998202832b0e8440b819d108905ae3dc819d0f79019e03383811149019e12187c70326019c0c98243102e05ac10085350a62149c361892d0d8a0f7c2bd81dd00fa041c08280b5014a130418c81ed067a0e4c42282ff05061a140e289df0c5e2c443ce40db8002000c089882d032a06a40ed80db07021ffa06dc38105b20e841cb884506fe1f9410380db00622f14553825081b70e841cd885903260e8c1d286ef0efe036c2988a97094a167c2bb888d042218543194211908a226c18b821303fe002c0768944840f00dc30c825881b7064c5e585a10b3a15dc06d8477139d076e0c983a3074a0e840ed87ff0fd214cc4f889af0ff215b45e58203889e168410186450c8201fc3b98be10209076e0ed88a4840714cc22781f511b607de32086b283eb191435941db8a66064c1d0839713e20f641dc8bcb0b4211f406d8031178a094412c80c70436185419c81f5107d036e1d183a507422a74377870f0efe036c5da84a483530e8c1d287c90f6e14cc4f8838107b60f643dc85a108fa26bc3e28615044e190412c807f023506560008003022620b40ca81a907021ffc16c8b0a8353064c0ed81a90a6a0e0c0b541db8ffe019e299806683532c2c16f82d703b606a40f8c36b10ad06a6362857b0e061d340b583930a6206a20edc35716160b5c16f86c50af61c0c3a683930a661b143618b0b05ae0b7c0c989f10c5a2a1c23e85a0832b1f243db853313e20e043dc86c3032a076c31689af0f8a185411386450542046a089c1131121070619e83128227044c1cd80a8837b1114225860d085d067619e8a388227067408986af000606f40b5837f0fc506f629a87e282d7064c227816b03b616840ca80b111d22b3408384410381067608980030db6067429286a10d761a7c36a836710ad067609a86af02d60d9c054416b832616742bb85a103b6065422783df0d8606f415983610dfe1da43878749033a00dc30c8a93072618bc0b5419d8dfe0704234847905da10ac0ce41ed8e961d3438786e50dd2036c18085c30d09077656f82e0838312943be877b0f06199437e41a98d86064c2bd87030e361bac38786ff0aee113c54383d50c5e09d40918a7b05fe0c1406d8b4b0201067630784cd098e2d2c33f89d282d709d4083810504aa036c05a8a6e80a71adc029411b8dde2a1c3bf8c14822f0ae42f94003800621a201dc4cd0b42041c03f8acd0882129401d86f70efd03863a5839080732d74082400381821b4c0608309000224741be88f913da26fc05b88930326269408380390616004400183a1064a2f644ad816a8007064c05b810706fa00e4008830b03a626941bc830901c20e941d1811b1856045c44d800300660ed44e786211499000e1d28a9d0e1e1cac0f880030382036c25886848237004405b81e7006200dc0eb877681c30df40e980b70326041c1848bd905a6093c08b889b139e19644c4406783b6067201cc0b7155e064c08389a51216122c18785310236019c01c803100561ec454e80e0833b06f4361416b837e0abc4ed411b8d060bec17e899300260a7436e870d0eb61034220843d0b3e30ec54f4117832602dc13489e100ce01ac18781dd02360e942f58116823702dc18781dd00d609a408b8b7f0bd5045e4c985cb0d09019e34182fb05fa2f544c98409053a1bcc386803b00ce17b45ae411380021f1a070c6c30c5a1dca060c36501531a8442b408b8ae61b1201ec47f102100e630a81e7179e17542e8801716222dac05587c2804f1aac3548c0c8037006c50440018002229a00dc767085900060008890801b184c4ac400190d200e447b808b0036000437880a88003006c000808b11de00e4060881b105e0e841c187cf04860e04577835f123e023c005800d0082080c02f8c13004e20a41fc84171042184c5b98573048a1b0c3408301060600f44ac87930b9d0306000801b011623bc01c8843097a0df41bd88f913da26fc047891f0016010402f8ac3018e045c2778957018211cc0a740a98352206a045c0010072022c05440c182d61632054c8f701521f3c3508c3e81531b6c048c5610d761a7c34e849108e9022e045800112663062045c0a9000213ec048400180720004045885f11060df41c08823067e) (ReplayFast.packedGroup 6 0x66233dc507174d19c60da85c288af1ea44e4829b0252115a337c4f90b0119ae5088a188ccb0a0c4a6822b01921c5232ecb6713a9195e1a683e1066e2832321c3450be518e61eb88eb171d0afe23f81da82cf0fc415f81670e1118de1b8862510ad01f611282f701de0ca4517815d12f20bd4158807d0db1189e213843117d2222a311c2550522095a301c62310ad16ce2d988908013002448b86028c4b0e241c387e3011e2052311c6390922273230fcb6d10591876314850a8c370e1c416460b8d4e215a304c3891059180e42d865c8c030e1c45245ff83c609422fec42b112901a641980690fa117ee2bd8ac50b3917e627c84ea8bcb19842b786c88587179416143558bca0d52089c113113d09a6134889e8be726dc44f45ed983e227a2f5c5e50bf1178e4ae889e803f007c44f45cb928e227a2e4cb29113d0b36166889e8b87190c44f45af955a227a2cbcafd113d161631b889e8b0717943fd45819222227a11dc23b113d08e611c889e886310c444f457f8cde227a11ac235113d15b630f889e8a93186c44f423f8bca08fa293c603113d14662ff889e8a1717f444f45098c02227a280c5fb113d13b62f288ac886f179421b44e98bca188a21ac5e508690fee2f28626840314b410041bd87f606f2272c25300fa0952268c037138d119601b820712ee119412a42b981a21a344e58329057208945484039832200e200cc9610032173a265c0b315a113060c885a089670d0c1f682d31392038c08a89d1065d12660d5834d009a140408f410b8346042c47f41778a0e05da0b6c16d141909b6026834d04d9124e0ee8772891b0fdc1f882ef077d12263d9814a88ff125c1de827f02860aa223dc4fb09a511e629486b288e719a43d685730af60bb43b885370b4206443774185830a2f0a0bec0cd02fa0402232c2af0e0d014e357805288c70fdc1f883c514191176063898088b30eac34982ff0506087c1ad86c30c62172413c4457877a053222ac97508e90a5e54884e684b30a5414b8206810b064401885a1010a0962229c5d516a61aca061c707044a2eda017c6190d16089421480c3073e15c42fb85790d0217042df8be706520af4069802e88a326fc0ed89ec805f2f4446d86ff093e0a74017844887fb12e425b88bd07fa09d206cc329064a057406c444580660644082441d815e233a20cc4e90865105e06884b109ca1d6419489cb043e08941118161152210b40188b4d0ecd101e17f86fb14cd100e05a8a6c838b18440e2418d851a0632188c6a906210f562bb84e6877b125c13f83bc81bb037408a40d589c6138406a8a90876b0ffc30989a1015602fc1b28a46875f0e643d1433183960cc2000c1b7034600021cfc68b085218342fa439b86760cc20aac15517f90e4e1c0881486f72f04335437981a222320f7c6510bb907760f78a5c8007000c0ee436986ce2052001c003131a22940f8c6a703e10d96298852709310d5627a845508690d4e17b82f910650b66338889e848f0d54199423d862e0d4c18942319172094a100c4b3099107fe40a89170015077600188a683531a2c592415f8d4e229a07fc27b0479000e00181dd01270da442b40038fc607740ff815f0d0e000c25e80f7058a1abc2ad889910ae0e6c1b386c30d8a20542b781a9122e08c418b81d30402083457d87fd14b2002c55f80ff054202740978b4b05be194c37f86bb0b0216ac049423195c6053a0d4c687000607fc0ee82c510ae0d9c40a839b0d8a1b0c357859103521e240ce8231108506a63438003058a156c35781dd097a03dc57d817b020207fc2c887fd15ca215c0d483af0d8a0f7c16b840684630a0c15d88d7080d07360e68b110ba62d3c2e741ff8312077635082c48313300c416415f8d0e01ac0ee413d8802111a035c0c100d620b2049c4ef111501ae350885706ce2c1a034c08f100500164408899073e07fc1da87c7000a0b1403580690ffa1f8c40a81ad0ab623dc416836503b6215a034c37900d101ae0ff839f000a1f1c1bd80698ffa23dc41640058d0e1b0c34386151086057c03482f703ce2d0c4ec806b0542087c05584c3000a1a143d585bb0cd101a634386150d8a15bc33083b50b2204f43e382c51086057c3578069113e21dc41680930fc6142426d81ad0ab616bc3cf814b04362994498845308ba17fa034c6870c2a0624123815f07fe01a44ac8230848f088c58f82d705420c94235839303b20c0c3cc42318cd21e9c3d287ad0ed21d24217839312a625341d786ee8313185434381e305b2094c1ef825904462b1438f413d876a1f1c343884302be1b0c343813d0d8a15bc0c48093913e21dc44585090125062634386150d8a0624258858111460f7c16b806d0dfe1eac33485bb0086223c34240698d0e18541ff86c312b21b140af806914422274242847b0b9e112c1238be6839b14b42c140698afa160437482770ee21c8c03483de82bf1a1c0e6413d83120ffc09e82d70d0e185436186c512b219a43d686ef02be15fc1938231064504f61ef813b027a13321cfc3b5058a1f1c43d882d058e1f8c0d6855b06ca0de442b81db102907fe1d088430736215c1cf87c710f60ed4163882d06f207fc3f18815035a076a1dac6870d7a0f5c00080030f850e7e162888086ff1e0c5658c2486a708041a94361890213420fdc1fb10290d7e5f58b870b3d))))) (q (q (q (ReplayFast.packedGroup 6 0x10ee0d48a210876166a030c57700c21b022ccc7590a661f22081c68d0aee24b418e81770766220c3fa87c3026e186401b80d10206041401c84e30652166425c844b002e22e22cbc34913dd0bee2bb82fb0d1a1b0217dc177114a24b41d088690872136c09b85250a66220418983490a1e134a09bc92d07620ecc1d085770d1a1acc2ce80830b3618b451e849f01a20bec46d40618aee14ec46380d70d66166c09b862d093e01822c7c2e9034515962bb86fd0dde236c3bd876d0cc61294216859f07aa034451e455783ee1acc04186450235089e49683b1076615dc34684b10a660c741138c5f0352020c5484515925a15dc346851481ab020c25884c7145a03522a7c8df0f820d1c3db4083810616722a3c9ff12150b8e3168668849f093c17181e114d60a721ddc22b037e1814334862d0ba222641dd87fc8a2b089430784ed092a0c76341831d09c5125624a832889db15dc33f84af09c1125624a8684895f17a43b04177925a0eac05440798c1a181c03c87fd0dea13b203cc8230f761fac4108177105101de03b80790b3d020e041859a8953095c31182e2893715dc2a784238aee117a20cc2df0f1d0fae0f280b312150ad606880cd0dd6276c3b485fc84f7223c0fa83250192087c14e41c783ee1acc322846d0ee622d439f81c9038e087c13d82b5064907263728b1103b20c0410f81c887d3068c08f4145828a0ef21f3c1e915010bd617b82f514860ca2074c0df122a03a4039412385fe29e437285c50e3214541b78122878706c403943538d0e0c9436186c504462cf219ac5770db10cc62cb84230bc106ee34386c4834f069c0dd80728557123c2b2426f844a00dc26881c514d6078416a82db13b508560d983f284131e9c33441898a8e155c23a413d882a15545bd411386920462061c34902660c52044c76b0f2101ae044826480bb1d74205405380a601ac43440538d3e1a74029847480b702dc187405380b6082438680c314fe06240e9898d0d4204f402e811300a61c5418782f9109a1f4c0e5c53513a9014e0e9869f0d422e7c029817b039608540638bf50e15085608087bf05f20c3a0e5cb9f07c60fa42b1824303962fd419882ab13060854010814e8397220405b87bf01761ef2089c05d14fe2634104870d0312044c13788808227016c10482430312044c06380e700ba29fc09e898d00b61a7c35083350aee072a19ac84f06da0dbc40682ab0fb5072e4c6868f0e1a2814440411386860cd45d883c303950176061882c80b7030c4168a7f124e044c386818903a61a7c34e86a100b621341b6836f10160aac3ec405b90ae0be41b7836d061e02dc02e87cd0f72158c2e181ab00b5017615587b50b8601c402e82ef11850aae2b18b9f00c61c6a089c69f0d3a11d4061882d14fe16bc09e82090e1a06244c686a104de213441c836d06de202c3ec811300c6158c2ec8151093606bc257426f827a1a841a981d3061e02dc05580bd017e215c0778ac106da09bc3e888030f7a158c4cc426f850625345c4821f149508fe03784a90b6616dc27f858e8397072c11f4249832a08d44d584328413030c3fe882d03121a8410282aa8187062410480c30ff904f61ca86de81871a8442b8189041e205438783e704de06240e980c316da081c3e340c38186263401b8249050626c45b687bc81870b6c16a8189131a2b64343860503a60bfc1d5825511a202545b683270f8e03440668a6f018604f21f3c26f031208243fe898d0d4221dc42b854907c302ec56c426f8312082453f870d0d3e1a7435086af0bb611d45b6848f0d762bec1f4831283130c5c41681890e1a263434d869d0d421abc4938655135a17842ee8413091e1aec13782ab90ae0db440a426f855a0aac17589c907d60f9c1f089b504de26141fd8afb1726149c1a9843301ca046420c81790242210c2e288568e37053c0a8898317e91c565bb87e2831321a418b86a103111c3e38688808abb157426b470d8d3a22dc418470b86a60c3a384c681063e17d237bc0030f8d1bd610483148de7238408c46f18a062e9a373c549129117e621885f88dbf155c35d46db91ea23842db430b8d260c2a36cc68f0f41035634c80d48c230f5c5a244d18c2213420acc69302b11ade1a686b68d2b1a5456943d58d220f520ccc34d0331192e349864a8da71a4c46e44638682118a2c8c50312c9000603880008a23164428845698b2215a22b2c5910ac9143e2c8850e895f1644257458d8b2216322dac5b5112116c62d888908b6f16dc44841b7836e22420ddc1bb112106860d08890834b069444841a7834e22422a3c547112115162a288908b4f169c44844f789ee22422d5c5ab112113fe27f889089fb13f444844a989522242255c4ab112116962d288908b131624448458b8b1622422c3c5871121168e2d188908aa3154444845598ab222422abc5571121129e25388908aab155444841ad835a22420d8c1b11121156e2ad88908b5316a444845058a0a22422a9c553112106ce0d988908a07140c44844498c3200dc22446c996c614dc59f41138756044a249cbc70ea906e6249876e830b03440c286c905421dc40dc84b701a91b2636186c1076206e20bfc0810e8605fc17146c791c625dc21e8a8e854b1ea415246b7834608cc4c788fe891304b4244469795ee095c01886ea836b0d1c1894199836a) (q (ReplayFast.packedGroup 6 0x5e423a80870256228c3f141a585b215fc4348a410c4e1f1c0d288b088a312c4346821b114e10dc50484270a1110ee21d88a701aa1bc2221c3710c0510ee487860b06ea20541078846886f1a34190831f0d861a1439a86690e0a1e9200dc0d11696006a211c0531149107655b80d50729104e52b821b044a18643a841a591ea069420984a7083a119a0fec1fd10290f961f282a8883b16d42c58a2a881f081440a440b847601ca1fac8e114820fd2124cbc701061bfa11acaa91029007e1248235003d0ff634983b315d222e45a340158c2e0ffc5e68015098d0b3e24e85b285970b3c165850a87ab0d341ea81a307920ba41f743e9869223841ca83f087ab0fc41fb83cb14190f460638038878f28dc20740cf88521a5427384b7019e236a1e2c5730d81045e15e8116878706841e14091812221dc4408561069d0eee1b6882c869f1a7434f848109ad0246048888080c3206c0308824812321a41a7861f10d20d3c048881500a6263441681b50ac220b444c87c714b21ff44d8803703c6210c0bb8107040e134410582af05b61c1c4e0434f902a1a841a2c36d10ad0a46148890a812321a41ca8090864f124435d40a3861a028c35985d10a6e2c420eec3ab016e0bdc3468327061e03240ee874b07221b1409186c2820f06041d98106807f23d401f400d87f2003219bc53b13890c7641e831d06510cb630a868d044a091454782d108561d9c13d829d111e0af40ec832909ca0ad2024c34900920fa217dc67f07f9097614e825c85db0e741a740ff85ee085c484815d0dfe1bac39d829d03ba03fa083c0cd02b215ec0b140138816005c0098106858f1644029832a84eb0e5435d422b84560452130c1810ae906fe0fb86b30c8a1de2019c4d709222d8418b400d8576184c0068a930896110c01985ef0e0d048e14182bb129a032417f84cb0d1a1bec4ec890b037e048c3318664843b15bc34a40158cfe12d413a81cc801f003c00a8254808714f42dc8043043a073206eca0d04c2037214cc2d304ad09ae346860f11990876181821c84bb2ba4579425b8a7a1e12105c61915ad059e0b383ee80af08d42b6805683f312142e741b78a06134a08ec573089e2f1c4c5410b8a0a1bca084c4f709e101ae102806b174903a627b84d280af0d041e28a11141a27e2000c88b000200844344001868a039c486800106ae23dc47e8057124900061a28313068a039c4868001103a2494479805781d2015c0054001858e0d140738997079e2e84039804707a2042407780010229042648a87ce81d30d144bf823301d1037e306887680430d14010825d023a098408482fa804300840738298804300840cc866a807f238408f4021807e037c010403f823a07e4085803f068a0ae4506826b036e13a447a83ed072e0f1c445892d114d0086085803f068a0ae4506826b036e047400582ed0416008422d84e8807f0d1408e825b05320cb411981a307d90086010803e865f0f1c45342b9878a0cda06fc0df05330d1447f81a30229097608e834504ba011c508832e823b0474231858f0d6d097e3448460823b0ae4119811d068a038c50681a3065a0fb208ec2b90466068c1a28299023a097c17dc04705db28441f642b9868a195c132804714221adc1f6429982160d1414c8a0d0cae038c12f81148533042c1a283ed1422011c132832d022906de0db82350532190c1cb83c7114e1b0c33085e2853308d41a2897e836f0d14344868b046a25fc44541a5836e06940394005800612f44c6805300090a5e4898856818303045fc422b818e0842113c57f114d040e53b8207006e0b5416d8ab90209035603080770b5e0e2406a8103026f06ac3f14103925a0e8443440d58aee01840bb807701ee16bc1c4892d07420ecc1d881650a4a035422887d481ab15dc49683a107660ec4030807701ee16bc1c4816502ee0e1c29283ab072e1af436b83f300f31f8c40a845710ad01de030868d125a0ec41d9857700ee1b041c4866100f203543e180d100720a5c10b84e309ce01b4081821b0cfe109c2f787370f56090c1dd851881ab01dc0bb85770b3210ec11340798f8e1a34030857700ee1b041c4892d09b60a5c21c81370a1e2cea03bc0610d1a05dc49683b1076615dc26d87c901a21d6420e8039042e139c441806d0f561d8414b85ef0872143c2698bdd0c5619a2030c82d062615dc49683a107560ecc0bb882d00c201e406a83b10d1a1b0414b807707aa15c406383210a9e21a41a487bf0f6a0c5c4a288d10f8a155c30a85370936159203bc68d0aee1b04496831d00f220b403083b107560e8417d808300ee108c29b85290456137434284af0c5e2894216422b89c60ca425c85ef085a1d9c3b687490f061ce4318862d071a0a640df822b03c20a7214bc57701a200e417d84e681ab1a344358313036a0d243ff87c901a200e4273831d057101e6416806102ee24b41d883b3074215dc34680790a7621ac1898349068e1f243ff80d10a2a00e414b40798d1a15dc360892d076615dc346882d0762020c37e877b0b3a061c2cd80d509b601840bb83a105f60f542708571064219fc252846908fa0bb435984370a2a17d443587c9069201e217dc577063a0ec41d98a9109da179c2f7849481ab1a342bb892d063a0ec425885350352317c06a4061925a0ec41d9868d05f601842d7c1771149) (ReplayFast.packedGroup 6 0xa3402083ed141a0bc417480e502d20194094834480830084421839704560db40238a1c8053062c434802110861a3402080dd02d6229407d88a702ee222c24c887709f6220417b81ab01ee04d440a8941072e08ac1088909011600a402383bf10ae192c56086d3057623b41ad81c30c622a4c13c873d0e7e1da40de846c81bb062c4348021108606ac02086af01ba20b40b6881511d6250451383970456184408680471102248c36b810a82db186c06ec18b10d206ac020833f12e6205445780dd0b2e289c0b685a913f601120b6c6af0dae0f04022c37510ad0106022889900821bd44164041818221a40d581990232010408f404d870e184440a40418082030443480211086031c0d58211072e25041f6816d00c9011602281ad0232047c0638047009a03044348021108623ec1ca88a5070e205410883971281013602281ad023e011c0208119105a0cfc18c8065013a22ba022c16b009a22040228843018221a45a080c704220e5c4a0881501221802022c021008a07ce43481eb818220b2026c2050232047c063804d10ee07ac421802103e507ae0b580c110d20ed40f588eb15620842102c1ab03e721a40c5c0c102d70c4c416408f87ae2054475808f07d904ae13f881481f71b441ea40d985760af4484400f844a003c4ec40d385fe0894307897b072e034c06c80fb03161a6c3f181f3105a03f61b888a481f70364069836f0d360ddc1d7882f16da21aa069c2250506229c06987c680f728f403d808104ad034e346860f044a034c17f897b07520e5c1948b1f075e01f433082d101fa1b342b780fb044a0ea42cf8beb02d601b437e87450ef6129401b84a881fb1a3411282ff0652034430780c7163e03f42b7888b09de13d41aa8427086a11345478439025600c401582b4825709540e985df113103f6069868d044a0b4417f897b07520ca41418b1f075e2b2407e859d118a183c17f897b01a605ac5f5859d0d1a089419480d105a22c7c03e88a50a5204aa0b5c03108be2c32095c3a905fe0e9c46d84bb0e6903f6112860f01f7064407e806d0dfe095c12a8745049d034e17f897b072e089414183af00fa198409580d3114e1a3417f83290506081436685870d360de43e440d3844a0a0c453807d0cc20ebc112828305fe25ec09580d311c20e5c102816b0d9a0db42c580fb1029034e069869b10d505ae17f897b072e01f433083af044a0a0c09582050d9a161c3468329018e094c2b7860f11c209ac446882f02d60d2443c83f511ea0b4c591426b85fe25ec1cb83e91059094e440850510d22384089882c840b1b3c520886a82571a3417f897b044a0ca414183af00fa04ac1bb839706ea2054453866110d2290436685870b16272410a87b501a21f6a095c37705fe25ec1cb807d0cc2089430780d90256062c0f987e283170ebc434412b8fce238452086cd0b1603ec1dd881481f727241f940d9844a0a0c45340d3873224e203ec0fb005e01f427f868d031615bc2c386c1114d01f6102807d01b2034c416812b10d101f644580d901f600bc470868d0c1e089403e8877105a23d41a4826b0d020ca4063811881b3034c445802f01f60df443488e101b222041c48147070e2054143813d86e201e206cc60f01f61a34112807d048a22640178877027a28ea069c8a50d42215c05d80899822229a03fc053113101f621485f6801f079c007807c805f0894307868d119609ac2fb89a902ba170406c839d00fe00bc06984df01120b7c1ee86fd06bd022623582570dca2d74375407f8c1e26a406c822511961a342fb839d07420574112860f07b601fc38186ef0f221db4126842b087e0f6412b407f883201fc01a824d011210aa126c5130b3d036613585bf0d02183c4d482251196057434685f701f603dc16e8623049a094c27282b1052a0a4c38186ef0e221d343b6826d01aa0f1405d86c101b210ac3bc8097152610f414884870a7214dc1c7426d8c1e26a4112824d04a60ac427282dd11960574524836d04d9093616e81df03a603ec1de824d103d0ef618c834910d10b7630789a9044a232c0ae82dd03a60a9216ec20504d619fc30789a9044a232c0ae80fb102a0e5c112860f054a21a416e88570176229c608837706e21f8c0f9882c85bb21a41ab8973105a0c3402988a50c4a0e244ee87e3110206ac244860315f2002a152c25309ca0ac438e426d90d2093630f80fa83e725cc2cb81d30f0103ee112860f11961f1c34681f30bee0b4413585c1135208142e380fa83e7089430780d1119503ee307822503520ac406680fb08561d9c3b6829d0dde00ac007872681f70ac406682250c1e134413781f301f61c741ee899a83e702044cd800f0dba1ca418681f2849703a44454205848a22620d4c1c508d62b7207dc0fb01f2003c58682b113b5045e08b8754817f02fc58441a594220fba02bc0570be5068e34482dc828b1884102826c811f023c0a28497077a09fc0968143054a009426b4163828e27c422b863f08fe0a1a061c4ff018505662bd83b302a605645628162810f295c2118087018220b4095c381160d021e209821b044a18142118c070876220425886150c321a34126824b043e088c43484510a12142c213857f05b2069429981a9144215bc2bc8627141227743e380c701a6005c0d186ed11721d8c03a840d124601cc23b84830942))) (q (ReplayFast.packedGroup 6 0x1a34112860f05a201f4015897b17ce0c8c18085f501a2033421581a90ece0acc01c829c805700343fe801b102a1a34112860f00fa0af401580d1019a00e41968ada8073000c06d846b01021c72015c22505a20ca418080391696066c14e401b8d1a089430782d100fa006c033825509ca0a8401582b50ce60ca4447803880cf089416881e103aa0a743b3806717ce0c8c2fa80d10855019e0ea822505a2078414e82bd00720ca406689db05b61a5a01cc2bd0ea61d9c001868105fe17d421587590d7e05841db401b844a00dc268826f038a29ac0f0867305b60b5437281550dd50026440800310d200343fe80f700d61f8c00488a7007206cc03385250196076c40a801b10ee301c03b85c700fe00dc311407f806e29ac34680030436088c03f86c30cc2149c2138447097e131421b898080ff0ecc190810280ef00343fe8899140e17fa00dc53d0a5a00343fe88a70d1a0c6c21c801b1116161444c8a570ebe18cc340835307660dfa033c039001a1ff400488a71102000c434806b0fc61a3418d80f70d66019c43b801b0c4e222c2c28a07102a01dc21081fe80ef13f40d9831b0b0213ac07880eb0ade052c4e486c50b460e5c10a4067801a1ff444086b3002a096457f4039801a1ff40048881000621a403587e30a6627c431f806710ee005412c80391132205424b820f05ce0cc41564067914e03dc03b888b0d1a14cc00685fb0636019c26486830b0a0242033c0f700ee222c2998bcb001a1ff434685fb016a019c06380f916a215bc2e54067978a22e41fe8322807318fc00687fd110214cc357801504b2226440a820f0bc20cc40a481510a3a0aaa004c881000601ac3f1868d001a1ff407b86bd001221dc603803700fe00e4445850d01a21d644fa8105016a05ec0ab8067178a22e4203825706460ac452440678eb215bc0018869148216c42ac88b28073220400687fd00d61f8c0048877006e01fc603800310d20c2401c81b31482161c03384010806112c29282ce80ff02944f94067800621a45208587011e00343fe80370d1a019c03a89230d9a0fcc16c88b305a60bcc23b820713220a3457883ff0399019e579839702aa0fcc45c8298807300343fe8881001221dc01b8c070d1a03dc2998511160a2f2c00a8403113200e421384470cbe0fe445c820b03a6178431f89f0807300343fe84eb09e215bc35380c70072101c42b40098d1a0c6c357800d0ffa10e400d888b011e01fc04380cd01221524166800900cd02462998bcb0d1a00343fe80031132295c5e6818f13e2073450385cd010a22e41528af2810f14cc5e5800d0ffa0ca410d8087043e1d4444c8bcd178a063c0fb88b504c222e2047c2ff0c15006e068841714120c04181842d00361d9c4fa802b053901fe2c384fd086213aa035c8810a7e02c43598201179613341bb838b0c7e0fe440a82730d1a00343fe88990812071a01dca41114d003600687e300762294304803b114a00343f181b5008f0e0c434403b8d42011c01d882c80cb272c445404f8d761a740c4404d84ea2292023c04710ae00343f183730083159c40a403b801a1f8c010c36f10ad00464d8882c801b019400681b5105900361eb80410076229400681b3072a09041fb885706da23aa006c03b114a02a401087c70022229c01d88a507ae1a1c0208ac1009a210c141864b0da6086c00681d306da0c3440a88eb02460994133889915421884035818d009d00360bb888b0506242c05b88810cea15844f3889909ae003443b404d85f200843e3803b114a01044b8805311320db403f830f016e22042b0804d07c6135c1fc88e30be501fe1eb80210f8e00ec452836d11d620544b8804103a60c3403f86b5119101fe0bd84970202031c47f403b808200ec1208a3e807700ec44080110d5e00843e380410dae15540d9837110ae0a240a588430252283406e83ec809b0f5c40a88eb0dc20fb201dc0110d5e01041b8885704821b5c0d9804c8023010401087c7002200ec440800310d201fc416808f04820d1431c408f8d7a2adc02688a480ff00843e3803b1102000c048403b8076019643480c100fe20b201dc0410d36229401d885706260f044168387011d00ee34d88a500fe211a008c0210f8e090c0bd8065114a01fc41680c110d2125c0d983c9002222041c380e4802302dc528853313c2004401d40e5818221a4020808f147d02460da886880ff0104189406580fe0f5c032407f8d7a01044348ac9092e0f242b5404180421f1c09a8041068e0d04416884301222204072885701f6229434d88a507ae229c1b681dd00fd03ee072885700820d1c42340e580820d1c416809111020f5c4898387009a20540b181b28123024402083d706ae180c35088a5068e20b435586a908ea157c1c3881511d60afa06ec39717b6092a048c4bd00820d1c41680ef0682210c1eb885701ba02444c6828d05d60eac072841d1116253414186c50c96031c10d856f0cc21a7434f809b09ea11d427c84351372098c28540e58d3e1b5432640dd80820d1c41680fd10ad010643480c1105a019402088a480cb1a84023c86910ae0da443480c102b620b2020c15b07250086010834b069a07ca014c0c110d100860c58869035603744528021072a156c51383f1029605bc506402181ba22940c5886901f6229c010884302d606ac0bb888b0052) (q (ReplayFast.packedGroup 6 0x6dc0028025036e06a401d805107e620b40e3813c80a306a408f81c70525012601d88e106860cbc1f8403f91c21414089806f0092030c07a401d83520d2418c8261007e0fc40868051003a04520dbc025036306a4143411b8686046a07ec0fd020500960448869070600920d0c195105d02760f386150cba18fc4c3402582de21a41318899004a0e043e38003042e06b40db833d131a21e2012c89904c621a437b8217035a07cc2698103050e135c18b8503034206c41fc802303a60094039814f11c60274129823b0671098e1318291042d098e25e81f0829b0fdc1f882631839046603b834107d9021e0948086814b052c13f8150811b04c414a814d077e02941b1401d811a007201fc8e111ea046401f40498a0e012214fc8b904ae007e00f871c82ef1a343b9817705aa088c1688af682ef05dc3ba8af511b622d40648bc482ef0b6c0bb88da850f0a340d684d70a060a7a11ac27900c605420d2c68d01a20ca20b3c32f02cd046e11a819f035e30740d2410f835e01ca003c007025a027c354810f050e13542408b1280db17ec27884ef0ade1b045e3808300da046c3d58439086a0b8a12ac7ff054e03340e981e7062e20ba066c03701920334068825504820b9445c42a781a222340638879031219ba13dc7ff0c2a2f14018827b14ee095213dc0d1018e0c84112827b0ece2234337842f17a221e2151c6cb10c109fe02f827e83d70c140a841db87ae0e5c1d081db1035024e140851f0bf100ce0f588a50546024c35081fb054e152c019854b0d76134c16385ab02a10a9e42b81fb0a960f5c1b3872101e107e64ac86ef0ef22a4c39985a10e0e17a40fc40939226024a152c54b13c90a8e45281fb0d3a1a7c23a84810ab90a7e011815085371ffc03e884484c306a41fb411f84c609840394115823e045427f80f48533092423a417589f205d2077c0ef0d850a0633782810bf109ce13986ba852b01640a6429380b20542043c14d010e0d8a148c505051b06b426942898a8a134a143c1ef09a500b60d684d8802f0f1c46d802d002e2a0a0bac66f0bf205d458d826c850b13c4140c17504d909fe096800a82f30f3c0948178830b1a440c24135826a15a20a6c14d0fc5053e0a787e28297052c3f141a183421f8a0d8c1b10fc509f62ad87e2833f067c3f1405980b21f8a02fc05f0fc506be0d787e280c7018c3f142798abe1f8a139c5630fc504c609887e2825304a43f14127824e1f8a0a1c1430fc504be09787e2825b04b43f1426f8d7a1ab2136c6bd0b1909ae35e867684d31b3445342658b16229a131c3cb114d09861e488a684a70f4c453424f85b2229a125c6a5114d092635188a6848f17ec12441598d260562120c61908c900662dc8018842b1a6410a423f8d0e1b0200fc3b115bd0006000801e847b1a3c276407183fa01c211bc67d0e1102460fe809080af0d0402b422b86860ae2114c00d14b108660068218842f07ec42f421581a20c720cac01510590006000819509b610ca01ac035083108461e187e282cf0cec1cd81670665083e01b899b020a025c5db420d8b0e229a0b1c3d70712058c3f1415182a21f8a0b4c34902d108260768523013d08161c4813c8403223406a884483f70f5c0f8c00503e507be2a687e283c30eac18541dd835a03a20edc269048d07561ff840508121e2a0e3c005105a03040e341bd90861074445402f82b200bc0de86bf145d07461c38878839b180441641c7905a22940a38880838720bc59387fe837b2f1c0b240ef81de1a4c40d41b9978e082208cca17023106ce0eb821f1216297c10b41ad8aaa1f8a048c237012207420d5c0bd155d06a60d987e280e30c442f0404980e201220a2c0770289067632386b283371af436b419992fa2fec359418f8946082c183820681ff03bc2fd818f011615cc1e282bd0492020c036829d0eaa1eac07f82290cd1063e3b987b101de17ec3c182490372122c380418d8ce203920c5c08b0ae6124a0c4c615065a08941f34177852a11e20b7c00d0ff905b606d8155001500960fd802482d712f40024169821a0c520a2c1451029058e0b1881482c30f9440a415b851a1e5a0abcaf91029055621088148293123440a412389662052086c28d1175042e1428814820708f440a40fd833a205207dc1ef102903e64b7881481e329cc40a40eb8f5e2052072ca5b10290376143881481b7245c40a405980b2205205ac2811029029614f8814812309f440a408f85462052043c29b10290206173881480ff194440a405f80be205203bc2eb102901ae154881480c7018c40a40678cb22052027c65b1029010e15388148057083440a400985de2052002c88100120014021802b10d1010e45282c5007307c44534005910200243e38b6d0009005600487c7007200544344005800a21a201cc69b07d20d241ca88e107ee0b04027800d0d3a1a7c35c84750ca608fc179402b96da1f1a00ac0051101002600687fd11020054001886900122294350898d07c2215a00ac009114a00343fe8881002a210c346802b1132295c5e686a1131a215c17f8a7505060eac4a68031043609ec4e580c70ece222c21789f710ee189c2e585e50a4d00ae0048422803700c42a04009910200244218015800626c44344009910200343fe868d0012183c00d881500562b6c00a83ff008500ae00687fd0036) (ReplayFast.packedGroup 6 0x2ec0d34047802a14cc00e84bd03f61d343a786e90e4a15cc2278083032d00ae0438c1c80470014411401580462204023802b0352008c0fd801b002a1abc0e380f5013b081406e4099838e032a00ac8a5013200ac0d4801b004622641ca801504fa09d410c863f0daa094443b88f502d216c204cc89902de008c3e388a5072a02740ca40639132079c30a801b179a038402d404d80c6273a015c023110200ac3048099004622643e380b102de01340d081e713a9013604c87c702de226430a80b1008e008c29281a1130e18fc026409980460014304816f0046068444c804711c2006c05e802113b203944214047804607c2015c0050047008c00d8047035a00ac03281f2805702b4099850309ee007401180991132011c0d686af0036040c18b84d7050e074c01583f90422238c21281e308de11c41374133808e0a32094c6a9043502b601181f2808f02640118046814b1a1c1d68b8a81330264011c1b1014a008c5b6860880d301a40054025835206b40a8814b00b204a41a883bf183a0fb2011c0a50362008c28184d3051215441bb8a1f10ad008e01180110f8e210c110816f113202941eb813309ee02b429281f70d66191418b81d3027204ec43b80370416041418f8321004904e644c8615003a1a1c00d827102fa007c113820712f20612056c13309ee08840b780a5045e135c1fc80ad0142226430a801d0036055418b842503a611dc22985d311c6190433f85bd0dda22d43b6852f0272145c2be8871085e2c0a117c16f07ae09c40be822e844f089c438422f844e21da099c22102660c5a113c8990c2a0074343801b003e2af401b898101920a7a110c023105905fe19c8127081503c6194832306060ff2052c01b114a0e542a980f08047006c0118371071206b40d488570c6e0292022c235008a052a011c0230b222292011c7c702de21dc0bf80af0352008c452417f9132079c18788990c2a079c340801b040e082c4cd84ad055e1ec40bf421b8d560d82011c01b0d3a154c0a88235004611520f1c12b0bda0f340798362839f198c17d41cb85260efa0dbca1501b70a1427540cd80e604ac1b1401b819a0e2c0db80cd070221a406d801b000a06a40d6832b02a106de066838b0036036c06680050a0608a444c816f03c6191c0d6822f09b1033600d80db003a00cc4348005114a154c34e83950d3e0c9c23a401b81b62264114816f000a078c00d864708a5006e06d8005097a22640b781e30452007401988a510d2073c3e3801b036e061c0e58ad9003a22640b787c701aa03340bac88b02ea21da0dbc16f000a152c4d8884301aa041c44582a5036e21da0e7c01d006621a45b680da839722640f18187003a14ac4a186150c6622fc47186490ee62aac105899d04422d220dcc0d310b1050e0a18312836f00dc12089c0834f0eac58f864b01161dc20b0c3f707de06bc1df40db81b620b20a9c6630c69036e1c380da82831a1c17b81b307d60972080c281039617e206dc36d052d026600e803310d1022600e88990b7616f458887010dca06e41e2401d8112007402ac377034d00e619b8187118e14ec1bb8943133a2a1408081530d661914252877d0df21c5c02a814101322e0a00ec039036e2b640b7801d007206dc002815f10ae034c06d831b04860c4c125824908ea018c13c82350922058426b81cf05160b24208861c83eb07bc0f6c27908e9072e0f781698a42052a0a1c3470ff9017646d86ff00ba0d62059c14306c5028e05980a282cf059c0048169183906de41681150111069e0af8856801f079c30a86c7001d067609b813d81ba051c09e41778c2a090c5428255020104460f3811081c30be43d880e0809f11d4027827282272c442e8401d913205bc0d38039003a1854044811310ee2db44d887c7108600dc0ce85290a6e2c1431981768227069c00284bd003a022444c864702de18540f180390872044c3e38075030226c40ce88430c6611e429b81768227044c0d3410f833e043a0d3c82d034b26343004169823e067c1f8416787de0fdc0d7811e829b29240fa86fe82272db401c40a381462f3a01cc98d0071027605b809c822302f40e5403980722292086c03703da082a01cc03910d1033630a8037019a041203ac4790d6617542e885370b7628dc00940038326185400180c1006e266c08280c9019a07a4062406f966a174a032c4d30a0e135c1898155022208d42124045826211d200ec98d001a229400e815f008900960328842803b05bc00e8025007601bc0b3815f147e20b2037c025007601d408682690cc2044c0d3884300fa057c42b82ff022a20b4002806f0a0613dc31484331116142410d81a4822b057c51f41138cc2093c03e8842821b00ec1328c1d07e6169c2d2810d105a134c002410d871200fa03ac899004a210c08f807506ba0e5c30a83d70d1a215c17f86fb163e1c7455e8af281eb0014416401d8f8e009400e8049108501460718bb0807f06a41f9401d914a05bc028801d007e1f1c06183850a0a0094470831b007620b403781690226099410680f48187001430d403f80a21f1c44c8025023e0e1c18d80c3105a05a401f40c3823e191c01d88810bfe21dc25581c70db5007602887c7004a0c6c01d801d0c350146452802500a21f1c01d88e106920532037c2690b6219842a8854500fa089c23a40518c12)))) (q (q (ReplayFast.packedGroup 6 0x14a429b8065074a0e8c1ed83d909a6141c27d8821104a15dc612859f06b2128c220822d04ad01760018007009e003c011831b1132011c10b806d0c2a017418b81d308a5017600e87c7002a064c02e8037020a031c0ed892d17b2257c0dd82d70af6083a02ec01d0f8e226400a861515ce064c35985370a52011c03a806b03d20e941d181db01360f4402e406d801e000c3fe81c103e501ae00e8015125a06ec2b78092809f003c0148007001e008c44c86450c820074001831b002a1a1c023821702de013c3e3887b0d6201941ed8069104a13ec073806c80d30054469801c80cb007400a892d037620942b784fb1435013e00e801503261ac4469859d0ae6021c1d182d7161500f606384448007011c0078217002a006c00e8003006b1abc2a580330e422baa001c015003a011c00782170036226401180030c0e013c0b788690d6600f41be85250a6e1f1c032881b048a198c01a404f9132000c303800f0046011c10b801b0c8219140b78869018200f43e380351036019413c81ef08ea0dac3548832806b00745c6801511320e845478b59150e00d455d403d801e226400e80150182006c07b8103103603540b98188800f003c4344003803a003c01180150d0e22640238217003605bc30a8869000e1acc573837d08f2149400187c700ca206c1d080d50d8606ec412856f0af6165427d809307be283c16b82df07f207e2001c899001e007400a8047042e006c07b810310360e8406a8b7312be15bc0018092800f003c0b7886900460dac0238217003600f43e380c1009e206c419831302aa001c034404f91321914320801d0d0e005430a83a10d86022c13b87710ee60bb411182b7060611ac0e4403d801e008c44c86450c820074343801510d2006c07b80c10206206c1d08bd901de022c13b4023803a00cc435400f808e220444c802300d6152c4d8800f04322cd4471400f8146008c4d8806b0a96003c0b7869d0d3e00743438899002a08a4023882d043211d417c8b6b08ee132c044806e804701ac357800f008e005400e88990d0e05bc30a804f1072008c5b581e713b206cc0a08b57178a0214272878d007a0c8404585428047011c011404f814601ac00d854b003a003c44c816f0c2a210c02781bd0da6253415284d70ade031c43b83f909ea00dc5f940a3815201ae03588a4810f226400e8687002a1acc32285fb03ee06fc46d8713178a2ee4542406b803a003c00a8687113201ac18d83d702de185400881e716d60dc405186b303ee17ec04280870c8a062c46d8abd055e0f9a051c8990c2a00540f385290d62028c4c3409b803a00542b785770b2a026c0498767006e266c5dd829c8137007400a856f0aee164c2178449012720942fc882080d702ac452806b02dd021e44c801d002a0dc400d86b303ee191407f406b908601ac00e8687001e226400a861507ae035404980bb044a09140c483e705a2082c331808703b214a429b88b48127003c049801d0d0e226400a81070c2a006c1d5864b050625343698b1f0116087c064847308b219042dd86e303d21742049c85707ae003c07b806b0486006c04985250179024e03c80930c060112049c1510296024c02f812d03fe0d42035c01d001e226400a861503ce2dac42183eb0282021429485370d62044a031c525025101160cf81af183a0efc039812b016601aa007c111001e011c03180450f85018e00d8133001f1f1c03188990136011c080883901ea208c007816e81371f1c0b780630156226404d884516da003c417409b80c6005400e80eb108603540698b6d01362072075c899001e210a031c04700c61f1c080888080c7018c0908139008b1f2400d89b10f760dc43df86a9008a067c0d78c1d00e604ac35580eb08e904e600d8133802a047400e412180c6006c0238015003a1f0c08ec19b0235018e031811181561f1c080c54b026e0544195854b069d03d60238b6d0f8501160fa804480c7018c0b740bf83de135a031c0630f8d024e0e583ec80c7018c44c8615002a0074343801b07ae011c09b8093110621144468b6d09f6040441781e110f207ac29281b705ea0564213839104462f44381874c8127018c42180ab01260f5c00a801d026e1a1c00d809b017a149429b814b00ca048440e8b010c9618c40d340bd9132005400e86870d6607dc0438645034d026e00d83d706ae021c292896700ca2eba043c01d002a1a1c00d88990d6607dc1c686450e9a1d2404386e88127226400e80150c2a02ac1b8813707ae024c21c80bd109e13ec04d819903d606dc1d983b10c821914358842702ca2f4454340bd925e259a058c50709f621c2049c015003a21dc049888a8157011c4404063802a007406a8842808f12f40b780b1097a011c0b781fb017a018c0b580a9003a1a1c44c8015097a05bc30a81fb01ea086405f82f901560c3c1b284c3023a131c3cd81d481c312f407a40b1816203d2031c06301e902f602388a481632264088801481570bf4055830e809f1a7434f804e808f011c00a8533097a03d4002821909161f1a043c573048d007e00f8230808f05bc25e81fb10d212f40438047015b0e2407a404781ee12f40fd801b026e046c09e8046810f007400a86af0335020e00a801d13fe2d942b98a551535011e00a801d0d0e226429985fb0d66191432084bd03f6006c4218047071a) (q (ReplayFast.packedGroup 6 0x1ffa018c04306e220cc3df80310fdd0116022800f114a12f4061404f82be0d045d0810f0336118a022c00f114a058c416400f801e2202018c0010d12183c1f581b3044a01f45178ba305a203640ae89db053a1b9401881910ea6095c3648663076d003e02289b1011606d41848021001e0c5c0e984d704f207bc000860f1086089403e84e5054211d43e3888b0c56035410a857906f501164528045105901360008689047a045c49640458042135c13c81ef009d010e000881b0fd6034c40e404186e2004a01cc6091149006e0fd81470196006a015c679104500a60d4803b0b6206a401d82650526307408f803e804b01340a84023828e037400483bf00550006000802500a62294416802307120dc41c3801387ae051c42b807901ba0114009806a800300040f8402580020012011c0011101004e098808d035e067c1df80cc8003014c4528013022a015c4528013070e00940008013011e000e0cd83890235000602987c70002180400940018026030443480130052000c000804100ba000c12584748003000401c88a500ea0cbc1c482490496057c031802306e2074c4258475021a05ec11a40398ffe057c00dc3710fdd000e02980130c02229400980c1000600a44348389035a006a001c7c70026030443480130c02000c452401d808603b45ce801d013d000e00984430005005e01c84d68007004c00180170a1e13540368a3e802f00a400980830712000c00b837100de03b404f812d10ad01be03f800a80870824005401781060e2401183f9002e002c0448239021609ac293842710ee024c0b74017804600f40768209013e11d4093863d183a010a001c01700ea0e1c1b688590d56000a00bc06f00ea00a4020805d08ea005c28d85ac8053014c01488a48127186458140298d5e00a2048c03b0712059a014c013022a009600980250051015e0148012804b229442180250026015c047c389052101ce603816e80af015c01240598a4a11ea02bc013070e004c1c4813701aa08d4019804f88ea1aa451f403383de1aac23d88c0804b22940128387002500964528013071200cc009808708860c241a88a3f004a066c049403380260e2431b80130612024400683510066181402b83f90072013c0058095011e06b40d4814b02a204bc093805900c6307403980b50085024e0228148811f05bc42188770f8e00dc5ca814080af110c011403380d200cc02b80630072002c0f7812f0296053c0d4819f035e023c0cd807305960fba048c075008201740108475071202fa00bc5090a0208ec31d826a800f001c00b40038c9e000a038c0710005022e6028002811302440014087881e000a042c1450005020e0ab800280ff07f400140758dce000a029c053000501be2a48002804f009c001406d8622000a035c0f9000501a607d800280cf2e9c00140659826000a031c96b0005017e101800280bb01fc00140578bbe000a027c5d70005011e003840c8083019c001403d8836000a01cc41f000500d62ed80028067177400140238bc2000a010c4150005007e3108002803b05c4136401b81d206a40a5815101e6017c02c8a110b9205fc00540018006015c1a08000802b19ec0014013914a20b4009800307162c1a009c00300220dd442b86a90d5607b40134011960e000a007c1430fd5001e2e38003800e007400183830065001e0558869001e001c0018011003e004c00880230686005400e8003003600d419a838910f2008428380e502f6018c034403580060e2444640238006084c010401f800e003c008800300360634010400f9086000c007816f003a005444c81e70042001c06a890b0172029c00f80b112cd007e001813f003a1a1c00a88990c2a006c5b281590946007a007c007002a0074007881f106a035443084fb08f61354247892708f613ec26a848f0006005400d81350a3a26ec0b6400f8c3e001e003800f0006004e3508020801f30d4001400790d2004402388810f8e05bc003882d001e210c1128013003329dc1054013802a007444c80d50311003e0078843003a1a1c00a8899020e03540018187006e0414063899d0142250c30a801b11160a7c06b8bd10ade2c3a007c843002a007406a801502ea0072003c015003a1a1c44c8003008e006c00388830f9221ac422882f030e01043ff81070c2a250c0bb80a104f622e412a80f0800f000c00a853b113205bc35986410c8a1f1c44c8015003a000c34386150a76006c0c380391286168429585fb014222d40ec818f0105000e023800f042e005400d801d006a000c06080068007013c00780230006005400e8899008e085c02e8607002605bc4b086b303d20764292887b09a6141c27d8821104a15dc3b081cf0d29004e44c805d0c0e16e4003804f001e008c00a80470f8e064c4b086b30a5214dc00c85cf002600f401b8b7d03b2041404b80c4807b01740078023003a001c3e380150326013c35985290a6e226430380190b72173c0098439086a2e3400d87fd01fa00f4032823f0b3e198c2518b3880cb10e421a8899003a00542b785770d7e0a8c0d184f5087a303a01ec01d0f8e005400d892d17b206ec151856f0af613d401e82e08027226400e8015008e2aac00986630eb6068c3b087650855017600a801d001e008c02e8047042e000c003816f009e226430a868715ce0c6c43d86b30a4a) (ReplayFast.packedGroup 5 0x40028343086a2da40058021000a0742010c001000a10d45b48343066a222a00ec001000a0d0c21a8b69001604741c48879066a2232005c00110420cd44124007905a001c1c2800b04f207bc1c3847506da1aa442c400b870e0db40138858800f00040068015105a001445283fb0f8e05bc2c183890c6e002c287800709a5002e0008435001607bc0db806b099e00d2003c00103de09e4292868f000a007443c888d17ba00dc21489370ec2234c58a862b0ae2199c0c0849f000d0076000831b0d1e0f5c1b885fb003a287c00088c10852197c026401d800a287c42540178cc6033a005c001086a005c00e800a802b014c006800f002a0004002882d071221e4441884504020a6c3ff84fb0cce034c517806510b21afc1d9838501ae151c02f86eb00e2060c5d940158002003c07b800d0d1e00141eb8583105a0054441886f10721fd4517822500fa00bc35f83b30762198c294853700f62e6446d401580021a3c07b83d7002a211410080210ffd00561c380010d1e04dc07b83d7108603541b88033002a1fbc427802180b200ba00ac235143d003e006800f000a005400fc38910f21f2458c87fe802b000441787eb103620843dd807d066e2ccc333886c801f00040028583105a003c43c88450f920a6c3ff81b307d6199c5178ba3044a276c35f845f0389003e1a8882d070e003c040810f0336052451f400f86e2215c0cd8160800b014c4528021000a140c0334005914a007c0028029003e003c00a838907160ddc412881d01ca05ec463857702bd00560078029002a090c1c4806102be010a00ac00f001a00b2002c015000900b61c487ea803f2294000801f005217ac3e389b1001e061c29d83d706ee2ccc44588d30af200040c3884302de01f406889430ce62f1415e814c803f007c4524029914a022c010c005003f1824007c01f16da229430d8001001e007c0b7860f11ea06a41eb801500420d0c440882d01ba0b4c60e822b01c617c2010c843001e007c00a816f11ea004c0e380288027000405d882d0026220200fc00f0042007c0024021914a003c0b7861b0352007c416802100470f5c0a3802301950086440801f8042140c016400f801e2db40e6800f008a007c4524045801e04dc1a1811b03360cbc1f680511839007e00f8085026e0f5c022813d0085011609b801f07ae008c416403190460db4426401f802a2202007c00f02d6229400f8387003e01140ad881c803f00c4022800f114a007c21c853301c213cc1b887bf0fde02dc24586b31792096c0f281d7162e011a00fc01f00ee021c1a08267009608cc508810f023100c6000804507ae003401888450372))) (q (q (ReplayFast.packedGroup 4 0x1406f8122801b001c0018039105a000407b800507ae210c0b7887700e6034c5d1807d044a28bc15e815d00f60edc524875717a2128c3c384290499001e0e68005000e0034007801f1059003e41680411149001e0008003000a20b40b78243114a22041fd8443006a00f412582988007014c00380e10c02001c00780e1002a000c4524015800203840068015108a0a6c3ff80d3145e199c1d980170356049200bc001108a034c42c80f70d1e0f5c09b802f0a4a009200ac3d707120672007c001001e001c0028015002e074430683870f9202dc00d8aaf0ffe00dc0ef866d150a070c02d848b05aa096414786810a62054c46d401b870a0e1c027836d10b1005e00a8007001a005c45284bd02c60dc400d87bf0fde05ec05b899a802f001443c816313ad00560078007000a20bc41087bb0a661acc00a838b06ea096440e804f0fd500560008007000a20843dd882f0a661a3c3068017077220942018bcb0bf612f428883d7001a1fac00a8037103a029440c40178946130200ac001000a10d435580da800f014c003400b800a21da003c001002a0014003888310de208c0058343066a21f410980310005002e000800d000e001443785830d1e10d428887c300561aac354847508ee036c43e84290ec215dc32f8667002d001e00a8007003a) (ReplayFast.packedGroup 3 0x5bc12188770f8e0fec0d28001065e00ec01f82d3183a081c13281d304d201a4161400d8006001c0b7824306a220b41c38090800f002400380030c36182435788e107ae20b41488881038e0272003c0070013014c4524007905a0e1c4168389000220b4002800702de000c00481ad10ee1f1c2148b35012500260d480231101001e41683870002001c41686af02de000c00284350016222c00781a9001a02040048c1d1512162408481790131003e3e380ad015e1174084400d87ae06a406e81dd1101001e416816f0006222c1c4884303ba004a001c0530006001c006882d001e0154452400f865e0694000816f026e)) (q (ReplayFast.packedGroup 2 0x21a2001c1f30003000c4d88005108600040b782250016000c00c87c6800b2db4001c003000e002402480030012001c000803b000a10d443b816f10860004112807d0cc20034445820d09fe13aa006c0010c1a1a24214825f046e0c941cf83970cfe08741344009801220b41c48001105a001c00680050006) (ReplayFast.packedGroup 0 0x14c452800300020e0400840018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2467953 : (runProg 6 (evenMask 217) (s2467953,get4 s2467953 0) p2467953).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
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
  intro h28 h30 h44 h56 h58 h60 h64 h74 h94 h120 h122 h125 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u125 Z3105 125)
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
  have u136 := (R Z3394 u210 210)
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
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2467953 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3999,(R u1 Z5 1),(R u1 Z5 1)⟩,Z901,Z1727,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u7 Z342 7),(R (R Z4136 u56 56) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1053,(R u37 Z1911 37),(R u57 Z2927 57)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u57 Z1250 57),Z2258,Z3385⟩,⟨Z765,(R u30 Z1515 30),Z2401,Z3701⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4022,(R u65 Z67 65),(R u65 Z67 65)⟩,Z921,(R Z1759 u97 97),Z2689⟩,⟨⟨Z441,Z4160,Z441,Z441⟩,Z1114,Z2026,(R u125 (R u121 Z3138 121) 125)⟩,⟨Z599,Z1358,(R u101 Z2317 101),Z3471⟩,⟨Z788,Z1560,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3813⟩⟩,⟨⟨⟨Z181,Z4045,Z181,Z181⟩,(R Z968 u67 67),Z1831,Z2758⟩,⟨Z461,(R u71 Z1163 71),Z2124,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨(R Z674 u142 142),Z1425,Z2353,Z3545⟩,⟨(R u1 Z821 1),Z1583,(R u57 Z2503 57),Z3945⟩⟩,⟨⟨⟨Z291,Z4071,Z291,Z291⟩,Z1008,Z1867,Z2806⟩,⟨Z523,(R Z1205 u56 56),(R (R Z2191 u44 44) u171 171),Z3319⟩,⟨(R u7 Z725 7),(R u125 Z1493 125),Z2374,Z3639⟩,⟨Z876,Z1641,(R (R Z2592 u113 113) u122 122),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4005,(R u65 Z31 65),(R u65 Z31 65)⟩,Z905,Z1732,Z2650⟩,⟨⟨(R u71 Z361 71),Z4142,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1072 u69 69),(R u101 Z1932 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z577,Z1288,Z2267,Z3412⟩,⟨Z772,(R u30 Z1519 30),Z2415,Z3745⟩⟩,⟨⟨⟨Z141,Z4028,Z141,Z141⟩,Z932,Z1773,(R (R Z2699 u120 120) u124 124)⟩,⟨⟨Z447,Z4167,Z447,Z447⟩,(R Z1126 u94 94),Z2052,(R u125 (R u121 Z3149 121) 125)⟩,⟨Z628,(R (R Z1365 u28 28) u155 155),Z2332,Z3488⟩,⟨Z795,Z1565,Z2473,Z3823⟩⟩,⟨⟨⟨Z185,Z4050,Z185,Z185⟩,Z976,(R (R Z1843 u44 44) u164 164),Z2772⟩,⟨Z496,(R u71 Z1171 71),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z3237 u61 61) u191 191)⟩,⟨(R (R Z699 u74 74) u94 94),Z1432,Z2359,Z3599⟩,⟨(R Z833 u145 145),Z1588,Z2547,Z3958⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z4075 u56 56) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1020,(R u37 Z1876 37),(R (R Z2829 u39 39) u56 56)⟩,⟨Z531,Z1213,Z2201,Z3324⟩,⟨(R u71 Z739 71),(R u30 Z1503 30),Z2379,Z3645⟩,⟨Z880,Z1651,Z2606,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4011,(R u1 Z38 1),(R u1 Z38 1)⟩,Z909,Z1749,Z2657⟩,⟨⟨(R u71 Z369 71),(R (R Z4149 u56 56) u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u30 Z1087 30),(R u101 Z1937 101),(R u57 Z3011 57)⟩,⟨Z591,(R (R (R Z1336 u89 89) u94 94) u122 122),(R Z2275 u124 124),Z3427⟩,⟨Z776,(R u30 Z1524 30),Z2435,Z3754⟩⟩,⟨⟨⟨Z158,Z4033,Z158,Z158⟩,Z947,Z1799,(R u37 Z2716 37)⟩,⟨Z453,(R u7 Z1137 7),(R u57 Z2067 57),(R u30 Z3178 30)⟩,⟨Z635,(R (R Z1389 u89 89) u123 123),Z2340,Z3500⟩,⟨Z799,Z1571,Z2484,Z3866⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4058,(R Z190 u67 67),(R Z190 u67 67)⟩,(R (R Z991 u28 28) u148 148),Z1848,Z2786⟩,⟨Z503,Z1177,(R (R Z2164 u105 105) u122 122),Z3294⟩,⟨(R (R Z704 u74 74) u94 94),(R Z1444 u124 124),Z2366,Z3606⟩,⟨(R (R Z859 u89 89) u113 113),Z1592,(R (R Z2563 u58 58) u178 178),Z3963⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4106,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1025,(R u101 Z1892 101),Z2850⟩,⟨(R Z540 u67 67),Z1225,(R (R Z2220 u105 105) u123 123),Z3351⟩,⟨(R u71 Z746 71),(R u30 Z1507 30),Z2383,Z3663⟩,⟨Z887,(R Z1655 u94 94),(R Z2615 u179 179),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4016,(R u1 Z45 1),(R u1 Z45 1)⟩,Z914,Z1754,(R u60 Z2667 60)⟩,⟨⟨(R u1 Z398 1),(R (R Z4154 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1099 u150 150),(R u101 Z1941 101),(R u57 Z3015 57)⟩,⟨(R Z595 u74 74),(R (R (R Z1340 u74 74) u94 94) u122 122),(R u101 Z2304 101),Z3445⟩,⟨Z780,Z1554,Z2450,Z3767⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4041,(R Z163 u3 3),(R Z163 u3 3)⟩,Z958,Z1818,(R u125 (R u101 Z2734 101) 125)⟩,⟨Z457,(R u7 Z1146 7),(R u57 Z2080 57),(R u125 Z3192 125)⟩,⟨(R u30 Z658 30),(R (R Z1393 u89 89) u123 123),Z2344,Z3506⟩,⟨Z803,Z1578,(R u57 Z2490 57),Z3941⟩⟩,⟨⟨⟨Z287,Z4063,Z287,Z287⟩,(R (R Z996 u28 28) u148 148),Z1858,Z2798⟩,⟨(R Z515 u3 3),Z1193,(R (R Z2169 u74 74) u122 122),(R (R Z3312 u120 120) u124 124)⟩,⟨(R u7 Z716 7),(R u30 Z1452 30),Z2370,Z3613⟩,⟨Z868,(R u30 Z1608 30),Z2583,Z3971⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4112,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1046 u5 5),(R u37 Z1906 37),(R u57 Z2920 57)⟩,⟨Z547,(R u57 Z1242 57),Z2251,Z3373⟩,⟨Z754,(R u30 Z1511 30),Z2389,Z3670⟩,⟨Z894,Z1712,Z2627,Z3993⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4000,(R u1 Z15 1),(R u1 Z15 1)⟩,Z902,Z1728,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 Z343 7),Z4138,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1054,(R u37 Z1912 37),(R u57 Z2928 57)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u57 Z1251 57),Z2260,Z3386⟩,⟨Z768,(R u30 Z1516 30),(R Z2404 u39 39),Z3703⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4025,(R u65 Z68 65),(R u65 Z68 65)⟩,Z922,(R Z1760 u97 97),(R (R Z2694 u120 120) u124 124)⟩,⟨⟨Z443,Z4161,Z443,Z443⟩,Z1118,Z2029,(R u125 (R u121 Z3142 121) 125)⟩,⟨(R Z621 u5 5),(R (R Z1362 u28 28) u155 155),(R u125 (R u101 Z2322 101) 125),Z3472⟩,⟨Z790,Z1562,Z2464,Z3816⟩⟩,⟨⟨⟨Z182,(R (R Z4046 u56 56) u120 120),Z182,Z182⟩,Z970,(R (R Z1839 u44 44) u164 164),Z2760⟩,⟨Z462,(R u71 Z1165 71),Z2126,(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨Z680,Z1426,Z2354,Z3547⟩,⟨(R u1 Z823 1),Z1584,(R u57 Z2506 57),Z3951⟩⟩,⟨⟨⟨Z293,Z4072,Z293,Z293⟩,Z1011,Z1868,Z2817⟩,⟨Z525,(R Z1206 u56 56),(R (R Z2193 u44 44) u171 171),Z3321⟩,⟨(R Z728 u143 143),(R (R Z1494 u89 89) u94 94),Z2375,Z3641⟩,⟨Z877,Z1642,(R Z2593 u122 122),(R (R Z3976 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4008,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z906,(R Z1734 u33 33),Z2651⟩,⟨⟨(R u71 Z365 71),(R (R Z4143 u56 56) u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1075 u69 69),(R u101 Z1933 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z579,(R u30 Z1293 30),(R Z2270 u124 124),Z3417⟩,⟨Z773,(R u30 Z1520 30),Z2418,Z3746⟩⟩,⟨⟨⟨Z155,Z4029,Z155,Z155⟩,(R Z940 u3 3),(R (R (R Z1787 u3 3) u33 33) u39 39),Z2700⟩,⟨Z450,(R Z1127 u94 94),Z2055,(R u125 (R u121 Z3150 121) 125)⟩,⟨Z629,(R (R Z1366 u28 28) u155 155),Z2333,Z3491⟩,⟨Z796,Z1566,Z2480,Z3824⟩⟩,⟨⟨⟨Z186,Z4053,Z186,Z186⟩,Z977,(R (R Z1844 u44 44) u164 164),(R Z2776 u56 56)⟩,⟨Z497,(R u71 Z1172 71),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u125 Z3253 125)⟩,⟨(R (R Z701 u74 74) u94 94),Z1434,Z2361,Z3601⟩,⟨(R u65 Z840 65),Z1589,Z2551,Z3960⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4077,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1021,(R u37 Z1885 37),(R (R Z2830 u39 39) u56 56)⟩,⟨Z532,Z1219,(R (R Z2217 u105 105) u123 123),Z3325⟩,⟨(R u71 Z740 71),(R u30 Z1504 30),Z2380,Z3647⟩,⟨Z882,Z1652,Z2607,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4012,(R u1 Z39 1),(R u1 Z39 1)⟩,Z910,Z1750,(R u60 Z2661 60)⟩,⟨⟨Z386,Z4151,Z386,Z386⟩,(R u30 Z1090 30),(R u101 Z1938 101),(R u57 Z3012 57)⟩,⟨Z592,(R (R (R (R Z1337 u74 74) u89 89) u94 94) u122 122),(R u37 Z2278 37),Z3430⟩,⟨Z777,(R u30 Z1525 30),Z2437,Z3755⟩⟩,⟨⟨⟨Z159,Z4034,Z159,Z159⟩,Z948,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u37 Z2719 37)⟩,⟨Z454,(R u7 Z1139 7),(R u57 Z2070 57),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R Z651 u69 69),(R (R Z1390 u89 89) u123 123),Z2341,Z3501⟩,⟨Z800,Z1572,Z2485,Z3868⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4059,(R Z269 u5 5),(R Z269 u5 5)⟩,(R (R Z992 u28 28) u148 148),Z1851,Z2788⟩,⟨Z509,Z1182,(R (R (R Z2166 u74 74) u105 105) u122 122),Z3300⟩,⟨(R u7 Z710 7),(R Z1445 u124 124),Z2367,Z3608⟩,⟨Z864,Z1597,(R (R Z2565 u58 58) u178 178),Z3964⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4108,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1028,(R u101 Z1901 101),(R (R Z2853 u103 103) u120 120)⟩,⟨(R Z541 u67 67),(R Z1231 u120 120),(R Z2221 u123 123),Z3352⟩,⟨(R u71 Z748 71),(R u30 Z1508 30),Z2385,Z3665⟩,⟨Z889,(R Z1656 u94 94),(R Z2616 u179 179),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4017,(R u65 Z62 65),(R u65 Z62 65)⟩,Z917,Z1755,Z2676⟩,⟨⟨(R u1 Z401 1),Z4156,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1105,Z1957,(R u125 (R u121 Z3132 121) 125)⟩,⟨(R Z596 u74 74),Z1341,(R u125 (R u101 Z2310 101) 125),Z3446⟩,⟨Z782,Z1557,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3771⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4042,(R Z164 u3 3),(R Z164 u3 3)⟩,Z961,Z1819,(R u125 (R u101 Z2740 101) 125)⟩,⟨Z458,(R u7 Z1148 7),(R Z2086 u33 33),(R (R Z3210 u94 94) u122 122)⟩,⟨(R u30 Z664 30),Z1421,Z2345,Z3519⟩,⟨Z804,Z1580,(R u57 Z2493 57),Z3942⟩⟩,⟨⟨⟨Z288,Z4064,Z288,Z288⟩,Z997,Z1861,Z2799⟩,⟨(R Z519 u3 3),Z1194,Z2170,(R (R Z3315 u120 120) u124 124)⟩,⟨(R u7 Z720 7),(R (R Z1473 u61 61) u157 157),Z2371,Z3632⟩,⟨Z871,(R u30 Z1609 30),(R (R Z2588 u113 113) u122 122),Z3972⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4113,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1047 u5 5),(R u37 Z1907 37),(R u57 Z2921 57)⟩,⟨Z548,(R u57 Z1244 57),Z2253,Z3380⟩,⟨Z758,(R u30 Z1512 30),Z2392,Z3689⟩,⟨Z895,Z1723,(R (R Z2641 u113 113) u123 123),Z3994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4001,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z903,Z1729,Z2647⟩,⟨⟨(R u7 Z344 7),Z4139,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1056,(R u37 Z1913 37),(R (R (R (R u57 Z2929 57) u58 58) u61 61) u185 185)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u57 Z1253 57),Z2262,Z3388⟩,⟨Z769,(R u30 Z1517 30),(R Z2408 u39 39),Z3742⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4026,(R u65 Z71 65),(R u65 Z71 65)⟩,Z926,(R Z1761 u97 97),(R (R Z2695 u120 120) u124 124)⟩,⟨⟨Z444,(R (R Z4163 u56 56) u120 120),Z444,Z444⟩,(R Z1123 u94 94),(R (R Z2034 u39 39) u56 56),(R u125 (R u121 Z3143 121) 125)⟩,⟨(R Z625 u5 5),(R (R Z1363 u28 28) u155 155),Z2329,Z3473⟩,⟨Z791,Z1563,Z2465,Z3820⟩⟩,⟨⟨⟨Z183,Z4048,Z183,Z183⟩,Z971,(R (R Z1840 u44 44) u164 164),Z2770⟩,⟨Z465,(R u71 Z1167 71),Z2135,(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨Z682,Z1428,Z2356,Z3550⟩,⟨(R u1 Z827 1),Z1585,(R Z2511 u33 33),Z3954⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4073,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1017,Z1869,Z2821⟩,⟨Z526,Z1209,(R (R Z2194 u44 44) u171 171),Z3322⟩,⟨(R u71 Z733 71),(R u30 Z1501 30),Z2376,Z3642⟩,⟨Z878,Z1649,Z2594,Z3978⟩⟩⟩,⟨⟨⟨⟨Z35,Z4009,Z35,Z35⟩,Z907,(R Z1735 u33 33),(R u60 Z2655 60)⟩,⟨⟨(R u71 Z366 71),Z4145,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1076,(R u101 Z1934 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z581,(R u30 Z1305 30),(R Z2273 u124 124),Z3424⟩,⟨Z774,(R u30 Z1521 30),(R Z2432 u103 103),Z3749⟩⟩,⟨⟨⟨Z156,(R (R Z4030 u56 56) u120 120),Z156,Z156⟩,(R Z943 u3 3),(R (R (R Z1788 u3 3) u33 33) u39 39),(R u37 Z2703 37)⟩,⟨Z451,(R Z1128 u94 94),(R (R Z2061 u103 103) u120 120),(R u125 Z3155 125)⟩,⟨Z631,Z1384,Z2335,Z3495⟩,⟨Z797,Z1568,Z2482,Z3825⟩⟩,⟨⟨⟨Z187,Z4056,Z187,Z187⟩,Z980,Z1846,(R Z2777 u56 56)⟩,⟨Z499,(R u71 Z1174 71),(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z3262 u123 123)⟩,⟨(R Z702 u94 94),Z1437,Z2362,Z3602⟩,⟨(R u65 Z843 65),Z1590,Z2560,Z3961⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z4078,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1022,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R Z2831 u39 39) u56 56)⟩,⟨Z535,Z1220,(R Z2218 u105 105),Z3327⟩,⟨(R u71 Z742 71),(R u30 Z1505 30),Z2381,Z3651⟩,⟨Z883,(R Z1653 u94 94),Z2610,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z4013 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,Z911,Z1752,(R u60 Z2662 60)⟩,⟨⟨Z387,Z4152,Z387,Z387⟩,(R u30 Z1091 30),(R u101 Z1939 101),(R u57 Z3013 57)⟩,⟨(R Z593 u74 74),(R (R (R Z1338 u74 74) u89 89) u122 122),(R u37 Z2291 37),Z3441⟩,⟨Z778,(R u30 Z1526 30),Z2439,Z3756⟩⟩,⟨⟨⟨Z160,Z4035,Z160,Z160⟩,Z952,(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R Z2722 u61 61) u181 181)⟩,⟨Z455,(R u7 Z1143 7),(R u57 Z2074 57),(R u125 Z3186 125)⟩,⟨Z652,(R (R Z1391 u89 89) u123 123),Z2342,Z3503⟩,⟨Z801,Z1574,Z2486,Z3939⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4060,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R Z994 u28 28) u148 148),Z1852,Z2796⟩,⟨Z512,Z1183,(R (R (R Z2167 u74 74) u105 105) u122 122),Z3306⟩,⟨(R u7 Z713 7),(R Z1446 u124 124),Z2368,Z3610⟩,⟨Z865,Z1603,(R (R Z2567 u58 58) u178 178),Z3965⟩⟩,⟨⟨⟨Z334,Z4109,Z334,Z334⟩,Z1034,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R Z2855 u103 103) u120 120)⟩,⟨(R Z545 u67 67),(R Z1233 u120 120),(R (R Z2222 u105 105) u123 123),Z3353⟩,⟨(R u71 Z749 71),(R u30 Z1509 30),Z2386,Z3666⟩,⟨Z891,Z1657,(R Z2618 u179 179),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4018,(R u65 Z64 65),(R u65 Z64 65)⟩,Z918,Z1756,Z2677⟩,⟨⟨(R u65 Z424 65),Z4157,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1108,Z2011,(R u125 (R u121 Z3136 121) 125)⟩,⟨Z597,Z1353,(R u101 Z2311 101),Z3449⟩,⟨Z785,Z1558,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3774⟩⟩,⟨⟨⟨Z178,Z4043,Z178,Z178⟩,(R Z964 u67 67),Z1822,(R u125 (R u101 Z2746 101) 125)⟩,⟨Z459,(R u7 Z1149 7),Z2117,Z3211⟩,⟨(R u30 Z668 30),Z1422,Z2346,Z3521⟩,⟨Z811,Z1581,(R u57 Z2497 57),Z3943⟩⟩,⟨⟨⟨Z289,Z4067,Z289,Z289⟩,Z999,Z1863,(R Z2801 u120 120)⟩,⟨Z520,Z1196,Z2185,Z3317⟩,⟨(R u7 Z722 7),Z1487,Z2372,Z3633⟩,⟨Z873,Z1614,(R (R Z2589 u113 113) u122 122),Z3973⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4132,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1050,(R u37 Z1908 37),(R u57 Z2922 57)⟩,⟨Z551,(R u57 Z1245 57),Z2254,Z3382⟩,⟨Z759,(R u30 Z1513 30),Z2394,Z3690⟩,⟨Z897,Z1724,(R (R Z2642 u113 113) u123 123),(R (R Z3995 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4002,(R u65 Z21 65),(R u65 Z21 65)⟩,Z904,Z1730,(R u60 Z2649 60)⟩,⟨⟨(R Z360 u136 136),Z4141,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1058,(R Z1931 u166 166),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u57 Z1254 57),Z2264,Z3390⟩,⟨Z771,(R u30 Z1518 30),Z2414,Z3743⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4027,(R Z87 u74 74),(R Z87 u74 74)⟩,Z928,Z1765,(R (R Z2698 u120 120) u124 124)⟩,⟨⟨Z446,(R (R Z4164 u56 56) u120 120),Z446,Z446⟩,(R Z1124 u94 94),Z2048,(R u125 (R u121 Z3144 121) 125)⟩,⟨Z626,(R (R Z1364 u28 28) u155 155),Z2330,Z3475⟩,⟨Z794,Z1564,Z2468,Z3821⟩⟩,⟨⟨⟨Z184,Z4049,Z184,Z184⟩,Z973,(R (R Z1842 u44 44) u164 164),Z2771⟩,⟨Z493,(R u71 Z1169 71),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨Z687,Z1431,Z2358,Z3598⟩,⟨(R u1 Z828 1),Z1586,Z2541,(R (R Z3956 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4074,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1018,Z1870,Z2824⟩,⟨Z529,Z1210,(R (R Z2195 u44 44) u171 171),Z3323⟩,⟨(R u71 Z736 71),(R u30 Z1502 30),Z2378,Z3644⟩,⟨Z879,Z1650,Z2600,Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4010,(R u1 Z37 1),(R u1 Z37 1)⟩,Z908,(R Z1737 u33 33),(R u60 Z2656 60)⟩,⟨⟨(R u71 Z368 71),Z4147,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u30 Z1078 30),(R u101 Z1936 101),(R u57 Z3010 57)⟩,⟨Z582,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2274 u124 124),Z3425⟩,⟨Z775,(R u30 Z1523 30),(R Z2434 u103 103),Z3752⟩⟩,⟨⟨⟨Z157,Z4032,Z157,Z157⟩,Z945,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u37 Z2712 37)⟩,⟨Z452,(R u7 Z1135 7),(R (R Z2062 u103 103) u120 120),Z3158⟩,⟨Z632,(R Z1388 u89 89),Z2339,Z3498⟩,⟨Z798,Z1569,Z2483,Z3854⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4057,(R Z189 u67 67),(R Z189 u67 67)⟩,Z982,Z1847,Z2784⟩,⟨Z500,(R u71 Z1175 71),Z2154,Z3293⟩,⟨(R (R Z703 u74 74) u94 94),(R Z1442 u124 124),Z2365,Z3603⟩,⟨(R u65 Z849 65),Z1591,(R (R Z2562 u58 58) u178 178),Z3962⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4105,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1023,(R u101 Z1891 101),Z2843⟩,⟨Z538,Z1222,(R (R Z2219 u105 105) u123 123),Z3328⟩,⟨(R u71 Z745 71),(R u30 Z1506 30),Z2382,Z3661⟩,⟨Z884,(R Z1654 u94 94),Z2613,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4015,(R u1 Z44 1),(R u1 Z44 1)⟩,Z913,Z1753,Z2663⟩,⟨⟨(R u1 Z389 1),Z4153,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u30 Z1094 30),(R u101 Z1940 101),(R u57 Z3014 57)⟩,⟨(R Z594 u74 74),(R (R (R (R Z1339 u74 74) u89 89) u94 94) u122 122),(R (R Z2299 u61 61) u173 173),Z3443⟩,⟨Z779,Z1553,Z2444,Z3765⟩⟩,⟨⟨⟨Z161,Z4038,Z161,Z161⟩,Z954,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u101 Z2729 101)⟩,⟨Z456,(R u7 Z1145 7),(R u57 Z2076 57),(R u125 Z3187 125)⟩,⟨(R u30 Z655 30),(R Z1392 u123 123),Z2343,Z3505⟩,⟨Z802,Z1577,Z2487,Z3940⟩⟩,⟨⟨⟨Z284,(R (R Z4061 u56 56) u120 120),Z284,Z284⟩,(R (R Z995 u28 28) u148 148),Z1854,Z2797⟩,⟨(R Z514 u3 3),Z1187,(R (R (R Z2168 u74 74) u105 105) u122 122),(R (R Z3311 u120 120) u124 124)⟩,⟨(R u7 Z714 7),Z1447,Z2369,Z3611⟩,⟨Z866,Z1606,Z2579,Z3968⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z4110 u56 56) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1041,Z1905,(R (R Z2856 u103 103) u120 120)⟩,⟨Z546,(R u57 Z1239 57),Z2250,Z3359⟩,⟨(R u71 Z751 71),(R u30 Z1510 30),Z2388,Z3668⟩,⟨Z892,(R Z1658 u94 94),(R Z2619 u179 179),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4019,(R u65 Z65 65),(R u65 Z65 65)⟩,Z919,Z1758,Z2683⟩,⟨⟨(R (R (R Z436 u74 74) u89 89) u105 105),(R (R Z4158 u56 56) u120 120),(R (R (R Z436 u74 74) u89 89) u105 105),(R (R (R Z436 u74 74) u89 89) u105 105)⟩,Z1112,Z2022,(R u125 (R u121 Z3137 121) 125)⟩,⟨(R Z598 u74 74),Z1355,(R u125 (R u101 Z2316 101) 125),Z3469⟩,⟨Z787,Z1559,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3810⟩⟩,⟨⟨⟨Z179,Z4044,Z179,Z179⟩,(R Z966 u67 67),Z1825,Z2753⟩,⟨Z460,(R u71 Z1161 71),Z2122,Z3231⟩,⟨(R u30 Z671 30),Z1423,Z2348,Z3524⟩,⟨(R u1 Z814 1),Z1582,(R u57 Z2499 57),Z3944⟩⟩,⟨⟨⟨Z290,Z4070,Z290,Z290⟩,Z1002,Z1866,(R Z2805 u120 120)⟩,⟨Z522,Z1199,Z2188,Z3318⟩,⟨(R u7 Z723 7),(R u125 Z1489 125),Z2373,Z3635⟩,⟨Z875,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2591 u113 113) u122 122),Z3974⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4134,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1051,(R u37 Z1910 37),(R u57 Z2926 57)⟩,⟨Z557,(R u57 Z1248 57),Z2256,Z3384⟩,⟨Z764,(R u30 Z1514 30),Z2398,Z3696⟩,⟨Z899,Z1726,(R Z2643 u113 113),Z3997⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2467953 ok2467953)
