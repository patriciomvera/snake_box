import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1320707 : Store4 := (node (node (node (node (node (lf 155653) (lf 1384489) (lf 6510338079) (lf 3187075)) (node (lf 1204243) (lf 132503030849705) (lf 7449960495) (lf 126455917625396)) (node (lf 119307280507029) (lf 105565935485086) (lf 3178761) (lf 119307280507029)) (node (lf 88521223381137) (lf 6107619411) (lf 3506497) (lf 88521223381137))) (node (node (lf 10000343173) (lf 1044931881915941000) (lf 7181492323) (lf 105563317338136)) (node (lf 29138736029701) (lf 1387141674136125476) (lf 811059) (lf 1835104)) (node (lf 51129505521685) (lf 46734143692805) (lf 3326231) (lf 51129505521685)) (node (lf 11476967587) (lf 1540282755446358038) (lf 3195211) (lf 11476967587))) (node (node (lf 92919001325701) (lf 1433647) (lf 1071984270166769830) (lf 123155772080156)) (node (lf 117108525703317) (lf 104465886920854) (lf 2105533) (lf 136352864600136)) (node (lf 6375858207) (lf 14362935495) (lf 3211559) (lf 6375858207)) (node (lf 99517413531813) (lf 136904298930389) (lf 3178845) (lf 99517413531813))) (node (node (lf 1302673) (lf 35737416622125) (lf 15638012073) (lf 100067101294636)) (node (lf 10256632915856673923090) (lf 12953559213) (lf 3162371) (lf 10256632915856673923090)) (node (lf 18143888220177) (lf 1712325) (lf 3473717) (lf 18143888220177)) (node (lf 30239724199971) (lf 12765570287955625000986) (lf 3441009) (lf 30239724199971)))) (node (node (node (lf 1335429) (lf 10920688686960707141640) (lf 1843297) (lf 3383707)) (node (lf 5570224147) (lf 106114751766673) (lf 1974385) (lf 105565330604086)) (node (lf 7969714099905612644488) (lf 35738356162593) (lf 3260685) (lf 7969714099905612644488)) (node (lf 123705863938193) (lf 1531274456545771588) (lf 3195205) (lf 123705863938193))) (node (node (lf 1122313) (lf 1417261) (lf 1900708) (lf 123155503644696)) (node (lf 46731190509573) (lf 103915996881045) (lf 3080313) (lf 109964048269376)) (node (lf 88521223348365) (lf 14295834821) (lf 3473689) (lf 88521223348365)) (node (lf 29139809902627) (lf 999917878962077846) (lf 3178833) (lf 29139809902627))) (node (node (lf 110512261243017) (lf 4228243495) (lf 16712016103) (lf 98967321215016)) (node (lf 99516339626117) (lf 104465886920854) (lf 25636487262) (lf 136353669906516)) (node (lf 12819095707) (lf 40136939708425) (lf 3408169) (lf 12819095707)) (node (lf 12148088997) (lf 136903762026649) (lf 3408225) (lf 12148088997))) (node (node (lf 1187857) (lf 62126769446959) (lf 136904835670185) (lf 116559775957036)) (node (lf 118207768879251) (lf 12684992669) (lf 3227907) (lf 118207768879251)) (node (lf 53328528777233) (lf 1712209) (lf 3424567) (lf 53328528777233)) (node (lf 10847144907794660253730) (lf 51133398294557) (lf 3539313) (lf 10847144907794660253730)))) (node (node (node (lf 872488965) (lf 1333091880732491784) (lf 1585320401457348688) (lf 3506559)) (node (lf 1220629) (lf 8855301943827497287824) (lf 1657386792661942320) (lf 123157516910646)) (node (lf 972865490711117960) (lf 1441187619047604256) (lf 3260687) (lf 972865490711117960)) (node (lf 8265006124671624773776) (lf 1531274456545656852) (lf 3260743) (lf 8265006124671624773776))) (node (node (lf 22541666164741) (lf 90673421184014633310388236) (lf 1892455) (lf 94568469331996)) (node (lf 86321931657363) (lf 12148048020) (lf 3080313) (lf 126456722931776)) (node (lf 8117414157133615939724) (lf 1613957) (lf 3277083) (lf 8117414157133615939724)) (node (lf 29140078338053) (lf 119311441764553) (lf 3424597) (lf 29140078338053))) (node (node (lf 1206988891270258692) (lf 12819243183) (lf 136904835915977) (lf 109962437656616)) (node (lf 1237015) (lf 35738221977629) (lf 17249018097) (lf 136353804124246)) (node (lf 14966841503) (lf 1477220814650114056) (lf 3440941) (lf 14966841503)) (node (lf 12148056197) (lf 136903761928345) (lf 3514795) (lf 12148056197))) (node (node (lf 3288604689) (lf 62126769446957) (lf 62129722712109) (lf 136350985551916)) (node (lf 118209782145171) (lf 4362592311) (lf 3293443) (lf 118209782145171)) (node (lf 53330676293657) (lf 62128917192721) (lf 3277117) (lf 53330676293657)) (node (lf 100616656707747) (lf 15101304989) (lf 3252619) (lf 100616656707747)))) (node (node (node (lf 2483200005) (lf 1044931881915957412) (lf 141302345490649) (lf 94568200896536)) (node (lf 46731190509587) (lf 3691405347) (lf 1085498367650955440) (lf 1572928)) (node (lf 1270064574955216914) (lf 869299194305052832) (lf 3178773) (lf 1270064574955216914)) (node (lf 2617548835) (lf 118761551593620) (lf 3457353) (lf 2617548835))) (node (node (lf 40134926082057) (lf 846773498580123812) (lf 1612345298024710182) (lf 105563585773596)) (node (lf 117108525670547) (lf 1396149973036711974) (lf 17181909208) (lf 117661166649416)) (node (lf 4228128799) (lf 179226167279687) (lf 3178785) (lf 4228128799)) (node (lf 11342749859) (lf 123709622509721) (lf 3424599) (lf 11342749859))) (node (node (lf 11611119757) (lf 12819226791) (lf 16175145161) (lf 126455112319016)) (node (lf 47830836387863) (lf 1423172670715166748) (lf 17248952513) (lf 136354877866086)) (node (lf 53328528793629) (lf 7969930299079227113608) (lf 3309873) (lf 53328528793629)) (node (lf 56627600613411) (lf 9150593986187708924056) (lf 3457383) (lf 56627600613411))) (node (node (lf 11879456909) (lf 91882494582086001678942224) (lf 62129856929839) (lf 109963242962996)) (node (lf 1261021641035644936) (lf 4228309023) (lf 3449251) (lf 1261021641035644936)) (node (lf 106113677910173) (lf 132506252353737) (lf 3375425) (lf 106113677910173)) (node (lf 127005875298467) (lf 1826911) (lf 3449251) (lf 127005875298467))))) (node (node (node (node (lf 286739) (lf 26940786663461) (lf 6376087639) (lf 3219847)) (node (lf 1543675923) (lf 106114751766697) (lf 7449927727) (lf 131953475846196)) (node (lf 119307817394327) (lf 1581121) (lf 3227913) (lf 119307817394327)) (node (lf 106113677893785) (lf 1744981) (lf 3522881) (lf 106113677893785))) (node (node (lf 11074084997) (lf 58826892337187) (lf 6913024035) (lf 109961363914776)) (node (lf 46730922074117) (lf 1387141674136125460) (lf 679987) (lf 1884262)) (node (lf 85835946946058649289785356) (lf 178125716103172) (lf 3375385) (lf 85835946946058649289785356)) (node (lf 11476983971) (lf 1540278906820018198) (lf 3244363) (lf 11476983971))) (node (node (lf 110511187370117) (lf 3288719399) (lf 127558852591782) (lf 126454307012636)) (node (lf 99516071190661) (lf 12752183462) (lf 1810621) (lf 117661971955796)) (node (lf 12819112095) (lf 15436677319) (lf 3227943) (lf 12819112095)) (node (lf 95119098552453) (lf 123709622493337) (lf 3277151) (lf 95119098552453))) (node (node (lf 1433745) (lf 62125695688749) (lf 136905372803273) (lf 1409068)) (node (lf 10256777031044749778962) (lf 12953559197) (lf 3187075) (lf 10256777031044749778962)) (node (lf 35736342732825) (lf 1810629) (lf 3506485) (lf 35736342732825)) (node (lf 56628540137507) (lf 1810525) (lf 3457393) (lf 56628540137507)))) (node (node (node (lf 1335443) (lf 1333091880732508196) (lf 53332690051153) (lf 3408255)) (node (lf 10134659219) (lf 132503030800529) (lf 62129856716849) (lf 109963377180726)) (node (lf 972865490711134356) (lf 11806208975238779502624) (lf 3162383) (lf 972865490711134356)) (node (lf 123705863905425) (lf 1531274456545771540) (lf 3227973) (lf 123705863905425))) (node (node (lf 13745036271621) (lf 26941055082509) (lf 15570862244) (lf 131951596797976)) (node (lf 46732801187861) (lf 103366241058964) (lf 3080313) (lf 116561118134336)) (node (lf 121506572181645) (lf 117111478853765) (lf 3490073) (lf 121506572181645)) (node (lf 29140078338083) (lf 122060287959190) (lf 3211601) (lf 29140078338083))) (node (node (lf 900803498022609028) (lf 7449468967) (lf 15638257865) (lf 100066832859176)) (node (lf 117108525670533) (lf 104465886920854) (lf 25636487230) (lf 123159664394326)) (node (lf 14966579355) (lf 44535120453641) (lf 3424553) (lf 14966579355)) (node (lf 11342749829) (lf 136904298930377) (lf 3440993) (lf 11342749829))) (node (node (lf 2214731785) (lf 35737416605737) (lf 9150666052579047833768) (lf 117659287601196)) (node (lf 100615985504407) (lf 864795044384964764) (lf 3252619) (lf 100615985504407)) (node (lf 53330676293661) (lf 62128917192777) (lf 3522871) (lf 53330676293661)) (node (lf 10847144912193109426215) (lf 53332555767837) (lf 3359091) (lf 10847144912193109426215)))) (node (node (node (lf 1409359877) (lf 128104447402149) (lf 1585320401457348640) (lf 3539327)) (node (lf 29138736029715) (lf 3691421747) (lf 141303419314385) (lf 126456051843126)) (node (lf 1269787) (lf 1441187618913386528) (lf 3293455) (lf 1269787)) (node (lf 8265006124671624741008) (lf 121510599237829) (lf 3342663) (lf 8265006124671624741008))) (node (node (lf 40134925950981) (lf 90673421238059478307602444) (lf 61029808136231) (lf 98966515908636)) (node (lf 99516071190675) (lf 103366241058964) (lf 141303956185305) (lf 131954281152576)) (node (lf 8117414155484147122316) (lf 14295801989) (lf 3440925) (lf 8117414155484147122316)) (node (lf 10773096719422698307588) (lf 136903762043093) (lf 3490133) (lf 10773096719422698307588))) (node (node (lf 10537279629) (lf 16040468655) (lf 136904835915945) (lf 116559507521576)) (node (lf 30238247673875) (lf 35738221912093) (lf 17249018081) (lf 131956428636256)) (node (lf 8191210140627843104918) (lf 1477224663142154248) (lf 3522861) (lf 8191210140627843104918)) (node (lf 6641602578041397330052) (lf 9150593986187843240136) (lf 3539297) (lf 6641602578041397330052))) (node (node (lf 5436088337) (lf 35737416572945) (lf 1957999) (lf 100067638165556)) (node (lf 1253401) (lf 4362592303) (lf 3326211) (lf 1253401)) (node (lf 53330676293649) (lf 1513262256791027728) (lf 3326269) (lf 53330676293649)) (node (lf 100617059377319) (lf 1810645) (lf 3375481) (lf 100617059377319)))) (node (node (node (lf 4630683653) (lf 8560081976655523119240) (lf 8302034753247350751392) (lf 98966247473176)) (node (lf 46732801122323) (lf 3691405331) (lf 1153054011731607728) (lf 1638472)) (node (lf 87421711769747) (lf 1153027620231151792) (lf 3211543) (lf 87421711769747)) (node (lf 3422871587) (lf 120960574849172) (lf 3490121) (lf 3422871587))) (node (node (lf 9740061028098951421956) (lf 846773498580123788) (lf 1612349146650951718) (lf 109961632350236)) (node (lf 117110136283283) (lf 1396149973036711958) (lf 16712007896) (lf 123158724870216)) (node (lf 6375612447) (lf 179227241021511) (lf 3277089) (lf 6375612447)) (node (lf 99517413499043) (lf 136903762043081) (lf 3490135) (lf 99517413499043))) (node (node (lf 253969) (lf 16040452263) (lf 16175145129) (lf 131952670539816)) (node (lf 47832447000599) (lf 1423171020843745308) (lf 17248821441) (lf 136355548954736)) (node (lf 35736342749209) (lf 8560262138234951729288) (lf 3375413) (lf 35736342749209)) (node (lf 30239724216359) (lf 6376104027) (lf 3539303) (lf 30239724216359))) (node (node (lf 10805715081) (lf 97318524526761) (lf 7584211047) (lf 116560312827956)) (node (lf 1261025489527685128) (lf 11732417495893667069982) (lf 3482023) (lf 1261025489527685128)) (node (lf 123705863954589) (lf 5839167571) (lf 3408193) (lf 123705863954589)) (node (lf 127005875364007) (lf 53332690034775) (lf 3473785) (lf 127005875364007))))) (node (node (node (node (lf 141839281831940) (lf 26940786663433) (lf 12913153249393756520478) (lf 3416479)) (node (lf 1812127763) (lf 97318390276241) (lf 16108085422) (lf 136351522422836)) (node (lf 119307280507017) (lf 35738356260913) (lf 3260681) (lf 119307280507017)) (node (lf 123705863938201) (lf 51132995624981) (lf 3547567) (lf 123705863938201))) (node (node (lf 11074183301) (lf 96218878664867) (lf 7181459491) (lf 116558433779736)) (node (lf 46732801155093) (lf 1387137825643986964) (lf 203416228479026) (lf 1966192)) (node (lf 85837127663781805736280084) (lf 14295834821) (lf 3408153) (lf 85837127663781805736280084)) (node (lf 93469629776035) (lf 1540282755446259734) (lf 3260747) (lf 93469629776035))) (node (node (lf 92919001391241) (lf 4228259887) (lf 130857387475110) (lf 131951865233436)) (node (lf 117108257235077) (lf 12752183446) (lf 17181671612) (lf 123159530176596)) (node (lf 14966595743) (lf 15436792007) (lf 3260711) (lf 14966595743)) (node (lf 11611218085) (lf 136903762026697) (lf 3318163) (lf 11611218085))) (node (node (lf 1433759) (lf 35737416622121) (lf 136905372803241) (lf 105564659515436)) (node (lf 10256777044239291965458) (lf 12685058221) (lf 3195139) (lf 10256777044239291965458)) (node (lf 53328528777241) (lf 1613965) (lf 3522869) (lf 53328528777241)) (node (lf 56628540203047) (lf 53332555817045) (lf 3482023) (lf 56628540203047)))) (node (node (node (lf 10872832132) (lf 1333088032240467976) (lf 53332690051105) (lf 3441023)) (node (lf 10403111059) (lf 7084346957107568115856) (lf 1657386792662171728) (lf 116560447045686)) (node (lf 972861642219094152) (lf 1441187619047702576) (lf 3211535) (lf 972861642219094152)) (node (lf 123708011454617) (lf 1531270608053633044) (lf 3211591) (lf 123708011454617))) (node (node (lf 22541129293829) (lf 59927477755949) (lf 1605796) (lf 136349643374616)) (node (lf 46732801122309) (lf 12617949348) (lf 3080313) (lf 117660629778496)) (node (lf 6936696433977169445004) (lf 13490495621) (lf 3522841) (lf 6936696433977169445004)) (node (lf 29140078370853) (lf 118761685827734) (lf 3342673) (lf 29140078370853))) (node (node (lf 900812294115631236) (lf 7449600047) (lf 15638257833) (lf 1376296)) (node (lf 6641530511650192507012) (lf 1548349) (lf 25636356158) (lf 126458199326806)) (node (lf 12819095703) (lf 44535120437257) (lf 3457321) (lf 12819095703)) (node (lf 12148121765) (lf 123709622395033) (lf 3473761) (lf 12148121765))) (node (node (lf 3288473609) (lf 62125695672361) (lf 7315742763) (lf 123156845821996)) (node (lf 118208171548823) (lf 1564735) (lf 3260675) (lf 118208171548823)) (node (lf 35736342700049) (lf 53331750363153) (lf 3195197) (lf 35736342700049)) (node (lf 10847144912193109418018) (lf 1567305453124927516) (lf 3391859) (lf 10847144912193109418018)))) (node (node (node (lf 2483101701) (lf 128104447402121) (lf 1585320401457250336) (lf 85772107743256)) (node (lf 46730922074131) (lf 3557187619) (lf 141303419314353) (lf 131953610063926)) (node (lf 1270031589472165906) (lf 141300197744801) (lf 3326223) (lf 1270031589472165906)) (node (lf 8265006124671490523280) (lf 120960776315076) (lf 3375433) (lf 8265006124671490523280))) (node (node (lf 22541666230281) (lf 103915728511141) (lf 1612349146651181126) (lf 100066027552796)) (node (lf 117108257235091) (lf 1499191) (lf 140754200363224) (lf 136352327729216)) (node (lf 8117414157133615890572) (lf 1630279) (lf 3490077) (lf 8117414157133615890572)) (node (lf 95119098552483) (lf 119311441764505) (lf 3359063) (lf 95119098552483))) (node (node (lf 95118293049477) (lf 11745452199) (lf 128108608430249) (lf 117659019165736)) (node (lf 47830433718291) (lf 33538661785629) (lf 17249018049) (lf 136354475212896)) (node (lf 1318945) (lf 1477224663142137864) (lf 3178801) (lf 1318945)) (node (lf 1368103) (lf 8265118743802991411352) (lf 3359079) (lf 1368103))) (node (node (lf 5436219409) (lf 62126769446953) (lf 62129856929895) (lf 1474612)) (node (lf 13745439023113) (lf 4362592287) (lf 3350935) (lf 13745439023113)) (node (lf 87046200935750735069642768) (lf 1513271052884049936) (lf 3309887) (lf 87046200935750735069642768)) (node (lf 127005875314855) (lf 14832803997) (lf 3408249) (lf 127005875314855)))) (node (node (node (lf 4630814725) (lf 1044928033423917192) (lf 9445746397716005126304) (lf 100065759117336)) (node (lf 29139004497941) (lf 1482805) (lf 1153054011328954544) (lf 1736788)) (node (lf 10604470418) (lf 1153027620231053472) (lf 3227927) (lf 10604470418)) (node (lf 87650737709102135901454371) (lf 1761367) (lf 3539273) (lf 87650737709102135901454371))) (node (node (lf 9740205143287027277828) (lf 846771849111306380) (lf 130857454854342) (lf 116558702215196)) (node (lf 86321931657349) (lf 1396146124410372118) (lf 140754200363224) (lf 126457259802696)) (node (lf 4228112407) (lf 179227241136199) (lf 3457315) (lf 4228112407)) (node (lf 11611185315) (lf 119311441666201) (lf 3539287) (lf 11611185315))) (node (node (lf 385055) (lf 16040583343) (lf 16712016073) (lf 136350717116456)) (node (lf 47832446984211) (lf 106115557138605) (lf 141303956250817) (lf 47832446984211)) (node (lf 53328528793625) (lf 8560262142083443769480) (lf 3391797) (lf 53328528793625)) (node (lf 56628003282983) (lf 6241869851) (lf 3285391) (lf 56628003282983))) (node (node (lf 11879587985) (lf 106114751783085) (lf 7584210991) (lf 117659824472116)) (node (lf 1261025489527668744) (lf 106115691372719) (lf 3514795) (lf 1261025489527668744)) (node (lf 106113677910169) (lf 6107603027) (lf 3440961) (lf 106113677910169)) (node (lf 819750800968704162) (lf 6510338139) (lf 3506553) (lf 819750800968704162))))) (node (node (node (node (lf 1204357) (lf 26940786647049) (lf 15034212510) (lf 3359103)) (node (lf 3422740499) (lf 132503030833321) (lf 16040902830) (lf 1490998)) (node (lf 720660063086346376) (lf 35738356260897) (lf 3178765) (lf 720660063086346376)) (node (lf 106113677893777) (lf 51132995510293) (lf 3178821) (lf 106113677893777))) (node (node (lf 13221798021) (lf 11678343330) (lf 1900740) (lf 117657945423896)) (node (lf 29139004465157) (lf 1387141674136010772) (lf 2039929) (lf 2031736)) (node (lf 85837127663781805736230924) (lf 1646789) (lf 3424537) (lf 85837127663781805736230924)) (node (lf 1351717) (lf 122060287959238) (lf 3342667) (lf 1351717))) (node (node (lf 110511187435657) (lf 7449485359) (lf 16175145191) (lf 136349911810076)) (node (lf 117110136316053) (lf 12282282134) (lf 7449862207) (lf 131955623329876)) (node (lf 10671579287) (lf 1646665) (lf 3309863) (lf 10671579287)) (node (lf 99517145063557) (lf 119311307448473) (lf 3375457) (lf 99517145063557))) (node (node (lf 11678236816) (lf 62125695688745) (lf 132506789159081) (lf 109962706092076)) (node (lf 100615582834835) (lf 12685058205) (lf 3219847) (lf 100615582834835)) (node (lf 35736342732817) (lf 1810573) (lf 3359031) (lf 35736342732817)) (node (lf 10846928735012546469922) (lf 53332555816989) (lf 3506545) (lf 10846928735012546469922)))) (node (node (node (lf 1089541) (lf 1333091880732508168) (lf 53332689952801) (lf 3473791)) (node (lf 84672462880915) (lf 8855301943827497320592) (lf 1657386792662171696) (lf 117659958689846)) (node (lf 972865490711134344) (lf 1441187619047702560) (lf 3244303) (lf 972865490711134344)) (node (lf 8265006124671624773784) (lf 12544200348022960848916) (lf 3227975) (lf 8265006124671624773784))) (node (node (lf 40133315338245) (lf 90671650296583557193433100) (lf 15570862244) (lf 92369446043676)) (node (lf 83418980732527781374738436) (lf 12617949332) (lf 3080313) (lf 123158187999296)) (node (lf 8117414157133615939732) (lf 1745093) (lf 3195163) (lf 8117414157133615939732)) (node (lf 29139809902597) (lf 122060220711062) (lf 3391829) (lf 29139809902597))) (node (node (lf 1206980094371930116) (lf 11879702695) (lf 132506789404841) (lf 105564391079976)) (node (lf 7822122132367603810436) (lf 35738221977645) (lf 210014103650366) (lf 131955757547606)) (node (lf 14966579351) (lf 1477224663142154308) (lf 3522857) (lf 14966579351)) (node (lf 11611185285) (lf 136904298930329) (lf 3490145) (lf 11611185285))) (node (node (lf 5435957257) (lf 35737416605713) (lf 7449960547) (lf 131952938975276)) (node (lf 118209782161559) (lf 35738356211743) (lf 3285391) (lf 118209782161559)) (node (lf 53328528744465) (lf 62127843385361) (lf 3244349) (lf 53328528744465)) (node (lf 96218610196643) (lf 1843421) (lf 3473779) (lf 96218610196643)))) (node (node (node (lf 4630585349) (lf 792726454291169416) (lf 1585320401323032608) (lf 92369177608216)) (node (lf 29139004465171) (lf 3557187603) (lf 1153054011731804368) (lf 136351656640566)) (node (lf 10404368998033204142098) (lf 141300197630113) (lf 3440913) (lf 10404368998033204142098)) (node (lf 1335331) (lf 120960776315028) (lf 3424585) (lf 1335331))) (node (node (lf 40133852274697) (lf 6936768500368374268044) (lf 1612349146651181094) (lf 1277980)) (node (lf 99516339626131) (lf 34638307581975) (lf 17181909224) (lf 116561655005256)) (node (lf 2214846487) (lf 56630687899719) (lf 3522845) (lf 2214846487)) (node (lf 99517145063587) (lf 136904298930391) (lf 3408215) (lf 99517145063587))) (node (node (lf 10537246853) (lf 12819226795) (lf 16712081641) (lf 123156577386536)) (node (lf 30238650343447) (lf 1423172670715232300) (lf 17248952545) (lf 131956831289446)) (node (lf 35736342749213) (lf 110514274869385) (lf 3260721) (lf 35736342749213)) (node (lf 30239321546787) (lf 9150593986187843141784) (lf 3424615) (lf 30239321546787))) (node (node (lf 82209907429036952849055752) (lf 62126769446929) (lf 7584211051) (lf 105565196386356)) (node (lf 1261025489527685140) (lf 4228309039) (lf 3416479) (lf 1261025489527685140)) (node (lf 88521357631641) (lf 16175079633) (lf 3350935) (lf 88521357631641)) (node (lf 100617059360931) (lf 1810589) (lf 3424633) (lf 100617059360931)))) (node (node (node (lf 9463472261) (lf 1044931881915957384) (lf 9445746396616225063072) (lf 1245208)) (node (lf 46731190542357) (lf 33538661720085) (lf 811091) (lf 1753174)) (node (lf 1286173) (lf 1613893) (lf 3277079) (lf 1286173)) (node (lf 11208532131) (lf 1540282755446358086) (lf 3162443) (lf 11208532131))) (node (node (lf 9740205152083120300036) (lf 846773498580074636) (lf 130857454854310) (lf 117658213859356)) (node (lf 99516339658901) (lf 1396149973036613654) (lf 2105565) (lf 131954818023496)) (node (lf 6375596055) (lf 127008023060679) (lf 3260709) (lf 6375596055)) (node (lf 12148056227) (lf 136903762043033) (lf 3359067) (lf 12148056227))) (node (node (lf 148437157003280) (lf 1450033) (lf 16712016041) (lf 98967589650476)) (node (lf 47832447049751) (lf 12953559221) (lf 1157561459784024256) (lf 47832447049751)) (node (lf 53330676293663) (lf 22146793562) (lf 3424565) (lf 53330676293663)) (node (lf 56628540153895) (lf 6107586587) (lf 3375473) (lf 56628540153895))) (node (node (lf 14027071633) (lf 132503030849709) (lf 7449960551) (lf 123157382692916)) (node (lf 84122774184073) (lf 106115691372703) (lf 3547567) (lf 84122774184073)) (node (lf 123705863954585) (lf 5704933395) (lf 3473729) (lf 123705863954585)) (node (lf 1035923583082487970) (lf 6510338135) (lf 3539321) (lf 1035923583082487970))))))
set_option maxRecDepth 524288 in
private def p1320707 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xe323a6c10d021e02c40bb800d00ce1b2c18e82cf0ccd08be015822f0c3618b4234802b0f0a00ac00980170e92158c27e85b309760eec1c6837b0c4d08be230822e8e93054c015805b002a004c00082a505261d2408a4629818218661fa8396845f054c06880690052003c117810d021e12ec3238419816205dc006806703de08760dc821c845f0f443534153805a054c32641bb83761d4a0a9c02f005608bc3118461045e00ac0a984190c5a18a430d876f0f1a1862314c74d02a51066015822f005e188c037806b0026005c20c862509760f2c39b8628845f054c117874d85a201b4035801500261b2e153879b0ab91b161e683bd0d8a1e1c36547498efe038235dc51f0b2317742c8422f845e1d22236c2e50dc908be230822e851f12ac119c4fb0bf508be117811301a201bc035802f00d2004c00b8029001e08cc33c828f08da1adc39b86bb07721d5c35c472f8ef60e32236c0c70e5e11b41584749805e1a6a147c10f021a02cc063800d0dd61adc10e873703de1dc435d423381a201bc03580690026005c014800f0e920a3c3a682328f3b0cfc1d64233821e071411982210cf609ec39b806702fe19fa3abc4ad06f61d5a3cdc4f70af60c4a3c6c2d30ee701b403587508ee305fc0334749845e054c036806b0e92197c16987518b060c4a3a4c1c9085108be0178749045d049e1f58126845f00bc11787510cf21dbe0e087528ea31e34342828f838210a2117c00f005201a401780d10226054c11783030ea219e436086e508da0874127828f09a212da3a8c0d1022610a43c687710d0908be10f8221033e08bc33c876f001918862d885f90a6508be11081c90f1a1a120a9c02f0056054c31184610056054c31087730056054c3a8822f0c311e1620c86248ea318843a8861a88db1bac154808e88330f1425d42dd89aa12da0a9c0d100de01ac01780690026005c014800f08da054c16e86a8863b06d413d81ef04350b7623082dd04661aaa16ec1c5043a088412780670e6e1abc1e6878482a711b408980d100de01ac0178069002a004c00b8029001e0a0c3cd82dd0cf21e7436081530d6e1e84345876900ce05f408380b5001a06d40f8821682a70a0c3d0868b0ed21cdc03386bb02fa0bfc087831d0832054a3d0c2930e260a923cfc29305491e7622f87728f2f135425c477380521e5a16ec2830ee6070416e82390556068c371479b88da00a423087968f330a4c15c479785061e560e282208ed307cc3b445a5853a1692128c2510f23050c033476d83e20b1a3b4c2fd05811d9627d85608ebf1db43ae453789fe14da236c02f08da1aa4333822f0b4b19e42a8c2df0dc911b6068806f00d6004c00b8029001e11b42308665031a19b439b87650ebe19a2277c2cd0dc911b6068806f00d601a400980170052003c3c8822f0cee11843b4818d0cfe11b40dc800d0ec21cdc33d446d843a0884127806702fa043c1e683c70cfe19ec215c77b0eb908ce1e38329021a10ac05a81b9001908be036806b00b60054009801100020b54153855f09f214cc2a88127046608bc1ee846d06be1694277853102311da63b486848dcb1b943c9c1b705591db62d883eb0ed91e460e4846108511e3e1e8846909751e361e884ba8f17105c27c85ca8f1300b4326478786f60e323b4c3d10ed11cde1f587370eb91e160bf810e8f0713e42fb84aa8e230c442c1c7110b051e060e284288eff146c3bec6030a5d1d361e683c7077a19fc33d867d07d61d3439bc4170e6e16ba3bdc755095d1de61f183968eef02cc15747758cee1d2c35547738506070410b47718dd61dbe059808e8edb13e429981268ed713dc2fa84ae8ed3117425d47678dda15ea3b2c1c503721d8c3344761878e1d823b1c3c7001a1d8605a810c8ebf0ca4215475d87d60e423adc1c508551d66193842c8eaf0e343aac6f50be91d4e17282ac897b134425e474988c21d223a8c2df0e9f0724156464f8e8a195c32783cd021d06361e6818d021d1d361bd838e8c9f193c0c686568e97031c1e3810c8e93117c360474787a20ef4368474588c2072410e45458bba15123a1c4c90e83181c2e3473f80be0d7c28686030b411cf622484b68e030bc4380830c8e7716042e7c5d10b9d1ce61e484ba8e6f18142e447358c0e177a2ebc5f90bad15ae27f856a8e670b440b5830e8e630fac0b584128c0f1824303472f855a0abc05d86ea8e5b175c2fc860c8e5717e42fb472987fe104a393c26b0e4b058c18947238c1a15a62fc85688e4318342dcc5f90b711c7e19784268e3b05c4188471b89fe1592384c7090ac5062e0c580668bd717ac252471982fa019a38bc1a70851140602f803f0a16180428045158b2613d602f84f50a291c560d682a08e271594388c4af09fe17fa387c1cd08511c3604882ae8e1705c4187470989fa16ca383c23f047606841134705879212e2381c5670be5175630485d48e030ae42bc85678c12159a37fc00d03fe022c16346fd895e0c3c2fb86fb8bf215f2275c00500be1394301850c89d3001427584e88df30a4c15146f789fe160a37ac6050b5d1bce002835f09d217c42d146f189f2157a377c5f50ddb18142ae45558a1618042aa46eb836e071c00646e9889e07d410f46e783be10dc25082b88dcb0ab415781c70dc702cc00646e187ce0fec20946df86520e5236ec2710619) (q (ReplayFast.packedGroup 6 0x13b400244f389e60012402c3f70d891e761dd879c80870f1c0214803867e10f206dc37b01b60e822f5c51f0a23144402f4195800a065428d44e581b61a7a128c4e5000901f603e82508b5f18242f545578c0e17ca29dc5570bba14ea2b2c5ff0bea161430285650b5e1f563ea82a290030ee41d5476b81de0ea22aec0a50ed6157229cc05f0a16180429c47ff88f61a8a3fec029021114462ee85108ff70a4c2a847f98d421fde1ff869e8eab0dec3aa84ac84ff126421f827f03f903a607483aa8feb0dec1c547f388e6132a3f8c0d105910bfe17f82fd00cd1fbe24685f28fdb0dec1d147eb88b2109a3f4c1230d9d1f9e06887e587f20eaa1fdc38107f60e7a270c60109c200122c5c5f10b15140e2f885028eab1d541c44709876e0eaa25ec2a30e120e2a232c4650979169e25685f50c0a16bc05587d50a690d7e2d3835e8fc707541654791858e0b1412c87908f170bb416545f786d612c43c585f68fc3172c20b47df814a03f23eec3d108d201241ad47db8842108c37947d981ae034c275455d8aba16bc3ebc2a50fab128c1c5476587f20eba2a6c7650a991f4e06d82ba84fb0a2413e80668aab155402f452d82ca105a293c5f90a4d13fe27f852c8fa30f0425c450d8a1a017a3e7c36109391f360ea82c68f97031c15742338466153227dc4fb0a991f2602f85a90c02142a3e3c1f505851f160b587508dff002c04586ff058e096416247c386f61f06257875507150a3e105828f0a991efe163808b055d152e2fc854a8f7b073415947bb86ca10b23dcc26b0ea11ede22384288a57027c3c444fd8f1214ac27e85fd09591bee37d854a8f6b0dac20b47b3834e0ab22d1c5a306bd1ec60b887af84ea1eb601c821101fa15342f285288f5703bc1d647a9814a051e0b880f6811b02340a347a784e20c4a3d2c45f096d1e8e0b887748f370c343c7c2ed05851e361df84b88f1305943ba478587961dfe22e84b48eeb00e407e4773879e12e23b1c2e10ebf13542624757830604d23a5c0ef05891d260d382a48e8b1134214473781e20b1a38cc0a507191c060fa859e8633097c18c46c585c6131229ac5350961193e02c823e87630c941d8839484ab09540d18226828f051c08e45b5807212c42da80f88c4312c407b85b58bfa16ce2e8852a86170b1c16180d105da03dc18585b18df6149a2d2c491069e11cc19a8444863b113418e418b839610a20bfc17f031516861b583528b3f03bc163455f867e112c221455183be0ae229ac6ef054514ce14982cf0e0114660ef820c89f30d8c26244dd88ae137425b44ef895a1bbc15044e3814a0a9a246c6090b6902be00280af09c2180428c43dd84b612121c7c0eb00cd0cae178830c863b06e421442818502019a16ac0c50731010e021832b06b508be271859f06bd07be23d83ff099d065630184e4831f0d1422a834082fb0bc423d86e682a7063c0308194829701b403583108253052c203412386f60e8208bc35100de0d3a034c4a3071900be23f84c8801f003c3c4402d88f61232015c5a106bd003e007802b0c3d004627e8534801f045c068806b005a00bc0348013002e0044014800f0252054c20c85a509de0a7409185510ee9048e3a581ef02fa048c3af85510c71048e1c786c50c42048a0bec10f021a02cc006822f0ebe18e40be8718845f154435741ef88120f34087810d02fe02cc033800d03de193a112c1c9056106d605f818d85ce0aba0a9c12909de1dcc0a9417d83de1d12094c02f0d3605f40948017002606d4035806f078e0ef41e686a10d3a063434f41b581a200a408781830d3104a60a9817d001e00a400b8013002a01a4035806d01a204a433a418d87ba1e1a094c6cb02520f1c1de869d0eae1a7a094c10f021a05dc0588129059a1d340068067036a089413d823682fb18dc33a800f0052004400b8013002a01a4035806f01a2045c11784f905aa1a64331818d0d420c74033817d021e0f1c39b869c863b1a640c686a10ed21a1c3cf856309fa16cc3ae869d08c20c743b144f98052004400b8013002a01a403580d1022e08bc091853309f2157c2d8879f0e911dee1ff84cc8e931a1c34c8769031a019c350817d0eba043c389c3c70d3908be31b867505a208ba30dc0bf055d16962d286a88a5f0bb41624153805e054c34d422f824614cc27c855f054d054e3c786a6822f00b4326802b022e08bc0a984e70c2913de05b82ae89cf0b9c1efc2af055a02dc3754117845e1064014802f01a2054c11783df0c761d2c08b863c87bf0f7c20cc2e70dc90f7e31d878f0c8d08be20c802b045e1c4c30d43dd8b5e13dc2e483ff08290e3e31c818d0c81045e3bd81530056016c009801700021e1c071851b09ce14bc08b83df07ba0e3a20cc22f005e10643898678883308bc009801708320f1c1de87130cf61d5c33e441988c20344014810f021a054c034800f0e9210643194749845e1c4e38987488e9b0b3c331422f82a60344017802b002a004c00b8029001e08bc3a64771843e067c110474d8c3e1a9c3c786a90cf218ec0c1810f020e0f241df80b10d6e1ae4006837b071a16cc27e8563054a0a4c3b6868a83e707cc033422f805e08bc33c86c1005600bc31181530c760344036806b00d200540098029001e1dc422f874c8ee300ac01786230026005c1e483bf0d6e1ae41bd87490e12) (ReplayFast.packedGroup 6 0x15342a4826d0cc515262a486cb835a198a2a4c4b708ba029434d86090a921bb437d82a68a9b1d8c34c44b58a9a12d4301c4570d4912d607884b504be109c3e786a48b630d84213454d81e2180c13a80a508ba1a6c01c854d098a1afc166863702c616c2301c27501e212d6052860302e2058c3508637096a0f2c34d80390d7e15363a68663035a138c2a682108d7f0ba42624603898a0b3438b86ca81e3134435284d501e21a62300c1d50fe117461cf84c9066a11cc21e45bf8b66173c1dd85d101ed03c626980a504ea1a840b880f10ac71174224869b0d460ade23d82b688c7100407243b785e60bd427840f1884e10a40d383270f621a6a008c01101e216fc33a83b7096e131416f84570d650ede30f8687097212dc1db84c5059a0b9417384630796115c337864504d6058c301446387aa158c23186d30cde1b3c322826b06f6180418943b7897212dc1db83bb098a0b3417282e70ac6180c13584570cdd180e189857d0a4e152c301803908ae1afa2dfc0f1002219d42df84c505be1a622dfc61f04ea1a1c33a84b90e1215ec2be86f50a4e152c30180390d360f2c1dd86a10d3e13141bd82e70b7e18da384c275098a0b34173831302c618da37dc2cd0989180e108820f034e075415882c70122034407c456382e2058c32040f189a21a9426984d50022187c34386990cea1a8413a817101e21a7c3fc8563059a0b9c18986370b020fac2e784128c0315ec37a85be8ac705c415682af034e02442b180d1058a0b1c17681d506221bec105456386f6051c1d0848d0a4503c626a869909a61a840b8827501e21a8c23d82b70ac61a6a298c2c5058e09640cf81fe856f0dac24885e90bc2179c27f860081e31a64350817104ea0adc34d853106220c4c17682cd058a0b0c15682af01e207e4012800c8b7f027c1f5838a8b770b34157456388ba0eec25d45318b02173c2be85970a4e180a1eec33f0abe0f7421e445189921c841cf441f87ca0d7a20ec36d0f39103e23b802a86b3144c29e849108e6109c21e831f066a0d3a15bc3bb08a212ea092c47b099504662788589067500461ac86990d4e1a7430f84d50fb216fc3318293014a06b4152855b0ac6158424685b30022173c27d840f09aa1f6433182f905ee1d7c16682e30c6e034c35081190d4a0ddc20e841f07f20edc394411984da1e1415b869b007203e2069c16f02ca0fac28880f70826049429880d307fa046215bc2b70415103e26a87d90cc606b414980a5054a158c2cc85b30ab6181c2b385510d461f4c34f82bb0b76034434d80390eea13341fc83af0e120cd4350840f06a51f6617084c48f3b0ff4200873e82df00d40b780fc8c1300e410845f986fe0e2a1acc3590d4d02de06480b700190d661ac82930d3a187c2fc86090e9a198c2e2826b0eff1bb42bd832a8e53036c34f46098526131416682e90b8a18dc37681630af60bc418746058af61bb438a45c5814a0a8a1acc5c506b20ba434e861f098a17e626984d10d421a940b882f104ea17e21acc3590b8918062cb85cf0be117162e286010cc61a7430f867505e209ac30484d309a21a843528171062215e42be85810c0e149c2cb85cf0be21a6c1dd86048c130b9c26246058ff21332301c1710be1180630f84b909a61344331869d0d421a94135817105e217e618885790afa16042b385d50c0e149c2cb85cf02fa1a8c2f8869b08a2133426587f908e6200a2ddc7d3057616ec34f45f180720dac3ba85ef86aa0e1c20b45c5856a1712295c16507d617bc295435986b21a9c30f869d0c6e19d404f816305ca131426984d10d421a941f582f104ea0c443a98581034e173c3d884130d360eec3fc43598d3a1a9c30f86370cea027c0b182e5098a134c26886a10d4a0fac1788275062215e42bd857d0b02159c2ea86f50a4e173c0be83910f1203f420b84130d460c7c34d802906d21fe419f83588ba31f9c20945c58c9a198c34385c50c3e1a742e886a70b7f1a642df86748ba31a9c2ec85d1077618dc135809f02c60c4c2be852709ca03da2e8c5d90ba218da2e2c5c50d4e1e5c34c45ef86d6149c3f045ed8a2a0cf22e2c69d0bb2171433086970c96187431a826b02c60c4c2c085cf0afa149c04f80f701fa00e434585ed0efe134c34883eb0e5117b6068868f0efe134c34883eb0fca104a2e2c5c50bb3177431b45c58bb218dc326861f0cc60bc404f816304d60c4c2be852701ee03f401a80310af61bd42bc85670bda0a642e245ed81a6027c1a387d909c2076c2c382b909461796191838c8bb3176431b45e3889210a22ecc5d90bbb0b4c33145d98c9a187c2e8c09f02c6198c34d826b0b6300e418985b101f917160eb82b88b7f0b7c3af45bb81a21e722c7c295052e13a22bbc293057513ce2bb84f28ae715dc2b945218aee148202fc5c500bd00162e2800489db1774276453f8bba14fa284c5dd0a1114162ee85048a8717c42a1451d8be214722c4c5f10b1d00ae301802a84a3180c12845858c0616222b6c6030ad9142e300850a8a9f16142a745538b0a154a2cbc5f90b2d143e302850e8b3717442dd45998ba2166a0cec5e5033914f62f285e28a2f17942ec45138bca16621f0c60907c112962f784a48a1f17b425243e18b7e0f820cec53d033901de28b807680bf144c02f450b8a16017a278c50f00bd0016278800489db))) (q (q (ReplayFast.packedGroup 6 0x168216ec0d50d320924350817104ea1fac34e8563096d035626a85610fd60f3c12483cb05ba135406a864d08d20f5206ac69d09ba1a942b083cb0c3e0f3c34f82dd09aa0924350845d0892134c34d86a30c6e027c0b280d50ee90f561ea84b88ac30b7430182490d420b7422486a30ac20dac2ebc45d0d3515861e5861f04921a84171863702ca0f3c35087f908f61d0c20a43cb879e1a7c26a82490d421e5c1e483d10d3a1a6c39e86a3066e158416f82e30cea18dc05583eb0ff20f2a2b0c2490d421e5c1e4869d09aa134c31b83eb07a21a6c16e84570d4a0dac1e7873d0d461fe423d87b28a5710d42eb860d08790f3e26a83cf0f1a187a1e7c2dd079e13ee22f864c879f135425c83bb07661a6c34e84d5079e201431b44d387ee13121e7c2dd04921a8422b852b0d490f2e1bd838b073e1bd42db430b834e178a124c4d30a4a0fbc18584d305ba12e41e783cb0c3e1a6c22f864d0ee61a7418582df0cea134c3ec8663035a00e4124856109f6084413686028f4b1124351430b89a61dcc34e830b0f0b1e94326477389a61f42185c30b0d4a115c26984b68617134c18587730c3d0c2e269869906161e1434d430b81e60e0c10084d30a4a0b34185863705ce0fc417486750cc602940d687af02aa0042185c03904ea027c0b187c90f5e14a40d384fb0bc6083c35181d503be0c2c34347eb87e613123f1c1bf055916f6303877a8b3b13e421342b784ea05c415b452587de1312291c1b70019053e0a7840688f3116c21442ef85de0e3e0af830e85170ecc1d3428185160a020ecc29305e20aea067c025019d035629286f50a46123427f809f066e1fd43c387ed07d20c8406a87db03b10bfe17f82c3058a07ec1c7435185320a6c12841d9866e00e42ce85bd0bb60d441a987ed087210d4190836f01aa03640ec84788ba30c7c213443d87fe132212dc48d0c0e17420fec443087a096c0fe47c9813e058c3ba47358e6a12423d9c7430821032606486348e4b09d439247238e4604923cfc55709591d662ab84cc827f04dc09f84128e4f082c0ea82c28d97035c07b460184ca0bcc18644818902132a2e1c27302da0c4a1f6c3ed064516d622584288aeb0044326447585be13120f4c12503d10c6623a843485f705b4278426784ce03ea17cc2110332083a0f6c1ed041d099e300820e80f31f241b940118d3a187c03c8011095a17fc2fa871b0dea131416682670cea029429a84e30946069c38c82d7863e10b2133c2cd05be0b9417386990cc618dc13581630ea1058601a816101f9034e06882c480f3004430f807901a60244052809f0b8619d20aec2f905ee143207ac1d705320af407a820e81a7187c03c869909b21a9426d86a101a60b5c30f8699095a17fc38d867504920bb418c815c84930b3417086cb09c5057625685ff0a9e057413382490d36082c0d3875882bb057425685ff09fe05bc38d805f0aea0bec3cf8293035206bc2da40d38d32136c35084d90d4a034c16bc4ad0bfe13fc0b785f30c0e132c23e82d6881f100426642d789961334103c4770f39034e34c82df09b61a8425685f50dea15342ff84ff02de17ec29e85fd0b9e153c29b82ed02ba0c6434c82df01a609243d9820a81a71a6416f829d09b21a9426d86a10a1a017c2b6840f0aea198c16b82fb01a618dc02c81bb016e04d20aec15d027a188203cc61f095617cc2ff85f50c0e1bdc27f871b0dea1c9c33a80a50ebe01e435284d70d4205c407e87750062081c17982f5076e163c15287d383521792103c0fd00621d7c1888265040e0a942c784cd0e5213c203cc4ab0bfe13fc052875f0e361bdc18184a7091209d426f840900f20b342e284e3061a1ec614a8297035e1f4a03cc4ab0bfe13fc3af85f50dea17cc30380788e4f187c25585ff0dee1ec416682e505ce198c39386368f63187c38687b08fc30bb43f147d389d20eda3d8c4ab0bfe13fc3d886a509ae1a840b887750d361f3e25a86a48f6312ac2ff84ff0ebe17d437a85f30c0e0c0c253848909be102403cc079080a056c0b18763899a132c23e83da80f309d424484ab0bfe13fc3af85fb0a7a17d437a854f0be6181c18182ed05e20bcc17a83b70d0e13d42c585ad0ec6058c3a886210eea177406883730596124403c87fe8ec714341ed84c908ee00ac1be838d063e0fb4191842d034e18223afc03502da03f2390c1a70415168e1058015041d0326064800c88f30944274850d08f2168a388c2470995170e2e182ae8c630f9420945c385be0b9c31c45c185ca0b9c318440584ea1c42133c2670bf614f42ff854f00720dac107824b09210fb6018801d04210f6e1ed850b0a2217042e1840506f60fb41c54541803a09442a043dd88960f722dac4ad0bea1bd42a685f30bfa166428684f10bca09442c480390b6a0dac1a9837f01aa0cf439085ae8e53056c09f80f687b70df41ed838a87c30df41f283fd07c106561bd837f032a03922f2c50b0a1a161c128813b86fe179209cc13902761332390c4210055103e136840f08e200aa207c40f091d1c5e23e84ca8023193400886a68e1311ec26446d3882a1b3e24584ce8a9b0df41f2838a896b0c9c3f54227864e112c213407983aa07ec0fc820b044e069c11c823d00f20a4212ec7f3087d03c612e848480231a7430f801101e212d42a4c603096d12d630f84b501e2) (ReplayFast.packedGroup 6 0x4223ac4d908e9001e00386fe89e713643ec437d80521a9a18cc37d06fe13cc2c9835f06720c622e4c2df0b3916fe13a820a8b7b176c2a7820a838f030c0e382b08b4f042c1cc810d00f60ca402645a18cf215ac33e442f88c20cb4217459b8196165e05c800c8b2b1134221457f85da1dea2b5c47b08a115a61b68173082d158e1b68414829b0b1c0a682c28ac305441d7454b85d21992220c1ab09d1081e1798483099506de0b583eb040d032631a82e70c6a13dc15682af036e0322207c473088105760ae840f0a19081e10384128a930fac1ac452b89f210b2294c1f9058d00860858021021d145e055809d0c49145613a830c88a30cdc1ff852b093e1142289c4ab05e21d6227dc661035a192a26ec29309dd0f9e1f383fd082510461f383fd0821134616883eb0b4d12de2ff84ac8967025c15144a5888e109a245c4470e1d121e01484ab0d4d100e0c38402850f0a1c327447d8abe1a7a22fc1c908f1100e0bc806686cf04bc1b3812c87a301bc0358414879f0a4c15043c588fe1cfa1dfc33707490eee24683a486b313343a08412869f024407e4309812a028c128420385261bdc38d856b04060c3216ec45f0975080e15c820305410ade0b983128127143427882510b1e024c151428b8702100c23d833708a109a617a873e849311f423b873e805b0dac01642218b1e0eda103c3cf0b9105f604180e0829f06f40e7800c822b07e416540db86d6105206cc3ad029e0a2a06ac48b099502162b4860d0ef500ee0e4867480530b740be84b30492035434c84d10d4a1a84103802902be05c40b581730c3e0f441df83c90d361a7c34e836b01b213c428685030efa00ec042802a81b30bcc23e82690e6a133a042c3e50822171c24683e10246021408a403b86f60dac23b843d0c16184430786f50b3214f4248822104ea0d541c68013007500a6014836b06e21a6c1e883bb078a187c34f869d06f60d3c2bc85c70892104c1f280db01b216e430682b705ea1b3c18842b7856e1cfc19d847708a1036634d83bb0d3e0f1434e83d10c3e0c24091833b01b2145206dc47b06161844307859b0a2e036c091868701a2036439f84210f9a10da1a7c36b0d360eec34f83c50d3a0f4430f8371091a181c184812301b20adc19d830b88f610f215bc5930b1213d41db847d099d00a620a85c70ba6181c2a7802908e611ec351843f03aa0adc32682750616082a184c3bb078a1a7c34e82c986f60e7a15bc1f50d0e0bc42664029882a174c2e6853d0b96165c27f85c70c0e133c24882ed05e2097c13a82710d0e1934331879500520adc34d83d10c3e034c07d42b786aa088624882750c9a0c7c110420785ba05f425985d1040d088624882710eb6198a103c2490d420b7426886a502fa1fe41dd869b07661a7406a8699077e187c0b884b30612081c1b583fd08020d3c15b864d0592144c29e8355092200a411042c98c9a0dac0b8857f0b9a183c224841709e214342a1802b024a108417682f10d0e121c1aa8029059210dc2ea85df0922088612f827106b20882164c52903aa079c164819b01a212941c280f6890f10842ca85970baa178421b849103aa097c138821906b30714331434f840e0dac20083ff0d460d642bf84490bda0d3c2cb85e1092209d4138864d0cc607142f1444985e609a418843598a2614f41a7849104d217b2103c47d040d0c261b5817104ee00dc184849108f6131c351831106b215fa184c5e90bc2179c27f85970b9e17bc07e417d8976175c25d817d0f4907be04380e082fb0d1c16e80d50d3205f412484d10d4a1a84218834303de0fe41d387f883df11ec1b584c90c22183c2e7853d082a0c24248417d897613ec0be868705ba092406a869909a212ec35286a104ea112422e86a306861a6c23d81ef0972177c2f486070dee133c38e83f90ed6187a1eac58f054905f625d844905ba134435286a301aa1a6425d82f1024a184c307845f0ad6145c0be864c83df11ec350869f0ff207bc19b86110c1e166c28b839f093e10d21e5c49d092e094c243432b8b7a15e20fec443033e07f216ec5490f0a092435080d50d3209d416e868707aa0b34195869d079619d414984b70c6e0ba4331877f0e2912e61b58490896f05ac05583130ece0a8a1e5c32b0d3a0f5416680d50d3209d412486a105ce18dc1f5816b062616042e784b70f6a1a6a195c3d5059a035434c82dd0d0e09d412486a106560b9417486750c6e0a4c0b583130af215ec2b385d50dda0a84185817d0d450cae1f982dd0d0e0f5416680d50d3209d412486a109720cac30f832f0afa15fc213854b0b2e14f41e544b987920e5c06080c705d512de22e84b687ab035434c82dd0d0e09d412486a1098a134c1f1863705e205ac18885790b02181c2e784cb099a11dc23e879d06e2105a1e7c6f507150b7616e861f09720efc34f82490d420f4434d836b096e035434c8275079e124423d87a4879f035434c82490d4217a42f386f70a9e173c1e782cd06260c340b582ed0c6e0ba417386630cea06b439343cf898a0f8c1ff841085bb035434c827504921a840b882dd0bd217842f386f709fe165c2e78313059a1fac26284d30d3a0f8c31b85f10826027c34d85bf0ff10b7606a869904921a840b8827505ba0b34189857d0a96165c25b83cb88ba112434d86a306d600e4248820f0866)) (q (ReplayFast.packedGroup 6 0x9342dd403380661932081c6810cfa0ffc25885f3091a0e9409183370cf60f1c33c40338956113c07780d100660ba438a844f020604041fa87e68e2b17cc246869f0ff2158e091869c806712ac00f82b501e600cc2b18662889f113c3504701859e09ac07881ad0886180417a86bb842201ae0358538849b12c41ff85e705ea18dc16887c504e609322f8c643066e18ea2ddc4b10bfe1c6c37b867d0c7e05ac16880970f8a0c3c0f7825a8a5f19f431f84d10d8500ce2ff854f0e361bdc1e387d9006619d2227c44f0a5e165625685f30c0e1dec34f4563895a17cc24686750d461fe434f869d02460ade25585ff0dee17cc30382cf01c2021c28f851d056e158a2c9c26f0625158e07084cf061e120c0b985108a5317f42e782f50be612341ff87c30246104c0be81730a4314741db445388b210a2227c2c7003e0b1412c83bd06861584180427b8cea1ffc34e41f982d60c3c0a4c7850ce904161de83b50fb21c540a4867a81e30b3c135830c803f007c0fa82c705860534077810508a603c40c7401f86fa007c2544023837e0744006401f8be6181c246827b0d5e007c01186ad07fe113c06880e70202048c15886ab0ef60bb416181f907e60034013839a889f15fc162427b8d420df4255827b003e17fc37b838f02020abc16682e50cc618dc0b5864d088709ac189438f8bfe1bdc162852905da18dc0b587b30b760c3a011c0ef058e07ec1de859500460b1213dc1b5003d01f61f580ab0fe9007e1be807d0d5e007c38081c384f61ab203ec6a1003e01f40e18674850b1e0c2e541c386fa07d425685ff0dee1e1438081c3089d01f61be801f00fa1c0433e827b895217cc303821e80fb0df400f807d095a17fc37b81c303ea1c04227421f83ea1e3c3bd41c383ea012422a821f04be1e6a03ec01f00fa0b341be84a703861a741e383410fd6110c26f41c3895a17f42e785f303ea129c21882b501e60e0c1e9834700921154401821f04f60a140a6806680fb07d40778737066614a43ec800d038602f4020807d042d093625685ff0e36025c0f785f30c0e0934278416982d2158a00fc699003e1a8212dc273076d055e0ab816709e107be2e685ec812f0a5c04b8534803f0df421882b501e6007c1a383bd078e0e3c324867d0cf60ffc1bd84ad0be617fc2fe848d0c0e1bdc2e7880702460cec2c685930a4207bc2f8815f02e6096c30081188be3104c1f2802a83df181c21e877b08de0bd40f785ae871f007c2f883c70d3a0df425685ff0dee03842f9848d077a0d1c21882b501e6202432a83ff100e048c19d86bb010d038617a838e810f05f407080870a6920261de837d095a17cc24685ff0dee0d1c218860110161d44187827305ea2022405c15f02e6202608c869f100f0ffc16445f1803e0f1c34e837d095a17f42e785f30c0e12341de834708620ad4079869f0ff217c2401c2cf0c0e123433583ff0be30dec091839f067616342c9852104b6104c1f2802b087a1dec23782f50b5e0a5c07045ed8be20a8200fc01f06fa19d43ff864d0efe1a7431b816b0efa17b435247ff89a218da3f9c4f1076e099418847f187fe17f42e785f30c0e104c12dc3070ef50886223825a803f0df400f82cd05d219d40a4c4ad0bfe1bdc38d854f0c9a00ce331826b035a1a6c0198220803f052434e80c107ea1ebc00f87e7811a04ba0a4c37d02921e5616682e90e2b19d432684ad0bfe1c6c3ca84ad0bfe1bdc38d82218cc609ac3dc8715061a05cc1104795835e02b4153414986fa129c1c183d301de1e540a447d98e9a19d202bc3f700ae04d23ebc32107111f460af841282930df4253838307a603bc00fc7af058e0b1408381fb060201840a4801e8f9b039c08086eb0561008e158830100c2050c083802300991ece05980c30019165605980c302021e32227c3410b29110e0fa844f088506de32a86530c5e0ffc0db47af82061ba23d2c0bd00191e5e34286c9036f0dec0db4795816202f43c6c52900191ba60c087908bdb0cbc25241b7815606da2a5c7150a950cce0fa82c085ab0ccc16a43538bda0d4a088c091020d011e02381108977041c234c0bd01620032229c2810dd108760f8821c8323018c0c8407d80fa041a010c0410042043403e8025042d10fe25d845308d20d0a104c30d0fc20822207c32f07290cd60ea8335081d08660d3825f0431063e222818f087d1e1634c877f85a218da3bec2750ea11dce197839a874f0d0c1d3476b848a024a3b3c31f06a91d2638d87488eb70c54162455f8db21b442af86c08e73114c39c46dd859e1b723a1c27706251d0619b839e825b1e7c3bd401f825a007c02645f18be20a9a39ec2c50e6b0bb4266472782aa15d238ec0d107491c3e184850c8dff06b415346fb8b060c32367c0750e7d0ade1db826f056d00ce0198210857f077c15f4665854e0f8c37d40cf85be0ab406782ae85230a4c17882b8846f1d9c37c41a5846e069412782908c2307e4161460f8ace181c0ec860b8fce1332242c2530909182604d82508c071a0c13a86488be3029c2c745ef814a0e2a2f4c0950bf108ce25882330c11179e2ab877a8bc71fbc25445e189b2134a126c4cd049a13222efc6f50fad176e0a4811c8baf0bc434345d18a22147c0724257829a0b0c0d28257060117360d781a909d114e629c8174885f072c21740118402) (ReplayFast.packedGroup 6 0xbc00f84ab0be6181c13d80bd01620034351811505da040a085c64d095a17fc37b810b036a170415741298886198a085c5ff0e361bdc094811f02d6052418980e10c0209cc33a810b09e104a631b81290cea00bc00f80f30c32021e2f9848d0d3a17fc37b82b50256038430081450ff21a7c28881230a3e021a0a2c27302e61d42095c69d0d461fe434f837b059a17cc3f883e3098a088426f4129803e18a433a85ff04f6007c077812b0cc60ba41d58129080e05dc1b3412b859e153c37b8180805f00bc350410985a20424085c1ef052e12ca084c60102ae0c3c12d8312805f1a641be810b005e024406380c10c6e052432681f30ce900be08583830862007c084802f036a0abc3618224805f00bc33a410b82160df4095869d056a03cc0a280b3018619340da8259059a0b9410741458c9a1a7c06d8674825704ac3298145036a1b0c32c863c828b051433d412b803e03bc09580b301860b1c162800d03ee0544180412b81de03cc13d80bd01620034095867484b306d425585f30bfe123437b823907fe16ec09142398c7e113c006816b0376110c335410b82160df433a81b5055e0b34112c2e50c9a083e3c5863682170df434e801f056a03cc03d864d01b61a7a03dc0ef021a042c03d8790828b1934048869d01821e140f98636821303bc084402f8d3a18643c28637005e1a7a084c3ad06860eac1cc8357080e0514084420985a6110a017c16b07fe12b43a885f30bfe17f430386f70b9e038418784150dc200ba0f9c4ab0bfe1bdc0b5830f0e360a9c29a82970f8a09cc2e683b6830309ac0d68181041205543fe412b832e12b42fd853d0bea1bd42ff854f0e3617cc3038091056a193406d869f02060bb417a82f3059607540cf81a303e604ac352847b0b7e09d424884b9035e0dc42f2412b85d208e411e812b098a125421441f38cc61f6437f41038fca133206dc4ad0be6123440383ff024617f42e785ff0a9e181c2f382f505e614a408183e503e60f4406d41f387fe083c21984c882070bd4139830502060eda0dbc3fd0c61064616880ab07d60c3c1dd857a82a305441d54181859e110a0a1c5a10d05046e0a181910601007e014801e820f02cc0618714803f007c3504045861e0c3403882610a7100ce3038180803f00cc02287cd036e1ad40228033003e1ab408d83c70d560dec0838091017e18e41f587c0820f0f1c355804907fe041c0aa81f30c720fac142841283e7012411241b7808a00cc3e6837d008a06dc00f87f9078e07cc2544225817e1ba408341f38bfa173c0da86370e621a720dbc045003e00cc08dc3d3014f031c112401f803e0ef416283430eca0bb42a44045803e011405383f907fe1ab407783bd06860eba053c0450d6a007c358811b01a203bc35681b70d560f1c05386a8836f1ab429786b4830312342ea839f093e13343f084388237011435a84a90be6181c39e4045808a0df206dc73f08fe10f2053c33709521fbc1d24045836e007c02280d101de1c4c047409782361a0435e86cd0c8605ac1688097095a1d442f985ff0bfa123437b85cf07420384187816901b6128c17983b700be14d42778559014e110413c411b823612b42f985ff0bfa123430386f70b9e06041d083a5070217c426684c9040e05ac16882f508fe1d44367841483031ae431f816b05a205a4070830f05e60602047c7f90d4612b42f9848d0d360efc34f4045836e1c4c022402f85e601d4017873e808b01141fc801f06860ebc3fc4045803e1a8c0db8045011e046c25685ff0bfa1bdc2e7877f0c6e07e4070816b07ce0bcc20a869b0d3e0db41e28450830318fc27a83e7099211fc1af411b8cf218cc33e83370f3e12a422885f30bfa11fc241848d0b9e1dec1fd816904d1023e1da869c808b007c1a1803304b20f4c0608045030212b404785f30236181c39a81f28303030402284ad0be6181c0c0810702ee07cc2bf869e8303010438a4045808a060408342598eda11a412c41b786fa06dc16083bd01a212ea297c5e3024512ee25687f70be61234091869e858300cc0db804907060b043a383ff0f2e191c16387af03e212ea160c52f006507ce0f982c08a5f0ef40248383058e07c4298852f058a0bb409645318f5e12ea0dbc383003e00cc2b083d301de0d0c16282ed0a620d0c25485f30c0e06da298c6470eca14c23c7c4cb040e11fc3ce456187060f4c077856101621d6605e8715858e07c4006456187060f4c1a182588a931d64256425981de0b1416387af04b2041c022856100cd00ce34c86a100661932298c16b0a9100ce019853106fa06d436187150cb20abc172878b8f8a1e0e13586628cb302cc06180c7001a06ec32c4715836a18da361c2cd055e02cc06180c7001a18f40dd82d30cd119663e2826b0cd114c6019801f06fa06d425685f30bfe123437b853107fe048c2dd85c1859a0b94331863702d6110a2ddc0d1055e0ab405980c3001a179c0cf878a8a6314c434f84ad0bfe1bdc07782c7058a09640ff82ed033e1bf418682ad02d609ac2e04531859a0abc15681010a61113e31f800d05a606ec33543bb8dda1bd43ea424d8da20f24361403380660df20dbc7650999040e28e808680671a643508033089e03bc068801f020619643248655036e0ffc1e384ab0ca217cc19b83ba8207113c07780d1003e040c22780ef0066)))) (q (q (ReplayFast.packedGroup 6 0x17cc0af81730136159c0ec829101c607942f541ef859e0bc42ad86f10ace15f40ec829105de0c340ea81e504be09bc278821b0a3a072c0efc1b901c6020400641db82d60b4c18741d785ce0ab20e3c2cf0bfe1bdc07085f30c0e0c34187826104de13c428681c7081a13320e3c5ff0e36159405686090387163c0d582a0821f0bc4087400180021a82081c1030955000600086988257159c303860b0aed040e38187fa81670bc430740018052000405981c30256040c342412b803e0004059868705e212ac31481030255070e000801f016618a40e1864b0cba18bc178816b0245070e059800105aa007c31481c305260bc414e81c702d60b4418785790af6159c37681d90546034404885a6838f0bc40a2864683871a5c31a81bb810e12da042c0850aed03562b3848d0c0e03520c8c249099506061bd837f01c504b604d85f8821f11ec09287230e5a1b9a06ac799100e0cd4267400180520002024c37f0979000634c801f000205ac024864b0ca6197417883eb095a17cc2ff85fd0c0e1bdc2e78311061e1cc420b82d3018b1004388805f80ea017c06a855904f10126024837c80ff1b2434282d1015608dc18740498d3a000406182f102d612ac2ff86f7061e0b342fa86f5009201fc3de81cd01220b5c3ae407f800212ac0b585ff0dee082433140498002030c178811f0289000631b8001020a030a000c64d06fa1a740618049003e03cc1ce807f018a0b9c1ce80bf01e61ef434d84ab0bfa16642ff86f700fe0bc42898401021e076c0eb8001081a102c1888273040a0d4a000c5f30ace17f42e785f50dea15a4000850d05760d4425187d6821f17fc2a78663056609ac390404986fa030c024810d85e21652078c5f30c0e1dec36640498c9a030c1788049059a0ba407884ad0bfe1bdc101830d04d6197a078c6850ce20a4c078404981860df40798048818b03143514049873a12b42f9856705e201240868674821301bc20b40c5867e112c1ee81fd08a5030e00f86868167007c06280b30792043c34886570d5e190436a84b10bfe1bdc38d81090cfe031c35786d5096217fc37b871b021219fc17880c30cda1dcc0e683930859043e087869882470b4437e410f803e043c059c0b30d41030e13582d3061902ce34c864d00520df4062812305e212b409685ff0c6e1bdc0b5831104d6198c059812305e205ac18782cd0f7a04b2059c0b3018606ec006412d82460bc409686c90d0a191c0b58190825b048c17881448247007c34b868d0c6a05ac26886730236198417281230166030c3f1800c8247007c047866082370b4c3dc40c58d421a6400f80c5021f0ed434381058d3e0ffc289837c818b1a84014864d0d32007c2eb81b5003e031434486770d6a12b42ff871b05260414166854a820b1ad425685f30ace1fec08286b0818b03141de859506f9031634e80c506f903c6167860501e104362f981058c0e036a000c5fd0b9e0002062c795095617cc30380c507a6007c0bb8447094a10a41b084cb020a11cc0de827e81b71e640ea84d309be111c12e40c5803e03cc0868347077a031406d812d0d91036e06d812d0d0a1b6404287fa818b031436640db8ce61a5c34780db0d25043600f868707a60e7407984870093012435140018ad204fc28684f101d6147400080e280e701cc29c40ff87fe144a075c5f50dea17cc2b3825106a20dfc15d80830715031607980c5077a1d1c347807f0ca9031634586510d8201fe178807e812f06fc006408f85ca1ef203fc4ad009317fc2a785f30c0e17542b381df0aa20afc373829b099a120c20080e30a36147c1a8851104e6168a017c26b0f7a19c2010c019033202ba00fc02f003e00840e482b101fe0b1c10a84288087031c15881c70a45007e00f802f0042010c0e482b1018600340f88256808702cc073810c804300bc00f82dd00421a82019c4a90aae1c22010c02f003e01fc35a80330042070a019c677005e007c358808f068a1ab404b863907fe00cc35484a90be617d430386f500fa1aac02480e701d6010c38486b2809301243b6810d0ec20314006409787fe00cc3548049012e034425485f3091a048c31486aa812f06043b687a50219023e00f87ab011e046c1a1407f803e00bc03f802106fa12ac2f98607043e1a7a010c1f501de1cdc199876d00420032047c07b016207ca021c04908ce0a040218771001901fe017801f011e025c08d83450092118410e835d06b60cb400680e7021e01fc3c8411b803e0124077810f02361d2a04bc02f003e0d0c3d5869f04020df41ff8097095a03442f982c50c0e15fa047c02f003e07bc04741f381de1d6403d41ef80920604230821d085e00320c0c0e701620432019c4b1066e00cc2f9408f805e023c0a8c2e902a205de26f84d282a30714143408f803e0d0c3d582b501e619d4351869f07fe0df433182b7011d050e0a18680822b0b94085c1bb0ea60abc01286e28067123438e8032805f00a401786a08207031c1f98396805f00bc34c40878dee1c6c084402f86fa1934085802f010e02cc05f80c3018e12ac2f985ff091a1bdc351810304720e3c1ff80d10ac5040e077878c810f12ac081810b005e03cc2ff86f70e3619d404380c1021218da081c10b005e040c06080c5016a003408a8145895a04ae2ff86370dee07e208ac2ed0c221a8a081c0ef0216) (q (ReplayFast.packedGroup 6 0x14010869c808301b400a8092804300fc25685fd0b9e17d437a85ff09fe1c6c37b85f3091a05c43ef870b0b8a1ea41788020807f000430f401f814a187a002c005003e0f8c166864d0e9a0714020402189460a5414b8719002e0944270851b0b0e0c8c1a68349082a201c231401f800a0b3c00084ad0bfe17f42e786f70be6181c2b3801f05e20a4401081710c3d0086071805e803f000425685fd0b9e038c00285f50dea17fc27f861f0d3a05c43ef87a9014a17a42ae87c3082e0054037839101ca0d3428f8505007d00161688637059a12b42f986070ace001434382f10206036c3514005856a00141be83e300020b3425685ff09fe187c34e80a50f461a6c26284b509bd00161be8001095a17f42e780e30bea1bd42ff84ff0c3e1a742ae87a90bde06bc0d4819480031a8434c80050002008400f83c90e72119421f804900b6029c0a1401f810a0014000807f003e020c02180af0c6e0df417880c28087031c06485d702d6010c34783ff0ef20d62021c0c7072e0f8c064816b0bae0d641fc80e90085021600f8005004201fc04186730d0a0bc40428633018705ac37e4085800a01fc3144083859a1f2c314814880ff008400283830002007c1da868705e201fc041816b010a020c08f800507061b0c059c11f0291020e31b8005010602be060818c81070014000838300420ed400f868705e2020c03f408585e20cac187408381fe1a1203fc24d0cfa106431f816b0d861bf202ec6950d1e15ac345405b864a1f72024c43f01b1008602480c3000a0e0c079802106f9012602480050c521e12024c0c3000a0ed4082402185e20a4c25685350be617fc2b386f70e360a440ec8733079e020c010400580521a7434c80c3000a0df400086e505ce0172002c675000a030c00080f305e20124174814500fe191a024c04906fa0b3417880ae80930a4c16682f10092016c04280df01fe02cc338405b859a031402d8670818b0a4c29a80ad01890016002867480bf0c4402f8416800b030c178800101d601fc32380050da2021406e80df021a02ce1ff82f10316159c246860701aa0a4440384cf0866113436c400581d6030c178807f0c8e001400080f3016604360a8867081c710043e8405f8486017a059c2cf073a016c1f180b30ab601040d383ce80b70b3c14982f10092016c2bc82ef0315016e14982cf00920bc42b3860703b20a44071857b0b020eec2e780ad00b5038e18682ef04de09842f580e280b7075409f805b021a078c2b4855e8093026c024410d80b6038c0f085ea81d7030c08680c3095617cc17880050255031617884ab0be6181c2b3829103b217f42e785f50dea17fc37b812d027e038c02d851f03c2144400dc173062201d420b40058d3a1a640028001003603142368684818b006c000876f01860bc425585f30c0e17f42e785ff0dee006c114800500020804075863302d60fac3988311018a105a075c01b02a2000200dc0c305e20014000801b07a603ac3a386710d0a0ffc20c864703b61cec39840eb85e212ac2ff86f701fe19f4335841903b618fa05fc0bf09ee1bac155401b81860bc40028001077a006c33886c10d0a1064323816b07d6076c2c085cf0f6a117c36d405d85e21b9416686fd02d618da01dc6e3055d006e25585f50dea17fc37b85f30ace0e74178800101e600ec075815f0e9e0b3437e805d0035057e0e482bb09460ac4048838b07d618da075c65f03b618ca057c6fd00bb1034289401b85e212ac2f986070ace17f42e785f50dea04fc057805d0572128c14c829b07120e2c00d805a815f17f42e785ff0dee05cc2b4831104de199a02ec0af071601740c040af8106038c02ec51f0a22092c265403b800200ec0eb8674800b1a74002869880b713b4128851f01c6017402d815c800b0014061829d00020bc4057807f02a2191a057c0af021a030a03fc16b00fd02be1be839d0186001400080f3095617cc2b3829103b217fc37b82f104520a4c10081c5015e0664075853505de02b404d80e3036614fc28f40eb8bfa173c2fa86f5059a0a7c02083e3025a04fc1c880e3003a03ac28d40af8be6159c14881d905e217f42e785ff0e361bdc303829304020f3c15282cd015a026c02083e3027e038c28d851f0c12078428881730622017c20b40418852131422d84de800b030c14980f3000a1aac364866905e20b3c25585350be617fc2b386f70e3607640ed83cf010606ac0d880ae800b030c00086630d320bc400283d3008212ac3a383ff010a037c06e818b0ace123430380d50522201c267845502bd062e167855b0af21be41e7830d015a06ac137826109d503561ff82f10ace123430380d50522201c267815f88661b62020c2f1038d00161ce82cf05e20804079804102be1b6c36e82710af215ec29985670c0e1bb40ec86f9079e02b404d81ab000a13b42a3851f01c601740f4415f859e0bc4255815f0bfe07c40f24041873a0b3c17880f308b601040f284ab0db21edc18e818b001a069c04083cf0ab61bc42b3857d03b20a44177830d01c609bc12185ea83cb0bc42f985ff0ace1bdc38d8291061a0f3c0ea821880830b3c02083cf03bf069c23c404188b60e7416782f101e6156c37881ef0ace15f402081d905220bbc18681e504de13c4214851d03bd07c637b844d0dba1b5a0afc2cf05e20a4c25586fd0a6a) (ReplayFast.packedGroup 6 0xbea03ac2f903d9016e37b805a80bf00742c7405b8e36170c2e287b109c5014613a85bf04220774027c035007201e2024c45b084d00de3cf812480630ee4077810700f500be1bd874080570cdc23d828b092210d41b784210e7d000e00186a0803705b4286400380060c0c1c180c28027162c1f6400380060c0c00081a70026187c1be864d02e212b43b785ff05620ab433186f70a6e024416682e7062618dc11581268027069c30f837d02e212b42ff82ad0ea61bdc166812880070c0c1c18002801f028c03f40038d4200a40618003007e020c16682e70c6e0fac04f82e502e2004c00782ed0d4e175c25685ff09fe00c2007c3eb013e05c4007401382e219c400986fc801f076c01585810b9e05c400d800e800700a4001402b8afa160429385cf021203f2007c417036e15e42bd857d0c0e1bd4293800e803710041ac400f81fa00bc1c84003803600fc061800f00560df41f5800304d600dc31b4003895a17fc27f822902e21d4400182af012205bc2ec80b70f261932001c1710ea212b42fa86f50bfe13fc11482f305ea0bc41db858b0a3a1c342ec8003006f0f7c326402b801e00fc00d837d02e20bcc17a82f1095a17cc2ff85f50bfa17ec2ea84ff0a9e1bd42e785e9036e104c20b83ff098e00dc2b4826f00de03f407d80a301ca146c28f858500560c242a285910446109419c83230712128c0ce8211086a07aa01bc171095a17f42e78413098e0ffc20b85f50dea17a42ff84ff0be617542fd82f305ea0bc41db850d0a3a150c072814701f6028c184804904d614041a6841d06960e241118425006d01260b884ad0bfa173c17a82f30a1a17d437a85ff09fe17a420983ff05e20edc28e80e5028e0c24051809f01f6142c28384f50b5a150c26384170aa617cc2ea85fb0f3a013c1118425046211c41ba8039069a0d2c1c48037886a128c0f5819c801f0df4061801b00b60f8c26284df09120fac01f817105e60bd404184ad0bfe13fc024805f001e01b407e80910cc60acc0e0864c801f020c01f817100360bd4179805b07d6030c1f184c509be122425685fd0b9e012402f85f50dea17fc27f85f30c0e123439582f10ea20b6c2b7858b0a3a014407b80fd006e0f4400783ff02760392028c08307d60b6c2b885090ade14742c4857307c6131426f8001014602540288075082a01dc1fc83ff006e032203ac40b00de0db426480fb01ca107c403847f0675017e288805f0ae20b6c3a84049895a17fc2a7803f01b200fc0b8801b05ea0bcc25683b70a3a162c2fa86f50bfe13fc1788049000703dc07e87750005012601f81710106016c1f5801b05ea0bcc25685fd0b9e14442b882db0ea209d4061800101220acc0248415018a0fe41ff81cd019219ba024c385095a14342ff854f0be6181c1f2840b00921324106873f061211bc0cd85ae80b700fc00d808306fa004e17a82f102e212b42ff85f50bfa13fc37a85cf0bd2104c20b83ff0026027c07b80fd01ca01bc290401382e212b42fe85cf08260ffc20b85f50dea17a42ff84ff05ea0bc4009806f00ea03ec3a880e505b615b428d401382e212b42fe85cf08260ffc20b85f50dea17a42ff84ff05e60bd417883b70a2214742b880e505b603ec3a8804902e21df4009404989ea16b402f803906e900be1a6804901a5006e1be802f007e05c404186fd095a17cc2ff85fd0c0e1bdc2e78311015e016c00d82d304e2191202dc1b707d6016c322401b82e212b42fe85cf036e17cc30385ff0dee016c00d40af807e05c425685ff0dee0c4437e802f018602bc169826b08be18ba057c489007e12b42ff86f70be6181c27f8001005e054c061808300360f8c0638574803705c425685fd0b9e06dc2f986070bea1bd42ff84ff0dee02bc07184170036027c3ae80fd069a034a017c02f02ed02be25685fd0b9e05c407185ff0dee006c18885f30c0e1bf42658247015d00be061845f005d031e0b883110402122426684cb0802091c02f814b0e1a03f2017c64d007e05c401785c70ba6181c37b831104d6031c0618001099a0fe41ff80c8818f00fc0b8802f0ba6172c39584ab0b8e181c27f80c681b309cc01a8210805f00bc06ac57d0e56121a069c3750b5616a401584810a15031e000834700720f6407d80d1099a0fe41ff83ab0da100be01f8171023e020c385831104d60994139802f018e100405740c9896a0f6433386b909160e9a063c489082a0dd42d5856d05b500be041803f0186031c1f1802e818b00e425685ff0bfa13fc2cc87a3070e0d52017c001068e0f6401c8171062200bc26284cd018a124c2d840c782e20c44139826504d61c2c08f80e3015d03161ff8171062209cc135825f005e0314368866b095a1e3c24580f0805f05c4309860d09fe1cac07e84ab012200ba062c3f902e2132c2398499088e0d0c1d480d101f616cc2fe84ab0f1e1b62009c2f505e205c425585ff0dee11242fe85cf0bea1bd427f8413082e17a42fb83ff06e20edc28e80e501f603dc009850080b70c4413b805a8187020c33a40af8a2215c416d40a7897e0042042c249099100c606980f6800700c40014083800a1a62024c4cb00921332001c5e500060394191878680ff00c407e405f8aaa09e202dc31103221004369404988020922002c0290009010e37685de80430054052803500721f4a002c37d0d42))) (q (q (ReplayFast.packedGroup 6 0xbc417a82f30bae1a6c2928675003a0b9425686630be617d4135811b091a1bd40b38157007a1e1c18f84a5085a1a8c0d3802e808f06ec1be402b800a1a94008811f00420c0c32684d708be012422d878105d613e2013c0110c3e001401086a5079a047c18184d706f2116424b849d0b3a10a4129823505d6117c154828d02fe011a008c0050d4a0084008863709ae0fc435f8662802318dc013826b0042135c1be840907e2131417386fb04d619d40d68010804f0df40028021081212b4015805f004d00ae1be84ad0bfe1bdc2f98607000a0084204802b00bf0bb42eb86a509ae193422d83770f8e0f2a022c2cd0061009e2f985ff0c0e1bdc013402b808a04e4187402789960c34187824700e204e413c853b02e90086181800100061892008c37d002212da00ec61f0e961a7a00dc0cb0269004e013800c80230bcc17a86f70a9e021c35d8312801f15ac31340058056001400780a506fa01e4009400f802219d2002c01100560e0c18182ed05ea0bcc2eb867506fa0294002801b095a02dc0578409060a0c1c2f985ff0bea17ec068860709fe1bd429e87df003a1a8c00783330c99003e1be82f505e6004433a801b060e00ac25685ff09fe1f7c2fa86f50e361bdc052875f0042003c1ea87f2803b11ec384849100de0f6a00dc01d00550046008801b00a3139c31b40118022193200dc37d005612b42ff86f70022058c326876f0cc617743d34013805612b42ff86f700fe17cc30385f50dea13fc00184090185004601580f3070609d4009837d095a000c2ff86f70bae0c440aa801b07e2004200dc02b04ea12b42ff86f70622058c2a785f30ace18d405180b101ea0c2400d4013805609d4079838300061024009837d095a10142f985ff0bea05540b1815b02da181c37b86f5061a00441f885d90ec60244047401380061024015827501e60e0c17682f505e60144218837d095617cc2ff85fb091a13fc2a7853d00d600e401a81190a1616a405484c70592004c31b83f1002206240bd806703f6017a035c2b504ce01d42a18076802709d401584ad0bfe153c2fa86f509fe0bcc17a82b5013e1f2404a8161002602242e8405186fa014435140138ebe0e3400983b680a300ac001840900a100ae06a802a80bf1a8c23e869a8057122401580030c3e02fc02f837d095601ac2f98567052207542bb80d10c0e049426684cb07f211cc06286a280d71224015806b013218dc03980bd0c3e186c33a40c59002063a05fc06b0c9902f6174866280e708a4138830d059a1f6430f80bf0c9901ae04c800308121224015827500be043c1be84ab0be617fc2fe860701621bdc2a78599062204e4039806b0422069c35185b5085a1d9c34d40b38f0a18ca02fc05f0d0d02c6303871680bf1224015837d095617cc303861f00be049435184cb08e607d42cf818e80bf0df42c1861f000612240158303016602f416687850e9a06141f8805f00b204d409880b10bb502f628a864c8167026430f8489005602cc1868675059a06d408585d88167122413a8603036a18ba04cc0d50c3e026424480b300560c341be8271095617cc3038663024a1a8c22687808133122430f80b300560df404c86fa8167047c16685d90216018204cc2750c9901ee1bd831880d313642e44061860602ca018c4d70a4900ae178868700620df4030861f0c6e12ac2fd853d0be6181c2ea8003030a0fc417a82f300d20c1417687c70e961a8c34f847b092200ac1b487090d360fe41e6841a80d3187c31b81b50cea187c10082ed00d10186018837d0006102430f84ab0c6e19342ff83f1036a061437b854f0cea1c0433182ed00bf0ba41818059026204d404680b1017a0b2c08e800d00c2067c0d181a480630bc4343837d00be00c2034c7c70e961a8c03d869e80bf0b4402f827702ce1d4202fc2d1076e02ac25585ff0bea1c6c37a82a300be01a2018c11f06fa0bd417982ed0006102404c861f0cea1dbc01887c70cc6176434f86a304e212b43a885f30bf6059c2ea853d0a1616a423d802b01530dcc248409986fa193430f867504ea12ac2ff86f70132059c10483130cc60b340854099895617ec29e85ff0dee0bb430f874b0d3e09d417a82f305e20edc04c8091007a0abc16683128133031408a8662807b147428184ab0bfe153c2f9848d01520264090817d09d21d543f682f9069200f2062c7c307d2092439f8471091d017e2f6805f0545030e26687290ec501e60b18122803b029425685f50dea17fc38d86f70a6a138c2518079003a0e32057c0a5095a17fc27f871b0dee03dc07c8307015d02de05284ad0bfe13fc38d86f702c60b443ef80af8a6a138c00a8078814712b42ff86f700fe13fc00184090146056c36540a3895a17d437a85f30c0e1d8a04ac163013e03da03dc4ad0bf614f42fa86f50bfe1c6c2f985d508f60dec17a82f305e2000c2048095015a026c055807b04ee0edc2c784e90846143a03dc07b0ea101e614a8078812b0dec15182a709420a5414b843703ce15041c6407f82da09dc188407b80e61242028c47b04ea12ac2fd853d092217d437a85ff0a9e13fc37b85f30c0e00dc384820705ea013c02882f9034e01ec1668307069e0aca03dc5c30e4a1c3c1ed401b82b6006a03cc58f012601dc3a1402f85da0cdc1bd802f0746131c06882cb03aa16f421d407782b6) (ReplayFast.packedGroup 6 0x6fc0e481a70012109c034831f00261ddc1b18327098a00542ba8155055e13dc04880110ca61b1c36486690c4a008435b40118022006432e86710db618b413687ac803312a42ff85f509fe1bd43ae862f0eea1852008c6c1085618ea005c37d001619d400e8019059a00f43dd842d08520c7c1938363098a0054008869b0cc61a94254836b0bfe17f42fd854f0b3214f4015802d86d611ec016822d092100ae038864d008a09b40ea80728023129c11f823d04be0a0c12a8011095617f42fd85990a7a1a6c352836b00e50066216831f0012006429a802589461cbc34e4019885a0d8c3dd801d0012024400c8005004e0b8c4028133026a02343ad4019812210b41988363064e1eec00e8009094e006423c807900ce009c1718805026604d42018179002a02340c38317030612ac02080650ed20ea402585f300ba085c2b381d50055006600e800900320b8c013401981220094214842d06c60c9c18f87bb003a002425384c5007a005400884ab0be617fc2fe871b0b320a8400c8135004d00663038567062a00640c180278d3a02ac31b40198032024425380650a2e009c099840302f2047404682410082020416283ab09f60d0401581d5033201ac12884730b1a057421e833d022e1a6a015c2bd09ca187a013c63d0b8a1852012c429085a0cc41b183270f76007400484a700920b84262823f047a0a0c13e8289062e121412a8011009a15d4035814d0682001407681110a69007634c80090016003c214869d00060b3403087d90a5602cc24a864e801f007434e400b80120ab434e82df059a000c34c4009865e10b41be832f001e0fcc1cd802b001600241f9832f07361a6425885ff0e3602440d38675054e1f643c280b9029d00260048674804309b4119400f804a0082005c32f084e0cbc216832f00aa072c0dc82130392002c1f9800e80170fcc197839b06fa19d404881a700161a643a6802e80170244005811f019a12bc04585ff058e1c6c00282a480370bb401b400f865e0e6c05a800c8013002c1978427003600cc004400b865e10b431b82e3065e0fcc1cd80b90182009c213801b068e00a40078091081e131400a8063073a0df40d384a90f4217fc38d84ff054a0a5c30f864d029e00e4119816f0cc6098c00540318e9217fa013c637065e0fcc1cd842d0372166a007c32f07e60e6c2168427004a003c22d81b90b2e1912007c00f01e61a940288030801f0cbc21383f307360e0c14e800f00be18ac060864480130cbc14e84270706003c02f801b023e002402d86a480130fcc0048027081d016e30f837d07e612ac20785f30bfa0ed430385cf00b61a7a019c11f053a03cc00480330c99002619783f3002a0e6c004842d098a009417081d2806702743c485b30bfa121a018c32f07060a742168089073613cc012800903a500861f9839a80371a6c19783f307360244037845906fa0e0c04982cd0061003e19784270066115c26a845d0e0a18ac1f98623081e0084007801a80670cbc0198001085a187c3f581a7065e0b3417084c3081e0e6c080802503a6067c163800509de0df2019c61f065e109c0088033078e130c36f403387e6131426a801509b2004434e840f07620f1c313862b0c5a0ffc01940938112131400a84ab0be6181c34e83b10d4a0c2c34f408f813e13f2043c087055d001e32482af000e008a044c3f30d39020e01f84c4802f059400b400189b20002032c40907b1018e20483d680831024203403f87de1a82013c3c30d41006e1e086a0802b136c350400189ae0df434c80010f0a00fc00080410c6d000604183f50d42000401f84a7002a198c17484c509be006c24a871e8037016417483f50c9e08ec38381a100c601940c9801b0b2e04d200ac171095a17fc37b82cf01c21c2c3a88245004e05c4167875104de12b42ff84ff0e361bdc00a80a10386024a005c0fd01f204dc2e84009801600240664087800e033a042c5ff0e3617d43328042808b09b4022407f8d1218d42f0869480f31d14351407785fe1a8a03ac2270d45001e218800680e716943514071889a1a8a037c44b0d4501b621881fe80d71114351406788620d0a02fc4470d450046218846a8007000c008405b86d610441ff841502d205640424055838a10b2028c3f509b21b12024c2e1007900561518295054e05c407b80fd061e1d4409e806d002a1daa00bc09f095a17cc2ff85f50bfa181c27f86f50b9e03f407b875d0a9a011c1a6806f01ae005c19185870a1608bc17b8480808f0fac296401b80aa006a020c163013a12ac03c85350ea217fc17a82f3052a1c6c27f82a7008203f2018c329006210b2022c1ad041500f626c852a8063069c017c4ab0dde0a9a015c0bb012d00861d98394800b0a4c343400380420df425685ff0e360014001802b0d4a19d40ef84e28057000c028802106fa12b42ff84ff0dee058c04a830f01a20bb416285d6804f0edc03b8592800700841be84ad0bfe1bdc0018005070600bc01580310c6e009c352403180420df425685ff0dee058c187867500b61932017c0f3005e193431b866307e21c9c221402f82c60c4c3c1864c80570b9401886a4804f0fc426b86be8043000c022801d800a1a92008c0050d4a00441be802109ae12b42f985ff0c0e1bdc265830d08e6097c1bb849a80230df4008802b004e008426b804705da)) (q (ReplayFast.packedGroup 5 0xa000c0050d3200140068001001219d400382cd0007000c34e400780160734004869d000613dc2ec40018012003c000869d00060b342698784800b004c00880090016069c00a8021000e001400b85170c2a029431e401786fa12ac2fa869d0c6e0fac0214005834e20140538155002e0064068875b000a0a9437685f5090d00661be86210c3d005e00f869c800f00840098015002e00441008009000e002c0d38019000a0df425585f30bfe175438d82a50122009c1fb8183003a04d402b811300b21a741f081d30036026c05687db032e0d1c2d7807b0f9d00761fb8183025d00660108013002a005c00882010016002400e80d101de006436486d106f60ffc1d085b70b721bd4306807d0c8e201400087090db500660108013002a005c0088201095617cc24686070d3e0ffc0058009099a1c2417682c30032093c18d869d00021fa2010c0070ce9007616382c505fa006200bc0070cea01d4009801d0022002400581a706fa1a7400a8303095a17fc2fa85fb0e361bd429e869b002e0a940428043054e153414a8297004a00041f583210d4a163c379856f08ee0b6413684b8802f0294013861f07ee01dc0298016803b001c33a807500260044004800700160df434e801b802a001410081a7095a17cc2ff85fb0e3614f41528091014a026c05680270c3e0fdc4028183002e000402b812f00b21a940e981130cc6065c1f0826d0de611dc25c869a80270df400380128033067c0364011800e00441be80138cea0b8c260800b034e002434e8027010a12a2008c0070c9a0df4004869d0cea12b400a800b039606e400680090bf614f400980a50022109c1b28363002f024401387570c3d00460e281a700e2118422d80110cc61a1c34d86a5005a1372009c5f50dea002c00984a3000a0e3418f842700e2116c10986a500360b0a009c031001500460388213058e0b0c07382ed006e18aa003c00b03920b7c008801300320df400e80230eee185c003865b095217f42e7801506d6011c27b862e802b005404140078016072416f80230eee185c14e84d900be11d44028007007e18bc00b864a803b0df400c801300220b7c00581cd037e07440d38663001a1ddc30f8039004212a435285ff00be153c28c82df00160724004801d0c56187426c805f100a021a00ec00b037e07440d3820d03aa003416f83030f7e1a5403f84d9011e020a00cc01106fa002c0e4864d05be002c00c84590d3500660df81d1007607340d386a50c3e12c42f986070d3601bc01b87090282198c23d84b10bf614f42ff854f04da0a3c108848f0922077401a84710f3a013a009c0090d39004616f800b039a) (ReplayFast.packedGroup 1 0x29001600240028007000206fc0de8002800f00140058009039e0744001c6990fb2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1320707 : (runProg 6 (evenMask 217) (s1320707,get4 s1320707 0) p1320707).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  intro h28 h29 h44 h50 h52 h58 h59 h64 h92 h125 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u93 := (R u126 (R u125 (R u121 Z3138 121) 125) 126)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3907 u29 29) u93 93)
  have u67 := (R (R Z3908 u29 29) u93 93)
  have u33 := (R (R Z4051 u29 29) u93 93)
  have u97 := (R (R Z4052 u29 29) u93 93)
  have u39 := (R (R Z4054 u29 29) u93 93)
  have u103 := (R (R Z4055 u29 29) u93 93)
  have u114 := (R (R (R Z4059 u29 29) u50 50) u93 93)
  have u63 := (R (R (R Z4064 u29 29) u93 93) u127 127)
  have u102 := (R (R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u109 109) u117 117)
  have u38 := (R u102 Z1905 102)
  have u118 := (R u126 (R u114 (R u102 Z2796 102) 114) 126)
  have good : Claims4 f s1320707 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z970,(R u63 Z2392 63),Z3866⟩,⟨Z387,Z1215,(R u63 Z2821 63),Z4029⟩,⟨Z576,(R (R Z1603 u93 93) u127 127),Z3351,Z576⟩,⟨Z795,(R u57 Z2076 57),Z3618,Z795⟩⟩,⟨⟨(R u65 Z63 65),(R Z1022 u92 92),(R u57 Z2499 57),Z3945⟩,⟨Z454,(R (R Z1310 u28 28) u58 58),(R u57 Z2927 57),(R (R Z4058 u29 29) u93 93)⟩,⟨Z665,Z1727,Z3430,Z665⟩,⟨(R u65 Z843 65),(R (R Z2193 u44 44) u59 59),Z3663,(R u65 Z843 65)⟩⟩,⟨⟨Z181,Z1129,(R Z2643 u113 113),Z3973⟩,⟨Z479,(R (R Z1388 u89 89) u92 92),(R u126 (R u125 Z3188 125) 126),Z4111⟩,⟨(R u7 Z725 7),(R (R (R Z1813 u67 67) u97 97) u103 103),Z3500,(R u7 Z725 7)⟩,⟨Z901,Z2261,Z3742,Z901⟩⟩,⟨⟨(R u71 Z320 71),Z1184,(R u114 Z2689 114),Z4000⟩,⟨(R Z514 u3 3),(R u126 Z1541 126),Z3317,(R Z514 u3 3)⟩,⟨Z769,(R u102 (R u101 Z1932 101) 102),Z3568,Z769⟩,⟨Z928,(R Z2299 u61 61),Z3828,Z928⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z991 u28 28),Z2435,Z3881⟩,⟨(R u1 Z402 1),Z1222,Z2859,Z4035⟩,⟨Z594,Z1614,Z3376,Z594⟩,⟨Z799,(R (R Z2138 u44 44) u58 58),Z3633,Z799⟩⟩,⟨⟨Z141,Z1076,(R (R (R u114 (R Z2589 u113 113) 114) u118 118) u122 122),Z3953⟩,⟨Z458,Z1331,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4067⟩,⟨Z689,(R u114 Z1752 114),Z3436,Z689⟩,⟨Z866,(R Z2218 u105 105),Z3689,Z866⟩⟩,⟨⟨Z187,(R u7 Z1146 7),(R u114 Z2675 114),Z3981⟩,⟨Z483,(R (R Z1392 u92 92) u123 123),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z4137⟩,⟨(R u71 Z745 71),Z1822,Z3509,(R u71 Z745 71)⟩,⟨(R u114 Z905 114),Z2265,Z3759,(R u114 Z905 114)⟩⟩,⟨⟨Z334,Z1191,Z2693,Z4008⟩,⟨Z523,(R u126 Z1546 126),Z3321,Z523⟩,⟨Z773,Z2011,Z3575,Z773⟩,⟨(R Z940 u3 3),Z2336,Z3832,(R Z940 u3 3)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z996 u28 28) u52 52),(R (R Z2456 u44 44) u64 64),Z3885⟩,⟨Z440,Z1233,(R (R Z2884 u52 52) u64 64),Z4043⟩,⟨(R Z598 u92 92),(R (R Z1631 u28 28) u64 64),Z3386,(R Z598 u92 92)⟩,⟨Z808,(R (R Z2143 u44 44) u58 58),Z3647,Z808⟩⟩,⟨⟨Z155,Z1099,Z2594,Z3961⟩,⟨Z467,(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4074⟩,⟨Z702,(R u114 (R u102 Z1757 102) 114),Z3446,Z702⟩,⟨Z881,Z2251,Z3710,Z881⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R u71 Z1163 71),Z2681,Z3987⟩,⟨Z493,Z1512,(R u126 Z3301 126),Z4144⟩,⟨(R u71 Z751 71),(R (R Z1842 u44 44) u52 52),Z3530,(R u71 Z751 71)⟩,⟨(R u114 Z910 114),Z2269,Z3763,(R u114 Z910 114)⟩⟩,⟨⟨(R u7 Z342 7),Z1197,Z2757,Z4014⟩,⟨Z535,(R u63 Z1560 63),Z3325,Z535⟩,⟨Z777,Z2031,Z3602,Z777⟩,⟨Z945,(R u126 Z2371 126),Z3854,Z945⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1018 u92 92),Z2467,Z3941⟩,⟨Z447,(R u57 Z1250 57),(R Z2908 u118 118),(R (R Z4050 u29 29) u93 93)⟩,⟨(R (R Z625 u5 5) u29 29),(R Z1653 u92 92),Z3412,(R (R Z625 u5 5) u29 29)⟩,⟨(R u1 Z814 1),(R (R Z2167 u105 105) u122 122),Z3656,(R u1 Z814 1)⟩⟩,⟨⟨Z161,(R Z1124 u118 118),(R (R Z2618 u52 52) u59 59),Z3965⟩,⟨Z473,(R (R Z1363 u28 28) u59 59),(R (R (R Z3101 u92 92) u122 122) u123 123),Z4106⟩,⟨(R u7 Z713 7),(R (R (R Z1787 u3 3) u33 33) u39 39),Z3469,(R u7 Z713 7)⟩,⟨(R u114 Z894 114),Z2256,Z3719,(R u114 Z894 114)⟩⟩,⟨⟨(R u102 Z293 102),(R u71 Z1172 71),(R u114 Z2685 114),Z3994⟩,⟨Z500,(R (R Z1524 u29 29) u62 62),(R u126 Z3305 126),Z4159⟩,⟨Z762,Z1866,Z3550,Z762⟩,⟨Z921,Z2275,Z3789,Z921⟩⟩,⟨⟨(R u71 Z363 71),Z1205,Z2810,Z4022⟩,⟨(R (R Z570 u28 28) u44 44),(R u63 Z1572 63),Z3333,(R (R Z570 u28 28) u44 44)⟩,⟨Z787,Z2054,Z3614,Z787⟩,⟨Z958,Z2382,Z3861,Z958⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z971,(R u63 Z2394 63),Z3868⟩,⟨(R u1 Z389 1),Z1219,(R u63 Z2824 63),Z4030⟩,⟨Z579,Z1606,Z3353,Z579⟩,⟨Z796,Z2117,Z3619,Z796⟩⟩,⟨⟨(R u65 Z64 65),Z1030,(R u57 Z2503 57),Z3948⟩,⟨Z455,(R (R Z1311 u28 28) u58 58),(R u57 Z2928 57),(R (R Z4060 u29 29) u93 93)⟩,⟨Z673,(R (R (R Z1735 u33 33) u38 38) u50 50),Z3432,Z673⟩,⟨(R u65 Z849 65),(R (R Z2194 u44 44) u59 59),Z3665,(R u65 Z849 65)⟩⟩,⟨⟨Z182,(R u7 Z1135 7),(R (R Z2644 u113 113) u123 123),Z3975⟩,⟨Z480,(R (R (R Z1389 u89 89) u92 92) u123 123),(R u126 (R u125 Z3194 125) 126),Z4132⟩,⟨(R u71 Z739 71),(R (R (R Z1814 u67 67) u97 97) u103 103),Z3501,(R u71 Z739 71)⟩,⟨Z902,Z2262,Z3754,Z902⟩⟩,⟨⟨(R u71 Z321 71),Z1186,Z2690,(R (R Z4001 u29 29) u93 93)⟩,⟨(R Z515 u3 3),(R u126 Z1542 126),Z3318,(R Z515 u3 3)⟩,⟨Z770,(R u102 (R u101 Z1936 101) 102),Z3569,Z770⟩,⟨Z932,Z2329,Z3829,Z932⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z992 u28 28) u52 52),Z2437,Z3882⟩,⟨(R u65 Z415 65),Z1227,Z2869,Z4038⟩,⟨(R Z595 u92 92),(R Z1627 u28 28),Z3382,(R Z595 u92 92)⟩,⟨Z802,(R (R Z2140 u44 44) u58 58),Z3635,Z802⟩⟩,⟨⟨Z152,Z1088,(R (R u114 (R Z2591 u113 113) 114) u122 122),Z3956⟩,⟨Z459,(R (R Z1335 u89 89) u92 92),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4070⟩,⟨Z696,Z1753,Z3437,Z696⟩,⟨Z869,(R (R Z2219 u105 105) u123 123),Z3690,Z869⟩⟩,⟨⟨(R Z189 u67 67),(R u7 Z1148 7),(R u114 Z2676 114),Z3982⟩,⟨Z484,(R (R Z1393 u89 89) u123 123),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z4140⟩,⟨(R u71 Z746 71),Z1825,Z3510,(R u71 Z746 71)⟩,⟨(R u114 Z906 114),Z2266,Z3760,(R u114 Z906 114)⟩⟩,⟨⟨(R u7 Z339 7),Z1193,Z2698,Z4009⟩,⟨Z525,(R Z1547 u93 93),Z3322,Z525⟩,⟨Z774,Z2028,Z3579,Z774⟩,⟨(R Z942 u3 3),Z2342,Z3833,(R Z942 u3 3)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1000,(R (R Z2458 u44 44) u64 64),Z3886⟩,⟨Z443,(R u57 Z1239 57),Z2902,Z4045⟩,⟨Z599,(R (R Z1632 u28 28) u64 64),Z3388,Z599⟩,⟨Z809,Z2154,Z3651,Z809⟩⟩,⟨⟨Z157,Z1102,Z2613,Z3962⟩,⟨Z469,(R (R Z1339 u89 89) u122 122),Z3095,Z4075⟩,⟨Z703,(R u114 Z1758 114),Z3454,Z703⟩,⟨(R Z887 u50 50),Z2252,Z3713,(R Z887 u50 50)⟩⟩,⟨⟨(R u102 Z288 102),(R u71 Z1165 71),Z2682,Z3990⟩,⟨Z496,Z1514,(R u126 Z3302 126),Z4149⟩,⟨Z754,(R (R Z1843 u44 44) u52 52),Z3534,Z754⟩,⟨Z911,Z2270,Z3764,Z911⟩⟩,⟨⟨(R u7 Z343 7),Z1199,Z2806,Z4017⟩,⟨Z546,(R u63 Z1562 63),Z3327,Z546⟩,⟨Z778,(R (R Z2033 u38 38) u39 39),Z3604,Z778⟩,⟨Z948,(R u126 (R u102 Z2372 102) 126),Z3858,Z948⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1019,Z2483,Z3942⟩,⟨Z450,(R u57 Z1251 57),(R Z2909 u118 118),(R (R Z4053 u29 29) u93 93)⟩,⟨Z626,(R Z1654 u92 92),Z3424,Z626⟩,⟨(R u1 Z825 1),(R (R Z2168 u105 105) u122 122),Z3658,(R u1 Z825 1)⟩⟩,⟨⟨(R Z162 u3 3),(R Z1126 u118 118),(R (R Z2619 u52 52) u59 59),Z3968⟩,⟨Z476,(R (R Z1364 u28 28) u59 59),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4107⟩,⟨(R u7 Z714 7),(R (R (R Z1788 u3 3) u33 33) u39 39),Z3472,(R u7 Z714 7)⟩,⟨Z895,Z2257,Z3722,Z895⟩⟩,⟨⟨(R u7 Z304 7),(R u71 Z1174 71),(R u114 Z2686 114),Z3995⟩,⟨Z503,(R (R Z1525 u29 29) u62 62),(R u126 Z3306 126),Z4162⟩,⟨Z764,Z1868,Z3563,Z764⟩,⟨Z922,(R u37 Z2278 37),Z3792,Z922⟩⟩,⟨⟨(R u71 Z365 71),Z1209,(R u63 Z2811 63),Z4025⟩,⟨(R (R Z571 u28 28) u44 44),(R Z1574 u29 29),Z3335,(R (R Z571 u28 28) u44 44)⟩,⟨Z788,(R u57 Z2067 57),Z3615,Z788⟩,⟨Z961,Z2383,Z3862,Z961⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z976,(R Z2404 u39 39),Z3875⟩,⟨(R u1 Z398 1),Z1220,(R (R (R Z2856 u103 103) u117 117) u127 127),Z4031⟩,⟨Z581,Z1608,Z3355,Z581⟩,⟨Z797,Z2124,Z3620,Z797⟩⟩,⟨⟨(R u65 Z69 65),Z1050,(R u57 Z2506 57),Z3951⟩,⟨Z456,(R (R Z1312 u28 28) u58 58),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R (R Z4061 u29 29) u93 93)⟩,⟨Z675,(R u102 Z1749 102),Z3433,Z675⟩,⟨(R (R Z859 u89 89) u113 113),(R (R Z2195 u44 44) u59 59),Z3666,(R (R Z859 u89 89) u113 113)⟩⟩,⟨⟨Z184,(R u7 Z1137 7),(R (R Z2646 u113 113) u123 123),Z3976⟩,⟨Z481,(R (R (R Z1390 u89 89) u92 92) u123 123),(R u126 (R (R Z3210 u118 118) u122 122) 126),Z4133⟩,⟨(R u71 Z740 71),(R (R (R Z1817 u67 67) u97 97) u103 103),Z3503,(R u71 Z740 71)⟩,⟨(R u114 Z903 114),Z2263,Z3756,(R u114 Z903 114)⟩⟩,⟨⟨(R u71 Z330 71),Z1187,Z2691,Z4002⟩,⟨(R Z519 u3 3),(R u126 Z1544 126),Z3319,(R Z519 u3 3)⟩,⟨Z771,(R u102 (R u101 Z1938 101) 102),Z3570,Z771⟩,⟨Z935,Z2330,Z3830,Z935⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R Z994 u28 28) u52 52),Z2439,Z3883⟩,⟨(R u65 Z424 65),Z1229,(R (R Z2880 u52 52) u64 64),Z4041⟩,⟨(R Z596 u92 92),(R (R Z1628 u28 28) u64 64),Z3384,(R Z596 u92 92)⟩,⟨Z803,(R (R Z2141 u44 44) u58 58),Z3644,Z803⟩⟩,⟨⟨Z153,Z1091,(R (R (R u114 (R Z2592 u113 113) 114) u118 118) u122 122),Z3957⟩,⟨Z460,(R (R (R Z1336 u89 89) u92 92) u122 122),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4071⟩,⟨Z699,(R u114 Z1754 114),Z3439,Z699⟩,⟨Z875,(R (R Z2220 u105 105) u123 123),Z3696,Z875⟩⟩,⟨⟨(R Z190 u67 67),(R u7 Z1149 7),(R u114 Z2677 114),(R (R Z3983 u29 29) u93 93)⟩,⟨Z487,Z1500,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z4142⟩,⟨(R u71 Z748 71),Z1831,Z3512,(R u71 Z748 71)⟩,⟨(R u114 Z908 114),Z2267,Z3761,(R u114 Z908 114)⟩⟩,⟨⟨(R u7 Z340 7),Z1195,(R u37 Z2710 37),Z4010⟩,⟨Z526,Z1553,Z3323,Z526⟩,⟨Z775,Z2029,Z3599,Z775⟩,⟨(R Z943 u3 3),(R (R Z2353 u38 38) u62 62),Z3835,(R Z943 u3 3)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1006,(R (R Z2460 u44 44) u64 64),Z3939⟩,⟨Z444,(R u57 Z1244 57),Z2903,Z4046⟩,⟨(R (R Z620 u5 5) u29 29),Z1642,Z3390,(R (R Z620 u5 5) u29 29)⟩,⟨Z810,(R (R Z2164 u105 105) u122 122),Z3652,Z810⟩⟩,⟨⟨Z158,Z1113,(R (R Z2615 u52 52) u59 59),Z3963⟩,⟨Z470,Z1341,(R (R Z3099 u122 122) u123 123),Z4076⟩,⟨Z704,Z1765,Z3456,Z704⟩,⟨Z891,Z2253,Z3716,Z891⟩⟩,⟨⟨Z290,(R u71 Z1167 71),Z2683,Z3991⟩,⟨Z497,Z1517,(R u126 Z3303 126),Z4150⟩,⟨Z758,(R (R Z1844 u44 44) u52 52),Z3545,Z758⟩,⟨Z917,Z2271,Z3784,Z917⟩⟩,⟨⟨(R u7 Z344 7),Z1200,Z2807,(R (R Z4018 u29 29) u93 93)⟩,⟨Z548,(R u63 Z1563 63),Z3328,Z548⟩,⟨Z780,(R (R Z2034 u38 38) u39 39),Z3611,Z780⟩,⟨Z952,(R u126 Z2374 126),Z3859,Z952⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1020 u92 92),Z2485,Z3943⟩,⟨Z452,Z1288,(R Z2911 u118 118),(R (R Z4056 u29 29) u93 93)⟩,⟨(R (R (R Z651 u69 69) u93 93) u109 109),(R Z1657 u92 92),Z3425,(R (R (R Z651 u69 69) u93 93) u109 109)⟩,⟨Z833,Z2170,Z3660,Z833⟩⟩,⟨⟨(R Z163 u3 3),(R Z1127 u118 118),(R (R Z2641 u113 113) u123 123),Z3971⟩,⟨Z477,(R (R Z1365 u28 28) u59 59),(R (R Z3104 u92 92) u122 122),Z4109⟩,⟨(R u7 Z722 7),(R (R (R Z1791 u3 3) u33 33) u39 39),Z3483,(R u7 Z722 7)⟩,⟨(R u114 Z897 114),Z2258,Z3724,(R u114 Z897 114)⟩⟩,⟨⟨(R u7 Z314 7),(R u71 Z1175 71),(R u114 Z2687 114),Z3996⟩,⟨Z509,Z1537,Z3308,Z509⟩,⟨Z765,Z1869,Z3564,Z765⟩,⟨Z924,(R u37 Z2285 37),Z3823,Z924⟩⟩,⟨⟨(R u71 Z368 71),Z1210,(R u63 Z2815 63),Z4026⟩,⟨(R (R Z572 u28 28) u44 44),Z1584,Z3337,(R (R Z572 u28 28) u44 44)⟩,⟨Z790,(R u57 Z2070 57),Z3616,Z790⟩,⟨(R Z964 u67 67),(R u63 Z2385 63),Z3863,(R Z964 u67 67)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z982,(R (R (R Z2432 u103 103) u109 109) u127 127),Z3880⟩,⟨(R u1 Z401 1),Z1221,(R (R (R Z2858 u103 103) u117 117) u127 127),(R (R Z4034 u29 29) u93 93)⟩,⟨(R Z593 u92 92),Z1609,Z3372,(R Z593 u92 92)⟩,⟨Z798,Z2135,Z3632,Z798⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R u114 (R Z2588 u113 113) 114) u118 118) u122 122),Z3952⟩,⟨Z457,(R (R Z1314 u28 28) u58 58),Z3052,(R (R Z4062 u29 29) u93 93)⟩,⟨Z678,(R u114 (R u102 Z1750 102) 114),Z3434,Z678⟩,⟨Z864,(R (R Z2217 u105 105) u123 123),Z3670,Z864⟩⟩,⟨⟨Z185,(R u7 Z1139 7),(R u114 Z2674 114),Z3977⟩,⟨Z482,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u63 Z3231 63),Z4136⟩,⟨(R u71 Z742 71),Z1818,Z3505,(R u71 Z742 71)⟩,⟨Z904,Z2264,Z3758,Z904⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1189,Z2692,Z4005⟩,⟨Z522,(R u126 Z1545 126),Z3320,Z522⟩,⟨Z772,(R u102 (R u101 Z1940 101) 102),Z3572,Z772⟩,⟨(R Z938 u3 3),Z2333,Z3831,(R Z938 u3 3)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z995 u28 28) u52 52),Z2444,Z3884⟩,⟨(R (R Z436 u89 89) u105 105),Z1232,(R (R Z2881 u52 52) u64 64),Z4042⟩,⟨(R Z597 u92 92),(R (R Z1629 u28 28) u64 64),Z3385,(R Z597 u92 92)⟩,⟨Z807,(R Z2142 u58 58),Z3645,Z807⟩⟩,⟨⟨Z154,Z1097,(R (R (R u114 Z2593 114) u118 118) u122 122),Z3960⟩,⟨Z462,(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4072⟩,⟨Z701,(R u114 (R u102 Z1755 102) 114),Z3443,Z701⟩,⟨Z878,(R (R Z2222 u105 105) u123 123),Z3708,Z878⟩⟩,⟨⟨(R (R Z269 u5 5) u38 38),(R u71 Z1161 71),Z2680,Z3984⟩,⟨Z488,Z1511,(R (R u63 (R Z3235 u61 61) 63) u64 64),Z4143⟩,⟨(R u71 Z749 71),(R (R Z1839 u44 44) u52 52),Z3515,(R u71 Z749 71)⟩,⟨(R u114 Z909 114),Z2268,Z3762,(R u114 Z909 114)⟩⟩,⟨⟨(R u7 Z341 7),Z1196,(R u37 Z2712 37),Z4013⟩,⟨Z529,Z1559,Z3324,Z529⟩,⟨Z776,Z2030,Z3601,Z776⟩,⟨Z944,(R u126 (R u102 Z2369 102) 126),Z3839,Z944⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1017 u92 92),(R (R Z2461 u44 44) u64 64),Z3940⟩,⟨Z446,(R u57 Z1245 57),(R Z2906 u118 118),Z4047⟩,⟨(R Z621 u5 5),Z1652,Z3394,(R Z621 u5 5)⟩,⟨Z811,(R (R Z2166 u105 105) u122 122),Z3654,Z811⟩⟩,⟨⟨Z159,Z1123,(R (R Z2616 u52 52) u59 59),(R (R Z3964 u29 29) u93 93)⟩,⟨Z472,Z1358,(R (R (R Z3100 u92 92) u122 122) u123 123),Z4105⟩,⟨(R u7 Z710 7),Z1773,Z3458,(R u7 Z710 7)⟩,⟨Z892,Z2255,Z3718,Z892⟩⟩,⟨⟨(R u102 Z291 102),(R u71 Z1169 71),(R u114 Z2684 114),Z3992⟩,⟨Z499,(R (R Z1522 u29 29) u62 62),(R u126 Z3304 126),Z4158⟩,⟨Z761,Z1848,Z3548,Z761⟩,⟨Z919,Z2274,Z3787,Z919⟩⟩,⟨⟨Z360,Z1202,(R u63 Z2808 63),Z4019⟩,⟨(R (R Z569 u28 28) u44 44),(R u63 Z1571 63),Z3331,(R (R Z569 u28 28) u44 44)⟩,⟨Z785,(R u102 Z2051 102),Z3613,Z785⟩,⟨Z954,(R u126 (R u102 Z2375 102) 126),Z3860,Z954⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z1021 u92 92),Z2487,(R (R Z3944 u29 29) u93 93)⟩,⟨Z453,Z1305,(R u57 Z2926 57),(R (R Z4057 u29 29) u93 93)⟩,⟨Z652,Z1712,Z3427,Z652⟩,⟨(R u65 Z840 65),(R (R Z2191 u44 44) u59 59),Z3661,(R u65 Z840 65)⟩⟩,⟨⟨(R Z164 u3 3),(R Z1128 u118 118),(R (R Z2642 u113 113) u123 123),Z3972⟩,⟨Z478,(R (R Z1366 u28 28) u59 59),(R u126 (R u125 Z3187 125) 126),Z4110⟩,⟨(R u7 Z723 7),Z1799,Z3493,(R u7 Z723 7)⟩,⟨(R u114 Z899 114),Z2259,Z3733,(R u114 Z899 114)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1182,(R u114 Z2688 114),Z3999⟩,⟨Z512,(R u126 Z1539 126),(R Z3315 u127 127),Z512⟩,⟨Z768,(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39),Z3566,Z768⟩,⟨Z926,(R u37 Z2294 37),Z3826,Z926⟩⟩,⟨⟨(R u71 Z369 71),Z1212,(R u63 Z2817 63),Z4027⟩,⟨Z574,Z1585,Z3339,Z574⟩,⟨Z791,(R u57 Z2074 57),Z3617,Z791⟩,⟨(R Z966 u67 67),(R u63 Z2388 63),Z3864,(R Z966 u67 67)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1320707 ok1320707)
