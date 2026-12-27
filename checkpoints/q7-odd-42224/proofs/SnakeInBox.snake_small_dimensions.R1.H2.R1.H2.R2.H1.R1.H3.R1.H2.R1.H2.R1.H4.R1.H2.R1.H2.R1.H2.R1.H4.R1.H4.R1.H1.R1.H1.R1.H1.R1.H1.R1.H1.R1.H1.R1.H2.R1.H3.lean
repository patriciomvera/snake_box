import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1805458 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 62125695688745) (lf 62129856946257) (lf 141839281831940)) (node (lf 46732801155093) (lf 106115557073053) (lf 3252619) (lf 46732801155093)) (node (lf 6936696433977169445004) (lf 876635) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 99517145063587) (lf 53332555816989) (lf 99517145063587) (lf 99517145063587))) (node (node (lf 7231862348606289805445) (lf 132503030833321) (lf 2105565) (lf 7231862348606289805445)) (node (lf 117110136316053) (lf 105565935485086) (lf 105565196386356) (lf 117110136316053)) (node (lf 12819095703) (lf 16174948553) (lf 12819095703) (lf 12819095703)) (node (lf 127005875314855) (lf 53332622934048) (lf 127005875314855) (lf 127005875314855))) (node (node (lf 1206980094371930116) (lf 32988905898004) (lf 3285391) (lf 1206980094371930116)) (node (lf 118209782161559) (lf 1153027620231053472) (lf 1884262) (lf 118209782161559)) (node (lf 88521223381137) (lf 46734747664404) (lf 88521223381137) (lf 88521223381137)) (node (lf 1044928033423917192) (lf 6577225764) (lf 1044928033423917192) (lf 1044928033423917192))) (node (node (lf 14027071633) (lf 104465886920854) (lf 3195205) (lf 14027071633)) (node (lf 119307817394325) (lf 15436677319) (lf 119307817394325) (lf 119307817394325)) (node (lf 93469629776035) (lf 122060287959190) (lf 93469629776035) (lf 93469629776035)) (node (lf 3288719399) (lf 7449976939) (lf 3288719399) (lf 3288719399)))) (node (node (node (lf 2483101701) (lf 35737416605713) (lf 62129789599792) (lf 2483101701)) (node (lf 83418980732527781374738436) (lf 12685058221) (lf 1245208) (lf 83418980732527781374738436)) (node (lf 8117414157133615890572) (lf 1941713) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 99517145063557) (lf 1843421) (lf 99517145063557) (lf 99517145063557))) (node (node (lf 22541666230281) (lf 132503030800529) (lf 140753327849660) (lf 22541666230281)) (node (lf 117110136283269) (lf 35738289143856) (lf 131953475846196) (lf 117110136283269)) (node (lf 35736342749213) (lf 123709085524113) (lf 35736342749213) (lf 35736342749213)) (node (lf 1035923583082487970) (lf 123709622460577) (lf 1035923583082487970) (lf 1035923583082487970))) (node (node (lf 11611119757) (lf 12617949332) (lf 3211529) (lf 11611119757)) (node (lf 963857191877664914) (lf 5704818693) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 106113677861009) (lf 990910679573102740) (lf 106113677861009) (lf 106113677861009)) (node (lf 96218878664867) (lf 60480052543526) (lf 96218878664867) (lf 96218878664867))) (node (node (lf 10134659219) (lf 1548349) (lf 3342663) (lf 10134659219)) (node (lf 972865490711134344) (lf 43985364631620) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 29140078338083) (lf 119311441764553) (lf 29140078338083) (lf 29140078338083)) (node (lf 7449600047) (lf 7584194667) (lf 7449600047) (lf 7449600047)))) (node (node (node (lf 4630814725) (lf 62125695639569) (lf 9445818464107209818288) (lf 4630814725)) (node (lf 99516339626131) (lf 4362592311) (lf 1277980) (lf 99516339626131)) (node (lf 6375858207) (lf 1810573) (lf 6375858207) (lf 6375858207)) (node (lf 1368103) (lf 1810589) (lf 1368103) (lf 1368103))) (node (node (lf 92918464454789) (lf 3557187619) (lf 141303419248833) (lf 92918464454789)) (node (lf 47830433718291) (lf 106115691421873) (lf 116561118134336) (lf 47830433718291)) (node (lf 53330676293661) (lf 6107603027) (lf 53330676293661) (lf 53330676293661)) (node (lf 22542538801160) (lf 843875) (lf 22542538801160) (lf 22542538801160))) (node (node (lf 1433759) (lf 34088551858214) (lf 3244303) (lf 1433759)) (node (lf 13745371906056) (lf 117111478853765) (lf 13745371906056) (lf 13745371906056)) (node (lf 7084274890716363292816) (lf 1761367) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 59926672416781) (lf 127558852591782) (lf 59926672416781) (lf 59926672416781))) (node (node (lf 1220629) (lf 4094074925) (lf 3211601) (lf 1220629)) (node (lf 87421711769747) (lf 128107668971721) (lf 87421711769747) (lf 87421711769747)) (node (lf 3020234789) (lf 123709622493385) (lf 3020234789) (lf 3020234789)) (node (lf 12819226795) (lf 16175177901) (lf 12819226795) (lf 12819226795)))) (node (node (node (lf 11074117765) (lf 132503030849705) (lf 811059) (lf 11074117765)) (node (lf 99516339658901) (lf 4228309039) (lf 98967589650476) (lf 99516339658901)) (node (lf 14966595743) (lf 62128917192721) (lf 14966595743) (lf 14966595743)) (node (lf 56628540153895) (lf 15034212510) (lf 56628540153895) (lf 56628540153895))) (node (node (lf 110511187435657) (lf 32988906012708) (lf 3195139) (lf 110511187435657)) (node (lf 47832447049751) (lf 141300197728433) (lf 1736788) (lf 47832447049751)) (node (lf 88521357631641) (lf 1744981) (lf 88521357631641) (lf 88521357631641)) (node (lf 128104447402149) (lf 6913024035) (lf 128104447402149) (lf 128104447402149))) (node (node (lf 3288604689) (lf 104465886920854) (lf 3211543) (lf 3288604689)) (node (lf 119307280507029) (lf 179227241021511) (lf 119307280507029) (lf 119307280507029)) (node (lf 1335331) (lf 51682885550102) (lf 1335331) (lf 1335331)) (node (lf 8707709976289488486540) (lf 128108608430249) (lf 8707709976289488486540) (lf 8707709976289488486540))) (node (node (lf 46731190509587) (lf 35738221977629) (lf 3162479) (lf 46731190509587)) (node (lf 33537319477269) (lf 8560226109437932765320) (lf 33537319477269) (lf 33537319477269)) (node (lf 3557138469) (lf 1008925627905638600) (lf 3557138469) (lf 3557138469)) (node (lf 16040583343) (lf 1648378493627318318) (lf 16040583343) (lf 16040583343))))) (node (node (node (node (lf 1204357) (lf 35737416605737) (lf 62129722499121) (lf 1204357)) (node (lf 29139004465157) (lf 12953559213) (lf 3187075) (lf 29139004465157)) (node (lf 8117414157133615939732) (lf 22146793562) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 99517413499043) (lf 51133398294557) (lf 99517413499043) (lf 99517413499043))) (node (node (lf 1122313) (lf 106114751766673) (lf 2105533) (lf 1122313)) (node (lf 99516339626117) (lf 105015575691422) (lf 109963242962996) (lf 99516339626117)) (node (lf 14966579351) (lf 14027399313) (lf 14966579351) (lf 14966579351)) (node (lf 100617059360931) (lf 53332622835744) (lf 100617059360931) (lf 100617059360931))) (node (node (lf 95118293082253) (lf 103915996881045) (lf 3326211) (lf 95118293082253)) (node (lf 100615985488019) (lf 1153027620096835744) (lf 1966192) (lf 100615985488019)) (node (lf 106113677893785) (lf 414377900465750036) (lf 106113677893785) (lf 106113677893785)) (node (lf 1044931881915957384) (lf 7248314404) (lf 1044931881915957384) (lf 1044931881915957384))) (node (node (lf 7674638256168252833928) (lf 104465886920854) (lf 3227973) (lf 7674638256168252833928)) (node (lf 720660063086346376) (lf 15436792007) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1351717) (lf 118761685827734) (lf 1351717) (lf 1351717)) (node (lf 4228259887) (lf 7449960547) (lf 4228259887) (lf 4228259887)))) (node (node (node (lf 4630585349) (lf 62126769446957) (lf 62129655382064) (lf 4630585349)) (node (lf 86321931657363) (lf 12685058205) (lf 94568469331996) (lf 86321931657363)) (node (lf 2214846487) (lf 1810629) (lf 2214846487) (lf 2214846487)) (node (lf 99517413499013) (lf 15101304989) (lf 99517413499013) (lf 99517413499013))) (node (node (lf 40134926016521) (lf 132504104607889) (lf 17248952545) (lf 40134926016521)) (node (lf 7822122132367603810436) (lf 35738289143840) (lf 1474612) (lf 7822122132367603810436)) (node (lf 35736342749209) (lf 132505178546321) (lf 35736342749209) (lf 35736342749209)) (node (lf 1384489) (lf 9445746397716005191888) (lf 1384489) (lf 1384489))) (node (node (lf 148437157003280) (lf 12148048020) (lf 3178765) (lf 148437157003280)) (node (lf 1253401) (lf 1459212463588810756) (lf 1253401) (lf 1253401)) (node (lf 123705863905425) (lf 120960776315028) (lf 123705863905425) (lf 123705863905425)) (node (lf 11678351531) (lf 56631426072614) (lf 11678351531) (lf 11678351531))) (node (node (lf 10403094675) (lf 4362575925) (lf 3195211) (lf 10403094675)) (node (lf 972865490711117960) (lf 40136872591368) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 3020202019) (lf 119311441764505) (lf 3020202019) (lf 3020202019)) (node (lf 11879702699) (lf 7315742765) (lf 11879702699) (lf 11879702699)))) (node (node (node (lf 9463472261) (lf 97318524526761) (lf 9445818464106941382832) (lf 9463472261)) (node (lf 117108525670547) (lf 4362592303) (lf 98967321215016) (lf 117108525670547)) (node (lf 10805829787) (lf 1941645) (lf 10805829787) (lf 10805829787)) (node (lf 30239321546787) (lf 1826911) (lf 30239321546787) (lf 30239321546787))) (node (node (lf 92919001325701) (lf 3557187603) (lf 141303352131776) (lf 92919001325701)) (node (lf 30238650343447) (lf 141300197744829) (lf 1572928) (lf 30238650343447)) (node (lf 35736342700049) (lf 5704933395) (lf 35736342700049) (lf 35736342700049)) (node (lf 26391030841352) (lf 876643) (lf 26391030841352) (lf 26391030841352))) (node (node (lf 11678236816) (lf 34088551858198) (lf 3293455) (lf 11678236816)) (node (lf 17593863929864) (lf 14295801989) (lf 17593863929864) (lf 17593863929864)) (node (lf 8264866511433774596240) (lf 51682885648454) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 3984766962290204639244) (lf 130857387475110) (lf 3984766962290204639244) (lf 3984766962290204639244))) (node (node (lf 15944596496403) (lf 4094074909) (lf 3244369) (lf 15944596496403)) (node (lf 10604470418) (lf 119311039013001) (lf 10604470418) (lf 10604470418)) (node (lf 29139809902597) (lf 123709622493337) (lf 29139809902597) (lf 29139809902597)) (node (lf 16040452267) (lf 1941677) (lf 16040452267) (lf 16040452267)))) (node (node (node (lf 11074183301) (lf 132504104607919) (lf 679987) (lf 11074183301)) (node (lf 117108525703317) (lf 4228309023) (lf 116559775957036) (lf 117108525703317)) (node (lf 10671579287) (lf 1513262256791027728) (lf 10671579287) (lf 10671579287)) (node (lf 10847144907794660253730) (lf 14967029918) (lf 10847144907794660253730) (lf 10847144907794660253730))) (node (node (lf 110512261177481) (lf 32988906012692) (lf 3219847) (lf 110512261177481)) (node (lf 10256632915856673923090) (lf 869299194305052832) (lf 131955757547606) (lf 10256632915856673923090)) (node (lf 106113677910173) (lf 51132995625029) (lf 106113677910173) (lf 106113677910173)) (node (lf 97318121824393) (lf 7315431461) (lf 97318121824393) (lf 97318121824393))) (node (node (lf 5436219409) (lf 12752183462) (lf 3211559) (lf 5436219409)) (node (lf 88520954929289) (lf 179227241136199) (lf 88520954929289) (lf 88520954929289)) (node (lf 2617548835) (lf 119311441649815) (lf 2617548835) (lf 2617548835)) (node (lf 8707709974640019669132) (lf 132506789159081) (lf 8707709974640019669132) (lf 8707709974640019669132))) (node (node (lf 15944596496389) (lf 33538661785629) (lf 3211631) (lf 15944596496389)) (node (lf 51131384602653) (lf 8560262138234951729288) (lf 51131384602653) (lf 51131384602653)) (node (lf 3020201989) (lf 1008925627905540248) (lf 3020201989) (lf 3020201989)) (node (lf 1450033) (lf 16108085422) (lf 1450033) (lf 1450033))))) (node (node (node (node (lf 1335443) (lf 26941055115281) (lf 62129789829200) (lf 1335443)) (node (lf 46731190509573) (lf 12953559197) (lf 3219847) (lf 46731190509573)) (node (lf 8117414157133615939724) (lf 1712325) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 99517413531813) (lf 53332555767837) (lf 99517413531813) (lf 99517413531813))) (node (node (lf 22541666164741) (lf 106114751733905) (lf 1941693) (lf 22541666164741)) (node (lf 117108525670533) (lf 1581121) (lf 116560312827956) (lf 117108525670533)) (node (lf 14966841503) (lf 16175079633) (lf 14966841503) (lf 14966841503)) (node (lf 127005875298467) (lf 53332488618016) (lf 127005875298467) (lf 127005875298467))) (node (node (lf 10537279629) (lf 103366241058964) (lf 3350935) (lf 10537279629)) (node (lf 118209782145171) (lf 1613893) (lf 118209782145171) (lf 118209782145171)) (node (lf 123705863938201) (lf 50583239688212) (lf 123705863938201) (lf 123705863938201)) (node (lf 1044931881915941000) (lf 1892455) (lf 1044931881915941000) (lf 1044931881915941000))) (node (node (lf 1543675923) (lf 4228358171) (lf 3211591) (lf 1543675923)) (node (lf 972865490711134356) (lf 1646665) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 29139809902627) (lf 122060220711062) (lf 29139809902627) (lf 29139809902627)) (node (lf 7449485359) (lf 7449960491) (lf 7449485359) (lf 7449485359)))) (node (node (node (lf 2483200005) (lf 35737416572945) (lf 9445818464107210014928) (lf 2483200005)) (node (lf 99516071190675) (lf 12684992669) (lf 116558702215196) (lf 99516071190675)) (node (lf 4228112407) (lf 1941701) (lf 4228112407) (lf 4228112407)) (node (lf 774711505958748292) (lf 1810645) (lf 774711505958748292) (lf 774711505958748292))) (node (node (lf 40134926082057) (lf 3691421747) (lf 17248952513) (lf 40134926082057)) (node (lf 1237015) (lf 35738289045536) (lf 1490998) (lf 1237015)) (node (lf 35736342732825) (lf 132506252353681) (lf 35736342732825) (lf 35736342732825)) (node (lf 22542605918217) (lf 9445746397716005126304) (lf 22542605918217) (lf 22542605918217))) (node (node (lf 1302673) (lf 103366241058964) (lf 3162383) (lf 1302673)) (node (lf 13745439023113) (lf 14295834821) (lf 13745439023113) (lf 13745439023113)) (node (lf 123708011454617) (lf 118761551593620) (lf 123708011454617) (lf 123708011454617)) (node (lf 11678343330) (lf 131407277777063) (lf 11678343330) (lf 11678343330))) (node (node (lf 10403111059) (lf 4362575917) (lf 3244363) (lf 10403111059)) (node (lf 1269787) (lf 43985364615176) (lf 1269787) (lf 1269787)) (node (lf 3557072931) (lf 123709622509721) (lf 3557072931) (lf 3557072931)) (node (lf 12819243183) (lf 7584194605) (lf 12819243183) (lf 12819243183)))) (node (node (node (lf 11074084997) (lf 106114751783085) (lf 9445818463007429755056) (lf 11074084997)) (node (lf 117110136283283) (lf 4362592287) (lf 116559507521576) (lf 117110136283283)) (node (lf 10805829783) (lf 1062970472298741900) (lf 10805829783) (lf 10805829783)) (node (lf 30239724216359) (lf 53332690034775) (lf 30239724216359) (lf 30239724216359))) (node (node (lf 110511187370117) (lf 450611) (lf 3162371) (lf 110511187370117)) (node (lf 47832447000599) (lf 141300197744817) (lf 1638472) (lf 47832447000599)) (node (lf 53330676293657) (lf 6107619411) (lf 53330676293657) (lf 53330676293657)) (node (lf 26391030824968) (lf 811043) (lf 26391030824968) (lf 26391030824968))) (node (node (lf 3288473609) (lf 30239925518358) (lf 3326223) (lf 3288473609)) (node (lf 88520954929301) (lf 1630279) (lf 88520954929301) (lf 88520954929301)) (node (lf 8265006124671624773776) (lf 51682885648406) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 6936768500368374268044) (lf 132506789404873) (lf 6936768500368374268044) (lf 6936768500368374268044))) (node (node (lf 29138736029715) (lf 4094009373) (lf 3277149) (lf 29138736029715)) (node (lf 1286173) (lf 128107668906121) (lf 1286173) (lf 1286173)) (node (lf 3557105701) (lf 119311307448473) (lf 3557105701) (lf 3557105701)) (node (lf 12819226791) (lf 1957999) (lf 12819226791) (lf 12819226791)))) (node (node (node (lf 13221666949) (lf 106114751766697) (lf 6577340466) (lf 13221666949)) (node (lf 99516071190661) (lf 106115691372719) (lf 117659287601196) (lf 99516071190661)) (node (lf 12819095707) (lf 1513271052884049936) (lf 12819095707) (lf 12819095707)) (node (lf 100616656707747) (lf 1843297) (lf 100616656707747) (lf 100616656707747))) (node (node (lf 110512261243017) (lf 29140413874196) (lf 3227907) (lf 110512261243017)) (node (lf 100615582834835) (lf 1153027620231151792) (lf 1753174) (lf 100615582834835)) (node (lf 106113677910169) (lf 50583239802948) (lf 106113677910169) (lf 106113677910169)) (node (lf 792726454291169416) (lf 7248560196) (lf 792726454291169416) (lf 792726454291169416))) (node (node (lf 10805715081) (lf 12752183446) (lf 3350935) (lf 10805715081)) (node (lf 119307817394327) (lf 127008023060679) (lf 119307817394327) (lf 119307817394327)) (node (lf 11208532131) (lf 122060287959238) (lf 11208532131) (lf 11208532131)) (node (lf 8707709976289488437388) (lf 131957033582792) (lf 8707709976289488437388) (lf 8707709976289488437388))) (node (node (lf 29139004497941) (lf 106115557138589) (lf 3244399) (lf 29139004497941)) (node (lf 3394471143134332141580) (lf 8560262142083443769480) (lf 3394471143134332141580) (lf 3394471143134332141580)) (node (lf 3557072901) (lf 6376104027) (lf 3557072901) (lf 3557072901)) (node (lf 35737416622125) (lf 16040902830) (lf 35737416622125) (lf 35737416622125))))) (node (node (node (node (lf 10872832132) (lf 62125695672361) (lf 62129789829168) (lf 10872832132)) (node (lf 46732801187861) (lf 103915996946589) (lf 98966247473176) (lf 46732801187861)) (node (lf 8117414155484147122316) (lf 1810641) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 95119098552453) (lf 1567305453124927516) (lf 95119098552453) (lf 95119098552453))) (node (node (lf 40134925950981) (lf 132504104607913) (lf 1810621) (lf 40134925950981)) (node (lf 117110136348821) (lf 292768064666468384) (lf 117659824472116) (lf 117110136348821)) (node (lf 1318945) (lf 132506252353737) (lf 1318945) (lf 1318945)) (node (lf 127005875364007) (lf 141302345441489) (lf 127005875364007) (lf 127005875364007))) (node (node (lf 95118293049477) (lf 12617949348) (lf 3178761) (lf 95118293049477)) (node (lf 118209782210711) (lf 5704851525) (lf 118209782210711) (lf 118209782210711)) (node (lf 106113677893777) (lf 120960776315076) (lf 106113677893777) (lf 106113677893777)) (node (lf 1400875) (lf 60480052543558) (lf 1400875) (lf 1400875))) (node (node (lf 3025491222364862709779) (lf 32988704620570) (lf 3227975) (lf 3025491222364862709779)) (node (lf 972861642219094152) (lf 44535120437257) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 2751766563) (lf 123709622509781) (lf 2751766563) (lf 2751766563)) (node (lf 7449468967) (lf 1941613) (lf 7449468967) (lf 7449468967)))) (node (node (node (lf 4630683653) (lf 62126769446953) (lf 8892402629997261095088) (lf 4630683653)) (node (lf 117108257235091) (lf 1564735) (lf 131951865233436) (lf 117108257235091)) (node (lf 6375596055) (lf 1613965) (lf 6375596055) (lf 6375596055)) (node (lf 810740302977712260) (lf 14832803997) (lf 810740302977712260) (lf 810740302977712260))) (node (node (lf 9740205143287027277828) (lf 434227) (lf 17248821441) (lf 9740205143287027277828)) (node (lf 30238247673875) (lf 35738154827808) (lf 109964048269376) (lf 30238247673875)) (node (lf 53328528777241) (lf 5839167571) (lf 53328528777241) (lf 53328528777241)) (node (lf 26391030841380) (lf 9445746396616225063072) (lf 26391030841380) (lf 26391030841380))) (node (node (lf 1433745) (lf 1499191) (lf 3211535) (lf 1433745)) (node (lf 17593863946260) (lf 13490495621) (lf 17593863946260) (lf 17593863946260)) (node (lf 123708011454609) (lf 120960574849172) (lf 123708011454609) (lf 123708011454609)) (node (lf 1417261) (lf 130857454854310) (lf 1417261) (lf 1417261))) (node (node (lf 84672462880915) (lf 4362575901) (lf 3260747) (lf 84672462880915)) (node (lf 6107144219) (lf 128107668906181) (lf 6107144219) (lf 6107144219)) (node (lf 29140078370853) (lf 119311441666201) (lf 29140078370853) (lf 29140078370853)) (node (lf 16040468655) (lf 1974509) (lf 16040468655) (lf 16040468655)))) (node (node (node (lf 10000375941) (lf 106114751783081) (lf 811091) (lf 10000375941)) (node (lf 86321931657349) (lf 35738356211743) (lf 1376296) (lf 86321931657349)) (node (lf 12819112095) (lf 62128917192777) (lf 12819112095) (lf 12819112095)) (node (lf 56628003282983) (lf 53332690001951) (lf 56628003282983) (lf 56628003282983))) (node (node (lf 92919001391241) (lf 33538661720085) (lf 3187075) (lf 92919001391241)) (node (lf 47832446984211) (lf 141300197744801) (lf 131955623329876) (lf 47832446984211)) (node (lf 53330676293649) (lf 5839151123) (lf 53330676293649) (lf 53330676293649)) (node (lf 97318121824421) (lf 7181492323) (lf 97318121824421) (lf 97318121824421))) (node (node (lf 5435957257) (lf 105015642742935) (lf 3178773) (lf 5435957257)) (node (lf 84122774184073) (lf 56630687899719) (lf 84122774184073) (lf 84122774184073)) (node (lf 8265006124671624741008) (lf 47834259308566) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 8707709976289488486564) (lf 132506789404841) (lf 8707709976289488486564) (lf 8707709976289488486564))) (node (node (lf 29139004465171) (lf 35738221977645) (lf 3318163) (lf 29139004465171)) (node (lf 51129237069845) (lf 7969930299079227113608) (lf 51129237069845) (lf 51129237069845)) (node (lf 2751766533) (lf 123709622395033) (lf 2751766533) (lf 2751766533)) (node (lf 16040452263) (lf 1648379043718709294) (lf 16040452263) (lf 16040452263)))) (node (node (node (lf 13221798021) (lf 97318390276241) (lf 2105581) (lf 13221798021)) (node (lf 117108257235077) (lf 106115691372703) (lf 1409068) (lf 117108257235077)) (node (lf 14966579355) (lf 15101206729) (lf 14966579355) (lf 14966579355)) (node (lf 100617059377319) (lf 436900847076114464) (lf 100617059377319) (lf 100617059377319))) (node (node (lf 900812294115631236) (lf 270245118056103956) (lf 3252619) (lf 900812294115631236)) (node (lf 100615985504407) (lf 1153027620231151776) (lf 1835104) (lf 100615985504407)) (node (lf 123708011454623) (lf 50583239802900) (lf 123708011454623) (lf 123708011454623)) (node (lf 1044931881915957412) (lf 7248560164) (lf 1044931881915957412) (lf 1044931881915957412))) (node (node (lf 11879587985) (lf 12282282134) (lf 3178821) (lf 11879587985)) (node (lf 119307280507017) (lf 14362935495) (lf 119307280507017) (lf 119307280507017)) (node (lf 11476967587) (lf 999917878962077846) (lf 11476967587) (lf 11476967587)) (node (lf 1433647) (lf 131957033582760) (lf 1433647) (lf 1433647))) (node (node (lf 29138736029701) (lf 12953559221) (lf 3309935) (lf 29138736029701)) (node (lf 3394471143134332092428) (lf 8560262142083443753096) (lf 3394471143134332092428) (lf 3394471143134332092428)) (node (lf 95119098552483) (lf 1810525) (lf 95119098552483) (lf 95119098552483)) (node (lf 35737416622121) (lf 1974385) (lf 35737416622121) (lf 35737416622121))))))
set_option maxRecDepth 524288 in
private def p1805458 : Prog := (q (q (ReplayFast.packedGroup 6 0x7d415140d5838e09fc02084970492091c2658069030a127c0b1816b096a141c12f825d034206e40db829f09820ff4029832301c210b406a40e1882603562ba84c28083071c13f8041048d011606980cf00520a62020c1c70082058c13f824900e2006c022842d085e130c25f8207093e0eac0038091011a1244244812f070a0e9419f840300cf105c1df404582d612d40e3827f0082092403881fb03560ce415e82c3022e019c24880450712035407084bf07320d841c2857e80cf0e442b8853107e6130c103849e808b006c0558005031a0fcc214853d0622054c02784d68083058c0e3827f04920664038801b085a10bc26184bf008202640468491000e0e140c1833f093e105c2b9404182c6071c13f81b5035e09240388199085e12fc27c82c9085a130c210801b03220ce42448029008212b412f825b00da01a4090829d056e01140554041803601c40b18235032a064c14c8253019e0a6c097804b092211342278091086e10ec003844b0872060c0208001093e0ccc03383ed04ca074a0ccc1c704fe15ec0b181af032206d4011816b096a092400d84ed03320fbc18682f905fe0c2c23682e301c20f3c16181ef07f50c2e16e835b0982097c29d84ac833301c40e3827f0af605ac25a83390ae210a41bf830b05f20bfc2be84bd06de0b740cc457b86120c1c21444ed838e09fc124807102c606bc0c8816b096a15ec1c48099097e12441c284ed0aff12f42bec32f067d13b60d584ed07aa130429d853f095915ee0e3827f0492006c0c881ab02d612d419c846d09da0fbc1ea8571033313040cc80aa89db0f7c16e83d307f607bc0fc82bc88db12240e3827f0492006c0388163035612f4197833f06fe10a41f383f3077e063420c8005019212b405a80cf04a6049c14782be833306440cc84ad04be01a4124443f84060aba21ec171068b13cc24f4341862e0e920b5c2c7038e05ac0b184f906820a2c21e8490868301c42be416b858e071c1a08247038e0a2c144816b09210d060e3807104950cee27681c682f709bc2bf416b893e10f41a0834502f605ac20b841b06620ccc2bd833a887b13e41e0808500f2105c1d983b500020cf421e8383087e0c0e23683028aff04b4155457d8492071a2bdc3eb099915e612381c6877b0ec41de411b851e0a4412e84ac81db127c076849080db01b408d457785220aa22bac3b10ae70fb41df44f989f20f022b8c391050a10a22b7c20b055d15b6261820f055206bc1478291032215ae12d84ac8ad30aa42b3c28f04b5158e09781dd805a034a0e3c4ab038e0e440ee84b3050a158c2a7822f047208f413880710102127c2448049028604222a7c16302f2153a2b1c22f0ac5077625581dd07e6127c2adc1790a7107760e384ab04d60e4411785390476058c0388179093e0a3402481dd021207ec2ad4565818209722b1c41f07e60b3c2af455d84d60e4411785390476058c038855d0ac203b614680ec838f12ac0e3849083b7068429f41c7810e09cc26c404580a6011408240ed8092041c0ed80ed038e099a2b0c179093d157e26e849e8abb0e441f7842506260fcc2618109093e082c2adc127055d1566142814308520c4c0844557859e136206dc0db03790e261c4814d06290c7e05e8006862b0ddc18f42cf84d209cc1388491093e0e441f98428802f0b3c00b83148aab09c411d4553833a096a2a8c1750a1d153e24f804903ba08740ba849688df09b4154444186061104237454d8092077214cc235015e02cc00084390876113c0258195053209422a5c2cd06d20d1a08dc11b01e5152601680d08a8f04b42a2c269055e080c2a1c289093d05be138822f02dd150610182a9051e0a4413184ac8a7f030412f453d871210a229dc199035d115e0a48225058110d602f80528113000404484350906115a17dc0bf00a5086610c8052806b00d416882fa883b06841e7422b871a0b341a3421b8456086c029433b883a0cec1de4539845e09ac11c453787620efa29ac485087114ce17183d905bd14c61f7842887c70f841f183bc823f047c1cc452f865e0d52296c2eb00ae0ba2235c46b060514ae04c828b049114a604882488a4f0a2c292c249048e0244265431f863e0eba291c3db0a43070c0ae81c48a3f067c029451d81360e3c1a5451b850613f227dc18304990eae0c184f282a3088427d411987560ebc08c81508a330a44153451785ba0d8a28ac18509e5144e0ce81bc8a2308b4128450f845a08f2283c19f0a0d14360ce82588a17045c0294509833a097a283c29d04b1141610b819f0385140e10b8052898f131c0c082468a0309fc12344ff85fa0c1417d44fd871a10a227dc3f1082913e620b834089ef0ec41e044f586ea023c07344f38512091a278c04b0606113c242846a8193096c12f8121019113be04a824889db108c12344eb814213a613f824889cf09e4272c1310555138e1c28131074113861238249012a132a26fc08f06951156053824c888b11a4025844508a905be0b7823889bb05e411c44db82ea08e226cc22f0475135e0ee81d902be073226ac27f0579000e00180050319134e000804b0872121422744d1800210fc21e44cf845a08ea266c001060610f4240846c899706040c4800689930f5c0d081c2898f091c1248189052f023400340b981720e5c14b83550836094a262c20b0551) (q (ReplayFast.packedGroup 6 0xdc0314265865e0d5a128c335072a0d4a115c04302820422111c48108c5088601e81c2842b02b41ab41f7869612e208cc087023208ea0f9c22f04d608ea0f7c017097107b6116825483d70384101849e83af097c12e81f50a15074e0cf825a83970a4415541b3876e0ee426640c9804603220c6c2c70779046e18b82ec8233106c19f40d587260d92064c191036502d616b83ca8157088c10a80528147028c25f406b802e12e40358041084602a404a8007048e05740508489014e1244038838d015612d42a5822b06e212f406484bf095a04bc05a80ce8157005c25c8041084601ac050848909c2125c05384910152025400383ab093e09d4123815d00e215242b180ad097e1504051c42f096501ae255822f00e20104211841f09b209cc13584910966153c11e406984e608ea022c22f047101060358489002e12e41c68041014612aa020c01709720e34020826909fa0fcc186849f069e09d405384908083011425f806b002e12e41c6811b09860fbc19280ab04fe0a2c1448069068e0d2c020811905a60254121804f00be001c0e58415082205841e683fc80d3005c25c8045097e046c26183ef015601ac244827f09660a2c248832500d20e341b88367096a12f416f80d5069e0b140c68547092d0636125816309ee13041eb83d1036e105206ac071012a02a406980cf000e00b405680b5092e12b406a825e8237011425f806b091201a400b84b9071a046c27e830d068e0d3c1b88071096a13840ee8496823701a413f8289096615bc24f40ff889e012a022c0ff095601ac2448069002e12e41c6818d069e01c404a80a9000e056408d84fd0a620fcc261849f09c2125c0b88207019e02b40698025008a06bc256819104bd046e00b84b901fe12ac1c6818d069e02a404a8007014e1244034826904fe0a24259849f01c2080c24b80d502360aaa0c6c0ff095601a400b84b9061a0c1427e826904fe0a2c14484b30922127c070843f03f6082c24b84c3082a10441eb82ab07fa07dc08d40ff80d6122400b84b9071a028e16780ff061a155c03880a281ff005c25c838d069e01c42ab406b802e12e407f84b3031a127c03584ab059e08bc26e418d87e6146a07fc06b095603fc24b815382ea14e207fc06b09560b3c034801709720e3411780ff00e208ea07fc34f05a60aac1478291095a096c12e80d5063d01ae034801709720e34050834f061a13f4134827f051212cc24f843f092e005c25c838d01420d3c162824b02c613dc0a94069802e12e41c6812700d6122403484bf01fe124409884b3031a13ac25541c7814209220c6c2cf031a01c426c41b9802e12e40ccc3750455063600b84b900d61224167822f071a049c03484bf01fe124409884b3069e0c3427e82830abd03fe00b84b9071a01ac244809b0ab20d3c259830d09fa0a34145849f0ab612aa035c017097201ac259812d092203fc255816b85160416053824881ff01ac259812d0aba1242035c01709720e3403584bf01fe13f42b8826904fe1244255807d09b103fe00b84b9071a049c0208367084a0c2415f83ad01db04941cd406b824e04bc09a8491096615c414282bf0626041408e810900d603ca051c22f047608e403e816302f203b2034c37300830ebc1828346802f005c24b8041096605ac25a81c7014601a4134828b084e0a24248849f0406038425f80ff055d01a6034857881470cec034c1c700d20a2c00b8497008212cc12480910146001c0c1815d093e09b4101811b00820aa4259411b851e0a442b54069808212cc0e3849100d20a240c684bf0262046a0c6c42708460104259816b096a03fc0e382890237005c24b80410966127c101826f055d01a624881c70492005c24b8041096609bc0b18069097e15b41f780aa80d3006c137813101c2080c24f8183000e0aac034811a80cf0fcc2a6401780ce122400b8163008212cc0e38527048e13cc2488269093e04b40c6856f0985019e00b8163008212cc0b584b5038e00f426382890496023404e800700ce06f406ac191033a12b411a829104a1019e2598067095a08d414880d502c2064412840d583d6072a033c19d04be096c05f81ed0541005e02084b3038e019c26183ef002e127c136818d098e02ac06a8489097e14dc09a815385561304147829102a506360b584b507b601042598017093e09b419083ef038e0a2c21184270922103420a81ef03f60ff407084bf01fe0a9c28c828f02a712b40a8c1a104b503fe093812d062a1222070c131055d035602084b300ce130c00b849f04da0fbc0e384c7091215e426580ab097e09240388091092204b41c282af03a203fa055c42b0a79005e0b584b507b60c841f781c706720a240c281510442131c12684210a9a075c207801703e602ac00281cc80cf071c03383ed01a9019e02084b302d612d40e3853709820f6403380d58a2a127a033c26d04160aa4203829107ea1074256404182d612d40e3827f0082125c1238163030a127c03383db07b2130c2ba84c080cf071c020849704fe091c06a85270922058c1248071030a127c03380e102a6089c10b84c307f60fb41e785370981054e0e38041092e09fc12380d50a4e12440b1824900e2061424f84c70912019c07081c30586008c09380d281c306dc0704067885a10bc26184bf07da0e14033833e81c309fc16184d5022e) (ReplayFast.packedGroup 6 0x5605f803d00420054261846d093e00c40c38053033e070200ac0bf007a01ec0e181c504ae005419582ce80430f6c17784c308da127c0c38020818b05040718127027205bc14784c4806712fc060836b06de12e417080330202124406a84e2806712fc06084ab023212440b080c10a1203140a08007023a00cc0d180e300a2049c275816e80df03c4037411784ba045c1e982a0823b001c08e80330346084c0c3819f0379040604c8100834700cc04b814101c604e40294141806e0504071416f8a3e09620b0c08b012e097c0ce80068203030412e825f06ca07d4071803708de014a01fc497096612fc01f810109720284124811f84d214ac14481eb0921040624b84b3097e00fc08084bd065e14ac2488131070a0cfc03882de8203004c24b84b3097e00fc060810104ba09a414782ab055204c410184268203030412f825d03ea06a40ae8246807f12cc25f803f018202b400981010956125c26084bd092209e408c807701c212e410681ff06ea12d402682d706160e5c1ac4101807e037406c80bf017a12ac24b816f093e0a340808539008e010c0b1800700a6068c0e48160807f12fc00984ab092e130401f8491026209e408c8077009a0abc15584b9041a07fc1b58375061612f425a8397021a06b201fc4ab0a16125c0b7849f007e06e41bc403f871e026c1ba828d0456047c0848047007e038a009c0130342097c12d81210182037c27283fd079d004e25984bf04aa004c24b8491026209b406c82df8a8a0922136c25d08d60a3c04e83b705550276046809d000d09562958012846702b429741db870a0952009c013096503ee2b382aa802712ac009826b01f6076c16f83d10a3103ee0d0803d07b2070c0fd8568802712cc00984be809b1204026407784661172009c1b90025013607d82388027004c255849704d6124421c8539082a07cc070829500ed004e136804d0972026c1c78365002601b4081404d809a09b614684ab092e05bc24f404d86720de4060804d0116025c2358006823b09ac1368498809b0ce41bc80c100270d9412f825d01c6069c150804d023a004a1e8c1a107ae0f421b2c0dd023f05040eb40c5818a01bc08f83648a37058c0da8203093e060c0c58006802b005400f82f88a3310cc020450b86d607ba281c1a108c513f603880e289db052409e805289d70a3c15544e580f613220d2c1a507a10f4e0278154807300e402943cf87a614cc1e744db84d612ca114c28504510b6e16d82e889b30b441a4435f86be0baa1c5c4bf07161242210c1e301fd07de00b806b084207da080c0f30201135615b825c898b09ac155446984ee1312000c00108d1134e0a1833a89170b5c1a9433582b6134a009c101002600fa07dc335048103e607c80fa890b0a4421c443f814e10fa23fc0a104950c2604c824481770c2405d428783060a1a19ac0830669012e025847e89070474079448182e605942684479806e038a034c22f00d111de13b849e87370ec41cd4077810601dc0b2820d09a5031e15380c700a50d960628364816b0ec405a412184be048412d446f824a0d92236c3ed02f214da018c21f0062061c0e2443b88760d5a235c1a504bd10d6089843483e307c40fa816084ab021c2be40d181a20952143c28708a9119e05e825e87930ecc1e44463844a085c153805304c302fc1304461817a13d21b1c0c106d60d8a08cc279070a04621d0c0bf01d10456075811501cd04461bf834e80b7078c1d283a100b60444185445d80ee08ea0a3c16d09a104ee0a3813b00a5015e02a8057081511660a182c288a708b411c41ad85ae0d62068c1ad01a104de1068137055d11461cb839509e103fe07f830b060a0cd403a823a83ab0b141a741cd839a075205dc0650175113e0fa82a0889b0694131444b8342097a1f4c3e906050a6e1c6834a845308a414d82a70276140c15e4229828e08941614219841e0e4a03dc22904310096012807b01a501a603e8068888b0a9c12d825d034e0bea11ac3eb0469110e0b882070a7510fe13e824881230a1c048824c85370a9c15f423587660fba0f2c1e703ca06ba059c23501660a6a21dc417079510260c8825a87930c0c1da84d0826704cc15740cd819a06c20b3c3b502cd0efe1618409057d00860238020832f065c1e4429b8536094a102c2050369059e0b383be887309bc2724437898610a621584be884f0a24145848a884b083c156441d82ba097a07dc0fb067d04ae0958295055510560ff82930551104e2598411885a130a206c40306310fce14183f288130a7c10d440387d20ecc1df43fd83f20fea1fac02301a50fce16182bf053e02aa1f7c171077d0f361c2833e877b097412f81f503510ede1348248875f0a14084439b858e0f021c9c02d03690e260c1824686cf080c237436182e214da1afc44505b5082e105840a86b70fb4205434782e206d219dc21d05750cd6118823309a1018e0188062864708b4129400188ba0002025c47700950c7e2408466863312142354305890a0c1218ac48508c10c36241830c8627120c23c404b88a6012a186c44d00950c2e228804a8003110c000403586ea00d2184c0010a6a1162182c4390001031e063825c85ff03041af42ed807a03aa108c31904221022169c22d09b50b3e12e825b017e147a153c29f053a014a151c2250a050a6606080e884eb))) (q (q (ReplayFast.packedGroup 6 0x12d41618129005a0d4427b835e80070be425580170972130c0d580cb05160e3c0538041082210a4126841f069e0c3c08381090226055c079804f00be135c00142f989860bbe004804084fb09f429442238596088c18142eb814213ea171c3910ae20124083810900da1352170c4fd04750b7e103839285bb006c1c6834e8437086c1df412984de04a20adc14302b500361ed800c823b013c08e40c386ea030a004c42d00110b461ce837882ab0e740aa4157873a055a161c39d06f50afe1ce843285570e741cc4299875a12fa0a5c14b097d053e0a784be827f04fc25f414d829a12fa13cc36d097d094e1bb84be844f0ea425f4221865a12fa0ecc3a7097d06b619484be82d30c9c25f415f864a12fa0a2c145097d04d621884be81ff0dcc25f4093885e12fa028c0ff097d00262158008801b089c1104009896612fc0b4800d092209e403e800880230a3c212400d82d2005c25f8135002212e4006849f008210cc1f8826b055e07ec028400d801a05a2028c049051a0e3c03381d909ae057c027805102ae0294049810882d3004424440db89da067c06d8506829305a40d64059845a114c11d805904a504e616581390635020e0a48082848f02e4153825c8437091c09e821a852f0b341a740f9855a03e41544233835e0644119825e85270dac0194271886e0102136c0a30081099e01b80e884ab0a9c167424f89da03a202dc05b03720d8a0d1c22f034504a614a81290555091e1df82bd053a13b20b4c151006e0a9a099c2a70581042e15a8261054501660858058825709cc11f400d84e200341048132801b08bc138823902d208ec095800d052607f4154403b87b60cac01d4005878a0012120c46b098108c628184c082a3054426041a5834a130210fc44b098108561e784c08417113426041f7888a13020fac5170981069e0d384c083d70b7426041a1834213020e6c3d50981072e1e282e283930f141ef41c1878a0f720dcc3c505c106b626484c0806309cc018410b82160aaa064c03d018206b428384ec81570aec0fd80ab017e038c064825881bb13b406e8506836708bc2aa41ad86de0a620d4c13504ee15ba0d1c27304710436142845880ab08bc1334009847608c41208135019e034c15582af021a0154004842082ef0b0c15f829f054505be0548006800b001405e83bc82c302ac02980430399029602380a482b7026c1d7400186aa0d4c0588000828f060422a405b807a0dac02d40ff86e20402006c00d046e03fa0a0c471063a0e7a09cc22308e504c6117817904e208e208fc2cb08be0c4c1fc40938126001a08ec14b09da0042025c04b07ed04660be8146822f0c7c16c8264807700ec17c411586620cfa07dc3c907810356187834e814b029408440c3813e136205dc01f000d016611b80588173052423c40b7882e0d0a037c0c300dd020e01b80ea80c30cbc245405d84060d1a02cc00d0646019402c4011896612fc02e84ab002212b40f7806102d6124409881ca80c312cc0b5826f0921017600884ad09660174248829109ce12fa02ec0170972136c00884ad09660a4425f851d045a0dac11d84bd064602e422980b7001a016615482ab0a2201640f08334807f0fb418b820a802705dc0094031810e133a000c00105b1004e16483c08023004c0f7803f018a12ac25984bf00ba124409882790022068407d40118966004c0f7803f018a12ac02e849104f212fc09884c1002200f404182e3055e07ec0188071011e027c120800702c6144a018c03d018a12ac07380eb022a02f40aa806105fa0bdc06a82d1093e00c40034083807a016e06080330a1202ea008c4c1018a12ac13c8131096a0b841b184bd05ae0aac147801100e2023c04f823b000e106c10a850c80230314255827902620aac16b807701c20ce400880ad06ae106c20b834b047608e41e5837f0106056c268805a807f07bc2598497007e0284124811f097d00fe2558497096600fc02e8490807f12fc0988279055e04dc0ff82ab007e0a54185410183ee010202ec05d03dd0316050829a8063067401840bb89ea027c003405d80261472026c289075613cc124801b052d00fe03b804c8067030400ac0e701ca01740eb4013802600fc2598033097a130425f8015095602ec1ba84b9065e03140388099079a1242062c03f002a12ac06280bd0996092a062c03f002a12ac00984c1096600cc05d803d01c60054255852b022d02ee25e84bf096a0de416b80a10496058c0c2849f0762094405a83c70a6e079c1f683eb00f70c6423d83f6802b12cc25f8013007e00cc25e84c1002a12e41ba84b500f6004404d809f011e1244003813104f213ac286407b898212e41ba84b505ae02b405e80bf01be0d5c20d84170796064403d8163017608e400382770062127a03dc1bd038201ec1ee40bb82c6061c23b823880230b5c128824f01960044248813104f201dc155828f04b206441e58419082e0ee411d835306ae020c1cb80ba80230b5c06580f5018a008c175853903e60044080833700ca0d5a080c1b30112056c1e54015896612fc009803f00660b8c260833902320de4248801501e301c40f940d587b611b4261403182fe06f4109821f00a50086261846d093d0056259803d018a02fc05e8015000e154c1478021093e09dc23482a9098607ec2914021833a05fc0de82130541) (ReplayFast.packedGroup 6 0x46093811d00a6069c008825a803313dc0e482c50271005601b8014800b00cc0028241013a0052002c497003e0a9400c8023000a146a00cc0e701d2026400c4033892e007c01384b502c602b405e80c10a3612f4011852f04ca0e5416a84ff005613dc0e482c506420bda015c4b505b20734232840d0985009e0b182c709f201c401a8033002a12f405680bd065e14bc28d833d07820df4011802700560ed41d984cd01d601e408e849100a604540ef8450806b0b1c0b184f900e20e6c01a8279097a0cbc19e83c1076a0ecc02680ad017a14bc28d837d004e1104266847500f20e1a026c25f0322069c0d880530046052c071403585ca0ce4152803505a100ee06c8037883a027201ac5650043113c29f401f817e097424b828f06ce013424f401d817604fa00dc01b097a030413c853f033e068400e81d700a6035c09281b905fd007601b814b01d1006e2b284bc803304740aa400d829200ec29f801d001a03f405e8019003e006c003401f801a03b200cc03b018a0a8c0e1801907b6008200cc01d009e007c0b1839b0969003601d800d08ce0062006c0dd0076031415181c3003e0ce40278021001a0b4405b80f3026a036c1534021803a06040bf804f004212aa00cc0dd0076031415181c3003e0ce4027801d02c6016c0038019054e0aec1428491010e00d200cc01905e20b4411081c080b7001c01d801f009e00740b181890036061c25380c7093202b405f80610546128c0e183db0aea12a201dc03b04ae00740db819f09da0aec21182c080330064031403b833a031c038803b012e00740b18034807700fc25540358172124200fc083019200d400f8007011a02f425280c700e2022c246801d02c602e200fc083006a1414276801d009e007c00d8019018e039405f80c10546014c0e581c300c6095c22b81d905a200ec06140358192141400e804f00b600d404781890036061c06380ad017e0a8c02981c30322095c22b809f094e1274236842d0975027e04f84b4819300740ae84630a41031614f8260811f023c0034035809e016c0e5808f0a0a13b41ba80350742001c15185208107013c00e810b01920f6c06184b906ea118409580070106026c03880c5003a058c027817f0a6e04cc1f6849e826700740b184a90172123a095c2a70aa6001a061c1cb0312007c0c3812b06ea030c18382f6825712dc252846d0935042e25c808f0216001c027801d02c606040e083ff0956104410d82690089023e05e808f018d042e00e801f05b903f6283824e81db0394041829d059d031e28384ed01c502e6117812a80c30b5c132401d80c202e406380e300e200740bb8269007e12ac117823f07e6158206dc275062203b2063c0c700c2007401b81bb0265035e01e825301d102e6063819f003a02e2063c01d00c205dc0a782a30562098205cc0bf04ae115c029406181fa036a00ec0b90216067c2768061003a12f2030c0c104ce031a00ec157096a02e4085819f01ca13b40ab806101ae02fc15182570576014c05e804f033a0d440e5801d000d018603080e882af013c05c810b033e13b40c8809f015a055a04fc2d70875007604f801d05ee05640d64157829203a2072c4ed01060bec072410b821606f40a4c03704a902e604980b9044a0ad416740b9885a013c05c814901ba0aec15380370382071205cc0b9044a095205cc375019200f40a480dd057606f41538257033a02e428084bd095612e404b815682930acc2b2814906ea094c0acc27f050a12ac25e84b902af076c24841498572013c0a480df038a10b40e041498566097205bc0b704a60702027c1a10a7e07dc027823102920fec10a414f837a036c01b813280b309ac02c414d832202b40f640ed82be03b414c413f871a0d22094c0ff029d047e12982ec821f03fc14d40fd842e13b2077c08f01ab0e3c06a815a816f04d40a682c0816b024c0bb8129027e0a8c15e40a982e601fc2874085810a0b2405b8012800706540d782010005002602080090956005c0b584b8812b002415f4061807a12d201fc061007e122400b84b90a4e12440968515093e1384134810f012a092c0b182af0a6e13dc0bd81fd04120fac0e882c5052a13c41a780ef06fe03f204ac0b500c200fc2448017097202a404a8007033a138412180710a4e12440968269055e07ec1fa81bc821f02d40a8828f007e1224030852702f61242030c4b300c207ba063c2a703a6031a079c13501e502d601f8489002e12e403084b3095a13841458491052205ea030c27f09c1012e16b83b1058e018413280b5078e063429682e9021e079c1f184010095045604c811e822701c404e8115067e056419984cc80f7038c08e81d6807f07bc23f8185093e132c0b180a1022602340628293017a12cc07f8375097a087c25a83b105ae094405a83c70a6e00fc0f383e100f5044e26380a1095a044c259829b01fe0a2c2428490829f0e3426f408d811a02f41234097812e022c003413982d20bda02cc29100b1047e0a280ea80af110c103817107da015c2058407036a079411a83c3062e002c08f4129854e053c0bb405787da05c410381b50786102c02b800b05ce04e2089c27f098d03ce11082270265017e0d3825a8007000c24882f90956005c25c84c3019601ac0208423020209341c684130852058c137834f01c20b14166820d03fe)) (q (ReplayFast.packedGroup 6 0x4261822d0152004c00a84d1002e01f424880110472009c00184030166003200bc007000a15442554015845a01d405780d10479004e0b281930a1e03340f64011800a05d4255400b801607ba006c47d06160fe4108400b8016125c003800509560ce4006801105a500360058497000e001425582d30016125c00284ab02a612cc0068491071e01240ad401184ee0052005c007000a12ac02c80110972002c25980a300250046008800b801607ba009c007000a12ac0988063021a00c4248400b86720014255800b00120a94009801584f6003c2484013801609a4004801309220e3c077809b0286016c24181028027002c006c00504e612aa005c007000a12ac11684dd001a0ce40038005095608b4031823b00e208e40b1817d02da004c0058033007a039c0a681bc801700142558007067208b40158041082208ec11c817d02da004c248842d00c612d418b807702320c1422d800b051e02140938341003a03dc1f48303080a0f9402a400b845a08e40b6816303560c8c28880ad0322018402980230336046c1dd800a8027032c07a805b01120a3c03283228013001400684aa800f00142558009092e12b400382a5013a04c40158069092208a4035841f012d001e00284ab000e003604a8040800f00142558009092e12b400b80130912003400d84b303e614e40388163021e12e40438491071601e40a28109023e011c25a804b034205442338121054207c400340138026005200bc005026212aa00ac0050956011400284ab0012125c2568269016a136a009c009092e00542488017002612e200ac0050041004e00284ab0082028c0788005095605e403c838d02c601240338109020e01ec21a4009801200140a984aa8013002424884ad03de12cc142800509560ce4020838f001e08bc009848900d6005409d82b702ea08e411e802700bd0056142838f011e122400284ab045e06ac0848103008605d41538239047a009c036820b04c6001c0c781a700de022a009c1430136020c153808c8013001402684aa800b005c00284b304fe12e400481c70911002600084c3007e125c00984b5005a001425980410126046c1628009003e1242004c563025e01c40888340800b004c25a803f092e00142448001002e130c25c821902c605c42a1824d00e2029c0ee812d0921001600b803f000a12b424b82a50972028401c80090986083c02b82ad0aee150c04c812704de010424882bf071e005401d400987fe0024248848504e1004e00984b300d613a2009c1ef0332122400082a500820afc028400b809e101c0f081e30a2100060008009092204b4097826c8003000417784ab0a86005c25c82490122004a000c2ef0956017417784ab013e0024248803707fe0fac03584b5007e125c0128017097205c400c84bd00e600a400584f7078203ec20b83b5072a0002039c0b100e6033a005c00b04460c541c08395028100661b4834d00320b1427b409f85de12ac01f8497001212441b08171046a0fbc1e18167082e009402e84b5002e12e401b8019097a00041ca822280bb00fc24b802d03ba017403884e9096502762598489001a125a02dc05b093d00ee01d849e801f073c007409985d6127a04bc2e3093d02461c4849e811f029424f408d8156127a033c067093d022e0b0849e810b0cec24f40838456127a021c043093d01ee109849e808f011c24f4079851a127a031c21d093d0126024849e805300a41024061837a0a8c09e82e080b70a042694053837a06fc01e81c0809f079c0f48510809b05d40d1403b814a0a1c048800680730a4425940378852010201ac31705b500ce1ba8489005f01a4248402b8506127a013c071010208dc25c838f03aa13da010c069095500761d2837d0745003e25c800f093e00742578131087e128a00ec01d0971007e1c7801e803b127c166838f069e01c405381b30955003e007849f003a12c424a8041085a024c25b8207062e0d6a00ec4b1050a04c429284a4801f127c007828505160082007c027001e026c06a400f804e003c24f802b003a10fc243849302e20b7a00ec38f003a12aa015c02f0055007600e801e805f0e3c2168530805710fc2544027893e0414010c1310941007e053834e801f04c424f400b8596003c00580d2803b029c0a3824504fa02ea00cc36903d607d41ae81230555004e277816e800b125c00284b90142071c1258269002614ac1448491093e080c070801581fe04a400e40138142092c0c1849f0406071c13480110a560052008c0ff0201001624b801f054a0014009828f0022008425e4011865e004415480f904d20c24248401380221024009401581c21242009c43d035d00461018344800b125c00f80cb02c6009c25a800504a60dbc25e8011076214dc00983e7002a006405680bd01b214bc28d8397072a00ac1db8136805700bc224844706320c341f08196803300dc03d4015804600e417982f501be06d40d881fb041e0644261825903f2103a008c4b506de12f4129803b002200e406f81a704bd004625a81630022130c0e6807b015a02f42978265072a0b5416c81a508ca001c18c818b046a127a008c20f0806004411980e3072a02b408b8302800b007c24b8027096a058c0028015015a02f406084bd04ca146c16a8023022a13fc248801900560734180838309860214008811301d5) (ReplayFast.packedGroup 3 0x1000e0014255804100b2028a000c007000a12ac1168001047a05e400284ab001612240178003054a0022001c0050956001c1168001047608f40b182690006125c00884b280030014255800b091201f424880810002130c00681a9001d003600284ab00161224006816300fa1244001849700f2010404a801180c6019a006c0050956002c2448081097201f4248807500fe01c4003822d04720e3c006834f08ca0b1418283b50781003600284ab00161224000807d0922130c040802709720e3c0388101052e0d3c16184b5058a0d4401a40038016122400380050956))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1805458 : (runProg 5 (evenMask 217) (s1805458,get4 s1805458 0) p1805458).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h28 h44 h50 h52 h58 h59 h60 h63 h64 h92 h125 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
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
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u93 := (R u126 (R u125 (R u121 Z3138 121) 125) 126)
  have u62 := (R u126 Z3158 126)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3937 u63 63) u127 127)
  have u67 := (R (R Z3938 u63 63) u127 127)
  have u29 := (R (R (R Z4064 u63 63) u93 93) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u39 := (R (R Z4130 u63 63) u127 127)
  have u103 := (R (R Z4131 u63 63) u127 127)
  have u102 := (R (R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u109 109) u117 117)
  have u38 := (R u102 Z1905 102)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1805458 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1189,Z2862,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z456,Z1540,Z3854,Z456⟩,⟨Z699,(R u37 Z1885 37),Z699,Z699⟩,⟨Z892,Z2333,Z892,Z892⟩⟩,⟨⟨Z87,Z1221,(R u126 (R u125 Z3187 125) 126),Z87⟩,⟨Z482,(R (R Z1603 u93 93) u127 127),Z4019,Z482⟩,⟨(R u71 Z748 71),(R u102 Z2049 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z952,(R (R (R Z2458 u44 44) u64 64) u176 176),Z952,Z952⟩⟩,⟨⟨(R (R Z269 u5 5) u38 38),(R (R (R Z1314 u28 28) u58 58) u154 154),Z3324,(R (R Z269 u5 5) u38 38)⟩,⟨Z529,(R Z1657 u92 92),(R (R Z4161 u63 63) u127 127),Z529⟩,⟨Z795,(R (R (R Z2141 u44 44) u58 58) u170 170),Z795,Z795⟩,⟨(R Z1020 u92 92),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),(R Z1020 u92 92),(R Z1020 u92 92)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z1392 u92 92) u123 123),Z3633,(R u71 Z369 71)⟩,⟨Z585,(R (R (R Z1814 u67 67) u97 97) u103 103),Z585,Z585⟩,⟨(R (R Z859 u89 89) u113 113),(R (R Z2219 u105 105) u123 123),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R u7 Z1135 7),(R u37 Z2703 37),(R u7 Z1135 7),(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1196,(R (R (R Z2884 u52 52) u64 64) u184 184),(R u1 Z38 1)⟩,⟨Z462,(R u126 Z1544 126),(R (R Z3959 u63 63) u127 127),Z462⟩,⟨Z704,(R u102 (R u101 Z1934 101) 102),Z704,Z704⟩,⟨Z904,(R u126 (R u102 Z2369 102) 126),Z904,Z904⟩⟩,⟨⟨Z158,Z1227,(R u126 (R Z3210 u122 122) 126),Z158⟩,⟨Z486,(R (R (R Z1628 u28 28) u64 64) u160 160),Z4030,Z486⟩,⟨Z761,Z2055,Z761,Z761⟩,⟨(R Z966 u67 67),Z2479,(R Z966 u67 67),(R Z966 u67 67)⟩⟩,⟨⟨(R u102 Z293 102),(R (R (R Z1337 u89 89) u92 92) u122 122),Z3352,(R u102 Z293 102)⟩,⟨(R Z541 u67 67),(R u50 Z1732 50),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨Z801,(R Z2165 u105 105),Z801,Z801⟩,⟨Z1050,(R (R (R Z2616 u52 52) u59 59) u179 179),Z1050,Z1050⟩⟩,⟨⟨(R u65 Z415 65),Z1500,Z3651,(R u65 Z415 65)⟩,⟨(R Z597 u92 92),(R (R (R Z1839 u44 44) u52 52) u164 164),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z869,Z2251,Z869,Z869⟩,⟨(R u7 Z1149 7),(R u50 Z2754 50),(R u7 Z1149 7),(R u7 Z1149 7)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1201,Z2909,(R u1 Z45 1)⟩,⟨Z472,(R u29 Z1554 29),(R (R Z3979 u63 63) u127 127),Z472⟩,⟨(R u7 Z725 7),(R u102 (R u101 Z1940 101) 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z917,(R u126 (R u102 Z2375 102) 126),Z917,Z917⟩⟩,⟨⟨Z179,(R u57 Z1244 57),Z3310,Z179⟩,⟨Z497,Z1634,Z4070,Z497⟩,⟨Z774,(R u57 Z2070 57),Z774,Z774⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),(R u57 (R u50 Z2490 50) 57),(R (R (R Z994 u28 28) u52 52) u148 148),(R (R (R Z994 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z1363 u28 28) u59 59) u155 155),Z3385,(R u71 Z330 71)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1753,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,⟨Z805,Z2170,Z805,Z805⟩,⟨Z1092,(R (R Z2644 u113 113) u123 123),Z1092,Z1092⟩⟩,⟨⟨Z440,(R u29 Z1505 29),Z3690,Z440⟩,⟨Z626,Z1861,Z626,Z626⟩,⟨(R u50 Z877 50),Z2260,(R u50 Z877 50),(R u50 Z877 50)⟩,⟨(R u71 Z1169 71),(R u126 Z2794 126),(R u71 Z1169 71),(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1215,(R u57 Z2927 57),(R u65 Z67 65)⟩,⟨Z478,(R u29 Z1564 29),Z3999,Z478⟩,⟨(R u71 Z740 71),Z2031,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z926,(R (R (R Z2432 u103 103) u109 109) u127 127),Z926,Z926⟩⟩,⟨⟨Z185,(R (R (R Z1310 u28 28) u58 58) u154 154),Z3319,Z185⟩,⟨Z512,Z1647,(R (R Z4139 u63 63) u127 127),Z512⟩,⟨Z785,Z2117,Z785,Z785⟩,⟨Z1000,(R u57 Z2503 57),Z1000,Z1000⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z1388 u89 89) u92 92),Z3424,(R u7 Z342 7)⟩,⟨Z576,(R (R (R Z1788 u3 3) u33 33) u39 39),Z576,Z576⟩,⟨Z811,(R (R (R Z2195 u44 44) u59 59) u171 171),Z811,Z811⟩,⟨Z1126,Z2683,Z1126,Z1126⟩⟩,⟨⟨Z447,Z1512,Z3818,Z447⟩,⟨Z664,Z1867,Z664,Z664⟩,⟨(R u50 Z882 50),(R Z2270 u124 124),(R u50 Z882 50),(R u50 Z882 50)⟩,⟨(R u71 Z1175 71),(R (R Z2832 u39 39) u63 63),(R u71 Z1175 71),(R u71 Z1175 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1193,Z2875,(R u65 Z21 65)⟩,⟨Z457,(R u126 Z1541 126),Z3866,Z457⟩,⟨Z701,(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39),Z701,Z701⟩,⟨Z895,Z2336,Z895,Z895⟩⟩,⟨⟨Z141,Z1222,(R u126 (R u125 Z3188 125) 126),Z141⟩,⟨Z483,(R (R Z1605 u93 93) u127 127),Z4022,Z483⟩,⟨(R u71 Z749 71),(R u102 Z2050 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z954,(R (R (R Z2460 u44 44) u64 64) u176 176),Z954,Z954⟩⟩,⟨⟨Z287,Z1331,Z3327,Z287⟩,⟨Z531,(R Z1658 u92 92),(R (R Z4164 u63 63) u127 127),Z531⟩,⟨Z796,(R (R Z2142 u58 58) u170 170),Z796,Z796⟩,⟨(R Z1021 u92 92),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),(R Z1021 u92 92),(R Z1021 u92 92)⟩⟩,⟨⟨Z386,(R (R Z1393 u89 89) u123 123),Z3635,Z386⟩,⟨(R Z593 u92 92),(R (R (R Z1817 u67 67) u97 97) u103 103),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z864,(R (R Z2220 u105 105) u123 123),Z864,Z864⟩,⟨(R u7 Z1137 7),(R u37 Z2712 37),(R u7 Z1137 7),(R u7 Z1137 7)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1197,(R (R (R Z2885 u52 52) u64 64) u184 184),(R u1 Z39 1)⟩,⟨Z467,(R u126 Z1545 126),Z3961,Z467⟩,⟨(R u7 Z710 7),(R u102 (R u101 Z1936 101) 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z907,(R u126 Z2371 126),Z907,Z907⟩⟩,⟨⟨Z160,Z1228,(R u126 Z3304 126),Z160⟩,⟨Z488,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z4033 u63 63) u127 127),Z488⟩,⟨Z764,Z2056,Z764,Z764⟩,⟨Z970,Z2482,Z970,Z970⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R (R Z1338 u89 89) u92 92) u122 122),Z3372,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z546,(R (R Z1734 u33 33) u38 38),Z546,Z546⟩,⟨Z802,(R (R Z2166 u105 105) u122 122),Z802,Z802⟩,⟨(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z2618 u52 52) u59 59) u179 179),(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩⟩,⟨⟨(R u65 Z418 65),(R u29 Z1501 29),Z3663,(R u65 Z418 65)⟩,⟨(R Z598 u92 92),(R (R (R Z1842 u44 44) u52 52) u164 164),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u50 Z871 50),Z2253,(R u50 Z871 50),(R u50 Z871 50)⟩,⟨(R u71 Z1158 71),(R u50 Z2760 50),(R u71 Z1158 71),(R u71 Z1158 71)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1209,Z2910,(R u65 Z62 65)⟩,⟨Z473,(R u29 Z1555 29),Z3981,Z473⟩,⟨(R u71 Z733 71),(R u102 (R u101 Z1941 101) 102),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z919,Z2382,Z919,Z919⟩⟩,⟨⟨Z181,(R u57 Z1245 57),(R (R Z3315 u124 124) u127 127),Z181⟩,⟨Z499,Z1636,(R (R Z4078 u63 63) u127 127),Z499⟩,⟨Z775,(R u57 Z2074 57),Z775,Z775⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),(R u57 (R u50 Z2493 50) 57),(R (R (R Z995 u28 28) u52 52) u148 148),(R (R (R Z995 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R (R Z1364 u28 28) u59 59) u155 155),Z3388,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u102 Z1756 102),(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨Z806,(R (R (R Z2191 u44 44) u59 59) u171 171),Z806,Z806⟩,⟨(R Z1102 u150 150),(R (R Z2646 u113 113) u123 123),(R Z1102 u150 150),(R Z1102 u150 150)⟩⟩,⟨⟨Z441,(R u29 Z1506 29),Z3691,Z441⟩,⟨(R (R (R Z651 u69 69) u93 93) u109 109),Z1862,(R (R (R Z651 u69 69) u93 93) u109 109),(R (R (R Z651 u69 69) u93 93) u109 109)⟩,⟨Z878,Z2262,Z878,Z878⟩,⟨(R u71 Z1171 71),(R u126 (R u102 Z2799 102) 126),(R u71 Z1171 71),(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1217,(R u57 Z2928 57),(R u65 Z69 65)⟩,⟨Z479,(R u29 Z1565 29),Z4008,Z479⟩,⟨(R u71 Z742 71),(R (R Z2033 u38 38) u39 39),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z940 u3 3),(R (R (R Z2434 u103 103) u109 109) u127 127),(R Z940 u3 3),(R Z940 u3 3)⟩⟩,⟨⟨Z186,(R (R (R Z1311 u28 28) u58 58) u154 154),Z3320,Z186⟩,⟨(R Z514 u3 3),(R Z1653 u92 92),Z4143,(R Z514 u3 3)⟩,⟨Z787,Z2122,Z787,Z787⟩,⟨Z1002,(R u50 Z2560 50),Z1002,Z1002⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z1389 u89 89) u92 92) u123 123),Z3500,(R u7 Z344 7)⟩,⟨Z577,(R (R (R Z1791 u3 3) u33 33) u39 39),Z577,Z577⟩,⟨(R u1 Z814 1),Z2205,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1127,Z2692,Z1127,Z1127⟩⟩,⟨⟨Z451,Z1517,Z3820,Z451⟩,⟨Z668,Z1868,Z668,Z668⟩,⟨(R u50 Z883 50),(R Z2274 u124 124),(R u50 Z883 50),(R u50 Z883 50)⟩,⟨Z1182,(R (R (R Z2856 u103 103) u117 117) u127 127),Z1182,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1194,(R (R (R Z2880 u52 52) u64 64) u184 184),(R u65 Z31 65)⟩,⟨Z458,(R u126 Z1542 126),Z3868,Z458⟩,⟨Z702,(R u102 (R u101 Z1932 101) 102),Z702,Z702⟩,⟨Z901,Z2342,Z901,Z901⟩⟩,⟨⟨Z155,Z1225,(R u126 (R u125 Z3193 125) 126),Z155⟩,⟨Z484,Z1606,Z4025,Z484⟩,⟨(R u71 Z751 71),(R u102 Z2051 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z958,(R (R (R Z2461 u44 44) u64 64) u176 176),Z958,Z958⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z1335 u89 89) u92 92),Z3328,(R u102 Z288 102)⟩,⟨Z535,Z1712,Z535,Z535⟩,⟨Z797,(R (R (R Z2143 u44 44) u58 58) u170 170),Z797,Z797⟩,⟨(R Z1022 u92 92),Z2594,(R Z1022 u92 92),(R Z1022 u92 92)⟩⟩,⟨⟨(R u1 Z389 1),(R u29 Z1450 29),Z3644,(R u1 Z389 1)⟩,⟨(R Z595 u92 92),Z1818,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z866,(R (R Z2222 u105 105) u123 123),Z866,Z866⟩,⟨(R u7 Z1139 7),(R u37 Z2716 37),(R u7 Z1139 7),(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1199,Z2906,(R u1 Z43 1)⟩,⟨Z469,(R u126 Z1546 126),Z3971,Z469⟩,⟨(R u7 Z722 7),(R u102 (R u101 Z1937 101) 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z913 u114 114),(R u126 (R u102 Z2372 102) 126),(R Z913 u114 114),(R Z913 u114 114)⟩⟩,⟨⟨Z161,(R u57 Z1239 57),(R u126 Z3305 126),Z161⟩,⟨Z493,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z4049 u63 63) u127 127),Z493⟩,⟨Z770,Z2057,Z770,Z770⟩,⟨Z973,Z2485,Z973,Z973⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1339 u89 89) u122 122),Z3382,(R u71 Z320 71)⟩,⟨Z548,(R u102 Z1749 102),Z548,Z548⟩,⟨Z803,(R (R Z2167 u105 105) u122 122),Z803,Z803⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),Z2627,(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩⟩,⟨⟨(R u65 Z424 65),(R u29 Z1502 29),Z3665,(R u65 Z424 65)⟩,⟨Z599,(R (R (R Z1844 u44 44) u52 52) u164 164),Z599,Z599⟩,⟨(R u50 Z873 50),Z2256,(R u50 Z873 50),(R u50 Z873 50)⟩,⟨(R u71 Z1163 71),(R u50 Z2766 50),(R u71 Z1163 71),(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1210,Z2911,(R u65 Z64 65)⟩,⟨Z476,(R u29 Z1556 29),Z3990,Z476⟩,⟨(R u71 Z736 71),(R u102 Z1957 102),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z922,Z2383,Z922,Z922⟩⟩,⟨⟨Z182,(R u57 (R u29 Z1248 29) 57),Z3317,Z182⟩,⟨Z503,Z1641,(R (R Z4113 u63 63) u127 127),Z503⟩,⟨Z777,(R u57 Z2076 57),Z777,Z777⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),(R u57 (R u50 Z2497 50) 57),(R (R (R Z996 u28 28) u52 52) u148 148),(R (R (R Z996 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z1365 u28 28) u59 59) u155 155),Z3390,(R u7 Z340 7)⟩,⟨Z573,Z1765,Z573,Z573⟩,⟨Z808,(R (R (R Z2193 u44 44) u59 59) u171 171),Z808,Z808⟩,⟨Z1123,Z2679,Z1123,Z1123⟩⟩,⟨⟨Z443,(R u29 Z1508 29),Z3746,Z443⟩,⟨Z652,Z1864,Z652,Z652⟩,⟨(R u50 Z879 50),Z2264,(R u50 Z879 50),(R u50 Z879 50)⟩,⟨(R u71 Z1172 71),Z2806,(R u71 Z1172 71),(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1219,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u65 Z70 65)⟩,⟨Z480,Z1584,Z4009,Z480⟩,⟨(R u71 Z745 71),(R (R Z2034 u38 38) u39 39),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z945,Z2435,Z945,Z945⟩⟩,⟨⟨Z187,(R (R (R Z1312 u28 28) u58 58) u154 154),Z3321,Z187⟩,⟨Z522,(R Z1654 u92 92),(R (R Z4146 u63 63) u127 127),Z522⟩,⟨Z790,(R (R (R Z2138 u44 44) u58 58) u170 170),Z790,Z790⟩,⟨(R Z1017 u92 92),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),(R Z1017 u92 92),(R Z1017 u92 92)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z1390 u89 89) u92 92) u123 123),Z3613,(R u71 Z365 71)⟩,⟨Z579,Z1799,Z579,Z579⟩,⟨(R u65 Z840 65),(R (R Z2217 u105 105) u123 123),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1128,(R (R Z2694 u114 114) u124 124),Z1128,Z1128⟩⟩,⟨⟨Z452,Z1538,Z3821,Z452⟩,⟨(R Z676 u142 142),Z1869,(R Z676 u142 142),(R Z676 u142 142)⟩,⟨(R u50 Z884 50),(R u37 Z2278 37),(R u50 Z884 50),(R u50 Z884 50)⟩,⟨Z1184,(R (R (R Z2858 u103 103) u117 117) u127 127),Z1184,Z1184⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1195,(R (R (R Z2881 u52 52) u64 64) u184 184),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z459,Z1543,Z3942,Z459⟩,⟨Z703,(R u102 (R u101 Z1933 101) 102),Z703,Z703⟩,⟨Z902,(R (R Z2353 u38 38) u62 62),Z902,Z902⟩⟩,⟨⟨Z157,Z1226,(R u126 (R u125 Z3194 125) 126),Z157⟩,⟨Z485,(R (R Z1627 u28 28) u160 160),Z4026,Z485⟩,⟨Z758,Z2054,Z758,Z758⟩,⟨Z961,Z2478,Z961,Z961⟩⟩,⟨⟨Z290,(R (R (R Z1336 u89 89) u92 92) u122 122),Z3351,Z290⟩,⟨Z538,(R u50 Z1726 50),Z538,Z538⟩,⟨Z798,(R (R Z2164 u105 105) u122 122),Z798,Z798⟩,⟨Z1023,(R (R (R Z2615 u52 52) u59 59) u179 179),Z1023,Z1023⟩⟩,⟨⟨(R Z410 u137 137),(R (R (R u29 Z1472 29) u61 61) u157 157),Z3645,(R Z410 u137 137)⟩,⟨(R Z596 u92 92),Z1831,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u50 Z868 50),Z2250,(R u50 Z868 50),(R u50 Z868 50)⟩,⟨(R u7 Z1148 7),Z2753,(R u7 Z1148 7),(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1200,Z2908,(R u1 Z44 1)⟩,⟨Z470,Z1553,Z3976,Z470⟩,⟨(R u7 Z723 7),(R u102 (R u101 Z1938 101) 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z914 u114 114),(R u126 Z2374 126),(R Z914 u114 114),(R Z914 u114 114)⟩⟩,⟨⟨(R Z163 u3 3),(R u57 (R u29 Z1242 29) 57),(R u126 Z3306 126),(R Z163 u3 3)⟩,⟨Z496,(R (R (R Z1632 u28 28) u64 64) u160 160),Z4067,Z496⟩,⟨Z771,(R u57 Z2067 57),Z771,Z771⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),Z2487,(R (R (R Z992 u28 28) u52 52) u148 148),(R (R (R Z992 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u71 Z321 71),Z1341,Z3384,(R u71 Z321 71)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u102 Z1751 102),(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨Z804,(R (R Z2168 u105 105) u122 122),Z804,Z804⟩,⟨Z1076,(R (R Z2642 u113 113) u123 123),Z1076,Z1076⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R u29 Z1503 29),Z3666,(R (R Z436 u89 89) u105 105)⟩,⟨(R u29 Z609 29),Z1858,(R u29 Z609 29),(R u29 Z609 29)⟩,⟨Z875,Z2258,Z875,Z875⟩,⟨(R u71 Z1165 71),(R u126 (R u102 Z2793 102) 126),(R u71 Z1165 71),(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1213,(R u57 Z2926 57),(R u65 Z66 65)⟩,⟨Z477,Z1559,(R (R Z3998 u63 63) u127 127),Z477⟩,⟨(R u71 Z739 71),Z2028,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z924,Z2389,Z924,Z924⟩⟩,⟨⟨Z184,Z1305,Z3318,Z184⟩,⟨Z509,Z1642,Z4136,Z509⟩,⟨Z778,(R u57 Z2080 57),Z778,Z778⟩,⟨Z997,(R u57 Z2499 57),Z997,Z997⟩⟩,⟨⟨(R u7 Z341 7),Z1384,Z3412,(R u7 Z341 7)⟩,⟨Z574,Z1773,Z574,Z574⟩,⟨Z809,(R (R (R Z2194 u44 44) u59 59) u171 171),Z809,Z809⟩,⟨Z1124,Z2680,Z1124,Z1124⟩⟩,⟨⟨Z446,Z1511,Z3756,Z446⟩,⟨Z659,Z1866,Z659,Z659⟩,⟨(R u50 Z880 50),Z2267,(R u50 Z880 50),(R u50 Z880 50)⟩,⟨(R u71 Z1174 71),(R (R Z2830 u39 39) u63 63),(R u71 Z1174 71),(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1220,(R u126 (R u125 Z3186 125) 126),(R u65 Z71 65)⟩,⟨Z481,Z1585,(R (R Z4016 u63 63) u127 127),Z481⟩,⟨(R u71 Z746 71),(R u102 Z2048 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z948,(R (R Z2457 u44 44) u176 176),Z948,Z948⟩⟩,⟨⟨(R Z190 u67 67),(R (R Z1313 u58 58) u154 154),Z3322,(R Z190 u67 67)⟩,⟨Z525,(R Z1655 u92 92),(R (R Z4152 u63 63) u127 127),Z525⟩,⟨Z794,(R (R (R Z2140 u44 44) u58 58) u170 170),Z794,Z794⟩,⟨(R Z1018 u92 92),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),(R Z1018 u92 92),(R Z1018 u92 92)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z1391 u89 89) u92 92) u123 123),Z3632,(R u71 Z368 71)⟩,⟨Z581,(R (R (R Z1813 u67 67) u97 97) u103 103),Z581,Z581⟩,⟨(R u65 Z843 65),(R Z2218 u105 105),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1129,(R (R Z2695 u114 114) u124 124),Z1129,Z1129⟩⟩,⟨⟨Z454,(R u126 Z1539 126),Z3824,Z454⟩,⟨(R Z678 u142 142),Z1870,(R Z678 u142 142),(R Z678 u142 142)⟩,⟨Z891,Z2329,Z891,Z891⟩,⟨Z1187,Z2859,Z1187,Z1187⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1805458 ok1805458)
