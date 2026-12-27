import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1723561 : Store4 := (node (node (node (node (node (node (lf 141839281831940) (lf 138550008840236) (lf 141839281831940) (lf 141839281831940)) (lf 10920688686960707141640) (lf 14027432081) (lf 1859763)) (node (lf 14027202705) (lf 106114751783085) (lf 68725987057693) (lf 3350935)) (node (lf 50031738724379) (lf 7010609527555859234970) (lf 15772475619) (lf 3440955)) (node (lf 106113677893785) (lf 869299194305118368) (lf 1941613) (lf 3391859))) (node (node (node (lf 13221568645) (lf 125356808634426) (lf 13221568645) (lf 13221568645)) (lf 102816082665643) (lf 12544200349672429731908) (lf 8389615707)) (node (lf 5704425491) (lf 417827) (lf 139103322218701) (lf 3326223)) (node (lf 88521223397517) (lf 864795044787617948) (lf 1062975421309026468) (lf 3457353)) (node (lf 15235063971) (lf 125908377182341) (lf 15906676941) (lf 3408255))) (node (node (node (lf 900812294652502148) (lf 139651399532616) (lf 900812294652502148) (lf 900812294652502148)) (lf 130303739076749) (lf 48933972287513) (lf 208915598884972)) (node (lf 1237015) (lf 20669825044) (lf 123160269373598) (lf 3326235)) (node (lf 6375596055) (lf 69823216705567) (lf 1071984270166769830) (lf 3359067)) (node (lf 6778363941) (lf 119311039013063) (lf 17114718439) (lf 92369446043676))) (node (node (node (lf 11678236816) (lf 126459138850916) (lf 11678236816) (lf 11678236816)) (lf 16040468655) (lf 14967087323) (lf 14093884496544902398014)) (node (lf 10330573015638421454856) (lf 12953526455) (lf 123709622460577) (lf 3457325)) (node (lf 53328528793625) (lf 140200551866543) (lf 15638241449) (lf 3539301)) (node (lf 30239724216359) (lf 14027432133) (lf 129757943038128) (lf 116559507521576)))) (node (node (node (node (lf 10872832132) (lf 116560447045686) (lf 10872832132) (lf 10872832132)) (lf 10920940892388331913224) (lf 1008921229187940496) (lf 8523800631)) (node (lf 3422724115) (lf 97318390276241) (lf 68725718491165) (lf 3482023)) (node (lf 102815008792731) (lf 9224218816401005428890) (lf 1876069) (lf 3375425)) (node (lf 106113677861009) (lf 1613893) (lf 68726792429645) (lf 3449251))) (node (node (node (lf 7231862348606289805445) (lf 1572928) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1053944579064422562) (lf 12544200349672429617172) (lf 8255135803)) (node (lf 5704458261) (lf 3691405331) (lf 121510330736797) (lf 3178773)) (node (lf 8117414157133615939732) (lf 35738356244527) (lf 57731273252903) (lf 3244363)) (node (lf 8338730055520019054755) (lf 21878079559) (lf 15906480301) (lf 85772107743256))) (node (node (node (lf 42334217805837) (lf 126458065109076) (lf 42334217805837) (lf 42334217805837)) (lf 8707709974640019669132) (lf 14564368537) (lf 139105067180221)) (node (lf 1252017190694215698) (lf 11437512784544503578646) (lf 53332690051153) (lf 3359011)) (node (lf 12819112095) (lf 106115691405495) (lf 57731273269289) (lf 3318163)) (node (lf 125905692565667) (lf 8560262142083443769480) (lf 16040960233) (lf 109961632350236))) (node (node (node (lf 3288473609) (lf 139654889193596) (lf 3288473609) (lf 3288473609)) (lf 12819226791) (lf 14698569883) (lf 140204511707358)) (node (lf 119309428007063) (lf 12953526441) (lf 1013431976446263456) (lf 3391797)) (node (lf 35736342732817) (lf 7084410014100092207262) (lf 1908905) (lf 3539303)) (node (lf 56628540203047) (lf 15906480325) (lf 974899) (lf 126455112319016)))) (node (node (node (node (lf 2483101701) (lf 126456051843126) (lf 2483101701) (lf 2483101701)) (lf 101716705222793) (lf 1522266157712302098) (lf 1900760)) (node (lf 10134659219) (lf 11879686289) (lf 139103322218715) (lf 3227913)) (node (lf 120409073868947) (lf 139101174472891) (lf 13134568226422340206628) (lf 3506497)) (node (lf 8265006124671624741008) (lf 55530236715013) (lf 13429720636300764741676) (lf 3391869))) (node (node (node (lf 22541666230281) (lf 138551351017536) (lf 22541666230281) (lf 22541666230281)) (lf 59926672416811) (lf 121510599237829) (lf 16980598971)) (node (lf 83418980732527781374738436) (lf 12282388627) (lf 1826911) (lf 3375385)) (node (lf 1302559) (lf 35738356211743) (lf 108203214782563847118798918) (lf 3178833)) (node (lf 3020202019) (lf 1646665) (lf 139104127393965) (lf 105563317338136))) (node (node (node (lf 95118293082253) (lf 1867876) (lf 95118293082253) (lf 95118293082253)) (lf 3288719399) (lf 1008925627771322520) (lf 1139548160517701820)) (node (lf 100066162565266) (lf 105015777091751) (lf 12986944728738332016672) (lf 3375401)) (node (lf 14966579355) (lf 106115691372719) (lf 128108608659625) (lf 3490145)) (node (lf 125905692565637) (lf 1925339) (lf 16040730801) (lf 125354795368476))) (node (node (lf 82209907429036952849055752) (lf 35737416622125) (lf 68725987057755) (lf 3162371)) (node (lf 6789122479188201341064) (lf 1531963) (lf 7181475939) (lf 3522869)) (node (lf 53330676293657) (lf 1441187619047604256) (lf 7449976939) (lf 3211631)) (node (lf 127005875314855) (lf 15906480269) (lf 811091) (lf 102266124582956)))) (node (node (node (node (lf 4630814725) (lf 109963645616186) (lf 4630814725) (lf 4630814725)) (lf 32438747504683) (lf 119860996235410) (lf 15571026104)) (node (lf 1220629) (lf 7084346957107568115856) (lf 139103053766813) (lf 3211535)) (node (lf 18143888236565) (lf 106115557073053) (lf 130307766132933) (lf 3162439)) (node (lf 2886000675) (lf 11953940561512800755716) (lf 139104127639781) (lf 3506557))) (node (node (node (lf 9740205143287027277828) (lf 123158724870216) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 103915728511147) (lf 990910679573102740) (lf 16846250171)) (node (lf 117108525670533) (lf 20669939748) (lf 1576329145188302878) (lf 3522841)) (node (lf 2080595991) (lf 34638576148527) (lf 131407143526567) (lf 3424597)) (node (lf 2751766533) (lf 99135754527523827993837576) (lf 1648378493627318318) (lf 125354526933016))) (node (node (node (lf 148437157003280) (lf 125359358771296) (lf 148437157003280) (lf 148437157003280)) (lf 7449468971) (lf 6241869851) (lf 69826975096895)) (node (lf 48930482233367) (lf 828762948696850582) (lf 123710025179345) (lf 3522857)) (node (lf 1318945) (lf 140200686117023) (lf 15638257865) (lf 3391845)) (node (lf 1026915284316102788) (lf 7315529805) (lf 130857723298000) (lf 94569274638376))) (node (node (lf 11879456905) (lf 35737416605713) (lf 53332555767885) (lf 3252619)) (node (lf 7969822190145161560200) (lf 11585104751532957909018) (lf 13060772241828668530722) (lf 3473719)) (node (lf 123705863954589) (lf 106115691421881) (lf 7449960491) (lf 3309935)) (node (lf 1035927981531652258) (lf 1513254010118275088) (lf 2056419) (lf 1409068))))) (node (node (node (node (node (lf 1204357) (lf 102266795671606) (lf 1204357) (lf 1204357)) (lf 10920940892388331929636) (lf 15101206729) (lf 1728691)) (node (lf 7674638256168252833928) (lf 11879702701) (lf 68725718556749) (lf 3416479)) (node (lf 10404224882845128286226) (lf 9224227824150620029098) (lf 15504007331) (lf 3522875)) (node (lf 106113677893777) (lf 869299194305052832) (lf 68726792478821) (lf 3539315))) (node (node (node (lf 13221601413) (lf 126456320278586) (lf 13221601413) (lf 13221601413)) (lf 102815948431523) (lf 12544200349672429731860) (lf 8389615675)) (node (lf 1946361877) (lf 417811) (lf 123709890863261) (lf 3457297)) (node (lf 121506840682651) (lf 1135012671898615964) (lf 1062977070777794724) (lf 3490121)) (node (lf 11476983971) (lf 954875284611965060) (lf 15906676909) (lf 3441023))) (node (node (node (lf 1155085) (lf 1736788) (lf 1155085) (lf 1155085)) (lf 6936768500368374268044) (lf 53332287234073) (lf 208915598884956)) (node (lf 17044108140563) (lf 1499191) (lf 139653010940062) (lf 3490077)) (node (lf 6375858207) (lf 69823216672815) (lf 1908841) (lf 3277149)) (node (lf 6778298373) (lf 119311039013061) (lf 17114718383) (lf 94568469331996))) (node (node (node (lf 1187857) (lf 138553766936676) (lf 1187857) (lf 1187857)) (lf 11745452199) (lf 16846135515) (lf 140204578824415)) (node (lf 10330573015638421438472) (lf 101717107875993) (lf 1013431976714764496) (lf 3178801)) (node (lf 53330676293663) (lf 140200551866527) (lf 15638241481) (lf 3359079)) (node (lf 56628003282983) (lf 14832771277) (lf 1007735) (lf 1376296)))) (node (node (node (node (lf 1089541) (lf 1490998) (lf 1089541) (lf 1089541)) (lf 101716168335525) (lf 1728595) (lf 7986798647)) (node (lf 1812127763) (lf 11879686313) (lf 105180088500219139439820828) (lf 3514795)) (node (lf 102814874558611) (lf 9224227823600260169882) (lf 59930162520101) (lf 3408193)) (node (lf 123708011454617) (lf 55530505183301) (lf 68726792429613) (lf 3187075))) (node (node (node (lf 1122313) (lf 123158187999296) (lf 1122313) (lf 1122313)) (lf 1417261) (lf 121510599237843) (lf 17114833147)) (node (lf 1946329093) (lf 3959840803) (lf 139103053717661) (lf 3211543)) (node (lf 8117414157133615939724) (lf 35738356244511) (lf 61029808365607) (lf 3260747)) (node (lf 1351717) (lf 1638599) (lf 139104127590605) (lf 92369177608216))) (node (node (node (lf 9887797112474236461060) (lf 138552693194836) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 8707709976289488437388) (lf 15101272265) (lf 139105000063196)) (node (lf 1252030385236402194) (lf 11437512780695877238806) (lf 53332690051105) (lf 3178789)) (node (lf 14966595743) (lf 106115691405487) (lf 57731139051561) (lf 3342687)) (node (lf 95119098552453) (lf 181426532859980) (lf 16040960209) (lf 116558702215196))) (node (node (lf 5435957257) (lf 16040452263) (lf 9224371956933029675162) (lf 140204511707326)) (node (lf 101715631349909) (lf 12953526425) (lf 1013430876934635680) (lf 3424565)) (node (lf 53330676293661) (lf 9371810785588483047582) (lf 15638012073) (lf 3178861)) (node (lf 10847144907794660253730) (lf 13758931085) (lf 1007715) (lf 138549740404776)))) (node (node (node (node (lf 4630585349) (lf 138550679928886) (lf 4630585349) (lf 4630585349)) (lf 8560118009301034123428) (lf 14698586323) (lf 1900728)) (node (lf 10403111059) (lf 12953460905) (lf 123709890977949) (lf 3178765)) (node (lf 981871590655615122) (lf 103916399599773) (lf 13134550210374361710628) (lf 3522881)) (node (lf 1335331) (lf 55531042086981) (lf 15906726117) (lf 3416479))) (node (node (node (lf 40133852274697) (lf 139650862661696) (lf 40133852274697) (lf 40133852274697)) (lf 11068532859376786292772) (lf 990910679573217476) (lf 17114816747)) (node (lf 86321931657363) (lf 12550824099) (lf 69825498701915) (lf 3408153)) (node (lf 2214846491) (lf 69823350956087) (lf 108203214782563847118798886) (lf 3227987)) (node (lf 6778298403) (lf 40136939708425) (lf 1957999) (lf 109961363914776))) (node (node (node (lf 112710479126669) (lf 1884262) (lf 112710479126669) (lf 112710479126669)) (lf 4228259887) (lf 1794139) (lf 139104060407996)) (node (lf 1253401) (lf 105015777091735) (lf 12986944727638820388896) (lf 3408169)) (node (lf 12819095703) (lf 106115691372703) (lf 1908967) (lf 3514795)) (node (lf 774711505958748292) (lf 15705260236) (lf 15906709713) (lf 126454307012636))) (node (node (lf 10805715085) (lf 35737416622121) (lf 68725718605909) (lf 3187075)) (node (lf 7969714099905612644488) (lf 34638576050203) (lf 6778806307) (lf 3359031)) (node (lf 53330676293649) (lf 175926223028272) (lf 7315742819) (lf 3244399)) (node (lf 127005875298467) (lf 8707854109071898083468) (lf 811059) (lf 105564659515436)))) (node (node (node (node (lf 78582687194285503361908741) (lf 116560715481146) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 32438613270563) (lf 1744981) (lf 2056315)) (node (lf 1677893651) (lf 1466419) (lf 123709890928845) (lf 3244303)) (node (lf 10478164982626875818004) (lf 139101174472877) (lf 1062977070778040516) (lf 3342663)) (node (lf 87650737709102135901454371) (lf 125907840344261) (lf 130307900350637) (lf 3539325))) (node (node (node (lf 110512261111941) (lf 125357748158536) (lf 110512261111941) (lf 110512261111941)) (lf 103915460059301) (lf 1777753) (lf 16846119099)) (node (lf 954848893111279762) (lf 20669939732) (lf 140202833862875) (lf 3195163)) (node (lf 4228112411) (lf 34638576148511) (lf 1071984270166999238) (lf 3473749)) (node (lf 6778331173) (lf 99135754527527676485877768) (lf 1648386740300103726) (lf 126454038577176))) (node (node (node (lf 1302673) (lf 126458870415456) (lf 1302673) (lf 1302673)) (lf 4228243495) (lf 6376087579) (lf 69826438225983)) (node (lf 10330320810210796666888) (lf 855785096552431766) (lf 123710025179297) (lf 3244331)) (node (lf 18144022470681) (lf 105015911309487) (lf 15638257833) (lf 3424613)) (node (lf 1368103) (lf 6241755205) (lf 130857723297968) (lf 100066832859176))) (node (node (lf 14026940553) (lf 35737416572945) (lf 68725987057749) (lf 3285391)) (node (lf 1269787) (lf 11585104749883086422042) (lf 15504023779) (lf 3522871)) (node (lf 106113677910169) (lf 106115557171377) (lf 16040960235) (lf 3342703)) (node (lf 1384489) (lf 1513262256791060496) (lf 2056403) (lf 123156845821996))))) (node (node (node (node (node (lf 1335429) (lf 105565330604086) (lf 1335429) (lf 1335429)) (lf 10920940888539839889416) (lf 14027399313) (lf 137454121795762)) (node (lf 1543675923) (lf 11879702697) (lf 51132995575837) (lf 3449251)) (node (lf 10404368998033204142098) (lf 9224227824150620029082) (lf 15772442787) (lf 3277119)) (node (lf 123705863938193) (lf 869299194036617376) (lf 59930565189677) (lf 3162487))) (node (node (node (lf 13221666949) (lf 109964048269376) (lf 13221666949) (lf 13221666949)) (lf 129205167038635) (lf 12544182333624451366932) (lf 8523833403)) (node (lf 46731190542357) (lf 3959873587) (lf 139103322218653) (lf 3358995)) (node (lf 6936696433977169445004) (lf 1564735) (lf 1892455) (lf 3162443)) (node (lf 15235080355) (lf 1026932878649892996) (lf 16980484301) (lf 3473791))) (node (node (node (lf 24740957921293) (lf 123159530176596) (lf 24740957921293) (lf 24740957921293)) (lf 8707655931444491223180) (lf 15101272277) (lf 1711436586065690716)) (node (lf 30238247673875) (lf 34638307581975) (lf 139652943790238) (lf 3522847)) (node (lf 86441664369572614550798358) (lf 69823216672799) (lf 57731273498697) (lf 3244383)) (node (lf 88255274378863047984037892) (lf 8560262142083443769540) (lf 140203773452463) (lf 100066027552796))) (node (node (node (lf 1140957193) (lf 139653278580836) (lf 1140957193) (lf 1140957193)) (lf 12819226795) (lf 14967070931) (lf 140204578693311)) (node (lf 119307280507029) (lf 12416639145) (lf 1013431976714764448) (lf 3309873)) (node (lf 35736342732825) (lf 140200551833775) (lf 15638241449) (lf 3408231)) (node (lf 56628540153895) (lf 15906513101) (lf 974947) (lf 123156577386536)))) (node (node (node (node (lf 872488965) (lf 123157516910646) (lf 872488965) (lf 872488965)) (lf 101716705222823) (lf 6107603027) (lf 1684415537855905846)) (node (lf 3422773267) (lf 106114751766673) (lf 105181121531399715726917660) (lf 3547567)) (node (lf 120409073885339) (lf 106115557187757) (lf 59930430971941) (lf 3440961)) (node (lf 123708011454609) (lf 55531042054213) (lf 59930162339885) (lf 3219847))) (node (node (node (lf 22541666164741) (lf 125357211287616) (lf 22541666164741) (lf 22541666164741)) (lf 26941055131685) (lf 119311307530437) (lf 16980599019)) (node (lf 5704491029) (lf 12550856883) (lf 139103053652125) (lf 3227927)) (node (lf 8117414155484147122316) (lf 69823350956091) (lf 61029808136231) (lf 3293515)) (node (lf 2751766563) (lf 15436677319) (lf 139104127590573) (lf 94568200896536))) (node (node (node (lf 9887797121271134789636) (lf 139652204838996) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1433647) (lf 15101272217) (lf 139105000063164)) (node (lf 100615985504407) (lf 11437512784544503480342) (lf 106389051217826615441096736) (lf 3227943)) (node (lf 10671579287) (lf 106115691405471) (lf 15638257893) (lf 3408225)) (node (lf 125905692598437) (lf 1794253) (lf 16040927441) (lf 1277980))) (node (node (lf 3288604689) (lf 16040583343) (lf 1810525) (lf 140204511576254)) (node (lf 119309428007061) (lf 12416524441) (lf 1859683) (lf 3473717)) (node (lf 35736342700049) (lf 1581121) (lf 15638012073) (lf 3309933)) (node (lf 10847144912193109418018) (lf 15906611405) (lf 1007699) (lf 139649252048936)))) (node (node (node (node (lf 4630618117) (lf 139650191573046) (lf 4630618117) (lf 4630618117)) (lf 8560118009301034123400) (lf 14295916691) (lf 1769656)) (node (lf 14161240211) (lf 11879653521) (lf 139103053766869) (lf 3244301)) (node (lf 981886983952621714) (lf 139100906021037) (lf 13134568224772871192612) (lf 3547567)) (node (lf 2617548835) (lf 55531042021381) (lf 16980484331) (lf 3441021))) (node (node (node (lf 40134926016521) (lf 116561655005256) (lf 40134926016521) (lf 40134926016521)) (lf 11068532859376786243596) (lf 990910679573217428) (lf 17114816731)) (node (lf 117108525670547) (lf 12550824083) (lf 69825498701855) (lf 3424537)) (node (lf 2214846487) (lf 69823350956079) (lf 108203214755541699262988326) (lf 3375445)) (node (lf 3020234789) (lf 57729259986953) (lf 69826438324327) (lf 116558433779736))) (node (node (node (lf 95118293049477) (lf 2064508) (lf 95118293049477) (lf 95118293049477)) (lf 7449485359) (lf 6376104027) (lf 2089087)) (node (lf 13745439023113) (lf 855785096552530086) (lf 123710025212121) (lf 3424553)) (node (lf 14966579351) (lf 140200686117047) (lf 15638257865) (lf 3228003)) (node (lf 1026915284316102818) (lf 1679437) (lf 15906709681) (lf 138548935098396))) (node (node (lf 14026940557) (lf 35737416605737) (lf 51133398294557) (lf 3195139)) (node (lf 7969822190145161576596) (lf 11584834533905444192282) (lf 7181492323) (lf 3408183)) (node (lf 87046200935750735069642768) (lf 175926223028256) (lf 7315742763) (lf 3260783)) (node (lf 819750800968704162) (lf 1712209) (lf 679987) (lf 109962706092076)))) (node (node (node (node (lf 10000343173) (lf 1523770) (lf 10000343173) (lf 10000343173)) (lf 58827831877675) (lf 51132995625029) (lf 8523849851)) (node (lf 46730922074131) (lf 450611) (lf 139103322218709) (lf 3260687)) (node (lf 10478164982626875768844) (lf 139101174472861) (lf 1062977070778040484) (lf 3408201)) (node (lf 11208532131) (lf 125908377247941) (lf 139104127639725) (lf 3359103))) (node (node (node (lf 756688309946753156) (lf 126457259802696) (lf 756688309946753156) (lf 756688309946753156)) (lf 130303739125925) (lf 53332287332425) (lf 2072701)) (node (lf 954846693886673028) (lf 169328146415636) (lf 140202833862815) (lf 3244315)) (node (lf 6375596059) (lf 69823216705591) (lf 1071984270166999206) (lf 3490133)) (node (lf 55528088969221) (lf 99135754527527676485861384) (lf 16040943847) (lf 138548666662936))) (node (node (node (lf 1433745) (lf 138553498501216) (lf 1433745) (lf 1433745)) (lf 7449468967) (lf 8255135771) (lf 14093884496544902529118)) (node (lf 10330573015638421454868) (lf 855784546461073558) (lf 123709890961617) (lf 3260715)) (node (lf 35736342749213) (lf 105015911309471) (lf 1908965) (lf 3457381)) (node (lf 30239321546787) (lf 7315497029) (lf 130857723101360) (lf 105564391079976))) (node (node (lf 11879587985) (lf 11215841098488869093392) (lf 53332555767837) (lf 3293443)) (node (lf 32437673631771) (lf 105015911211163) (lf 15772459235) (lf 3359035)) (node (lf 123708011454623) (lf 106115557171361) (lf 16040943787) (lf 3482023)) (node (lf 26940786663461) (lf 14027432137) (lf 2056371) (lf 125355869110316))))) (node (node (node (node (node (lf 1335443) (lf 109963377180726) (lf 1335443) (lf 1335443)) (lf 10920940892388331929608) (lf 15101206673) (lf 8523800679)) (node (lf 1812111379) (lf 12953460911) (lf 68725718556701) (lf 3457285)) (node (lf 10404369013426501148690) (lf 9224227824150619963546) (lf 1053968771944571042) (lf 3350935)) (node (lf 123708011454621) (lf 869298094524989600) (lf 68726792478765) (lf 3252619))) (node (node (node (lf 13221798021) (lf 116561118134336) (lf 13221798021) (lf 13221798021)) (lf 1053937981860438178) (lf 12544200348022960848916) (lf 8255266875)) (node (lf 1677893637) (lf 3691405347) (lf 139103053717709) (lf 3490067)) (node (lf 8117288054694580748428) (lf 35738356244535) (lf 61029942616103) (lf 3195211)) (node (lf 15235113123) (lf 1026937276964839556) (lf 16980484269) (lf 3539327))) (node (node (node (lf 24740957888517) (lf 125358553464916) (lf 24740957888517) (lf 24740957888517)) (lf 8707709976289488486540) (lf 14564368585) (lf 208915598770268)) (node (lf 30238650343447) (lf 11437512784544503578662) (lf 1843297) (lf 3178785)) (node (lf 10805829783) (lf 96114251522628260181950494) (lf 57731273498665) (lf 3277151)) (node (lf 95119098552483) (lf 8560226109437932765320) (lf 1144045712696983726) (lf 102265050841116))) (node (node (node (lf 2214731785) (lf 138553901154406) (lf 2214731785) (lf 2214731785)) (lf 16040452267) (lf 14967070875) (lf 140203773386943)) (node (lf 119307817394327) (lf 12416639129) (lf 1013431976714698912) (lf 3375413)) (node (lf 53328528777241) (lf 140200551833759) (lf 1908937) (lf 3457383)) (node (lf 56628540137507) (lf 14832738501) (lf 974931) (lf 125355600674856)))) (node (node (node (node (lf 1409359877) (lf 125356540198966) (lf 1409359877) (lf 1409359877)) (lf 101716168319113) (lf 5704933395) (lf 15638143161)) (node (lf 82814444134824463330082835) (lf 12953460909) (lf 123709890978005) (lf 3383707)) (node (lf 102815008776339) (lf 106115557187741) (lf 13134568226422340206660) (lf 3473729)) (node (lf 8264866511433774596240) (lf 46734143692805) (lf 68726792233005) (lf 3375485))) (node (node (node (lf 40133852209157) (lf 126456722931776) (lf 40133852209157) (lf 40133852209157)) (lf 26941055131661) (lf 121510330785989) (lf 16980599003)) (node (lf 5704425477) (lf 12282388643) (lf 8265136760400524181660) (lf 3277079)) (node (lf 8117414157133615890572) (lf 35738356211759) (lf 65427854647335) (lf 3342667)) (node (lf 55528088969251) (lf 1884359) (lf 130307497500845) (lf 100065759117336))) (node (node (node (lf 95117487743109) (lf 1835104) (lf 95117487743109) (lf 95117487743109)) (lf 3288719403) (lf 14564270233) (lf 139104999932092)) (node (lf 86871620378770) (lf 101717107957927) (lf 12986944728738600517664) (lf 3326247)) (node (lf 12819095707) (lf 140200686117051) (lf 15638257893) (lf 3440993)) (node (lf 125905424130181) (lf 1925325) (lf 16040927409) (lf 123155772080156))) (node (node (lf 5436219409) (lf 1450033) (lf 53332555817045) (lf 140203706269886)) (node (lf 101715631349897) (lf 864792845495894168) (lf 6913040483) (lf 3506485)) (node (lf 53328528744465) (lf 35738356162593) (lf 1925227) (lf 3162479)) (node (lf 127005338443943) (lf 14832738445) (lf 1007667) (lf 100067101294636)))) (node (node (node (node (lf 2483200005) (lf 105565599039546) (lf 2483200005) (lf 2483200005)) (lf 8560118009301034107016) (lf 14698569875) (lf 15571026104)) (node (lf 7748434236364146507923) (lf 12953460881) (lf 121510733455517) (lf 3162383)) (node (lf 1286173) (lf 139100906021021) (lf 13134568226422339960868) (lf 3178821)) (node (lf 2885984291) (lf 11953868503918762827780) (lf 15906726061) (lf 3473789))) (node (node (node (lf 40134926082057) (lf 1638472) (lf 40134926082057) (lf 40134926082057)) (lf 97318390292645) (lf 990909030104334484) (lf 17114816699)) (node (lf 117108525703317) (lf 169328146415636) (lf 1576312652513886238) (lf 3490073)) (node (lf 6375612447) (lf 69823350956063) (lf 108203214782563297027211302) (lf 3391829)) (node (lf 55528357437477) (lf 99135164195684672269221896) (lf 69826438291503) (lf 1245208))) (node (node (node (lf 112711552966797) (lf 2080894) (lf 112711552966797) (lf 112711552966797)) (lf 3154468903) (lf 6241869907) (lf 69827243663455)) (node (lf 18143619768329) (lf 855785096552530070) (lf 123710025212065) (lf 3457321)) (node (lf 14966841503) (lf 140200686117039) (lf 15638257833) (lf 3375461)) (node (lf 1026913085091496068) (lf 6241787981) (lf 15638077617) (lf 139648446742556))) (node (node (lf 10805715081) (lf 26941055115281) (lf 68725718605853) (lf 3227907)) (node (lf 7969822190145161576584) (lf 11585104751532957909034) (lf 6913024035) (lf 3424567)) (node (lf 106113677910173) (lf 175926222913568) (lf 7449960547) (lf 3285391)) (node (lf 1035923583082487970) (lf 53331750363153) (lf 13651140118577370775602) (lf 116559775957036)))) (node (node (node (node (lf 11074084997) (lf 123157785346106) (lf 11074084997) (lf 11074084997)) (lf 10994736874783114616866) (lf 46734814781461) (lf 8389615723)) (node (lf 1946329107) (lf 483379) (lf 123709890928797) (lf 3293455)) (node (lf 88521223397525) (lf 139100905906333) (lf 1044961022799544484) (lf 3424585)) (node (lf 11476967587) (lf 117111747289221) (lf 16980484325) (lf 3383707))) (node (node (node (lf 900812294115631236) (lf 138551887888456) (lf 900812294115631236) (lf 900812294115631236)) (lf 103915728511141) (lf 53332287332377) (lf 1711436586065690716)) (node (lf 954848893111279748) (lf 169328146415636) (lf 140202699612319) (lf 3277083)) (node (lf 4228112407) (lf 69823216705583) (lf 1044962122311188646) (lf 3539285)) (node (lf 3020201989) (lf 119310502125765) (lf 17114718443) (lf 139648178307096))) (node (node (node (lf 1433759) (lf 139653010145376) (lf 1433759) (lf 1433759)) (lf 12819243183) (lf 104576584825608357357961242) (lf 14093884496544902529086)) (node (lf 10330573011789929414664) (lf 106115288719513) (lf 123709890961569) (lf 3309867)) (node (lf 35736342749209) (lf 140200551866551) (lf 15638241481) (lf 3506533)) (node (lf 56627600613411) (lf 7315628109) (lf 130857454665904) (lf 109962437656616))) (node (node (lf 14027071633) (lf 97318524526761) (lf 68725987057741) (lf 3326211)) (node (lf 32437539397651) (lf 138001528610971) (lf 15369789603) (lf 3391803)) (node (lf 88521223381137) (lf 869299194305118384) (lf 9224444023324234498218) (lf 3359091)) (node (lf 57727649128457) (lf 15101206733) (lf 1859795) (lf 126455380754476))))))
set_option maxRecDepth 524288 in
private def p1723561 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa744c54a2380a20492510c5a90bb9287e1868a1d869e0e0a50dc5550b82177a50cc2bd0dae080a50bc9870dae0af220fc5f1083e144a375c61d0dd528562ef85e107da284e2bd83d2942316cc32f4a0f87ce0f8c1e24a0d86a60d440304a0b838206d43f34a09853a2322503c36506ce0182502c6430bda1082501c5e70845157e2af851a940317a42f389f293ff1bac15d496f89f627d2375c6eb12de190a4fec4fb09fa171a2bec57d044d27ee0e38223048527e614f82be93ef1874330412f80a205fc09746718f1619c400046918f0e1a424fac5c10a7527ce15d89f1919a108a4f7c5690c3127b6240864293d7028c4ef472f8e5e0f2a4f4c2bb11a2036a4f3c43f0152277a4f2c5a30a45278e0ed82dc93c303844c7837693bf038c46882ba93bb0c9416e49db8eba14424ecc4f509ee21e24ebc47b084527562b3844b0c31274e2f6842293a3031c4e7c0c5112527360dd89cb853a0af24dac38d1369272615e890b8bea108a36bc90b0dad1916322895d92ba108a48cc28d050201823aec9190eb9267622286148d73110c4ce46b58f121ad20a5c14b09891a3634686b88d331a6402c471d90e21c724e3c29f03760adc379c8d101c51a3e379868f0e120dd24e2c3e10bc1228e17588a293870bb445145598ab218424e0c44f0c291a2634486d6937f0ff42f049bd83e20b524ddc89904111b563c486d49373153428e489991321b52394c7290795233e0b283748e6f233c39b49b78eb21b4a4dac4ef0a1d26ce05489b1887e05c406e49af8a2617c421249ab887a26aa4d6c3ff09d526ae1c6842893530c74329499d82ce26724d3c62b10ad269622589a38ac618424d0c55d0a39267e220899d806e038a4cdc2e71333113430a4997815210924cac5b10ca51cae3a1867b879619ec395499380ae092a4c8c1e106720b1a35bc7530d6d21f62fc84fd10fa192a4c7c8990d69263614f88c89317182c0f282c6931314442f58640930f151c0f2820291af17bc2f488d6930b07942a48204928725b432683e712851c162ae86128d5305c4455864083b302a416041d583aa00140ec434780b20d1c34e87770e0902c600080b10ce21e2c35445018b7a140429d498386660dca4c0c8b512e125fe44e878e850b0a1403045278a4e197a4bec59312f713f428d49798bf219aa4bbc62b124525d614b828700c11c9620280608ce719cc39283ca92e71e3433a49718c3a19024b7c7890f2925b6329864f12d716542d2894092d302a422082bb0bea10924b3c62505ed25962f485ef0cc1258e2f585ef12c3144c4afc88f057125763ca87398f121ce24adc609067a0b224acc5ef0c85255e361806112ab04241ae83048d870884361495385d618524a8c72707951b0e1ad83028d171a2c361473d8e7a1a2c37782c0929f0d841b18060929b167c416494b84460c224a4c6310c6e21a2488c34b122109fe13f8060928f0c5c327418186be0b5a078c18101e125162b38610928718b44a0c62f07a524fe18e864e927b0d5c1ac8060842f08540ce821692770d2416b4939919a109249bc8cd057d24d615a82b3001124ce289875d0d121bb4160493189f6146a471c3770dd323fc16046838dd21a0c471492f8b3e1472496c28b0b4e1782495c28b042d24a61b382d6924f0fa41f3864a924b112c30849238b8219aa490c62b0c95247e31b830a923b18742c586409237188c32149198efa1e5a48bc3550cd5245615e8913911e144a488c34d00c1243e3ae877d0e75243612f814900c1242e34486ec8dc31df437047598f261d62484c5a70c99241e2438644920b1aac35dc78d0d75240e2d6864c92030dc415b88ff90e21c2a47ec403079123ee20184ea8eb71e243ad46dd8d7e1ddc36e48f98c5619a2295c52b0cbd235e46b837291ef153c30848f5913a1b420a8c151022523ce02c83cb0d321e3439348f18bfe10b428f48ef893e10d2476c55d0c2123ae255864e91d318ac32648e78a9e184a455c8ab06ed239638887518ea61d423c8c4cf0f221e4c3a648e38e160dda46bc65f0f3b235c3ce46fb8d1a1bea470c47d02d6133a46fc79f0f3923763d186f78f121bda46dc4130c0923660f2853291af1e7c38448d58b460a4412580750bc11bc634686f091a7172c27348d18dd2233e3c986b2919b22cc37748cb85d6184a3bfc77f0bed1a86028824a8d03016434086a0919306d415c48c783820ae2462c7df11870ba444d48c18aba168c28e48bf853a0b1a45ec29f117706ec15c48b982e20dd245bc29f0c8a0aec45ac6850f2922ce345873c91630a7c15d419f8496091c0cf8228915f22ac1ba48ad82e20dd432188ab8e1622a63c98790914f21b445048a585ce228e22486149143101c27347578c1613bc0db81e50a2214cc3ab87638f3e1d8a44fc60b04ea07941b882c70e1222763cf86f2913715a430948998f121c3244bc11d0236225602380ff01fa224e00080590cea1e3434c4679800219de33c867691231444447c6ed111b1df43ae488b853e0ae2444c29d0571221e14e82ba8e271a343894885892a220e25383d291030d541af832090ff1e4c39b487d892212841e9487b80b601741b4487980020f2c33b87870e5121de24e864a8d0b1a1437548758c461902439c407052a177a438c7930dd121be18982fd048d21b60c2817900c121ae24c84ad07a5) (ReplayFast.packedGroup 6 0x152c430892310c92946528826f14ad29664e283d294af167c2f0864b0bf218b4317851b07c20f4a52ac78507a6294e1ff85e094a3207405488b110e21c2c1b9832d149f269c526c59f0c951a0e34188210376238a525c1d9148f1b5c1044a43888220da341c6831161280e47f8374939f1a8c37649b9836a238a42fc335066e19f2419c4ef0a8e14423ebc1b70a211ea606080de81230244067478582e205943e74757887e029423e84228e3321440db87f887e313ec4dc43bf877e146a19cc0a1015e21e2179c38d0a250ade23784790e5d006e00d885484ef152c1c689ae845f21c44c6401b803620720b7c76705790406018816f01c5006e3d487b702020c9419e89a70c96160400d8827109a29043fb866b0b66167c2e088470eae212200dc33d134e192c327833906760c9415280a914761b9c376822f06361fe40da8277056e269c327864b04ee269c32585810dc2011444e82a505e6182c0f282cb00360bd610d84f70335006e344801b0c22273c2a1802d04090bce4d388571246214a15bc1b5054a28ec37788b30d161adc37386fd015210fc0b3847d13ce037408d8423005a00c416282f505e617c40cd4277863a16044d387d70b3e19ac3e887190b661d5a047c40f018a023a117c2c305de20cc33585c90c2504061528a4707e2269c327831b020221343fb81b5056e1bd44c58a43109104064d3864b0b02193c18e831b054a02a451d86e70dda227437e86e113161fe40da87850e320404501822f0bc61dbc45f81dd0036011613b80450469006e06380c50036011c4e8422f8dc20be417b80fd01fe086c42f8277045e006e427844b106e19f401b8679071e006a501c9a70c96184450188958f16216a42fc581046a011444a4101947602a40b3847d02011c663eb8a430fa50fc638c8842856f21c435382b707e2028c3e547198c4a18241528a4114761b9c377889d0dfa237c35b88b30cc2197c3fc8609117e07844ad80c7018a0a944c586250caa259c17c821d0b721c6422d87470d7e12dc42f8104949316941e9485f887e131c0b3885e948f0b0c41382ef054a28ec373889d1316263c4174a45881e108a44bc8dd0cbd0406377868b0dce1bf408d811d01fa040402280490d02225c397821b0c4e0bda521c5530b82184c1bc866a87e30c74329864f0c3618b431782f901f604ac1f883d294830c6c3c947a990aa1ea440e47ad934e169c32547a9853a0c9c3d487ad148228ec46487f694830c9c438870b147f247c3fc47ad8f5a28f648f8a338e1621c446447a985860db4177829d0f521b7c5198a3b0f96028c15d4a3b81520aea519c32710e21c2c46787cc8dbb041436e821e8f530c9c14e87b50dbe1ea405682bb0dce22744c587bb931e1eea3bcc0590ef216e236fc31f0f2500062bc80010dbe087a501c5d309d5263e2a9861292af041448280c892a309d41b982f90d4e1c2a48fc27506e5217e05280e301ba00b4018885f08fa121450182c690bf217c24287868f3f0bbc30a47938c9e194c316862f0b620f4a242c1e103ba274217ac9d106720bd222ec54f09f6147c28e83e907450bd606280a5054a19fc4e8821905ea0bdc22e85ed0c4e108c242872e8f1b263c071478b8aa618423c4c1b704111e1e30482c68f0b0a940f08219058e178c17b40d1829a024c06847838bf610d23c0c40709d51df620385e08eef0c4c3504775844628cc1e9476f853a1b2c15d876790e21bd2235c63b08d51d5627e86048ea70ab41af891e8e930a8415186788e8318ec338830486bb04241ae830085030c34140828d1222018408483008e670acc184472d8c0610da391c7c103761f42365c29d059119c60888008838b19c433c86cb0e5216240e247218b2e0f4a38fc22507a51c1e18989568cff1c1c33f46cf8e0e1b3a360c7070d810f2e3a483ca80b31d2402c40018e92000238cc7770ee913e63c384f888231e1c20846cd8f0e1b32356c7870d591c563c689508ceb1e3433a460d8f161832343c78b0d0d1bfe3c5876e8db31e2c38c41458e2a0512364c7150db11b163c4871e8d371e4c34d46a78f261bfa34bc7530d2d1a963a9872280e31df4038401b8efa006a351c77d0ecd1a7e3be872088bf1e7c22f419b8f3e066a047c79f011d18363c2860c8bef1e0c2fb469b8f0217da27cc75509f1117e3a0845e88231ccc20843cb8e5a0f2a0cdc6c9033505163628144811f1a9404746978d4e023a038c6a300e1016634f80588d0f1a5c02c467d8d36016200dc6870035000633e80008cff19fc0004a1d947628724abc2ad12ad1d5e2a3875694770a3c50f46c3855a1b0a4adc2a512b515f6133857c94730d541c24a3789de14ca4b9c9d30c851a7634e80588d5700044b986aa93ff121c4ff4a3585460a840dc86788ceb19d4000490d83ca0812381c7150e051bf63cf86fc80fb01f4486477f8f3e1dfa141c29105060182519c63906051af60828677800219dc35e4727879616e4393878d0ee1118e23184610cd9242e48582ba94630fb41f7824692bb25743214a2f855a0c4c31c8225060528b62df866a94530f8c1f685dc943b0c3c5148a1c9457107c2104a298c6e0d3c187828712ea04241808305056615f43354a278b82176a363c0590d2e1e2c36349ff815a27fa4bcc61d0c851a763bb869c860f17044bc89f486030c1c2fe8300944b)) (q (ReplayFast.packedGroup 6 0x2a563bf86e6952718b41e949438b3e19344a185f90a352a462d583d2951f13ec29f49bb93760dda497c561125d2a36198893982c60dd2466c8cd05751e360b889e684d709a4135866a8023029c471837700221e32009c0a70026038c359887110fe0af400c8996802700440098938852b0ad40858304850b0a5414243ad8c22154c2b383ac95170b8430a4a89853a0ccc1644a8790e221fc4b4493b855a24ea52dc1b914b501260dd80490be617c449cc93905792a160ac84e4809306ec0244a69804a0e924d6c49b135916162c28a6895070a9c154867494430a442008a20915722ac3234a81919206d43768689130929fe1478a7d86320e0a53bc7d70b161e5e44687970c810efe27d83bf12dd010e21e847b0c861e543ad87390f1e0e342a589ab14ee056c21085890b0617d42f3840f083e1cbc02181bd0cfd29ee0ef88b512351f5e2c587d694f314fc29d826b03e91cde39b80de94ef0e342a5850f0be2108253ac403089613aa539c2f9011629b617b82f90aea0414360872e933f02940b2899e82b710342398a6d0c8503f607e815b023529c61708355070129be21f89d6915b11ec4564a6d8f2a1ce421046a1851a1a82535c40f0849298e3958a6294d313c43eb4a6784aa1c9a4c8c2a513210cee15280c7067529962df86330cd1298e53088f302be0cdc1ba4a6184e60cd41b94a5f84f623ca52dc699035a19d252cc0cb01c11db6152898a879716441e5876c8e5709ec0b6837689171cac24549e386aa0b5a4e3c13905f127161638485059126fe0b6867c92db00b40de820892a317b4313862907b61cba19dc33b059125062cf87fc91f7167c3e848cf81820b5a412c34506861a62411c7490e51206615082a303722062410c32513c5206633c885e902f00c40b680e28f5b05ac1ba475f87b61aaa366c32d123d0f6e21183db08491aae33d874309191a5e139832906e51a0e0af814101b9157e20783418d56032a08ec6870d321c5c33a840f084610941ed8398808f189425a8046808706bc279841f0efd002e00587e2805304742148043071200a2118c0a9135d08be26384508017002c42a41ed8ace29520efc29f14750456385837281f71b340f640bd881a11bc21140478682198200dc39b0abd002e00d800b10361ed4404829f008e209c52a8a4105c2150c3fb81b50e0a159c2a98847106a212415c803709de1b9c37686fd0d122234104851104de160411883850c960c9430d82f6808f206c14f87b5008e211c05e81bb018723fc15c40bd817a1fdc13a891f06ee0c941968171134e2134422864b0cda16542d284bb07a502f63c985a7063e192c3e589a7065a233a023c36d10360a7c2ae859f0ca6192c2fc861b0c5a18bc4d3851d0a360cb401380470fee0c840e98951000e0f4c07d80bd07d6049a023c23f14b1011611786d28017006c3db86830f5a0114023800b0aba1c62005c5430152002c40182e10ace15742a9861510322084411843b071a13bc024c5130ec21d7c37888b3057a17d44cb400b8ace0a7c51d86e70dfa1bbc35b86ed0d12157444688b30a8602a4024826f018600dc220899f14b6081406f806d101e076c12880c1026a0b842a982d905b61a641c38a3910c20ac41578325063a21940ef800900161f42061c26f053e150c3fa883b100e154c170883d070a28e4277832510821444118896680930a7c51d86ed111a1a2437386fd0de21bbc2a180a90412286401680370062076c3fa883b100e154c170883d09de144c28883930b02194c325831d0bfa186c4d387c905aa181c19285f705ee1034061400b8c4a002c17c80ff0ce9011e05488170fe626340da85670aba1bbc37688250d2e20b2022c7ad0152297c0da81d90dce1bbc37686fd11661b84446811510522954401880f12da296c18e8a5d0f8a23ec0248581008a011c4a085110a2e17ac27884f307261ca41ca829f0cf2030c07f82fa9283151c0ff88110f1610ec22589c702ce2032024c96d0c9618b4309894106f626fa023c1b503b21bb437086ef008a08d41198049008e030a47dc40d08ea1d5c211880d087623ea14cc2350466012c10e86730d25045608a896d0b3e192c2fc862d0c26146c4a0837b138904562cf86530c960c842fc862d0c5e147428d8941004e0fac1f081d30bb217840038261053202f402d8115024d1a5e22088b3111a09da1a9c2e1070e0e041a98918818702a414f821b04320874394872f0cf21a0420780ff01861a5a52fc7f314aa1fba52ec825100e295617086128f5b1e4c18d88288d0702a434187ad0aba1c640ec86ef0dda22cc4468a5504ea1ff42b387f514b7110413b4a558aba1c640ec86ed0d12150c10480370ace20da3d6c0a90aba1eb42d3864b134e26bc410856703762064528c1d911a2267a4d7c8b1065a280a3d6c543015205942d38653063e1f44391856703b21f2437786ed08820e34459888d135d1a0e341826f04ea1fe452880a914aa1eb441085a70376192c2f081d90c5a18bc37783d30d6e0ff44cf88188f5b02a445888710e160dd419687ac94ab169c329864b063e18b43178a5492470ffc1e9468394a202a434181711246208440f81bb0c22112c0ec88190dda00dc2a586890411248e05488b10dda21c4344870b06e60c9419689a70c96169c308892314af112c42749238e3220dc01b82090a92) (ReplayFast.packedGroup 6 0x264a00fc22303ae007c0044b4789022c5c08d401f84420184112801f07a50a6e42681bb064a1b1c3858b030e5609bc13982750fee0a6c3428795161e190432185810b12120423887cb11e604c4195833110362024156863706260c143838295060604343bb82230e3e007c004429b909a06ec19280d311760b0444582b910122c5c40d834705361f2c31b813106260c14383829506060434111871f001216a44c9801f8802007a56dc61d161e25c43218589159f11c447946c790e222a416082b9159e2cca2e2c1b9035a19e20fac5410a7617e428189170b8a07d20bac6c702e92a2619283270cda18dc40e478992ca262a0dec54b0f1106be0f2860b006e06bc0de4535837613bc14e860b03ca0b2c37a86f90eb21a243518adb0a250a9e2a382a6859b182454442a789de182c0f289cd139e14d20dec1e50c1600dc37d86c913160b344c28207054e06f413d827313a12d162d48720968704340964b41889a2cfe17689ee967b184430a856905dd11ae086846a967717fc28d4261934e1254325409d8b420982047c09d011d2c2631a83d295b7152456d4a81853a2a023aec5450eb92abe18c8aae94e30c6453843bf8a9a0efa577c1fb00151dd6159877485eb16a458442ab8ace2bba0adc62102b50aa615582f4811f0aa404741118c7604424dac5451369006e2d0801a8d430c6435049318b3e24c24a0c5a712812ce60b9867c951f068c0fb416f853a02a40b782ca8e83118426246d78dae0ae2347c225061108f62ce864c84771a3c45f4237916a191a113c3910386144a027c4ef0a8a144200fc04f0006009c00f823b046e08f4182808307e6048c089411182220ad4003800307a21d0411383088aa315445474b37861a2072269c22904890bce2a284ef05e50fde1fb817309a52cd6189810b02592cce5878ade9643178459085de966318dc1af866a965f10643024b2d83820afa595c3190ff12ca62f18640964f055c260475d88f61d744da4a0590fe22a4502475d8eba191a592c5810a35053601583c68127024c0a643e98c0e0cd42db865e874f0e9c1f485e084cb11b4327422784ca089a591c3570b8619aa590c57b0b8d2c7e21f884e849f05cc1b782f7032e093c4494b1d8d3a1afc47981050c4e0be258dc171162505360a680ce81ef029c01780e281eb12ec31a866c807f00fc07b401d81ea007407b4b1980420e9a4b9c6ef0d0a22cc3ca89729407280c16040498882152c02441d78006001c0eb4b17815a028c3da49ed8c3a27b258aca4d08da27ca589c0370886038a0d4c26504d206a2588c9d30c7d2c3e30f85830c81276e4ed891c95c311dc57045c58b8a0d5c3354933886a10cc04c83891265050e12984d3099e01bc0a1867c84a30954128853293bb03044ee409f813e0aea586c2b90be6144a585c1b30cf124c62a689308a2f06ec28b4b0583062c12584c28b13252c160bb80608e4b286c54d872492df15344b74a9b8b8219a40ab866a81ab035406b8a9b06e91b8e19783310d021a1c3718b0508e211fc397827d160f187c2c38640960b1a1c37186430c8e187c31088f30b1e09f2581c17106ed2c0623d843f13e12bfe3ae897095fb111457d479d93ee1e7445c4afb8ad2184257cc47108fe1c5257bc28f0b46146c28e85e103a20f841d14af5871210ca579c55315d52bc60b8843f08f6133a577c44b08060f141e48021007a01dc03c8a7509d2118450a4aed85de184a575c5c1060e27d42a0850304d207d2541c4450f3d06be198832f0df61b241028207037a06bc13d89d10d322a0c1654ae98f461e6c3214ae783ca0ccc304861d053a22fc3d186f50f361e9c43886410c86197c4fb88bb11920f7c2da845507951c9e39386850e1a29823d1c29d0e261bc437d87a306e5225e304853f0a76076c2d98897117d185e2b2861695cb156c30b4ae385da2b02570c6210c852b7e321864107be11c439447a3858e07f415c46f78c12187414e86f7058e07f415c86e70d0a237c3ca8ade8def187437a86f711521e8c56fc643099627da56ec58107e12b6e30581e5130a0ecc29a4ad98a9606ec1c6896300852b5e13d817306ed2b5605181650de71bcc1604ad385ca226a568c2c105722b3e0538748959b111c4a24acb8d3219f433a874901360aea564c355070a2b1e1aa89750b9e24a648b866f0bfa05544944ac58cde18d42604aaf830605dc5068aae95870b94560c5650c252afe1728a9c93e302a44f8879b0f2a1bc439c890a93e302a44ac8643147617b44f84abd8376145c4b1879695770cd419b88f28f231e443214ab98de20ae255bc55b0a8128d615d8a3505812ad642f8374924b159c4924ab392e20ccc4574ab189de29da538c2e114e20d540bb8aaf92320dfa556c5f90a39284646f8a1095572a6c45c48e591ca134254fca9f0a351a4e343869300952aa61c88748954f125421a48d181462342552c5f10a2929460548a5084c3157428d83e10bc2176413085c6954715744a1483381461ae23f8c1bb106511be2b387f0867311bc23c8338954314fc0ce8a78953f009c1d14a9d8ab6184a54dc8ff057522ee14e88ba9527111c2ac47f1889e18423c9c7930fe101261c6804891a30b0446886b8817f194c3268499095a2a4a05dc0bb000602fa54cc1bb0a252a5e22286108edf02a43b7490f921e1082024c0a90091))) (q (q (ReplayFast.packedGroup 6 0xe843914aff87f2257c31581710d0a1c341ba83250cd6220e308862b0b7e1724325826111052b7653485999016182c2cc4a69888a213a391c42f0a321c8a531c64b10ee12ac3c245998c22156c42945198c560c7c475442f94161c643ec43a18c5614644428599085e13f43aa8521055e0ac41d08008885f17fc21785208a3310e428c864a94b310c4291495f87f2215a448c891057102e605c839f0871249e220895e886b2c3c0d981c481f30c5c07c40258866009421a4607886610d44938a6887f31824405860714b20fe43f485690c0e29641fc87e905ca184a52ccabf07f21f8a4afc95f0d2128ce21f84411071285e03d808104291bae37582b88e3b17a428d851d071206ac1de871d057127260d58adc920b272443143f987f224144144a11815211ec50049058c0e241442949eb8ace1862482c609120927260dd85e70bd202a402482bd107e20e437788b314dd262641b88431247012442849059016154c52a45bd8116041448280ca87f3181c1fc8852884b05944f543f98aa6109454b83f9109d10964e4898907f227ec2de88450092109442c45bd93f627244c485bd10a2210c212c4fb0a9e10922dec9fb139200dc4c485e90376152c15c87750dae1a142c085830b12154c137870d14c6176c2f084530b7a248a212c5e70bd202a451d84410dde1a144598795084a25c41c48b2493f7181c42949c987f2213c4dbc925106d262642a860710a626241fc878b109e11142258843106e0124498885093130fe41c4878b0876179c2f4884f088a210c4cb895f8e7e1bc451d494b936e144a36bc5e90dae08221fcc60707f210ec46bc78b10a51e1e4a085a310010fe61fc81b5037606ac303885110a61e1c1f8894110a91e1e1fc81bb0c0e214442981ab07e216044b887870f350fe60b883f90cb120be409880909561f1232cc5e901860dda1fcc3f902e217a415c86ef0d0a1d4438688b90cb20f5e26783d709a10fe613d827302e218242f482b90dde1a1435b87510e1a22e419b865910be1a1c26886ad0e620fe45898037013629623f8c6310c9d1e1e37887130bd222e415c872b14c20cdc0dc81ad15951cce19683748d230e344cb45af86221932055c0ab058115fe04d85c486d7235c519837286bb059c4f5403d8aba1762010c021007909fe0da82c0807300e4348867c849709d4581417382e61a02124c1cb0495088e152894a842706ec10241c7853a0ccc3c341a985ca084a0d0c1bb0fe2053e447888a824b06ec4af87f0822b112c1d5410d834201f6189822306ba01f2084c2c1015e1d22079caff0fe101f63998313044606a403e8281021901f63998313044606a408a827f00fa03cc0e3814f049204241b540f3822a0c4c0d4873301e609fc03e826f064a1f743ed82830212049404c837305ff23fc443427f8446043208ac7330626088c0d4830102120a0c08640f384460c4c2d780f306020424141410d8b52091a079c7330626088c0d480f30b520922079c07d04de0c9413f8313000a043411181a901e606ac2bf82ff025604942368099022a20b44178805053a285a08ac93502291cce1898005021a088c0d483d30e6604245b28005021a1c824a4c1bb10c11dd63768685111a1e544c441a18352088c002810d062615fc5a9863907a616a4124819d03410d761ae82830b5f0c4c002810d044606a45a94289815211ec21f863f0f361e543788739139106861118281038e06841898553050614fc1ae86130c222d7c177427f8352088c002810d06262d1413f8249048e06ac0ce81a1038e09bc14082830afe04241ae861b0c62252418088130fd620c4192807d0512182409288670132154c4e6853d14221b9a2cdc7590fe10dae1f6812a85130ccc14442d3814219d2144c98711ea289213fc313000a043411181a901e6218c318857e83530014086831300ae06a43ba414f93f60a2413f40f98c6223aa079c1c906d60922068c14f00fa097c030807901e603e416980d08aff0acc111831306060c240a781a9000a0434282424184460014086831304821dd41808057021214161418b52848306a4120807d0a0a053c141450584460014086831302561ccc25483d286d7166c2d742418352088c002810d06262d4a0d4c223000a043418982b300ae01441e98911129e14143998639029e1c1c1b581a904da09042bf45af8b5e0f4a5b3c80f10c22b9c4164b658506091a5b1ca6115b52d86051816511c52d7e22783aa96bb0dcc47f88ba96b719341f6864e92970cf43c3493590e222a44ac82ba815702ac3a4410d8626043431d893512950d2e1a58300958b170c5628b2296b3157429185e10c220f841e1840894f711ec53d4b57817200221f2c5df07ca176a5aac63716452d4e5a2824696a306fc3a44b4f8d0a1e5448e49818b1607044c082c0849701541254b4d8bf219b2516c63314592d2e43f88a916212d2643f89c88e6718e43994b478c76043418249938c62193431885a50b2a0f4c40dc4990c9d0a6e34e86af019504c64328333101d007e0dd801f0d8e0a6c3858335066e1cac33e8adb0f361bc4568401f837614240fd817101a617bc30d86230c3e188415c881b0dde1a14345870d0f2a2c0c395826f04e609d43fb801f11e6162423f8646803f0c940988331027620241568b470f960c4c5178303060a04341e9801f0b52) (ReplayFast.packedGroup 6 0x8cc51d86ef0d0a22cc3ca89970712146c2c08b2901f507fe315893e81f7095c4b740158fc603ec269801512de07fc1198b01072b295c49141ff81f600544b7823303fe112c49141ff846607fc52b8859009220e20ffc5e7046610ec2f48a3b0dde22cc4cb83890d0a1c34376888d0d6e02a44f9846d0c1e257c0b8878d163607fc41e89051076049414cc581124107fe01583af078e2144481854703fe219c1b8862b12420c942e5866a81f70054170896f0c1e08344af85e70bd203ec3ee87e10fce28ec377868511661c3434887df08961f940b88b010fd60b442e0897707820c942ef826f06e103ee170882901f625bc21d85e7015217a44f9860f12be0a6423d82d106cb0454427429992de183c4af8299022a0b4214cc5e70bd203ec054896f087627cc2368a3b0dda1bbc35b88171166265c1ed86e1002a183c4af836510b221740dd83950c56248432789770b4e170454d86690b020d7c3fd88810982207413a811708a60a621b2c0a90bd228ec37786b70876205c2f388b307b61a1438686ed0dc205c43ab80bd00260b441b283c107550d962e085d90bbe16041378371064a25dc33588630c6e18d40dd881d168a0a6440040fb802a0b844b7860f041a257c2f48827108e06ec15c86850e1a03ec1688115108a05c400f837481f717a400a820d108e06ec15c86850e1a0b84413896f0c1e257c069884b0c560b444bb8115064a0d94422817108a20dc41378724802b1f8c00a896f09a6183c21d895f0bce17a411980a9147627cc37788b3132e0e2412b847b14ae03ec41b83bb073209bc13a87f90b46146c2f0877d0bf213641dfca070cd90eee0d581b513ca1fe21ccc03713ba1b5a07dc85b1072152401b804b0ff6168c4f281ab0dae03ec13783f50bc1095e2f482330bce02a421d89f308da0fe452788548467083442140fb8a9217a415c86ef0dda1a9434483bb0a5e0812025c1b504ea1b5a00ac96f0c1e10ec106895f0bce17a400a87e1015228ec37788b3132e0e241688931022a1fac4eb87e4802b13ec4b7860f0876179c2f483bf14761bbc45989970712146c00a85e914761a143ca85811651005627d860f0bce10ec2f48a3b0dde22cc4cb83890a36142417082c3002a2534418401589f6183c2f3843b0bd228ec37788b3132e0e2428d85810a3e06ac05483db0dda1b8434486b70a4a14244af881707321e1c13a8233046a005429e8037133e08040258257033203ec34a453d8bce17a441f862b16290e6605485e914761bbc21d85810bce22cc1ed89970dda1b84292850907f20ec43c38275046a00541cc860d0e2d0efe170896f0c1e08344af8827077e173417088270c1e112c42289c905a2170413783c10bbd0efe27d860f087608344af85e9077e20d401b84250f0206d446482750dda1a2410081db0b8214f21dfc20d1096257c2cf83be92df184410685e70bd225bc3f08a3b0dde22cc2ae87e70d22159c3ef469188821a424b7c611041a157442185671247248c41b49038bca21440dd85110b02248442a478190961fdc3e5862b0e3b0c7c48144258bd21092106c20d0e3a0ba4414471d841a257c2f4871d0c1e111c1d588370fc6134c01b878110a2152c0dd82b90dda1a2410281db110717042a0478189a6111c1d5896e8e3b08343c584d28cb32184305880e89a720a417084398e46214a219c49d0c0d0e862368438841b257c219843b0c1e111c1d583a105ca2b74391885313ea0c1c2e085f9064a2adc334820d0962177c1fa8882874310cc22384450c1e10ec1d0895f0bc617a43c087e3106e213c01b817109a6214453181bb0572196437786850eea09ec13986b70e1a1e542c4858301c20dd43218601827e2b3a269c95f086610ec3078445088e1e0442781710bd21f8c41b803713be028c3e6836d01a60bbc4ee8601035606d43fc85a313ca14741c484fd09fe1c7413785db16b2170c028877709a51c7641b80371606214c38686d50d8a081c29783b88c0300dc2f482b90cb21bbc376868504de09d435b86890e1a1fe4070820506ea168c06081db064a178416e83f50c021c724eec54910a51e061b680d305de17361d582d088670db4069843305ca2cf2219c36d01a60bbc3f18acd11da18441d0895f0a8617942f185e910a206ec15c86ef0dda1a1435b8689111a1c343ca85130c860e2423684330872180c2fd8099106e00dc58d8205109e076c4ee81590f0213ac2e68a070cd527762f4837513ba27a24e4c5e302e21aa44e4865894c729643ef85450fd129662a5854710792396218851b09fa0f4a1d0c36d12be034c1d082e5167a10ec307844710aa0eac315872310a60c1c2e08a9b064a19a414284b10bbe0fd4534888382e223941ba47238c16202a1d0c855074229a44af83f90bd218442ae87230c561844342870d110619ac192837506e6056453185d30b2a169c44287f909d609d43f242d1860e17041688540874305c44af85e9074210ec307844714b22bfc391c2bb0572028c3914aff875618ac37786ed0d0a1d44446870d06ee0dd4192866d0962133c236864b0b020c1c2d3842f0ff209d43f387df009e1fa252cc60f087605c44af83f90bd22bfc15c81ab149e167c52c4aff8c561bbc34287510e1a0dd4192866d0962133c2368a4e87430db406982ef12be17a43088aff05760ae404c80a30356)) (q (ReplayFast.packedGroup 6 0x26bc40e412f8c621f340b5847d015a0d6c38583750e4a0c9418a812e86b721c443f890a85b324243e1407d80fa098e224884280fb1b3403e881d0aae04263fc831f0ff202fe2d380be80fb214c17382ad062e18c44aa812f06b60184031832500fa08ac13a837306d61c2438585b711be21c44648965096a0422097c2ad06060b54072c263151d01f618b82ad05ce18c43fc807d0d861c1c0fb82d901ca04bc24c84ad047a0f4a3abc37306ea09ec0ba406780ce05d20d1c1a30ead1c963e687f902d61c923bac10b144601820d1c2dd03460c0a3abc2dd0606098c0fb472584ea0dda391c65f0c3a2152058c08501611c0613d885e82bb05740b4867c8157171405545d9866e24e2084c7f90cfa06d408488c8815702ac15c4339911622c41b981b90bb109de1c6875910fe06ec289870104ee13c427983388e030e343ac887f145626aa36bc8ff11151b36173898e8cb320dc4218ad911ce2142235c41308d518360da854b0bfb29dc2c585f3046517a613a89b88bcb02b430e89ff0bea25722abc1b50aad022630e847b0c861e6c378878f11be0ae41608089054202bc33a86790d32217c25a89f68bb302841274557911623fc366452f8c4a0a7c19682f90e021bf435386850e121e8415c8a6106ea011c2e28b388a07271c53941f38a0607ca28cc405143510960c4817b00c100562978015084a143e1758998884b14bc00a85d9114617942f4844f0872213c42188370bfa150c212885508f6143c428838d0aae1cec569888d15321f8a287c601002910962f485d9002a213c28c88a3108617f42a1844f106e179431584250c0221441c685570e76223428785130b020704474831b0ff118061758704884b11b423e84250c9d17f652a84388bd3254c00a45d98aa6232c00ac0150f6d16ae3cb85108a5f16ac21c852f002a1edc1768a9c8a5f16ac2ec852e8bcf0c5432645d98872179c2ec85e90ab210e22f4c43916be2bca2f3c3ab15e5176600a87af05de182c3dd45cd8c5619aa040c5d90102176a0f9c1f30a7d16ae56985aa8b7b266c3db45ab802a1edc17387e30c2a2294309844f1086150c41b855d10a206ec1c685e50bd225822ccc843087a20da127c163049d14be29785548ac70bb457245578bce0e3421e84208aab215c304880a8a7b0dcc41082008a5f14bc30985530a3114be00a82e70f6d14664fd885689a7057c56544238aae220a1fcc2f9027216f20c8c88f0a2904b61af82ad05b904a6094812d028e01cc0c843c189420f021cec39d07a50f1e25383c18b5624821ccc4ff0c0902e625480b883030ab40c042338eea0ae2106c5c10aaa176206fc637055a181200fc5c300c1005600a861507f208cc1068857003e20a421c82bd108602a41aa83990876179c2f48a3b0dde1adc459869110a22b043f1803701be030416b82db0bfa0f1a119c01504660d7644d87e28467083421c83f910ae08cc42a801f1052005430a83c10876184c2a185e50bd200dc1ae87cd08460c643fc88c90dda22343eb84618e0a2142211c35506fe09bc36b81b514e21fe21e0c43b0846210c50888548467005444d84c7002a185406983c1076208cc22843c7855e09ac0fb423387820f1c00a861508760fe43f1803706ba1f3418e823286bb17a41ae43c1802a185421183c7098e10ec30980d308a2210c2b180a914020f0423e8425863a1f32211c447106d0f1e00f882886a72abc1a943c187f2269c327846d002a185421d85e70bd2210c42887e30152108c0dd89368467269c475401f802a18542f385e9003e0af41cc82331086249c428439994ae20da15ec99d109d012e42284a50f95007e00a889b041a05c400a86150876184c2f1823312be0af41cc804b16021f84423801f03760dd414cc6c70e15012e2f385e90532012c3f389270fc1012e0b885430bd200dc4f384250096212c3fb87cb0c560c7c1e042998bce17a43ef8835107620f441f80a913e6049423682988783193432785c90b2a2924230866887330af4119895f02e2005430a843b0c26150c2f285e30bd21f8c41b8851006e06ec56a87cd05721b5c02586ef0dda1a1413d82730ff21adc446870d0f2a14640708513071621543218b0f0c020dd215ec23312be005430a843b0c26150c2f385e9088e210c3f1885101522c040dd82bd0dde1bb4459888d084611b44814233802a1c12106c98f002b179c2f4801505ca08cc0548a3b0dde22cc1068a6f0732134c00a82e50466179c05485e914761bbc459820d14de0e641e0420d8bd208cc51d86ef1166005417285e7041a0e641e384d38aca156c32c86911016182c41e43c7802a0b9410683990bd208cc51d86ef1166179c1e0c6110876265c1c485e7075620dc391869110a6214427d85510416147a1ccc56d14ae1842106c0d3041a005417284c712be0ba42f482331476179c37788b30eae02a421f89f308da0e642288598873315b4308872310aa1f34429862b0c9e0c5c2e0897715360a141b48a1b04d20f0455b43958f961fdc0ffc31f121103ee24c83d2802b1f8c4b7843b0bce17a411980a914761bbc45980fb13ae005207dc23301f60e544b74015846602a44b7843b0bd228ec37788b30bce27cc23680d3002a0bbc4af875710aa07fc3e640fb81a60054177836d01f6134a12bc85b0c16203207dc96f0c1e10ec2f385e909f6) (q (ReplayFast.packedGroup 6 0x15c42398714872700641d08b0110a90d064388935057611cc41140198032210a132c275036a1ba41b84231881a103c08240198032213a0a1c3db08b21232065ca3b16a2076200cc3a1015210fc0b88231103a18c400c8333066e050c18a831704ca1c2c35983771362038c034885f0d5a032c3e287c30bd22b4c3e04265887e02a4438835b03b211b423e87c3149a07043e8414380320cdc19983a102e208c440e8631087e02a4132835b0e161acc3a68377028626c2065c47d019500661d08171087e02a41ba8aab0e121c2c38685ef0bea0a7415082a311be21c443f86b50cc2265c0ec89b1096a00641a041f1872610a20d4c55b03e206a21d0c06f0f6d0ce64388b488287050c35680cb8196027e151809e846f231c2c5823680df01bc42b40a18142233403e430992262222169c29d0666227446f877f0a56071a120c333113a237c29381c682d72d3c463410988262a9a068c7950eb61ce4552842080df01bc058c2ed113502ae18b87cc813f02841d2407d814229aa037c0d1083602c441587e500fa2034199806f10ba187457384f90f461e6c3d3897112f2197c2b883df08aa1ca42458727013d01be058882b0fca01f4406806f112a0ccc51286f5113a21c4384891f0ff602fc05587ce81a302c403e80d1108a217430e882b0fca203419987a315ce0a743cd87a7147a25c44bc865f0ae20f7c23986730ed616445338b5c81a302c4422882b00fa01bc06888590fca2034199829d147a1fec44a81e505a61a6c2d3836b103d034603788ec816320a405887e28173090418980b70c0617ec20984150cb2002405c805507a6089418480d110de090c2c08027074218fa058c16b00fa16dc328833300fa05ac2db86510212106c03780d306721c24385889d10e20b340e388bb03ba289439280b111ee195a19cc7ad06721f52328c8130ca21f122dbc07d100216da32cc2410626180c2fd8413082a002418180b90e3d16de084811702d6106c03e80d3101616dc384870b113a21c416681c703ba02c614e82b9110e06e405845b790aa0ce61b986f706e905ae3f1810900de196419c83330f9a05ac11d81e511ad0ce614e8333147a16dc3fc4109905204243f1419d81422912084c06f02120ce40ce83330f5a1c2420fc89d144a107a0cec16b0666067219cc10900fa202403e83390ca2204a19cc16b015a26bc2f4881d0e461fba084c06f0cb204243e583390dba1e2c3e946dd86660b4c47687d08673042432c87cb06660a7436e8339147a1f5440e87c30e4718c4265c3151211042632c833302121c8c425861d0ee627dc32f84b310960ccc57387a30f3625c44bc857108fe132c38a823b0ee207842dc4773866620c2391c1090cb2215436ec3330e451a6e312822311ba19822bbc6f50a5f21c445d44f986661e8c3d389f682130424421441f8f162122084c867096a12cc32c833301a60a7420f881d0c4a1e8c3d3865f0d36256c11189911316077408485f7081e255c29741098aee16e43b9877b09f204240dd83f68d371894199829d147a1bd444e88710d4e1c24458888905f20bdc53080a1035a15e436e441f86660a7451e83170c622082169c1bb053a0794512854709de1bd437c88710eb21a8c4e682d3083e1a6a433c659066609dc40e86250cc220c63d187a68dcb0eac002468f856a042c34783d28cb301f440543a5881e27ca19cc6250cc20ce43d342ff83ca28da13ec1e50445016602c86e504f90676056817385fe0dd2037c449109e20a4037807d0f9a200440588430f5a1c2c4388163815a221a084c16302e50226457897880df1124037402380460e92037c07d00de0224415880d0fca06744c7885a81131f8c03e806f1052113c21d8109011100162a780048113210c42a8659011104264058333053a28f4084482192121fe2391c61d08f62ba2037c06f109d1176326864f0b0211b44878516833b0ccc5128ae7113a2174384891f017e1fea037c43b00fa113c5af860f10521f8c421806f1002067213bc31713250676002880b106e21442a582770e161bd43d08a3f117e076c29f85410bf216cc0ff8722800b13ec53c853f000a067422e406f80de2006199880a8b5b16b41b5406f90a6202c41b829d0112262c2a486f5113a09dc3848851147e0c7c4a1406d80da01ba3c4c89d11be1e223eec333065a200a3ebcaf90d311eee311812e8f331a5c52d47978ad224aa3c3c7cf0f03121c2f3879b12f104be14f812e8bd717bc2f588908e4b218c32887d08b6f169c2db470386ea1c2438588df10e2259415c45b7816e16da03ec2e700fa1852380c6f10e2602ac3e6446988d2106236bc5e70f351b360da86e9123d195e328886686730cb419c46518bce1e6c4f645e78de21c4c055c15d013f02ac151809e82bb29840ae83750e020dda2f2c4811269176627785470fad16de255831f0f061942037c06f09a1068e15681a286730a7c38986f10e060ce41ba43f78dae1cca03ec07d05c715a4171861285a717ac32b853280fb20a403e884e84c7121c2f2412f952a222a05fc31f017d01f6366807d10ae098c3f1844f0876022641b885510a6187423d89790f1e1e6c3ca879911be1c4c39c875107d217641fb80890d3219f40d681b90b8a0b4c20789d680fb215c3f186cd00fa04bc131436b8c62179a097c43b05ce1f34097816b015a) (ReplayFast.packedGroup 6 0x232050c417011a2b4c5a089b709de15141c687b7088202a454386f510160ccc14e876f06120b1c05081c3036607a433c89d103d600cc4ef41f3882e20dc22581d38ab2214a081c85303a61eda03ec3f10f9900ee42888550076105c04681e100fa02a40fd8103106e07cc19988870112081e34287cd0e1a081a0f9c44b0ab22042081c61d015226041c68a870e161bd43d0880b0666260c16683750cbe0954063810280fb2afc429403b8a4a07840468569082e07ec20d83af00fa112c01d89d480fb290c4f8847309de02a44c088370a8a0e3403e403b88060f14286821100760e9a0f0c417011a2d043db407d859e25a403e86ed0d0a22343ca89b5044e10d428941d3889a158a094c15f025106f614e8a3a811b02343f141358c620c541b581bd0b3a11d432740ef92d6194a046c417011a269420b808d0896106c0778340811b105c0468655083602744918134837b12844ca4135882e023432a841b013a1edc226899b0f1604d4403883b107a0ccc0bac577144904d626381d310c22524408854b071a22ec4b18333053a0c2437386ef0dda1a142f884f309e2227437e88b30d12223438682cd038e145c0f08581026a087c3ff4135871a09d40de858d06e200d409a817511e602b421341d383a60ccc14e8a250dea21c445d8889110e232421780ad1282117c3e841d38a92203c0dd838d09de144c3b086f10582222c056881d07e21f1204ecaa30aba167c43e83ab0a3a146c01383a3079e0ffc04e85e10dca08fc0f981d2892319343278b5b0b2a11d624883d288bf129418f8652843f0dac40e82f705f2087c09c808b0db61ab4064442788ea109a0a0c8bb0dce22740e381e106662d74330865f04f605043bc43f1894a01c2046c08d10a90dbe1e7809c859f1cfc39c86f10f2a28ec0ec8971123a2c3c15082a303860712081c16d00b102363f1808d124a105a077c3ad0806112c2b389d5078a0f240778b19141e29d2046c45f106e02342a980d306da2bb404685530c3a0eac49184fb11ce14ec29f85b3059e040c32f87a70f421c4c3788a8706ea298451d838f0e9207aa081c36f03560fc42c0897102061e6a1b7c037088202a40ec8a510dde1bb4342836f0d6e1a2438684b6811b214c054808c89eb202c573885289a7187437586430be61e543ad851288bf105c22f87b71016113457388d688bf16f420b43db8b12160c533434188960eb4155420786ea081c0ac849314e9081e201856706e60dd41378159142a29d20f5c15f137d040e3898102826f1e3c3cd88df0e2604dc4fb419985ee06640f541a9806e081a046c08d07b61b3451d81d9054206e4295837514c21cac269408d8c3a105c2638335066e0d042418473011a09ec42f8abb0d0216d427a874b0ac202a430e81a8811b0d042398483066e0cd430e808d08be05b442f8abb0d0213d43a5853d0ac306e40d685c50e922b2c2078a948a7b02a430e8417098e06a616086e711be06a225bc7a90a79117e1a08473066e02a430e8417098e0ddc47187090e1606e446f88710cba28ec3a48745096d02361a084830b6a196c04643418152187432189350f361c2c081c6f10e5628ec40c81d8811b0cdc19a832d01521e0430e834102da2aec34c8473081a1aec321878f0f36117c3788103011a28ea1a0c37711c61c2c0dc83408ab71a3c31c83d2826f29841ba81370ead02260b280888a4f15842cf887d0a3514362b588fc891b167c43e892e884311cc32144178caa106c1b68018825305b434c4057821604a459a809700ae17ec20b868e84cf031435e40d1871a034431f419f94620fbc5148267033d0f7e3af89d2801b003434943a58c9e18c43c943a184ea06f200cc019105101c6318894680330064421404d8c3a05c456882c10d2a217c053872b04f600c4384870b0e1e1aa446f88a912f22b7c23f8b070ae2013432e84c900e10e4e342879515b5036e0e2874901362aaa065c1bb036a0f2a00cc019074202a41c9885d01960c94199832d066e0cd4406881d055a0f7c0d584210fca0b9416b80c101b61fec0e081b1037e216430b843b13e2120c24686b301ba05b41d28aca891b22a4583834081b70ab417282d7018202a43cb802b091a1f3c3c2848701b624d4359448d855a0c4c51782f5168e0f4a210c1ab037606d442c87fb0aba168c28e85f908421e1a1efc333101a0cb440e82ad064a02a40ec86ef0d0a1adc38683a502da1cac47187e500d20b9446780da874b1a143ca897908e625c41ef86e711be0cd419b861d0d0223cc3a58571035312dc32e40cb8c3a02a424685270fca15a41d281df03b228ec443881d035617cc40680cb0ff60a2c0d4885b0a560dd41b9816d02be01641f487a10f4a22a4351897104a216042868421155a2162295c61d0e121c2c46f88a9126a197c4b88473090616d41e581c30681032e05483a5110e20341728a3b0542076430e81c1019606fc42c8617087627c423984830e522c1c3c7879b11be1c4c34689f70cbe0dd41b9868304aa05b456543a58c3a1b9c34288df0e1a1e5432f837506e625c44bc825502da0e92293c48d01521b341ed87fb03be0764443881d035606ec406885909f315742d1851d0bf21082246c7cf0f0a0226243808888431c1c148877687b71874373868511be1c343ca865f06ea2984395897112f20e960af869907be))))) (q (q (q (ReplayFast.packedGroup 6 0x1b601280eb106e019c08c81ab038201b406dc1b30386070430e8015109e22e43ce870b096622a44b88b33161e036a036c067065a20741568335066e0c940a080150fc6213c3fc82e5137a05c416a82d710a6076c06084ef0a8a1e5c01580e113c21ac435a80590ec61d3c108806c8233019c08c80f38c3a03ca08cc067065a20741568335066e0c940a0861d0fc6213c17281710d8e0b5c4de870b0d6603044298b0301c213bc2a2803301720162075c025026a1f8c172899c804b04d4033802510a206ec09481190a9600dc0b480ea825304cc4034119835e13d2012c02510a102d635a87490e1a0572012c025106e06ec30e8067016a03ce4278299117102d603380370376050456a854b109e05c44dd827b066a0cdc0dd801507260132012c1bb0c3a019c09a841b0caa131c22280b5035e296441e823b09de03cc3fa8589004a02dc3e48119093e08fc499881d0bf6104c1898226804b20f407985830b12187452c823b0fea06ec0338325065a207409487c90cb20092094cb610bce09ec3cd8ae1157502d609a80b5035e019c0dd80b70a9618743068109088a131c20d86550ff21f3442981290232127c27780f3047e24cc2c1881d0bf6104c245831303c211542628a850e0502de0b280a3140502d60338445065a20740d783250a96187430681bb016e0a8a012c49f11de24cc01280b509de002408687fe85471fe43e68853093e19642778932816f06ec42980b70251089e0f086c30e0e131445342118cb614ca075c6550aaa202c075884e835f11143c54169806e18744058333130a06bc0b486d10ec21e6c3d3815f02da1e240278b0f0c860fa416641698666261444c83748283110c4274135802a00ec421413395ce0502098c01515a21d2454a41298a9606ec30e86eb09a625e415082a307221e3c3cd86750cf2237c38983e90e5604a455a41198bea08cc375858308ae122a084c54b0716162455e40eb866605c430e82cf0f3a2acc4dd865f09660f6a05cc58b13b5009e0138008816f152c19a83370bce11dc244879b161e297c57088f3006a05a44dd40678f6e019c32a836d00df0bfc476406786da19543db82ff016e019c59f87e680cf02dc3db865506da0bfc11387b7042202dc00a865506da01bc05c8863114a203c14e8131093a131c17f8a250dea21c43538109103a189417c82f700ce169c075887680cf289437c86890dea21c40f2829d0ffa1c6413a889f04320b0410081330232019a084c631092221dc18a85950e3229241608099021102de3db865506da0bfc59f87b7016e04d212ec8ff111104d61b6865505fe235a05bc0b90f6e084400a865506da01bc17f84ef114a09743f587db093a04d41a088770c9e16942d3859507a60c8405b810886831274075c62d0c5e1e0c4ce83d301d626b2097c12f081624ca09ac49d026a18c42178877111216042d285950dda0f4c446841315ea145212ec36d09de005432a806f05fe06ec2a383410a8e06ec27781751026097424e881d12661894205812e86d71d9c512434186661f7412ec8130c62127443b8933026f16942ca841307a502e63db80150caa0db40378b410f6e084432a836d05fe02e409b82278f16218209bc7e706da14944528b6681731edc108865506da0bfc05c878b114a1fa40a0881081731f8c277861d04ba151c57381bb0f6e084400a865506da01bc45282ff0fde0d04499840b047e207405c8acd100d02e620580150376187432a836d00de131c09b822701721f121a0c61d08da127c32186d70f8904de3ee83250376102c32c82270f8902e609b80b884230db432a87b705fe23b400a803b06da195417f8341101201bc423836b0666005401d88bb083e1b9a0a0c61d0666005445d82110dce1e6c3d3889d161e05040e3436b96821f821a0c0150caa0db44cd806e85ff113400a806e844f152c30e80150bce1d843cd85f70a22089c5708b0f0b12208a169c0b516ad073e24b81ce859f1e9c3d0871311522b5c5468b62859b162422a88f284bb151c5584199854a227437e88df0446259c32f825d0af206642dc86cf0ef5022e09c808b05350aee0ac8aee812b02542344199854a18940cc822284ab237c44e813d027225941644241862e0c543e1423f802a1eea032c60900c9082e305820a835f152c0d7423b838217f2097c015025d087e00a823a842300543d14065867a1a6a006c0650019083e18987748417151c17f42078a9214d20b7c01502dd07ce00a876e83c30ab44aa41cf8626156a0e3c0150d95045600a88be81ab18c42d740a1822a0eb2011c3eb0045023615182ba811317b41ef403b83c2105c046803b15a6159404488e709f623dc4928115106e15440ed820b0a3e0e2454386f5038e202a044c8530076023420b8655083614941d78089091a167c29381cf10fa0282044c417011a2d043db81f301aa0224492883e8113105c0468b410f6e07cc06a8333015202244438207106d035642a8441053a0ccc054861d13e2221c3b786e70dde035444e88df05a6090435281c70cbe107429683b883e70234081cad3101502861b783a308962754107850c8077214401d808d0ad22b4c05081f307620e341d58103088202a454386f510160ccc14e8887058e1bbc376885303b622cc446853f085213b42fc846d0c9616042d3851503821fe2081c4170206) (ReplayFast.packedGroup 6 0x11ec45683750bde178c31087090e161c4444e81350ea20b243a38af1018e12e200fc29f13e500360068062802719b42e680130476024c0aa83150ea6033c003857c802719b42e682ad030204b411d82e5034a0c54113857d0a72087a006c325003e1734006817104d6213a006c07d103a077c37686e10dde1d4435b829f06560ca400982c300320c9400f89a70cda12c420d80d303c2131c21f878d136601ac236847d08f224842c085a70ff20974527800d0fc6282c13a823480d7027c266806b0535078600c89a703c2213a03ec013003e00644d380a9064a106c069807d04760c5414287f904ba17a43f14199838206d442c8ac30fc9004e00981991039004e00f807d0026202a03ec16502e201f4427401386da004c069843b0882185430882ef0ada20da009c1bd0dde1d4400c8325003e269c33684b100262384267846d00e21f32009c291037a1a14386837701520a744ef806906620cbc192801f0b9a16cc009897710b50a46192801f050b1734135c5bf028105ce38d8172803f007c42a42678b4a12b4490425d85ca184c30a856d08a1089e336822705b908ee335864f08c62d6c509864c844f09ac0fb81a5800e06943028465083108460d28007165d050607a83d30b4a1284490401f803e018e00c8856803f007c03140eb88020a44075403b8aba159c01d8838803f007c19282110c3618dc40e81df0d0a1e543208581053e27fc20d803d8c6618d41e987cd124a2b4c1ff814102a2198c01e421f8ea6025406f4211803e0c940f0cad3024f19ac2df80f507a60ffc2e08853075e19b425e841b01a60aac3f18151106e00dc2a4855d0b4217841378a4b036a0a0c3fc40918126024409341af8aa627d200fc01f03330c9c40540138d021c6c0de86ef0d6e1b9c3b1829d015200544ef80dd058a03140b985f109ee004c44941738a6e14cc1da83a882bb2c04406401f803e018e580884e803f207431b801f0c3e1884192866b01ea16fc405815d064a0cbc198806311e505761ea83d2803f007c197880a803f007c198880a803f0db4069801f05de106c38289d502a326243f1401f864a207431b801902a219042c0866d097a007c14285690ef905461928151068e018e031801e82a31e6c37881bc82830ffc251866f09ce170c436401f8cda19ac25e801e826f119c0a8413382662c3c47984830b12191a09ac8a90266190c3238a050c3e0f7433d41338c421082094ca5301b72a7c28e40bf815a0b0205ac2c7059207a40f389d0813b17cc28a406783760b02023c4471345009611f881c803300645668134803300640fd80b5004a019c04e80db103a2b4c3128141002a20dc14f80bf022e213c0b888b90e121c3444e86fd11be1ad417c880b008e198407b845b043e06644ad81e704cd040e438888881b72b4c13b80bf901603843e6409d826a2bf400c403b90b201244224019804a00ec1d5865506da005404e8019017e15743c589310a0210c41ce862f149902fe2cf855d11da02fc3258885086225ea05fc5f90c5a18bc1b783d2813b1954094809c816f028c3e6403b816a009403380b7103a20dc3f1803b01b605c43c280bf0aae1fea06dc7330e1621c445e88508033195400c404b8376152c52388bc8077131c00a803b0c4a02dc0258445093a06bc42888530376152c06d404b8c7a034c42381330376012c15d83f6816f09dc05b810281e7028c37940b7826a03cc13b87850fc609dc31880b70c9a193c2ca8884816f00dc18a83750e321c3405b86d50fa20e8412041038fbe20ec3e481bb016d03ce318844510ee04dc21940b5804a019c1968333103a02d40798ac3101503ce0338025065a207405a80d306da03cc177870481e702d400a81030c620ab44768a4d094e125421580f307a5040e01d865506da1f8400c83f10b5a1f2c3fb8165014617a205ac333020618c4196815d016a132c3fa40b5826a09dc0b98631016a132c3ec40b5888618c405a824105b105ce3fc884f062a12741d2415d802a00ec11588430fc61c6413a8b6101f21f32097c58f0b0e1cba079c6390ea902e60e080b8809b1a1c39883fa804b21540128067025e0134561884f100205c432a85550c3a22e440587090e160a740798ab3043e237c4548aab002e065432f809b0cf215c456f406d8b42146a026c12f004a019c036817301a60db43cf88f70fc60504026815c8283050441b406d825e04d4012806700da05ce40e87e3065a0eac30e81730a9e13ec29d85b3002a197c3d387130de229841ba88b1111615fc0f54173865a0572036c3ab00da05a427a87e282d3153c27d853b154229e428e851f11e20acc2bd86050c760e72036c3ab0c3a005403687e302ba153c27d853b0b66197c3d387130de229841ba811903d5057600a861d109e22e442987090e16237c43888a90cbe04642da8ade80db10ec026c7e302ba1f344278335066e0054161883700da01340d581b509f21fe20aec11702ba27b43f187010f35057641c87e5016b00dc05a413382ca028c4d7412f826a0094094c44511d9046656885c5013628d205ac16501462b544ef80e3037202d2079c33304ba22e2070c165014605ca012c02510a9036e277812e80db110c0b880370dde1a1435b870d16360384395809b053500964288025026a019c03681191002036c079411995fa1f8a075c5a90bc1)) (q (ReplayFast.packedGroup 6 0x654000412780ce0ae2025c2750096003409386ed111a1a24373876303820a7c00a84ef0a8e0494289858512da080c1ee81e3072e1c5c36c86ff0b760ea4298404b806e012a0a3c2330bd617cc2d5414389de0e342a5894b130905062e08b30826b15240d44133860a08e4185407980f201742028b2082632734376888d0d12152c0dd84ef054e26141d98512825f13fc4604129880a177a068c58b01a1049e14f88c681f30c4c5828221069503963a980e5025903de00c884d001a1efa071c33f05ee096432f40e1853a27fa06bc3270ed902d65878b070ff902960a380ce811306ec1044033800e069c09b830a805f0034017803301121f8431586550b4e248443b8261094e0f4c2df8a65164e1732044c033005e018c32a85a70ad20a2c49082610bb6129c2df83d280af21ec2314055885a2cea026c0a300e100ce3f18ad3101600bc0268033103a08ac42a805502e2213a02ac327011100ce02a806315f61114223843b101602dc3c2829d110e277c34287cd10aa213c41b80330e1a1e5407086e306ed0156017806315f60434169844506260db4069805700aa02940e5828b05ea1c8412440a5892e2d0a02bc313021a029400484a9056a015a052c313021a0b4c00482b5039e015a044c29f0c460dd4384870b0dfa21c445482f705f222c4445891b0c82065c2ba808708b2029c0e2402f8fc62b4c017406d873a01b2038c91b116a22c2017c7e300e202243e687f91016018c2b48611088e0294308843b02ca214441b8015053a028c06b81c10dce1bbc4ef889d0ec61adc017803301ba02d448080e3034a09bc2c08a2710a502d60638325065e0b142e6897713a21a042d9885309e605ca052c5650c220f1c32a859f016a0984472407190aa1fe403880a5101501ae035884e809f07040a7804e81131f8c569808881eb1ca43108ade81131fe400680890c5618f408b836d01ea20243ed882f01f2192c40e8581016a203c0e0888b0dda223456688070756013c40889770b822a6c1b48269156d03d60448063095603e440e80b50fc60c9c31584ab0c96160456680e38756214441b81c101ae1b9c376889d111a045402781db0846214a06bc1c1111102d63158a4c8113202c3fc808910aa029605a817106ea1c2444e870b10e2071c44480d7018e06c413c8271014902d605a80d782e22c0c3858871115222244438b07036206fc04d86790cfe2b7c310812f10f211fc45540b586620cbc13c86e3116a22240d880a5911206fc56540a1845a0bda044c00d06da034c03887e115061f92038c04d109d01ae54b884280c70034421404d801a2bf4421403d83862c2a01dc46509890036031803d007602940b2800d163e213c23e837506b61c2a01ec03d088226da01ec03d0076106c569892502a220dc3f1855d133e035c359403d80760db4050892502ca003421c80a5101620dc42981e102c500ee01d803d009a01ac3e78785001a10fc16180a90032269c56987c104ca1f0c48485a70482192c3e3846d03be0a7c1ad89f30dce1acc2f6840d0dfa0fe44d9406b807600644d3803d00e2013431e841b01a6207412e81ff163e02a4006806b02e21fe413287e280d7077c37788b30d6e1b9c37e80a9001a1fec3f2881704ca057c0354071862e0d7c11d401386be004a026c04d007a00ec20d8ad3124a1f043e4804911f61f4443e83c10aba036a035c29f00d60bdc17c82190d3a1afc3a18231028627ca026c03b009a00f2035c6270c520222026c4a51242165413383d30282281c25d8185114100f63e680190076269c1b6804d00d612b424c803d07a501ae1b6800d007600644d3804d0152193c038831f103a019c0ef86e70dde1a1437e86b711661c3458f8a4f109e05c43c689b3017a0dc4034800d10161fe442880c7018a09c458e847903e10136252892107e2099c2ca804d07a605e425d80f506d2170c47c4067853a0a7c401404d894a2484133859507a612ec46988f8807b16fc5328b270cd500ee42a806b007a2c043e78b0101522b4c3f2803b0e1621c40ec81df00ce06ac0cc881d10b213e43fd403b88362c0456987e50076184421d8b01015200344f8872b06ea0dcc239848302be09bc13981eb11e6013451a856f0c3e1b9c37786850ec61a943ca8641026616042b9857110b217842ed85c10b86216c05a8839078610141fe851b140e01841e985f901b312fc33640b5802a00dc2a48533077a07f420e80b4807b00f403540d790e22a1c0ec8389077502d61c78130807b2b4c0548925001a106c0a887e30d9a1fe42d180b505060d9c01e8126816b106c4928ad302a215743be8129140e17e4093406b80d604d41b680a181422bcc2b485c1035e0c1c55b88730bf207bc4a78a9b06d101ae1b680d300d604d422586110c2a15b4177406b801a02d40ae8a3300d620e412b885b01520a740f981bd018e031437386ef113a1a9445981a5022a277c0f381e902da224c1c780f6816b003421c80e302be05b440584c701520a740f981bd01ae036437386ef106e214c44e86a5116602d408a838f03d203de2148483009a0ef429483b681c710e4006880b01520a740de86e70dde20dc429889d0d6e110407b80e3006602d20f0c29d0dce277c44e81a5806600bc05a41818ace184a035c43f00d504d64058b1f00d6213a03ec8af0c8101ae006801902e2) (ReplayFast.packedGroup 6 0x9f411d86f50df206ac353868913ca04d405087f880d32b8c0fe82e700d1094612889e284ab05c431187910c8612c43cd866d0e260c9445c41e384e6078c15b8696840b0a3c3fc41b7858a0bd416f83be830b0c343fc417b80b605ec0aa801c82cb17540b241798b2e0b1a075c0eb0ff1034630e843d08f606dc0684161881e103443c40178b7e005c532414582f20612092c7df024a20ea077c84301de0c7441440c782c20d140638255096a051200bc66b02ae03fa007c00f002e0812181c187070d0bee41289c4855f0f741ec83bc850b0abc1cc4079850a01e418a41a386be068a123c26b03fe091c12b42e594722b1c30942d985d609aa0f9c355122e07cc33740b98a8a02e214ac1c1122900f62c18589007909ee16c8384841f113c41b417f84560c82059c637062602cc14a894f06c20d8c0bf820e8113062c1c24035806a09ec044414b94d221a44d382a3076214240a586110ba6192a07ac1470b0621c43ac88a905722c3455480f485b7162c16d414b94d20a8c3038301060e104c0a541d394ae074a091c12301f10b6e0e08146859b035c3b3888a858f16fc53282c902f906160c28060800b0d9452b8004856f226409a428392220c0a0bbc177069a0e0a138c32b127106362ae88d482fb0a0c2ee407982fa06340304021859a0f141e480790041094616d82af03ed06fe18c81be8477079415281f111ea0b1a109c0370a92079410982318a5e1b4a10ec1950f9507ce31a80fe834b0c940ba413b8c4622da065c18705f60c52043c017035a032c2ba81a505ee04ec04386bc838b0c340e2837f031a24420e6ca690c2101a60348270832f146c28e838903561cf4214400b8c7a17e430d86310c5a18bc4d38251067e06ac2cf8019103a002c0e681970aca0f4c41387f30a36184c14f83d507120f9c17282ed0c22194c15c88050f6210ec19086e70dde0cf40f980a9022e1bf445980c705ee0be44cb8429043a103411886ab0d820ada10cc31b1545002e316862f07a60d042cf82510c6218ac2fc863d047607f410c82eb0a360f9c329837d00150d064d3801910510cfe317862d14920cfc317862d0bf2148432983e707a50cfe2fc86491341088e111881c84a318b4317839d0aba18bc31685f91522146a09fc251027d0cde15f82bb060d0b7e185807f060d05be2a3816e83e315240f8406d879a01b212ac60904a9097e1a7825e84a30b7c1284335892e11aa0c7c4c7031d0cce26384ae865b131c2044329898e130a18bc4e9109d0c56273884e86171394427430789c6213a180c4eb109d06360c6884e82f305e4427417d82fa213a17dc493109d0bd6247884e85b3137c427418b8316213a16bc4db109d0b5626c884e85a7137442742d189c2213a167c407109d0b36201884e8597135c42742c9897a213a162c4bb109d0afe1ff884e8577126c42742b38946213a155c49f109d06160c2884e854f135442742a3893a213a14dc44d109d061e0c3884e853317e40f7823d00c10a4645d89cf0415091e12383aa84bb23b4527855d094e1254218897d07a500f601e83ca84af097412b4287861a0a1a079c1bb01e508361fe820c85032ae43b44243861a0a04121428d89de06ec2a4838d061103662b48a5480e318d406c4001853e188c00a891b00e21bac3c7889d0dfa237c000425f96aa097c0f4428b83ee0b5212fcb051439094e0fd802e84a309440bd897481b324f406c8060810319ac33485db0102055c4a7825f140e0da2128c13f06fe0d44212413f85be0e041c38297141901a622781d28073079414e80150596289409f89870426094c034803882df0794277829d002a02a40b789cb054e286406386e70dda0ea43b186890e36094410980310d010a1e0e2816502f62462142c5c306ae19ba13cc487015a09e415f86ef0d0a22cc3ca8b1084f317bc2fa864483cf14940f340798a4a01e20a0c14110a5039629280e4829f053c429416982d2214a0d1c525034509c63728852800b0014429426b931e214a134c52514c5099628c8852841b0834429425d85a2214a12cc89710a5095e575885284930c1c42942479526214a120c97710a508f654d8852847714941b7423991ee214a0f7c1ef10a507de29281f683f314940fc42378a82214a11ac53b10a508ce2e08852845b1494283422789f6214a10fc525075d08662a6885283ff154c42941fd91ce214a0f5c34f03d507d617489ee83e300dc48641eb8c6e19aa0f4c6370cd619b40f4857d06060c0415a813683d3001c15981370609079e13685c683c3121c1ad41db863608f20e7c973110d072e23d891a838f0cac19487d7123500f601e8728823f047c07c41c5870e0e041468910837f0b841a941b18c620c4432740ef895603bc475410382061b4a0c4c30f0362060c5828911031106c61c08387052e24420d7c2eb138106a62ae8a54834f2c1407c82210242091a0d2c29f05f50666255859f1351065e1748704832b110c01b80f282332b5c3cc40ff898e130202cc059023219f2047c89d132219f433c80ff011d0626143837e82570c4c07c812a82e711ec11b416d82ce03ca046c09b011905961c3837f031224420afca2512fe246a01fc8a31085007600e803e82bb0d542878a55158e28e40bd8ac50849053e2a985c103e9038e18d89088003038c00b833d12b6088c4b3865f010a))) (q (q (ReplayFast.packedGroup 6 0x1c42a381bb09de018c00d81fb00ea0bbc41487b307a6003441a8a690576184418089330b92051420584150216044c067883f01ca0092052c547037613bc2fd86370c6a207445e86ed111a032c3d983d3001a029441a40cb8a8e06ec27782f307a6210c052ca69057624ca03ac07100c6006c41482e70536235c03a80a50376032c31b881d059a202a065c66b0b660a4440540a5853601e6476885080eb0a6c46b88ed00c60b9c038832510a205d4405400f8376151c166800f103a16cc31b81a50cd501c6031801b105200bc3db82ed0fc5018e30a82bd003620a4031829b0f6d006e1b6801b019601c431a863300ea0db403f83d3100e297415f82e106aa2a2c563827b00f1006e00d80a500ff295c4a2401b80ea20dc0388637103a18d431988c30c5617e403a8acd035e210c3f187b710aa0f4c054847b003604ec428858102de0832038c07f024e173c0388612819719540f94071814a2b34421807f024e173c14b8b2300e21744149820504de08cc2df85b300ea0dec12f81290fc6207410f80cb036a26340f288510dda1a241e9820107360532093c075024e23142b3861302ba049e0528127025307b44054127814a2b344218567035e01fc11985bf0b662c8c03a80cb10a223b421d8a570f6e02a414e8a3b0dde1a144598795024e17842c0859f10aa11ec5884127880a0ff403883d28197151c0b7800e814b01d441b407f80ea07ac48b866b103a0c941ac893d12ea0294403807f054a0b3c2ef85dd0aba15a40ff858110a21f7c4c5859b0de901fe335893d06b225d4052891700ea01fc3ef82e90ad201ec135407f8cd624f41ac8975014a07ec03f8244814b159c094407f83d6245c335835912ea0c9440e8075100e289437a887100fe15742ed898d023d01fe3358325122e01d4128880680f301e433282d7070901d61d88015014a053c174812710a2157410982c70a9201d42d083e50bc216cc1f0851b0a4613b40d581a9053a0a0446c4075842a16fc58482150b7e0f4c2e185bf0762053c1748127014a214416382130aba0bac1b6807100b6032c2f0807f059e01d40c6866d046200e418687cd103a09e444581ab025e08a213cc6ef0d6e20cc3db418d85d20632065c2130762053c1748127014a214416388ed05d60db42c0859f023e172c0da82310cda10ec42a818d14d2032c42182790f9908c632a82c503e62a0401b87b6842b053c1748127014a21442ae88ed0bbe176c2c9821505aa2c240c6866a842b2c243344213829e057617487e2824f053c17482eb05c20ec4102837b04be0b1c3f1826f036a152409386ed0d120824101803703ca1eba0a7c461014b084c0a780a502ba202a052c7b7029e084c13281fb01a6012442182bd014a202a0a7c3b1075609940fd814f0376085411887b6842b09941d883ab03f6053c10981310132081c06081bb1146210c0a180f1815a00ac07887cc84270bac3db826507620eac0fd814f04260852118c23103e10856170880a83f307e410a426591861f8a0b7c1bb02dd09461b588bb10a1063632a836d03e60b0c192834f127a09143f18175144a1bd44388a09024e06ac428893d0e0a0de40c64245829e09941d541d787a20d42003c00703ae08a6114824483e720a440582e106a6215c0f980a50b8629542128ac8814b07b41aa82e1075607cc0a785c30516094405282e484a30d54128428b800e0ac414543539052036440543518c66005a0d4c1a9101507ce1aa892903e50d3642a861d10ad0d2e4028809001a1eba15bc2b7108d0d1e31a88da856f0adc416422b94ae27aa0edc62d03b5086610c87f8807300e43fc419f833e1fe2086c22b021903e607c87f8860f0c1c3fc42df85be1fe21a2c5050ff105f60be87f8816702cc3fc417982f21fe20e2c1c50ff106fe0df87f8831b06343fc4287850e1fe212fc22b04bd04ce09987f883b7076c3fc41a7834e1fe20f4c22b03d104ae09587f8825f04bc3fc40b5845602d2071c0e30ff10d0639187f8867f1b7c3fc43238b5a1fe2190c8c10ff10c7e38e87f8822308ac088431b95ee1fe218cca7f0ff10c5635087f8862729043fc430d943e1fe214ac92d0ff1014602887f8844b08943fc428f863e1fe2122c2450ff1075611581d4850716a43fc41d18b4e1fe20e1c1d10ff105ce18987f882b708ac191403d89de0e3421e847b053a027c3ae815b061205cc01e41618c46121c214873f0e721bc43ca816113f106ce317881a81c31874070416182c2142c48341618e721e5439a81b303860054311829f120e1dfc2c1858902c1090e42a82218bb2214201cc91914f9003e0f2820b03761da437886fb0d9227340078038833f16c418d828f033e29020c1c29f0529048e51087f8824309bc13a85e1023f168c3fc410d81ee00642b2800b0b3e293c5518081064216fc435410b894e248207cc10d0246060c58280f9023e088408581210486009c39684370bf60a0a183c28f061a0e0a002c00504710bd6432801910590b7e192833d166e0dfa000c88b000211c434287950dce1bf444e829d0c3a0cf448d887512b611fc28141c983921fe2163c3ab029d0ade00687b884e70a844ac847108fe21e211dc3b1041e111c10bc0630f6d07f6054819d018a1cda03dc5df07ca0cb450b805d00f607e610b81f8826b00bc3d540a183ca182431282a5067a) (ReplayFast.packedGroup 6 0x9600d855d0c6e20a40098041000e003c476841b00d2008c013811f010216cc19181e50876005401284ed0012070c2918389106e21542a4847b0a6628143b2402783ca0a744648275036a1bb434482030a92083a012c55d023e0c84013851a8047001c57187e2802f02c4003401188f6072c3ca8739033a1e6c37887130f1e1bf4311829f064e22240e7837306ea02bc127400f9086001c2248079000e210c22488d7114a270c0698041003620a40088807001e1f7a008c843000e22944058007002206ec22488d70c22150c069801b1052081c09882cd010a207431b8175064a0cbc198866b019216cc357820b0d3a1da436480348023001c4e187e2801b2d7c46b4007800e006c10b8828800f010400d8011000e0eac006823303fe09241238235046e21ec14c400d800e005c3db40078f6e2b4c00d8829026a004440e829f0026001c0da80c30495001e569801b105204d4008881d001a004c00388ed0aba10ec0eb88550c46009437e802f0e1621c445488b1123621d423f8022805f05c4138872b16061a5c1ba8121009e0c941fa874f09a212c43368b4d0c6a01b41e940258dce1c24445808d0089001e009801b105205c456981350022207414f8041048e003401284b10066170c42a802f088600dc4ef809b000e1b9c384888b008b09c408c400782e200bc221829f006e277c04d80a7014602642a486230962299437e8045064a0cac33685fb0c6a0f4c1ea8283000e1c2c45486411236008e238804a800f00bc0f1872b160609bc0278795123611b421b8023073e001c00481931125013e34280588097028c14f870b10e2021c44540458886188c0b888b900fa0be4386845b027a1b141578a6c80672994334866f0c6a281c09183d2804b0034009801b10522b4c09a8011048e01040b8881d053e106c42a8623005e110c01b8549004a1e444ef85fb08da026421b838910a213bc0dd8913117900be3118171053e20ec09281bb117a160c36386850e161e5439581c706e900960b8829f088600dc2a4825513be11fc23880a7013621444ec81bb028e08fc2c184110e5100460068013003620a431b802515a60d7c0a082ad145a19b43db8011005e011401980df068e105407f813702aa0392022c35f0c6e05cc041402f90aa05c4017824b0bd21c2c053809b10e222a446480b504e50046009801b10521edc0b88637004a0d7c33684b115a60034476855d087600bc022827510aa092c2f480110e161c4404d887111521d444648b07099e0f5c150847110f101161af81410c6e020c21d866d09622cc42e182ad023e05cc02a828503ee04b404981330bc20fd442a817109a21d3402987cc804b1edc00d882904a6091c00bc01b1052004c006804104a604d442a82ef0e0a184c2a1883710a204240dd880b01ea1b4c0f8400d8f6e006c4148045103a09dc006865504ba010400b82610b02104c1e883410c56004c0b88253048e282c017802506be0ab406f80330cd900963e68195100e0a740924017808a207413b800d002e292402b40178c56005c009400d8036012c15b882900820094022881d0682004c0e0800d005e1eda006c7b702e2003410e404b8082018400940458c560104009801b105219540278ad30f6e0034022802500c61f8422180370096018611788ec8097003415b81bb00962b541ca4045809e2b4c00d88290f6e04d400981d700ae006c41482470caa0974020804480af1954130810b07a5011614f858103a204942a480370089013e178862b0082004c00d88290caa015c12e81d70756013c11981ff048208f4123823703de0da2027c061064e094401787b30f7222144908581009e0742030c655100e1ebc407888502e200bc0dd804b067e06543e6405780c6006c414834b064e0bc402b87b504a600bc177817500c1018e0208013045e235a02bc01b069620a4020802500ae04d4177828d00c31c1415b405780360d2c4148041004a18ac009856900c20744410829512420a3c1f1833300ae0cb2030c10d056e07042a2838d09de0c22029c0a30bc901064a2801b047620a2009c07f008223b40098850808b06d413a80450411004e031801b00e207ec03a82ef00a6004c1af881d10521954030804b0f6d018600d882900e201d4029801300c607ec177836706be207450382cf008201840d0858102f205f40528667036e0cdc1e94061917a1bb444681bb004a0bcc4214041803601d4020882880a701c40fd806303fe235c1b282568027004c03a801b105201e4020ca69042d00963d9800d1069004e516807500e2006c41481bb0a8e0294335866d0b860b141648061059e00941e98013103a22f40d086ed0b022234179884314d20aec0394013803620a403a8a2d00c601c4052866d058a0f4c33585c3059201840fd82ef055a020c020860f14d20b5c15380eb0026056c029809105ba08440fb4083855a0c1404981a2808328b400d882900e201d4052866b0cda010416485c300c20b3c2a381bb016e0c0403981450506169404140b780c6006c03881fb00ea0bbc1568829145a02943368509056600cc302408382b607a2019c0330459010616282c90b860184167807100ea151c0dd81fb07a618442e785c900e60b2c15d83ef01061064001804080e713bc180814500e60fcc1c485130ec21bc416080b70f6d00962e18061059e)) (q (ReplayFast.packedGroup 6 0x3e14e880a801300140018007001a0b844218009001e2c040048854801f1efc3d780e10f79002600387b7000e2c5c421800f002e003c0028167108610fc003800d022e02ec58b847d04ca0ba4178834106221fc406a81d5141609fc1f6833902da027c37783330d6600ac016868b1166114c08880dd0052046c0048139020e064c33b4017800a059c21f847d04ca003400a82e905c2207403381df003e279c1ad86e70dde17b42f8802d00621acc34580dd023603f400c80170dfa282c10d82f70336077412d808a8033023c2af400f800a059c421843f001a001c58b847d04ca000c284855d0432167c4a1801d036a09fc06a837b067205b40cb86e70dde20742ed86b3005a00c411389fd0d1622cc06e824d023603f408e808b090a0aa2005c1690471001603f80190aba0734019800f001a004c170802500321574002800b10aa081408f85db0bc2006c0018843063602a427e89fd11da079c02f843b05a20c1c01c881d0f9a078437a885704fa202a010c33d1039006600d8019004a054200cc025004e00641348850803300943f18837001a004c17080270036214400c82ab0041006600781bb004e13bc00d8a69001a004c170800312660064010c7cd014604c44054019830e0c2c18c81570075003e00380030042008c007882905ea006407b814b159a2102007c025005e00d42b3821f001d00d641b800d05c2202c019802f004a0084505801b000607940f886d10da622743ac824302a2215c11182a3036100ce01287e2805f0084012801b004e074c0a840238046006c01280211416009c001884303b21a143ca8857123a2142013ca6911ad008e0118025801a001c001856905d220a40e680f680470084011854305b62142011c01b0042087c007806b14160764376888d04421f7c17987e6804300342ae802110520b8417480230009002e2ae80211052003400589430b3e29341bd85e105a623b2002c1cd0009008e006802110520ba401187e28043001c001802101ed008e2ae821f03f6003c0118836801f001c001800e80470034170801b006e2a0440540218aba0732007ca570041003600387b70022009c006800f1052008c230826b09de02e40178185103a0094240804c804b00943e6402f804a003c414826b004e0034008846109de008c05c820508860e1c0ac802f006e03cc3e6402f805e2b4c3f1402f8fc6003c414826b004e0034008846109de008c05c8205070e001c012837f0292063c03b805d0ad207e2012c00f105209ac013800d0022118427780230172081428483b1037e2cac405838706fe0b7c582826d04a21f8c2b4807a80470094006802708c2008c2c5838d0152070401786910bea17c40c88b2c805f07042c5873f0e761bc4446809d1659008e0138461071a003c4148441001a081401181c5015220740b087cc804f000c42b800d001e20a441b89eb088e210c115843b003629ec40e826303121f32012c2bd1085008e0078829040a2cac181400d801a08ac41b8615001a29a4421846106ba001c02487b6801b0034230401d836a2342006c35d000e00343db401b800e1eda006c181001a20da00bc34101c6076c317819f07a5003600780490376215407788d10f99001e001800d00de001a006c601000f02c4237801311462144009884305d609ac00387e3106e06ec17582070262050c060809901e1001e006829b000e004c17581f50c32005c044801d001a0a6c003801305d6062c0fa8619002e022400d8003059e0c5c3a08300803b2834405401b80b6054c00e4017831625d42eb817b062d004e414800f80320042006c003001a07fc00788290032205417382ff0c31003e16c800d801a003c40580d90fc5003e00680031052006440a82e30fd90036006881d0022006441482eb001e035418881650c25003e0088019105200fc006881d05d60a1c0d7800f0692004a007c00f101d004e175893b019a25d41c280e71515003e40380d110250036178801b001a005c2a4800f0022215400c862d0c5e20a4428880b07a613bc1c6813f0026067a00dc003007e20a400c8815114a213200bc00d0a92003c42a8011003220a40718851101613bc1c6813f0027060c18e80ad0f9900460018856801f0034311804310a1003641b8007800606bc4e0882905ce006440a4003802e1f8c009862b000621440208017000e09a400781bb002200341c682f30ec21bc445e82b9017e20742fa80ab08b900360208836800f003400340138082004c41b400d801a006a009c00f00262154001885100462b643f140238026001c42a800310a2003c02082ed05c609ac41b880b0a8a00f200dc00704d607fc17682568023003c20d80410b32004a001c00f000e004c00d88290e0a23b4173843b00062074011880b00222152011c0070e0a0b9c4058013001e001c571870511da000c40e801b1052157420d806905ce10ec011862b063e1f8c01980d68047075c4058027004a18ac0114027836a0b32012c0110fd5008e526894302fe099c07d4003800e1c14173880b000e23b4007841b00d2006c414802303ca009c01780250166000c08a80338dea21c40b187cc80070ad4001802f000e23b438280ed01d2004c00d8829064a2a2401985ff012e043c33880fe8067047c31b855d001e106c02086050a36036c04a83e102661782017c1c9025d) (q (ReplayFast.packedGroup 4 0x5dc183832912220cd40288345044a0bf41e984a90255002e00682e1000e003c005816b10a1002e008800908360db40778854800f0034170880b000e1edc0018857001200341748047075600440cc855d04ca0b840018837069a002c00a8017020607c200bc1b5023e005a00ac00d05d20024023883704ca0b842ae83ab000600440cc834d000a2154005854903ca00dc221881d0446028419e80650df20e240af84c90d3e0ef2005c2270016008412c40118f9a0024008804704ca0014001801b106e215c419801d0d66086445489ed10a9004600487cd159a0034170880b10a2099400280070f6e028c4e686ef0d6e1ae441b400980121f34421800500362c04008801501aa215200bc30f035606d418a82051222069c1c140158b02005442a8011061e16942ca81b307a500564218005003610fc00680a900060b84132880b001e005423d8857002e187401b8289169607f40d681b90dea1acc33a810105f5005e002884308f6006c21f800d0152000c17082651016003c00a88570c3a0a2431f8b4b037606b40dc878f0f361e5437a86b3018e1ce408089c506860472008c01b103a001400682e104ca210c004880b001e0054054843f037a1b9c377889d0dfa1adc45989910676040405e86990d021aec4a88011067a256c17c80c50209) (ReplayFast.packedGroup 1 0x26000c42b80110012002c00084ab0625000642a80050022002c5958205000600341708009000e202c08b826510a206ec000881d01f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1723561 : (runProg 6 (evenMask 217) (s1723561,get4 s1723561 0) p1723561).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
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
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h43 h56 h58 h64 h90 h107 h122 h123 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3923 u43 43) u107 107)
  have u67 := (R (R Z3924 u43 43) u107 107)
  have u26 := (R (R (R Z4026 u43 43) u90 90) u107 107)
  have u33 := (R (R Z4087 u43 43) u107 107)
  have u97 := (R (R Z4088 u43 43) u107 107)
  have u39 := (R (R Z4116 u43 43) u107 107)
  have u103 := (R (R Z4117 u43 43) u107 107)
  have u120 := (R (R (R Z4143 u43 43) u56 56) u107 107)
  have good : Claims4 f s1723561 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4015,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R Z991 u28 28),(R u120 Z2053 120),(R u121 Z2943 121)⟩,⟨(R u71 Z370 71),Z1210,Z2345,Z3328⟩,⟨Z609,Z1494,(R u121 Z2525 121),Z3593⟩,⟨Z796,(R Z1655 u128 128),Z2753,Z3835⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4059,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1051,(R Z2138 u58 58),(R u57 Z3111 57)⟩,⟨(R u26 Z450 26),(R u57 (R u26 Z1244 26) 57),Z2369,Z3390⟩,⟨Z680,(R Z1547 u90 90),(R Z2592 u122 122),Z3656⟩,⟨(R u65 Z847 65),Z1758,(R u120 Z2791 120),Z3882⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4113,(R Z191 u67 67),(R Z191 u67 67)⟩,Z1121,Z2238,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨Z493,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z2430 u103 103) u107 107),Z3449⟩,⟨(R u7 Z723 7),Z1569,(R Z2645 u123 123),Z3733⟩,⟨(R u26 Z882 26),Z1849,(R u120 Z2837 120),Z3960⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4153,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R u71 Z1165 71),(R u101 Z2304 101),(R Z3234 u64 64)⟩,⟨(R Z571 u28 28),(R u124 Z1427 124),Z2479,Z3531⟩,⟨Z765,Z1594,(R u120 Z2686 120),Z3783⟩,⟨Z922,(R u101 Z1932 101),(R (R u120 Z2911 120) u128 128),Z3990⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4041,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R Z996 u28 28),(R Z2059 u103 103),(R u57 Z3012 57)⟩,⟨(R u1 Z395 1),Z1220,Z2349,Z3335⟩,⟨Z628,Z1498,Z2541,Z3614⟩,⟨Z801,Z1712,Z2770,Z3861⟩⟩,⟨⟨⟨Z87,(R (R Z4071 u43 43) u107 107),Z87,Z87⟩,(R Z1075 u69 69),(R Z2143 u58 58),(R u57 Z3124 57)⟩,⟨(R u26 Z456 26),(R u57 Z1251 57),Z2373,Z3412⟩,⟨Z701,Z1555,Z2604,Z3665⟩,⟨Z859,(R (R (R (R Z1787 u3 3) u33 33) u39 39) u43 43),(R u120 Z2795 120),Z3939⟩⟩,⟨⟨⟨Z267,Z4135,Z267,Z267⟩,Z1127,(R u124 Z2265 124),Z3193⟩,⟨(R (R Z515 u3 3) u43 43),(R Z1364 u28 28),Z2437,Z3477⟩,⟨(R u71 Z739 71),Z1580,Z2657,Z3756⟩,⟨Z897,Z1869,(R u120 Z2886 120),Z3968⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4167,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1172 71),(R u101 Z2320 101),(R (R Z3258 u123 123) u128 128)⟩,⟨Z582,(R u124 Z1438 124),(R Z2486 u128 128),Z3564⟩,⟨Z772,Z1600,(R u124 (R u120 Z2691 120) 124),Z3792⟩,⟨Z935,(R u101 Z1937 101),(R u57 Z2922 57),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4045,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1013,(R (R Z2086 u33 33) u43 43),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨(R u65 Z415 65),(R u120 Z1224 120),Z2358,Z3353⟩,⟨Z644,Z1530,(R Z2563 u58 58),Z3618⟩,⟨Z809,Z1728,(R Z2776 u56 56),Z3874⟩⟩,⟨⟨⟨Z158,Z4077,Z158,Z158⟩,Z1080,Z2154,(R u121 Z3138 121)⟩,⟨Z462,(R u121 Z1277 121),Z2382,Z3432⟩,⟨Z705,Z1559,Z2615,Z3689⟩,⟨(R u26 Z869 26),Z1818,Z2799,Z3945⟩⟩,⟨⟨⟨Z287,(R (R Z4141 u43 43) u107 107),Z287,Z287⟩,(R u7 Z1135 7),(R Z2271 u107 107),(R Z3209 u122 122)⟩,⟨(R (R Z545 u67 67) u107 107),Z1372,(R Z2460 u64 64),Z3508⟩,⟨(R u71 Z746 71),Z1584,Z2677,Z3762⟩,⟨Z909,(R u101 Z1901 101),(R u120 Z2895 120),Z3974⟩⟩,⟨⟨Z360,Z1184,Z2332,Z3317⟩,⟨Z593,Z1447,(R u57 Z2493 57),Z3570⟩,⟨Z777,(R (R Z1627 u28 28) u30 30),(R u37 Z2703 37),Z3820⟩,⟨Z952,(R u101 Z1941 101),(R u57 Z2926 57),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4053,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1025,(R (R Z2112 u97 97) u107 107),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩,⟨Z440,Z1229,Z2365,Z3384⟩,⟨Z653,Z1540,Z2579,Z3642⟩,⟨(R u1 Z823 1),(R Z1735 u33 33),Z2784,Z3878⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4107,(R Z163 u3 3),(R Z163 u3 3)⟩,Z1104,(R Z2169 u122 122),(R u121 Z3149 121)⟩,⟨Z484,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z2408 u39 39) u43 43),Z3439⟩,⟨(R u7 Z716 7),Z1564,Z2633,Z3710⟩,⟨(R u26 Z878 26),Z1842,(R (R Z2829 u39 39) u56 56),Z3954⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z4147,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R u7 Z1145 7),(R u37 Z2285 37),Z3230⟩,⟨Z553,(R Z1391 u123 123),Z2466,Z3515⟩,⟨Z758,Z1589,(R u124 Z2681 124),Z3776⟩,⟨(R Z916 u90 90),(R u37 Z1908 37),(R (R u120 Z2906 120) u128 128),Z3980⟩⟩,⟨⟨(R u71 Z366 71),Z1196,Z2340,Z3322⟩,⟨Z598,(R Z1470 u30 30),(R Z2511 u33 33),Z3577⟩,⟨Z788,Z1633,(R u37 Z2716 37),Z3824⟩,⟨(R Z969 u67 67),(R (R Z2034 u39 39) u56 56),(R u121 Z2939 121),(R (R Z4009 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4034,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z992 u28 28),(R u120 Z2054 120),(R u121 Z2944 121)⟩,⟨Z386,(R u120 Z1212 120),Z2346,Z3331⟩,⟨(R Z620 u5 5),Z1495,(R u121 Z2529 121),Z3596⟩,⟨Z798,(R Z1656 u128 128),Z2758,Z3841⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4060,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1054,(R Z2140 u58 58),(R u57 Z3112 57)⟩,⟨(R u26 Z452 26),(R u57 (R u26 Z1245 26) 57),Z2370,Z3395⟩,⟨Z682,(R Z1552 u90 90),(R Z2593 u122 122),Z3658⟩,⟨(R u65 Z849 65),(R Z1760 u97 97),(R u120 Z2792 120),Z3883⟩⟩,⟨⟨⟨Z247,(R (R Z4132 u43 43) u107 107),Z247,Z247⟩,Z1123,Z2241,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨Z494,Z1341,(R (R Z2433 u103 103) u107 107),Z3456⟩,⟨(R u7 Z725 7),Z1571,Z2647,Z3746⟩,⟨(R u26 Z884 26),Z1855,(R u120 Z2841 120),Z3961⟩⟩,⟨⟨⟨Z334,Z4156,Z334,Z334⟩,(R u71 Z1167 71),(R u101 Z2310 101),Z3251⟩,⟨(R Z572 u28 28),Z1428,(R Z2482 u128 128),Z3545⟩,⟨Z768,Z1595,(R u124 Z2687 124),Z3784⟩,⟨Z924,(R u101 Z1933 101),(R u57 Z2919 57),(R (R Z3991 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4042 u43 43) u107 107),Z35,Z35⟩,Z998,Z2064,(R u57 Z3014 57)⟩,⟨(R u1 Z398 1),(R u120 Z1221 120),Z2351,Z3337⟩,⟨Z631,Z1499,Z2548,Z3615⟩,⟨Z803,Z1724,Z2771,Z3866⟩⟩,⟨⟨⟨Z141,Z4072,Z141,Z141⟩,Z1076,Z2144,(R u121 Z3132 121)⟩,⟨(R u26 Z457 26),(R u57 Z1253 57),Z2374,Z3424⟩,⟨Z702,Z1556,Z2607,Z3666⟩,⟨Z864,(R (R (R (R Z1813 u67 67) u97 97) u103 103) u107 107),Z2796,Z3940⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4138,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1128,(R u124 Z2266 124),(R (R Z3205 u122 122) u128 128)⟩,⟨(R (R Z519 u3 3) u43 43),(R Z1365 u28 28),Z2439,Z3488⟩,⟨(R u71 Z740 71),Z1581,Z2663,Z3757⟩,⟨Z902,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u120 Z2888 120),Z3971⟩⟩,⟨⟨(R u7 Z341 7),(R u71 Z1174 71),Z2325,(R (R Z3259 u123 123) u128 128)⟩,⟨Z584,(R u124 Z1439 124),(R Z2487 u128 128),Z3566⟩,⟨Z774,Z1604,(R u120 Z2692 120),Z3810⟩,⟨(R Z940 u3 3),(R u101 Z1938 101),(R u57 Z2923 57),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4048,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1018,(R u121 Z2096 121),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨(R u65 Z424 65),(R u120 Z1226 120),Z2359,Z3372⟩,⟨(R Z647 u69 69),Z1534,(R Z2565 u58 58),Z3619⟩,⟨Z811,Z1729,(R u120 Z2780 120),Z3875⟩⟩,⟨⟨⟨Z159,Z4078,Z159,Z159⟩,(R Z1098 u30 30),(R Z2164 u122 122),(R u121 Z3142 121)⟩,⟨Z467,(R u121 Z1279 121),Z2385,Z3433⟩,⟨(R u7 Z707 7),Z1560,Z2616,Z3701⟩,⟨(R u26 Z873 26),Z1822,Z2806,Z3948⟩⟩,⟨⟨⟨Z288,(R (R Z4142 u43 43) u107 107),Z288,Z288⟩,(R u7 Z1137 7),Z2276,(R (R Z3210 u122 122) u128 128)⟩,⟨Z546,Z1373,(R Z2461 u64 64),Z3509⟩,⟨(R u71 Z748 71),Z1585,(R u124 (R u120 Z2678 120) 124),Z3763⟩,⟨(R Z911 u90 90),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u120 Z2897 120),Z3975⟩⟩,⟨⟨(R u71 Z362 71),Z1187,Z2335,Z3318⟩,⟨Z594,Z1461,(R u57 Z2497 57),Z3572⟩,⟨Z778,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u37 Z2706 37),Z3821⟩,⟨Z958,Z1957,(R u57 Z2927 57),Z4002⟩⟩⟩,⟨⟨⟨⟨Z61,Z4056,Z61,Z61⟩,Z1028,Z2117,Z3105⟩,⟨(R u26 Z443 26),Z1235,Z2366,Z3385⟩,⟨(R Z675 u30 30),Z1541,(R Z2588 u122 122),Z3651⟩,⟨Z833,Z1750,Z2786,Z3879⟩⟩,⟨⟨⟨Z183,Z4108,Z183,Z183⟩,Z1107,Z2223,(R u121 Z3150 121)⟩,⟨(R Z489 u90 90),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z2411,Z3443⟩,⟨(R u7 Z719 7),Z1565,(R Z2641 u123 123),Z3712⟩,⟨(R u26 Z879 26),Z1843,(R (R Z2830 u39 39) u56 56),Z3955⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4148,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1146 7),(R u37 Z2291 37),Z3231⟩,⟨(R Z567 u28 28),(R Z1392 u123 123),Z2468,Z3521⟩,⟨Z759,Z1590,(R u124 Z2682 124),Z3778⟩,⟨Z917,(R u37 Z1910 37),(R (R u120 Z2907 120) u128 128),Z3982⟩⟩,⟨⟨(R u71 Z367 71),Z1199,Z2341,Z3324⟩,⟨Z599,(R Z1472 u30 30),(R u121 Z2516 121),Z3579⟩,⟨Z790,Z1643,(R u101 Z2729 101),Z3825⟩,⟨Z970,(R (R Z2035 u39 39) u56 56),(R u121 Z2940 121),Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4035,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z994 u28 28),(R u120 Z2056 120),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R u1 Z389 1),(R u120 Z1215 120),Z2347,Z3333⟩,⟨(R Z621 u5 5),Z1496,(R u121 Z2532 121),Z3610⟩,⟨Z799,(R Z1657 u128 128),Z2760,Z3850⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4067,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1058,(R Z2141 u58 58),(R u57 Z3118 57)⟩,⟨Z453,(R u57 Z1248 57),Z2371,Z3401⟩,⟨Z699,Z1553,Z2594,Z3661⟩,⟨(R u65 Z853 65),(R Z1761 u97 97),(R u120 Z2793 120),Z3884⟩⟩,⟨⟨⟨Z261,Z4133,Z261,Z261⟩,Z1125,(R u124 Z2261 124),(R (R Z3183 u30 30) u58 58)⟩,⟨Z496,Z1358,(R (R Z2434 u103 103) u107 107),Z3467⟩,⟨Z728,Z1572,Z2650,Z3753⟩,⟨Z887,Z1865,Z2850,Z3963⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4157,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u71 Z1169 71),(R u101 Z2313 101),Z3253⟩,⟨Z576,(R u124 Z1429 124),(R Z2484 u128 128),Z3550⟩,⟨Z770,Z1597,(R u124 Z2688 124),Z3786⟩,⟨Z926,(R u101 Z1934 101),(R u57 Z2920 57),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4043,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1001,(R u57 Z2070 57),(R (R Z3024 u43 43) u60 60)⟩,⟨(R u1 Z404 1),Z1222,Z2353,Z3339⟩,⟨Z635,Z1528,Z2554,Z3616⟩,⟨Z804,Z1726,Z2772,Z3868⟩⟩,⟨⟨⟨Z155,Z4073,Z155,Z155⟩,Z1077,Z2145,(R u121 Z3136 121)⟩,⟨(R u26 Z459 26),(R u121 Z1274 121),Z2375,Z3425⟩,⟨Z703,Z1557,Z2613,Z3668⟩,⟨(R u26 Z866 26),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2797,Z3941⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4139,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1129,(R u124 Z2268 124),(R (R Z3206 u122 122) u128 128)⟩,⟨Z525,(R Z1366 u28 28),Z2457,Z3501⟩,⟨(R u71 Z742 71),Z1582,(R u120 Z2674 120),Z3759⟩,⟨Z903,(R u101 Z1891 101),(R u120 Z2891 120),(R (R Z3972 u43 43) u107 107)⟩⟩,⟨⟨(R u7 Z342 7),(R u71 Z1175 71),Z2329,(R (R Z3260 u123 123) u128 128)⟩,⟨Z588,(R u124 Z1440 124),Z2488,Z3568⟩,⟨Z775,Z1606,(R u124 Z2693 124),Z3816⟩,⟨(R Z943 u3 3),(R u101 Z1939 101),(R u57 Z2924 57),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4049,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1021,(R u121 Z2100 121),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨(R u65 Z431 65),(R u120 Z1227 120),Z2361,Z3375⟩,⟨(R Z651 u69 69),Z1535,(R Z2566 u58 58),Z3620⟩,⟨(R u1 Z814 1),Z1732,(R u120 Z2781 120),Z3876⟩⟩,⟨⟨⟨Z160,Z4105,Z160,Z160⟩,(R Z1102 u30 30),(R Z2166 u122 122),(R u121 Z3143 121)⟩,⟨Z473,(R u121 Z1280 121),Z2392,Z3434⟩,⟨(R u7 Z710 7),Z1562,Z2618,Z3707⟩,⟨(R u26 Z875 26),Z1828,Z2817,Z3951⟩⟩,⟨⟨⟨Z290,(R (R Z4145 u43 43) u107 107),Z290,Z290⟩,(R u7 Z1139 7),(R u37 Z2278 37),Z3211⟩,⟨Z548,(R Z1389 u123 123),Z2462,Z3510⟩,⟨(R u71 Z749 71),Z1586,(R u120 Z2679 120),Z3769⟩,⟨(R Z912 u90 90),Z1905,(R u120 Z2898 120),Z3978⟩⟩,⟨⟨(R u71 Z364 71),Z1193,Z2336,Z3319⟩,⟨Z595,(R Z1468 u30 30),(R u57 Z2499 57),Z3574⟩,⟨Z780,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u37 Z2710 37),Z3822⟩,⟨(R Z964 u67 67),Z2011,(R u57 Z2928 57),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R Z4057 u43 43) u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1032,Z2122,(R u57 Z3106 57)⟩,⟨Z444,(R u57 (R u26 Z1239 26) 57),Z2367,Z3386⟩,⟨(R Z678 u30 30),Z1542,(R Z2589 u122 122),Z3653⟩,⟨(R u65 Z840 65),Z1755,Z2788,Z3880⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4109,(R Z188 u67 67),(R Z188 u67 67)⟩,Z1109,Z2234,Z3158⟩,⟨(R Z490 u90 90),(R (R (R u26 Z1312 26) u28 28) u58 58),Z2418,Z3445⟩,⟨(R u7 Z720 7),Z1566,(R Z2642 u123 123),Z3713⟩,⟨Z880,Z1844,(R u120 Z2833 120),Z3958⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4151,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1148 7),(R u37 Z2296 37),(R Z3232 u64 64)⟩,⟨(R Z569 u28 28),(R Z1393 u123 123),Z2472,Z3522⟩,⟨Z761,Z1591,(R u124 (R u120 Z2684 120) 124),Z3780⟩,⟨Z919,(R u37 Z1911 37),(R (R u120 Z2909 120) u128 128),Z3984⟩⟩,⟨⟨(R u71 Z368 71),(R Z1205 u56 56),Z2342,Z3325⟩,⟨Z602,Z1487,(R u121 Z2519 121),Z3589⟩,⟨Z794,Z1644,(R u101 Z2742 101),Z3830⟩,⟨Z971,(R u120 Z2049 120),(R u121 Z2941 121),Z4011⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4038,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z995 u28 28),(R u120 Z2057 120),(R u57 Z3010 57)⟩,⟨(R u1 Z392 1),(R u120 Z1217 120),Z2348,Z3334⟩,⟨(R Z625 u5 5),Z1497,(R Z2537 u97 97),Z3613⟩,⟨Z800,(R Z1658 u128 128),Z2762,Z3854⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4070,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1072 u69 69),(R Z2142 u58 58),(R u57 Z3123 57)⟩,⟨(R u26 Z454 26),(R u57 Z1250 57),Z2372,Z3408⟩,⟨Z700,Z1554,Z2601,Z3663⟩,⟨(R u65 Z856 65),(R Z1763 u97 97),(R u120 Z2794 120),Z3886⟩⟩,⟨⟨⟨Z264,Z4134,Z264,Z264⟩,Z1126,(R u124 Z2263 124),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨Z499,(R Z1363 u28 28),Z2435,Z3469⟩,⟨(R u71 Z736 71),Z1579,Z2651,Z3754⟩,⟨Z891,Z1867,(R Z2858 u103 103),Z3964⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4160,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1171 71),(R u101 Z2317 101),Z3257⟩,⟨Z579,(R u124 Z1430 124),(R Z2485 u128 128),Z3563⟩,⟨Z771,Z1598,(R u124 (R u120 Z2690 120) 124),Z3789⟩,⟨Z932,(R u101 Z1936 101),(R u57 Z2921 57),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4044,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1010,(R u57 Z2074 57),(R u124 Z3098 124)⟩,⟨Z410,(R u120 Z1223 120),Z2356,Z3341⟩,⟨Z637,Z1529,(R Z2562 u58 58),Z3617⟩,⟨Z806,Z1727,Z2773,Z3873⟩⟩,⟨⟨⟨Z156,Z4074,Z156,Z156⟩,Z1079,Z2148,(R u121 Z3137 121)⟩,⟨(R u26 Z460 26),(R u121 Z1276 121),Z2377,Z3427⟩,⟨Z704,Z1558,Z2614,Z3670⟩,⟨Z868,(R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107),Z2798,Z3943⟩⟩,⟨⟨⟨Z285,(R (R Z4140 u43 43) u107 107),Z285,Z285⟩,(R u7 Z1132 7),(R u124 Z2269 124),(R (R Z3207 u122 122) u128 128)⟩,⟨(R (R Z541 u67 67) u107 107),Z1369,(R Z2458 u64 64),Z3506⟩,⟨(R u71 Z745 71),Z1583,(R u124 Z2675 124),Z3760⟩,⟨Z906,(R u101 Z1892 101),(R u120 Z2892 120),Z3973⟩⟩,⟨⟨(R u7 Z344 7),Z1182,Z2330,(R (R Z3262 u123 123) u128 128)⟩,⟨Z589,(R Z1441 u90 90),(R u57 Z2490 57),Z3569⟩,⟨Z776,Z1614,Z2700,Z3818⟩,⟨Z950,(R u101 Z1940 101),(R u57 Z2925 57),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4050,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1022,(R u121 Z2109 121),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨Z436,(R u120 Z1228 120),Z2362,Z3382⟩,⟨Z652,Z1536,(R Z2567 u58 58),Z3632⟩,⟨(R u1 Z817 1),(R Z1734 u33 33),(R u120 Z2783 120),Z3877⟩⟩,⟨⟨⟨Z161,(R (R Z4106 u43 43) u107 107),Z161,Z161⟩,Z1103,(R Z2168 u122 122),(R u121 Z3144 121)⟩,⟨Z479,(R (R (R u26 Z1309 26) u28 28) u30 30),(R (R Z2404 u39 39) u43 43),Z3437⟩,⟨(R u7 Z714 7),Z1563,Z2620,Z3708⟩,⟨Z877,Z1840,Z2824,(R (R Z3952 u43 43) u107 107)⟩⟩,⟨⟨⟨Z293,(R (R Z4146 u43 43) u107 107),Z293,Z293⟩,(R u7 Z1141 7),(R u37 Z2281 37),Z3225⟩,⟨Z551,(R Z1390 u123 123),Z2465,Z3512⟩,⟨(R u71 Z751 71),Z1588,(R u120 Z2680 120),Z3775⟩,⟨(R Z914 u90 90),(R u37 Z1907 37),(R u120 Z2904 120),Z3979⟩⟩,⟨⟨(R u71 Z365 71),Z1194,Z2339,Z3321⟩,⟨Z597,(R Z1469 u30 30),(R u57 Z2503 57),Z3575⟩,⟨Z787,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u37 Z2712 37),Z3823⟩,⟨(R Z966 u67 67),Z2029,(R (R u57 Z2929 57) u58 58),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4058,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1046 u5 5),Z2126,(R u57 Z3110 57)⟩,⟨(R u26 Z446 26),(R u57 (R u26 Z1242 26) 57),Z2368,Z3388⟩,⟨Z679,Z1546,(R Z2591 u122 122),Z3654⟩,⟨(R u65 Z843 65),Z1756,(R u120 Z2790 120),Z3881⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4112,(R Z190 u67 67),(R Z190 u67 67)⟩,Z1113,Z2236,(R (R Z3179 u58 58) u64 64)⟩,⟨(R Z492 u90 90),(R (R (R u26 Z1313 26) u30 30) u58 58),Z2424,Z3446⟩,⟨(R u7 Z722 7),Z1568,(R Z2644 u123 123),Z3715⟩,⟨(R u26 Z881 26),Z1846,(R u120 Z2834 120),Z3959⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4152,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1163 71),Z2299,(R Z3233 u64 64)⟩,⟨(R Z570 u28 28),Z1426,Z2474,Z3524⟩,⟨Z764,Z1592,(R u120 Z2685 120),Z3782⟩,⟨Z921,(R u37 Z1913 37),(R (R u120 Z2910 120) u128 128),Z3987⟩⟩,⟨⟨(R u71 Z369 71),Z1209,Z2343,Z3327⟩,⟨Z605,Z1489,(R u121 Z2523 121),Z3591⟩,⟨Z795,(R Z1654 u128 128),Z2748,Z3833⟩,⟨Z989,(R u120 Z2051 120),(R u121 Z2942 121),Z4012⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1723561 ok1723561)
