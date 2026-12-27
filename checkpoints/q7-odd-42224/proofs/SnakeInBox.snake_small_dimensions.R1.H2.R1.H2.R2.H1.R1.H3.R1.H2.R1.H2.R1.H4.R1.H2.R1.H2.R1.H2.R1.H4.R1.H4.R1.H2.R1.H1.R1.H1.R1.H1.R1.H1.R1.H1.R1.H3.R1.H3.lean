import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s1724139 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 8560118009301034123428) (lf 121510666272924) (lf 1105972)) (node (lf 3288473609) (lf 855785096552530086) (lf 15638241449) (lf 13422805064)) (node (lf 119307280507029) (lf 7822338331541218279556) (lf 3482023) (lf 119307280507029)) (node (lf 53330676293657) (lf 14295916691) (lf 3227973) (lf 53330676293657))) (node (node (lf 9463472261) (lf 6936768500368374268044) (lf 12986944727638820388896) (lf 10469408796)) (node (lf 7748434236364146507923) (lf 855786745484361882) (lf 15906726117) (lf 126459138850916)) (node (lf 102815008792731) (lf 99135754527523827993837576) (lf 3375385) (lf 102815008792731)) (node (lf 55528894275619) (lf 972894631594852500) (lf 3424597) (lf 55528894275619))) (node (node (lf 22541666164741) (lf 35737416622125) (lf 1044961022799544484) (lf 647220)) (node (lf 117108525703317) (lf 105015844126878) (lf 1908945) (lf 117108525703317)) (node (lf 8117414157133615939732) (lf 1679437) (lf 3424553) (lf 8117414157133615939732)) (node (lf 774711505958748292) (lf 48934106603593) (lf 3514795) (lf 774711505958748292))) (node (node (lf 7379454313395251101828) (lf 12550824083) (lf 57731273498665) (lf 15435874368)) (node (lf 118208171548823) (lf 55531042054213) (lf 1040475) (lf 118208171548823)) (node (lf 12819095707) (lf 647239) (lf 3424567) (lf 12819095707)) (node (lf 6715398561535624495238) (lf 14967087323) (lf 3482023) (lf 6715398561535624495238)))) (node (node (node (lf 1597573) (lf 8560118009301034107016) (lf 69825498701911) (lf 1695879)) (node (lf 10805715085) (lf 855784546461073558) (lf 15638012073) (lf 1032271)) (node (lf 101715631349897) (lf 56630687899719) (lf 3195149) (lf 101715631349897)) (node (lf 88521290514584) (lf 1744981) (lf 3375433) (lf 88521290514584))) (node (node (lf 11074183301) (lf 1433647) (lf 15772475619) (lf 126454307012636)) (node (lf 29139004465171) (lf 1564735) (lf 15906480301) (lf 15436071014)) (node (lf 120409073868947) (lf 128106595147913) (lf 3522841) (lf 120409073868947)) (node (lf 55528894308389) (lf 1540282755513507910) (lf 3359063) (lf 55528894308389))) (node (node (lf 40134926016521) (lf 35737416572945) (lf 61029808136231) (lf 15435874356)) (node (lf 17044108140563) (lf 175926223028272) (lf 1859795) (lf 17044108140563)) (node (lf 2214846487) (lf 6241755205) (lf 3211569) (lf 2214846487)) (node (lf 30239321546787) (lf 53332287332425) (lf 3457381) (lf 30239321546787))) (node (node (lf 95118293082253) (lf 169328347742228) (lf 15638257893) (lf 14228676692)) (node (lf 118209782210711) (lf 97926090784102505085681668) (lf 208915598770268) (lf 118209782210711)) (node (lf 14966841503) (lf 1827023) (lf 3244351) (lf 14966841503)) (node (lf 22542605918217) (lf 999920078253867162) (lf 3219847) (lf 22542605918217)))) (node (node (node (lf 1597603) (lf 1053937981860438178) (lf 122609909481630) (lf 15436144742)) (node (lf 11879587985) (lf 12416524441) (lf 1071986469458690218) (lf 14228095060)) (node (lf 7969714099905612644488) (lf 127008023060679) (lf 3260687) (lf 7969714099905612644488)) (node (lf 1335331) (lf 1531272257522401300) (lf 3162443) (lf 1335331))) (node (node (lf 188423) (lf 7449468967) (lf 59930430971941) (lf 11275321384)) (node (lf 46732801155093) (lf 35738356211759) (lf 69826438291503) (lf 46732801155093)) (node (lf 10478164982626875817996) (lf 8560262142083443769480) (lf 3391773) (lf 10478164982626875817996)) (node (lf 88255274378863047984037892) (lf 119311441649815) (lf 3490135) (lf 88255274378863047984037892))) (node (node (lf 92919001325701) (lf 11879702697) (lf 128108608643271) (lf 12214845494)) (node (lf 47832447049751) (lf 565315) (lf 1908953) (lf 47832447049751)) (node (lf 4228112407) (lf 14832771277) (lf 3375413) (lf 4228112407)) (node (lf 88859811084653856798556166) (lf 14564384981) (lf 3457383) (lf 88859811084653856798556166))) (node (node (lf 9961593105864873607174) (lf 170428463505430) (lf 15638257865) (lf 1015875)) (node (lf 1253401) (lf 125908377215173) (lf 3187075) (lf 1253401)) (node (lf 53328528793625) (lf 53331750395921) (lf 3375425) (lf 53328528793625)) (node (lf 10920940892388331929636) (lf 53332555767885) (lf 3441021) (lf 10920940892388331929636)))) (node (node (node (lf 4630585349) (lf 103915460059301) (lf 12986944728738600517712) (lf 1106046)) (node (lf 1234000593027235859) (lf 855787295844221098) (lf 68726792429613) (lf 14362312790)) (node (lf 7969822190145161560200) (lf 1646665) (lf 3178773) (lf 7969822190145161560200)) (node (lf 8338730055520019054755) (lf 121510599237829) (lf 3342667) (lf 8338730055520019054755))) (node (node (lf 1237127) (lf 12819226791) (lf 1603338648727093284) (lf 11543756844)) (node (lf 86321931657363) (lf 69823350956063) (lf 1076488969238724782) (lf 86321931657363)) (node (lf 121508719763613) (lf 1794253) (lf 3178789) (lf 121508719763613)) (node (lf 95119098552453) (lf 999917878962077846) (lf 3408225) (lf 95119098552453))) (node (node (lf 110511187435657) (lf 12550856883) (lf 1044962122311188646) (lf 13422362688)) (node (lf 87421443301523) (lf 1728707) (lf 1024107) (lf 87421443301523)) (node (lf 10805829783) (lf 15906611405) (lf 3506485) (lf 10805829783)) (node (lf 127005875314855) (lf 14564368585) (lf 3309933) (lf 127005875314855))) (node (node (lf 1433759) (lf 101717107859607) (lf 1908965) (lf 116561655005256)) (node (lf 10330320810210796666888) (lf 117111747289221) (lf 3326211) (lf 10330320810210796666888)) (node (lf 35736342732817) (lf 14027432081) (lf 3506497) (lf 35736342732817)) (node (lf 101716168335525) (lf 68725987057693) (lf 3383707) (lf 101716168335525))))) (node (node (node (node (lf 1106053) (lf 8560081976655523119240) (lf 1826911) (lf 1105984)) (node (lf 3288604689) (lf 855785096552530070) (lf 128108474212521) (lf 14362001487)) (node (lf 101715631349911) (lf 8412634141899923931268) (lf 3514795) (lf 101715631349911)) (node (lf 53330676293649) (lf 14698602707) (lf 3211591) (lf 53330676293649))) (node (node (lf 10000343173) (lf 8707709976289488486540) (lf 15504023779) (lf 10469507100)) (node (lf 1220629) (lf 103916399599773) (lf 15906726061) (lf 15301836900)) (node (lf 102814874558611) (lf 99135754527527676485877768) (lf 3408153) (lf 102814874558611)) (node (lf 29140078370853) (lf 990909030104334484) (lf 3473749) (lf 29140078370853))) (node (node (lf 40133852209157) (lf 35737416622121) (lf 1062975421309026468) (lf 14227767348)) (node (lf 117108525670533) (lf 105015575691422) (lf 1908913) (lf 117108525670533)) (node (lf 8117414155484147122316) (lf 5436448837) (lf 3457321) (lf 8117414155484147122316)) (node (lf 1026913085091496068) (lf 53332287348809) (lf 3539297) (lf 1026913085091496068))) (node (node (lf 7379454317793767399558) (lf 20669964324) (lf 57731273269289) (lf 1015872)) (node (lf 118209782161559) (lf 55530236715013) (lf 1040443) (lf 118209782161559)) (node (lf 14966579355) (lf 778319) (lf 3473719) (lf 14966579355)) (node (lf 8486285992611741450374) (lf 14832853203) (lf 3252619) (lf 8486285992611741450374)))) (node (node (node (lf 1204359) (lf 102816082665643) (lf 53332690001951) (lf 14228185172)) (node (lf 10805715081) (lf 101717107875993) (lf 1925227) (lf 1695870)) (node (lf 119307817394313) (lf 98530627489893313900199942) (lf 3162383) (lf 119307817394313)) (node (lf 88521290514576) (lf 48933972254741) (lf 3408201) (lf 88521290514576))) (node (node (lf 13221666949) (lf 3288719399) (lf 15504007331) (lf 10469998620)) (node (lf 46732801122323) (lf 35738356244535) (lf 130307497500845) (lf 1032316)) (node (lf 981871590655615122) (lf 128107668906121) (lf 3195163) (lf 981871590655615122)) (node (lf 29140078338053) (lf 1540282755513507862) (lf 3408215) (lf 29140078338053))) (node (node (lf 40134926082057) (lf 11215841098488869093392) (lf 1612349146718330950) (lf 1015860)) (node (lf 47830836387863) (lf 175926223028256) (lf 1859763) (lf 47830836387863)) (node (lf 4228128799) (lf 7315497029) (lf 3244337) (lf 4228128799)) (node (lf 30239724216359) (lf 53332287332377) (lf 3506533) (lf 30239724216359))) (node (node (lf 95118293049477) (lf 169328347742228) (lf 128108608659657) (lf 14362001475)) (node (lf 6715326495144419672198) (lf 97926681079912863791333380) (lf 8523735135) (lf 6715326495144419672198)) (node (lf 1318945) (lf 1958095) (lf 3277119) (lf 1318945)) (node (lf 26940786663433) (lf 1810525) (lf 3375485) (lf 26940786663433)))) (node (node (node (lf 873787397950718084) (lf 1417261) (lf 53332690051153) (lf 1015815)) (node (lf 7674638256168252833928) (lf 101717040758936) (lf 1941613) (lf 14228111444)) (node (lf 7969822190145161576596) (lf 7896134315035445444742) (lf 3293455) (lf 7969822190145161576596)) (node (lf 2617548835) (lf 1531274456545656852) (lf 3195211) (lf 2617548835))) (node (node (lf 319495) (lf 12819243183) (lf 57731139018789) (lf 109962706092076)) (node (lf 46732801187861) (lf 35738356211743) (lf 13503516619794991923246) (lf 46732801187861)) (node (lf 10478164982626875768844) (lf 8560262142083443753096) (lf 3440925) (lf 10478164982626875768844)) (node (lf 95119098552483) (lf 999917878962176198) (lf 3539287) (lf 95119098552483))) (node (node (lf 110511187370117) (lf 11879686313) (lf 131407143526599) (lf 12483264570)) (node (lf 84022336846697872777953286) (lf 581699) (lf 1777849) (lf 84022336846697872777953286)) (node (lf 6375596055) (lf 14832738501) (lf 3391797) (lf 6375596055)) (node (lf 100616656707747) (lf 119311441764505) (lf 3506535) (lf 100616656707747))) (node (node (lf 1302673) (lf 170427993604118) (lf 15638257833) (lf 1597564)) (node (lf 13745439023113) (lf 117111478853765) (lf 3195139) (lf 13745439023113)) (node (lf 53330676293663) (lf 53331750363153) (lf 3408193) (lf 53330676293663)) (node (lf 10920940888539839889416) (lf 68725987057749) (lf 3506557) (lf 10920940888539839889416)))) (node (node (node (lf 4630618117) (lf 95119232770189) (lf 12986944728738600517664) (lf 10201071640)) (node (lf 10134659219) (lf 855787295844221082) (lf 68726792233005) (lf 14362329174)) (node (lf 50029859659795) (lf 57729796874309) (lf 3211543) (lf 50029859659795)) (node (lf 1351717) (lf 119311307415701) (lf 3178833) (lf 1351717))) (node (node (lf 1368199) (lf 16040452263) (lf 1603340847750348836) (lf 524340)) (node (lf 117108257235091) (lf 96114251522628260181950494) (lf 1958125) (lf 117108257235091)) (node (lf 121508719730837) (lf 1794243) (lf 3211559) (lf 121508719730837)) (node (lf 125905692598437) (lf 999917328870719638) (lf 3440993) (lf 125905692598437))) (node (node (lf 110512261243017) (lf 12282388643) (lf 1071984270166769830) (lf 14227767360)) (node (lf 100615582834835) (lf 1859779) (lf 1024091) (lf 100615582834835)) (node (lf 12819112095) (lf 14832738445) (lf 3522869) (lf 12819112095)) (node (lf 127005338427555) (lf 14564368537) (lf 3211631) (lf 127005338427555))) (node (node (lf 927837191354318982) (lf 105015642841255) (lf 15638241481) (lf 117661166649416)) (node (lf 10330573015638421454868) (lf 125907840311429) (lf 3350935) (lf 10330573015638421454868)) (node (lf 53330676293661) (lf 14027399313) (lf 3522881) (lf 53330676293661)) (node (lf 92919941079177) (lf 121510733455517) (lf 3408255) (lf 92919941079177))))) (node (node (node (node (lf 1204357) (lf 8560118005452542083208) (lf 53332690034775) (lf 1597575)) (node (lf 5436219409) (lf 828762948696850582) (lf 1908937) (lf 1015887)) (node (lf 119307817394327) (lf 8412670172895966150788) (lf 3547567) (lf 119307817394327)) (node (lf 88521357631641) (lf 14430134419) (lf 3227975) (lf 88521357631641))) (node (node (lf 11074084997) (lf 8707709974640019669132) (lf 15772459235) (lf 13087506460)) (node (lf 29138736029715) (lf 12685099164) (lf 15906676941) (lf 15301853284)) (node (lf 120407060603027) (lf 110514274869385) (lf 3424537) (lf 120407060603027)) (node (lf 55528357437477) (lf 990910679573102740) (lf 3490133) (lf 55528357437477))) (node (node (lf 22541666230281) (lf 35737416605737) (lf 1062977070777794724) (lf 14362001460)) (node (lf 702645114753925252) (lf 35738356162593) (lf 1712305) (lf 702645114753925252)) (node (lf 8117414157133615890572) (lf 6241787981) (lf 3522857) (lf 8117414157133615890572)) (node (lf 1026915284114751620) (lf 53332287348761) (lf 3375461) (lf 1026915284114751620))) (node (node (lf 9887797121270329483268) (lf 20669964308) (lf 57731139051561) (lf 1032256)) (node (lf 100615985488019) (lf 55531042086981) (lf 876603) (lf 100615985488019)) (node (lf 12819095703) (lf 909391) (lf 3506487) (lf 12819095703)) (node (lf 1384489) (lf 14832853147) (lf 3449251) (lf 1384489)))) (node (node (node (lf 1335431) (lf 102815948431523) (lf 69825498701855) (lf 14362001415)) (node (lf 11879456905) (lf 12416639145) (lf 7449976939) (lf 117661971955796)) (node (lf 119309428072601) (lf 98531217785703672605851654) (lf 3211535) (lf 119309428072601)) (node (lf 88521290481808) (lf 1531274456747122756) (lf 3457353) (lf 88521290481808))) (node (node (lf 13221798021) (lf 4228259887) (lf 15772442787) (lf 10470015004)) (node (lf 29139004497941) (lf 35738356244511) (lf 1957999) (lf 29139004497941)) (node (lf 1286173) (lf 8560262142083443769540) (lf 3244315) (lf 1286173)) (node (lf 55528894341157) (lf 1540279456911376406) (lf 3424599) (lf 55528894341157))) (node (node (lf 84122371432581) (lf 97318524526761) (lf 1612349146718330918) (lf 1032244)) (node (lf 47832447000599) (lf 1441187619047604256) (lf 1728691) (lf 47832447000599)) (node (lf 4228112411) (lf 7315496973) (lf 3309873) (lf 4228112411)) (node (lf 56628003282983) (lf 53332287234073) (lf 3539301) (lf 56628003282983))) (node (node (lf 112711552966797) (lf 1499191) (lf 128108608659625) (lf 14362894422)) (node (lf 7895918115861830975622) (lf 117111747322053) (lf 1720444884026638398) (lf 7895918115861830975622)) (node (lf 35736342749213) (lf 1712209) (lf 3326271) (lf 35736342749213)) (node (lf 26940786647049) (lf 53332555817045) (lf 3391869) (lf 26940786647049)))) (node (node (node (lf 1089541) (lf 59926672416805) (lf 53332690051105) (lf 1106044)) (node (lf 1543675923) (lf 105015911211163) (lf 68726792478821) (lf 125358687682646)) (node (lf 7969822186296669536392) (lf 8486430125394151096454) (lf 3326223) (lf 7969822186296669536392)) (node (lf 11208532131) (lf 12544200349672429617172) (lf 3244363) (lf 11208532131))) (node (node (lf 581639) (lf 11745452199) (lf 59930162274341) (lf 126455380754476)) (node (lf 46732801122309) (lf 69823350956087) (lf 13503584176538449985582) (lf 46732801122309)) (node (lf 121506840682651) (lf 12175328519692063703106) (lf 3490077) (lf 121506840682651)) (node (lf 125905424130211) (lf 999917878962176150) (lf 3318163) (lf 125905424130211))) (node (node (lf 110512261111941) (lf 11879686289) (lf 1071984270166999238) (lf 12483280954)) (node (lf 84023517438318590189256710) (lf 1614019) (lf 15571026104) (lf 84023517438318590189256710)) (node (lf 6375858207) (lf 15906480325) (lf 3424565) (lf 6375858207)) (node (lf 127004935774371) (lf 14564384969) (lf 3539303) (lf 127004935774371))) (node (node (lf 1433745) (lf 1396149973036613654) (lf 15638257865) (lf 1032259)) (node (lf 48929945346069) (lf 125907571875973) (lf 3227907) (lf 48929945346069)) (node (lf 35736342732825) (lf 12396576851988690042896) (lf 3440961) (lf 35736342732825)) (node (lf 10920940892388331929608) (lf 53332555767837) (lf 3539325) (lf 10920940892388331929608)))) (node (node (node (lf 2483200005) (lf 130303739125925) (lf 12986944728738600452128) (lf 10201563160)) (node (lf 10403094675) (lf 855787295844155546) (lf 13429720636300764741676) (lf 1015904)) (node (lf 10404369013426501148690) (lf 57729796874249) (lf 3227927) (lf 10404369013426501148690)) (node (lf 29139809902627) (lf 990910679573217476) (lf 3375445) (lf 29139809902627))) (node (node (lf 1630343) (lf 16040583343) (lf 1062977070778040516) (lf 1597492)) (node (lf 117108525670547) (lf 105015911309487) (lf 1958065) (lf 117108525670547)) (node (lf 6936696433977169445004) (lf 1925339) (lf 3375401) (lf 6936696433977169445004)) (node (lf 125905424130181) (lf 1777753) (lf 3473761) (lf 125905424130181))) (node (node (lf 6198790635083801870468) (lf 12282388627) (lf 1908841) (lf 14362001472)) (node (lf 118207768879251) (lf 1613893) (lf 1024059) (lf 118207768879251)) (node (lf 14966595743) (lf 8707854109071898083468) (lf 3359031) (lf 14966595743)) (node (lf 127005875298467) (lf 14564270233) (lf 3285391) (lf 127005875298467))) (node (node (lf 1187857) (lf 105015642742935) (lf 15638241449) (lf 126457259802696)) (node (lf 10330573015638421454856) (lf 125908377182341) (lf 3416479) (lf 10330573015638421454856)) (node (lf 35736342700049) (lf 14430150867) (lf 3547567) (lf 35736342700049)) (node (lf 101716168335497) (lf 121510330736797) (lf 3441023) (lf 101716168335497))))) (node (node (node (node (lf 1335429) (lf 8560118009301034123400) (lf 69825498701915) (lf 13422878792)) (node (lf 9731940489) (lf 855785096552431766) (lf 1908905) (lf 1695868)) (node (lf 119307280507017) (lf 1630279) (lf 3383707) (lf 119307280507017)) (node (lf 88521223381137) (lf 14698569875) (lf 3342663) (lf 88521223381137))) (node (node (lf 13221568645) (lf 8707709976289488437388) (lf 15369789603) (lf 117658213859356)) (node (lf 46730922074131) (lf 12684984476) (lf 15906676909) (lf 15436054630)) (node (lf 120409073885339) (lf 119310502125705) (lf 3490073) (lf 120409073885339)) (node (lf 29139809902597) (lf 1761367) (lf 3539285) (lf 29139809902597))) (node (node (lf 40133852274697) (lf 35737416605713) (lf 1892455) (lf 15301640244)) (node (lf 1237015) (lf 1441187619047604256) (lf 1071986469257216176) (lf 1237015)) (node (lf 1302559) (lf 7315529805) (lf 3178801) (lf 1302559)) (node (lf 1368103) (lf 48934106505241) (lf 3391845) (lf 1368103))) (node (node (lf 95117487743109) (lf 169328347742228) (lf 15638257893) (lf 13423370312)) (node (lf 118209782145171) (lf 55531042021381) (lf 8389501021) (lf 118209782145171)) (node (lf 14966579351) (lf 1695943) (lf 3522871) (lf 14966579351)) (node (lf 26940786663461) (lf 14967070931) (lf 3187075) (lf 26940786663461)))) (node (node (node (lf 1597587) (lf 129205167038635) (lf 122610177917086) (lf 14362402902)) (node (lf 14026940553) (lf 12416639129) (lf 15906726059) (lf 126458065109076)) (node (lf 6789122479188201341064) (lf 98531217821735768159698950) (lf 3244303) (lf 6789122479188201341064)) (node (lf 88521156264080) (lf 1531274456747122708) (lf 3490121) (lf 88521156264080))) (node (node (lf 7231862348606289805445) (lf 7449485359) (lf 59930430971973) (lf 11275305000)) (node (lf 29138736029701) (lf 69823350956091) (lf 69826438324327) (lf 29138736029701)) (node (lf 10478164982626875818004) (lf 8560262138234951729288) (lf 3277083) (lf 10478164982626875818004)) (node (lf 55528894275589) (lf 12617996333166656798742) (lf 3473751) (lf 55528894275589))) (node (node (lf 92918464454789) (lf 11879702701) (lf 1612345848116068390) (lf 12214829110)) (node (lf 47832446984211) (lf 175926222913568) (lf 15168323762) (lf 47832446984211)) (node (lf 6375596059) (lf 14027432133) (lf 3326257) (lf 6375596059)) (node (lf 56628540153895) (lf 119311441764553) (lf 3359079) (lf 56628540153895))) (node (node (lf 253969) (lf 170428463505446) (lf 1908967) (lf 15436636262)) (node (lf 7896026205551422750854) (lf 125907840344261) (lf 3162371) (lf 7896026205551422750854)) (node (lf 35736342749209) (lf 53331750395977) (lf 3350935) (lf 35736342749209)) (node (lf 57727649128457) (lf 68725987057755) (lf 3416479) (lf 57727649128457)))) (node (node (node (lf 2483101701) (lf 97318390292645) (lf 53332555735073) (lf 1032199)) (node (lf 1812127763) (lf 7010609527555859234970) (lf 68726792429645) (lf 126458199326806)) (node (lf 7969822190145161576584) (lf 8486466157489704943750) (lf 3490067) (lf 7969822190145161576584)) (node (lf 11476983971) (lf 119311307530437) (lf 3293515) (lf 11476983971))) (node (node (lf 1122439) (lf 12819226795) (lf 1603340847951945764) (lf 11543740460)) (node (lf 83418980732527781374738436) (lf 69823350956079) (lf 16040943847) (lf 83418980732527781374738436)) (node (lf 103914654638229) (lf 1679555) (lf 3522845) (lf 103914654638229)) (node (lf 125905692565667) (lf 972895731106496662) (lf 3375457) (lf 125905692565667))) (node (node (lf 92919001391241) (lf 11879653521) (lf 1071984270166999206) (lf 1597504)) (node (lf 84023517546408279781031942) (lf 1630403) (lf 1040509) (lf 84023517546408279781031942)) (node (lf 10805829787) (lf 13758931085) (lf 3473717) (lf 10805829787)) (node (lf 100617059377319) (lf 14564384921) (lf 3195245) (lf 100617059377319))) (node (node (lf 1302663) (lf 105015777091735) (lf 15638257833) (lf 1597566)) (node (lf 18143619768329) (lf 125908377247941) (lf 3252619) (lf 18143619768329)) (node (lf 53328528777241) (lf 14027432137) (lf 3473729) (lf 53328528777241)) (node (lf 10920940892388331913224) (lf 68725987057741) (lf 3359103) (lf 10920940892388331913224)))) (node (node (node (lf 4630683653) (lf 130303739076749) (lf 12986944728738332016672) (lf 10201579544)) (node (lf 10403111059) (lf 846779546229620890) (lf 13429788191944845393964) (lf 1032288)) (node (lf 87421711769747) (lf 99135754527527676485877828) (lf 3277079) (lf 87421711769747)) (node (lf 29140078338083) (lf 990910679573217428) (lf 3391829) (lf 29140078338083))) (node (node (lf 1122313) (lf 1450033) (lf 1062977070778040484) (lf 13422362676)) (node (lf 86321931657349) (lf 105015911309471) (lf 1941713) (lf 86321931657349)) (node (lf 8117288054694580748428) (lf 1053962173398220994) (lf 3408169) (lf 8117288054694580748428)) (node (lf 125905692565637) (lf 53332287348821) (lf 3490145) (lf 125905692565637))) (node (node (lf 7379382255801213173892) (lf 12550824099) (lf 57731273498697) (lf 786496)) (node (lf 100615985504407) (lf 55530505183301) (lf 1040491) (lf 100615985504407)) (node (lf 10671579287) (lf 663631) (lf 3408183) (lf 10671579287)) (node (lf 127005875364007) (lf 1794139) (lf 3342703) (lf 127005875364007))) (node (node (lf 3288473613) (lf 7010591510958326464662) (lf 15638241481) (lf 13422788680)) (node (lf 10330573015638421438472) (lf 8412670172896167502018) (lf 3449251) (lf 10330573015638421438472)) (node (lf 53328528744465) (lf 14698586323) (lf 3178821) (lf 53328528744465)) (node (lf 128104447402121) (lf 121510666338508) (lf 10470088732) (lf 128104447402121))))))
set_option maxRecDepth 524288 in
private def p1724139 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x11bc26a40218d3e1934084861f02d600fc27e869302b20574010869b06fa0f441da4021807e056c0a381090c3e0624045861900be008c013815900c600840128007027219440fe82590caa1374355413982ae056c03c816b019a03f429085270bf217042ae855904e20aac32a813902860e8c15184c9099a18e415086cf0422123c22141398ab217cc2bc816b07d604e435584e9059e098c249823f042a14a2084c14702b605640ae8079011600fc30c810b02120a5c03080070c9a135422e86310d02186433b868b08f211bc35286a9062a078c0d483b9050e1a6c3288309039e07cc22785cf0a790cae13283278db20e3a14bc1090216121c26a41918b320cd20a3c66502b6056430c8677065601540a386510dce07f20a3c03f02d60cac02d861f02b2051c32a864d02ba0aac0c8869309fa1a7a0c8c7630d36141c3aa414782b20cac02a805b0c3e056c30c86770e3207f432881470c5a19dc30c871902ae056c0ac815d011605ac01f868b0c9a02b413285530bde148c07c80cd0d360c9c1c2871f0542004c10682a6828f0cac02d861f02b2056c02a86770c321c640fe865102ae05740a3816b007e185c33a86890d3e193427e86930ec61a6c06683c50eca03f405180af014a148429386f90bf21704009855d0af206443aa82cf00020ac427985e90a1a01c4123863905460a5a27ec3cb01621d92195c08b0c321dd427e86510b3e0174012802700420a4c2cf861f0d5605ac01f869f03121da41de83d907aa0cac349869b07e6033407e87590a4e1a942e085790be60b3c16584e9047e0aac3af8767854619522cfc3dd0ed513f60ad81590c3219dc27e805302121d9a27ec6310c9a1aac1368775011605ac01f86190c3e01740118025004e008427e83bd07b21a4c34f80b107e603fc2cf838e89fb187c355869f0312051c0b584850eb21a940d487770ef213f43494779879602c421844fd82d60e9409c8227047e13f413147778cee1a2c25184a9067e1ddc058869307f60e923bbc6170d1209ac37585530492090c2f78573059613742b54759894e1112218c0ff08621d623bac63102d618e43268773848a0b3c3b8c5730edf17bc2a986d48edb03f439c82ce8ed704243b4c48509a91d9e37382828ecb03fc21982648ec70df419341fd850607f414445c786e60c8a1ddc285050608e42e34327876a0c9c1dd4761819a19423afc493093214a23aec3f3071d1d6e0d482668eb3154c13347578b5214f23aac0cd04e11796184844e8a4b17942924529844e18e2282c5050a51150e28680708a0f157428385710595140628085428ea7076414046bb8d7607da2a0c5e50a81119e233843e8ea307dc16686bb8d7615023a7c0e7050916562ca83348e9b05d4165459f8862167a3a5c04b0c611d2607183b68e8f02c41e5818101f51d0e05983f50e851d1623786a88e870f2417083948e830a2c141444388861a9239fc1d305011cf603682268e77170429342c7850a0a0406382a901f60b1c39cc6bb0a491cde39681bd040a10fc2208355004e0c0239ac1cf04dd1cce018803304e507ce0e7846303e51cc6058826a8b5317e42d4456b80e20aec28885dd0ad514660de8204816f000405b84ef0bce1462397c42305e211ac220472d837a0bf422046b9896e10a422a45a582d60b2a128c25100f50e4e1c982648b231284212843c89e313c42c88334831f17a42794189831201cc0c745a188721ae4131426987e60e4c13445038bca16821c9c5590a0616941c947258a6601ec2aac121057e0a6a299c20b0e4913fe29984ff0aaa09aa395c2f108791ca609186f8852f083414b47278b260cd2392c2bd053114d628185348dcf096c3734723841a0a7a390c259057e0a0a38fc1570e2f0a6c14f815b0e2d09fe0eb82bd04fd1c7635885328e37094c0dd82088e33098412f80128e2f08dc03d4715836a08122e4c4390b9214042ab826a8e27108c21e45318bde14c2375c2cf0df609aa27ec55309fa1baa388c25304111c3e18883b68e1b0aa4150470b87b21352384c1d304b60a12383c48909a91c16009870385aa0b5c19747018466171e0ad807a8a6f141429b434f8bde171a182c331065e0d3c18246ff89fe16ea37ec3f9026514ae2f4852a8ddb1bb42cf46fb8d5e15ca334c66900251be61c080a08def15742fc85208deb01c419a850d0bd2164a379c281050a059407646f189920e5c22046c38d860b3a2dfc5c10b7d1bbe1ed84d48ddb17bc2dc46eb8ae60b3a374c37d076d159e28285668bef17e42fb46e784ba004a372c37d076915862f285608dc70eac370c5fd0bca16b236fc37f099d156e282855a8dbb0df41d944338aa610c62f78522885f10bc2f884ff0aaa16841318433071910be2748431085e1b6e131838d0db31b142ac40bb81760e041cf458780d2089a28ac58709f701c427d85148daf0fe420d46d58346098a369c1870da301a404946cf835a098a366c479094e10fa21ac43509d11b2e0d482628d93060416546c78d6217c2362c5030b491b0e2b985ed8bde17b2360c387099d173e2fc85ce8d7f09bc2b886bd8bf2157235dc5e50ae913de000807109e617a428644f5800213dc27a46b98aae1ade2f085c88af714142bd46b58bde167a359c001066a13d42f185948d6313fc2aa46af8bde154a14ac2a3052a088a356c2f10739) (q (ReplayFast.packedGroup 6 0x15ec2d947b386fa0f4430186e90f1e059c1cf87b187c20da20f3c57b0ab6159c0f382c88f5f120426a47ad88ee13523d5c3ef0b29079e13781e704c51ea623281a905c216823d3c47909a91e9616482cf0e720ac40c186f48f4711a426a47a18492060c167479f8816101437a479d815a05d4218460f814a0992193c0b1064e183a3cdc1a90b411e6615b82b90de91d762ad82628daf02c43ae85a70ab6183a0bbc1770dad1e5e23b845a8ef71dec2dc470787aa1c1a3cac09501a51e4e32a84d70ca51e46204840b0ad51dae3b583ae8f1f0edc1d98167013603aa3bec77d0d9116362b2858d07551e361dc83b7021213340b485dc8dc70a0414282a9018e1b8c276478b87621162376c6ed07191e1626f87848f13173c2c4478786fa0e723c2c4e10de919b60d4866c8f070f1436485710f0316a41d5477f88b206540f0450f88be143a3bec6fb04c91dee35a838e8a1f16ac2d7834f0a1e144c21c832103d2113a2e9c44b0ba616341d4477987ea1dde1c783a90d6a16aa014c2fd005211123bac4450736135238dc3090e351dae2c685d28b7b143c2de47558846116235dc6bb059d1ce6159817305951afe35f82ca8c070f4436e4017815e1bac16780170c05084611a82108e6f06bc13345278bd2004c12bc25f0a4d08460cb821084a3095c1284585856a09c22bbc5130aed14560978133029a0194284854286170c2c2c28594839b113422581cd0a291c9e39d85bf01f6110c20d45158a2a0c2a392c02b06051c7e12d825d05a91c6e23181cf089e17542b387348e330bc422086c389920e8211dc6c309d1078622c8455047607822ecc58d0ac905260a481530835127612182b7059111c6238842b03ba115a19ac49d066a1762381c6170cea1bd20bec24902fa0b3a168c2d1071907d60fa80fc8e03109c16d46e580d600ba0b7c16f059507d637281f48dff1a1c0088009001e004a2bfc17b05950d7e16c82db099d0d261af8363083d0ab60b782ad05950bae285857f071e0e441a482ea8dcf0b7401746d181621b42235c47f07aa1352177c2ef08d610f2372c1c7018e0a22368c265055e19de37d82ca81d303a41db467383461baa337c2b7057213e2336c461086d13c61ba84f10b35168e2d186b7087119a61d585a90a4103a607483690765199e11c81e288cf108c233465788b209e41db463d85ba10e21f6c3ed07e20642312c3d50c2311d426a460f81620992305c245059118260e78272861f0d8428a830e8c0f11a42118605888210fc1aa83008c071ce407f460187f205ec09740ef82be027c07745ff854601a411045878546161a2f4c26102460a6a2f3c425099d178e130825f067514e613086f882530f9409481fd84be0a7a094c33b0252098414f412982520cea0d8c1fd09ea14e42ca84970361178611182210946129c0088009038514f6151853c8b270a8c2c940138c2a004a2ebc6030bad174630085d08b83182c33445b58c1e17022d8c6110b69165e2ff85b08adf18642cb43678c0e15ba19fc609067d0b5e01e82d6862f0d9c18b431386ce0c4a18ac36706290c3e1b0830e861b0d84186430b86c20c2a187c2d3061d0c36169830c86170b4c185433f8c0a0cfa008c011067d0026004833e801f003c19f40138ce6004a2ebc6570025174631e80128b8319b400945b58cde004a2d8c6250025165e33b80128adf199c009433b8676004a16bc2d700250b6616c8012866f0cdc00942d585aa004a16dc2db002500062b780008adb15bc2b6454f8ade153a19ac5b5066901c62da80708a3b178c28e45858bc616122c7c5e90e4d13ce2f484f28afb17a42eb45098bd21422285c5e70a1515162be85448133170404c458d8b8216c228bc5c10b1d144e2f085d08a1f17842c643358b2e0cd204cc517013101c628980708a17142c03844f98a1e01c2000c4f9000114f619d853c8bf3002439b459384b21c92299c3650b250c163818304896b0964299427f84b209fa259c47d0e35034e01880d283a300cc0e8440f86ca12d21bac35f06e90bae16882ea87070d9425942e985a20ba2187c035061d0c3601a830c861700d418540d78062035a06ac03101a90dae1b5838286030b541804061806e018202ec03700b9017e01b805e81db00e407640ef807203ba075c03901d5078e01d81e283c300ec0f0436986d2103a17fc2d505fd0c0e16a830288230da4208431785ae0c5a189c2d706250c5616b83148a3f147c288c51100e1063e000818f0a3517be066827289e713cc000409181221c02277c001036213bc2f38538849f0954127807a8a4f083414c405980b2149a2c9c3350966164c2f485da8bbb03a4141459f84b20a8c2cf45ad84b2167e10782988b33071c1034581894e06ec222455d86220ee2288c5dd0a21154e256845a86b30d641ff453d87ca14a409e806b0e3114a61f2829a8a4f0dec368451981ba0ed2286c4930889141e1b5836708b513f609c80a089730f8c1f083b2891f0d4c1a8832c80ab015428c4443818e100c1da43838846109425c435b836608341104297880a0ea210ac069030e05120fec5e709de00020f9c5e30b0106260b5842082af0f74244805b0665051e20d86ff0b5904e60a0813d07c60d6c1ff4109876e0ee41c1840e804305740ac81470d02008434f83bd07920f0c34986e50d350086010866480c7) (ReplayFast.packedGroup 6 0x208e1a983fe9043037408a46e5817e1b9240fc2910e0d20761fd82f68f8f1fa43e3405984aa061c02c471583ba11620e9c1d30e2919e62f382f688db11b41df83c90cf511b634683c30cf1015623680549037038c38b87f7103311dc2448314806f116422d84cb050a036c01b4553838e0c1c2a9481781c61c5c3b483148fff0c9c30a47838996076422c878308811d560ec84410ea905660eb807a82831adc21d40898282050c0ac80890319114e1be83cf0ffd110612e8452867f0b5422042f785fa0bdc19f8815801e004416a4813884e133a1d8c3fd0761204610f8262807b00e401e83b6901f1a0424486308f1b054407e478b864e1a7a37bc0a30ded00161be8005076d1bde1f587b8874b0ff41d246ad86fa1ab2168c2d10ded088e1688222811b0b44046419985a20662396c2d10e591c5e168878c84a30b44128400985a20022007c2d1001d178616885e080230b44008409185a20242127c2d1049d0eee16883ba82130b44084459385a21c5a255c2d10b2501ee168807a85f712ac17d43b181860be41d242fb85f611120d8c1a1036100ae1ce802b073d05960ec828d0762059423b8259006e1e2a36ec4870fed09e636e831104f11ab61e786ac84f31ba413c84588f171e2c1424807814602c4403433d867a2022406c4a70c6d1f6e25384668a171a9c31b842988521f6a1bac50b068a0dd420f434588360d1420f480b8a3a035a404c6910c560ff41fd86fe900f1a643dc8690900b0abc165480384b20a1236ec42b09920c441e7870f0dba03a401c83e10bf11636204858c8fef0a3426a471987b21c623dac3090751169615485a48f2b064c27b470b88120eaa345c2e108120c2428783a88d0f09143db421b84360a7a2ffc1b90fed178e3da83a88923091c37a4437856a09ba168c2d10d0d0d6e2c78241048e150a100c28d04010b4626b868a84af1eec3858312847b054407d421f8aae1adc21b420d886603ea0fec3910db21d6a0c7c2d1015613ca0b0c18f0f2903be1fe835c811b0584048823300f60234088811904ee03ba0ccc2a304ae00340cc81fd02c2093a0fec20d054607f20ccc199041a003400385e305460d6c1114199841a003400385e30546097c0368069002210b40fe81610b260b0c0cc823d043e12421adc20d001a001c2f182a304be06cc1ad85ff00da004421681fd0332058403d4223844612a42f0480189ae18ba3ffc2ed07fa0e723fec2f301860e82012c1c1004a0cca3fdc0ad02ea1baa2e3c3d707ba0c4a024c0490b8d1c8e35782648bc70a8c09385e30e45029e053838e8ff3126c2ca47f780d6089a3fac4a1087d088610582208fe7049c14d4519870a14623f8c1a903611fbe1ec86ac8fdb125c1fb84e88fd7121438547e9834e067427a47d1894a128437f47cf85c61a6237bc39f0fa21f3a075c0fd0dee09d2002c37d0dba1e3c0b387cf000a03aa3f3c2a305351f9615a877c8fc712a425186fe8fc3049c0a147db841e128c25b84908f7f0fd405983bf06551eb609383e88f3f132421e459b8d8610f2185c2d30615059623b816486eb166c1ba4155869205523c8c3630f211c0e1b1879e8acf00cc2b3430b86c60c2a2fcc4c90fb5149e15185268b971a2438143bb8f9a0eea02ac0550bf10086045802082cb0a340b245c589521efa187c28d0f590bbe21182ee806b00d41874317807a0c5a18ac03d06290f9e1518145028201ac091856e82571a2c004812a878f0f04184845f05c210e42e285cb0b52145c36283ad06420e44063803f014604520c5c20f053d0086010818a85c7073c1e3421d8d8e13a210bc2e3035e10e2095c68b0022003c2b7409388be10da033c067000a00b40128219042e087414d809306ba04d4095416982d20f9c1b444838b520eb2203c1d90ea90c2e20484070615015624180548eab11b43aa46f38f9a1bca189c03d06251f7e12c81d7057a0a023eec2590f251f6e1ce839f0056026c16d404f809e0822392c60301d20ce41f087b90e4a0e7225ec1d908b612f4100416582ca13523ecc373030610823ebc2a30246050a2f2c45f0bc91f5620483a8807700e401d82868fa71ad41c6477b824614e2396c72d05fa1dec21287d187fa0fec00447cf87420e7c1a983028f9b00e401d82848f07080401282068e7f096c39f477b8e5a030c26483a281db027c076423782f60fd411b41c5800a071211bc77b0835057e0c0823681db057c0764043815e010c07f474f800e078a33bc67704d5114e12d82d6806f076423b8453006e12f4103450788121e0a1d8c25d0e9d05960ec84770f2e115c1d884cb050900de01b81d908ee141c3cb8459099610ac142828106be059411e804f00f5174e376841884730c241e184090ba508de02583cd01fd066611b823903311f2e0d480a504cd0f4e07183d30dd11f2608c8159022917261cf839d01460b742e44155845a108420d808502aa13e23e3c2b109f108be117822b08991f1605482648f87068427a47c1896e10a422b47bf84a61cf207bc5710d9103ce07980f70f7b19dc13247bb87a213523dcc37d07a20e7a2a3c2b1056613ec2a383ef07ee13640c845478a16151c27484d909b61bd424d824a8f6f0604167432787e60f2c19346698ae21af4138417182e2102c33480fc8acf072c0e484f6878f03341e38309075a16cc2b382728f6b))) (q (ReplayFast.packedGroup 6 0x38c01d871701be0454080c0530881037e07181150226022c1dd40db810a107a069c3450b29025e26b863680f3092427c407384b2065a033c4cd08821d22030c19d100900ee07183150e9204241dc84cd00f201cc0c2816902220a243a78060802b00540b180670d3e1aa41eb869b0c9a0a2c33283dd0d020c241ed8693077a09b407880970c5a00ec08080bf01721c242b7403b87ba1a0418483db0d260a2c1de803b018e041c1d685ab0b5e0d3c289848701a61a9422f82e10bca10e40e3815881a7037c06d86190516074c2b781bd0581025e0bd80b307ea08dc1c78405081616742d385a90a6e0eb4097809701a6146c355852b09ba047201dc28b0e120f74340830907b61a4c30c83bd00ae00ec01f80510ade097414281c703ae07ec0ff807b023e028426486050d4a117c17085e50f120c82087c58f0bb6103a033c1df07b60f741eb8163051600541de806702021c240a3863b0cc2197432c865b081208d4184810f0c45051e1ed83d7077a051c324868f0d2e102411b8629017e02e42d8414787b60f741eb83bd041208d41198146846b1024051882f017e02e41b383090eee0fcc1ac420987b60f5c1de8645106208ca033c01503c6019c0b182350812041c06f80db0072031c1ee828b077a0eac2d7851309c61e4c12c827b0e7e0a040e3848709ae19fc2f282510412004c0de86a284f7037c01c828b020e09f426881c0846b0f5c2a041c184a2081a033c0670219043e059877880cf0f6c1eb8163002a0ef4033810f03820ef41eb83dd07b6043c11a81478c8a18fc32186210812051a11ac3db07ae0ef4119c4d70635043e145825d05060a140eb800b00ae01ec15f810480cf058c145870907b60f5c00a83bd00ce08d4028810f038319243478697038218a2087c10502c60a2c08780670e120f6c1eb83bd04b21f341418091046608d62e885b50b8207042cb42338466121c104423387b60f741de819b037a08cc36d803684670f741eb82350c8a19ec313869508be0b842d1874280cf058c13d810480770a2c02b810f00ce061401d84d1046509ee145805704b209fc13d82bf0f9a01ea160c25104110a1e02b8286840b16a426b867f040a1a62143c18500f509ee12c8740840b0c243ea405780ae061c08741598336081201dc03b02b20a1a119c25904f60b04119820689d713ac2264147861205ec1fa81470fa9058e1348163096b077c34f416382c60b120d1c2e10a1d058e00a81630c621aac354828f07ae0f741ed869b0d021a4c18484630f520fcc35287bf0c5a068c127c4dd0f25068e31883bd034618e41de8199096a031c06d8101020e0eb42b785ab00d606fc37387d2844f129c1278226896b096440186670505068e12c8245034612d430582a905060a0406381c70dc60eb20b1c16307b600da371c75703e1058e40083dd03c604140b1868d89ae19fa0f1c4d70d4d058e12c83bd07ae1504147838908c608e41b284d70f0219c4309831b0c6e058c0f1454189ae1a6225ac5710aea16a42a083ad03e2031c0e38802846b0f6c3464215848a1dc20f1c40904b21f341de8199096a12ac0f1807d050a1b8c063810109620eac10a85ab0b520fac35a85b70832106c1c6834302e61e120cbc197046920b61668345083e092427841978512065c14c423585120a6411a81e28e171c2c34c482b848a0b3a412c4ed09ae102434c40b7812a02da337c2490cdd05b60b6817909f119ae3f4826285a716a416987d50cd51c8627c866f04860b32329c4e30ca5063e0c785428e2b0b841a781a908711bb60b9841a8db7102426b862b0cfe1a8c0bd83f505c21bb420d403789ae1a4200ac015051607642e38477006d00561eb82c5002a09a41ed86db0d3e1a6c34987bf0c591b6e0ef84d7077a0f6c18dc6990d2218ac0e0c409046d00561ed85c707ba0a3c1de801504d20704162c1390c9909a608686648383070434f86310d021a4c35583f30f521a94211846908aa12ec233871303360b7436d41c183be135c317810502c7096415186990f0218da00ac3db0b8e0f7414780150c9a186434f86310d021a4c35587a90d4a108c234816308aa12ec233871303360b7401682690e3e070405180671049005600a81df89ae1a720cec6fb04c5005600a813989ae192a00ac015021b135c331401590020054082c4e30f25019e0828714802b0a3c1ed83dd077a135c34c882d081209643e683bd0cfe18dc0cc83590272004c00a85710b520eac063882b021a043c390804d00f500560cc83590272004c03580150d221a14309840904b21f341de849d00ce0aa415c82830502031c06f8105038e077c1d5814500f616cc2d585a907d601f42a286b50b6e106c2a1838f071a063c20c82c5033a0c6c0f8406783320d6416482cb047e05ac0334359817202fc00940678332096409c801300d6051409e8121024e0ffc1ac822306a2089c14a8067095520b612c87808ee31dc416447818ee2091420482c905520a0c41680c70f0120c605c80bf0b6920be05c80bf0b8104e612c80db0246028408681388f5b0dfc3d6482d8aa21b52394c25901b61ca2339c2450ce520ae0ef82bd051104360868715830e0eea0b1c42b0e29057608483b902c6057409e47558246028202ac4cb03b201543aa4237816608da414c3eb0835209e01a8322904b0c0403683530289) (q (ReplayFast.packedGroup 6 0x65409c4007832e00dc0d180070272102426b8699056a085426b86370c2a184c33884030292005428c80330d4e11bc01a86a3007619fc18880590aba0ecc07084c900f607840ed8458807710242068363056a0f2417084650e2a15cc2af858b0b72161413781cb02c100d6211880d087e10f40df81b705a900ce2018519056a085431b8447039e1a8c082861503320a8c009806b037e02e4113831501c20ee2003c1a302720ad400a821509ae19c430986850c6e138c3c980350d320efc01986a70a16001c351803b0632014c026855f0d5e1b2a026c2b50b0a09bc06780d103920132029c0b505ce07f2026c06709e609240c18583059a0c342f1403b877e0c4c07140078332129c003842301720bbc00986ff04c21b02019c3bf056a1c6c39a803b0ac215c42ce85b70bfa00ca01ac4d7056a085431b86850c2619c4271879303320d641518149074e0084009806b03e21a8c08786a708de00d433f831100a605740b980490206018a01ac10f056a0f241708465009a1c5418385730abe162c2dc858504de072c09e8034821f06a415a873508c2054c2af8715021d07c631b84a703e206fc23386a683e311e422384d70c2a18dc40684e30f2600841518199002601ac0df80b9087e089c18a84c901c20eda0e7c1cf0e6a11842b1851309d505860b08034800f0c4c00341eb84de1f542a984ec83a70d841b286830faa1b842764145828a18320c5c2610246062c00741c1824e00220d1c01501b901c6038854d0495065605987bc82e70c14016832e82c3105420982cd049207ac413415b87e214ca0a9c4610e6a157c357834f0eb60e2c21c410f856a073c23087350abe158c2b286bd0ac21ad41a785130b7e15c42fe866d0872113c2268033091a0b9418540b980a60582010c0b9004100ce27684df09c212c44168173021d00c6018803304e905261ed81df1002005408685c707ba0f5c1de80dd0a8200dc071c13908120ad426b867f01c61a9c003815908de0132003c469000d0516018858d0e65037626b864e8043098406e8020827b0c8418f81eb082e0b3201ac7d9029200d418f836f0f0904be0ad82c2821f060c27d878507da10641a1838c81c70c2439a85d90fa9013623287150abe17ec137804d09d9001e21181e108b2001c0ca860681b7020c06d40df8246086c09e406784de09c40678566809b12b40e3845a809301ac0a2813d005e0f94411403b8d7a1cd2010c3850ea9005603381d300ce0a3c377846f009a1934033828f0c6200ec3f5804d0cca18b434f817b0d52019c14786ef08ba005434486750c2e1a0418a812f0d360f0c18484790d4a1aac0d483f901be028c024803f00421aec08982490486031c1318551043e16a424b84950e060eba06fc1a90dd619cc13587230492090c2ac8557043e15cc29a86b7092e0b2c10b8514809306a408a80c704c6120c2a8403b851e00543b4804d0c6219343548015051e019c060803b0d36012401f86ef08ba1a7c33286890cea1a041e183090d5611e406f86a50aa2155c0d485a90b9e14040fb821f052e112c26c8243092e043a024c067009a0a3c02487eb0d0101260338015009a1a7c18486ab0c9a0a3c37784790d4a06a41e180c10232061c30c87c900f608a408a80c708ba19d430b80df0aa2156410f85a90a2e125c24a83af00921c0a06fc64d051e1bbc23c86cb0d4902fe0a883ae80cf0134326804d002a1a4c033830f0d520a3c3d786a50cea185c13680bf007e016c340831502a604bc34d40bf802a0134033828f03ca02fc40784d4817f0134349801500ce0c3c0e0869b0d520a3c3d786a5078e066c0d681d70c71019e00a8067051e037a033c067009a0054349864d01c61a6c0268015051e00fc3b4828f0d5219d430b826d0d02054c05f40e3851e04bc18a832909a9019e00a828f00ce037e308804d0c62193400a8693051e1e8c35287a90d01019e02686930c9a0a3c34f801500ce18b406f83c90ed21a0206fc3f501660caa033c28f0c621aa434f8067062e037c1f986aa81bf1a6c1df80df01460caa06fc69b077e045406380df0d02038c2dc86b5071a0b74242832e81c704640b5842106da121419840df86120eb40d180bf8f4e1a92033c28f01c6037c08b80bf030e019c1dd416185ea06fc37241538612117c07883c105c20f1c19081a1035e16242c585a90d6a0eb41d4839102a602540b041d7890e1c420e9c28b03790706145881a809b005436e804c837b121c3774169890e07020a3c1bb08fa12cc2e2875900a20c02026c1df021a0a3c0a386ef08de11e43f584c30982200409c8105051e09640b48409009a05640d4819702f6078c0b182a905020a0c0e380c7030a1a320cbc4d70c55013614782590f9a1bbc22e80c10e5205640cb819909560134369419783521024147816d05520a0414181c7018e065c12281f10ede14fa0cbc6350c6606162f283c306121daa0b6c215012d013612c84ab009a0d7a0b4c31507a615020b1c19d0595051e00a828f00c6200400a828f09aa12140a3415989ae1a8a0a3c015028e11b423c81590c92190c323863f0d1619120acc479051e00dc2a081e309ae1a8c33f81a9078d051e1478816825f0a3c0718716822315ec2ad810102131f143354101893a05b4165866f059d037e071871701be04540808314820f0bc423d832c8077) (ReplayFast.packedGroup 6 0x166c17e856f04c202ec028818a8003001c32680070d561a4c34f83f30c321a2433a861700020efc1e4869b0d0200742b986af0bda1c8c13184dd09d202cc05a80ab0336195426c84db092618b4010805b0d4a012436581b080b711fc222843f05ea1c0200ec0070d261a7c00083c90d020efc34d83bd002a194433286ab0d1219d430b801d0bea156c13182650156033c318880f0522135200ec69f0ca2199439c83f30d1219d430b84e909b2136c00e84970f4a015c40f8630803b185c33a868907e6136c041863909b2137432a84e90d4a0cd41a5801d0c5a02cc1c9401d8332008405c856e8003001c35586930d3e0fcc33280150ca2019c00085730d5e17b43e9843504c500061f980e302061a2433a86170e7200042f585f50be61af42ad85bf04c609940d0801d09ea0ac427c818302aa0b3a000c73907e6038c08186890cea185c26c84e909b6125c195842f03221e9405180010342098c2d0855905ba0b842df868107ba015c318829102ae016c1b681890231015e124805680cf005400386510cca1aac349869f07e61a2433a86170d4a019c31c80d90ae6157c39c80d101aa17d42ad826304ca007405982ab0ece18b206cc1030d1219d430b86af0bda1f4c13184e905ba0d2c0cd84d909b6124c2ca84450fd2121c31840d5800e1a7c33280150ca21aac34986a500ce18e41f981030d1219d430b80d10bea156c1318265016618b4067863105221ebc1ee8146819f1ce43d080ce81a31a7c35587390c721a4c1f986190d1219d430b84dd09d2195426c84db0656028c059862d03320cd41a0834b068e1f4c1c6855f0b72169c210855b02d6098c1f3801d07fe0aa429e40cf8f8e079a033c3f30d1219d430b80670c620a4424087af07ba1a0419580cf0ae61abc2f687d304c613a416e819b0a19033e1f980cf09b6020a067c739016a17ac2fa85f10be61af42ad85030b7e098c3ec801d033e0ac40c740838e720fcc27484d9093601e61ad87a480cf0fcc36a82450d6215d42f884e909b2136c03340498d9e126410e401d803a09c404a804880cf126c3d240578486172a028c3e507c604a429480a104160364161404d88ee10ac033404985920b2c137808304561e52017c57b0ab60b3c0848078800f077c0178007006b0a440de4033890e1eea017c037021a04e426b802f006600d4003805b07ba0a4400a864f0d320ad4028803b0636031c08a8137022d00d640f8006806704e401781a3000e00cc23684e309ae0c6c1898793054600d2019c4d707ae001c14887af034601441d382b5009203c433f862b0d460b8402682a3020900be0868007002a00cc0d1802f077e0f24028800705220342028c3c9077e001c26b82b500920a4431586990cfe016c244846b0d4601440eb81b903660d64410801280a31a143098671056a18dc06781ad0d7a098c21b86b1038e15d4103823f059100be09c81a3056a012426b802e809305ec0ca402f8d0a184c3388015000e00cc0d182b5052218ac01784e30d321e4c01d80c7009218dc06786bd0b5217dc21b87d5104a071c18384ad08921e5c0f140498c2a06641ac811502260144143801304160984091829e805f18ac30a8015000e00cc0d18291074e1ebc351802f00b6122402481d7037206cc1ac88210e090126244805b0d0a184c33882b5052203c431b804d019e0b7435e8157086e13142cc402f85221ebc35183a70c5603c433f82e1009a041430a802103320d64009805100d606e402487c9005e061c03d82ff049a0d5439e404d8d0a184c33882b50c6e033c0d686bd04c603542c24033809a05ec06e82b5006501360cb80dd09ae0ad42e383dd07ae0ef414886990c96138c01d80350f26031c0cc835900ae01340eb8359021601440098261024613f2026c1990c2a06e400982610246164c06f40358c6e1a6420486850c2619c415a80cf009a0814240803503c5034632287070c7d013615a803b01a210240e981450d7a16a42fb82d3086e1f5427681c709be1384256823108921e5c026867d0d420b840ad85d281ab156435886c50aea038406a40cf8aa215c413287390156033a09ec40d0dd9038e05a82e701c61b641ca410f8336098a06ac2c90e72091c120851f01a9040e055832a81c702d439b40e181560e42067c5510ae2099413182c9016a067c123824109ed02de14887ae811b10241df823680cf075422c400783be001c08640598f720e8417883150c060edc0b387b0800f200409c801501ba0ad400a800701ba01642b885730d7a1abc36587350daa098c0ac809703361f6c0f140598afe065a003c015019e001a018c199054613341bf838105b20a641d8820f0011001e0338007025a0e240a4801501e2037402c85710ae61af435780310b0a10dc0e4808d04c609940d380b6811b135c338405989ae194c02c81990546182c060812d0712185434c808d073e0e841fe83fb1012062c16a87fd0cfe1c6c285408d8c2a066415180c1099a0dfc1c082d9076201ac004820f05320a7c04685e080cf005403380cf856a0372033c00701821ee41fd83fd029205b408280c106fa0e8401e80210546066416a806b001200b410784a304490166305809680a711fc395404d870614cc2ef837109f5001e003810c807716341384035877e1af42d485f703d5001e4008007034600dc15a817b0067)))) (q (q (ReplayFast.packedGroup 6 0x2ca068c0ad086101ee0d680de80d3069406a400580a2001426b806900f6194a046c05b0d2101ee240869d030203c4046807b0c9e016c15a86910f660c5432584230d7e0b2c0e3857308ae1abc25d810f08cd01ee24087f702ca01ea046c67f0d3a0f3434c80e10d3a1a64189867f079a0a3420382590d4e038c1848409079a060415482810506071c06383af0b6616bc2d485050a2616dc07e841f063a113a034c4d7000a01443178069020a03c4068805b0d220f4404640d184b201ec211805b0d220df4267407b80b61a441e8807a80d3014426b80050ca6016c348869d0d320c4c33f804b079a060406886a708d2108c22c81c700d2193c15a80cd01d5034634c84090cfe012c1e681810c2619c4342830908c60b8c06882390c9e0db41b78373095a12bc23c825901b2038e10280f681b30604154879907be0a5c3e885b3098e14142a2823f03e902ee252843c807b0df401e86e90c0603a407383e10f0e00ac16a871f1025023605d87b280f70df401e8259062a0164374860301d2026c1f087870056133c21382d480d30964234842308aa12ec25b87130dbe0bda031c46908461dfc0f086f104be133a01ac1bb0d990076131860f0fd1004e0ba80ad0ec9001602880150272135c009862f020a19fc34e83cd03021a8c078801d0c9e0ad406c862b006a1a641e8837d000a0c5440c86bf0efa071c05187c105a100ce15a819d0d91007633f869d079a060430a8259051a00cc34c8409003a0aa415f82510d92058c2b8819b040a0084353401d8ea60a0c14086a7018e071c0c240138272135c351867f00a2005407881e50352012c34e8181079a01843ce8793011a004c327829300c60c5435380050f9d004e31586a30cfe11940d481e50c2a007415482bf057a1d4403d823f048a18dc0cc82a300d2038c067838106fe004c3f180c3052a050a071c62b05460e240328809041e088a067c0cf073d0076351867f08ca06a400e408d8d3a0f341e88699011a038632782b50069023634e86a3035206040b1804b0d4606a41e6879d03021194154801d84b218ac0f2861507121aec122863703320a8c2cf87f3101202343f1806d0039037e3ae85f481b305d405687bc803b00740e1802d06ba0de4255401d8952007206bc175015a19da06ac2450d75034620f85bd0645033e1ce802b017a0b52060c2b5019a141a05dc3150526018a002c3d1000902e61e8837d0e4902de23282df0f3502d621287f4812b092404a40a1805a0b5203cc07907fa0fec050404f8482013a058c3c5016102ce1e782788163032c0b840ab83320f9a054c4730979020e12e8082814f09642aa40a18546062a01cc0390bf101961c4833c8037006c032409582f20b3a048c4610ae215cc2e7834f089e07a421c408d8fe61bfa041c0e5023e028203cc12301121f5c050806d070e062a02dc389002b005409c405787aa1da201bc38501ce0ed200ac007002a186c32f865b07961b5c3314015802a00da027c4d90921005600a81de804f129c00ec4ab04aa161a00ac051064e0f2c0c087ff0da21e4c01382a9056a193c12c80150c5e121c14687df0e7e0a0c06387470a42148c29285a90d5e15d43858731059e1774073819b047e01ec0278012802b0ae415a83270d0a184c1e580b1002a18ac39185730a46040400e8746802b0c9c05881810ce618dc368879305460aa40c086d10f260c9c15a864f0b5a096400a819b03521a8c23c852705360bec0e04015864e0ad432781810da21e4c00a807d0955005619382b5056e0ae434286130ce202c413386fb03020f2c05882670ab21cec36285bf02be03fc02082eb002a0fc43c24051800e135c30e4035819a00ea017c4890fed007628e808d07ea0072013c0b10ef9008623b81d90401007608180d6802b0f2c0588181027a106c39084090a3a00542d380a704ce035c2ac873b0e8d00562ad85050f96035c3a34007800e1934000c015000e19443328001006a18c41ed869f0d1219d430b801d0bea15ec2ad81e70e72099403c82a905620aac05186390caa0084316817b005d00861ed86190062066415183a1073e0d4c1fd85e9025615bc10782fd004e0a7435281350d9604641488630803b001c00086ab002a1944332869f00b600741fc80510c590076332865100b618e434486750c2e1374274865509b2136c24980350c6200841a3834d003a18b40bd80570ae615e429886af0e4616fc0988109015210740a7852d0239015e0bd87390afe0b3c15882490a2213e429781090ab214d4099813101520472010c6890cea185c2ca80570ae215cc35e86af0e46098c365819b00421a9423386a8803b125c00e86a480af1ce434486750c2e015a02dc3db0d1219d430b84d900b60fdc1f780670ae61abc03cc6cf0daa1a9405b863080cf1ce403c405b89b21a2433a861709d2136c24d80350c621b5412286b10aea1e92028c0070c721aac00a866500020f6c060805107d602ec1cf805b0ae61abc131819b00ce18640cc82a300620f9c2b7812f012201ac110405b81820f6c1cf805b00cf137432a405b8c32066401885a507cd014635586510cca1a7c34486750c2e1374274865509b2136c0288497006a18c436586b10aea1ce402bc0570f49014631c86890cea1a9400e833480431fa404a8608803b0a8c0cc849301820f6c30c834108f2) (q (ReplayFast.packedGroup 6 0x6c3ec8070819712d41e681810cea185c344847901c202d417b80cb07be18b41fc80ad0e461ef429185b9045a006c05f87d90de9032e070881d019503660008269000a00940df81b70ade036412740d384d2001400080250c3e015c25a83cd03021edc2b985790d5e16fc05f84d90005032e36680df01c2132426582fd05ee033c2b783d1073604941f486f902ce1042001c00104d2001430f860f0c72009433a86170d12016c131801d0066066c31882650d4a121c2c080a3015a02d417e82f70c5a000c12740bf86de0fdc21040578c3e12d41e681810cea185c34480bf0f6e005c2b986af0bda011426c84db0ff2015a05fc319020219d430b861f0d1212d41228631090e02fc34d83d10fee1eca05fc24704820f340c0830909b602fc02284f90196102c1d785a90b6e136406940bf848a091c12085510d6216a42ba85f10d92151c26e8791017e15aa0a1c6c70a8d048624984990c72066415180d904a617fc07d40ab8546066406c80ab01f606340358121028503460d480d08293045c3c740a188fa128421285e7016a10f41c081b5014102261a983510665000e001808881cf000c07340a18006028204fc003013d033e00180ce804f000c0134031800600c20a3c00302d1051600182da827b000c16c413b80060cda077c2f901dd04e61ec83a0821f136430786cf09d2098c00584db03421fc207bc10f0226042a074c0e901ed030606080f680c7018c07b41378d7203da09ac65701ed04ce3a980f68263101c07b4021804203da026c04d01ed015602a80f6825f0c3c07b40b3816603da096c42901ed02a605480f68253189407b41238f8203da08fc46701ed047638780f68233077407b4117862203da08ac42b01ed044e0ec80f6822311a407b410f88e603da086c47501ed042e22c80f68213115407b410788a203da082c42301ed040e22383168203111c18a400d88de03da005c0af0e6d000e080800d0006002c2eb4101801a000c00580fb800a15ba07bc661000a1aa2078c3cd00960342048c071003a13e2044c3fb024e0a8c044809081d711fc38c40338066098a074c4730f061d4a073c2f305da2052072c04702fe03f2071c5ab0b160ea4209832281c311e43ac40df884e1b3206ec4e907ee1652012c0050d26009430f40d9817a01e2041c1a509321a1c2b9834f087501de03b808305a9035e0a5878c81ab0acc0b74045808a06ac13140c7872e1e7a060c28d08ee07643a984cb08b102ee066809280f30a8c1308078814f0fec3f0409f83761cb416d833e81270aac01b40918332049c29c833a811b0834132407385fa017a032c0ad04c9018617b80ba80bb03ec221817680b7136c2ca40598d5e17b402bc4d909d20fdc2ca8045808a0992028c0130b2901160528012807b1abc2f682650dee13a201dc499035a024a00ac01504c900de33482ca806706bc3e14025800a1aac002878b0c99006e0a5823c802b0334106401389ea067c1314005800a009400a837d07aa014400982f10742028c00d813909ae1f9434e40138272009400d800500a203c400983d5002a135c351869d03020ad4244802f0f660df4019877d0d7e066c0d680a3038e18dc1d08253064a080a00dc01b01b9009600d805103be037415a84d70d3203341e2803a80370014046801389ae0014012864b00b61a4402b805101e20a4c06a86a70d3a06041be862f0c2a0f54009801b025a1ff401e86a308c206a42e48061101201943c98259099e029c2168369006e0b6a00dc4d7000a0094325805b0d22015c02880f105260354353869d03020df431786130ce21a141ea80130c5602b4339863700361a8c23f82f10d5a01643ac80450336035a00dc0ad0ce611840d4875b022217243fd80d70ab217341f5824304920ae429a866d0872150c099834b0a12006a01ec37d07aa1ff422986ad007a01641fd80bd05ae109c00884a100a5011602880f105520abc3c982590a5210042528029053601cc04f80c4804b135c34e862f0c9601440788005002a009435181a90d32138c3c98409078a060430986710d0a18541ec805b002603040b1864f05520ae415b80df0c6e16b4022862b10120242022c0510302001418c80450f3900961ec847f05e2017418b82570e5e1c4c14984bb094e12fc23880248123066401880ce811b00bc1ec80148027001402880130912135c34e808d03020f643fb864f056a030436486990ae215cc2bc837d0d7a1abc2df864b0b0a031c13283b5100e03d420188288027001402880f1002611fc26b869d011a0f64178809108d61ab41be83a10276192c14982a5054e18ac12c84a70eb200a40cd8219018a035c04e870c8123001417883d908fe0144078869909c603043c9864f04b2017418b84230e261b7c3e8405d85e2041c197837b097e0174014859a8027001418c8051002a0f6409c84d70d0a19c4309869d0d4618bc0c081a9090a00cc030864f0f261fac00983a706fa02cc3538461012218dc151862b01ae04443fd82b9056e17342ea82490a8619b421c81cd0afa0d2c257849e81231184339882b01b201a4051830707420b7404840138d4601440c081a900c21e4c30986710d0a001418c8699078a10240b182b9056e037c31b82a30c56004c022c111008a170c1ba40df833a20aa06cc1a9105601a42b9803f069e18f419740d588ea) (ReplayFast.packedGroup 6 0xf441be84b50c3e002c00d86a5030218c414981a901661a041e680f1009618b421880a305a1008613480050046003425a8001004a187c020800b00361a9409581810d360f140108631035200a434080f100961194316843109ba204403486bb07fa028c3c984930c7208fc0558199054601b439e837901de070a014c1a902560f640738377066600fc06884310c5a028c1d24021896a000413480050c3e1a6c1e28023001a0094020800b00361a94095818103ca008412b8313051a0f6407383770ca20ccc0668003007e00bc3b64021800209a4002861f0046003401280410016006c352812b0682042c07b81c70ca20334139806b0abd006e0958111020a0182005c4b504d2010401180050002187c0c080250016041400d869b078a00841fd862d0dbe02b400a84dd0fba1942010c4b5000209a4002861f00361a6c1e2802506fe008c0058105022201040c087ef0d020c4c084810b004200ac05180ad074618b417e8029009a046403b84110f5a093a026c0050ca2018c05d87928053041402680fb0052133a015c0150eca194402581310c6100863f78681022213541cf84bb0146047c3b281f90e95006e0008269004a00141bf8023001604141ef84b50082187c0c086750c2e1a241e8802100a609943f785590d621a0439d85bf0aea0f3405f815f0f6e1b2400d804f0c6200d431c400b800209a4012837f067212d40208023000a187c0c0800b07a20084028811500a61e1c0158039023a0c0a029c37f07f612e4391862d022e148c2dc805300b9014630f802107a20dfc132855900a20fac25c8727022e014e1e6868080a30f441bf83390f721e1c0158303021a04a408b81350291008605180ad0f720fec316400b84d200143528001004a0104011861f096a1a6c02880210bd617d435e857b0ab61edc364823f045a002a010c4d90fda014a005c60f0cea185c131800b033606840d484f30c6214ec01081d10bde1942029c3c507be00140c086750c2e1a242ca80590aa2156435885a90b7e15d43db86c9045a02141f583f90c5a13743c987ad0dbe100c12c87610755014613480050d4a0f7c02080230cea185c000861f0d12009425a84cb022a01440298497092a165402c85590d6216fc2ba86c90f6e001434d83c5030219d430b822d09ce0216210841b010a1c0a02cc60f0065014e002869b078a0f7c0c086750c2e1a2402c86b10c1e00cc04c85f50be615ec2df86c900a605543db4053800a1a2433a83df0c2e0164358860f006602642fa857b0d920aa434d837f03020fac1fc862d019e0f6418980530f2602ec3658651018218c204cc4d901b9016600285750be21b2426e84e905521e4c1fc862d00a7049c3f34051896a000413480050c3e1a6c1e286a50082008c0c086750c2e1a2431c81ad0932204402c8051005e091c34080530ca203343678143006d024e2f8854680a306043db823b002e1bac2b983f7014a1364357805080b3060434382450ae6005c02c4053822a132c352831908ca0c4c318828d022602a40e286f2808309a4016c0050d5500a6002826104ba1e4c05d8650804709a40028001004a12d430f8181005a1a041ec84850d56010435282f10b2200a425284bf02560cb4199837f02061fbc09c83fb07c2008c062809b0ec500a617883d900a6166c22284cb084e028c01487bd01f6137415480bd013a1e4c14d82a104320a9a020c269000a00b43408001004a1aac3f583890cea185c30f8689096a024c24b84950006194414686310352118413181a9030215642ab86b10e761adc2ba84390f421edc364805b09ba090c0f9856b05d20544057804101f1000e24a8497093209a400284b50002187c0c086170d120094136829303ca000c2b987b70d92035411682ab00e21e4c03f81210c5a02b437e871d04c9000e3578002812709a4002802d0d02000435584b50c3e0604049802f0f6e08ec2b983f700d7136435786cf000500be1348005000200941ec8631005e194433a86170c3e1a2425a806b0d6215d42f886c90a8e13a426e82a9048e0fac1fc87930c7218b4018c1990062033a035c269000a19d430b80010c3e183c01986cf00d618e2049c1a908c22042035c4b504d20004002861f0302185c0128265014602b4316806b01ea033434d803d0f7215cc2dc83eb02aa1b22035c269000a000401283d9096a187c0c08093006e1e4c1548079033200c43fe856e805b09a4002802d0d55015e05c87b2805b09a40028001004a015c31c80d309b20264035802d0d4901ae25a82690002001430f8181004a032c0dd80d90c6203c4316402d8132034c11f8269000a0004012861f00ae18e425a83cd0302117c40884930192079402580f109ba10c43168793014601e40cc82a301f601ac053875f044600b4107800907fa0d741bc80aa8193000413480050c3e204425a86170d12009431880e10c5a0484127409989b2034c13480050002009430f80570c7219d430b8689096a066c06586a508be06a40d081af01c602642e185b90ab617b408783f7000502661e681810cea185c34480bf01b6092c038854b0a9213d42c7860f0192029408d80990ab1038e116822f0aee1b2206dc181079a02fc18c81010cea185c344804701b61f6420183ef0c061acc34d860f06121abc07140e1879a06041fc80ad0e461ef429185b9045a))) (q (q (ReplayFast.packedGroup 6 0x74121801f0ae6148c2dc82490d92008406b84dd002900860d483c5009607bc4088497092a02141f787030072107a00fc6af0f96002a00ec1810f6e1bac2b980a50015005e13480050c3e0f1406682c504da1aac30f81810cea185c01b808d052602940f2800b0ae6148c16780fd0102003615982b1005e01ec015400b8d5e17b40198016800309a40038005004a187c3f586810002017425a83cd00160034025802d0037001433a8617002e17d42bd85050f6e1b240be80d70486006a006c00b096a000402e8005000e00943f586810c3e19d431884870f760104162869b001a15cc2f680178fda016a006c6310a960f340c086750c2e1edc36482a9045a005c125806f003a033400685250b761364001401d8ad2007a00bc23f0c2e011c027845f01aa00a2005c005000e00943f586810c3e12d41e681810002017433a8617002e0074318848700161eec02082c50ab2155c358869b0e7616fc35b85f10f6e1b2405f84db09b208fc154822d0046153c2b68021049600ac01d802981d21942010c22d00de0034066801f89ba0aea00ec017000a001c01287eb0d02187c25a83cd0002017433a86170096119401682c50352007405b88110ab21edc364817d092a1cec12180d709b600a200bc5730d5e002e000805d000a001c30f86750c2e01641624001800a001c01287eb0c3e19d430b847909aa005c0308053058a031c000801f0ae61abc008801d04c618b4318819b0e5a020c035803500161dd402f84cb073219e40458087024a04fa00fc001000a11e400b82c5000e187c03086ab09aa0ef401287bb0d3612d43f586810cea185c3db823f003e18c4035803500160bf402f8075011e0dac263401f8d921edc1168181009605f400e85590e7616fc07e80d7017e136c066802909ca0052000c00508f2001c30f84d5077a12d401287eb0d02185c2a580010f6e1b2400f8021045a0924025855900361cec06b4001800a11e43558007004a187c25a818109aa0ef43f586810cea15e42df80008043152c0028479002e0b1400380250f76187c34d84b50fd61a0433a86170f6e1b24116801f009605f4058803c803f0014003861f002e12d436487b7045a00943f58631049601ac005807d00e5005e00380050c3e12d40c084790d5613541de80250f761a6c3f586810cea185c16280170c62004c3db86c90552007c022804f01aa0ab4328879304b20a0c050828101da01c4150401f855208b41238631030219d430b85510ab21ac42d485bf0be202fc26c802b0e0619443da801e802715cc2ba85790d5e14942df860f09b6136402180bf0026008200bc1810d0e091433985730af2005c05286af0b7e004c000c4d9017e0002029c05501110046056872280130044004400f88fa02d2004c00f001203ea018c03100a5022606f80528107027c029400b8016014a03cc5ff00a500d601a8052804f009c02940778332014a038c213042101b62cf805280d712cc02940698946014a033c1bf00a5018e151805280c3129c029405d82b21a9202ac1b700a5007e02a813280330ba400f801901fd016e26c800080af02f4061813a80a7025c31c4051870204f2027c2470482006a026c19304e5011e24c804680930ff41fd812a808f06b4408403f84b609742b740018002016a01ec001012100e600084f0805f0004038402b8002151a014c0010de9008e0008190804300042ca401b800213e200ac56b00030004320400d879a0392005c47d0b01000e1a4815507ee1eaa000c4b5000209a400280250d12187c30b86750302008c020800309161d1409b812304ae071c269800b0c6204bc0fc8651016a1afc35282ab0f2604b431c86cf00921ac41f783f70aea019a005c0050c3e060400587730c71002e096824e800712d4134802300020094002861f0302002c095800d0992000c34d83c5002a0f6408680e70d860e740518089007e1d9200ac4b5000209a4002861f00061a6c1e2800d0996008c0c08681004200fc0258631090e006c00a8651051a044c103823f058d006e13480050002187c3408021009618c4001869b0046003408a84cb099212d401280410016006c352812b0302028c05680290c5a0ff41d182dd05f20d5c01586510176098c3c9855702420502010c003096a000413480050c3e1a6c1e28023001a045426584c9004a0104005801b0d4a04ac0c08765014602b431683fd07460b7417c8357028a00a40178651005618c40418020805f0334131843301f900ae03b828d02260a140a380ed00be022c09f4029801a008c08a800104d20094002800b02561324051861f015a18b41fe83a305f20514020801b0d4a06b4010c63900f2093a001c00d04d20014005812b0046000430f8025096a008434083cd000500861e881150992043408e8117091e00e2001c269000a000401283d1001a132425a861f0046002c00d86a503021a0402b802b020e095c3b28269000a000401283d1096a0104011861f030219d430b8689008e012c318812f0ca2000c0468265007a03cc35885730be2151c3db400d84d2001425a8001004a187c01180410016006c35281810cea185c344800d00420df41e887bb0052079409786510f66000c08b803d0d0215cc1e687b70d9200ac13287650d62011c049402b814602b4168862c805300041348025000a008c00680210f76) (ReplayFast.packedGroup 4 0x185c00082c5001615c42b986bd0d5e183c0048631051a194413182650336028c057800f01d6012434087b9079a1a6c00980cd009a13ba004c00b0ae61abc16286d5000209a400286ab058a002c2b986af09ba1e4c00381e50526000c02e802500a6009c004819b00ce09dc13580fb01461dea005c269000a1aac16284b5000e187c00086c90552002c0f286870526093c004c00300ba014c0038269004a001412c806d004e018c3f980090092019c17b805700a20e8a005c001096a09a400280070c3e1aac36482a903020b3c001805d08f219d430b80250c620a34396865101aa0aac3c9800b006a014c03185e90289002e123804f00561b1c0224003896a09a400286ab000e187c0c080250cea185c00080170d360f440018631051a0b14328800b0ae61b2416782a9055608fc0068793048e018c03b8031009217a4034807901f5002e357860f0015000e002861f00060b1435586750c2e007a001c1e5004a001434d83d106fa1aac30f85730a4616e4343829304da1b241548003079a1a0422987fd007e093c004c06d00c61fcc0044003800a185c33a82c5035200740c083890036012c0f78811092e125400181f30032168200dc1810eca03f400d80d7014a202a00bc269000a1aac30f81810cea185c1e280170ca20a3431882c50352)) (q (ReplayFast.packedGroup 2 0xc31680090c620a341628651015a01942ac86b10a6a15d42f886ab059e0b2c37e807f0055002600381e500020a4c1368269000a000c316861f058a02b425a81810c2e1aac00885730a46137404a874d059e08b400a8151029a03e430081ed09fd000e001805d096a09a400286ab000e187c0c080250cea) (ReplayFast.packedGroup 0 0xe000425a8269000a185c33a861f0302)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1724139 : (runProg 6 (evenMask 217) (s1724139,get4 s1724139 0) p1724139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h56 h58 h61 h64 h90 h120 h122 h123 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u61 (R u57 Z2919 57) 61)
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u127 := (R u128 (R u124 (R u120 Z3295 120) 124) 128)
  have u126 := (R u128 (R u124 (R u120 Z3301 120) 124) 128)
  have u112 := (R u128 (R u124 (R u120 Z3307 120) 124) 128)
  have u96 := (R u128 (R u124 (R u120 Z3308 120) 124) 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1724139 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1018,(R (R Z2379 u112 112) u126 126),(R Z3904 u90 90)⟩,⟨(R u7 Z340 7),(R Z1389 u123 123),(R u124 Z2688 124),(R Z4113 u127 127)⟩,⟨Z576,Z1760,Z3335,Z576⟩,⟨Z777,(R u121 Z2100 121),Z3635,Z777⟩⟩,⟨⟨(R u65 Z62 65),Z1123,(R Z2461 u64 64),(R Z3962 u90 90)⟩,⟨Z436,(R Z1499 u125 125),(R u120 Z2780 120),Z4153⟩,⟨Z628,Z1842,Z3432,Z628⟩,⟨Z873,(R Z2167 u122 122),Z3710,Z873⟩⟩,⟨⟨Z155,Z1184,(R Z2591 u122 122),(R Z4023 u90 90)⟩,⟨Z479,(R (R Z1603 u96 96) u127 127),(R u128 (R u120 Z2902 120) 128),Z479⟩,⟨Z701,Z1905,Z3510,Z701⟩,⟨(R Z911 u90 90),Z2225,Z3763,(R Z911 u90 90)⟩⟩,⟨⟨Z190,(R u121 Z1280 121),Z2651,(R Z4074 u96 96)⟩,⟨Z526,Z1726,(R u61 (R u57 Z3117 57) 61),Z526⟩,⟨(R u71 Z745 71),(R u37 (R u7 Z1971 7) 37),Z3575,(R u71 Z745 71)⟩,⟨Z964,(R u101 Z2304 101),Z3830,Z964⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1022,Z2388,Z3920⟩,⟨(R u71 Z362 71),(R Z1393 u123 123),(R u124 Z2693 124),(R Z4130 u127 127)⟩,⟨Z589,Z1773,Z3373,Z589⟩,⟨(R (R Z807 u96 96) u112 112),Z2117,Z3652,(R (R Z807 u96 96) u112 112)⟩⟩,⟨⟨(R u65 Z69 65),Z1129,(R u121 Z2525 121),Z3975⟩,⟨Z446,Z1553,(R u120 Z2795 120),(R Z4161 u127 127)⟩,⟨Z644,Z1854,Z3439,Z644⟩,⟨Z879,(R (R Z2191 u41 41) u59 59),Z3716,Z879⟩⟩,⟨⟨Z160,Z1199,Z2613,(R Z4029 u90 90)⟩,⟨Z494,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u121 Z2942 121),Z494⟩,⟨(R u7 Z710 7),(R u37 Z1910 37),Z3546,(R u7 Z710 7)⟩,⟨Z919,Z2234,Z3780,Z919⟩⟩,⟨⟨Z287,(R (R (R Z1313 u25 25) u30 30) u58 58),(R u124 Z2675 124),Z4086⟩,⟨Z538,Z1734,(R (R (R Z3184 u30 30) u58 58) u64 64),Z538⟩,⟨(R u71 Z751 71),(R u101 (R u71 Z1999 71) 101),Z3609,(R u71 Z751 71)⟩,⟨Z973,(R Z2325 u125 125),Z3868,Z973⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1072 u69 69),(R (R Z2433 u112 112) u127 127),Z3930⟩,⟨(R u71 Z368 71),(R u124 Z1440 124),(R Z2748 u125 125),(R Z4138 u126 126)⟩,⟨Z594,Z1799,Z3386,Z594⟩,⟨Z811,(R (R Z2141 u41 41) u58 58),Z3661,Z811⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u7 Z1148 7),Z2554,(R Z3998 u127 127)⟩,⟨Z456,Z1558,Z2824,Z456⟩,⟨(R Z676 u30 30),Z1869,Z3452,(R Z676 u30 30)⟩,⟨Z887,Z2205,Z3722,Z887⟩⟩,⟨⟨Z181,(R u120 Z1215 120),Z2623,(R Z4049 u127 127)⟩,⟨Z512,(R u37 (R u1 Z1666 1) 37),(R u128 (R u124 Z3095 124) 128),Z512⟩,⟨(R u7 Z722 7),(R u101 Z1933 101),Z3563,(R u7 Z722 7)⟩,⟨Z940,(R u124 Z2252 124),Z3789,Z940⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R (R Z1364 u25 25) u28 28) u59 59),(R u120 Z2679 120),(R Z4099 u126 126)⟩,⟨Z546,Z1752,Z3318,Z546⟩,⟨Z765,Z2026,Z3614,Z765⟩,⟨(R Z992 u28 28),Z2340,Z3876,(R Z992 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1107,(R Z2456 u64 64),(R Z3938 u127 127)⟩,⟨(R (R Z410 u25 25) u41 41),(R Z1495 u125 125),Z2771,(R Z4145 u126 126)⟩,⟨Z598,Z1818,Z3412,Z598⟩,⟨Z859,Z2154,Z3670,Z859⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1172 71),(R (R Z2565 u49 49) u58 58),(R Z4016 u127 127)⟩,⟨Z467,Z1563,(R Z2858 u127 127),Z467⟩,⟨Z694,(R u101 Z1891 101),Z3488,Z694⟩,⟨Z902,(R Z2221 u123 123),Z3759,Z902⟩⟩,⟨⟨Z185,(R u121 Z1274 121),(R Z2644 u123 123),(R Z4067 u96 96)⟩,⟨Z520,(R u101 (R u65 Z1703 65) 101),(R u61 (R u57 Z3110 57) 61),Z520⟩,⟨(R u71 Z736 71),(R u101 Z1939 101),Z3569,(R u71 Z736 71)⟩,⟨Z952,(R u124 Z2263 124),Z3816,Z952⟩⟩,⟨⟨(R u71 Z330 71),Z1375,(R u124 (R u120 Z2684 120) 124),Z4105⟩,⟨(R Z567 u28 28),Z1756,Z3327,(R Z567 u28 28)⟩,⟨Z772,(R u120 Z2053 120),Z3618,Z772⟩,⟨Z998,Z2345,Z3881,Z998⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1019,Z2382,(R Z3910 u96 96)⟩,⟨(R u7 Z342 7),(R Z1390 u123 123),Z2689,Z4116⟩,⟨Z578,Z1761,Z3337,Z578⟩,⟨Z778,(R u121 Z2102 121),Z3644,Z778⟩⟩,⟨⟨(R u65 Z63 65),Z1126,(R u121 Z2516 121),(R Z3965 u96 96)⟩,⟨Z440,Z1534,(R u120 Z2783 120),(R Z4156 u126 126)⟩,⟨Z631,Z1843,Z3433,Z631⟩,⟨Z875,(R Z2168 u122 122),Z3712,Z875⟩⟩,⟨⟨Z156,Z1187,(R Z2592 u122 122),(R Z4025 u90 90)⟩,⟨Z484,(R (R Z1604 u96 96) u127 127),(R u128 (R u120 Z2903 120) 128),Z484⟩,⟨Z703,(R u37 Z1906 37),Z3512,Z703⟩,⟨(R Z914 u90 90),Z2228,Z3764,(R Z914 u90 90)⟩⟩,⟨⟨Z192,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z2657,(R (R Z4077 u96 96) u126 126)⟩,⟨Z529,Z1728,(R u61 (R u57 Z3118 57) 61),Z529⟩,⟨(R u71 Z746 71),(R u37 (R u7 Z1973 7) 37),Z3577,(R u71 Z746 71)⟩,⟨Z966,(R u101 Z2307 101),Z3854,Z966⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1051,Z2389,Z3922⟩,⟨(R u71 Z365 71),Z1428,Z2700,(R Z4131 u127 127)⟩,⟨Z590,Z1787,Z3382,Z590⟩,⟨(R (R Z808 u96 96) u112 112),Z2132,Z3653,(R (R Z808 u96 96) u112 112)⟩⟩,⟨⟨(R u65 Z70 65),(R u7 Z1135 7),(R u121 Z2529 121),(R Z3978 u126 126)⟩,⟨Z450,Z1554,Z2798,(R (R Z4167 u126 126) u127 127)⟩,⟨(R Z647 u69 69),Z1864,Z3443,(R Z647 u69 69)⟩,⟨Z881,(R (R Z2193 u41 41) u59 59),Z3718,Z881⟩⟩,⟨⟨Z161,(R Z1205 u56 56),(R (R Z2615 u49 49) u59 59),(R (R Z4032 u90 90) u126 126)⟩,⟨Z500,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u121 Z2943 121),Z500⟩,⟨(R u7 Z713 7),(R u37 Z1911 37),Z3547,(R u7 Z713 7)⟩,⟨Z922,Z2236,Z3782,Z922⟩⟩,⟨⟨Z290,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2676,Z4087⟩,⟨Z540,Z1735,(R u61 Z3225 61),Z540⟩,⟨Z758,(R u101 (R u71 Z2000 71) 101),Z3610,Z758⟩,⟨Z976,Z2329,Z3873,Z976⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1076,Z2437,(R Z3935 u126 126)⟩,⟨Z386,(R (R Z1441 u90 90) u96 96),Z2753,(R Z4139 u127 127)⟩,⟨Z595,Z1813,Z3388,Z595⟩,⟨(R u1 Z814 1),(R (R Z2142 u41 41) u58 58),Z3663,(R u1 Z814 1)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u71 Z1163 71),Z2557,Z4005⟩,⟨Z459,Z1559,(R Z2829 u56 56),Z459⟩,⟨(R Z678 u30 30),Z1870,Z3454,(R Z678 u30 30)⟩,⟨Z891,(R Z2217 u123 123),Z3724,Z891⟩⟩,⟨⟨Z182,(R u120 Z1221 120),Z2632,(R Z4063 u126 126)⟩,⟨Z514,(R u37 (R u1 Z1672 1) 37),(R u128 (R u124 Z3097 124) 128),Z514⟩,⟨(R u7 Z723 7),(R u101 Z1936 101),Z3564,(R u7 Z723 7)⟩,⟨Z945,Z2253,Z3791,Z945⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z1365 u25 25) u28 28) u59 59),(R u120 Z2680 120),(R Z4100 u126 126)⟩,⟨Z548,Z1753,Z3319,Z548⟩,⟨Z768,Z2029,Z3615,Z768⟩,⟨(R Z994 u28 28),Z2341,Z3878,(R Z994 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1108,(R Z2458 u64 64),(R Z3945 u96 96)⟩,⟨(R u65 Z415 65),(R Z1496 u125 125),Z2773,(R Z4146 u127 127)⟩,⟨Z612,Z1830,Z3424,Z612⟩,⟨Z864,Z2158,Z3689,Z864⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z1174 71),(R (R Z2566 u49 49) u58 58),(R (R Z4019 u90 90) u96 96)⟩,⟨Z470,Z1579,(R u128 (R u120 Z2887 120) 128),Z470⟩,⟨Z697,(R u101 Z1898 101),Z3500,Z697⟩,⟨Z903,(R Z2222 u123 123),Z3760,Z903⟩⟩,⟨⟨Z187,(R u121 Z1276 121),(R Z2645 u123 123),(R Z4070 u96 96)⟩,⟨Z522,(R u101 (R u65 Z1704 65) 101),(R u61 (R u57 Z3111 57) 61),Z522⟩,⟨(R u71 Z739 71),(R u101 Z1940 101),Z3570,(R u71 Z739 71)⟩,⟨Z956,(R u124 Z2265 124),Z3820,Z956⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1378,(R u120 Z2685 120),Z4106⟩,⟨(R Z569 u28 28),Z1757,Z3328,(R Z569 u28 28)⟩,⟨Z774,(R u120 Z2056 120),Z3619,Z774⟩,⟨Z999,Z2362,Z3882,Z999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1020,Z2383,Z3914⟩,⟨(R u7 Z344 7),(R Z1391 u123 123),(R u124 (R u120 Z2690 120) 124),(R Z4128 u126 126)⟩,⟨Z579,Z1763,Z3339,Z579⟩,⟨Z785,(R u121 Z2106 121),Z3645,Z785⟩⟩,⟨⟨(R u65 Z64 65),Z1127,(R u121 Z2519 121),Z3967⟩,⟨Z443,(R (R (R Z1549 u90 90) u96 96) u126 126),(R u120 Z2791 120),(R Z4157 u127 127)⟩,⟨Z632,Z1848,Z3434,Z632⟩,⟨Z877,(R Z2169 u122 122),Z3713,Z877⟩⟩,⟨⟨Z158,Z1193,(R Z2593 u122 122),(R Z4026 u90 90)⟩,⟨(R Z487 u90 90),Z1614,(R u128 (R u120 Z2905 120) 128),(R Z487 u90 90)⟩,⟨Z704,(R u37 Z1907 37),Z3515,Z704⟩,⟨(R Z915 u90 90),Z2230,Z3775,(R Z915 u90 90)⟩⟩,⟨⟨(R Z270 u5 5),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),Z2663,(R (R Z4078 u96 96) u127 127)⟩,⟨Z531,Z1729,(R u61 (R u57 Z3123 57) 61),Z531⟩,⟨(R u71 Z748 71),(R u37 (R u7 Z1974 7) 37),Z3578,(R u71 Z748 71)⟩,⟨Z970,(R u101 Z2311 101),Z3861,Z970⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1054,Z2392,Z3923⟩,⟨(R u71 Z366 71),(R u124 Z1429 124),(R u37 Z2703 37),Z4132⟩,⟨Z591,Z1788,Z3384,Z591⟩,⟨(R (R Z809 u96 96) u112 112),(R (R Z2138 u41 41) u58 58),Z3656,(R (R Z809 u96 96) u112 112)⟩⟩,⟨⟨(R u65 Z71 65),(R u7 Z1137 7),(R u121 Z2532 121),(R Z3979 u127 127)⟩,⟨Z452,Z1556,Z2806,Z452⟩,⟨Z652,Z1865,Z3445,Z652⟩,⟨Z882,(R (R Z2194 u41 41) u59 59),Z3719,Z882⟩⟩,⟨⟨Z178,Z1209,(R (R Z2616 u49 49) u59 59),(R (R Z4033 u90 90) u127 127)⟩,⟨Z503,(R (R Z1631 u28 28) u64 64),(R u121 Z2944 121),Z503⟩,⟨(R u7 Z719 7),(R u37 Z1915 37),Z3550,(R u7 Z719 7)⟩,⟨Z924,Z2241,Z3783,Z924⟩⟩,⟨⟨Z293,Z1341,Z2677,Z4088⟩,⟨Z541,Z1749,(R (R Z3236 u59 59) u64 64),Z541⟩,⟨Z761,Z2011,Z3612,Z761⟩,⟨Z982,Z2330,Z3874,Z982⟩⟩⟩,⟨⟨⟨Z35,Z1089,Z2439,(R Z3936 u126 126)⟩,⟨(R u1 Z389 1),Z1487,Z2758,Z4141⟩,⟨Z596,Z1814,Z3390,Z596⟩,⟨(R u65 Z840 65),(R Z2143 u58 58),Z3665,(R u65 Z840 65)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u71 Z1167 71),Z2560,Z4012⟩,⟨Z460,Z1560,(R Z2830 u56 56),Z460⟩,⟨Z682,(R u37 (R Z1888 u5 5) 37),Z3456,Z682⟩,⟨Z894,(R Z2219 u123 123),Z3756,Z894⟩⟩,⟨⟨Z183,(R u120 Z1224 120),(R Z2641 u123 123),(R Z4064 u127 127)⟩,⟨Z515,(R u101 (R u65 Z1692 65) 101),(R u124 (R (R Z3102 u122 122) u123 123) 124),Z515⟩,⟨(R u7 Z725 7),(R u101 Z1937 101),Z3566,(R u7 Z725 7)⟩,⟨Z947,(R u124 Z2257 124),Z3792,Z947⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1366 u28 28) u59 59),(R u124 Z2681 124),(R Z4101 u127 127)⟩,⟨Z550,Z1754,Z3321,Z550⟩,⟨Z770,(R Z2034 u56 56),Z3616,Z770⟩,⟨(R Z995 u28 28),Z2342,Z3879,(R Z995 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1109,(R Z2459 u64 64),(R Z3958 u126 126)⟩,⟨(R u65 Z418 65),(R Z1497 u125 125),(R Z2776 u56 56),(R (R Z4151 u112 112) u126 126)⟩,⟨(R Z625 u5 5),Z1837,Z3425,(R Z625 u5 5)⟩,⟨Z866,(R Z2164 u122 122),Z3707,Z866⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z1175 71),(R Z2588 u122 122),(R Z4021 u90 90)⟩,⟨Z473,Z1590,(R u128 (R u120 Z2894 120) 128),Z473⟩,⟨Z699,(R u101 Z1901 101),Z3508,Z699⟩,⟨Z906,Z2223,Z3761,Z906⟩⟩,⟨⟨Z188,(R u121 Z1277 121),Z2647,(R Z4071 u96 96)⟩,⟨Z523,Z1712,(R u61 (R u57 Z3112 57) 61),Z523⟩,⟨(R u71 Z740 71),Z1957,Z3572,(R u71 Z740 71)⟩,⟨Z958,(R u124 Z2269 124),Z3823,Z958⟩⟩,⟨⟨Z334,Z1384,(R u120 Z2686 120),Z4109⟩,⟨(R Z571 u28 28),Z1758,Z3331,(R Z571 u28 28)⟩,⟨Z775,(R u121 Z2093 121),Z3620,Z775⟩,⟨Z1004,Z2373,Z3883,Z1004⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1021,Z2385,Z3916⟩,⟨(R u71 Z361 71),(R Z1392 u123 123),(R u124 (R u120 Z2691 120) 124),(R Z4129 u126 126)⟩,⟨Z581,Z1765,Z3341,Z581⟩,⟨Z795,(R u121 Z2109 121),Z3651,Z795⟩⟩,⟨⟨(R u65 Z65 65),Z1128,(R u121 Z2523 121),Z3972⟩,⟨Z444,(R (R (R Z1552 u90 90) u96 96) u126 126),(R u120 Z2792 120),(R Z4160 u126 126)⟩,⟨Z635,Z1853,Z3437,Z635⟩,⟨Z878,Z2170,Z3715,Z878⟩⟩,⟨⟨Z159,Z1196,Z2594,(R Z4028 u90 90)⟩,⟨Z493,(R (R Z1627 u28 28) u30 30),(R u120 Z2908 120),Z493⟩,⟨Z705,(R u37 Z1908 37),Z3545,Z705⟩,⟨Z917,Z2232,Z3776,Z917⟩⟩,⟨⟨Z285,(R (R (R Z1312 u25 25) u28 28) u58 58),(R u120 Z2674 120),Z4080⟩,⟨Z535,Z1732,(R u61 Z3166 61),Z535⟩,⟨(R u71 Z749 71),(R u101 (R u71 Z1997 71) 101),Z3579,(R u71 Z749 71)⟩,⟨Z971,(R u101 Z2313 101),Z3866,Z971⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1058,(R (R Z2432 u112 112) u127 127),Z3924⟩,⟨(R u71 Z367 71),(R u124 Z1430 124),(R u101 Z2736 101),Z4135⟩,⟨Z593,Z1791,Z3385,Z593⟩,⟨(R (R Z810 u96 96) u112 112),(R (R Z2140 u41 41) u58 58),Z3658,(R (R Z810 u96 96) u112 112)⟩⟩,⟨⟨Z87,(R u7 Z1139 7),Z2553,(R Z3997 u126 126)⟩,⟨Z454,Z1557,Z2817,Z454⟩,⟨(R Z675 u30 30),Z1868,Z3446,(R Z675 u30 30)⟩,⟨Z884,(R Z2195 u59 59),Z3721,Z884⟩⟩,⟨⟨Z179,(R u120 Z1212 120),(R (R Z2618 u49 49) u59 59),(R Z4048 u126 126)⟩,⟨Z509,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z509⟩,⟨(R u7 Z720 7),(R u101 Z1932 101),Z3551,(R u7 Z720 7)⟩,⟨Z926,Z2251,Z3784,Z926⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z1363 u25 25) u28 28) u59 59),(R u124 (R u120 Z2678 120) 124),Z4094⟩,⟨Z545,Z1750,Z3317,Z545⟩,⟨Z764,Z2022,Z3613,Z764⟩,⟨Z989,Z2332,Z3875,Z989⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1103,Z2450,(R Z3937 u127 127)⟩,⟨(R u1 Z398 1),Z1494,Z2770,Z4142⟩,⟨Z597,Z1817,Z3408,Z597⟩,⟨(R u65 Z849 65),Z2145,Z3668,(R u65 Z849 65)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u71 Z1169 71),(R (R Z2563 u49 49) u58 58),(R Z4015 u126 126)⟩,⟨Z462,Z1562,(R u120 Z2833 120),Z462⟩,⟨Z690,(R u101 Z1890 101),Z3458,Z690⟩,⟨Z897,(R Z2220 u123 123),Z3758,Z897⟩⟩,⟨⟨Z184,(R u120 Z1227 120),(R Z2642 u123 123),(R Z4066 u96 96)⟩,⟨Z519,(R u101 (R u65 Z1698 65) 101),(R u61 (R u57 Z3106 57) 61),Z519⟩,⟨(R u71 Z733 71),(R u101 Z1938 101),Z3568,(R u71 Z733 71)⟩,⟨Z948,(R u124 Z2259 124),Z3811,Z948⟩⟩,⟨⟨(R u71 Z327 71),Z1373,(R u124 Z2682 124),(R Z4102 u127 127)⟩,⟨Z551,Z1755,Z3322,Z551⟩,⟨Z771,(R u120 Z2049 120),Z3617,Z771⟩,⟨(R Z996 u28 28),Z2343,Z3880,(R Z996 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1121,(R Z2460 u64 64),(R Z3959 u127 127)⟩,⟨(R u65 Z424 65),(R Z1498 u125 125),(R Z2777 u56 56),(R (R Z4152 u112 112) u127 127)⟩,⟨Z626,Z1839,Z3427,Z626⟩,⟨Z869,(R Z2166 u122 122),Z3708,Z869⟩⟩,⟨⟨Z141,Z1182,(R Z2589 u122 122),(R Z4022 u90 90)⟩,⟨Z477,Z1591,(R u128 (R u120 Z2899 120) 128),Z477⟩,⟨Z700,(R u101 (R Z1904 u69 69) 101),Z3509,Z700⟩,⟨Z909,Z2224,Z3762,Z909⟩⟩,⟨⟨Z189,(R u121 Z1279 121),Z2650,(R (R Z4072 u96 96) u112 112)⟩,⟨Z525,Z1724,(R u61 (R u57 Z3116 57) 61),Z525⟩,⟨(R u71 Z742 71),(R u37 (R u7 Z1962 7) 37),Z3574,(R u71 Z742 71)⟩,⟨Z961,Z2276,Z3825,Z961⟩⟩,⟨⟨(R u7 Z337 7),Z1388,(R u124 Z2687 124),(R Z4112 u126 126)⟩,⟨(R Z572 u28 28),Z1759,Z3333,(R Z572 u28 28)⟩,⟨Z776,(R u121 Z2096 121),Z3632,Z776⟩,⟨Z1006,(R (R Z2376 u112 112) u126 126),Z3898,Z1006⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1724139 ok1724139)
