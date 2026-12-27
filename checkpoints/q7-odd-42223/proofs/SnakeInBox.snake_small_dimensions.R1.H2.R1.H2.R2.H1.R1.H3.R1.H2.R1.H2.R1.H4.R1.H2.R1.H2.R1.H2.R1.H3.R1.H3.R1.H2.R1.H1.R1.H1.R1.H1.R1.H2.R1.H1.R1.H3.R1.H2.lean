import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2478316 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1597575) (lf 155653) (lf 155653)) (lf 864779649745649816) (lf 125907840311429) (lf 7449747505)) (node (node (lf 42334217707533) (lf 100067101294636) (lf 42334217707533) (lf 42334217707533)) (lf 57727112241161) (lf 1712209) (lf 140203706269886)) (node (node (lf 46732801155093) (lf 14362894422) (lf 46732801155093) (lf 46732801155093)) (lf 35737416622125) (lf 6241820749) (lf 3375401)) (node (lf 32437673631771) (lf 35738356244527) (lf 130857454854310) (lf 3490135))) (node (node (node (lf 873787397950718084) (lf 85772107743256) (lf 873787397950718084) (lf 873787397950718084)) (lf 1351717) (lf 1044949476048404616) (lf 8523800679)) (node (node (lf 385055) (lf 12080144436) (lf 385055) (lf 385055)) (lf 10994520702001000833058) (lf 12544200348022960848916) (lf 3449251)) (node (node (lf 99516071190661) (lf 15436734566) (lf 99516071190661) (lf 99516071190661)) (lf 106114751783081) (lf 139103053717661) (lf 3391797)) (node (lf 121506572230797) (lf 106115691405495) (lf 1925227) (lf 3457383))) (node (node (node (lf 13221601413) (lf 139648178307096) (lf 13221601413) (lf 13221601413)) (lf 95119098552453) (lf 1794243) (lf 8389615675)) (node (node (lf 3288473609) (lf 116560447045686) (lf 3288473609) (lf 3288473609)) (lf 11068532859376786243596) (lf 999917878962077846) (lf 3326223)) (node (node (lf 47832446984211) (lf 17047519358) (lf 47832446984211) (lf 47832446984211)) (lf 1532067) (lf 140202699579551) (lf 3350935)) (node (lf 4228112407) (lf 35738356162593) (lf 7315497005) (lf 3219847))) (node (node (node (lf 22541666164741) (lf 94569274638376) (lf 22541666164741) (lf 22541666164741)) (lf 56628540137507) (lf 14832771277) (lf 17181941980)) (node (node (lf 1812127763) (lf 139650460008506) (lf 1812127763) (lf 1812127763)) (lf 7449468971) (lf 6241869851) (lf 3244315)) (node (lf 18143619768341) (lf 1396180759832092710) (lf 6913024035) (lf 3162443)) (node (lf 2214830105) (lf 565315) (lf 8523735147) (lf 10201653272)))) (node (node (node (node (lf 286739) (lf 14227767303) (lf 286739) (lf 286739)) (lf 1335331) (lf 12027664488512300269574) (lf 1657385143260479568)) (node (node (lf 9887797112474236461060) (lf 13087637548) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 10920940892388331929608) (lf 114912791199888) (lf 17249050817)) (node (node (lf 46732801122309) (lf 15436636262) (lf 46732801122309) (lf 46732801122309)) (lf 35737416605737) (lf 6241755165) (lf 3195179)) (node (lf 10404369013426501148690) (lf 35738356211743) (lf 1908841) (lf 3318163))) (node (node (node (lf 2483101701) (lf 100065759117336) (lf 2483101701) (lf 2483101701)) (lf 29140078370853) (lf 647245) (lf 7986798647)) (node (node (lf 1187975) (lf 116560312827956) (lf 1187975) (lf 1187975)) (lf 102816082665643) (lf 120960776315028) (lf 3178761)) (node (node (lf 117108525670533) (lf 17047347326) (lf 117108525670533) (lf 117108525670533)) (lf 106114751733905) (lf 1135028616763703452) (lf 3522869)) (node (lf 8117288054694580748428) (lf 106115691372719) (lf 7449960491) (lf 3375473))) (node (node (node (lf 7231862348606289805445) (lf 100066027552796) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125905424130181) (lf 1679437) (lf 8255266875)) (node (node (lf 5436219409) (lf 138550679928886) (lf 5436219409) (lf 5436219409)) (lf 97318390243469) (lf 48934106603545) (lf 3195157)) (node (lf 84023517546408279781031942) (lf 20669964324) (lf 6376104017) (lf 3473729)) (node (lf 10671579287) (lf 1441187619047604256) (lf 139104127639725) (lf 3416479))) (node (node (node (lf 92918464454789) (lf 105564391079976) (lf 92918464454789) (lf 92918464454789)) (lf 127005875314855) (lf 15906611405) (lf 69827243663423)) (node (node (lf 10403111059) (lf 13893107776) (lf 10403111059) (lf 10403111059)) (lf 91277957943850287122169894) (lf 6107586587) (lf 3490077)) (node (lf 10330320810210796666888) (lf 12282290327) (lf 127558718357668) (lf 3293515)) (node (lf 35736342700049) (lf 1614019) (lf 8523735087) (lf 11543085063)))) (node (node (node (node (lf 1204357) (lf 1867783) (lf 1204357) (lf 1204357)) (lf 2886000675) (lf 14564253893) (lf 1657384043480219696)) (node (node (lf 95118293082253) (lf 117659287601196) (lf 95118293082253) (lf 95118293082253)) (lf 8560081976655523119240) (lf 6107619411) (lf 3195139)) (node (node (lf 99516071190675) (lf 17047249022) (lf 99516071190675) (lf 99516071190675)) (lf 4362477613) (lf 68725718556701) (lf 3326251)) (node (lf 981886983952621714) (lf 34638576148527) (lf 128108608659625) (lf 3440993))) (node (node (node (lf 2483200005) (lf 13087473688) (lf 2483200005) (lf 2483200005)) (lf 10773096719422698307588) (lf 876635) (lf 2097384)) (node (node (lf 1302663) (lf 138550545711156) (lf 1302663) (lf 1302663)) (lf 129205167055019) (lf 1761367) (lf 3195149)) (node (node (lf 7822122132367603810436) (lf 138552693194836) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 864788446778294416) (lf 6376087639) (lf 3473719)) (node (lf 990879889489035404) (lf 140200686117023) (lf 16040943787) (lf 3539313))) (node (node (node (lf 319495) (lf 13087506460) (lf 319495) (lf 319495)) (lf 125906229436549) (lf 5436448781) (lf 68727732019293)) (node (node (lf 14026940553) (lf 13087752250) (lf 14026940553) (lf 14026940553)) (lf 1062946280693907596) (lf 14564384981) (lf 3277079)) (node (lf 118209782161559) (lf 169328347742228) (lf 6241787937) (lf 3178821)) (node (lf 8191210140627843104918) (lf 141300197744801) (lf 139104127393965) (lf 3539325))) (node (node (node (lf 92919001391241) (lf 13892911144) (lf 92919001391241) (lf 92919001391241)) (lf 8486285992611741450374) (lf 663631) (lf 14093884496544902529086)) (node (node (lf 29138736029715) (lf 126456722931776) (lf 29138736029715) (lf 29138736029715)) (lf 16040468655) (lf 14967070875) (lf 3424547)) (node (lf 10330573015638421438472) (lf 1414197357364863018) (lf 61029808365639) (lf 3391829)) (node (lf 87045020344130017658339344) (lf 1459208065340948484) (lf 140203773485287) (lf 12214255623)))) (node (node (node (node (lf 1335431) (lf 16912449543) (lf 1335431) (lf 1335431)) (lf 11208532131) (lf 14564237449) (lf 1007715)) (node (node (lf 139271) (lf 139649520484396) (lf 139271) (lf 139271)) (lf 32438747504683) (lf 51132995624981) (lf 3285391)) (node (node (lf 117110136283283) (lf 14362992726) (lf 117110136283283) (lf 117110136283283)) (lf 3288670225) (lf 121510733455517) (lf 3457325)) (node (lf 10478164982626875768844) (lf 69823216705567) (lf 1908965) (lf 3539297))) (node (node (node (lf 11074084997) (lf 117657945423896) (lf 11074084997) (lf 11074084997)) (lf 99517413499043) (lf 1794253) (lf 17181769944)) (node (node (lf 1695919) (lf 12214362166) (lf 1695919) (lf 1695919)) (lf 59926403964965) (lf 103367511432038939215052822) (lf 3211535)) (node (node (lf 30238247673875) (lf 138552827412566) (lf 30238247673875) (lf 30238247673875)) (lf 1482899) (lf 8523603999) (lf 3391803)) (node (lf 6375612447) (lf 7084410014100092207262) (lf 7315742765) (lf 3539315))) (node (node (node (lf 1368199) (lf 15302098972) (lf 1368199) (lf 1368199)) (lf 30239724216359) (lf 7315628109) (lf 1711436586065690716)) (node (node (lf 1204243) (lf 117660227125306) (lf 1204243) (lf 1204243)) (lf 3288719399) (lf 14564384921) (lf 3473689)) (node (lf 7895918115861830975622) (lf 34638307581975) (lf 1585318752055590944) (lf 3211591)) (node (lf 2214846489) (lf 140750441922720) (lf 1135037413930401964) (lf 3441023))) (node (node (node (lf 6198790635083801870468) (lf 126455112319016) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 26940786663461) (lf 1712335) (lf 141304358887647)) (node (node (lf 29139004497941) (lf 1695939) (lf 29139004497941) (lf 29139004497941)) (lf 16040452263) (lf 8389369947) (lf 3162407)) (node (lf 972861642219094152) (lf 12819325083) (lf 108202919607636519910162470) (lf 3539285)) (node (lf 88521223381137) (lf 14295801989) (lf 1144045712696787118) (lf 12885426183))))) (node (node (node (node (node (lf 286725) (lf 1695751) (lf 286725) (lf 286725)) (lf 864779649745649808) (lf 125908377182341) (lf 7315726417)) (node (node (lf 24740957888517) (lf 102266124582956) (lf 24740957888517) (lf 24740957888517)) (lf 26940786647049) (lf 663629) (lf 17249067261)) (node (node (lf 29139004465157) (lf 1867843) (lf 29139004465157) (lf 29139004465157)) (lf 35737416622121) (lf 8389369941) (lf 3424553)) (node (lf 32437539397651) (lf 35738356244511) (lf 127558852591782) (lf 3539287))) (node (node (node (lf 1089541) (lf 92369177608216) (lf 1089541) (lf 1089541)) (lf 24741763391523) (lf 1044953874094915720) (lf 8523800663)) (node (node (lf 647199) (lf 13087703092) (lf 647199) (lf 647199)) (lf 10994736874783114616866) (lf 12544200349672429617172) (lf 3482023)) (node (node (lf 117108257235077) (lf 16912449615) (lf 117108257235077) (lf 117108257235077)) (lf 106114751766697) (lf 139103053652125) (lf 3424565)) (node (lf 88521223348365) (lf 106115691405487) (lf 7315742763) (lf 3539303))) (node (node (node (lf 11074183301) (lf 92369446043676) (lf 11074183301) (lf 11074183301)) (lf 125905692598437) (lf 1925315) (lf 8523833451)) (node (node (lf 5435957257) (lf 117659958689846) (lf 5435957257) (lf 5435957257)) (lf 97318390292645) (lf 122060220711062) (lf 3457297)) (node (node (lf 47832447049751) (lf 138553901154406) (lf 47832447049751) (lf 47832447049751)) (lf 1532051) (lf 1004422578034032798) (lf 3375425)) (node (lf 6375596055) (lf 1441187619047604256) (lf 68726792233005) (lf 3277179))) (node (node (node (lf 22541666230281) (lf 98967321215016) (lf 22541666230281) (lf 22541666230281)) (lf 56628540203047) (lf 15906513101) (lf 16980476124)) (node (node (lf 10109185061857406386195) (lf 12885450816) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 4228243495) (lf 6376087635) (lf 3277083)) (node (lf 13745439023113) (lf 1396180759832092694) (lf 130307766132901) (lf 3195211)) (node (lf 35736342732817) (lf 581699) (lf 7449960495) (lf 10470088732)))) (node (node (node (node (lf 548899) (lf 14228185172) (lf 548899) (lf 548899)) (lf 2617548835) (lf 12027736546106338197510) (lf 1657385143260479536)) (node (node (lf 9887797121270329483268) (lf 11543371820) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 10920940892388331913224) (lf 5839167571) (lf 141304291885248)) (node (node (lf 83417800140907063963435012) (lf 16912449603) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 26941055115281) (lf 8389369885) (lf 3244331)) (node (lf 102815008792731) (lf 69823350956087) (lf 7047274537) (lf 3342687))) (node (node (node (lf 4630585349) (lf 102264782405656) (lf 4630585349) (lf 4630585349)) (lf 24741763391493) (lf 876621) (lf 7986667575)) (node (node (lf 1302673) (lf 117659824472116) (lf 1302673) (lf 1302673)) (lf 129204361732267) (lf 118761551593620) (lf 3211529)) (node (node (lf 117110136348821) (lf 117661971955796) (lf 117110136348821) (lf 117110136348821)) (lf 864788446912544936) (lf 1135028616763637916) (lf 3359031)) (node (lf 990879889489084564) (lf 106115691372703) (lf 7181459499) (lf 3408241))) (node (node (node (lf 1105927) (lf 102265050841116) (lf 1105927) (lf 1105927)) (lf 99517413499013) (lf 5436448837) (lf 8255135803)) (node (node (lf 82209907429036952849055752) (lf 139650191573046) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 130304007577741) (lf 5973401625) (lf 3227925)) (node (lf 118207768879251) (lf 20669964308) (lf 6376103969) (lf 3506497)) (node (lf 14966579355) (lf 1441187619047604256) (lf 139104127590605) (lf 3441021))) (node (node (node (lf 92919001325701) (lf 11274838056) (lf 92919001325701) (lf 92919001325701)) (lf 100617059360931) (lf 14832738445) (lf 69826975096895)) (node (node (lf 1237139) (lf 116561118134336) (lf 1237139) (lf 1237139)) (lf 11879702699) (lf 8255135771) (lf 3522845)) (node (lf 10330573015638421454868) (lf 104465886920854) (lf 129757741613220) (lf 3342667)) (node (lf 2214797329) (lf 1630403) (lf 69826438324327) (lf 11543830572)))) (node (node (node (node (lf 1335429) (lf 1867911) (lf 1335429) (lf 1335429)) (lf 6644097059) (lf 13356277897) (lf 1007735)) (node (node (lf 95118293049477) (lf 15302230060) (lf 95118293049477) (lf 95118293049477)) (lf 1044928033423917192) (lf 5839151123) (lf 3227907)) (node (node (lf 117108257235091) (lf 14227767375) (lf 117108257235091) (lf 117108257235091)) (lf 3288702993) (lf 68725718491165) (lf 3375405)) (node (lf 1286173) (lf 34638576148511) (lf 1908967) (lf 3473761))) (node (node (node (lf 4630683653) (lf 10201194520) (lf 4630683653) (lf 4630683653)) (lf 95119098552483) (lf 12175328519692063703106) (lf 2097368)) (node (node (lf 1433735) (lf 139650057355316) (lf 1433735) (lf 1433735)) (lf 1053937981860438178) (lf 103367511432038939215151174) (lf 3244301)) (node (node (lf 7822230218758660702340) (lf 139652204838996) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1499317) (lf 8523604059) (lf 3506487)) (node (lf 1302559) (lf 140200551866551) (lf 130857723322538) (lf 3359091))) (node (node (node (lf 581639) (lf 13892812828) (lf 581639) (lf 581639)) (lf 6641602578041397330052) (lf 6241755205) (lf 1711436586065690716)) (node (node (lf 11879587985) (lf 12482895930) (lf 11879587985) (lf 11879587985)) (lf 1062944631225090188) (lf 119311441764505) (lf 3375385)) (node (lf 118209782145171) (lf 12148056213) (lf 5973352481) (lf 3195205)) (node (lf 1318945) (lf 141300197630113) (lf 1135037413930598604) (lf 3359103))) (node (node (node (lf 10268844169) (lf 116559507521576) (lf 10268844169) (lf 10268844169)) (lf 8486322021408760414342) (lf 647239) (lf 14093884496544902398014)) (node (node (lf 46730922074131) (lf 138551351017536) (lf 46730922074131) (lf 46730922074131)) (lf 11745452199) (lf 122060556427418) (lf 3178789)) (node (lf 720660063086346376) (lf 1414197357364863002) (lf 56631493189671) (lf 3424597)) (node (lf 88521357631641) (lf 14295867589) (lf 140203773485231) (lf 12214919222)))) (node (node (node (node (lf 1335443) (lf 16912539772) (lf 1335443) (lf 1335443)) (lf 1351843) (lf 15637979273) (lf 1007699)) (node (node (lf 253969) (lf 100067638165556) (lf 253969) (lf 253969)) (lf 32438613270563) (lf 12544200349672429731908) (lf 3293443)) (node (node (lf 86321931657349) (lf 1867855) (lf 86321931657349) (lf 86321931657349)) (lf 4362477585) (lf 139103053766813) (lf 3522861)) (node (lf 88521223397525) (lf 69823216672815) (lf 15638241449) (lf 3359079))) (node (node (node (lf 13221568645) (lf 15302066200) (lf 13221568645) (lf 13221568645)) (lf 125905692565667) (lf 1925325) (lf 8523849851)) (node (node (lf 927837191354318982) (lf 13087719478) (lf 927837191354318982) (lf 927837191354318982)) (lf 11068262641749675245580) (lf 122060287959238) (lf 3244303)) (node (node (lf 30238650343447) (lf 139652339056726) (lf 30238650343447) (lf 30238650343447)) (lf 1532087) (lf 105785658223678075989245982) (lf 3473723)) (node (lf 2080595991) (lf 9371810785588751483038) (lf 68726792478765) (lf 3252619))) (node (node (node (lf 1630343) (lf 126454307012636) (lf 1630343) (lf 1630343)) (lf 56628003282983) (lf 6241755149) (lf 208915598770268)) (node (node (lf 1543675923) (lf 15302344762) (lf 1543675923) (lf 1543675923)) (lf 4228259887) (lf 1777877) (lf 3490073)) (node (lf 7896026202252887867526) (lf 65425170161703) (lf 1585318751787155488) (lf 3227975)) (node (lf 4362346527) (lf 1153027620231053472) (lf 1135037413527748780) (lf 3506559))) (node (node (node (lf 1155085) (lf 138549740404776) (lf 1155085) (lf 1155085)) (lf 22542605918217) (lf 1695943) (lf 140754603065566)) (node (node (lf 46731190542357) (lf 14227767363) (lf 46731190542357) (lf 46731190542357)) (lf 16040583343) (lf 6241869853) (lf 3211559)) (node (lf 972865490711134344) (lf 104466155389082) (lf 108203214755541699262988326) (lf 3359063)) (node (lf 106113677893785) (lf 15369543813) (lf 7449976937) (lf 12886007872))))) (node (node (node (node (node (lf 548869) (lf 1105999) (lf 548869) (lf 548869)) (lf 864779649745617040) (lf 8412670172895966150788) (lf 7315529777)) (node (node (lf 42334217674757) (lf 105564659515436) (lf 42334217674757) (lf 42334217674757)) (lf 57727112224777) (lf 5436448785) (lf 141304359002305)) (node (node (lf 46731190509573) (lf 1867971) (lf 46731190509573) (lf 46731190509573)) (lf 3288719401) (lf 6241820701) (lf 3457321)) (node (lf 50031738724379) (lf 69823350956091) (lf 1071984270166769830) (lf 3277149))) (node (node (node (lf 872488965) (lf 94568200896536) (lf 872488965) (lf 872488965)) (lf 29139809902627) (lf 1044953874766020744) (lf 8523800631)) (node (node (lf 647215) (lf 12080242740) (lf 647215) (lf 647215)) (lf 10994736881380318601250) (lf 121510599237781) (lf 3514795)) (node (node (lf 117110136316053) (lf 16913129596) (lf 117110136316053) (lf 117110136316053)) (lf 97318390276241) (lf 1135028616763703500) (lf 3473717)) (node (lf 121506840682637) (lf 106115691405471) (lf 7449960547) (lf 3359083))) (node (node (node (lf 13221666949) (lf 94568469331996) (lf 13221666949) (lf 13221666949)) (lf 99517145063557) (lf 1925339) (lf 8523833435)) (node (node (lf 3288604689) (lf 15302311990) (lf 3288604689) (lf 3288604689)) (lf 97318390292621) (lf 1777753) (lf 3490065)) (node (node (lf 84022336846697872777953286) (lf 139653412798566) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 837769598329962642) (lf 1144036915530023070) (lf 3408193)) (node (lf 6375858207) (lf 175926223028272) (lf 139104127639781) (lf 3375485))) (node (node (node (lf 9739988966106397196292) (lf 100066832859176) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 88859811084653856798556166) (lf 14832738501) (lf 2089087)) (node (node (lf 10134659219) (lf 13087801408) (lf 10134659219) (lf 10134659219)) (lf 7449468967) (lf 8255168603) (lf 3326235)) (node (lf 48929945346069) (lf 1396180759362191382) (lf 129757943210180) (lf 3244363)) (node (lf 2214830097) (lf 680003) (lf 8523735143) (lf 11274616839)))) (node (node (node (node (lf 9518817198302440767492) (lf 14362001415) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 2885984291) (lf 15503909063) (lf 1657385143260282928)) (node (node (lf 9887797121271134789636) (lf 13892943916) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 792726454291169416) (lf 6107603027) (lf 3162371)) (node (node (lf 83418980732527781374738436) (lf 16913031292) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3288703017) (lf 68725718556749) (lf 3260715)) (node (lf 102814874558611) (lf 69823350956079) (lf 15638257893) (lf 3375457))) (node (node (node (lf 2483134469) (lf 105563317338136) (lf 2483134469) (lf 2483134469)) (lf 29139809902597) (lf 745551) (lf 17248887001)) (node (node (lf 1433745) (lf 15302295604) (lf 1433745) (lf 1433745)) (lf 102815948431523) (lf 120960574849172) (lf 3227913)) (node (node (lf 117110136283269) (lf 15302557780) (lf 117110136283269) (lf 117110136283269)) (lf 797232803100295312) (lf 1135028616360984732) (lf 3408183)) (node (lf 990879889489084556) (lf 140200686117047) (lf 109412288176133265261609002) (lf 3457393))) (node (node (node (lf 73735) (lf 105563585773596) (lf 73735) (lf 73735)) (lf 125906229502117) (lf 6241787981) (lf 114248139091603012690067514)) (node (node (lf 11879456909) (lf 105565599039546) (lf 11879456909) (lf 11879456909)) (lf 792728653582860428) (lf 5973385241) (lf 3211543)) (node (lf 100615985504407) (lf 169328347742228) (lf 6376071201) (lf 3522881)) (node (lf 12819095703) (lf 175926222913568) (lf 139104127590573) (lf 3473789))) (node (node (node (lf 10268778629) (lf 13087604776) (lf 10268778629) (lf 10268778629)) (lf 127005338427555) (lf 8707854109071898083468) (lf 69826438225983)) (node (node (lf 1269907) (lf 117660629778496) (lf 1269907) (lf 1269907)) (lf 11879702695) (lf 14967087323) (lf 3178785)) (node (lf 10330573011789929414664) (lf 1531963) (lf 1062977070777794724) (lf 3277139)) (node (lf 4362346521) (lf 1613893) (lf 69826438324271) (lf 12080021511)))) (node (node (node (node (lf 1597573) (lf 15435874311) (lf 1597573) (lf 1597573)) (lf 6644129827) (lf 15638143175) (lf 974947)) (node (node (lf 112710479093893) (lf 126455380754476) (lf 112710479093893) (lf 112710479093893)) (lf 1044931881915957384) (lf 102157552558725185994768402) (lf 3252619)) (node (node (lf 99516339626131) (lf 14228774996) (lf 99516339626131) (lf 99516339626131)) (lf 35737416572945) (lf 105181121517887267174711324) (lf 3391789)) (node (lf 51129237069845) (lf 69823216705591) (lf 15638257833) (lf 3490145))) (node (node (node (lf 4630814725) (lf 13892780056) (lf 4630814725) (lf 4630814725)) (lf 99517145063587) (lf 1695949) (lf 1900760)) (node (node (lf 1433759) (lf 102266795671606) (lf 1433759) (lf 1433759)) (lf 1417261) (lf 103367511432038939215151126) (lf 3326221)) (node (node (lf 1237015) (lf 15302574166) (lf 1237015) (lf 1237015)) (lf 1532085) (lf 8523604055) (lf 3522871)) (node (lf 2214846491) (lf 140200551866543) (lf 1941613) (lf 3391859))) (node (node (node (lf 1122439) (lf 116558702215196) (lf 1122439) (lf 1122439)) (lf 1368103) (lf 7315497029) (lf 208915598884972)) (node (node (lf 14027071633) (lf 13893058618) (lf 14027071633) (lf 14027071633)) (lf 1062946280693858444) (lf 1777879) (lf 3408153)) (node (lf 118209782210711) (lf 12148048020) (lf 1585318752055656528) (lf 3227973)) (node (lf 35736342749213) (lf 106115624206496) (lf 1135037413930598572) (lf 3383707))) (node (node (node (lf 11342585993) (lf 117659019165736) (lf 11342585993) (lf 11342585993)) (lf 8486322024707295297670) (lf 778319) (lf 14093884496544365527102)) (node (node (lf 29139004465171) (lf 139650862661696) (lf 29139004465171) (lf 29139004465171)) (lf 16040452267) (lf 1810525) (lf 3195173)) (node (lf 7969714099905612644488) (lf 1414197357163397146) (lf 108203214782563847118798918) (lf 3473749)) (node (lf 106113677910173) (lf 15369609413) (lf 1144045712696983758) (lf 12482723847)))) (node (node (node (node (lf 1597587) (lf 17046683655) (lf 1597587) (lf 1597587)) (lf 11476983971) (lf 1044953874766020804) (lf 811091)) (node (node (lf 385041) (lf 102266661453876) (lf 385041) (lf 385041)) (lf 58826892337187) (lf 12544200349672429731860) (lf 3326211)) (node (node (lf 99516339658901) (lf 1867983) (lf 99516339658901) (lf 99516339658901)) (lf 97318524526761) (lf 139103053717709) (lf 3457327)) (node (lf 88521223397517) (lf 69823216672799) (lf 15638241449) (lf 3408231))) (node (node (node (lf 10000375941) (lf 126454038577176) (lf 10000375941) (lf 10000375941)) (lf 125906229436579) (lf 1794255) (lf 8389615723)) (node (node (lf 5435957261) (lf 12214460470) (lf 5435957261) (lf 5435957261)) (lf 11068532859376786292772) (lf 122060287959190) (lf 3260687)) (node (node (lf 47830836387863) (lf 15436906598) (lf 47830836387863) (lf 47830836387863)) (lf 1499299) (lf 140202699612375) (lf 3522875)) (node (lf 4228112411) (lf 9371806279240076607646) (lf 8389501005) (lf 3449251))) (node (node (node (lf 1122313) (lf 138548935098396) (lf 1122313) (lf 1122313)) (lf 56628540153895) (lf 7315496973) (lf 141304224653533)) (node (node (lf 1812111379) (lf 126456320278586) (lf 1812111379) (lf 1812111379)) (lf 3154468903) (lf 14564368537) (lf 3522841)) (node (lf 7896026205551422750854) (lf 65425170161687) (lf 1585317652275527712) (lf 3293511)) (node (lf 18143888220177) (lf 140750441808032) (lf 1957999) (lf 3539327))) (node (node (node (lf 15944059559941) (lf 139649252048936) (lf 15944059559941) (lf 15944059559941)) (lf 57727112241189) (lf 1827023) (lf 140754603065534)) (node (node (lf 29138736029701) (lf 14228676692) (lf 29138736029701) (lf 29138736029701)) (lf 8781505959783715651750) (lf 68725718605909) (lf 3260711)) (node (lf 972865490711117960) (lf 1564735) (lf 108203214782563847118569510) (lf 3408215)) (node (lf 106113677893777) (lf 125908377247941) (lf 7449976913) (lf 1597447))))) (node (node (node (node (node (lf 286727) (lf 1695879) (lf 286727) (lf 286727)) (lf 864779649611399312) (lf 1630279) (lf 7047094321)) (node (node (lf 42334217805837) (lf 11543273516) (lf 42334217805837) (lf 42334217805837)) (lf 10920940892388331929636) (lf 663569) (lf 17249067201)) (node (node (lf 46732801187861) (lf 15435874371) (lf 46732801187861) (lf 46732801187861)) (lf 4362477615) (lf 8389369933) (lf 3522857)) (node (lf 10404368998033204142098) (lf 35738356211759) (lf 130857387475110) (lf 3277151))) (node (node (node (lf 1409359877) (lf 98966247473176) (lf 1409359877) (lf 1409359877)) (lf 29140078338083) (lf 1044953874766004360) (lf 7986798679)) (node (node (lf 9961593105864873607174) (lf 13893009460) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 96218878664867) (lf 120960776315076) (lf 3547567)) (node (node (lf 99516339626117) (lf 17046683727) (lf 99516339626117) (lf 99516339626117)) (lf 106114751766673) (lf 995415378645057692) (lf 3506485)) (node (lf 720662262378037388) (lf 140200686117051) (lf 8255299691) (lf 3285391))) (node (node (node (lf 13221798021) (lf 98966515908636) (lf 13221798021) (lf 13221798021)) (lf 125906229469349) (lf 1053962173398220994) (lf 8523833403)) (node (node (lf 5436088337) (lf 126456051843126) (lf 5436088337) (lf 5436088337)) (lf 130303739125901) (lf 5973401685) (lf 3490067)) (node (node (lf 84023517438318590189256710) (lf 139654889193596) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1482805) (lf 1144036915261587614) (lf 3440961)) (node (lf 14966595743) (lf 175926223028256) (lf 130307900350637) (lf 3391869))) (node (node (node (lf 9740061023700435124228) (lf 102265856147496) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 100617059377319) (lf 15906480325) (lf 69827243663455)) (node (node (lf 1220755) (lf 12885549120) (lf 1220755) (lf 1220755)) (lf 7449600047) (lf 6376087579) (lf 3391773)) (node (lf 48930482233365) (lf 11437512784544503480342) (lf 129757943210148) (lf 3260747)) (node (lf 4362346525) (lf 811075) (lf 7449927727) (lf 11275395112)))) (node (node (node (node (lf 1106053) (lf 14362402902) (lf 1106053) (lf 1106053)) (lf 6644080675) (lf 8486466157489704943750) (lf 1657385142991847472)) (node (node (lf 95117487743109) (lf 116559775957036) (lf 95117487743109) (lf 95117487743109)) (lf 1044931881915957412) (lf 5704933395) (lf 3187075)) (node (node (lf 86321931657363) (lf 17046683715) (lf 86321931657363) (lf 86321931657363)) (lf 35737416605713) (lf 51132995575837) (lf 3309867)) (node (lf 120409073885339) (lf 69823350956063) (lf 15638257893) (lf 3408225))) (node (node (node (lf 4630618117) (lf 10201096216) (lf 4630618117) (lf 4630618117)) (lf 29140078338053) (lf 876623) (lf 17181769944)) (node (node (lf 1695889) (lf 126455917625396) (lf 1695889) (lf 1695889)) (lf 129205167038635) (lf 990910679573102740) (lf 3178765)) (node (node (lf 6641530511650192507012) (lf 126458065109076) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 864788446912512144) (lf 1826911) (lf 3424567)) (node (lf 990878240020267148) (lf 140200686117039) (lf 16040960235) (lf 3482023))) (node (node (node (lf 188423) (lf 10469531676) (lf 188423) (lf 188423)) (lf 125905692565637) (lf 7315529805) (lf 2072701)) (node (node (lf 11879456905) (lf 12482797626) (lf 11879456905) (lf 11879456905)) (lf 1062946280693907620) (lf 14564384981) (lf 3227927)) (node (lf 118208171548823) (lf 169328347742228) (lf 6376005665) (lf 3547567)) (node (lf 14966579351) (lf 141300197744817) (lf 130307497500845) (lf 3506557))) (node (node (node (lf 11342520453) (lf 11274936360) (lf 11342520453) (lf 11342520453)) (lf 6715398561535624495238) (lf 1695823) (lf 14093884496544902529118)) (node (node (lf 1220629) (lf 15302393920) (lf 1220629) (lf 1220629)) (lf 12819243183) (lf 14832853147) (lf 3391779)) (node (lf 10330573015638421454856) (lf 1414164371814563866) (lf 1892455) (lf 3375445)) (node (lf 4362346513) (lf 46734412128261) (lf 69826438291503) (lf 12080701492)))) (node (node (node (node (lf 1204359) (lf 15436144742) (lf 1204359) (lf 1204359)) (lf 10699552938607316860963) (lf 15637995657) (lf 974931)) (node (node (lf 112711552966797) (lf 138550008840236) (lf 112711552966797) (lf 112711552966797)) (lf 1044931881915941000) (lf 1744981) (lf 3260675)) (node (node (lf 117108525670547) (lf 14362001487) (lf 117108525670547) (lf 117108525670547)) (lf 4362477609) (lf 139103053766869) (lf 3440941)) (node (lf 10478164982626875818004) (lf 69823216705583) (lf 15638257833) (lf 3514795))) (node (node (node (lf 10000343173) (lf 116558433779736) (lf 10000343173) (lf 10000343173)) (lf 125905424130211) (lf 1679555) (lf 17181769944)) (node (node (lf 1695903) (lf 105565330604086) (lf 1695903) (lf 1695903)) (lf 59926672416811) (lf 103367511405016791359471638) (lf 3162383)) (node (node (lf 17044108140563) (lf 126458199326806) (lf 17044108140563) (lf 17044108140563)) (lf 1482915) (lf 6376054815) (lf 3359035)) (node (lf 4228128799) (lf 140200551866527) (lf 8389501035) (lf 3424627))) (node (node (node (lf 1237127) (lf 117658213859356) (lf 1237127) (lf 1237127)) (lf 30239321546787) (lf 5167947789) (lf 208915598884956)) (node (node (lf 7674638256168252833928) (lf 116560715481146) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288719403) (lf 14564384921) (lf 3424537)) (node (lf 6715326495144419672198) (lf 1499191) (lf 1585318752055656480) (lf 3342661)) (node (lf 35736342749209) (lf 140750441922736) (lf 1067481769849749676) (lf 3408255))) (node (node (node (lf 11342651529) (lf 15302197288) (lf 11342651529) (lf 11342651529)) (lf 1384489) (lf 909391) (lf 14093884494345342271550)) (node (node (lf 46732801122323) (lf 1695811) (lf 46732801122323) (lf 46732801122323)) (lf 12819226791) (lf 6241869909) (lf 3227941)) (node (lf 972865490711134356) (lf 11585104751532957843482) (lf 108203214782563847118798886) (lf 3490133)) (node (lf 106113677910169) (lf 15369674949) (lf 1076488969238724782) (lf 12483354682)))) (node (node (node (node (lf 1597603) (lf 17046757502) (lf 1597603) (lf 1597603)) (lf 1368227) (lf 972891882010476680) (lf 1666398940256026706)) (node (node (lf 647185) (lf 105565196386356) (lf 647185) (lf 647185)) (lf 58827831877675) (lf 12544182333624451366932) (lf 3350935)) (node (node (lf 117108525703317) (lf 15435874383) (lf 117108525703317) (lf 117108525703317)) (lf 106114751783085) (lf 121510330736797) (lf 3375413)) (node (lf 121506840682651) (lf 96114251522628260181950494) (lf 1908905) (lf 3424615))) (node (node (node (lf 11074117765) (lf 138548666662936) (lf 11074117765) (lf 11074117765)) (lf 99517413531813) (lf 1925327) (lf 8389615707)) (node (node (lf 2214731785) (lf 13893025846) (lf 2214731785) (lf 2214731785)) (lf 11068532859376786292748) (lf 118761685827734) (lf 3293455)) (node (node (lf 47832447000599) (lf 16913301628) (lf 47832447000599) (lf 47832447000599)) (lf 1499283) (lf 140202699612319) (lf 3277119)) (node (lf 6375596059) (lf 1581121) (lf 8389500973) (lf 3187075))) (node (node (node (lf 22541129293829) (lf 139648446742556) (lf 22541129293829) (lf 22541129293829)) (lf 30239724199971) (lf 14027432133) (lf 17181941996)) (node (node (lf 5570207763) (lf 138550948364346) (lf 5570207763) (lf 5570207763)) (lf 4228243499) (lf 1777817) (lf 3195163)) (node (lf 1253401) (lf 1396149973036613654) (lf 7181492323) (lf 3342663)) (node (lf 35736342732825) (lf 1597507) (lf 7449960551) (lf 10200743943))) (node (node (node (lf 24740957921293) (lf 98967589650476) (lf 24740957921293) (lf 24740957921293)) (lf 57727649128487) (lf 1958095) (lf 140754602934462)) (node (node (lf 46730922074117) (lf 14362001475) (lf 46730922074117) (lf 46730922074117)) (lf 1450033) (lf 68725718605853) (lf 3309863)) (node (lf 1269787) (lf 35738356244535) (lf 130857454854342) (lf 3424599)) (node (lf 106113677861009) (lf 117111747289221) (lf 7449944113) (lf 1105987))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x129a4a4c3110789 0x14242ae494b87ee 0xe241b1494d8906 0x132c25b494f8286) (w 0xd824a8c62b027e 0x110c010495384ba 0x25563e487208887 0x1c8a4abc6410ca9)) (q (w 0x1eec3b249598d42 0x256e00684330d26 0x1d144aec7c90ee1 0x2586353874c92bf) (w 0x34349c6950d25 0x1a443e086b88d2b 0x6044b1c00d014e 0x6640cb80830306))) (q (q (w 0x259e3de874692cb 0x1d0c4b4c7d50e55 0x1e6e3ea879a92d7 0x1f1a4b6c4dd0c65) (w 0x25c63a2896f8f92 0xf1a4b9c3c70cae 0x7b44b9497592e2 0x25de352877692e7)) (q (w 0x12724bcc9590f95 0x87413a497b92be 0x25fe114834892fb 0x1b024c0c50b0aad) (w 0x1d7c360c0a70d3e 0x261604882d49307 0x1aa24c3c62906c9 0x29c03386b70f7e)))) (q (q (q (w 0x262e3d9861e9313 0x1c9a4c6c5110cad 0x1f543e2498f92ee 0x1ece30f86570f66) (w 0x1c844c8c7c90da9 0x1ca24c9c16d0e43 0x1f543a147298d4e 0x265e3de877e932b)) (q (w 0x1ef439749998fb2 0x1f724cdc7d90e5f 0x77c1e6499d8d4e 0x268629a8556933f) (w 0x268e0e480e902ad 0x1e7e3cf87bd0fb1 0x155a4d2c7d50fa5 0x159a4d3c50503ce))) (q (q (w 0x1a9c39a49a98b36 0x1d344ce86728e6b 0x26564ca87d28e9b 0x26943d4499d8796) (w 0x26b6305866f1357 0x1e3a4d7c7450799 0x1f1e3e389b18f92 0x137431a49b38aae)) (q (w 0x1e563cb8794936b 0x25c41e649b78e96 0x26ee2c686309373 0x1d8a4dec5210cc1) (w 0x29c21986b90f82 0x177e2f385df137f 0x1cae39587d50da5 0x1e324e0c3950ce5))))) (q (q (q (q (w 0x271633789c3934a 0x1bf24e3c58d0c5d 0x137c31c46fd8f4e 0x227c34488b09393) (w 0x1b8c3d3870c9397 0x27362cc86388e1b 0x234646887f70041 0x273e40589150175)) (q (w 0x824e8c6890c71 0x167c31c48fd91fa 0x1c263e087088c73 0x25543a249d38d9a) (w 0x275e2cc863493ab 0x1dc24ecc5cd0cbd 0x137c0bd49b19362 0x27763de871693b7))) (q (q (w 0x1c8a4efc4c50c69 0x1f2438a49dd93ba 0x1b7e3e086de8e2b 0x137c4eb49e18d9a) (w 0x2796245849e93c7 0x1e424f3c4df0c69 0x117c20249e98d42 0x18d222fc4250846)) (q (w 0x27b626f89eb8b3e 0x1c624f7c3210175 0x1a9c37547198f5e 0x274626f89d08dd7) (w 0x27c623c847b0849 0x1f3a4f9c6a30e49 0xea41b549f58f2e 0xe9405d49f784ce)))) (q (q (q (w 0xfa41f58422874b 0x12224fdc02113f3 0x27f6212842307e6 0x18c24ffc3f70ad1) (w 0x136c31a4a018d12 0x117a502c59f1407 0x186c32b49fd93fa 0x195a504c4a1140f)) (q (w 0x103425f4a0b8c82 0x10941fa8488941b 0xd42507c9f10846 0x284e1e68a1193aa) (w 0x159a373c7c90dcd 0x1a243194a158b9a 0xf3250cc87b142f 0xd040104a1b93aa))) (q (q (w 0x263c1a74a1d8686 0x28861218296943f 0x18ba511c11f02f1 0x263c24f4a258d06) (w 0x288e26e8a22944f 0x2ea514c5030ab9 0x1562515c3af0762 0xa92516c4e709c2)) (q (w 0x28be15d82c10b46 0x19ca4e4c59f1391 0xe8c1d24a318a6a 0xe9634f876a8747) (w 0x1a7e08f85210951 0x28ce1da83b70175 0x1ba251ac6830cc1 0x1d8c21946e98d4a)))))) (q (q (q (q (q (w 0x1a16342865e8ec7 0x159251bc5e50c11 0xe541b14a3987ee 0x1ddc5044a3b8c4a) (w 0x1c9c35086a50f96 0x1ef43b946a18e46 0xf223b9c7cb0d4b 0x19041bf865712e2)) (q (w 0x28f632383709413 0x19d633b86130ce9 0x151233bc48b0969 0x81a278c1cb09e2) (w 0x254a100c2010156 0x1f2a103c6250716 0x25e432a4a3f8f7a 0x18ec32a4a41869e))) (q (q (w 0xc6c24386109487 0x291e3e08690948b 0x29262f285350ce9 0x1a3e34787610865) (w 0x34e06982f10175 0xd2a3b0c1230955 0x25a43e246a18d42 0x1f4c3ea871e9497)) (q (w 0x29361c583c48fa7 0x15a2527c2210691 0x15a2528c2490806 0xa4a529c3f70b1e) (w 0x295e2cd8a558492 0xe7c35e87a70e7d 0x1f543bd439f814e 0x1dee08083508e7f)))) (q (q (q (w 0x29660f689b90ca9 0x296e027805106c9 0xdfc32a89710789 0xc442df8a5d8c82) (w 0x254e314895294bf 0x2986206858f0b05 0x161a531c2af05a5 0x1b5a532c5dd080e)) (q (w 0x299e1e1896792ce 0x1b6a534c3fb0ad1 0xe441b04a6b8f2e 0x25c16a4a6d84b2) (w 0x10cc34c876694df 0x1d9e115828a8d33 0xd32538c101093d 0x79c1e64a738442))) (q (q (w 0x29de2cc856694eb 0x18c253cc4d90c65 0xc5c1e64a7b8b36 0x29fe26f863294fb) (w 0x18d2540c4d50c65 0x7b40b54a8389b2 0x9541434a85899a 0x2a262a5816a950f)) (q (w 0x1dc2545c151097d 0x77c1e347719322 0x1d963b284329323 0x1c0a546c9b70ab9) (w 0x25841e447038f7a 0x14144bd83cc951f 0x16644a0497b862e 0x1354549c6351523))))) (q (q (q (q (w 0x1a8e3518704952b 0x18ba54bc09705a5 0x1cbc4a94a998b26 0x136c2534a9b8e8e) (w 0x1ae635c80a6953b 0x1b5a353c6a70db9 0x27d436d46d78f7a 0x1b760f0855c8db7)) (q (w 0x2a7e193831f0175 0xd8a550c59b0ad1 0x1c12551c13f0c56 0x4e44b1470593e6) (w 0x186c24e49f38276 0x2a9e4b58aa2954b 0x1272554c37f0786 0x1dc2114aab8a06))) (q (q (w 0x195a556c4df0b3e 0xd2a3b9caab0ee6 0xf32557c1710e42 0x18ca558c16f12ce) (w 0x4045574ab38d16 0x25ac1e34ab5899a 0x1dae3b58432956f 0x190455cc50b0cad)) (q (w 0x263e4c7849c9577 0x18ac4654abd8696 0x18a44654abf9276 0x27a43bf4ac1928a) (w 0x78425a877f8aae 0x1dc21349e9827e 0x1ab2561c4df0b3e 0x41c0f846ad8f76)))) (q (q (q (w 0x1eec3aa4ac58202 0x1efc346800c8eab 0x2b2631d8672958f 0x2b2e11982ad0599) (w 0xaca566c2490acd 0x14bc25e45b18b62 0x195a568c135159f 0x2ea391c723147e)) (q (w 0x4d425e47f78fee 0x2b4e391834a947f 0x14a252ac06f14a9 0x12da294c52d0872) (w 0x185c24e452d8916 0x2b5e30d849a95ab 0x27d432d4ad98cae 0x3bc1a547778eee))) (q (q (w 0x2b6e0a8817a93eb 0x21da4f7c32913dd 0xfb420e4add8452 0xeac1d480ba95bf) (w 0x1194230841c8753 0x1c8e31d872295c3 0x1612571c15102ed 0x1272572c47f08f6)) (q (w 0x52c25e4ae78916 0xd34382828695d3 0x2bb620684ba95d7 0x2362202c3e90809) (w 0x2872577c8e10a6a 0x287627781a70126 0xfb424084070841 0x1af63d386bc95e3))))))) (q (q (q (q (q (q (w 0x95412e8a611129 0x2bd620684c095e7 0x1bd257bc25506c1 0x18ec32b46f58f82) (w 0x9742f2857c95f3 0x2bf60838ad295f7 0x7c435b87bf0dd9 0x95414a41f1814e)) (q (w 0x2c062d7867c95ff 0x13023fbc8d50fed 0x11ac1684b0382a2 0x13b433f4b0588d2) (w 0x61c00482a2960f 0x2c2e29784ba9613 0xa8c21983a50e21 0x3434986e0874b))) (q (q (w 0x3dc4b14693830e 0x2c360c383748e23 0x1bca4c5c7d51315 0x34118868d0f7e) (w 0x1bce3ea87368d1b 0x6aa39bc74f0e79 0x1a44006473d81de 0x2c3e2ee86808d23)) (q (w 0x1b3257ec51115f9 0x291e0a3800d148e 0x12d235ec6bd014d 0x15fa588c48b027e) (w 0x2a9432b4b13881a 0x268e02b89a2962b 0x16c2278c47d09e1 0x15c0ad45b185ea)))) (q (q (q (w 0x9ce02c827282b7 0x151a207c3eb081d 0x11f42a1454788fa 0x17e623f85f88a87) (w 0x15122fac47f0be9 0x16413a454588fa 0x9be02c826e84eb 0x9c22fbc47f0bed)) (q (w 0xbcc4be427180b2 0x55e02b815692fb 0x5620aec05702b9 0x11e4244415980ae) (w 0x1e602a80788913 0x1a02069c47f01a5 0x13c0a34b178766 0x5260278148828f))) (q (q (w 0x102a204c0530811 0x134032440b80a6 0x19e026806680cb 0xfc229dc4750a75) (w 0xf9424a43f187c2 0x9960288264892b 0x298a0a2c04f0289 0x13545064a638b92)) (q (w 0x2c462648b109633 0x117a4c4c04d1311 0x18ac4a7445f93f2 0x27ce02789f2929f) (w 0x27f250ec4411439 0x1a7400649f993f2 0x1a5e34b800c8d3b 0x29a006c69b0019))))) (q (q (q (q (w 0x1adc053469b8d76 0x29e35f80a68d6f 0x32a35dc6c50195 0x1b1c07140cb8d86) (w 0x1afe377821681c7 0xba210bc6f1042d 0x1da421942e98e3a 0x12563b684948867)) (q (w 0x187a2d6c7a50b59 0x1edc30f46c38f6a 0x187e3dc861e8d8b 0x16b2326c7c30c99) (w 0x1ebc3d045ad8faa 0x1bbe3d787ac8d8f 0xba2065c7af0195 0x1e5c3c042e98f5e))) (q (q (w 0x1aee3cb86ba8de3 0x1ce2071c79701c5 0x1f2435f471d8f92 0x1b0e3e486c28d7f) (w 0x1b1210bc7bd042d 0x1d3c38d46c58f7a 0x1c1e3a787068e37 0x1ada37cc7bf0df1)) (q (w 0x1f0435846b78f7e 0x1b263e086c88d63 0x1a4239cc7c10ea5 0x1f043b146918f82) (w 0x1d4e3dd875a8e9f 0x1b3a365c7bb0d95 0x1eec37b46cf8f76 0x1a5e3d386968def)))) (q (q (q (w 0x323adc7890eb9 0x1e24053400d8f12 0x10ce3c48432814f 0x1b9235ac7410d69) (w 0x1d0434e46e58e82 0xfa61f480208d3b 0x8221bc4370041 0xfac01043df87be)) (q (w 0x1106220802087d7 0x823a0c7fd0041 0x2224010475d91f2 0x1da643680208ec7) (w 0x823b6c9110041 0x21440104781920a 0x1e5e48480208f13 0x823d0c9010041))) (q (q (w 0x239401047a59146 0x1eb645d80208f4f 0x823d7c8310041 0x742234021921a) (w 0x5600a8446803b 0x111a00fc01f088d 0xf8c20444479002 0x102e1f1840a8813)) (q (w 0x102a204c4730811 0x201c3ae440b88e6 0x103e23d840e8ebb 0xf7a3dac05912f9) (w 0x16c1f543df8ffe 0x1d06025874087d7 0x1d8a223c807088d 0x1f9c3b447638fd6)))))) (q (q (q (q (q (w 0x1db640f876c8ed3 0x1e223c0c8130f01 0x205c3cb47898fc6 0x1e8640787a08f2f) (w 0x1e923dbc80b11f9 0x1fec3d347a58fde 0x1eb63f987ac8f4f 0x823d7c7e10f5d)) (q (w 0x18ac58840219036 0x1eee3208a408f73 0x2ea3deca0f13f1 0x1efe15482ad0eba) (w 0xabc00a801d0f6d 0x11023e0c915055a 0xf523e1c3430682 0x16dc4df47c98646))) (q (q (w 0x24416647d5860e 0x724074815c8fc7 0x21bc43589628fd7 0xd8430983708ffb) (w 0x202e12c82991003 0x1eda418c62506c1 0x2c62428c339066e 0x222651d886d826a)) (q (w 0x24aa451c6831266 0xc2455488bb89aa 0x2ac19648e583be 0x1982177c2ef077a) (w 0x2144454432d8d12 0x1afe30a86be877b 0x1daa428c96702e1 0x186c324849d0a1e)))) (q (q (q (w 0xa641b7837109d6 0x4e407d869d13e6 0x11c41f089f289d7 0x3ec282855d0946) (w 0xd8430a82168a1f 0x143c12b82230536 0x1d0c37989691016 0x1d2c3ca874512ba)) (q (w 0x5c4031806102d6 0xc241e687470dae 0x25ea10bc1df01f6 0x77c07d83610c2e) (w 0x233c4f9825911f3 0x95c47c48fd91a6 0x1d0c4b4821711fa 0x5ac0b8806300c2))) (q (q (w 0xc241e687470dae 0xa1a47cc0fb03be 0x1a0c111862f0b12 0x233c46988e113e6) (w 0xe2c1c3835911be 0x18438188f906fe 0x1b5c0b5817100c6 0x77c18483cd0e8e)) (q (w 0x4d450648f981f6 0x5ac448889511fb 0x25a436b8aa312a6 0xdfc4c887430e8e) (w 0x3ec0ef88f91106 0x121c2d489be9203 0x28f429c85330ce2 0x15742ab86250c8e))))) (q (q (q (q (w 0x14140f3894d1082 0x20f42c9862f0d06 0x26943ca89531016 0x1d0c3a589690de6) (w 0x20cc184837f078a 0x20fc415882f0fbe 0x662480c901104a 0x242603f89058a0a)) (q (w 0x2002482c0831209 0x13ac4c4829b04be 0x5c409d8909120a 0x1b9c4ae86d702d6) (w 0x1d143a389690de6 0x264407d81df0e86 0x1f94435882306fe 0x2404430886710de))) (q (q (w 0x1a0c444885e84bf 0x215c42d85930c5e 0x1d0c4b48aa312a6 0x2174184837f078a) (w 0x211442588211086 0x166449e425f84be 0x2102480c5931003 0x164c31786831112)) (q (w 0x254c41e84c71072 0xdfc1e2874312d2 0xc24266883f1056 0x18bc2c988949113) (w 0x1334412490592a6 0x133441148899112 0x231212fc25f1112 0x2b3c2ab4909939a)))) (q (q (q (w 0x243609a88c30a0a 0x1a0c46585051341 0x3ec0b5890d1212 0x1d2c3ca87470dae) (w 0x133418481df079a 0x232443288291092 0x97e1de825f1102 0x13c287839109d5)) (q (w 0x128c1f0855d08e2 0x12da275c0fb0a0a 0x237a287c7330de2 0x28ea484c8cd142e) (w 0x2402486c16d0e56 0x24462c4828904ba 0x25a44a98b1911e1 0x24340b881350da6))) (q (q (w 0x95c4f9497b872a 0x1bcc1b0880b12fb 0x27e6031806112d2 0x15741f68481084d) (w 0x27f63b7878d0946 0x27f44b489f91475 0x29061ca862500ba 0x24344bd813f11d9)) (q (w 0x25ee2cc88ee921b 0x14140f0890d1482 0x239c42688f501f6 0x2436344868311c6) (w 0x1b6435189110c69 0x166449f46d982e2 0x78418686d91482 0x3ec34389470a0a)))))))) (q (q (q (q (q (q (q (w 0x2174485892311e6 0x1b664848633121a 0x2592484c29912c5 0x24360cc825700fe) (w 0x1bcc37383611016 0x244636986d512d2 0x290641f8a171059 0x2b3e44b8a171109)) (q (w 0x1b6250cca1910d1 0x285c45b46d9899a 0x2b3c50c86d91192 0x97e1de825f1482) (w 0x19cc14d84e70d25 0x18943238a3d06e6 0x88c14d86be8db3 0xdfc27589f904ae))) (q (q (w 0x4fc46c88ff122e 0x5c40b5806100c6 0x1bcc4ae86d70f2a 0x1d0c3a287470e96) (w 0xc2407d81df079a 0x215c0f68aa889d7 0x131426a84eb1096 0xcb446f44eb8612)) (q (w 0x14d44f446bf919a 0xe44486836493d3 0x1b5448889690dce 0x18ac09f816b0da6) (w 0x135449c850503c2 0x2064485892301f6 0x243635f84c510ba 0x1894476848b13d1)))) (q (q (q (w 0x213428288f509aa 0x243433086890d06 0x9644be490d898a 0xef4275890c9223) (w 0x2594082869492fb 0x50412b84870d36 0x18ac2ae836306c2 0x20e428281e7129e)) (q (w 0x1f7c41784c509aa 0x1e543a286e71066 0x25a4379880b0e96 0xdfc18483c50e86) (w 0x2596196882c820b 0x20fc4158821020a 0x25f612f83bd12fa 0x1354461850515cd))) (q (q (w 0x77c1e6874512ba 0x27a607d84c50612 0x21244f4832d116d 0xef44be88c91052) (w 0x4fc542497d84be 0x13543a388910dae 0x3ec441837f1322 0xcb444249e9908a)) (q (w 0x225c412888113d2 0xef612f83bd12fa 0x2a8c4bec4d510e9 0xdfc4c8874312d2) (w 0xcb443449f99046 0x2194421887b13f2 0x97e12f83bd10ce 0x24ac49788a30cc1))))) (q (q (q (q (w 0x1d0c4b48aa312a6 0x24c442a837f1322 0xd821dec8d7106e 0x11c41f0891115aa) (w 0x18c282855d0946 0x3ec0b8816b00c2 0x1d144ae84cd1147 0x1d0c4b4874b0f2a)) (q (w 0xdfc4c887470dae 0x23f40b549f983be 0x1e2250cc4cd11fb 0x216a520c01f003a) (w 0x254c51d885710da 0xf2c3a189691546 0x2b3e42f81ed062e 0x27e442e86610d06))) (q (q (w 0x744684ad586fe 0x103420f4b11803e 0xfb402e848115de 0x5c42ae855711ba) (w 0x1b5c3ca82070946 0x1d1c3a5896912ba 0xc5c1e587430e8a 0x238426685050716)) (q (w 0x3ec0ef86610d06 0x2b5656a884b11be 0xa8c29a89d3028d 0x95c0c181810b52) (w 0xdc4338867304b2 0x269451d836106e6 0x29343a189690de6 0x21043128647062e)))) (q (q (q (w 0x20841bf86610d06 0xad456a883f1056 0x6141d243bd877a 0x19c417085a904ae) (w 0x191c51e836106e6 0x1e54499894d0c4a 0x1a0c4b486f3134a 0x264433087430e96)) (q (w 0x24c442a837f03be 0xad446b88fb1226 0x1b5c3ca88a293a7 0x1d1c3a5896912ba) (w 0x2b564c887430e8a 0x215a58dc37f03be 0x1d0c4b48aa309aa 0x2c6c0f683170796))) (q (q (w 0x2bba58ec4c506fe 0x1e542ab8b1f89aa 0xe2c18b83cb0e96 0x198434188e10a0a) (w 0x131458e884b03be 0x2c8626a8938963b 0xf1c3a189691546 0x217446f81df06fe)) (q (w 0x274e26289d3163a 0xcdc58ec3390f5d 0xef44e988271647 0x28ec4888360877b) (w 0x85a4e9c3950c4a 0xd5c12f4217899a 0x2c9618483c484bf 0xf141b9871d0e89)))))) (q (q (q (q (q (w 0xc5c1e54b278612 0x32a595c1ed1653 0x1af403181e9090e 0x6b40c3807b0dc6) (w 0xc24593817f09ce 0x1ee23b86470326 0x1ec4488b191129 0x4d409c813b04b2)) (q (w 0x296c1b086710ce6 0x2a8c31286471476 0x1302596c37f12a6 0x3bc0d589a309e2) (w 0x7b4266840d11fa 0x2cb4499893b128a 0x269436b8aa312a6 0x1d0c3a3874912d2))) (q (q (w 0x23f61ab837f1656 0x2a8c1b1886d11b1 0x1d0c4b4820711ba 0x18941c58b2f8796) (w 0x220c470830903da 0x23f6319868311fa 0x51a598c9c71075 0x3844f0c18713c2)) (q (w 0x2c9c0e185350a66 0x18943238a3b0ce6 0x2cc4599c6831082 0x25a44d28953107a) (w 0xc241bf83c50e86 0x23f40c988251056 0x7400f876291fb 0x25a43a18b2a9663)))) (q (q (q (w 0x4e409d807a966b 0x28ec52d86710ce6 0xdfc40586250c8e 0x202e26a893a80f7) (w 0x25a44d28aa3165a 0x1a0c59587430e92 0x23f647e837f0cc2 0x25a44d28b330cc1)) (q (w 0x23f44128b250e86 0x2cba47ec19306fe 0x1a0c47081ed0c4a 0x2382596c3090cc2) (w 0x20ac596838b146a 0x97e12f88fd1106 0x216a36cc84f0db1 0x18bc2c9892f042e))) (q (q (w 0x2c943a1896912a6 0x239442a421786fe 0x241210bc21709d6 0x26444f4874312d2) (w 0xdfc10b8845111e 0x254c54c883c842f 0x414592874312d2 0x85c41288371042)) (q (w 0x2c64497421786fe 0x4ec36c89f91256 0x28ec52d81350272 0x2a8c4d286f30c4a) (w 0x2cac3a1896912a6 0x27e449946d986fe 0x1b6634186d910be 0x223c58d89e91111))))) (q (q (q (q (w 0x256a36cc6d9108a 0x28f44a68257053e 0x1e540c1818506c2 0x1d2c59389690de6) (w 0x79c31286470e86 0x21040828b251112 0x20bc3ef88331042 0x1a0c36c8825106e)) (q (w 0x97c011837f042e 0x13ac44488f8820b 0x212c44188d71056 0x1ec3a44105820a) (w 0x1d0c4d286f312d2 0x130203dc37f164a 0x268c278840d1016 0x24ec4a281270356))) (q (q (w 0x1984341807b1166 0x1d0c4b48aa312a6 0x1ee1bf8357164a 0x49c0d8803f06a9) (w 0x1ee03d887f042f 0x1ee03d8217104d 0x41403d82171139 0x1c3c151407b84be)) (q (w 0x4162d4800d801a 0x19c409c809d04ae 0x28ec4e98361147a 0x1d0c4b486f3134a) (w 0x24cc4c886250c8e 0x202447d891310aa 0x27e4567409d86fe 0xad41de8023013a)))) (q (q (q (w 0x1ec330868306fe 0x95c29a8a46813b 0xdcc33981c301c2 0x1bcc4d28a3b06c2) (w 0xc5c526874312d2 0x1a0c42086250c8e 0x1f7c1de80230cc2 0x1ec1bf809d105e)) (q (w 0x13341c58ad4813b 0x77c330868311c2 0x27442588d71056 0x70e0f683ca813b) (w 0x24d210bc483137d 0x160212fc5cd097a 0x97c33143bd8b26 0x1d0c4d286730a5e))) (q (q (w 0x191c51d81351656 0x97e1bf8aa30c4a 0x13c633185cd1281 0x2cd212fc68304be) (w 0x24da12fc25f06fe 0x19c42ee84d50b02 0xd8412a8743134a 0x254c40586250c8e)) (q (w 0xdfc18b83cb1546 0xf2c3a1896903da 0x97c31681ed062e 0x97e330868306fe) (w 0x1b6604981270361 0x97e12f88271646 0x18941c58317165d 0x198434188e103da))))))) (q (q (q (q (q (q (w 0x27412f880b9056 0xcdc010407b80f6 0x97e0d580ed013b 0x97c444c1150139) (w 0x135450c46d98db2 0x2a8c4a989391286 0x1d0c3a389690dae 0x21740ef80fb1322)) (q (w 0x24c41bf883f0db2 0x18be26a862e8db3 0x298422f48e58b26 0xd7c0b7825500ba) (w 0x164c20684bf026a 0x2a8c4a989431272 0x1b5c49881ed099a 0x2c943a189690e8e))) (q (q (w 0x122421248fd86fe 0x6a4055805d012a 0x4d44d1815702de 0x13342c9840d097e) (w 0x23f4008812703da 0x1d1c36b893106ae 0x2a8c4a989431272 0xdfc592874312d2)) (q (w 0x2a8c49c84d5107e 0xdfc592874312d2 0x133447c4011907e 0x225c008885d09d6) (w 0x20fc46f88b10db2 0x1cf2008c07b1262 0x25541b9834b02fe 0x29343a187450de6)))) (q (q (q (w 0x1a0c4208647062e 0xf1203dc37f0cc2 0x25543a281a9862e 0x41c36cc34b09d7) (w 0xdfc41b807b1042 0x1cf60f683c680f7 0x23e61a589550e8a 0x24161bf88fd8202)) (q (w 0x139c0c3870d0545 0x4ec12c82570b52 0xdcc33986710272 0x269451d8361147a) (w 0x191c3a189690de6 0x24144998b2b0c4a 0xdfc0c986610d06 0x13aa386c07b056a))) (q (q (w 0x4041a544eb86fe 0x27a607c834a920b 0x1c34275890510aa 0x25544bf407b80f6) (w 0x27e659287450e1b 0x25fc4474a19904a 0x1ec50c84eb120a 0x1b6203dc80b06fe)) (q (w 0x20fc46f810106fe 0x46008807b1262 0x17a41b0899b0ce1 0x23c203dc62504b2) (w 0x254c51d88ed10da 0x16a458444eb9546 0x28f4339867109ce 0x1cbc38e87d906e6))))) (q (q (q (q (w 0x15fa36cc6470e5a 0x23c4405c40d0b26 0x17742f28acf91da 0x1f6433986710a6a) (w 0x189432384eb0e5e 0x13ae344868311ea 0x7c00e80150f4d 0x13ae275866095ab)) (q (w 0x7c00e80150f49 0x1a2434188f49613 0x13ac1ca86611637 0x2c9e247849c89d7) (w 0x228a595c0151661 0xb02451c4cd03c2 0x2592596c30b00fe 0x27ca275c01109d6))) (q (q (w 0x25960b8816b00c6 0x178429c8487137d 0x1cbc29987d90ce2 0x228c4a685570aba) (w 0x1894369876f0f1a 0x14140f0807b099a 0x18c0f581709147 0x14cc29c89be965f)) (q (w 0xa8c0c383769663 0x29c35e870f0dc6 0x2c4600a8b109667 0x13ae00884eb0d7d) (w 0x1af438786e30db1 0x2cbc3398539014e 0x1cbc53588a30fb2 0x1334312873312d2)))) (q (q (q (w 0x1afe1ca864700f6 0x28ec49c886d1285 0x1afc36ccaa312a6 0xe54491890b1032) (w 0x2cde4798687128e 0x162459cc4d50c69 0x2cc42e084830c22 0x19c429a85e11272)) (q (w 0x29ac3ec8b2f0ce6 0x1cc4399872f0dde 0xc34491890b1032 0x2cf62e08b309677) (w 0x189459b8b3b0db1 0xe54323807b099a 0x2cde4798687128e 0x97c59dc03f0361))) (q (q (w 0x3bc07d835510ba 0x2cde4e58b3704bf 0x2594599854b164d 0x8b429c85330bc2) (w 0x2cbc3398671044a 0x29ac45187d9069a 0x1cbc4aa871d12ba 0x1894396873312d2)) (q (w 0xe54323807b099a 0xe5436c48a38202 0x1cb438688a28db3 0x248c48588190db2) (w 0x23cc3438b37128e 0x2a8c59086328db3 0x248c48588190d7e 0xbbc1ec46bf872a)))))) (q (q (q (q (q (w 0xd5c35f82b507ba 0xbbe46f866511e6 0x24340d881271111 0x28ac19380cd112e) (w 0x206c49283dd07b2 0x97c17789470c66 0x2732066c8f31162 0x2a2424e425f89aa)) (q (w 0x122c09f82ef8f72 0x1bc449f825f1272 0x1cb4399895d14d6 0x24fa35fc4cd0202) (w 0xbba386c4d5139a 0x1c9c39f8a6b12ee 0x4fc24584cd0e3e 0x15a4208858285df))) (q (q (w 0x88449f89c70b1a 0x9744a182ef069a 0x18ac09f836504aa 0x40435f870d1272) (w 0x102a35fc83f1262 0x332386c69b0ea6 0x20fc46f86d90d7e 0x4600884eb1262)) (q (w 0x33631085e50ce1 0x1354275c5930c69 0x1b663118a308d7f 0x20f2444c5e10e9d) (w 0x166441d48a38d7e 0x1354515c635121b 0x2a2619988289463 0x209a590c90d0c61)))) (q (q (q (w 0x163450a4b339512 0x20f4110883b142b 0x26944aa80cd0692 0xf1450c87430e8a) (w 0x21043238385062e 0x28663448683105a 0x7bc112822d0e21 0xf144ca80cc8e23)) (q (w 0x1daa59bc647070a 0x12ca59fc4f70a02 0x2d0e3378b419332 0x2c825a2c5990c61) (w 0x28664158b331432 0x9bc2d782190acd 0x29842bf82f90bf2 0xbe42fc4b33881a))) (q (q (w 0x23125a3c57f0b06 0x2d262c986831666 0x231c5a486d91185 0xf2c3a189a5019a) (w 0x232c0f68647070a 0x22ba5a4c3170d06 0xc5c34188b3166e 0x2d362cc8b389697)) (q (w 0x2d2a5a7c6470199 0xf125a5c6bf0666 0xe1431185350e9a 0x1a0c45988ab0c8e) (w 0x191c36c474d8666 0xc5c5a5874c96a3 0x2d2e2c685668e9b 0x1d3650c874d1691))))) (q (q (q (q (w 0x133407d85050939 0x5542a284ba9693 0x2d4e5a688ee82ab 0x1d3445b83331395) (w 0x236a3a6c6890022 0x1cfc3694b55969a 0x2a145acc4b516af 0x2d225adc48b099a)) (q (w 0x2d7e3a28b5d92ba 0x22725b0c7950aad 0x2d9645a8b638666 0x1eb23a6c0110e9a) (w 0x22fc00f8015003a 0x2da62d785f696cf 0xf32584c8a71611 0x2db618b8b6b83da))) (q (q (w 0x2dbe32383850db1 0x2dc62e585c51611 0x2daa3a6c74d0cc1 0x2dce1a589550e8a) (w 0x1a6a5bac5cd0cc5 0x236a5bbc38d071e 0x269433a4b798b32 0xc5c5b94b7b8e86)) (q (w 0x19ba5bfc10116fb 0x1794310860f0a9e 0x1bbc38f89a50b16 0x1afc478454f8e4a) (w 0x1a241a5854f1703 0x2cf25c1cb1b0c8e 0x182c33783970b72 0x162c2f28621019a)))) (q (q (q (w 0x269437786bf11e2 0x2ad438f872500c6 0x2e0c5ba888512fe 0x239c47187f90202) (w 0x2cf658d86470d12 0x2e0e20385dd0afd 0x23c45c2c4b30cde 0x1c7c2a7873f134a)) (q (w 0x1a245ba888512fe 0x188c2458647099a 0x156a2a7cb1b0a6a 0x1e542598a7115e2) (w 0x1c9c02e873f12ee 0x22144bf8ab50e3e 0x188c29a854f16ea 0x1a2459e88ed0916))) (q (q (w 0x1a2447784cd1636 0x23ba2a7c68912f6 0xc34578c88516ea 0x12fa2a7c6890a9e) (w 0x153c466415582aa 0xf1a2a7c68916fe 0x286c1a54b3d93aa 0xbc22b808896ff)) (q (w 0x1340b64b8794e2 0x25dc5384b89809e 0x8a44494b8b8e4e 0x290600a8a40971b) (w 0x2cf25c7c48b1691 0x198259ec34b070a 0x23a456a454f8a9e 0x60c09b80e295ab))))))))) (q (q (q (q (q (q (q (q (w 0x1dac34a86c1091e 0xa6c14c829f0eca 0x2e3c49b40e38202 0x153e2a78a188533) (w 0xf741ec83ab153d 0xa7c34786ae9433 0x2e3e16082bd0112 0xaf4043808301c5)) (q (w 0x1c643938b2d0582 0x21e114877b0e4a 0x38e008854f0e99 0x153e49586bf125d) (w 0x1d0c4d28b6f169e 0x7b41c283170796 0x1a2434188eb1266 0x2cb635f892a8e9b))) (q (q (w 0xd225c8c4870ab5 0x16644964b9393aa 0x1d345cbc631172b 0x38e07188d7106e) (w 0x182a3a6c5c50cc5 0x17944d649ab9356 0x163c2b249ad8b16 0xe643394b9987ea)) (q (w 0x123427b849c9737 0x2e7e3008674973b 0x7b459e4ba18ab6 0x1794310866e9747) (w 0x14042d289be974b 0x187c3378399072e 0x188c5a88535093a 0x187e5ce86470916)))) (q (q (q (w 0x2cbc30f8b4d1271 0x1ca44d28a6b12ee 0x242c40c871f0e4e 0x241426681011246) (w 0x20fc46f88b1127e 0x2df4479461f9262 0x40430f89470d0e 0x187e41f89311162)) (q (w 0x187e30f8b45127d 0x2e9e4a186bf1271 0x38c46483330c3d 0x2e8c43e40118022) (w 0x38e08086610d06 0x21a230fc385169d 0x1da2071c32d01c6 0x2e8e00a801f003a))) (q (q (w 0x38e43980e31045 0x21d45d4cb4d10ed 0x2eb619988629757 0x2cf2071c86701c6) (w 0x1bf43714baf8202 0x844273818704ca 0x19c409c813b05ca 0x28f41b9861f0ce6)) (q (w 0x1bcc4d28a3b06c2 0xdfc1e3874312d2 0x2d6a37ec6470c4a 0x2d6e312813f0a6a) (w 0x49c5d8c24b06a9 0x16a405e8b309767 0x6644a6855d05ca 0xd8451e86730ce2))))) (q (q (q (q (w 0x1bcc4d286e70f2a 0x1d0c3a2874b12d2 0xdfc07d85051322 0x191c31281ed099a) (w 0x28ec3958a84929b 0x2ed62ee85809323 0x21f40f6894d0df9 0x21bc344868310d2)) (q (w 0x1984411886b0fca 0x219c43980e310ca 0x25364388ba281c7 0x4600880e310f5) (w 0x191c1cb85e90ce1 0x182c241888881c7 0x14e45cd48898c22 0x121c35d4b9b8c8e))) (q (q (w 0x262a5d1c0630632 0x19ba1f3c3e507ce 0x19ca5dbc47708ea 0xfc20dcc1b70372) (w 0x123c24e849f08a6 0x1adc35c87510d22 0x2e8e0f58ba29773 0xf12278c4f11131)) (q (w 0xf1a5ddc3030702 0x5c25dec1d70706 0x163c5994bbf94d6 0xf941f0849e9667) (w 0x1274229849e9783 0x120c280855488a7 0x18401a828a9787 0x11c423a855a978b)))) (q (q (q (w 0x113422584a2978f 0x11c423b860e9793 0x13c026816e9797 0x2f3e2b0857a979b) (w 0x2c925e8c4f70aad 0x49c3d74bd3870a 0x79c1e34bd5822a 0x222424386b897af)) (q (w 0x7942ae48898c22 0x2f6609388d083cb 0x2f6e1ce839b0d71 0x2f7618683171109) (w 0x19ca5efc3850351 0x740104be18a5e 0x2f8e492801f002a 0xa8a2f1c5e30c15))) (q (q (w 0x24c0244be58b52 0x192c229876a97cf 0xd8a5f4c61b0c92 0xa1a488c3611222) (w 0x1d9a5f5c22304ae 0x2fac34a876780c2 0x954530893897db 0x2fbe1ca83611546)) (q (w 0x26fa5f8c1e916fd 0x2fce48d89031022 0x2e265c48bc1137d 0x126a5e2cbc507e1) (w 0x1eb25fac3e507c2 0x11d42aa4bf78672 0x16f43294bf988e2 0x8541bb4bfb8a1a)))))) (q (q (q (q (q (w 0x6ec1b943779316 0x76409d816e8377 0x7a60f483cc97fb 0xe543384bff862a) (w 0x300e11286909803 0xcdc5ec4c058d72 0xf125ecc3550672 0xa22181c303071a)) (q (w 0x123c5864c0786b2 0x178e18285e2961b 0x26320dac1b506e5 0x4543db4c098c82) (w 0x6dc1b14c0b824e 0xe0c0da83c6981b 0x95c0b18364836b 0x216c08a8796981f))) (q (q (w 0xc5c4dc86569823 0x2d3a609c64103da 0x30561ca89531336 0x2aaa4b9c50312e5) (w 0x164c4574c17899a 0x306e34386309833 0x2d4460ec99b1545 0x5842ab4c1f872a)) (q (w 0x188c29a8aab096a 0x304a610c5030916 0x120c2ef4c238a06 0x177e308860b090e) (w 0x133424381eb1451 0x30962648ae68c23 0x27924cfc317133d 0x49c3d649e58992)))) (q (q (q (w 0x49c6084c279092 0x9443b14c1190b6 0x30a619c8337049a 0x4044594c2b86aa) (w 0x1a943ca849d1842 0x1f143e587cf0e7e 0x122c26485030ca6 0x27164e28554985b)) (q (w 0x1daa617c6f10e65 0xdcc2d181870dca 0x30c61b980e106e2 0x9ba619c77102d9) (w 0x160c2bf8c3585f2 0x30e64bc8a0a986f 0x26945c24c3b920a 0xd225c2c6230e7e))) (q (q (w 0x30fe32a8c3d92f2 0x310631185350cdd 0x1e42468c33911a1 0xe1c35c4c438dae) (w 0x311e2f9867c988b 0x1ee24dcc9b90cb5 0x1daa3bfc4cd0efe 0x3126329863d0c7e)) (q (w 0x312e19e833f07d1 0x1cc2075c0eb02b9 0x313e2be8c4d8d8e 0x155a628c9830811) (w 0x29ac3ca816b15a2 0x15d412d8c5098a7 0x1d4c3b24c518aee 0x1ac435c4c558812))))) (q (q (q (q (w 0x65c0cc81bd0116 0x289e513834c98af 0xd8a602c22d1809 0x8741594c598716) (w 0x2a8c61787b8843b 0xa40158a26985f 0xd3401a8a70944f 0x5c436a895512ba)) (q (w 0x87201ac0fd144e 0xa4428421d85e6 0x214607e8a13079a 0x316e34887590811) (w 0x241262ec4d10975 0x31861e38c5f93aa 0x2ad2631c6ef0e91 0x74c5474ab583da))) (q (q (w 0x31960ed83c6951f 0x100c1f44c678712 0x31ae123835498d3 0x12aa636c3f70955) (w 0xcdc6344c6f89b6 0x110a634c4ab0672 0x18ca638c23b049e 0x136c3194c738d06)) (q (w 0x31de26d84ae98eb 0x19f263cc99b0199 0x1a0c3184c7b8d06 0x254c4b583ca98fb) (w 0x3206232856c98ff 0x5aa54ec3f71539 0x280c46b4c8383c2 0xd946268576990b)))) (q (q (q (w 0x31362c5825d0bca 0x321e25a8b5702d5 0xc5c1c58a9b1499 0x322e4c5871e9913) (w 0x77c24e877102d5 0x323e4aa8904991b 0x1c9a648c9770e65 0x25743be4c938de2)) (q (w 0x122c24e84b3192b 0x20aa64cc505192f 0x327646b8c9b89ba 0x1cae1b2872b02d9) (w 0x2d8a64fc6891501 0x137c50b4ca18202 0x32965bc8a009947 0x18c2653c4db142d))) (q (q (w 0x257424e4ca996f2 0x32b626d8a989957 0xd2a657c5170cc1 0x41c5bf4cb193aa) (w 0x137c4e64cb383ce 0xf2c4b58362996b 0x4041778904996f 0x32ee2cf86309973)) (q (w 0x244210cc219186d 0x101c25c4cbd8c2e 0x12d430d86d8997f 0x1d0c39f89a51983) (w 0x85a661c4cb0e7a 0xfe43b04217890e 0x331e1fc84a6998b 0x18d2664c6450cdd))))))) (q (q (q (q (q (q (w 0x33362628ccb96f2 0x48c255803b02f1 0x334632289be999f 0x334e1c683070795) (w 0x32a46658683163d 0xa5c12188da99ab 0x235c650817099af 0x17426f84db1056)) (q (w 0x22d4433888319ae 0xe2c17f83170622 0x1e344d286750c1e 0x1e643c986ef0d4e) (w 0xe2c1b047938ab6 0x9a445a8ca18c4a 0x122c2594cd784aa 0x236446b862319b3))) (q (q (w 0x101c66dc4d509b6 0x29f44334cdd8b0a 0x179446e8cdd19ae 0x1cfc4b087930bba) (w 0x156c3c6879912d2 0x2ddc2f486748f27 0x335e3af87530d82 0xe34668c64319a1)) (q (w 0x102c2f28a491882 0x336c33b813d19ae 0x233c469873f134a 0x20ac24184870fea) (w 0x188c26d88d709be 0x26fa66ec4d511b2 0x2924620838f0c86 0x157c3624cdf8bca)))) (q (q (q (w 0x19dc09e89bf0c86 0x337c3ed87d90de2 0x188c3fa88cf11a6 0x4f44c146c58916) (w 0x234c66d86770816 0x235c26f882b0fea 0x135446c862309b6 0x190c2f08b429307)) (q (w 0x188c66b89bf0816 0xe3c5cf83ca99bf 0x260c4cb87d919be 0x334c2ab84f70d8a) (w 0x122c66e87430f1a 0x136c41588d911ae 0x121c24184df09aa 0x1fd446788d30f26))) (q (q (w 0x1e4e4d8849a8d8b 0x1b140f684df1055 0x233434188e119aa 0x332c3168ccd194a) (w 0x121c34d46c59952 0x1e543a98cd30ab6 0x1f743ed840b12c2 0x190c2f08c411686)) (q (w 0x85c2ad49b18c46 0x1cfc4b0878d19a6 0x1d4c2058cdb0f06 0x233c46989b10eca) (w 0x137c41581ed0fea 0x235c26a88d90916 0x1d0c66949b189b6 0x233c4698cdd042e))))) (q (q (q (q (w 0xc6c1e64b9f8fea 0x258466986b919ab 0x1d3c5cf855b0f32 0x7b43fa88cf11a6) (w 0x310436187d6973f 0x17945cf86430abe 0x235c311848b1362 0x136c41588d915de)) (q (w 0x1a0c47084df09aa 0x333465288cd1952 0x7b45e849b19996 0x137c26d882b11ae) (w 0x2e7e2998cdd0f1a 0x31042f28b8511b9 0x12442998645134a 0x7b427b8c9c99b7))) (q (q (w 0x159264ec55b0aaa 0x135446c4cdf87da 0x2e7c64e878d19b6 0x233434188e10a66) (w 0x332c3168ccd194a 0x4045b24b9f9952 0x114c26f882b0f72 0x333426a88d90916)) (q (w 0x25743c6873f1996 0x136c46b4b658f1e 0x326a5b2cccb16ca 0x2f0c2ad88d703da) (w 0x333465288cd16ca 0x1a0c58f84831996 0xf2a58fcca91996 0x26944b086750bfe)))) (q (q (q (w 0xf2a2ffc78d0f32 0x156c3038cdd0e86 0xe3c29c81db0bfe 0x1b145cf8b1f1362) (w 0x32944668ccd1996 0x17fe654868311c2 0x181e35b86af0111 0x156a362c4d5081d)) (q (w 0x1f6466049b1936e 0x26de399872f0de2 0x265c3c687d91741 0x18642ba4b1f8e7e) (w 0x3940ab4575819a 0x12fc25d81cf16cb 0x326e3438632973f 0x327625484f50cad))) (q (q (w 0x59c34a8b77078d 0x8b4112834b01e2 0x25843948bff0692 0x2d5446c4ca58fa2) (w 0x32a618b89b896ab 0x332a0a2c0db0289 0x1e7c2be4cc189be 0x336e26a89ea8f3f)) (q (w 0x196a655ccab0f1d 0x16542c24cdd92de 0x338e4d280cc99c3 0x12a2672c24711b5) (w 0x90c1474ce789b6 0x16542c04ce98b36 0x1de4394890499d7 0x122c0808aab19db)))))) (q (q (q (q (q (w 0x33044158ccd16c6 0x2d545bc8a0311ae 0x195a5b1c5ff11be 0x40455549b39366) (w 0x140c3b94aab8916 0x26fa678c48b19df 0x280a679c5e90bc2 0x33de46b8cf596f2)) (q (w 0x26fc67cc63d0ca9 0x33e267dc3070faa 0x186c4c74cf98b6e 0x263e0808657120a) (w 0x1f4467ec7290695 0x263e080898f19ff 0xd2a680c5bf0cb5 0x1ae43488d0381e2))) (q (q (w 0x341e27a84a89a0b 0x14c44df4d0981de 0x74c0b94d0b8a6e 0x343e343896c9a1b) (w 0x344618a81ef0799 0x26fa689c58d0c69 0xf34633838703de 0x257424d4d15878a)) (q (w 0xd8413c83489a2f 0x116427c87649a33 0x195a22cc6570caa 0x47c0bb4d1b8c7e) (w 0x166c31a4d1d83f6 0x34862cd88da9a3f 0x1952691ccdb11b1 0x47c2574d2592de)))) (q (q (q (w 0x3306660882a9a4f 0x1ca439a8d190789 0x17944d54d1992c2 0x301c0b74d29819a) (w 0x1a42603c6a70e0e 0x19c2695c0f301fe 0x13b42a249ab9356 0x12fc5cf81cf0952)) (q (w 0x155a696c4d118ba 0x1b624e1c6731386 0x2d8c45a8cc1183a 0x30762ff88df0c76) (w 0x95412e858311b9 0x4fc3158b7906ce 0x2cd45b188b51982 0x140c2ab43679982))) (q (q (w 0xd9c5aa4b35899a 0x2cd60f68b3486cf 0x25746298c2511b1 0x140c0e187450e96) (w 0x17fc46f81ed099a 0x34be67a88d71982 0x17412e858b0511 0xfb4206842711ba)) (q (w 0x32f44a8849b11b2 0x28a42408d2f01fe 0x257438187950c22 0x1d1c3a589690e7e) (w 0x140c0e187430e8a 0x237c46788d303da 0x33045b188b50bfe 0x235c1b3840716f2))))) (q (q (q (q (w 0x3304266831719ea 0x254265eccf511ae 0x135439f88d90916 0xc5c0e18cbd0e86) (w 0x101c6608b63116a 0xd9e67a88d706ce 0x1d3c5e284e30935 0x120c62485b70c06)) (q (w 0x1ae43608739062e 0x1a8c396896f12ba 0x1e542ae8b350e62 0x7b426685030e66) (w 0x234c39987950c22 0x17fc46f87f5119e 0x22d41b38389070e 0x2362301ccc116c6))) (q (q (w 0x4d409f88dd1632 0x1a9c603816f0b16 0xc5403186110f32 0x13340f685ff11be) (w 0x33045b188b506ce 0x301c3d1857a92a3 0x283446e858b0ac2 0x5c409a83591a56)) (q (w 0x22d43fa88cf02de 0x158626a8cc116c6 0x2e7424d80ff07e1 0x157429d848309c6) (w 0x1b5c4ae8791166a 0x140c26681ed0daa 0x303c69544e38f16 0x23742c58bce8f17)))) (q (q (q (w 0x4d41ac879b141a 0x1e2c542896513fa 0x138c2b0805d00c2 0x133446c840909aa) (w 0x1ae439c86030a06 0x33045bc838b03da 0x1d7c46785ff11be 0xe241c389510d82)) (q (w 0x234c5b188b506ce 0x30922b0c3170fea 0x102c695852d192a 0x4fc1b2825d04ae) (w 0x140c26685610f17 0x237c66086b90c06 0x1b043af88cf0bfe 0xd9c1c4838712a2))) (q (q (w 0x1fd44698b63116a 0xfb43c98a288ac3 0x17421284230902 0x135420684e302de) (w 0x18a41ae88d911ba 0x1ce42b086170c56 0x140c4a886b90d82 0x237c3fa88d3099a)) (q (w 0x7b41c483870bfe 0x2de445a83670716 0x23421aeccc116c6 0xd746424367866e) (w 0x944468435d96f2 0x15a2271cbd9047a 0x32441b245618442 0x236a301c13f1556)))))))) (q (q (q (q (q (q (q (w 0x25745a4884b09c6 0x180c44e848b0e5a 0x136c46b84d511b2 0x18a412e8ccb098a) (w 0x237c5b188b51982 0x236409f83650bfe 0x18a412e8ccb09aa 0x138e6608b63116a)) (q (w 0x236427186bf11b9 0xd2c68486568c07 0x55e0e781568f27 0x1552425c27b02d9) (w 0x178467982170a0e 0x12d462081eb0922 0x1bc43ca87d902de 0x132c399872f14d6))) (q (q (w 0x95c4b148d18c76 0x18c4c1495184b2 0x234c39988d10de2 0x17fc46f87f5119e) (w 0x18d4262813f0c56 0xe741cd84b115de 0x180c60d88e1183a 0x33041ae88cd09c6)) (q (w 0x1e2a468cb63116a 0x233c26d88d70a06 0x131431585ff11be 0x1d4c5ed88d10c6a) (w 0xe6c3fa88d30d36 0x306c4708c1d073a 0x33041ae88cd0c06 0x1dfa3c5cb63116a)))) (q (q (q (w 0x136c0f588d70a06 0x18d460d8aef0f16 0xd7446685ff11be 0x22d466086030962) (w 0x141c3a7435d96c6 0x6dc551460389f2 0x4fc353873502de 0x23742c9835c8f17)) (q (w 0x2d640b7435d89c6 0x1f52271c1d90a6e 0x234618d87d58b7a 0x4fc08089931209) (w 0x33941aa49658992 0x260e1ae886701de 0x33042ff8c1711bd 0x260c61989830916))) (q (q (w 0x4fc2648965113a 0x33dc6608b63116a 0x140c5038c1692cb 0x2d524c1c96f12ba) (w 0x140c4c7496592ca 0x264e5bc8c1a931f 0x26224fecb6b1981 0xd8c06183870712)) (q (w 0x157407f81630c26 0x133428189830cae 0x1e540f68cf511ae 0x1d143a5896912de) (w 0x237c46989fd0e86 0x33045b188b50bfe 0xd924fec96506ba 0x195c3098d2115fe))))) (q (q (q (q (w 0x22d42ff88df0a06 0x1741ae886716c6 0x281e660896502c6 0x195c32d863f0fa9) (w 0x18f42dd86548fab 0x13e42838cfa9453 0x32723eac3890faa 0xd8c46c861309a2)) (q (w 0x281c46b87d51546 0x22d43fa88cf11a6 0x237c06082ff16c6 0x25940b180ef0bfe) (w 0x134425448d99982 0xf1c1c38988940f 0x23643e8896118ce 0xd745b188b511a6))) (q (q (w 0x33040f689fd0182 0xf1a46cc965004e 0x25a44b787430faa 0x260c67b4aef8e5a) (w 0x33040f683c70e8a 0xa5a57fc5ff11be 0xc44441823f0b3e 0x1f44394834b113a)) (q (w 0x219c46c8aff0faa 0x7b457782ff00ba 0x27f44b280c11982 0x237c5b188b506ba) (w 0x234c46787f50bfe 0x1fd44c988cc8feb 0x308469147f591c2 0x33046668cf511ae)))) (q (q (q (w 0x1f1439f835d10ce 0x1f3c3ca87cb0d4a 0x237c3fa863b0caa 0x2bdc14a48cf8bfe) (w 0x259402e835d10ce 0x2d8c45a87f50c4a 0x22d441887f491a7 0x339443348d796c6)) (q (w 0xd2444e48d986ba 0x954149822111b2 0x29343a2895511ae 0x219c4b488d305fe) (w 0xe2c4b2805d06ba 0x234e3fa8b63116a 0xe2c46987430e79 0x1fd46608b63116a))) (q (q (w 0x236c1918a208feb 0x1fd446685bf1106 0x219c2ff88df119e 0x167c4b2805d06ba) (w 0x18321aec35d10ce 0x1a9c0b645ff8bc2 0x30c05f855a8feb 0x298461a8b1290cf)) (q (w 0x233e07a834a9107 0x1a6a469c3870d35 0x15742ab80c9038a 0x5340bd48d785b6) (w 0x259627f8d1a91b3 0x264e0a884d3097d 0x2ec0a6c14d06d5 0xc8619483210752)))))) (q (q (q (q (q (w 0x1d9424a86431315 0x27f65528652892b 0x2192425c84b06c9 0x20f2510c8810452) (w 0x13ca526c9531546 0x1612577c61b17c2 0x19ba57fc597081a 0x165431a4b498c36)) (q (w 0x214e4298a4096ab 0x2ae2520c26919d5 0x3e441b4b598c76 0x33c1494b79820e) (w 0xcf41f54293851e 0x2f3e2888c24978b 0x25644bb87cb1629 0x131c43a4bd98e4e))) (q (q (w 0x7240ac4bdb90e6 0x61c32483728393 0x1b8e35e86e3137e 0xdc410682d712c5) (w 0x16b216bc1ef0782 0xa5a1e0c2170c02 0x1dc14b45ad80ea 0x131c41c46018b3e)) (q (w 0x132c4954be1906e 0x126a5f0cbe1099a 0x7844d94c078a06 0x1a2c3184c0f8a16) (w 0x30d666d8838983b 0x303a624ccab0aad 0xfa2607c63b0a6a 0x321625484a70232)))) (q (q (q (w 0x324647586891261 0xd3a64accdb1155 0xc444494cab97b2 0xc444474cbd91de) (w 0x1a0c44c4cc191d6 0x13d43304ccb912e 0x33961228354999b 0xce419b87ad184e)) (q (w 0x1e0408a885899d7 0x14443bb849c99eb 0x1114293477781f6 0x34260938ce499ef) (w 0x310268dcc7d11e5 0x1f6432985550bfa 0x14d431d87cb0f22 0x2c72690c4c70a06))) (q (q (w 0x348e1aa8235048a 0x31260f385051891 0xfc2697c4630911 0x19c2698c49b0212) (w 0x17be310838d0bde 0x32ae08085031955 0x1082074c0e90391 0x290a0e4c48100ba)) (q (w 0x336c3d04d338b7e 0x32ae2668caa9a6b 0x34de03783fb0841 0x196a69cc241052d) (w 0x2b623e3c55d0f8e 0x1f1a56cc95d12de 0x5623e3c50b03ce 0x1641b54159867e))))) (q (q (q (q (w 0x10ec67b4d3b80ae 0x34f62d7865e99ef 0x19fc33d82fb0bee 0x21640938cf49a7f) (w 0x54e0a984c299eb 0x130a6a0c0450ad1 0x171432f436986d2 0x16462c885829a87)) (q (w 0x315252ac59d14a9 0x12f262ac5350a66 0x16b220ac4c3082a 0x14d461745ad8652) (w 0xcdc684876c985f 0x263c4a34d458672 0x351e266859f1402 0x262419f80230ed9))) (q (q (w 0x2ef416d80c1067a 0x40413b8c6116fe 0x24144ac8747124e 0x351c47a81ed155e) (w 0x1334080833b16c6 0x32e466d893a96c7 0x263a5b1cb631196 0x18141e04bbd899a)) (q (w 0x7c00e876c8783 0x16fc66e4d479252 0x1c40ae817a99bb 0x25e432d4d498156) (w 0x353655b83609a97 0xd2c1a481031805 0x4fc2658c828207 0xa5c17682749a9f)))) (q (q (q (w 0xd22035c06b14ae 0x3232176c2870e0a 0xc5c14347058a22 0x546a34c8d8b16) (w 0x7bc34d4d479252 0x35461e283cd0702 0x6ac049818d0ed9 0x16c2074d538362)) (q (w 0x1b1602d86c4881f 0x2c421b3c33506cd 0x22345954b1191aa 0x2f5608e8bd49657) (w 0x34da605c12b1815 0x13345554d378b3a 0x220e2c788829557 0x423fec7e50ff9))) (q (q (w 0x131c6784d5584ee 0x315623a8c5499e3 0x2cc23dec9f10f79 0x188c5a14b3188ea) (w 0x26b631089ac9687 0x3132513c109144d 0x1444a84c4d8c4a 0x342e23a8d0a92a3)) (q (w 0x33ca10bc471042d 0x185c5774cf388ee 0x2c3630d8b0c95df 0x330a610c4c71841) (w 0x2f1c46b4cc38a6a 0x2fbe3128bee91af 0xf022efcbcb0bbd 0x2f045dc43c188e2))))))) (q (q (q (q (q (q (w 0x33ee18d8cfa9773 0xcae19580ad0661 0xcc62ea843b0bb5 0x1a6c3a985e50815) (w 0x13c2ab8555018e 0xb9c33b81c108ee 0x12cc3e787950db2 0x1cfc24586230a6a)) (q (w 0x1f144d28c41098e 0x1756281863b0cae 0x2c321f1c3e318a9 0x188c66145db891a) (w 0x1c1607d8704961b 0x2af262ac18f09e5 0x1414083848b098e 0x355e0c781ae9987))) (q (q (w 0x31625dac2551769 0x34240104c598c4a 0x1a526acc339066e 0x196a6adc22d044a) (w 0x329432b4d5d8a0e 0x240c408893f10ee 0x23126afc83b1236 0x358e4a08d618716)) (q (w 0x359635e86d10291 0x1eb26b3c2a90599 0x25bc4fe4d698686 0x18c0b749fd92ba) (w 0xb9c3374d6b83d6 0xcdc5fb4d6d8ce6 0x35c620184ac9adf 0x309a61dc5031875)))) (q (q (q (w 0x2312613c355066e 0xce46138d6f04a2 0x198c2e58b669ae7 0xc145984d758e9a) (w 0x3cc5934d778632 0x35ee080849c9af3 0x20c26bec9550695 0x184c32a4831872a)) (q (w 0x197c23486609aff 0x24f26c1c6831b03 0x22ba6c2c8770b16 0x173c00f4d87819a) (w 0x17442e4801e9b13 0x36262e38d889b17 0xb4a6c6c31710c5 0x103a6c7c23b1b12))) (q (q (w 0x3646213841f0b26 0x1a42236c51f08d9 0x19ca6c9cbf501ee 0x18541b04ad195a2) (w 0x365e3458a7e9b2b 0x5aa6ccc6231155 0x1ca41a647218e42 0x40428186530fa2)) (q (w 0x3676281892c9b37 0x20ea6cfca9b0351 0x5aa6d0c92d0202 0x140c4dc4da38382) (w 0x369e2cd8c1c9b4b 0x19ea6d4c6831975 0x11fc23e89290d06 0x36b650289149b57))))) (q (q (q (q (w 0xd923fac13f0fe9 0x130448c4daf8272 0x36ce0ef8aa89b63 0x1d3c180830f0d71) (w 0x36de1be86809b6b 0x36e623d847f0afd 0x10744f883f900f1 0x11ec057847909b6)) (q (w 0x36f650189149b77 0x1d743df8233059d 0x8ce40380b7015e 0x2daa6dfc1ef0d81) (w 0x24c3df4dc18612 0x79c16782d510a6 0x10d41e283c705fe 0x10f405b80af087e))) (q (q (w 0xdfc5eb47bf900e 0x370e1148350900f 0x36de23e847f1b6d 0xee20e803b00f1) (w 0x371649085931b71 0x164c3184dc79912 0x36e62c68db89b93 0x24726e5cc630c1d)) (q (w 0x373e5008dcd8b32 0x374622c80f11ab5 0x1e26e9ca7f1069 0x27c620e89f107f6) (w 0x136c48c8cb91229 0xd526eac8bf09aa 0x37343184dd7823a 0x376e55381c29bb3)))) (q (q (q (w 0x9bc2c38c151241 0x11fc19a833711aa 0x24a413b847b0172 0x9be1ab8dd90d0e) (w 0x9bc6eec333117d 0x377e4b4895284df 0x24a46db8a9b0789 0x24746dc89211912)) (q (w 0x23a418b8333117e 0xcd41ae426f84de 0x49426e8c689537 0x190c32282169bc3) (w 0x2924620838d071e 0x198c2938c5d1232 0x1794305860f0b6a 0x200c23d847d0b16))) (q (q (w 0x2694341892911ee 0xf343a486ef0e86 0x10fc42981e7062e 0x1a244748435087a) (w 0xd226f1cdc51bb2 0x379613788a712b2 0x214c6f2874714e9 0xc5c21a843d087e)) (q (w 0x379e6ad87649bcb 0x25bc6be896501ea 0x26e43a285b70b7a 0x379428581e7079a) (w 0x23dc401846f062e 0x10fc4298de3124a 0x9bc4538435087a 0x317457e891481eb)))))) (q (q (q (q (q (w 0x24842f28c411232 0x11ec23e891d1b72 0x2be43e289a50c76 0x10f421f88530a16) (w 0x23a43438929086a 0x378c4928dd901ea 0x2c0a07ac26f114e 0x10f623d847d09b2)) (q (w 0x5f2581cdcd0c69 0x378e08d8dcd80da 0x2352581c4df1605 0x2c5c49288e91826) (w 0x11f423f86830d0e 0x1a244744c139bb2 0x34842ab892503da 0x122c6bd86a50f22))) (q (q (w 0x24a429a84db122a 0x9bc4538dd91826 0x304e2628b03106a 0x2474609859913e1) (w 0x9dc23d80af08f2 0xcec00849f19606 0x140c4928689040a 0x9dc05b80af122a)) (q (w 0x2c0c4f884f51bb2 0x376413b862d1b76 0xec50740119606 0x11ec05784790b32) (w 0x2be30d8ba48077 0x9dc008803b1239 0xd22008c9191606 0x2ef4492403b9ab6)))) (q (q (q (w 0x2d3448e42058d06 0x367a008c01108f3 0x37641df868b1b6e 0x27c63278011117e) (w 0x130426c8dd51069 0xd9462081351232 0x11ec23e8969134a 0x974314826f114e)) (q (w 0x179431d8011117e 0x27c447486871252 0x1744ed4a0f9bb2 0x7ec1ea82ff0512) (w 0x4fc6d840f581ea 0x4d407a88351baa 0x4445f847b08fa 0xdf4474826f114e))) (q (q (w 0x183c2de8d7681eb 0x2e942998217146e 0x3134397855f0fb2 0xe6c1ce80f506ca) (w 0x18a42c588f71006 0x24a42f2863b04ba 0x376400888bf0d0e 0x1ea438089f111d2)) (q (w 0x31e44a940f5941e 0x24a431d80f504df 0x37644f888e90d0e 0x3d66e28011117e) (w 0x1a0c4748dc71251 0x22fc07a89250d12 0xd2a008cdd90022 0x276e6ad80f581ee))))) (q (q (q (w 0x196a4f8c5bf0ca9 0xdd2507c5bd0a26 0x24c0d74c138546 0x31e62de865a989b) (w 0x35726d8cdb70789 0x18fc3b28dbb8b7a 0x36c105869508b2 0x200c237836306c2)) (q (w 0x36dc0188cf911ee 0x371c3148dc49b8f 0x25544b783490696 0x22fc3a1874512d2) (w 0x1efe12087be9b8f 0x36e41a085d30eba 0x10d421f801110e2 0x21c43df82328ebb))) (q (w 0x87c13a42338022 0x1d7411985d319d2 0x21c405c843f1b6e 0x11f458b84350022) (w 0x23388fe 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(6,2150098839976533167854894152990724),(8,1695785),(10,1053962173398220933),(14,1053962173398220947),(15,1053962173398220963),(16,1134996176338190460),(26,26599504347338681117515781),(29,119997251088368065889583110),(50,1188963496839159812),(51,1188972292932182020),(53,4706088549682977362261074276196485),(60,756688309946753156),(61,4686022467965317144617),(67,9866139701226494640779349021149481066978768789510),(78,1135006621698654332),(83,14942214005766452543494),(87,1720444883556876371),(101,128451320029296518781566984),(102,1720444884832018494),(105,1076457628526428294),(113,1720444884563222575),(116,117658147291287),(117,117659959279767),(122,169330495365139),(129,973113960601628153569010139142),(130,2251510887994791519974630409420804),(162,10256632915856673923093),(163,10256777031044749778962),(164,10256777044239291965458),(166,855784545655709849),(169,999917328065290387),(170,9371927892924904816823),(171,1004402782663532690),(172,963870936175673495),(173,963870386017198226),(174,963870386419851410),(212,175926223028265),(218,11807330404531679223839),(220,14093884496544901898271),(221,11585104751532957753367),(225,1441187619047604249),(228,1044943978355105801),(242,12986922207441122992145),(244,1441187618107891729),(248,1582186419313723367543556622385158),(256,105563922071704),(258,9482774985596847169561),(259,11437553339481809412137),(267,32039854998548797636984838),(268,70126220825223338998948005),(270,128654404575399),(281,6491002498758534509641371678294081),(303,17181745367),(306,10847144907794660253730),(311,4686022490505775341609),(312,1035923583082487970),(313,1035927981128999074),(314,1035927981531652258),(329,1044928033423917201),(332,102767181133343787298562073),(363,28683330084255146066559690650096770142711448649732),(372,128452426897000134244384806),(374,3837161484502868213796),(375,11400479697453019504660),(385,1441221704109383721),(400,510089633608678640147733094534),(405,105564995944616),(406,16980345025),(408,138554371768492),(430,1523770),(435,12147785786),(436,999917328065290407),(443,8377412629529402403079694978408474),(463,2555776747748960717202868393869318),(465,7600927858112328761478),(466,2150158270771006118235230364327970),(468,7600927858112060326022),(478,15973802150),(480,562166742868225056456674742646906604994566),(495,89070240825411),(497,572015433168289863),(499,227057339383875),(500,887298196832829572),(501,109412279795844),(504,178125984538628),(514,1026937276964839556),(516,21878194247),(517,21878325319),(519,15436792007),(522,128108004565142),(537,14942340130748496445506),(539,923326993851793540),(542,118211393020057),(544,986377388634980484),(545,1058434982672908420),(547,128657491853447),(553,12544182333624451440660),(556,119697676230361338299924546),(559,70126110225840184721735812),(566,71334482607099957166186636),(572,1761487),(580,14027423888),(586,37729471701672010791527530236212515440917859549202),(625,292180448849484047757051346952),(629,1892568),(632,1144053408338001964),(647,93998336303003415255498774),(660,138553297895580),(662,103367511405016791560798230),(669,12913288357382577635358),(673,122610177982622),(674,139652943790238),(675,139652943757470),(679,116555078352980),(688,127558718357541),(698,7748766872050815134043690043490366),(712,1040457421292904614),(726,1044941227764777105),(728,131403183644834),(746,69827377684565),(749,777511577077821967731574161436),(751,7464194160628172102771762962612230),(753,13577290085840837795881),(759,14093884496543895527471),(762,139654017663206),(763,131407344877742),(764,139654017663150),(767,13577375654783715246128),(768,96768365985945),(769,14499703850169486917698),(771,1582216129874555527191914881269764),(776,1585335794015608849),(783,1720444883556638779),(791,17181769943),(796,17181638825),(806,120897231099483473150951482),(826,1720444884026638398),(827,103367511432038939215175702),(834,140204713017537),(838,163421384845592134983488684036),(839,14352044320389790793794),(840,14499438098204019703812),(841,1825580282690812405835944039596036),(842,14647012050793696116740),(843,14794586003383372529668),(844,14794766178158820032578),(845,14610172612439680614406),(846,15089733908562725355524),(847,1139529467276009625),(848,4612100396326914007060),(849,3481897),(850,3449173),(851,3547417),(854,3252489),(856,3219725),(858,3350797),(859,14351918195407746891782),(860,14462598659850004201478),(861,129660245848911147956273160),(862,14794640053176776130566),(863,1892567),(864,15089787958356128956422),(865,1878068122742440018),(866,15436816583),(867,3481959),(868,3219733),(869,3252501),(871,3252503),(875,3449113),(876,1720444884831887422),(877,3121433),(878,12986922207441122992153),(879,3219739),(881,28682973272333631131873997489979497151350664462342),(882,3350811),(883,3416349),(884,3514653),(885,3547421),(887,3481969),(888,3514711),(889,3383611),(890,3219749),(891,3252517),(892,3186983),(894,314456417200018848218079264793),(897,3449129),(898,309511609325692414002767011862),(899,3547433),(900,3219755),(902,30830486412029406969200646),(904,947887850003480269401210233474581643500101638),(906,3416365),(908,3481901),(909,3547437),(910,3416379),(912,11400484171913575448596),(913,169883070341212),(916,3547445),(917,292180447668694265357299515400),(919,3449143),(922,3547447),(923,3547451),(924,3219781),(926,175926223028249),(927,3383639),(928,89070240825351),(934,139103993372892),(935,14499618272979467206722),(937,3252551),(938,3252549),(941,3318087),(944,972894630654976133),(945,774708206148550700),(946,14610298737421724516418),(947,89464347790447414392070149),(948,756693807639068712),(949,15053020595190753755202),(950,1144003375592931454),(952,2793753),(953,37783433282890696774795284),(955,37782916756040584928665625),(957,1387155418031357977),(959,28413151353713248679755801),(960,125355198398596),(964,729668911339962396),(965,130869466992083987274604552),(969,114859317030633802570874933),(970,3514721),(971,1035916984536039526),(973,3383655),(975,115759001155155279460483110),(976,963859390498111574),(978,810737003167514676),(979,864780198695960640),(982,819744202422255670),(983,729666712316706840),(985,4612235522459690565714),(986,126456052408487),(987,954852191243370580),(988,12617996332616766644249),(989,4612172439626294001684),(990,8560262136582059917444),(992,65894279507321682803384404),(993,120409073696900),(995,4612172455571024781341),(996,869299193298362528),(1001,3137845),(1002,63140865294122556224637279633997430790),(1009,6494033130150792765585),(1013,117659959255191),(1018,130869466992083986871910408),(1019,837765198806908986),(1022,415961757322706005379592093700),(1024,15638249574),(1027,1441187618846335005),(1029,15973802199),(1048,1396185707433091110),(1061,51513264203534960211449011569676173332),(1064,26598766346968594762637317),(1065,1053962173263609884),(1075,1585318751786639369),(1078,15503908887),(1089,8523427204578195865762),(1092,500916747792812259683830465628748808175622),(1105,118207701368856),(1117,119311239397460),(1127,169328347684883),(1128,2535571098588731946571302363709446),(1129,980472087565864149586362368006),(1131,980554899980744526055151501318),(1132,7969817686545936883848),(1138,17181761751),(1148,292768064196517908),(1150,382841706615578649),(1152,1908838),(1154,169330495365145),(1156,106179065807071620372715647736749119029252),(1158,15637610520),(1160,51509978354137316664319499288317132804),(1188,175926223028269),(1189,125908847100117),(1190,1053962173263708200),(1191,1396163717603188767),(1192,1582191373794258791636246970105860),(1193,1396172513494884393),(1194,3416373),(1195,208915598770235),(1196,3449141),(1197,2150158270771006118228631549427716),(1198,3416405),(1199,2793793),(1200,3547457),(1201,1582191371073917402547305542893572),(1202,208915598630941),(1203,2629913),(1204,3383607),(1205,2629943),(1206,17181614233),(1207,3416445),(1208,3121473),(1209,4612235504315533869081),(1210,209461327675424),(1211,3514709),(1212,3121461),(1213,15637938240),(1214,119308286607400),(1215,169328347815977),(1216,12987070829527897997341),(1217,1878069769794691092),(1218,8707655931444088512657),(1219,1396172513024983062),(1220,23575750763100529028571140),(1221,1860053724232958034),(1222,1711436586065502237),(1223,562998337637621785),(1224,314462462050495872892844294164),(1225,968391031162069145),(1226,3137857),(1227,3449175),(1228,3137879),(1229,3137847),(1230,1724914395571945504),(1231,1441187617638162457),(1232,12987079835627641561120),(1233,100065961246871),(1234,3383679),(1235,12986931214640713572381),(1236,129757741392036),(1237,314473646569911892749278756912),(1238,38387896264763852340985897),(1239,228702781046816),(1240,1445707163338670112),(1241,4612235509265148346400),(1242,15571001497),(1243,770037092184134283608329797654),(1244,4612172457769041264672),(1245,17181761765),(1246,140754468642973),(1247,2150158270771006118235229424582662),(1248,115457101795695840444506167),(1249,314473646569839826358074064928),(1250,314473646569911885051892269136),(1251,140752992379096),(1252,17181253785),(1253,1157524068602740788),(1254,17181745368),(1255,954858789118541908),(1256,139103791751321),(1257,51510160895823749418672850371321397252),(1258,2629941),(1259,1876184),(1260,140754468774061),(1261,983017481616946023962197139462),(1262,2531629),(1263,1900633),(1264,222855200083420924066255790098),(1265,1876121),(1266,12544177830023884120084),(1267,1900697),(1268,169328347684889),(1269,1769641),(1270,1384601),(1271,7600927850414539522182),(1272,208915598884909),(1273,1582191373794443236556237485244420),(1274,20670750773),(1275,869295345141883030),(1276,292768064196681769),(1277,70125667260751747770007684),(1278,126035128867282862048190484),(1279,127558718496932),(1280,16980443329),(1281,1900757),(1282,1745065),(1283,120960709206164),(1284,37782326356633139330547744),(1285,208915598639163),(1286,127008090284182),(1287,208915598516253),(1288,176475173322772),(1289,2398315446753187594260),(1290,1139537714687090852),(1291,16980312257),(1292,77378853383189980524052614),(1293,169878908960800),(1294,547235692952623476727102996614),(1295,187470289600532),(1296,6715389554328785559589),(1297,959353042561581192),(1298,140204712984792),(1299,3247009808024741158917),(1300,208915598762029),(1301,14496759832),(1302,1585317101982449691),(1303,6085460710890110692861538700902412),(1304,14429650968),(1305,9408767324131020636294),(1306,17114833116),(1307,13577375654783514107984),(1308,129757943210197),(1309,1396185707433091094),(1310,1414200106143932458),(1311,122060287959063),(1312,130857387352233),(1313,208915733127276),(1314,1657384043480096785),(1315,1744450644276205706123557501714436),(1316,1720444883556819006),(1317,3121463),(1318,93700237207002643710795817),(1319,20670881845),(1320,1044961021926908037),(1321,127008962683044),(1322,125905424138373),(1323,1031417234541576325),(1324,4612235516959917473817),(1325,170432221601799),(1326,4612172442925231693872),(1327,562985691509088301),(1328,127008962699430),(1329,9335110950025413558412),(1330,127004733988935),(1331,1265547233580154912),(1332,127558718095493),(1333,3514649),(1334,11437512782895236112425),(1335,8707786537483153735837),(1336,102761941677051505598177305),(1337,169335864074260),(1338,175926222913565),(1339,15839568036),(1340,17181630617),(1341,17181745321),(1342,175926222856224),(1343,2097305),(1344,2097367),(1345,15571017881),(1346,10330559522981481201684),(1347,10921224649951651635236),(1348,99516003303448),(1349,972895730301067417),(1350,1445706063827042336),(1351,1950147153700044848),(1352,17047560318),(1353,17047421054),(1354,17047412862),(1355,8707786535833684967581),(1356,17181761752),(1357,1482810),(1358,15369732309),(1359,7600927850414807957638),(1360,125907236102308),(1361,1396163717401862169),(1362,12544339963460102823956),(1363,1445703313302937625),(1364,26296534919090384597680153),(1365,12544348967910376906777),(1366,108864805871769),(1367,3246865665346995650568),(1368,26598766324441800062976008),(1369,139654889930944),(1370,382841706011369480),(1371,170978420703264),(1372,208915598884893),(1373,208915598368797),(1374,3394597273064513642516),(1375,1144031965311123575),(1376,1144040761404145783),(1377,114362364010649),(1378,713079154663467799570886598672),(1379,14351864145614343290884),(1380,14093884498194169839678),(1381,6899875012220888047756),(1382,1062977070777573509),(1383,1071962271276253248),(1384,945851479940961695924276936727),(1385,563017029805056020),(1386,1053962173263904832),(1387,12544339963460102824004),(1388,15385147558010628513860),(1389,7969961814378463568008),(1390,1026913077574344741),(1391,1044953874766020677),(1392,1044956624082018502),(1393,7969961814378463568020),(1394,127558852665510),(1395,12544200349672563974164),(1396,999917878961709203),(1397,31434026881047496407416852),(1398,127008492945623),(1399,115460533326962507700133950),(1400,1139531664889217068),(1401,69218936047538590789738535),(1402,1040453574210543766),(1403,1396207701625126967),(1404,208915733127260),(1405,886403455877005073690317479977),(1406,563017029335293981),(1407,1071983719336976550),(1408,1153061708246114494),(1409,1695897),(1410,995408229403304106),(1411,1153061707172241598),(1412,1053962173263806516),(1413,118761685827679),(1414,4685864843628096200726),(1415,140202632265839),(1416,1053962173263855674),(1417,130857454854359),(1418,114860497212360430954651668),(1419,1148548761762881719),(1420,15503909014),(1421,141304223744064),(1422,815240603197538328),(1423,103670074928335921602764832),(1424,17181114392),(1425,99516003942424),(1426,1441187619047579689),(1427,12544200349672429223955),(1428,1441187619047546912),(1429,1053962173263740972),(1430,127007820791892),(1431,10330573020586223763473),(1432,314468810017930061360973086726),(1433,9371986446866886082728),(1434,12987070829527696941081),(1435,572013781887442992),(1436,1900759),(1437,8117310574342186369157),(1438,4685765761137155244052),(1439,15053020596840490975298),(1440,115759001083088888255889478),(1441,314473646274691918979631038534),(1442,2097381),(1443,1144042963783704774),(1444,14093884494345342271571),(1445,129757876101284),(1446,1876183),(1447,1720444883556614203),(1448,1720444882482872379),(1449,14429978688),(1450,15503917225),(1451,2810137),(1452,208915733127197),(1453,38386604889075007904489492),(1454,1878047779360841753),(1455,1445702215133274137),(1456,1932095923363184672),(1457,9371707167056415072281),(1458,819742003801809045),(1459,1053962173263822902),(1460,131407546204334),(1461,175926222913561),(1462,175926222856217),(1463,1720444882482896955),(1464,9335119980317432512564),(1465,292763116058648596),(1466,139103590645933),(1467,119688341966159519812812806),(1468,954846687443263509),(1469,1445725306757038142),(1470,292763115588886548),(1471,292763116058705940),(1472,118210385723456),(1473,127558851878983),(1474,8377209640306520406768162532155474),(1475,56497625724535842859483891440925409293),(1476,31060032041904160473561125012703293039438213578768),(1477,93392766575038129494204441),(1478,1026915276597567525),(1479,27404360062709763976092039114932252269254893764612),(1480,1585318751786762257),(1481,21542379556),(1482,15638102100),(1483,17181605972),(1484,129757876101325),(1485,1720444884563222559),(1486,1531273906991308820),(1487,7969961822626277163157),(1488,945892580172052998860176760864),(1489,1932066781808173068),(1490,1720444884832018526),(1491,138546787434582),(1492,14429782056),(1493,11274993704),(1494,100616588656680),(1495,38386531012023421849829401),(1496,99517413359749),(1497,99517413433477),(1498,127558851878951),(1499,1720444884832141391),(1500,462798642244627893245213352627501243875332),(1501,1441187618846269481),(1502,68725181423641),(1503,15827702749603867820040),(1504,1531272257522393108),(1505,1585318751787196493),(1506,109413689081988),(1507,193519952715808),(1508,12544182333624384331796),(1509,202317119479856),(1510,1261056276323049479),(1511,102763306745121806009704468),(1512,12986931216290182504480),(1513,11806488200064876781609),(1514,815240603533221912),(1515,175926223028253),(1516,11400650838089365364756),(1517,963886879764848680),(1518,105564659392553),(1519,1441221704109482025),(1520,117661972496473),(1521,1135035763589218428),(1522,10994759392781251469346),(1523,59243748473242993550229637),(1524,8276064954694311554513083642109972),(1525,89464347821974261319671843),(1526,540417582215828345356596821566431277760518),(1527,6288170968735732926638117228044313),(1528,2398315446752449298449),(1529,68912682833143240375648272),(1530,1531274456747122755),(1531,819754648856461366),(1532,193520221225039),(1533,1711436586065502285),(1534,10330573028283207852040),(1535,1441187617638129681),(1536,115457101795695841518247991),(1537,973040820109872077192202076164),(1538,12961311729172319095035640455412973574),(1539,12544348968460132958276),(1540,1711436583582261277),(1541,815240603533221972),(1542,11437512780694736330774),(1543,4686035993059997753369),(1544,8486317514509389709340),(1545,6369414464686187073490762770694170),(1546,572013781484757033),(1547,12544348966810663723028),(1548,128105185067060),(1549,17114661057),(1550,139654890062016),(1551,572004985391734809),(1552,871613163358842760323907887129),(1553,4612068860133802057753),(1554,12544200349122673451028),(1555,6715430084532582662172),(1556,125906229436460),(1557,125906229297196),(1558,628927946231091354923011055641),(1559,4685864854623212724249),(1560,3501383072076922303766703468608220091008647191),(1561,12581075788782494711816),(1562,92918933798936),(1563,8560329690579020873890),(1564,169882935853115),(1565,562996686625349657),(1566,25568911396),(1567,563017030878797860),(1568,1720444884832075863),(1569,2892057),(1570,970568567251581107387169374214),(1571,1153061708111528111),(1572,28413003770751811152224276),(1573,108314177355908),(1574,8117346601489736564869),(1575,93998336402091954315771942),(1576,3991994022093162792976291258330381132134219782),(1577,1062217843633629797080367308820),(1578,999920078253678749),(1579,25942680003083386629978382538154258800297690316804),(1580,1396185707835744278),(1581,25994524856629262324645892),(1582,122060220833990),(1583,176477320945689),(1584,3136239260594820349977),(1585,3023169),(1586,175926223028255),(1587,175926222970911),(1588,8449581680388622942342),(1589,125906229469332),(1590,125908578640020),(1591,14295793812),(1592,8671001134076987064454),(1593,17114833112),(1594,2097365),(1595,120960574849172),(1596,208915598639181),(1597,140204713033918),(1598,17114833128),(1599,31132238211059700178690080),(1600,8707908163813372436644),(1601,10330573013989154013204),(1602,66498890031610684440100996),(1603,2393557092557860895820887300947988),(1604,572013781887410217),(1605,1391679362986426450),(1606,10920936398134553395236),(1607,229253879078937),(1608,1157541660788949056),(1609,2810165),(1610,98967388602420),(1611,292182262422707962826025648148),(1612,292182262275129505536203268116),(1613,17114529985),(1614,14020498390646692749434),(1615,16980304065),(1616,1396185707835744294),(1617,16980123801),(1618,63307059385653185690730807592965316614),(1619,16980287681),(1620,4612172457769041207328),(1621,562996686222557209),(1622,17181761749),(1623,140754468692181),(1624,21542379540),(1625,382841706011557917),(1626,17181745305),(1627,35665710034614559583764502),(1628,391859900516835353),(1629,2097321),(1630,125357211877425),(1631,103370499912668569821437974),(1632,954868685662224433),(1633,47834460495901),(1634,118761551241349),(1635,120960776315013),(1636,14093884494345342271579),(1637,1157519670690938924),(1638,17181941853),(1639,972894627769270405),(1640,2576170576490284032236265043787782),(1641,1441221704109383712),(1642,175926222782481),(1643,7748690119767493852614474787323910),(1644,103367511432038939215175750),(1645,1761449),(1646,229256563753005),(1647,129757943210053),(1648,1071983718196125862),(1649,1860056473280503870),(1650,99517144924293),(1651,14765695124),(1652,1031421083302305958),(1653,819754649325584412),(1654,187472437223449),(1655,4612235505966143651860),(1656,563017029469773844),(1657,314470320990737138909272211462),(1658,1026920231715643420),(1659,129207449059484),(1660,25502392427),(1661,63140865323836744350787136037151031302),(1662,29058572308),(1663,25568911380),(1664,208915598639149),(1665,169328347652115),(1666,419240837358325359305714266051415610802180),(1667,118761551200349),(1668,99517144998021),(1669,262472003526792244405626601478),(1670,689133216292995105),(1671,140202028310681),(1672,175926222856209),(1673,15504023768),(1674,53171269989667405922270528087676813318),(1675,15384998937023700680772),(1676,130870573697653067947089961),(1677,1148545461214216256),(1678,7969952812676565639318),(1679,15369699497),(1680,1891581670873292885),(1681,815244451488366616),(1682,229256563998828),(1683,8117540287062857719961),(1684,38387896264764402700894256),(1685,118780098020886115820675078),(1686,9371914380475614281880),(1687,15906513040),(1688,6896821478195565731504697373007893),(1689,208915733127213),(1690,761197407266439254),(1691,1031438677166071941),(1692,8560081978854747472005),(1693,12752183431),(1694,140754468856043),(1695,1153061709319815390),(1696,1044961018638409861),(1697,140754468823269),(1698,1144013822497103998),(1699,1144042962843959422),(1700,534854781218009700555769921681),(1701,169882935984220),(1702,4353724369459785023520),(1703,10330568524683446263828),(1704,980545228057575189967366504454),(1705,5152276789468475225108085965226110),(1706,66498742336049359281422377),(1707,8117553783565471350924),(1708,1135006623242363004),(1709,119988322805682997972582406),(1710,208915598770253),(1711,41875306672608279644382195107142049845),(1712,1026920779121958975),(1713,1144039661892018239),(1714,1744480360882367976155257424183302),(1715,6899875013320668119180),(1716,842273196749127734),(1717,10330573020586223779857),(1718,14093884496544902397999),(1719,100067705913398),(1720,1031445275242299525),(1721,100067705274396),(1722,9335083946572611239990),(1723,314468810017930061361174618118),(1724,12544200349672429264915),(1725,102762089264516544363667481),(1726,27984830484),(1727,208915598860396),(1728,17181941965),(1729,17114833101),(1730,126459139391593),(1731,115460902086188752681025588),(1732,8744788135113588580515),(1733,9335119974269313196195),(1734,810740296265924657),(1735,69219046881190300020400268),(1736,972895181216448648),(1737,65305221540006800557070358328972984324),(1738,1396170314471628838),(1739,139654889734297),(1740,963869284827586612),(1741,37783433354946639397421081),(1742,125358553669725),(1743,463906499908263977),(1744,1026937273473998869),(1745,84628054283725385901482004),(1746,4612172453920750567456),(1747,1144052859186708649),(1748,17114833065),(1749,16980238462),(1750,13892919380),(1751,11437512780695071825939),(1752,1441292082383167536),(1753,26296534919090384597655577),(1754,17614096554156082120668578286408024070),(1756,15504023759),(1757,25502392397),(1758,15570952276),(1759,123615543040430598565117958),(1760,1441187617906696217),(1761,1387137825308483604),(1762,1695846),(1763,11843958227038179926069),(1764,2097383),(1765,1445715960505434160),(1766,972865490711117957),(1767,16980238529),(1768,4237311749177155930400067658037404654377279494),(1769,17181564952),(1771,99516809453721),(1773,3210026236889792905241),(1774,13893017654),(1775,1860043275114045481),(1776,1031441424804159622),(1777,972865490979594373),(1779,17614096554156082120614530692296097798)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478316,get4 s2478316 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478316 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8ca3aec20b12c5 0xc4444682ff0c9e 0x11f458b8dc71b62 0x9d4674423388fe) (w 0x4443880b91b72 0xc4444682ff123a 0x8cc00d8dc71b62 0x8ce23f847d162e)) (q (w 0x193c0f6868b1ba5 0x165457247bf877e 0x258e008887104d2 0x1f74572c961078d) (w 0x442cd8870962f 0x33a43278c1c99d3 0x229c119891d077e 0x187c3df8b168467))) (q (q (w 0x8cc46a8929070a 0x33a626f8d1e8f7f 0x4443885031b59 0x245410288349b5b) (w 0x246453d8c5d087a 0x11f43148627117e 0x816008887108f6 0x61c1e089df0f8d)) (q (w 0x8343d9837509d2 0x1bd41188009041e 0xc6c18386b90dbe 0x81447b880308de) (w 0x19044b081b50f7e 0xd2c01887c50de6 0x159c2ec82b50b6a 0x1f4439483490442)))) (q (q (q (w 0x8cc46a8dad1416 0x44438859b114e 0x193c21f8435123a 0x4342ed87b2887b) (w 0x1b7c004820f041a 0x1b2c37b86b90462 0x35441c081e703de 0x10f41e283cd16d6)) (q (w 0x1efc102880308de 0x1bcc3208961036a 0xad41a580310f8a 0xd2411085670bb2) (w 0x36b450587d10e52 0x166c453823311aa 0x10d448e801110e2 0x2482102c64f087e))) (q (q (w 0x81648e82051b72 0x812119c963117d 0x4443844358666 0x10f620c82968023) (w 0xcd41dc86811839 0x11fc2cd8435040a 0x4405c80b708fa 0x2de48e83bf0c9e)) (q (w 0x377205cc6871391 0x81619a88d5072a 0x25bc32a85b50acd 0x18ec10280cd0fae) (w 0x91c60d89211252 0x2dc474859b1b72 0x347a102c91d0022 0xc8c2b682970832))))) (q (q (q (q (w 0x16d42df888d0486 0x2dc474891d0b36 0x263c48a43b98022 0x131429a891918ba) (w 0x2e9423d847d1a3e 0xee452187c5134a 0x24a431d8205114e 0x23a448e859b1836)) (q (w 0x347a102c011016e 0x14d448c843589b2 0x26945d28205106a 0x18ec1dc8a430f8a) (w 0x24742cd8c1b1252 0x371400880b711d2 0x8160148988816f 0x33520f2c48703c9))) (q (q (w 0xdfc1e243b983de 0x2dc6d58924887f 0x11f6344865e88df 0x22fc2378ca111d1) (w 0x2dc6e789248bb7 0x1bd63448a7a816f 0x24623dfcdcb0795 0x2664524447988f2)) (q (w 0x1f1e29a838b0f72 0x200e0f68b171491 0x23a423c8b03106a 0x2352438c46f016e) (w 0x1f1c45f83850676 0x23a423c8b03106a 0x36f4438846f016e 0x26da3e3c0110b3e)))) (q (q (q (w 0x11e42ed88718a6a 0x11ec23f8ce104aa 0x258c45f838b0022 0x23a423787c71242) (w 0x16544da4011816e 0x132c09f8010816f 0x24844b188bf08f2 0x2c0c41a40118f8e)) (q (w 0x8cc49040118022 0x4423786210c4a 0x8ce1f685608023 0x214a237c385078d) (w 0x11e629085170a3a 0x217428f851917c5 0x135457a447b9262 0x155c226855a88ff))) (q (q (w 0x15865c983cc889b 0x155c2edc66b0795 0x25643ca87470f8f 0x164c50148358e4e) (w 0x153c290885b10a7 0x1484424454f974e 0x1582446c8c91182 0x20d2453c1ed062e)) (q (w 0x20d6557834b0506 0x26cc32b866b12e9 0x18842a748bf8c26 0x7b427a88bf0c46) (w 0x7b407c88348a9f 0xa0c2ed4835914e 0x1a9c3c881710aae 0x35ec3bc86a512c2)))))) (q (q (q (q (q (w 0x13d441a854f0202 0x153e45381ed0c2e 0x1a944b087910f8d 0x7b430b8d7b0ef2) (w 0xba42d185e28bb7 0x2ddc09b8bb90bda 0x1d443aa868f158e 0x2f1c1f8828504f6)) (q (w 0x2f340b58171165e 0x1bbc3ca8bc114e2 0x1d243a5895d0dae 0x13dc5b587450e8e) (w 0x8b430b85db0a02 0x7b408088a7044a 0x281c49a4137862e 0x24ba142c0ef1b42))) (q (q (w 0x312a174c937140e 0x28845a3840300b6 0x2e9c2e685c5111e 0x19942c68b4b0ad2) (w 0x176e114822104ee 0x2cf42f1c33b06b9 0x176c3e3c8c5050a 0x188c312862102be)) (q (w 0x4dc2a788a703da 0x24f454e892e8bb7 0x4dc2a786210bb6 0xa145a582e88bb7) (w 0x1d144aa834b01de 0x176c52c83cd0b6a 0x8842a78137062e 0x18840af8613114e)))) (q (q (q (w 0x344a09bc1ed0c46 0x2a72142c137098a 0x153e57c82e989ea 0x241c40a892f194a) (w 0x13343108285123e 0x184c6af4285826e 0x1f1a2edc64f04ee 0x57c14285db09ea)) (q (w 0x4dc0f686230c4a 0x176e35f8934850b 0x188c3108a9d127a 0x55620681548f8f) (w 0x20d6446885b10ae 0xa0c62b804f02d1 0xf345ff845108e2 0x1e543a381990ab2))) (q (q (w 0x1c9c4ac8a6b0dd2 0xd2c1c68229045a 0x3e447c866b114e 0x5544a1416983da) (w 0x223441a85211272 0x111428b847a82ab 0x1f1c27a816902aa 0x188c31286210cca)) (q (w 0xa1409b84cd098a 0x5a6275892e82ab 0x4dc26284cd02aa 0x32c44cf41378c42) (w 0x1354689415581f2 0x11ee3448dc8850b 0x23b2335c2211695 0x188c31088f10d7e))))) (q (q (q (q (w 0x188c2ed4137826e 0x1ca453985688bb7 0x305c68987790822 0x40430b840d1272) (w 0x11ee311847b0b1a 0x8841f68b8b0699 0x15fc2d78b4b0aca 0x1634266847b168e)) (q (w 0x199430b81010bb6 0x188c5964137826e 0x2d3449e4137826e 0x4dc2edc93708f7) (w 0x280a09bc6230c42 0x2d3449b46e98b1a 0x4dc31186210dd2 0x188442989368dd3))) (q (q (w 0x24f435f8623026e 0xd2209bc6e90c42 0x2d5449b46e98e46 0x163443b472390ea) (w 0x1afc39147c78b2a 0x1c8e3108623026e 0x21e43118cdb126d 0x18843918835826e)) (q (w 0x22363a68b468e47 0x229e0228041035d 0xc4445fca1b1209 0x4dc311897c91ab) (w 0x2ebc2f148e98e46 0x280c45d88ed03da 0x1c8c47485951402 0x23a639184d50c46)))) (q (q (q (w 0x1344439810119dd 0x185c309887510f6 0x1c8c26281370c46 0x280c495413791d2) (w 0x135409b85950c46 0x33bc49c41378e46 0x131431186170c26 0x1c8c26a81010e46)) (q (w 0x188441a813711d2 0x188c26a88c2826f 0x4de09b86250e46 0x1c8e6c1852310bd) (w 0x100612784010ad9 0x20d609483ff095d 0x24e2200c5cf0801 0x23b2474c8c90c56))) (q (q (w 0x23c247bc8b70c56 0x24ca47cc8b70c52 0x13c44aa8521120a 0x5541e6885f0e8a) (w 0x2ea0aac1ed062e 0x441d140bb8022 0x13c60088a328747 0x7a1d4c0110751)) (q (w 0x4454f401f8022 0x76008801c922b 0x286200ac0110029 0x4419049198022) (w 0x24760088d8e8643 0x362a490c0111b11 0x444f749258022 0x24a63098ab88023))))))) (q (q (q (q (q (q (w 0x22fe4988317117d 0x25544b78dd10695 0x15844b1c5b70e8a 0x202447d8a5916d6) (w 0x22fc5de83171226 0x21ca45fc61303da 0x22fe45f887b177a 0x12ea4bec3430041)) (q (w 0x13d4503415782ae 0x26d627a8558933f 0x26de56e8b8d10c1 0x24da4f7c6271185) (w 0x27ba50cc8c70c56 0x26c41e349ef8c52 0x189c49e49b183da 0x18ac49a4a1b926a))) (q (q (w 0x25bc3c94a33918a 0x267a539c61312aa 0x189c478499f81de 0x27bc50c4a9f91da) (w 0x286628e8ad493df 0x2ae649e86291189 0x223a563c62910c9 0x2622581c93113b2)) (q (w 0xee41e681c105b6 0x2ad45428035078e 0x40430b81ed099a 0x25643a3872714d6) (w 0x18a44974b17920a 0x18a44644b8b9182 0x189c4954b8d9286 0xc445b54ba7925e)))) (q (q (q (w 0x24cc341893097c7 0x329609b8940983b 0x16646528683127d 0x335609b8c1d1406) (w 0x24cc60d88bf11d5 0x338632781371406 0x2dac6afc31710ed 0x193c45f8a730e8a)) (q (w 0x1664652868711de 0x29ce66a8ce10c5a 0x2c6c0f688d502a9 0x55609b887d128e) (w 0x1a0c34388bf11e5 0x33bc539849702aa 0x184c5398101099a 0x189c49d41558c2e))) (q (q (w 0x29ce5028154917f 0x2c5a5b1c13716c5 0x1a0c479892304ee 0x30740aa8b630d0e) (w 0x251209bc13714e6 0xcfc3db48bf917e 0x24b41348a55067a 0x2c5c66d8ba6962f)) (q (w 0x55409b8a73177a 0x18ac66d892a962f 0x5545de8a731182 0x372409bc137162e) (w 0x29ce09b8b4482ab 0x4dc31984d51435 0x21f209bc15514e6 0x18ac46041558b3e))))) (q (q (q (q (w 0x16c25f4a739256 0x2b1c43c4b1780ae 0x8842da8c3e958f 0x184c2c78a531472) (w 0x13d40778ad296c7 0x147c41a4ad38956 0x293e527856a906b 0xff61fe85cf0ad9)) (q (w 0x7400f80150f2d 0x7400f83e8974f 0xfa42b44ca5888e 0x7400a878099ab) (w 0x7c3d04925924a 0x2f12670c015003a 0x146c3304bc5867e 0x9a45e2859099df))) (q (q (w 0x146c2918b669b13 0x188c35f88389b17 0x20f26c7c1371082 0x24da6d5c8410c42) (w 0x22fe45f86210c46 0x137c6c74dad969a 0x2f126d8cdad1a26 0x13aa4c9c993199e)) (q (w 0x363e6c78ccf89be 0x363c49e86211281 0x137c6894d8f9b62 0x210431188389b63) (w 0x264e0a889929b6f 0x2d526dcc1e71679 0x18944144dbd89be 0x188c4614dc59082)))) (q (q (q (w 0x231a55fcabf0c4a 0x2b0656086210c4a 0x1a941a482330935 0x195c3e887cb0e52) (w 0x2d8c41b8be10a06 0x4dc30b8613107e 0x4dc41d42339b62 0x8ce11989e71b63)) (q (w 0x8ca6e3c5430d01 0x2ea119cd8f18fa 0x76c16b407380e6 0x24962e4892485af) (w 0x300a119c5930465 0xd2c1a4803101ee 0xa1614282329807 0x8cc1428a831b61))) (q (q (w 0x189c41e42338b26 0x137c63942859072 0x4dc4f382848c4f 0x2b4a541ca1b0b32) (w 0x252e309894b07ee 0x80a569cb4d1505 0x9c408d8541015a 0xdac19e8bc5097a)) (q (w 0x25643a383c706fa 0x5ec07781d30696 0x18d4545841702f2 0x2b4c6d8815109b2) (w 0x8cc5418b531506 0xcfc1f540ad9b1e 0x20ec134859114aa 0x80e6de8137067a)))))) (q (q (q (q (q (w 0x80c09b89ed0509 0x1832056c0ad19b6 0x14846934203961e 0x13546898db08467) (w 0x18a4315883d1072 0x21d22c8c1371052 0x28ca541c8650c56 0x234a569c9ef16c6)) (q (w 0x230c0ed88d39ab6 0xf34406891711fe 0xc5c1dc81a9098e 0x28cc2b483ed0936) (w 0xd2c1a480f70442 0x1f2c4b087290d4a 0x29cc28186570fa2 0x164c51288e915a6))) (q (q (w 0x27bc47b86170c26 0x185e2c884df1506 0x202a10fc21f1105 0x220e2068c5d0cf2) (w 0xee46338c031889 0x25a44b0872906be 0x140c32b87c50fa2 0x283409a8883125a)) (q (w 0x164c512893f0c26 0x240c408891b09b2 0x164c26c86369107 0x2314441887691d3) (w 0x164410f825511d2 0x220e6c780ad0c2e 0x23a620685930b05 0x23a410f888311dd)))) (q (q (q (w 0x87e6c780ad0c2e 0x1a6c2f3825b0af1 0x22f44638d5b0b16 0x30122bcc7f11172) (w 0xe1c40a8907123e 0x316c2bc46298c52 0x89431487f11172 0xd240ed80f70212)) (q (w 0xee40d483cd0696 0x1f443cd89610e52 0x2e2c28186570f8a 0x1a0c5c683171296) (w 0x12c430a861304be 0x87c47c8ac71572 0x2b42c8861709b2 0x7c3c0421f9b1e))) (q (q (w 0x20e22bcc015003a 0x2ea2c8c8290c56 0x279c2c8461783f2 0x164635f8595026e) (w 0x18a61c383070789 0x16460568591043d 0x27ba441c01d0f5d 0x2b410f859119b6)) (q (w 0x87e08d8be6815b 0x2d3468984df1b6d 0x25022c8c1370d0e 0x1a1c2c889350c46) (w 0x16fc44945918d7e 0x2b23ddc9b70f76 0x18844a145918b22 0xb343dd48e9928e))))) (q (q (q (q (w 0x2f14179803d0086 0xf4c07780bb06d6 0x5e40ff81f707a2 0x18d466d841702f6) (w 0x12fc02d833b06ba 0x36b447484d902a2 0x16446d588bf1582 0x2b409b86870d12)) (q (w 0x37245408284815b 0x2b60568a7f026e 0x4de0ff81f70175 0xa1613483210529) (w 0x220a14ac4030ec1 0x3122179c015003e 0x29546c44321820e 0x3664459426984d2))) (q (q (w 0x6ec6184591815a 0xd244ea8bd28377 0xb5e07b82d68ec3 0x195a3ddc7290691) (w 0x220e31d8503187a 0x25fa3b0c2290ec1 0x122c19048bf8e3e 0x2f5c4ca8b6e8643)) (q (w 0x23e65c98bde91d3 0x252e43a85d510e5 0xd2a4f7c1db0aad 0x8b416b47118e22) (w 0xb5e1a4834b078a 0x1c32519c9a516dd 0x14d466c470d88e6 0x3192541c70d14ab)))) (q (q (q (w 0x1d6c37f4ab9871e 0x7540f1869a8dff 0x78e18a8b7683ab 0x1d6e282810715cd) (w 0x2112563c5351271 0xf141e3830903ce 0x2c3e18483cc95a7 0x7c2039c05500e5)) (q (w 0xabc2d941f1818e 0x22fe4d288be96c7 0x15da4cac99508dd 0x2cc2333c6190cce) (w 0x17ae33885ef0bd6 0x185a5c5c0ef1a19 0x9143d3461783e6 0x41c64c4235846a))) (q (q (w 0x124c06d84b6971b 0x2f9e2998bd08927 0xc0c55c87110691 0x1f744b0872908de) (w 0x15341e3471196de 0x1cdc16b83c69573 0x5d216bc9610e52 0x13b42098545038e)) (q (w 0x12fc25e84a90956 0x5e40368bc48827 0x22420bcc151097e 0x78c1e6473797a6) (w 0x75618181d5078e 0x7540f1c8cf0075 0xb5e1c282d683ab 0x233e1148a111649)))))))) (q (q (q (q (q (q (q (w 0x7564b0872903a9 0x2862508c1c10969 0x26746c34a198a2e 0x5ec0e98b3d1b1a) (w 0x3bc20b8647070a 0xcec0bc8a8b06ba 0x224a0bcc63502a2 0x1664456417b8b32)) (q (w 0x267618b8b36882f 0x2f1619d8b3d86ba 0x24bc49b87110bc5 0x2054483891f115e) (w 0x18d42c98179178a 0x166443b417989be 0x137c0bc86350e23 0x2f164bb87da82f3))) (q (q (w 0x24da601cb93078d 0x25845ef4c31933a 0x2d44622c7dd187b 0xcec1ae83851862) (w 0x105e20b89e69863 0x137c4c985931861 0x198a0bcc17913ce 0x18162da8605136a)) (q (w 0x5e4388c71113cd 0x137c4bd863482f3 0x25b20bcc17912f7 0x131c4d349b58d16) (w 0x5e619981789863 0x2cc69d833b0775 0x2bc25a43bb8162 0x137c4f58178815f)))) (q (q (q (w 0x15dc30c8ba482f3 0x87a2bbc79b134a 0x301210fc3fb049e 0x162431a4c059776) (w 0x2a4e26f8a9298b7 0x55431a417982f2 0x1ae2686c2771933 0x5544f346038c06)) (q (w 0xe1445a4d2784ee 0x9443d648b58716 0x94411e87689b0f 0xd8c0a089509b13) (w 0x158c32f4d8f86c2 0x86610c85828ac7 0x2fee31d8bfb19e5 0x7c62ab81f10aa9))) (q (q (w 0xd7a6c3c23d1b0d 0x19c26ccc04f00a2 0x25d457c4ad795ae 0x36ae0ed8dbe92eb) (w 0x2ca26d6c1070695 0x191c54d4b2983ce 0x12742478d5a9b63 0x15726dbc107069a)) (q (w 0x1b410f40c38186 0x299612a8a64843f 0xd82626c11b1899 0x299433a4dbd85ca) (w 0x1cfc4d2836114aa 0x2996263853512d2 0x36fe11e82510f2d 0x2bd46e5c13506c5))))) (q (q (q (q (w 0x373e51f836295eb 0x108a57ac96915e9 0xf1a22fc45f008e 0x32a6e8c1071962) (w 0x14d4618405f80be 0x93c0498a628197 0xd0c33187ad1b16 0x1f72618c5cd0682)) (q (w 0x374e323867305ae 0x22046e98c3106b9 0x22f445c87f113f2 0xd5419c8d869bab) (w 0x375444d4d87823a 0x25bc57c4dd59b0e 0x23242818ac90fae 0x2ccc4634dd59baa))) (q (q (w 0x155c0f78cd1174a 0x376645e88b90fe2 0x162c2d88581118d 0x22241a0821d0b12) (w 0x198c0c785b506f6 0x13d427b8d750e9a 0x1e643d88bc31bb2 0x288418488bf0f76)) (q (w 0x22e43f88c311102 0xe341c7837d117a 0x87645a8d871136 0x34c64ae8d311af9) (w 0x1f5c52a8ba50815 0x1d7c3ab8d310efa 0x155c0f78dab19a2 0x122c1c6838f1786)))) (q (q (q (w 0x1a4411287ba8ebf 0x3dc08481450d9a 0x1cfc4ae8677093a 0x1d7c3c687990f1e) (w 0xe3c45e88b90fe2 0x2d42a341458916 0xdec1a08c550566 0x35d45ba874d031e)) (q (w 0x874461814509ea 0xdf40af8d871136 0x123c55e40b5916a 0x8b46ad8d93028b) (w 0x2ddc35c8883044a 0x26cc3e581ef0d4a 0x22f445c87f10cae 0x140c31d838d071e))) (q (q (w 0xcd444d421d9192 0x375445a80b5043a 0x74c6e640b582f2 0x231210ec11b0aae) (w 0x231205ac179016a 0x22041ae82b39862 0x22e43f889f91ba6 0x2cf44634547917a)) (q (w 0x183a33bc6bf066a 0x1ec43218645042e 0x1eec2f2858b174a 0x220451088c7117e) (w 0x22e43f88c311666 0xc5c45a838d071e 0x19dc44d8547118a 0x2d455984c71186)))))) (q (q (q (q (q (w 0x1f7205ac4df02f2 0x19cc0be8317151e 0xd7445a80390c8e 0x4741aa83351ade) (w 0x1d7e35f88c68a8f 0xace4fc82b31101 0x187c47c866b118d 0x22043ee88c50b9a)) (q (w 0xd74323876105ae 0x22f445c87f10566 0x183c2dc82168567 0x2ccc463858b0bbe) (w 0x220451087bb0f62 0xe3445c87f11862 0x19b44628317116a 0x226c29c85330566))) (q (q (w 0xace29a88c30cee 0x1ca434d89db1105 0x195c3e889610606 0x2aca16bc63b0a06) (w 0x137c05a81790566 0x2d60bc88c11092 0x179439787d90ce9 0x2bcc44a83610567)) (q (w 0xc0e1c589f91666 0x24c1278a630029 0x19ae5ba851b0a46 0x1e5c159c2b312a5) (w 0xc0c1a0866b1666 0x27e444943038716 0x1afc49e466d8716 0x17240c780148cef)))) (q (q (q (w 0x13d43318c4d0ba2 0xacc33b421d843a 0xc0e1a183030716 0x363c0ba813510e1) (w 0x5d6011811b00da 0x2d2a33bc3410ec5 0x63412981ab0cba 0x5d433b801b021e)) (q (w 0xf2c0e981db03de 0x22544e38a650e86 0x222c44883170566 0xe2c4fc8347110e) (w 0xfac61b87968037 0x19ac1a182b30b32 0x6e1c5801b0682 0x87c1a083430f41))) (q (q (w 0x27e400d84c71122 0x5e426f83030716 0xf2c0f78d8e8037 0x1e644b48961129e) (w 0x1e04011821d0f1a 0xe2c49a83411206 0x266433a4175862e 0x11cc23b891714aa)) (q (w 0x8741a18174843b 0x24d20bac38b0cda 0xc0c00d8175098e 0x81a00dc4df02f2) (w 0x179433a87dd0e6a 0x1afc45741758716 0x2cea129c175043b 0x15a432e8d2f01aa))))) (q (q (q (q (w 0xfec03685651b22 0x1b62c689c70236 0x1b41a183410f49 0x22bc12988ad066a) (w 0x137c00d833502ea 0x2c64457401b816a 0x191c622867281ab 0x2d400d835d0716)) (q (w 0xd0433587968037 0x24f2129cb33112a 0xd0c12986bf1912 0x32241c589f902f2) (w 0x1e84335893484a7 0x94c44883410686 0x94e1c589f90a6a 0xdcc1b880e10019))) (q (q (w 0x1bcc1f38d991476 0x1d0c112822d12d2 0x2f7c47c807b0bc2 0x19c4323838b13f2) (w 0x191c181cd190fba 0xe2c129866d86ba 0x332129c01b016a 0x1b1c12e858b0cce)) (q (w 0x199e39787d90e62 0xcd445582070439 0x81c333821c840f 0x2d41c583351156) (w 0x81e129801b0a6a 0x19de297838b1b9d 0xcdc25d803907d5 0x22b408e835502fa)))) (q (q (q (w 0x25a43a183cb03a6 0x14bc5748b4d0cee 0x24da25dc38b062e 0x14d460a84bb09d6) (w 0x6c129820706ba 0x24b200dc0b509be 0xe2c159892f1666 0x94e1a187b6840f)) (q (w 0x24b403684bb8682 0x5e4159892f040e 0x2d400d838b09be 0x3224576892e840f) (w 0x81c29785351256 0x81e00d80b509be 0xe2c5ef8af50e85 0x14bc4958c15125e))) (q (q (w 0x30f43ee867316de 0x6c103835d0c8e 0x6e05a838b09be 0x191c418899b0ce5) (w 0x199e3338952840f 0x216a00dc01b1b2d 0x13ac42d46778d7e 0x6c05a84df02ea)) (q (w 0x1ec60908bb08d8f 0x215c1c586670ced 0x2d400d86c70a6a 0x2d618b8cb28037) (w 0xc5c2f28b7b0795 0x231a363c1e70cef 0x22d2363c6c709d6 0x2d444d86c7066a))))))) (q (q (q (q (q (q (w 0x17aa363c17909be 0x1e6c4d28c510c32 0x1efc3a184870906 0xc5c29a85390796) (w 0x2d3c3af45eb8bca 0x22d41e48743134a 0x226c18b833506ba 0x14d446181e7016a)) (q (w 0x6c0bc88c10d8e 0x300c13c8d4c8d8f 0x9e61c581e71966 0xd7419a80d51155) (w 0x32c1b18647026a 0x25a44d287950ce6 0xc5c1e587430e96 0x5d413c838b03ce))) (q (q (w 0x1d0c6ef816881ab 0x3561c580d51652 0x11ea0b4c38b0ccd 0x24da13cc6350b26) (w 0x14d431a82790b26 0x6c36380d502d2 0x3dc593401b89be 0x51c0848ae681ab)) (q (w 0x1a6c36780d50ffa 0x51a06ac7e510de 0xd320b4c48b091e 0x51c00080f70462) (w 0x15cc66886c284f3 0x9e42638a551786 0x1a6c36786f702d2 0x9841e381db03de)))) (q (q (q (w 0x252462c8ca104c6 0x1ca439a86f10f2a 0x1f743eb87db12c2 0x21bc0af85e50cea) (w 0x21941c587e510d6 0x11ee00d887302f2 0x15ce2ab8ae50f31 0x2a0a363c8650716)) (q (w 0xf2c6698b1f0636 0x156c2438cf28ebf 0x1d2c4d287950cea 0x21d40a1875f0e86) (w 0x21ac62c81351632 0x1d7e43c838b0fca 0x1d0c3ec8ba10795 0x1ccc4b4872f0f2a))) (q (q (w 0x1b1c28084f70ebe 0x3162363c8650716 0x2f6c55b875f90da 0x5e4432838b0d8e) (w 0x6c23d887910e6 0x19cc3228cf28d8f 0x335c20547bb8cea 0x1efe39f89a514aa)) (q (w 0x1bc452a84070b05 0x1e345e187bb0fb6 0x1d7c12a88750f7e 0x1f94435886f1942) (w 0x1efe43c85930716 0x1e543ec8bc30f75 0x21ac3df87330e5e 0x21da3ddc38b0fca))))) (q (q (q (q (w 0x7bc3dd8bdb1666 0x11ec43c86c703b6 0x6c0bc886510e6 0xc440e983c888f7) (w 0x1f74430817d12c2 0x1da4339824b0072 0xce41ae83370c8e 0x218c08e833506aa)) (q (w 0x21941c584df08f6 0x11ee00d884302f2 0x1b1e6798cd10ce1 0x2adc43a8a3f18b1) (w 0x219429785350716 0x1ca44a482788f77 0x1b3c37b877912c2 0x98c130869b01aa))) (q (q (w 0x1f944378c591942 0x7bc29a85390716 0x21da06ac54b0a9a 0xd741a087690cd6) (w 0x1f644a4861f10c2 0x3544b4872f0e86 0x1eec35f838b10f2 0x2ba4432887302be)) (q (w 0x356297853510ea 0xd54130cd8910ed 0x2ba406a8863023a 0x11ec297853510ea) (w 0x6c421817909be 0x270a06ac4df1566 0x9e628281e71b62 0x19d43ee896117ad)))) (q (q (q (w 0x2f6c35f88790bca 0x11ee439838b04f2 0x218c23d85351755 0xe2c06a81e71ba2) (w 0x5e400d886510e6 0x21a41598b808037 0x199c5c040d5916e 0x21a445b853511da)) (q (w 0x6c0bc80d508f7 0x101c5a0867481ab 0x164c1de85830bba 0x29545c18674877b) (w 0x1ccc39786f10fb2 0x131c1de825506c2 0xacc47885930916 0x23b445b88eb10d2))) (q (q (w 0x6c0bc847b01aa 0x1e9c12888ee81ab 0xef61aa8339066e 0x29243ee873512a5) (w 0xace33382b288f7 0x1a6a2a6c5e50aed 0x15540f884871b6e 0x7c63c6876f0e3e)) (q (w 0x1d4c5d284090f3d 0x121c241869b19a2 0xfec2b645778bca 0x3642cc87a70e5f) (w 0xd341108d5b11de 0x181206cc7f911c6 0x1adc37680d9158a 0x16d418c83410d36)))))) (q (q (q (q (q (w 0x1ea42bb8a370c1e 0x162c2a6871f0f1a 0x238c473825d0bca 0x6c5a940d98ff2) (w 0x16d45ee88888aef 0x13dc477866316ea 0x15343d481f109ea 0x238c473825d0b16)) (q (w 0x7c626385350ff2 0x8645a385c51695 0xd041f546058b1a 0x21341a1806d80da) (w 0x227c3028407171a 0x23b42638179066a 0x7c447888ef11d6 0xe6c1ce84df02be))) (q (q (w 0x233419a889f10d2 0x3540bc88b7072a 0x23ac2bb88ed0a6a 0x6e26f8ab30036) (w 0x25d206acdcb1419 0x2f920f8c1e70a16 0x1d841b886710bde 0x8241a0835d0c8e)) (q (w 0x14bc5748cc50f5a 0x22f40ea87dd0cee 0x78c38587430de6 0x1fc41e3874512aa) (w 0x75645c869f1092 0x22041108a151189 0x231c104c9f91806 0x1a7c42481e703aa)))) (q (q (q (w 0xa541a08d6883ab 0x7560ea88b5118a 0x298a14ac5991471 0xd0c3c48041008e) (w 0xd0450384ab08f2 0x44c09187888aef 0x1a7c42283410aee 0x4d407784128aef)) (q (w 0x25a44aa8c590696 0x79c1e387430e8a 0x15dc33644138716 0x7541c589f90826) (w 0x7560bc84df0036 0x211c0f38d8d0795 0x377c06a88ae8aef 0xe2c2bb874312d2))) (q (q (w 0x1a7c0bc81d51136 0xfa206ac01b09be 0xd5419c8047066e 0x75658b81250956) (w 0x35600d84df01aa 0x79c2f7c69f1091 0x822336c5350cee 0x19b446385ef03ce)) (q (w 0x16d42ff42099186 0x13ec28486630eca 0x2ddc243855909ea 0x22f445c87f103c6) (w 0x1e5418b895503ce 0x1d143a4874b0dde 0x1a7c42481e714fa 0x5e446185350412))))) (q (q (q (q (w 0x82606a801b09be 0x22541108a53136d 0x79c3a18ddf1806 0xe2c4fc884515a6) (w 0xd0c662878889f7 0x2d8c67045ef8682 0x241c52989028bff 0x17742ff8143042e)) (q (w 0x19d42ac86430c8a 0x40c36645ff8ce6 0x14e429a814711fe 0x17fc2e689248207) (w 0x13d428b851d0206 0x36c07782210952 0x255462c834b0692 0x9743cc87dd12d2))) (q (q (w 0x1d0c3a2805104b2 0x79c5eb8d4d1a32 0xe2c0af84fb0bde 0xe2c18141038d3e) (w 0x824081835d0c8e 0x40e06a801b09be 0x1d9434a807d00bd 0x85c2ac850919e6)) (q (w 0xc5c12b81410286 0xd8c32186450bd2 0x1e5436c867506c2 0x1d2c0f38969134a) (w 0x15dc42387430e92 0x229429a838b0d3e 0x22ac44d87ed1142 0x151c424405f866a)))) (q (q (q (w 0x230c44d853511d2 0x14d43a1873680fb 0x9744a9820712d2 0x8266678936840f) (w 0x1f74422896117a5 0x81c1048b6f11d2 0xce412587a0840f 0x22ac092833706aa)) (q (w 0xce412587888413 0x211c092833706aa 0x1a7c103820911d2 0x17c1ae88b500fa) (w 0x6c26f81790206 0x104c431405f81aa 0x1f634f81d51086 0x1d9428484850ab1))) (q (q (w 0x82c01886950ffa 0x191417283490696 0x19d40a081430c86 0x25543ca8c590db2) (w 0x1d143a58969134a 0x79c5eb8d4d0e86 0x21ac437869f1086 0x14d4432838b0fca)) (q (w 0x23a434f884281ab 0x354431833506ba 0x6c26f807d10ea 0x5e402f88650716) (w 0x6a02fc4df1566 0x2b441b1407d936a 0x23c206ac969134a 0x23ba081cb4b0566))))))))) (q (q (q (q (q (q (q (q (w 0x6c0a0c4ab07ee 0x40a103c05f09be 0x88411488850b9a 0x35438f835111de) (w 0x1e9c1a088cd0c8e 0x81c07781130246 0x6c0ea889f116e 0x17c434817909be)) (q (w 0x33141a187a681ab 0xd043d341038682 0x2332104c1130246 0x137c06a83950206) (w 0x6c02f8179116e 0x28e432e84ae81ab 0x23c44e3858d07ee 0x23bc43488b70566))) (q (q (w 0x23b423d88f08207 0x23bc1108a528567 0x2d443ee872906a2 0x48c3d38341119a) (w 0xacc08180ef0226 0x40e4768869116e 0xe544668209040d 0x137c00d80d50206)) (q (w 0x35602f8179116e 0x35444f81250281 0x1f400d805f09be 0xe2c33381748037) (w 0x1f619c8c2680bf 0x6a06ac31d1acd 0xc82081c4df13d6 0x19d2091c535098e)))) (q (q (q (w 0x2b5a0a0c47708ea 0x1af408582e50066 0x51c36686d10d92 0x1af2085c14101b6) (w 0x5a433886d105ca 0x504085849d0c36 0xf2c064855c8217 0x3dc0a240c983de)) (q (w 0x5d629c89ee828b 0x19cc07084e713c1 0x269462c83731736 0x191c1c589690de6) (w 0xd840858362840f 0x82610582648217 0x3132159c5c50acd 0x215a172c18f0a36))) (q (q (w 0x336c476430399b6 0x127407783548643 0x3664064810a8827 0x26943e8896112d2) (w 0x1f2c352838b0f8a 0x2be43e7879502ea 0x2ae456440c98a06 0x1f143e889a512c2)) (q (w 0x1d0c67189368217 0x11ee3238bd711d2 0x1aa242c5c51599 0x26942ba406b8b36) (w 0x1aa27dc5e50f36 0xb643ae40138026 0xf141e38361018a 0x31612e8c8c80d7))))) (q (q (q (q (w 0x2514599806d0c09 0xdfc4708343018a 0x8a447a88cb1292 0x217a036c87d1132) (w 0x1d1c4a0806d1966 0x25fc39289590d46 0x21f447a88990612 0x23843a3843e80db)) (q (w 0x31c41a4834312b2 0x351c2cc85670442 0x2dd42e687230a36 0x250418b8193103e) (w 0x217a062c8cb11ea 0x21f403680c5016a 0x137c686893311ea 0x8ca036c10302f2))) (q (q (w 0x31b205ac4dd07ee 0x217c0f38a1301de 0x13741148941016a 0xa5205ac87d062e) (w 0x2d444c89410b9a 0x40c0368d2711ea 0x444090876c80db 0x3161288354816b)) (q (w 0x250419b876d0242 0x40c03688b30672 0x8ce2e18d1480db 0xc41b180db00d5) (w 0x28a431f823280d7 0x1d1c3e586570cb6 0x140c4bf830912b2 0xb666da8d148467)))) (q (q (q (w 0x140c32d8a290b86 0x33a443e443f98ce 0x243c40e82330a13 0x234468a4233924e) (w 0x234c68c454798ce 0x354c50e85248ab3 0x2b643c7855d03a6 0x151c2248455089e)) (q (w 0x3bc083885f0682 0x186c31e863f157a 0x282c32b865b11c2 0x207c493890f103a) (w 0x251c44c89330a06 0x319c6888558889f 0x1ca41a485090ab3 0x243c40e844f0fa2))) (q (q (w 0x8cc2818145124e 0x1b44a389331282 0x40c47a81791196 0x15b46ad81548467) (w 0x18f431f85b50eca 0x196c1f684550442 0x25bc56c83490cae 0x249c487881d12aa)) (q (w 0x1d141194155828a 0x24cc281894102aa 0x556081806d128e 0xd041a1821f0ed9) (w 0x217c08386a08467 0x25042a384550466 0x18f450588e10cb6 0x195c31f843f1132)))))) (q (q (q (q (q (w 0x207448789270a06 0x3262119c8cb11ea 0xd241a580f70ab2 0x207411987d10e52) (w 0x1b44a38927121e 0x13140bc88cb11ea 0x556081893302aa 0x8842da8a771281)) (q (w 0x25544b783490cb6 0x24cc28181550e8a 0x556081806d128e 0x1904119c33511c1) (w 0x8ca21fc5030cae 0x375c42f8bd706fe 0x297c119444f849a 0x1f444b0844f1132))) (q (q (w 0x554459843f1282 0x232c03689471266 0x40e08188f502f2 0xb620aac4811585) (w 0x26d4081417998ce 0x29c4417406d80da 0x40e1f283e111f6 0x8ce32285330ce5)) (q (w 0x1af216cc73907e1 0x19cc33885390bda 0x14543c286990c86 0x25541a642338466) (w 0x19ac1a187ae887f 0x1744331444f8682 0x2e4c4a445098a46 0x1ebc02085688a2b)))) (q (q (q (w 0xbcc0c78343035e 0x106331874d0b96 0x148c28d82b305e5 0x20ec2cd83410082) (w 0x145411082291046 0x1d146be882501de 0x208a020c8251292 0x48c467883919b6)) (q (w 0x104410812396f2 0x20a2020c06d104a 0x19c410385dd1482 0x1d0c41e89a516a2) (w 0x191c1888949166e 0x2902159c7611046 0x334338883d0bba 0x104159882a8a2b))) (q (q (w 0x10603688250246 0x20ea091ca33040d 0x81e0368041089e 0x20845bc8cb117ad) (w 0x20a2103c06d040e 0x208c4d281230a2a 0x191c1a488f90e3e 0x17345a5883c8247)) (q (w 0x884411883b133a 0x148c28d82f28567 0x20ec2e689a8889f 0x48e09182210566) (w 0x48c159cb791b71 0x10403682071056 0x48e1c285e28083 0x1b4020838b1052))))) (q (q (q (q (w 0x81e29c8cf28083 0xf2c36385391741 0x120c2ae451599a6 0x23f402045478a02) (w 0x15d664780408ab3 0xcec3d680231311 0x5c45e383170682 0x1b543c78b6b0772)) (q (w 0x4041a185750e8a 0x7b45d7835d099a 0xe341c7838b0082 0x19ac22140418ab2) (w 0x123424781868ab3 0x24bc5998da08aeb 0x230443988cf18fe 0x85c04086ba8aef))) (q (q (w 0x190c32289f3092a 0x24bc06682630c32 0x89c34a86970ebe 0x244c47d88090692) (w 0x1d2c3a28955134a 0x4e4551892b1a9a 0x58c0f688510276 0x2f8c3a1896918b2)) (q (w 0x31641a58165106e 0x25a4660833b1182 0x2f8c3a289550e86 0x1b40208837111e) (w 0x29043b088728103 0x9dc37e4163925e 0x17740b188c10aee 0x2cdc5a886711256)))) (q (q (q (w 0x7b4040835d0c8e 0x1d0c4d28cc10326 0x10441b888f17c6 0x178c460408180da) (w 0x2040b1c38b070a 0x8cc2ab40818082 0x1e543a189a5089a 0x162c2f542338e96)) (q (w 0x24bc09f8b2c892b 0x21cc18b8c7f196e 0xcec460883703da 0x15de66d806d0082) (w 0x24ac29a8b910465 0x1d2c3ca857717c2 0x23ec404864f0e7a 0x1b441b81ed1226))) (q (q (w 0x24b2119c1930082 0x24bc47c8221142a 0x11bc3a189a50c3e 0x2904460457783da) (w 0x17742bb88730dfa 0x269430f8671125e 0xd74323846f0e86 0x1b441b81ed0466)) (q (w 0x58c04081930082 0x25544f440818082 0x58e42a8bd70e8a 0x2302119c4950ced) (w 0x20dc0b1838b0676 0x58c159835c82c7 0x104036808110aa 0xd2c03583488083))))))) (q (q (q (q (q (q (w 0x20f44118a411052 0x3340d485dd0a72 0x258439486710ce6 0x1f143e88969134a) (w 0x20fc31d850315f2 0x23f4419882f0fbe 0x20ea035c04100da 0xee416b408194f6)) (q (w 0x1f444b080811046 0x1f7c41f850315f2 0x1a2c0368833105e 0x1b5c5978d048103) (w 0x1d143a3822512aa 0xc5c5b58a1310a2 0x29ec49f416383da 0x2064491816310f6))) (q (q (w 0x1a2c5de84cd1216 0xe3c1c680810202 0x5c2035c04100d6 0x174148408180c2) (w 0x11341f8416384aa 0x240a4853513ca 0x2daa0a4c4cd1772 0x29ec49642919726)) (q (w 0xa4418b82b390e6 0x11be6818d5a85af 0xc5c5b5896314b1 0x202434582d70566) (w 0x24c431d891311f6 0x1ac020806d106e 0x1ae433816e8083 0x23c216bc0e50265)))) (q (q (q (w 0x33426a852f15da 0x309430d88ed0ce6 0x81c339449d893a 0x290447842078ce2) (w 0x15de33880cd0bba 0x2bfa24ec4cd0939 0x2d3c33888f10bba 0x8c1f845eb8c8e)) (q (w 0x1a3a2f6c3430f4e 0x17b433987510c86 0x2bbc2798a710a5e 0x1d342e58ad5031e) (w 0x2f7416044f391de 0x2e1c47785cd110a 0x2cfc33186b50b6a 0x2cbc103861b0c86))) (q (q (w 0x29ac3fc88e311ce 0x13345ce87250e32 0x1274282850109ea 0x1c9c38f89a512ee) (w 0x1b441681010ef6 0x22dc57b85ea8bdb 0x191c5a8857711da 0x198c1a084f28aef)) (q (w 0x238c4738577119a 0x13d42668b9d12d2 0x1274282884d0a02 0x1c9c38f89a512ee) (w 0x1b441681010ef6 0x10447585ed10d2 0x148c28d8ad489e7 0x1e9c45385688bd7))))) (q (q (q (q (w 0x172c56a818f0686 0x2bc22f6c59b0b8a 0x33b424e45ef8452 0x12760808d7d0fae) (w 0xd0433185ed11dd 0x141442684f50442 0x15da2ffc869093a 0x241438f8969134a)) (q (w 0x17bc43485ff119a 0x20b4475849d09ea 0x1276036804109e6 0x20b46128b4d11d9) (w 0x15de2e5866289e7 0x9242f585ed0cc5 0xd0c1a087a7090a 0x309419045ed8b36))) (q (q (w 0x155c29a83208bff 0x25dc27988ee8643 0x20b4080877b0e4e 0x13ce02088eb00da) (w 0xe741cd80d9159d 0x315445b852f05de 0xcec1a085b1069a 0x172c56a818f06f6)) (q (w 0x20b4080866316ea 0x23bc3a6837d00da 0x1b3c030814881b3 0x1a6c557816b0eae) (w 0xe5c1cc81d30d82 0x3644668d55072a 0x4043fc88e7165e 0x13d424e864f099a)))) (q (q (q (w 0x29ac2798505109a 0x1dec393879512ee 0x1b4020882d11d6 0x3662f688ee80c3) (w 0x1743d3836914ad 0x152c4768aaf02a6 0x17945d28c410a5e 0x347c13488f10d8a)) (q (w 0x52619e88cd0c8e 0x23341ca88b711de 0x2694030886901b2 0x1414426877b0e3e) (w 0x20b4266810109e6 0x1274036804111d6 0x17ac1a0855880c3 0x8a42f788ef110a))) (q (q (w 0x36443441538ff6 0x29da06cc34302a6 0x8a447788850b9a 0x1e3c19041538442) (w 0x14140a98d7d10d2 0x40406c884d03c2 0x36641688eb099a 0x26944bb81490bfd)) (q (w 0x404482871f0e4e 0x23341ca88b7099a 0x21a441688eb11de 0x1b402080d902a6) (w 0x23ca030c061093a 0x23ac03084cd131e 0x106020806d105a 0x186128823d1639)))))) (q (q (q (q (q (w 0x1ebc41e858d14d1 0x20a419c833700be 0x209c06cc0610666 0x208a0a4c04100da) (w 0x1b4413814918d6 0x23a461a41498082 0x52441d41539042 0x228c41c414980da)) (q (w 0x79c13c8535092a 0x20cc11e8bd51042 0x8f603687df105e 0x2ccc39f8a551071) (w 0x15a41f684a30ede 0x20f42c68605080e 0x3bc199882900be 0x104413823d04ee))) (q (q (w 0x524036883b00da 0xc8619b8bd4847b 0x208413c85351869 0x52411e88230642) (w 0x526020806d104e 0x1b40a48a3117c1 0x8f61c58a888293 0x10441380d91075)) (q (w 0xc8469140d980da 0x9e406c882284f3 0x8f40a485051042 0x3660368041104e) (w 0x13542068adf0935 0x22ac4578c190c36 0x121c29a8495040e 0x15742ab84810906)))) (q (q (q (w 0x26944ae879517ce 0x70c3a187450e96 0x133445288a10fda 0x52613b8d8d03da) (w 0xe2c1c285e31135 0x10406c81490643 0x103452a88aa8293 0x22344564369880e)) (q (w 0x8cc4578c1906d2 0x1fb40e187430e7e 0x7b426688a51142 0xc8427a82771b1a) (w 0x36402081498292 0x120628d8c548467 0x12561e5831b0a29 0x2c2424283430f49))) (q (q (w 0x12165b886630a46 0x12762ab85351929 0x1cf2279c1ed099a 0x13ce279879912c2) (w 0x166c1a084810909 0xc4459b821c8903 0x12041ae8b7510fe 0x14d4455852f10c6)) (q (w 0x22bc1b4888c843b 0x1cfc4d286750bca 0x21fc18883cb0e86 0x7b42668b75043a) (w 0x85a10ec8630b3e 0x19d409e86430bd2 0x122c25a86d90ab6 0x269466d88ab0a6a))))) (q (q (q (q (w 0x1fb439e87430e7e 0x13dc0f684cd1142 0x364119886309e6 0x2dd445643698082) (w 0x25841e5831110fe 0x13cc27a83690f32 0x364119886303da 0x32c64a42338082)) (q (w 0x10419082328197 0x2f241f082068467 0x13345e684a3154a 0x1d1c4d2895d0dae) (w 0x15745f387430e8a 0x25745524369899a 0x5d44e1878f0903 0x2fd410341758a72))) (q (q (w 0x191c4e185330a8e 0x8fc19c8762890b 0x91619b8355048a 0x1b5c3ca8bcd0909) (w 0x1d1c3a589a512ba 0x1cf426687430e8a 0x12160f6833506ba 0xfac3d084d50981)) (q (w 0xcdc1818d090672 0xac18b80668983 0x121c54683ca89e7 0x13340f685158636) (w 0x1e5406181708a97 0x30e3a3874b0dae 0x27ca242c54b0909 0x1b0c51d83610426)))) (q (q (q (w 0x81c3ee87d70e6a 0x21bc3f2886510d6 0x2a6c3238307062e 0x126407f84f70a02) (w 0x152e07782450666 0x2a6c32383e7040d 0x1d1c4d286d7179a 0x13342a583cb0e86)) (q (w 0x121427b850103da 0xf7a103c0d90466 0x152e4278115024e 0x38c2acc5e11711) (w 0x1b5c0a08b9b0ce2 0x1d143a389a512ba 0x191c266873d0e86 0x13dc28082071536))) (q (q (w 0x81e06c8233090a 0x1a54372818706ed 0x12641f38b3f0eca 0x140428280ff01e6) (w 0x21d21bbc6f309ee 0x4d4260887908fe 0x14bc1bb816b165e 0x19c430f86730bc2)) (q (w 0x1d1c4d286d716a2 0x133418d83cb0e86 0x27c04c850503da 0x299a04cc6470136) (w 0x26e0f68b2f062a 0x121410380991535 0x2a6a04cc0d90466 0x8cc04c8207870a)))))))) (q (q (q (q (q (q (w 0x23fc58c89068133 0x12160a0891087cf 0x1d2c3ca81ed06d1 0x181c2fe82c086d3) (w 0x3fc1bb85150aba 0x2f343a287150e86 0x151c18887470dae 0x7b41e3874b0f2a)) (q (w 0x33ac4324377899a 0xddc2ac809b0dfa 0x257407185470bc2 0x19c45cd81410e8a) (w 0x1b5c3238743134a 0x1d2c3ca8be70e8e 0xccc0f684cd078e 0xda21bbc33506ba))) (q (q (w 0x1414061cbd70186 0x7b4266837701f6 0x3641198099040e 0x7b426680c28133) (w 0x30e28280fb070a 0x3662968b5702d9 0x22b2119c5230aed 0x25bc32b437784be)) (q (w 0x22c4281863b0f1e 0x14d41bb88aa8983 0x22c441384c1166a 0x3221bbc06d0d16) (w 0x20a457c810b0baa 0xddc0f885030666 0x1b404c883f0082 0x2641bb806d047a)))) (q (q (q (w 0x3fc04040c98082 0x20418a84848103 0x26944b086a70386 0x13343c6879912d2) (w 0x18ec4b9408183da 0x7c62ea8c348217 0xefc24b810b0191 0x135455940c98cca)) (q (w 0x5bc07f80668217 0x81c1bb423d950a 0x125c06480410132 0x3592064c665077e) (w 0x42c41c4315809e 0x42c49c44858baa 0xccc45a88c9185e 0x20fc0208377066a))) (q (q (w 0x125c04c80c900da 0x121204cc665077e 0x193c1df866500da 0x32410389728193) (w 0xda40e140c98c76 0xdde266809b0506 0x35e4141831502dd 0x1a9c3528bff16d6)) (q (w 0x2be43e887cb12c2 0x13340f685030baa 0xe2c1c7838d114a 0x19941df8da68507) (w 0xa0c43188ad0c9e 0x32404c806d104e 0x19941df84970082 0x22ac327810a8507))))) (q (q (q (q (w 0x133414189c30a6a 0x18ec036882703da 0xefc24b80410a06 0x291a064c0c90cca) (w 0xdcc5cd825701c2 0x1bcc4d283611476 0x2f5c474874312d2 0x2f543d788210046)) (q (w 0x191c1aa8339066e 0xccc414882f0fbe 0x8841df866500da 0xcd41ae82070132) (w 0xddc5df873281c3 0x355401184f513a6 0x1b424b82010262 0x32404c83bf0cca))) (q (q (w 0x2045e380ef0136 0x12fa040c1ed099a 0x49c1f587a109aa 0x26445ad81350102) (w 0xcdc0778c270a96 0x26411083550672 0xccc1ae80c3040e 0x54a040c33501c2)) (q (w 0x210a04dc82304f2 0x1f461780e18606 0x30c04c82210666 0xcd41ae80810136) (w 0xefc332806d040e 0x49c69a87688217 0xcdc03e8c2f0216 0x30c19983550672)))) (q (q (q (w 0xcd41ae80810136 0x8841df866500da 0x5c2040c2070132 0x12543ee86a7040a) (w 0x14541b48cd30a8e 0x128a04dc1ed099a 0x1a9c4ae817109e6 0x14cc04d87990f1e)) (q (w 0x1adc35483cb1386 0x7b428a836919a6 0xcec44e409b899a 0x1b40a488268187) (w 0x125c02080c91162 0x42e0408665077e 0x5d43c784810135 0x1fb407d85050196))) (q (q (w 0x13340f688a51142 0x874456409b90c6 0x127427a809b108e 0x218c39e874b0f2a) (w 0x26445883210216 0x209c0f684cd0192 0x1b424b80410102 0x19c2040c3bf0cca)) (q (w 0x25a44d28831176a 0x26e1238d888133 0x195a064c9d71159 0x1c40be40cb89fa) (w 0x526202841e8217 0x5aa0a9c9711319 0xcdc60841758db6 0x816126820186aa)))))) (q (q (q (q (w 0x2632103c2a9065d 0x5d60ef80fb02ea 0x11cc23b84751685 0x20f210ec9170916) (w 0xd2a02fc82900be 0x1f4c48242838932 0x81610288948607 0x5aa190c31d0175)) (q (w 0x35ba197c1df01f6 0x2b41b043698666 0xe36056836286ef 0x264a029c0530e19) (w 0x188c52a438f89b2 0x10161248d408797 0x153220fc62109f5 0xe6c03d44858c42))) (q (q (w 0x4f609e84e280f7 0x1b1a1c2c38508f5 0x131c1e541418282 0x11ee263875a8797) (w 0x4f2009c2490025 0x7bc28a413d8996 0x12660848d92892b 0x127656086bf157d)) (q (w 0x130645786bf0b21 0x20433283330939 0x20405686210982 0x136c515449d8cca) (w 0x4b408c87ae8983 0x127426088368233 0x138e50288228983 0x19946e2856f00bd)))) (q (q (q (w 0x17c429883c80bf 0x20ac66d838480bf 0x2d5413c83351042 0x20dc02f882309b6) (w 0x1b202fc333093a 0x19941df88c10c4a 0x9e624e805f0666 0x9dc00d81d5157d)) (q (w 0x13741998665077e 0x340200dc05f04f2 0x2dc43241d589ea 0x6c03686251582) (w 0xccc33283bf04f2 0x4a43d7401b80be 0x1274454405f822e 0xefc03642798036))) (w 0x9e41c2c0ad0cca 0x2798982 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(6,2150098839976533167854894152990724),(8,869292046204256390),(9,8486533698287962366085),(10,128657491853445),(13,99514325671960),(14,128657491853459),(15,128657491853475),(16,1134996176338190460),(26,26599504347338681117515781),(29,119997251088368065889583110),(32,9371900858127094825013),(41,459406197741830160),(47,7859042644861767557144),(48,1031423831544365080),(50,1188963496839159812),(51,1188972292932182020),(53,871594415932664957789681139729),(54,139650862882934),(57,95668116070537),(60,756688309946753156),(61,572024226576719913),(62,819754648990040092),(64,69826907906113),(67,9866139701226494640779349021149481066978768789510),(76,8377209640306520406781354926628919),(77,1031423831544315944),(78,1135006621698654332),(83,14942214005766452543494),(86,974901),(87,7748727257969557970344197315289110),(90,9371761230047717007486),(91,127007888580761),(92,140200685936793),(93,95668115996806),(97,100617394012212),(98,125906229297285),(100,14496989236),(101,1711436586065551445),(102,1720444884832018494),(105,1076457628526428294),(106,6899870508621260685452),(108,2393542236975084175330592359088136),(112,85767678656540),(113,1720444884563222575),(116,117658147291287),(117,117659959279767),(122,169330495365139),(129,12544740816812287483957),(130,2251510887994791519974630409420804),(133,7969754636150751002769),(140,7859128216003466666008),(145,100613837299775),(155,869290396399902854),(158,4353823459645092732936),(160,519972560543174243121513048712232929722374),(162,414379549934395411),(163,10256777031044749778962),(164,564565947730748943468252430468),(166,855784545655709849),(169,1445724208050642973),(170,107763482173521),(171,65289927250954462520598674),(172,963870936175673495),(173,963870386017198226),(174,963870386419851410),(177,8560081976655387877385),(180,10256772556582583205911),(186,309521885305853113591891435542),(188,53171269989667405922270528087676788742),(189,15637774380),(212,175926223028265),(218,11807330404531679223839),(220,14093884496544901898271),(221,427414925790639929659021419507839366561815),(225,1441187619047604249),(228,1044943978355105801),(234,208922041360429),(241,119997251088368065889673222),(242,1585317652275109905),(244,1441187618107891729),(248,6235684113884566429720),(256,1035927431104217116),(257,111230584243927054073593904),(258,8486533697733709365276),(259,58035339221018021035573392),(260,10847144907794660253733),(267,32039854998548797636984838),(268,8560329690579020873893),(270,7895778487776479715407),(271,1031419432960991365),(281,139103590523037),(282,7084364968756828586048),(286,46528334626510558578775799597560414224),(290,99517144924204),(297,954865936212459604),(303,17181745367),(304,815243902604951592),(306,10847144907794660253730),(308,127008962437289),(311,4686022490505775341609),(312,1035923583082487970),(313,1035927981128999074),(314,1035927981531652258),(316,116556755902488),(321,1387159818225737781),(322,574474000815766656490729963654),(328,292763116058738713),(329,1044928033423917201),(330,15839568085),(332,102767181133343787298562073),(345,140751716122664),(363,7822230218758794944644),(364,216059135696900),(370,76472638606797828695203973),(372,15369674845),(374,3837161484502868213796),(375,11400479697453019504660),(377,1053962173263577112),(385,210562181406745),(394,212949262803023434589264822288),(400,6530926617748053295238),(405,105564995944616),(406,16980345025),(407,84628054382822719511273494),(408,138554371768492),(430,1523770),(435,12147785786),(436,12147785782),(443,1396149973036736550),(450,84121162883125),(454,1396149973036736534),(455,118211795673241),(463,2555776747748960717202868393869318),(465,869299743993495686),(466,2150158270771006118235230364327970),(468,869299743725060230),(476,21475368977),(477,139650863128711),(478,105565264183360),(480,562166742868225056456674742646906604994566),(485,1540300897388240966),(495,89070240825411),(497,572015433168289863),(499,82470217891907),(500,887298196832829572),(501,109412279795844),(504,178125984538628),(510,8560320691627646886052),(512,1044961021390069893),(514,1044961018973954181),(516,21878194247),(517,21878325319),(519,15436792007),(521,102765373127239085037625426),(522,128108004565142),(523,12080848948),(527,15237582619218283118654),(537,14942340130748496445506),(538,125908511170713),(539,923326993851793540),(542,8560266639634079228068),(543,229251731456020),(544,986377388634980484),(545,1058434982672908420),(547,128657491853447),(550,1585318751787130912),(551,9335106465116410019864),(553,12544182333624451440660),(556,119697676230361338299924546),(559,70126110225840184721973384),(566,71334482607099957166186636),(567,983017480915911195768740061190),(572,1139539363417989148),(573,1531271707766464541),(574,16980476097),(575,127008492937366),(576,15385138550811373772820),(578,15237582619218283315238),(580,14027423888),(585,103367511405016790553763859),(586,414379548592291857),(588,7971828801270361396126752725704710),(590,8523522113),(605,116560782983252),(608,83571407069208),(625,117108189233176),(629,1892568),(632,1148522920890466438),(644,139101979648157),(647,93998336303003415255498774),(660,138553297895580),(662,103367511405016791560798230),(669,12913288357382577635358),(673,122610177982622),(674,139652943790238),(675,1585315453050920992),(679,1711493766777397373),(688,292763116058738720),(689,1153060608466002085),(697,3468402265405987995680),(698,10404346509172259651611),(700,128658163056844),(712,139652339499127),(726,1044941227764777105),(746,69827377684565),(749,15435874390),(751,7464194160628172102771762962612230),(753,1499194),(757,9335106465118758871104),(762,139654017663206),(763,131407344877742),(764,139654017663150),(768,96768365985945),(769,2535563671855190598990178214346758),(771,1582216129874555527191914881269764),(776,1585335794015608849),(779,783714856385847430),(783,1720444883556638779),(787,17114833049),(788,175926222970927),(791,17181769943),(796,17181638825),(806,120897231099483473150951482),(826,1720444884026638398),(834,140204713017537),(838,163421384845592134983488684036),(839,14352044320389790793794),(840,14499438098204019703812),(841,1825580282690812405835944039596036),(842,14647012050793696116740),(844,14794766178158820032578),(845,14610172612439680614406),(846,15089733908562725355524),(849,3481897),(850,3449173),(851,3547417),(854,3252489),(856,3219725),(858,3350797),(860,14462598659850004201478),(862,14794640053176776130566),(863,1892567),(864,15089787958356128956422),(865,1878068122742440018),(866,15436816583),(869,3252501),(871,3252503),(875,3449113),(876,1720444884831887422),(878,12986922207441122992153),(879,3219739),(881,28682973272333631131873997489979497151350664462342),(882,3350811),(883,3416349),(884,572025878327238692),(885,3547421),(887,3481969),(888,3514711),(889,3383611),(890,139103590424745),(891,3252517),(892,3186983),(895,2679079),(897,3449129),(898,309511609325692414002767011862),(899,3547433),(900,3219755),(904,11275542568),(906,3416365),(908,3481901),(909,3547437),(910,3416379),(912,11400484171913575448596),(916,3547445),(917,292180447668694265357299515400),(919,1062977070777532549),(922,3547447),(926,175926223028249),(927,3383639),(928,89070240825351),(935,14499618272979467206722),(937,3252551),(938,3252549),(946,14610298737421724516418),(947,89464347790447414392070149),(948,756693807639068712),(949,15053020595190753755202),(950,1144003375592931454),(952,2793753),(953,37783433282890696774795284),(955,37782916756040584928665625),(957,1387155418031357977),(959,28413151353713248679755801),(960,125355198398596),(964,729668911339962396),(965,130869466992083987274604552),(969,114859317030633802570874933),(970,3514721),(971,1035916984536039526),(973,3383655),(976,963859390498111574),(978,810737003167514676),(979,864780198695960640),(982,819744202422255670),(983,729666712316706840),(984,99517413400709),(985,4612235522459690565714),(986,126456052408487),(987,954852191243370580),(988,12617996332616766644249),(990,8560262136582059917444),(992,65894279507321682803384404),(993,120409073696900),(995,15638257704),(996,869299193298362528),(1002,63140865294122556224637279633997430790),(1009,6494033130150792765585),(1013,117659959255191),(1018,130869466992083986871910408),(1019,837765198806908986),(1022,415961757322706005379592093700),(1024,15638249574),(1025,4685936913316963663897),(1027,1441187618846335005),(1029,15973802199),(1048,1396185707433091110),(1050,972894631258988677),(1061,51513264203534960211449011569676173332),(1065,1892565),(1080,93998668479505280939835414),(1117,119311239397460),(1128,2535571098588731946571302363709446),(1130,3136239255646481154073),(1131,980554899980744526055151501318),(1132,7969817686545936883848),(1138,17181761751),(1147,963875885588340800),(1150,382841706615578649),(1152,1908838),(1154,169330495365145),(1156,106179065807071620372715647736749119029252),(1158,15637610520),(1162,869292046472691846),(1164,9445602261084298018950),(1166,8449590665596907053196),(1168,1067479020399337635),(1172,208915598860317),(1188,175926223028269),(1189,7896161319036191219752),(1190,1053962173263708200),(1191,1396163717603188767),(1192,1582191373794258791636246970105860),(1193,1396172513494884393),(1194,3416373),(1195,208915598770235),(1196,3449141),(1197,2150158270771006118228631549427716),(1198,3416405),(1199,2793793),(1200,3547457),(1202,208915598630941),(1203,2629913),(1204,3383607),(1205,2629943),(1206,17181614233),(1207,3416445),(1208,3121473),(1209,4612235504315533869081),(1211,3514709),(1212,3121461),(1213,12886155328),(1214,1135009921307279484),(1215,169328347815977),(1216,12987070829527897997341),(1217,1878069769794691092),(1218,8707655931444088512657),(1219,1396172513024983062),(1220,23575750763100529028571140),(1221,1860053724232958034),(1222,1711436586065502237),(1226,1724948480633823264),(1227,3449175),(1231,118211794935829),(1232,12987079835627641561120),(1233,100065961246871),(1234,3383679),(1235,12986931214640713572381),(1236,129757741392036),(1237,314473646569911892749278756912),(1238,38387896264763852340985897),(1239,228702781046816),(1240,3468384246609432002585),(1244,4612172457769041264672),(1245,17181761765),(1246,140754468642973),(1247,2150158270771006118235229424582662),(1248,115457101795695840444506167),(1249,314473646569839826358074064928),(1250,314473646569911885051892269136),(1251,140752992379096),(1252,17181253785),(1253,1157524068602740788),(1254,17181745368),(1255,954858789118541908),(1256,139103791751321),(1258,2629941),(1259,1876184),(1260,140754468774061),(1262,2531629),(1263,1900633),(1265,1876121),(1266,12544177830023884120084),(1267,1900697),(1268,169328347684889),(1270,1384601),(1272,208915598884909),(1273,1582191373794443236556237485244420),(1274,20670750773),(1275,869295345141883030),(1277,70125667260751747770007684),(1278,126035128867282862048190484),(1279,127558718496932),(1280,16980443329),(1281,1900757),(1282,1745065),(1283,120960709206164),(1284,37782326356633139330547744),(1285,208915598639163),(1287,208915598516253),(1288,846786653651262990050518360095),(1291,16980312257),(1292,9335106465120168443968),(1293,126459139768439),(1295,187470289600532),(1297,959353042561581192),(1298,140204712984792),(1299,3247009808024741158917),(1300,208915598762029),(1302,1585317101982449691),(1303,6085460710890110692861538700902412),(1306,17114833116),(1308,129757943210197),(1309,1396185707433091094),(1310,1414200106143932458),(1313,208915733127276),(1314,1657384043480096785),(1316,1720444883556819006),(1317,3121463),(1318,93700237207002643710795817),(1319,1387238442971725877),(1320,1044961021926908037),(1325,170432221601799),(1326,4612172442925231693872),(1327,562985691509088301),(1328,127008962699430),(1332,127558718095493),(1333,3514649),(1334,11437512782895236112425),(1335,8707786537483153735837),(1336,102761941677051505598177305),(1337,963886880704618580),(1338,175926222913565),(1339,15839568036),(1340,17181630617),(1341,17181745321),(1343,2097305),(1344,2097367),(1347,10921224649951651635236),(1349,972895730301067417),(1352,17047560318),(1353,17046904958),(1354,17047412862),(1355,8707786535833684967581),(1356,17181761752),(1357,1482810),(1358,15369732309),(1359,1035945574925262912),(1360,125907236102308),(1361,1396163717401862169),(1362,12544339963460102823956),(1363,1445703313302937625),(1364,26296534919090384597680153),(1365,12544348967910376906777),(1366,108864805871769),(1368,26598766324441800062976008),(1370,382841706011369480),(1373,208915598368797),(1374,3394597273064513642516),(1375,139652339515511),(1379,1135024762365378655),(1380,14093884498194169839678),(1381,6899875012220888047756),(1386,1053962173263904832),(1388,15385147558010628513860),(1389,7969961814378463568008),(1390,1026913077574344741),(1392,1044956624082018502),(1393,7969961814378463568020),(1397,31434026881047496407416852),(1404,208915733127260),(1405,886403455877005073690317479977),(1406,563017029335293981),(1408,1153061708246114494),(1409,9445764406610513002540),(1410,995408229403304106),(1411,1153061707172241598),(1412,1053962173263806516),(1413,118761685827679),(1414,4685864843628096200726),(1415,1441187617906696224),(1416,1053962173263855674),(1417,130857454854359),(1418,114860497212360430954651668),(1419,14497276039),(1420,15503909014),(1421,141304223744064),(1424,17181114392),(1425,99516003942424),(1426,1441187619047579689),(1429,1053962173263740972),(1431,10330573020586223763473),(1432,314468810017930061360973086726),(1433,9371986446866886082728),(1434,12987070829527696941081),(1436,1900759),(1439,15053020596840490975298),(1441,314473646274691918979631038534),(1442,2097381),(1443,1144042963783704774),(1444,14093884494345342271571),(1445,129757876101284),(1446,1876183),(1447,1720444883556614203),(1449,14429978688),(1450,15503917225),(1452,208915733127197),(1454,1878047779360841753),(1455,1445702215133274137),(1456,1932095923363184672),(1458,819742003801809045),(1459,1053962173263822902),(1460,131407546204334),(1461,175926222913561),(1462,175926222856217),(1465,292763116058648596),(1468,954846687443263509),(1470,292763115588886548),(1471,292763116058705940),(1474,8377209640306520406768162532155474),(1477,689133215486844949),(1479,27404360062709763976092039114932252269254893764612),(1481,21542379556),(1482,15638102100),(1483,17181605972),(1484,129757876101325),(1486,1531273906991308820),(1487,7969961822626277163157),(1489,1932066781808173068),(1490,1720444884832018526),(1491,1053968771273293926),(1492,14429782056),(1494,100616588656680),(1497,99517413433477),(1499,1720444884832141391),(1500,462798642244627893245213352627501243875332),(1501,1441187618846269481),(1502,68725181423641),(1504,1531272257522393108),(1505,1585318751787196493),(1506,3137877),(1507,193519952715808),(1509,202317119479856),(1511,102763306745121806009704468),(1512,12986931216290182504480),(1514,815240603533221912),(1515,175926223028253),(1516,11400650838089365364756),(1518,105564659392553),(1520,117661972496473),(1521,175926222888985),(1524,8276064954694311554513083642109972),(1525,89464347821974261319671843),(1526,540417582215828345356596821566431277760518),(1527,6288170968735732926638117228044313),(1528,2398315446752449298449),(1529,68912682833143240375648272),(1530,1531274456747122755),(1531,819754648856461366),(1532,193520221225039),(1533,63140905975321728558710826870551740422),(1534,10330573028283207852040),(1536,115457101795695841518247991),(1538,3568225410830828503389053222119651370225238022),(1539,12544348968460132958276),(1540,1711436583582261277),(1541,815240603533221972),(1542,11437512780694736330774),(1543,4686035993059997753369),(1545,6369414464686187073490762770694170),(1546,572013781484757033),(1547,12544348966810663723028),(1549,17114661057),(1550,1157541660923494484),(1551,572004985391734809),(1552,871613163358842760323907887129),(1553,4612068860133802057753),(1554,12544200349122673451028),(1556,125906229436460),(1557,125906229297196),(1558,628927946231091354923011055641),(1559,4685864854623212724249),(1561,12581075788782494711816),(1563,8560329690579020873890),(1564,169882935853115),(1565,562996686625349657),(1567,563017030878797860),(1568,1720444884832075863),(1569,2892057),(1571,1153061708111528111),(1572,28413003770751811152224276),(1573,108314177355908),(1574,8117346601489736605829),(1575,93998336402091954315771942),(1576,3991994022093162792976291258330381132134219782),(1577,1062217843633629797080367308820),(1579,25942680003083386629978382538154258800297690316804),(1581,1769577),(1582,122060220833990),(1583,176477320945689),(1584,3136239260594820349977),(1585,3023169),(1586,175926223028255),(1587,175926222970911),(1588,8449581680388622942342),(1589,125906229469332),(1590,125908578640020),(1591,14295793812),(1592,8671001134076987064454),(1593,17114833112),(1594,2097365),(1595,120960574849172),(1596,208915598639181),(1597,140204713033918),(1598,17114833128),(1599,31132238211059700178690080),(1600,8707908163813372436644),(1601,10330573013989154013204),(1602,66498890031610684440100996),(1603,2393557092557860895820887300947988),(1605,1391679362986426450),(1608,1157541660788949056),(1609,2810165),(1610,98967388602420),(1611,292182262422707962826025648148),(1613,17114529985),(1614,14020498390646692749434),(1615,16980304065),(1617,16980123801),(1618,1053962173263945860),(1619,16980287681),(1620,4612172457769041207328),(1621,562996686222557209),(1622,17181761749),(1623,140754468692181),(1625,382841706011557917),(1626,17181745305),(1628,391859900516835353),(1629,2097321),(1630,125357211877425),(1631,103370499912668569821437974),(1632,954868685662224433),(1633,47834460495901),(1635,120960776315013),(1636,14093884494345342271579),(1637,1157519670690938924),(1638,17181941853),(1639,1892505),(1640,2576170576490284032236265043787782),(1642,70126146885113660237201540),(1644,103367511432038939215175750),(1645,1761449),(1646,229256563753005),(1647,129757943210053),(1648,1053962173935091798),(1650,99517144924293),(1651,14765695124),(1655,140754468692125),(1656,563017029469773844),(1658,1026920231715643420),(1659,129207449059484),(1660,25502392427),(1661,63140865323836744350787136037151031302),(1662,29058572308),(1663,25568911380),(1664,208915598639149),(1665,169328347652115),(1666,419240837358325359305714266051415610802180),(1667,118761551200349),(1668,99517144998021),(1669,262472003526792244405626601478),(1671,140202028310681),(1672,175926222856209),(1673,15504023768),(1674,53171269989667405922270528087676813318),(1675,15384998937023700680772),(1677,1148545461214216256),(1678,7969952812676565639318),(1679,15369699497),(1680,1891581670873292885),(1682,229256563998828),(1684,38387896264764402700894256),(1685,118780098020886115820675078),(1686,9371914380475614281880),(1687,15906513040),(1689,208915733127213),(1691,1031438677166071941),(1692,8560081978854747472005),(1693,12752183431),(1694,140754468856043),(1695,1153061709319815390),(1697,140754468823269),(1698,1144013822497103998),(1700,534854781218009700555769921681),(1701,169882935984220),(1703,10330568524683446263828),(1704,980545228057575189967366504454),(1706,66498742336049359281422377),(1707,8117553783565471350924),(1708,1135006623242363004),(1709,119988322805682997972582406),(1710,208915598770253),(1711,125355600388145),(1712,1026920779121958975),(1713,1144039661892018239),(1717,10330573020586223779857),(1718,14093884496544902397999),(1720,1031445275242299525),(1721,100067705274396),(1723,314468810017930061361174618118),(1724,12544200349672429264915),(1725,102762089264516544363667481),(1726,27984830484),(1727,208915598860396),(1728,17181941965),(1729,17114833101),(1730,126459139391593),(1733,9335106465118087782454),(1734,810740296265924657),(1738,1396170314471628838),(1740,170428463505415),(1741,37783433354946639397421081),(1742,125358553669725),(1743,463906499908263977),(1744,1026937273473998869),(1745,84628054283725385901482004),(1746,4612172453920750567456),(1748,17114833065),(1749,15089787968802563301382),(1750,169330495365149),(1751,11437512780695071825939),(1753,26296534919090384597655577),(1757,25502392397),(1758,11437512811483008262191),(1759,8486533697737938059366),(1760,1441187617906696217),(1761,1387137825308483604),(1763,9408911454164315783326),(1764,2097383),(1773,3210026236889792905241),(1776,1031441424804159622),(1777,972865490979594373),(1779,17614096554156082120614530692296097798)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478316 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18942c8838f1135 0x19941df806d0cca 0x6c2608279070a 0x9e64d28d6c8037) (w 0xe1610882dd0749 0xdaa1d2c04707d1 0xcdc605426b84d6 0x4fc58644c186aa)) (q (w 0x331c64244f38716 0x22a42c8808089ef 0x11be237834889f7 0x26228ac0ad0081) (w 0x12343b940998c4a 0x16ec3b544fd89fa 0x153627c854b8b86 0x2c3a2acc8711545))) (q (q (w 0x1664501457793aa 0x16c624e88728b1b 0x1644020866509f5 0x2192020c665077e) (w 0x27fa279c87509e6 0x107406880790072 0x329227dc3f70846 0x16ee66384a707e6)) (q (w 0x23041c583171bb5 0xccc55f80811256 0x6c2d886650082 0x2d3424e892c8b63) (w 0x166427d449d8b62 0x292449e45b189b6 0x70c3a189a5126a 0x21e22e5c01b062e)))) (q (q (q (w 0x48c2e588751006 0x6c0af840f0b62 0x173624e8853093a 0x103c2d88d610b95) (w 0x6c0af85cd09e6 0x127426d84eb093a 0x269430f893c89d7 0xd7418b81c30e86)) (q (w 0x275c00d81230676 0x2d3a279c49d09b6 0x48c19d835d132a 0x1afc279887903da) (w 0x24f2091c4eb0036 0xc5c0e18743083e 0x2d343328d631b0a 0x48c696840d080e))) (q (q (w 0x6c0af849d0cca 0x48e2758ba909d6 0x48c50283330081 0x4fc5f085588083) (w 0x57c460892b0716 0x10455f80810036 0xd041ae40418cca 0x10450281228387)) (q (w 0x4fc26585588083 0x48c66d80408717 0x48e07d8c488083 0x1eba20fc4cb1341) (w 0xd2224ec017001e 0xd42275c695044e 0x13ac279c109045e 0x172e1a087968ab3))))) (q (q (q (q (w 0x28f22e6cc8b0695 0x18ec491429b8536 0x18fc06545e9976e 0x17b62868c788197) (w 0x2fd431e84550d31 0x257432b865b15b2 0x1c122f7c96f0196 0x315a0bac1750c36)) (q (w 0x664060802508ba 0x1de435386eb02e2 0x3ec4c6865b154a 0x17f60ba804f0a22) (w 0x304012845718ad 0x1a940b881990946 0x1f443e586a70dd6 0x13c28880fb0bfa))) (q (q (w 0x2a944c6404f82ea 0xf343a2895d12de 0x13e28880fb009e 0x5d630a821306c9) (w 0x3692109c5c30cb5 0xb404444578b7e 0x84a15fc2bf057a 0x8fc03e42138a1a)) (q (w 0x308c440804f10ca 0x1f444b083cd0622 0x7b426685030cae 0xe041bf8641117a) (w 0x13e19a835d0666 0x7a203ec3331195 0x245a0f4c9bf19f6 0x115a11fc47319b2)))) (q (q (q (w 0x321a22bc1ed0622 0x1b0a2e1c1b70382 0x7a20bacd2b02ea 0x226a0f4c63f0c7a) (w 0x1bc69c45fd977a 0x167c1a083430f4a 0x2f8c17f8d8d10fe 0x195c3e8896116d6)) (q (w 0x2ef4027835d0a06 0x25bc2f681e880df 0x15743cc878f12c2 0x7b42668503042e) (w 0x18f445287ed1142 0xe1c0378bbd0c7e 0x1be02785fd0712 0x33e467d8bf1137d))) (q (q (w 0x22f450580cb0a1a 0x1f2c08087f11172 0xdfc44d890512b2 0x13c03783810706) (w 0x7a60db8da280df 0x170a10bc7cb19f5 0xcec037450d838a 0x1ab411e45c386ba)) (q (w 0xee46bc88d7062a 0x1a9c352879516d6 0x1f443e587cf12c2 0xe041c18c230cae) (w 0x1bc1ab85c30c82 0x13340f687ed114a 0x8f65de804f0a06 0x1be02780c300dd)))))) (q (q (q (q (q (w 0x184434d875507e1 0x1e5424d855d0896 0x3fc3e587cf0d4a 0xe041c18cf10cae) (w 0x7b4281806f0c82 0x122c02788a50fda 0x13e5de823d0992 0x65a037cbbd1165)) (q (w 0x18741e040c38a0a 0x2624015849f0c36 0x5c45e0853b0ab6 0xae35e8787173a) (w 0xac150800300cd 0x1c3c34d86ad02e2 0x2c045844197814e 0x14f43418d830cbe))) (q (q (w 0x13c45886830cfe 0x8f654d88ab06fa 0x8f41bf83331191 0x2d9a150c04f1162) (w 0x14f46c1865f0b5e 0xccc3418c7b0cfe 0x155a1e0c37d06fe 0x1d2c3ca844b999a)) (q (w 0x32546c68b6b093f 0x1a0c33f852f03da 0xdf4150823d0782 0x22ac19988c28543) (w 0x133411e837f0542 0xdfc19a88de847b 0xccc02788c9009e 0x362a150c04f1162)))) (q (q (q (w 0xf06330865f0b5e 0x14bc1e081231091 0x4fc3418c7b0cfe 0x48e264848b06fa) (w 0xcbc29ecb5d0da9 0xd741bf83c11092 0x122c1be867d066a 0xccc34181230992)) (q (w 0x197c2d78b088247 0xf32197c6831b06 0x14bc2648317093e 0x7b41be86830cfe) (w 0xa840918da910c6 0x26240b84123847a 0xa86243855c847b 0x40402083170055))) (q (q (w 0x1e544bb8a6b0e3e 0x65a015c1ed0e4e 0x30446a8197862e 0x4040f68ab5079a) (w 0x10402789231032 0x1c7c1c4838706fe 0x1c9c3ca897714d6 0x48c48289590e8e)) (q (w 0xf0626681231972 0x8f224fc75107e1 0x248c5b583b9062e 0x29ac0f489590e8e) (w 0x40426689050e4e 0xcec46f83810246 0xcf419f80210046 0x7b402783c11192))))) (q (q (q (q (w 0xe7c62f83b8809f 0x16ac4c5423d8082 0x1c24004848f0546 0x1b0418a802b17d2) (w 0x235406089770d72 0x24145bf871f0e4e 0x5ac0f480ad047a 0x112a015c10102e2)) (q (w 0x13c341867f0a5e 0x2414393879506fa 0x131463941238246 0x13e0f6804f0246) (w 0x2f8c5b583b9032d 0x7b40208927103a 0xb6c0154123899a 0x20743a286d516d6))) (q (q (w 0x104027890f124e 0x2a6a015c4cd03da 0x13c465819786fe 0x48a11ec3330082) (w 0x241438f872712ee 0xac0f4837f070e 0x35f43a286d50f1e 0x8f44598101099a)) (q (w 0x1f2015c04f0082 0x1f619a88e106fe 0x2622091c4f51579 0x2ad401a80c1062e) (w 0xcec470838116fe 0x40465c850d1196 0x7b403e88b30b22 0x132424584b1124e)))) (q (q (q (w 0xae02780410056 0x1e1c59a813b0a75 0x25a42f7879506c6 0x18fc3a187450e96) (w 0x140c4b983c70c26 0xd6015804103da 0x13e0f68aa7078d 0x33743a2407d8056)) (q (w 0x91401a88648183 0x260c3ca80ef178e 0x7b41e387450e96 0x8f626684570056) (w 0x219419b8d0917ed 0x8f6199823d00fa 0x8f4424807d01c2 0x25cc32085e281c3))) (q (q (w 0x26c2070c02b01c2 0xac01a847108ea 0x308c54d4035899a 0x356443d40e181c2) (w 0x254a11ec0e110ba 0x298449f42db8056 0x12fc09a835f04aa 0x2a8c49c84d5081a)) (q (w 0x1d0c4b482db1286 0x23240f6823d078e 0x38619980e10056 0x127a01ac07d0069) (w 0x196c07f84550d1e 0x1d144b7898315b2 0x25cc1e3863d0c7e 0x22840f684cd0a06))))))) (q (q (q (q (q (q (w 0x173203ec02b114a 0x2ef403e423d8c82 0xac47e407d81c2 0x1f447e88b0873f) (w 0x338203ec02b01c2 0x7b41888aa904be 0x362c595801506ce 0x360432f89d90b8a)) (q (w 0x2d82070c6610a36 0xf1c33d874b0a5e 0x15e40f684cd0b5e 0x360432f802b01c2) (w 0x1f4330851b09ea 0x386199807d0d06 0x149c27685931a7d 0x125c31886611b02))) (q (q (w 0x1f4070868300fa 0xf062cc8c7c81c3 0x19ea225c66100f9 0x146c2ab852f065e) (w 0x1d2c3ca844b09ea 0xac0f684cd078e 0x1a0c070884700fa 0xac630407d80fa)) (q (w 0x1f61cf807c81c3 0x1d120a9c153078d 0x14441e381530902 0x2f3a197c87b02a7) (w 0xd44a1439f81f6 0xc5c63f4035918e 0x3ec0a9832f1192 0x15ca197c02b03be)))) (q (q (q (w 0x1a0c69f852f0a0a 0x77c015832f0897 0xcbe2668cdb00fa 0x34fc22ac52f0ae5) (w 0x133422544578d06 0x77c015832f006a 0x259c1e3403580fa 0x77c46489391a9e)) (q (w 0x54c2828457065f 0x77c07d8035099a 0x1cf201ac02b00fa 0xd2225c47b12be) (w 0x1a0c6e444578d7e 0x77c0158153065e 0x133401a807d01f6 0xac1e3403588ae))) (q (q (w 0x314c3a5432f83be 0x133407d81df065e 0xcbe03e84d50a0a 0x22c201ac3330069) (w 0x112e01589390896 0xf0a22bc1df01c1 0x22ac6c6848b16be 0xd42258da908ae)) (q (w 0xac19784cd02a6 0xd603e80fb03be 0x9403382d90d55 0x6640b884950946) (w 0x257437380fb0a0a 0x151c3a386d70e8a 0xac1e3874b0f2a 0x22ca03ec4cd03da))))) (q (q (q (q (w 0x217c6a280e181c2 0xd40f6827700fa 0x2ccc4a0407d8082 0xb6c55189451276) (w 0xf1c3a189691196 0x1f443e81ed0056 0x3841998041006a 0xae01a804103da)) (q (w 0xd603482410091 0x1db2034c5b513f9 0xe3203ec127022a 0x3412070c3c712d6) (w 0x89c0a9c349045e 0xc3c3ea89790692 0x26e216dc389070e 0x18fc2a5895b0a0e))) (q (q (w 0x3c434a869d08b2 0xd2c5148227045e 0x1d144aa896f0692 0x1e82197c1ed16d6) (w 0x2ce45288339066e 0x134463443c38b36 0x4ac1e187e710ea 0x112e32089f08787)) (q (w 0x1d144b7833506ba 0x115e0cb81ed078e 0x115c4988a0510f5 0xf0c44944578056) (w 0xf1c3a189691546 0xac0cb8457111e 0xb6c197419783da 0x202447d88a905b7)))) (q (q (q (w 0x2f8a1e1c02b1226 0x2a7427a80c18182 0x22ac40682da88af 0x80a16dc91711fe) (w 0x186c25a852f0a92 0x1cfc4b786ef0caa 0x1d143a485bf0622 0xdf45f180c10e86)) (q (w 0xb6c265813f0c56 0x3bc1a588ac8407 0x1d1427a8955140e 0x115c1018be30182) (w 0xc040a942038786 0xcbc09d8227061e 0x23ec454838d0692 0x1d144aa802b1226))) (q (q (w 0xf1c3a189691b32 0x75454e415383da 0x7b41e3874512de 0xb6e188832e83ab) (w 0x12f44ad852f0899 0x594481891b0c7e 0x4d409c8227045e 0xe341a4834b0f26)) (q (w 0x1e544aa84d1115a 0x1d0c4b48d990e96 0xc063a2896f1452 0x7541808aa31269) (w 0xf1c3a1896902a6 0x25f20a9c1ed0406 0x7562cd8a510682 0xd9417f822102c5)))))) (q (q (q (q (q (w 0x1cd41e6834902de 0x2b44b087290d4e 0xd740ea893e82c7 0x80e015893106fe) (w 0x45c4ff821b0689 0x13440ea83f70956 0x4fc07041d58b36 0x24c40f681d51272)) (q (w 0x80c49f88b10056 0x54e0cb815310f6 0x2cac1a183410885 0x2c5c54e851f0a32) (w 0xee43ea41d589a2 0x82c346420396d6 0xd2c1a480fd01e2 0x1d144b4895506ca))) (q (q (w 0x58c3e882030e86 0x754448813f0996 0x223c0f6859b14a2 0x221c3f488610056) (w 0x65c43f80ad1116 0xdfc1ae8153112e 0xd2c4cf865a83ab 0x224a180c95512de)) (q (w 0x11520eac15303aa 0x59425e87930ca2 0x22441a584d10602 0x4d409f895512de) (w 0x7541e380e10e8a 0x54c447889710fe 0x54e0f6802b032e 0xac4608a0510c9)))) (q (q (q (w 0x1a0c53d415382a6 0xac0a98873125a 0x54e0a98683137a 0x5963b2863f08b1) (w 0x244c19982db1151 0x54c01588fb1012 0x65e502802b1262 0x21ac43782db1759)) (q (w 0x54c0cb887b0fca 0x1d143208d2482a7 0xdf41d983c706ba 0x756502888e832f) (w 0x54e0a9802b10c2 0x21dc0158a9d10e5 0x54c6d488730a42 0x281442a41538056))) (q (q (w 0xac0ea42db8056 0x24c20eac50b0182 0xb6c0ea802b140a 0x27320eacda902a6) (w 0x33fc50542db89b6 0xc3e28580c08603 0x3072159c02b0565 0x223c42a82b3061e)) (q (w 0x31d40a986650056 0x2184187887a8567 0xacc34181d51086 0x25c45eb415382a6) (w 0xa3a0eac37f1576 0x12d2149c2930642 0x1a32159c4e909ce 0xd2410680dd01fa))))) (q (q (q (q (w 0x25541b883730696 0xf1c3a187450de6 0x13e410b43218c82 0xc045bf89590a0e) (w 0x854151432f8696 0x1244270823d06ea 0x33e432a870f11a2 0xc6c37987cb014e)) (q (w 0xc045bf871f12b2 0xe0c32080ad0696 0x1c841a540a78702 0xdd42488186847b) (w 0x1b7c107820d1316 0xd2418d86b91a0a 0x1bcc4b08729079a 0xc6e05687c50fa2))) (q (q (w 0x256428984ff042d 0xd2c1c1830116fe 0x336c027892a842f 0x23021a2c02b06fe) (w 0xcd41ae83450666 0xf1a1a2c02b1152 0x202448981ed0406 0x25643e5874711f6)) (q (w 0x21cc1a288c10696 0xe3601589310056 0x178c1908383065d 0x202448982b503da) (w 0xac439834511f6 0x29c190432f82a6 0x24c4197838c814f 0x119c3e0432f8056)))) (q (q (q (w 0xc944c280350fc6 0x21ca1a2c0930482 0x22a21c6c02b19b6 0x91615a802b048a) (w 0x13d40b187d10cb5 0x63c2e981af0b36 0xd142da82af08ce 0xc944c287e3006a)) (q (w 0x24c120802b1262 0x121c2418d0a806b 0x1f442ae855719f2 0x17dc2ca81630f32) (w 0xabc27a81c70d02 0x62c1bd81af034e 0x24c06a8035139e 0xe1c1a187b70482))) (q (q (w 0x57c0708be106fa 0x91409f88fb1012 0xd0401589311256 0xdfc190403583da) (w 0x59c159869282c7 0xdcc106816303ae 0x1c74378834906e2 0x2a8c396873312aa)) (q (w 0xd41ae864106fe 0x2de407e80f110aa 0x24ac539813f048a 0xad40af88c1071a) (w 0x21cc47d880902a6 0xcbc077802b1262 0x24b412189a8806b 0xe0c18d86550b6a)))))))) (q (q (q (q (q (q (q (w 0x202448981530702 0x24ac320887311f6 0x7b4015835d071a 0x58c0f6832082c7) (w 0xd7447d8809056a 0x54c19988a90676 0x2de407e80f10056 0xac0af83331152)) (q (w 0xac498832f006a 0x33520b1ca05006b 0x159a0b3c24314a2 0x14646ab41af8b8e) (w 0x75e10b8320838f 0x1b5c4b787470405 0x12402e816f0daa 0x21dc0f6824f0806))) (q (q (w 0xd041a187690126 0x8f407780f91086 0x21d409f84cb01c2 0xcd443181ed1752) (w 0x21bc01a815310ca 0x58c43d87e510d6 0x16dc1c2405d8676 0x24a432d83610b7a)) (q (w 0x2ea2070c1850a16 0xdfc027416f82c6 0x21d402e835d10ca 0x13e199816302de) (w 0x21ac437831b1939 0x7b40c986410fca 0x3c41c0838309b6 0x29c19080ef01fa)))) (q (q (q (w 0xd40a982b503da 0xd743f2886b10de 0x218c0b7887500ba 0xd60b1887b009e) (w 0x210c0ef80f903ad 0xd740278863006a 0x21ac3f2887b00ba 0x54c15a816310de)) (q (w 0x2532027cda9006b 0x197c33085c90a2e 0x13c43986831b06 0x13e0158153006a) (w 0x221202ec37f12a5 0x261a053c0410d12 0x129a0a9c96904ba 0x11142eb416389a2))) (q (q (w 0x86c3d3416f8872 0x280a021c04301ce 0xb8433841d78b12 0x21020efc39706e2) (w 0x80e02089330056 0x19ca10bc0fb1a9d 0x86e1cc8373037e 0x8f6114825d05d9)) (q (w 0x2c52122c5350971 0x23b2159c95d12de 0xbb61cf82e196a6 0x62400085bf0115) (w 0x18f43b586b50dca 0x195c0df80bd08a2 0x66460480cb0cb6 0x1a9437587cb0186))))) (q (q (q (q (w 0x15744c082ed0ef2 0x239c47182b30f1e 0x784266851101f6 0xc6418289be8003) (w 0x25740ba8c168117 0x1e0c3be86b90e6a 0x1ee41ce839b03d6 0x122c1c5813f0efe)) (q (w 0x140c312863b0a6a 0x4b41fc84aa817b 0x5d628a88f48187 0x33da0c4c791083d) (w 0x14f410b41bf89b6 0x25dc25142ed8916 0x144432987cf01f6 0x1a2c16d8174860b))) (q (q (w 0xc66114828685b7 0x12ba18dc6471801 0x27fc2e280431432 0x10e2cc83f71472) (w 0x96e2f3825b0af9 0x5d2190c4d91515 0x2ba197c66509b6 0x2be311873f134a)) (q (w 0x129a104c27b0411 0x7c00a801d07d2 0x3940ad427b888e 0x36c105810482b7) (w 0x28ec4188a3d0ce2 0x36e0ef8031072a 0x16a410680dd0019 0xc451e83730ce2)))) (q (q (q (w 0x7040a3410583be 0x282a0a3c36506c2 0x60c48441c19496 0x191c1b98a3d0302) (w 0xf5c0ff83a28307 0x142c680434587ba 0xd3c4ee82c0870b 0x2622160c229061a)) (q (w 0xb8c4258029017e 0xd340b6816b03d2 0x1ca43538aa306ca 0x2b43b7877912d2) (w 0x1cba0f4c13f0202 0x32c3b2434f8b3a 0x1952109ca290426 0x1f121c6c6570a9a))) (q (q (w 0x9e631d8af904f2 0x25121cbc04f1079 0x1b21ccc041009e 0x19fa1d9c689146a) (w 0xac41e43c38d0e 0x111e095811d125e 0x11361aa81210f2d 0x20f402086271289)) (q (w 0x31d2228c8f10056 0x1a940c444558d06 0xa640f085050313 0xcdc2264457926e) (w 0xce46df444d9b7e 0xd52100c93d0402 0xe94637447b825a 0x205c3cb812d06aa)))))) (q (q (q (q (q (w 0x85a240c3370672 0x85e49b82990ee2 0x115a14ccb451279 0xa643438945169a) (w 0x24f41008481125e 0x20f419c844c8403 0x662100c93d0402 0x191c4e0419983ba)) (q (w 0x35e01c80d683bb 0x1e5a14cc30d0ecd 0x804228444d8806 0x6044688a0888a3) (w 0x24f410281e7030a 0x1f1437983730b7e 0x250c32085030cae 0x247c483881508a2))) (q (q (w 0xccc46388dd06fe 0x21e20c0c20111e2 0x1f444b089ed0352 0x23741bf86410caa) (w 0xac41e8333118e 0x24bc0c0820111e2 0x60422889428303 0x251422a8181925e)) (q (w 0x61610088f10082 0x216c27a8447140d 0x2aa449b830f0182 0x250c0c0830903da) (w 0x25141cb88dd030a 0x804478883d0082 0x12aa060c333118e 0x111c19b8339089a)))) (q (q (q (w 0x8160c0820111e2 0x24f410280e110b5 0xdc41b9893709a2 0x25a4379896f149a) (w 0x241c39e87430e8a 0x19040c0837f123e 0xe5c46e81851286 0x23c441e8041128a)) (q (w 0x30419988c70402 0x6046f0893c8183 0x30619a80c1102e 0x12a2070cd111809) (w 0x1a0c4a2418189a6 0x198434488f10082 0x8065b68398830b 0x24f2102c68912d9))) (q (q (w 0x1a0c036430f953a 0x1a9455543978d12 0x1a1c4a285db1a42 0xac47886891286) (w 0xc3c497883d088f 0x13f2226c0c1115e 0x46c2e544518c7e 0x33c42ed4481821e)) (q (w 0x30466188ae891f 0x1204497885b0bb6 0x2374320848e8903 0xe5c4a180ef0902) (w 0x24bc06088af015a 0xe5e53f830f089a 0xf741ec83270745 0x3045de88ae889b))))) (q (q (q (q (w 0xc3c4978397107a 0x120419689428903 0xe5c41e802b11e2 0x2b6a187c30f125e) (w 0xc5c53a439789ae 0xe043018a0a8903 0x135c0be448f8706 0x1b2248c1fb00ee)) (q (w 0x12560568a2513a2 0x24f224fc5031415 0xd2a253c4df13ae 0x16c449e44b197b2) (w 0x2ef4502892e8973 0x129c41e80c1115e 0x103c25c81851286 0xc3c5de892f140e))) (q (q (w 0x30445784a7107a 0x18e20c2c1851286 0x200431b430f89b6 0x22bc5de892f09b6) (w 0x148442d44a78182 0x171449e44b9925e 0x146c2918ba70cbe 0x134e2538943030a)) (q (w 0x25141e183ad118d 0x14bc5408457042e 0x35f4478878f0aae 0x61427a84cd0056) (w 0x78406088af01f2 0x18ca10bc4d310b6 0x145c5d384d3037e 0x61425389430a3a)))) (q (q (q (w 0x12e20dfc217125e 0x30445780f90202 0x114127856a842f 0x111c45740458f86) (w 0x2be21e1c1bf0182 0x1a1c4a1894519fe 0x13d406088af0d12 0x24f2223c1bf030a)) (q (w 0x24dc22bc4d518da 0x24bc0c284f5083e 0x9e4029441f928a 0x115c49b8535048a) (w 0x107c0f581d902c2 0x1f143e7873f0f2a 0x250c343894515f2 0x2b422380ef042e))) (q (q (w 0x61427a80c1115e 0x5861e1892f037e 0x16dc32b863f0ec9 0x250c32d846f0b7a) (w 0x1d14341895512de 0x1041cc8201128a 0x22bc48f8907102a 0x6fc0c284f50182)) (q (w 0x132c2ed40c191e2 0x412060c0c102c2 0x137c41e41058c8e 0x30649e89d70182) (w 0x5441cb89f7026d 0xcec3fb416180ee 0x1fcc05980b10152 0x6fe0078368830b))))))) (q (q (q (q (q (q (w 0x16c02b84cf097d 0x207c2978ac883b3 0xdac1be83ad0986 0x15c482871f134a) (w 0x2b43f9805b00b2 0x7643db81bf0fde 0x80600c8017001e 0x80410bc3210fc1)) (q (w 0x85a100c7f300b6 0x1edc10087a70056 0x64007801703b2 0x76640d87f300b6) (w 0x1ca41e38b8b0695 0x80602a805712c2 0x127c3c48a23139d 0x3c02b80171576))) (q (q (w 0x2c405480550032 0x8043e842178166 0x1fbc1b5837d042e 0x1fcc02c80570666) (w 0x1162100c81b030a 0x25bc1b8846f0b46 0x1d140cb86f312aa 0x1cf40f680350e86)) (q (w 0xdac199837d0fde 0x1ffc402804b00ae 0x61432087f300b2 0x1db4100849d1036) (w 0x6400780170082 0x1b6467e87dc806b 0x6143f7864101de 0xdac1d6881f06fa)))) (q (q (q (w 0x1fec3f9805700b2 0x195c27a8ce6832f 0x190436c87d712de 0xeb440f837d030a) (w 0x1fcc02b805906d6 0x17543db42018ff6 0xeb440f81970402 0x3c02b801706d6)) (q (w 0x203c3f980590032 0xd43fd81bf03b2 0xeb469d40359036 0x166440941978eda) (w 0x1db401a8c7d03b3 0x80600c800f002e 0x1fcc10086650775 0x161c5a780c08403))) (q (q (w 0x1c7c4d286710bba 0x191c056805b120a 0x3c3db836b06fa 0x1fbc0c28019002e) (w 0x1fcc02b8059037e 0x15c65187e080af 0x80202bc201006a 0x65c01a8057194e)) (q (w 0x6400780170402 0x7ac03540358fe6 0x102c37f826480af 0x1ae0cf837a80b3) (w 0x1edc26f802b0939 0x204c1fa8564830b 0x137c64d419783b2 0x1ef426d8184837f))))) (q (q (q (q (w 0x15400c800f002e 0x10820c2c0a900b6 0x119c02d805503b2 0x3020cbc19708c6) (w 0x15bc13941d99376 0x85e2b7840e8403 0x302139c56f0be9 0x160c06042798afe)) (q (w 0xe5e2c080c08643 0x9d21ccc5850181 0x15bc13842758ade 0xeee2b787b484e3) (w 0x3021e1c58f0181 0x17c406043c78b2e 0x103620680c0881f 0x302136c26d0181))) (q (q (w 0x2984060441f938e 0x111e58c80c08843 0x30222bc8e50181 0x2fbc06044639666) (w 0x12765a580c088cf 0x302253cb990181 0x2e1406044b9986e 0x134e68980c08987)) (q (w 0x30226bccad0181 0x2d1c06044e18d7e 0x13a658980c089cf 0x361227ec56f0d89) (w 0x2d5406044ff8ade 0x144e3e380c08a1b 0x30205bc0b70181 0xa1406045159016)))) (q (q (q (w 0x9a613480c0850b 0x286a28ec56f153d 0x86406045238ade 0x4e2b780128433) (w 0x30229dca990181 0x15bc5b440998132 0x152666780c08a7b 0x1e02060c47f0181)) (q (w 0x2d1400c800f002e 0x5262cc814888ff 0x1ebc26f81850912 0x6400780170056) (w 0x273c0cb805b00aa 0x61605480b30162 0x15400781490f79 0x65c054848900b6))) (q (q (w 0x1e8405e87ae8293 0x840a484d509be 0x1e9c34386890eda 0x1ffc402804b030a) (w 0x640078017006a 0x2a405980b1139e 0x16643c0403588fe 0x2a402d80550f7a)) (q (w 0x5c007803509b6 0x55c25f400f8032 0x2e7c19d8b10802f 0x13d426587a10602) (w 0x1314255827b01de 0xfa4220844307d6 0xac3db815f086e 0x4fc3d04019801e)))))) (q (q (q (q (q (w 0xcec0b587ad002e 0xc046be8b110daa 0x9ec07784f503da 0x110422183eb0956) (w 0x1edc0af843707d2 0x136c00780190056 0x5a00cc02b0f6e 0x302c295403589a2)) (q (w 0xfa42208c850956 0x643d2864f086e 0x136c007802b0f6e 0x36ca00cc02b0f6e) (w 0xd423c87a1062e 0xccc1b38369146a 0x1edc0af844307d6 0x13c00c80210056))) (q (q (w 0xd600780410eda 0x28d4290812f18dd 0xfa4020876d006a 0x1edc00c802102be) (w 0x320a00cc00f0056 0x18b4273403581f2 0x14e40dc85568097 0x16e1ff846c80ab)) (q (w 0x2ea054c3c30ad1 0x3c1d140b1801e 0x2ee00780d28167 0xea2069c00f09e1) (w 0x3c21b412f801e 0x55e00784428293 0x11020c2c00f13f5 0x3c1f44197801e)))) (q (q (q (w 0xe8e00789148373 0x24621d4c00f0f85 0x3c63843e9801e 0x10de0078c4a87ff) (w 0xa12008c00f0021 0x3c09b4285801e 0x110600784f6826f 0x59a149c00f0525)) (q (w 0x3c1a24167801e 0xe9600783a4868b 0x3782221c00f0c2d 0x3c226446d801e) (w 0x1160078044889b 0xcc2007c00f02c1 0x7dc1d14161856a 0x14ea0fbc44d068a))) (q (q (w 0x534008433189be 0xc3418c414d879e 0x22435886aa8633 0xa6c0c1408980ca) (w 0x11e64808630868b 0x9dc027447f8d12 0x13de10b85b089e3 0x14ee26d89010c69)) (q (w 0x26aa2a6c5991835 0x162c2df830d0bca 0x13640ae455b8c76 0x5760be8173039e) (w 0xd5419b83a50955 0x49619c812509ba 0x73e2328461084d 0xa161e380770509))))) (q (q (q (q (w 0x1a6a085c1ff0215 0xa265f6828900c6 0x119615785c705a5 0x25a437989a501b5) (w 0x282c18086e90f8a 0x347a06dc641015a 0xc74058456b898a 0x33e46f3431d864a)) (q (w 0x3d41a480cb0bda 0x6ba2b7c95512de 0x280a1ffc0e707fe 0x10c47745738786) (w 0x5d60ba88f5065e 0x23ba04cc3950131 0x25020bac17505b6 0x80c02084db139a))) (q (q (w 0xb6e0ba80ad00da 0x250414a865d1539 0x1b410182db0d16 0x1b60ba8041015a) (w 0x246a0bac6890d06 0x246a16dc91704be 0x248c0ba84db139a 0x2046398926865f)) (q (w 0x2b426a8c9f11ce 0x249c31388328afb 0x20ca040c0810056 0x2044738ca3120a) (w 0x15f411f87830e52 0x1252040c0ad08ea 0x239a11fc59f09be 0x204489457d9402)))) (q (q (q (w 0xb6a040c923065e 0x20449181750996 0x166448d42db9066 0x248c16d8495065f) (w 0x2712040c081098a 0x18dc34389270c76 0x40464b891709aa 0x11c405684cd0a06)) (q (w 0x244c23a847708e6 0x204419832f1406 0x2db46318bca8103 0x1b4027858b062e) (w 0x206419808111ce 0x20416dc9e31235 0x249c4d285e88103 0x239c5fc86870f1a))) (q (q (w 0x11c6327802b0a06 0x239a239ca031225 0x11c223ac9270d0e 0x28040364471899a) (w 0x1a1c198406d98fa 0x18c404089008663 0x248c238847288ef 0xb6c419847702ea)) (q (w 0x2060408901015a 0xc820bac5b512ad 0x11a464042db881a 0x77631281dc88e7) (w 0x91218dc6250635 0x162c12d42458c46 0x11de310855a84b7 0x86a1c5c62b0715))))))))) (q (q (q (q (q (q (q (q (w 0x191c0ef421b8c8e 0x12e343804a83bf 0x31f449380410af9 0x246a24ac91b0b32) (w 0x281427b455b969a 0x57c2ad8bf309a6 0x10a405280a3013e 0x27e26d842f085a)) (q (w 0x27c419846d1235 0x18c2040c081114a 0x87423a409f865e 0x20cc26284d50056) (w 0x244c30989e70c6a 0x28e197809f0102 0x28c23889e71065 0x1254491809f065e))) (q (q (w 0x2212040c0811226 0x1eba04fc8250056 0xac0938115066e 0xcdc3d340a3823a) (w 0x28e08a81270146 0x27ca052c5351749 0x20434d411d8102 0xcbe0408764843b)) (q (w 0x1af2214c0810d71 0x204360442d8102 0x11b6040876a885f 0x1a62238c0810e9d) (w 0x20434744758102 0x10ce0408432892b 0x26fa27bc081171d 0x204043455b8102)))) (q (q (q (w 0x15f60408bb8810f 0x6ea2bfc08118a1 0x20468a41bb8102 0x160e04086068b03) (w 0x25422c2c0811a09 0x20422c45878102 0x163e04086e288b3 0x35422c8c081167d)) (q (w 0x2046d545938102 0x165e0408cd08b2b 0x5e218ac0810629 0x2042a541798102) (w 0x60e04081828a97 0x84a045c0810115 0x2040f442138102 0x2f604080bc83d3))) (q (q (w 0x123a070c08101c1 0x2041c6448f8102 0xd160408344871b 0x15ba144c0810511) (w 0x2040b2456f8102 0x59628586e88103 0x9c61b5833d04e1 0x1eda2d1c4571255)) (q (w 0x367a2e1c7b10672 0xe0c63245c586fe 0x152e2a58d5c8707 0xdfc02e896b1649) (w 0xd0410f825280bb 0x4fc060892a843f 0x3d42ac40c1826a 0x15662ce89fe84a7))))) (q (q (q (q (w 0xe5a2e5c0ad06c9 0xcdc3b645cd8786 0x28022e9c3390f62 0x2a922ebc9471522) (w 0x140c0808d9b143e 0xeec24e45db899a 0x166c12182cf051e 0x3143b642cf8646)) (q (w 0x1f619b833900fa 0x31611680fd0699 0xce43c4824b08f5 0x31c2aa422d866e) (w 0x18642b88c40818f 0x1cfc29a861d0966 0x32fc1cc4555934a 0x155a1ccc25506b2))) (q (q (w 0x1d4c19740c7818e 0x17a2b8c5a50816 0x17e41588210682 0x19a44c585550ae1) (w 0x1d6432184708aab 0x26942aa840b1882 0xbee17d853c8817 0x2a5c53780d1040d)) (q (w 0x119400a85cf00b6 0x100c0498049038e 0x25bc12982128093 0x346276854280b7) (w 0x5360a680770519 0x1dc30088d90021 0x137c0a68267026e 0x4de29a84848023)))) (q (q (q (w 0x24fa008c0111391 0x14ac13d414d8baa 0x71e0ab81970292 0x278c26f821708bd) (w 0x1dc007859f140a 0x2172007c011050a 0x4642b885f0baa 0x81e66d89e31269)) (q (w 0x303a109c0411525 0x1fc1a2427b8996 0x14d4261407f8106 0x224a041c48b098e) (w 0x29c665428593c6 0xa1441240a7912e 0x193c0538b44850b 0xf0c2b240a79126))) (q (q (w 0x119612e85ca88bf 0x2aaa238cb451125 0x224a242c4cd03d2 0x22642ea8891169a) (w 0x29c44b84710d0e 0x223c0bd8a02814f 0x163444740a7814e 0x29c142815f013e)) (q (w 0x310c308409f9126 0x16bc24e40a7965e 0x5ee13c84e70432 0x2bea142c0f10b0d) (w 0x8dc2ac44718b16 0x78c67c832e846f 0xcba0f1ca0f12ca 0xa82261c63d0c7e)))))) (q (q (q (q (q (w 0xe1c6de42a183de 0x14ae28586dc89cf 0x19ec33e83b10a85 0x155632380988a7b) (w 0xdd41b881bd0d25 0x6f6218829f0c92 0x16ea01ec03d0265 0x7bc214429f89b6)) (q (w 0x14cc664443183b6 0x15662c48c1a8a67 0x33417f837d07ad 0x26e22b2c5e50c16) (w 0xfb40aa457183ce 0x122c263849b0aba 0x1576285857082ab 0x3222b8c2a5057d))) (q (q (w 0x227c01588a909b6 0x209a2a6c8ad0a9a 0x337a2a6c54d082e 0x1a94616849b0b6a) (w 0x272c690863b0a06 0x209c26280410c62 0x122c2a688b3082e 0x136c45484d51156)) (q (w 0x32645685990192 0x27a20bc5030ca5 0xf0c0bd42cf859e 0x9e62d782788a9b) (w 0x1a021f4c3e9013d 0x102c25945bb81a6 0x310429986750c36 0x102e29a89a50e7e)))) (q (q (q (w 0x1492259c5371421 0x71a0a4c149032e 0x5220e3c12d094a 0xcdc29483391766) (w 0xd5426081c68a53 0x1e020e3c339092e 0xce40e3824b049a 0x1e9a0e3c3370a52)) (q (w 0x49419c87af0032 0x14ce4bd882c8a53 0x27a2f1c04f1045 0x44c08542438486) (w 0x109424481ff1a92 0x167c556807707e6 0x165c620410b89b6 0x1e343ec8bc300ae))) (q (q (w 0x1ee405789970da6 0x4fc29a85e5098e 0x15e1c5839b073a 0x136c41c802b1255) (w 0x117404440af89be 0x22615d82bd004a 0x1f2c5178a29091d 0xd4439289590e32)) (q (w 0x140018027004a 0x152c2c04005809a 0x192012c38d0c7e 0xf142148709000a) (w 0x13410e86ad0452 0xc245b583cd03b6 0x1c6404440059a22 0x1c941a440278452))))) (q (q (q (q (w 0x29d411482df004e 0xc245b58d11078a 0x1ca44bf4005800a 0x965148024804f) (w 0x13649d84211281 0x20ea032c02b1075 0x974496802b0a92 0x23ba044c25d0a76)) (q (w 0x2262c480891836 0x362089c1c7013d 0x71e09f81010992 0x1cd43c68c0d0aad) (w 0x14dc29687830e7e 0x50e281862b0286 0x124c01986950985 0x25bc4fe849b0ca6))) (q (q (w 0x1ea43d5873f12ba 0xd22019c48b0c1a 0x352c1a441ff9872 0x741f543518b7e) (w 0x346a1c6c01f002a 0x17621f9c5890ab2 0x936054845f049a 0x14b42818d170ef9)) (q (w 0xfdc47584c90916 0x14cc09f824d07da 0x20b2126c64f080e 0x136c26f88eb038e) (w 0x10e412680c90c6a 0x121c214424d880e 0x50c06c80331a56 0x131426d88eb0a06)))) (q (q (q (w 0x16d4299813f0c6a 0x93456a8449094e 0x238c21088f711da 0x95c12c805106ae) (w 0xc84203828104fe 0x9541cb840f0bba 0xce1f9825d0b12 0x5b46b580fd0509)) (q (w 0x306c01941438502 0xf12019c5890112 0xf12126c37f1726 0x1cfc3a3852d06b2) (w 0x2b41a4871f12b2 0x32460e8939050b 0x140c24c84b087e7 0x9410f809e884b))) (q (q (w 0x10bc21288fb10aa 0x34446338a750852 0x25644bb87470f96 0x1441f983490e4e) (w 0x9fc13e825704b2 0x97412a84210192 0x20e41428836843f 0x97412a8421043e)) (q (w 0x87e064827f04fa 0x87a11dc23b013d 0x9f4126835d13be 0x324203866504fe) (w 0xc8401981d90d06 0x162412e82550112 0x9fc13e829103ae 0x22210fc0330192))))))) (q (q (q (q (q (q (w 0x2a2126c25d03b2 0x137c015841100c2 0x7b40608ab080c3 0x137c5018061106e) (w 0x19e431a8589098a 0xa0413f821f049a 0x16240448321072e 0xce019825d04aa)) (q (w 0x6ea030c5bf187d 0x282c4ab8a3b0a0e 0x1bcc4b4863b072a 0x2264ac87cb0e3e) (w 0x4fc2648c331849 0x36c27c80888183 0x132428741bb8692 0x87e245813f1546))) (q (q (w 0x18ec29a84c71685 0x2a4c420424d8916 0x14ca13fc03304af 0x31a142c27f0082) (w 0xe74196842f09ea 0x19145e1867508da 0x2d0c3c687d90c86 0x131c41f873f132e)) (q (w 0x122c12683cb0a6a 0x20bc41b84631072 0x279c1ab854d080e 0x20ea063c5cd0bba) (w 0x9dc14280c713ce 0x162412c825500a2 0x75c13f825d0066 0x75e02088ee818f)))) (q (q (q (w 0x14ec101424d9282 0xcd4466427f91ea 0x12dc3c187351476 0x71c24584c90192) (w 0x23b409f8a0311d6 0x9fc31280410842 0x9dc126854d080e 0xa042c4825506ae)) (q (w 0x31c0af825d0066 0x5960b281ba84ff 0xe743c186a70285 0x4fc265838b048a) (w 0xa1612e853a8377 0x1e0c353878b0285 0x50e140813f048a 0x97417784571275))) (q (q (w 0xa140198933018e 0x9f44998101069a 0x91614280c70066 0xa4609f84c902d9) (w 0x24b414884571269 0xe5e0af8da0865b 0xd343938a6b0659 0x31c140827d04ba)) (q (w 0x186c338432d850a 0x5021cec0ad14e2 0x2b45ce839d07de 0x4e42c385a30283) (w 0x2cbc0818359027e 0x29ac4bb816d17fa 0xd3438f8727134a 0xa0413e825900a2))))) (q (q (q (q (w 0x91414280c702be 0x131412a85cd0bba 0x40e12e832d083e 0x131420381431255) (w 0x23ec20f817b08ae 0x9140818101072e 0xcc2c4835704ee 0x40e14280c704ba)) (q (w 0xb6c20381bb1255 0xe5c49988fb02f6 0x9541ab82770202 0x31c12e80330b12) (w 0x31044954143850a 0x173416d863b0bba 0x162449689331922 0x24e45fd81408377))) (q (q (w 0x2f045ce8447009a 0xd6409c8587099a 0x5b45fe8b2f026a 0x6ec14884cd1782) (w 0x269453589770f96 0xd3438f872712b2 0x14408186890286 0x9f412e825904aa)) (q (w 0xefc06380330502 0x2a6a028c28504fe 0x1a43eb41038636 0x1774208810308be) (w 0x140c49a85cd02f6 0x9541ab82771272 0x13542628a010066 0x3242c4827f0c6a)))) (q (q (q (w 0x14a034c25d00a2 0x4f464380d903d6 0x1a409f85350916 0x1314063828104b2) (w 0x162431a84d5157e 0x14e019835704ba 0x251c49d85030181 0xcc14084d500a6)) (q (w 0x162431a8a01018e 0x1fd43ee405384fe 0x14c26a81bb1256 0x31c019828104aa) (w 0x13143188285077e 0x9742c4827f0c6a 0x24cc60f8a9a80a7 0x217c03e894080d3))) (q (q (w 0x3ec54d8c1f00fb 0x1844233406980d2 0xd8c09a83e70b0e 0x40c5fe87dd0e6a) (w 0x2642ee86d30f1a 0x131450082810b9a 0xe5407980ff0c4a 0x2a6c12a804d0c8e)) (q (w 0x18d4019828500d2 0x32412e80530b12 0x136063827f00a2 0x22ea060c4d51269) (w 0x14c03480c1009a 0xa1402880c90c6a 0xce2c48033018e 0x157c59883e304b5)))))) (q (q (q (q (q (w 0x120c29a85390afe 0x1362c585e5090e 0x1bcc1bb82dd06dd 0x1982028c39112d2) (w 0x16d414a4053889e 0x1d144b7850b0cb6 0x20b40f38317079a 0x302454d80c880d3)) (q (w 0xf343a2896f1966 0x1a441b40c183ce 0x1a641683170182 0x106455040c789c6) (w 0x91c06082ff052e 0x135441c8cc30192 0x3062cc88371a3e 0x20b406080691045))) (q (q (w 0xf0c5344069818e 0x4bc1eb40c184a2 0x164c183821c818f 0x20b206cc3b90706) (w 0x1a0c34488410082 0x78a07fcb2101e7 0xadc143410392de 0x1a8c1b886590572)) (q (w 0x1cb4398871d12de 0x4e6320825d12a6 0x27a09ec2cd013d 0x52c0bb41418552) (w 0x50e0fd810f09b2 0xc02085c2170215 0xc2c144416d8a06 0xb9c1b2813b023a)))) (q (q (q (w 0x88c12e8daf0456 0x15ec09f8408823b 0x1d6408e8d9506be 0x36bc11582230d22) (w 0xc9c04f411d84ba 0x5ee192809e8277 0x27a0ddc24f013d 0x8e404f41e38496)) (q (w 0x8ae120809e8447 0x27a11cc2d5013d 0x173c04f42418ba2 0x25e04b809e848b) (w 0x27a125c2d1013d 0xc8c04f424f85a6 0x96e156809e84b3 0x27a049c093013d))) (q (q (w 0x172404f427d8b8e 0xa06157809e84ff 0x27a142c31f013d 0xb0c04f4291858a) (w 0xaa6164809e852b 0x27a156c2cb013d 0xb1c04f42a7854e 0xaae155809e855f)) (q (w 0x27a047c08f013d 0x2b2c04f40918122 0xae6582809e856f 0x27a161c3a3013d) (w 0xad45ee42c58f92 0xb2615a8cbc858f 0x27a165c2b50655 0x248404f42cd923a))))) (q (q (q (q (w 0xb4e200809e85a3 0x27a16ac3fd013d 0xb9404f4307989a 0xc2e284809e85cb) (w 0x27a0d7c1af013d 0x59c04f42938526 0x35606a809e82cf 0x27a18dc44d013d)) (q (w 0xc7404f4045808a 0xc7e15a8cc0863b 0x27a0fbc1f7013d 0x12404f432387fe) (w 0xc962e1809e8093 0x27a193c5d3013d 0xad40b7409f845a 0x76417d867a82df))) (q (q (w 0x149c0b784ed160e 0x8b651a8d830cbe 0x159a15ac2230749 0x163412642d185a2) (w 0x19603288ee85f7 0x1eba195c4db0881 0x7400a832d8032 0xcdc089832a803b)) (q (w 0x145c13f801486b3 0x1a0c32f8a351b06 0xce4092832d06b2 0x30c3b64359866e) (w 0xd6402083370672 0x14d43d0435989b6 0x142c31283951386 0xda426284d10c8e)))) (q (q (q (w 0x784220876d0042 0xd5404f812d0232 0x44c2608339024a 0xcd424b835d066e) (w 0x46619c8780813f 0x27c61481e30446 0x78c1aa409f994e 0x27c19b8529025a)) (q (w 0x88e19b832a813f 0xad619c82b506a9 0x1a0c32f827f1431 0x31ba195c09f06b2) (w 0xcac08942b5856a 0x88c15a84a51936 0x1664534409f813e 0x27c19382028227))) (q (q (w 0x75441042238082 0x13c44f6883683ab 0x278c4f68876856b 0x20fc0348820864f) (w 0xd66032892c8657 0x4621afc5c51181 0xcdc1aa81e31856 0x1e8426a80168233)) (q (w 0x1a243b68021017a 0x1d041f580a30d0e 0x4c419b8c0b07be 0x57c1ab8119013e) (w 0x27c089892c802f 0x4c619c801703c6 0x21da0f1c1e30225 0x24d466d84e1182a)))))))) (q (q (q (q (q (q (w 0x250449f835d017a 0x23bc3438689066a 0x78c01589031022 0x5e19c80170262) (w 0x21041ca8b4f09c1 0x258440385330d0e 0x1f143e88839134a 0x20fc3208c0919e2)) (q (w 0x484410883701e6 0x464077809f024e 0x2c2c0ee40bd802e 0x1f143d089a509b2) (w 0xfac3c48c0919e2 0x2d419c86470042 0xcdc5ea8b23064a 0x3bc04f86870d12))) (q (q (w 0x2d605e80170232 0x272079c9e3127d 0xc9a04ec1190222 0x127c3e889610352) (w 0x1a0c05e809d06fe 0x5c05a85330446 0x15241af8872813b 0x27c1ab809d13da)) (q (w 0x27600b80b50a66 0x20dc41f80a303a9 0x14cc1118683013a 0x5c08c809f016a) (w 0xac41440179536 0x231204ec8b71182 0x5c199836903c6 0x28e0c48c24802f)))) (q (q (q (w 0x29fa05aca7f1075 0xbb446240bd802e 0x2a042cc8cf5126a 0x2e5c08c83570c62) (w 0x27e19b809f002e 0xd4c1b481131189 0x27e08c809f0666 0x5c31880bd1219)) (q (w 0x7c00e4017813e 0x262c2d58374803b 0x20ea00fc0ad0de6 0x219204fc9351972) (w 0x208c43a887b090a 0x208c242887a817b 0xac498411190ea 0x3841a44119907e))) (q (q (w 0x1f4407b89610e52 0x486281849f0602 0x1a8c3a380050515 0xc241a4872512b2) (w 0xc1c0cb40058452 0x4c60c783430682 0x2b432085030f65 0x5360a689408313)) (q (w 0x920cbc0170191 0x1b7c21440258b2a 0x13c44f6882083ab 0x776426804110be) (w 0x306c3278cdb0021 0x1272008c1dd0b36 0x134c0ec804b04f2 0x2814008885483c7))))) (q (q (q (q (w 0x4437a885c8023 0x2152008c85903ba 0xf0c5de81dd9406 0x18d2111c9e31042) (w 0x2ef4410427989fa 0x136c13c84fa860f 0x4418388550b32 0x215a111c9e30446)) (q (w 0x88c42c4307969a 0xc262a488208447 0xc1a192c9e310b1 0xc3431d89ad0a6a) (w 0x5c2df80111086 0x4642c82230192 0x2134015858d10a9 0x2084008885f0d0e))) (q (q (w 0x2132008c859064a 0x2162192c85f0082 0xc1a008c011168a 0x215420b87c50106) (w 0x16fc42f863b0ae6 0xf0c11180c9002e 0xc22111c8590022 0x88c343884d0056)) (q (w 0x77442c801103b2 0x4642c80110786 0x217434486830649 0x4642c8b450022) (w 0x2f420ecc2f704e9 0x192c1b841dd8a62 0x28402882dd030e 0x2b41bf836104ca)))) (q (q (q (w 0xcba028c6f312d2 0x32c2f68cf90076 0x24086403b81ea 0x18ec05240a18462) (w 0xe7c54a893a814b 0x32c50189328197 0xe143e586a50b32 0x25045a28689128e)) (q (w 0x80a03ec07d002e 0x1f447a815f05f6 0x32e2c6894080fb 0x250403e89e31081) (w 0x436109897a80fb 0x1202081c9550205 0x2020c3c1030e8a 0x25bc2378cf91b76))) (q (q (w 0xc5c5b5874512aa 0x175c03e806e8103 0x24cc12b802b11ea 0x47c008406f8196) (w 0x13d428584af00fb 0x2dc007810a8197 0x13430740b799b6 0x1f143e6879b0dde)) (q (w 0x42e2c585e50c42 0x4408f8d0715f1 0x16dc6bb810b16b2 0x80e40688ff0b7a) (w 0x1822065c3f70195 0x1f343cd86ef009a 0x80c06586530f8a 0x188440688ff0c76)))))) (q (q (q (q (q (w 0x136269858b0bca 0x2e943eb896f0a9d 0x21d449a84d3009a 0x47c254404d8c76) (w 0x32e27a850b0022 0x1f144d280a50a75 0x18ec065865700de 0x2dc037804d00de)) (q (w 0x3472026c64f0d16 0x40c2328011026a 0x2963ee87d70e6a 0x4d42038c4f08c9) (w 0x19bc29784bd18ba 0x2ce42c4863b014a 0x29612e85e50c42 0x231405281250191))) (q (q (w 0xe3c43b88111206 0x13459c890113c6 0x193c34580b700de 0x2961ca826e809b) (w 0x13602689e31259 0x25b40268b950c6d 0x29fa026c4df009a 0x13403780411922)) (q (w 0xdec0e680ea816f 0x10c12640cb8fd6 0x10e037804111e6 0x134021820501e5) (w 0xc82021c0b709ba 0x136480840d04da 0x1340a987c515f1 0x53c0398877118a)))) (q (q (q (w 0x5f4248813502a2 0x1e0450b893f02ee 0x1360a181fb1bc6 0x33fc2818a0b0385) (w 0x378c3c0804d01de 0x24fc281814303f6 0x10a026c9e3142e 0x285c49f863b15fa)) (q (w 0x24d4026801100de 0x10c4f18a17029a 0x42c4d6404d80de 0xc3431d85bf082e) (w 0x1cc50b893e80e7 0x27b4408890310ee 0x3244f18549002e 0x10e0378043009a))) (q (q (w 0xee38f87c50075 0x432026cc150131 0x196a021c4df0086 0x6fc02140998a06) (w 0x3ae2678c6c816f 0x1a24037804110d1 0x16fc43d865f0d06 0x11ec3b440f38b6a)) (q (w 0x21dc19c83370136 0x40e19c87688137 0x40e081825110ed 0x14440c1807f0331) (w 0x8c093829b0022 0x21940778769072a 0x40c19983550672 0x1f143e886f30dd6))))) (q (q (q (q (w 0x5c3f2886b0896 0x10c411809b10e6 0x1fe19a835d0cca 0x5c1898d291201) (w 0x159448041038b12 0x1cec38e86ef0fae 0x1f944358103068a 0xe54344864701e6)) (q (w 0xcd41ae80170b12 0x1da401181270022 0xd5419c88651402 0x8e03f887b0666) (w 0x8c43b85630c61 0xcdc03f887b0d12 0xd5419c82608047 0x33c4540887480ff))) (q (q (w 0x21cc343807f01de 0xcd41ae86410136 0x14f203fc02300de 0x33bc4a685af1502) (w 0x21ec3428d83045a 0x8c037868700fe 0x208a011c09b002e 0x8c434802b0e22)) (q (w 0x42011c09b10e6 0x17cc021407f8256 0x1994021409b8886 0x80416582fc81e7) (w 0x26e2009c01304fa 0xbf417f893f1b3a 0x8ac06a41038402 0x35408188ee81ab)))) (q (q (q (w 0xcec00981610126 0x16d40fd81d30682 0x16ec2a181810b66 0x46c0f984450136) (w 0x3cc03780d300d6 0x1a0c22182b103f2 0x3cc03780d3188e 0x21ca009c44303f2)) (q (w 0x25544bf887b1b4a 0x35618883cd0e8a 0x10c2dd85150a85 0x26c22281f903e6) (w 0x10403740138026 0x32456e83488137 0xc441e6874512aa 0x42e19a80c88207))) (q (q (w 0x25643a38d5f0799 0xbc409e82210692 0xc5c2b789ae821b 0x2044481893f125a) (w 0x371c0c08877023f 0x40c0a0806b021a 0x42c19a80d303a6 0x25422181f303f2)) (q (w 0x26c009811b002a 0x40c0a0806b0262 0x74c19a809b01a6 0x5204ac1f90886) (w 0x6ec098824f048a 0x4dc0930282 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,7084112720991428517913),(2,4612154428526319476777),(6,2150098839976533167854894152990724),(7,106115154387097),(8,1277980),(9,8670811976295030923397),(10,128657491853445),(11,1482796),(12,729663412841750553),(13,8523358232),(14,1053962173263577153),(15,124826092362694691484246042),(16,1134996176338190460),(17,12148080680),(18,517282369375122489287963955552298031390726),(19,238047824551977),(21,5704785945),(25,57728051781671),(26,10330573027183562006550),(29,124523971489167488149954566),(30,7822230218758660702349),(32,1040449),(33,2080921),(34,8707894647514650026028),(36,38053472008014293234169472767124086828),(37,9482680415509814976614),(38,124830150736484890365583401),(39,140192094945305),(40,4605504102417428520508054534401980302943813650),(41,9445872505098412949528),(42,945892580172179116144431136799),(43,314467903028457977606989619206),(44,3763455571901743947810),(45,1032535084664186336395477229574),(46,3800322045599231090729),(47,7858997604461138116632),(48,563017027187744804),(50,125357211713621),(51,1188972292932182020),(52,8449473560458702331928),(53,8154316667324569231517),(54,16980443189),(55,2080894),(57,314474552710761668425485197318),(60,756688309946753156),(61,572024226576719913),(62,117108257234972),(63,117110136283164),(64,37781367125938006959267846),(65,124830150736484893251526741),(67,1204362756497131427831292435307499367887478790),(68,765085332285229153045650530332),(69,262470491963644311155090112518),(71,79724056453164),(72,86321394720812),(73,86321126219820),(74,5111731777301615978398603589754945),(75,112710479093804),(76,208915598770261),(77,4746650890290303532673989302329388),(78,954868686333870134),(79,8412679151500401238069),(80,48522419999187263481891788723312566276),(81,38386789365533937827520532),(82,4686022490505574015017),(83,37782178872742644583399441),(84,125907236061286),(86,974901),(87,119311373615169),(88,11678236816),(89,106115691405456),(90,17181736984),(91,1581209),(92,140200685936793),(93,131403519107230),(94,623986464046552572346268819496),(96,125906229174374),(97,118761551470725),(98,1387137825039917061),(99,1153027619761291408),(100,1474612),(101,963873136809689239),(102,1720444884832018494),(104,122610379309214),(105,140200551866512),(106,623985859066863667159268433952),(107,62870636617056572025176197),(108,1783601378661720070),(109,2576175532481312576006844515188742),(112,53170458631380514644878554187924914182),(113,1720444884563222575),(116,117658147291287),(117,125908511531156),(121,1253503),(122,169330495365139),(127,16979787800),(130,520003631430186723582645053812126058192902),(133,1531956),(136,623986463529971643852710649896),(137,15369273477),(140,1135023664531472449),(142,267915724011099388643969786543323615941949062450978822),(143,76170739305818108249579552),(144,2535511670212811683752620710936582),(145,8153857244081577959444),(151,106115691372688),(155,15237582619218283257894),(156,2535558723117864497332465416118313),(157,106114751537196),(158,792727003912568876),(160,102816082649132),(162,414379549934395411),(163,767606849055217928367627239442),(164,9298154425226368270468),(170,871612552587263555249023655968),(171,129203489095812),(172,963870936175673495),(173,963870386017198229),(174,67404329779018469718769800),(177,120960709206212),(178,2576175524623036476079224320720902),(179,70126147105793891342893100),(180,10256772556582583205911),(182,562996686625349652),(183,130307430506541),(186,208923115102267),(188,6490633543660498179983072534306822),(189,97318121644076),(194,8560262116790984835204),(195,37781367125938006959300614),(196,4612127417925617803317),(203,426028),(212,175926223028265),(215,1058473471150161964),(218,11807330404531679223839),(220,108312768168068),(221,125905155432492),(222,52174369215811457242079405954463481860),(224,170982447480891),(227,292180146544188137805409624072),(228,1044943978355105801),(231,1044956624082018440),(234,1274543985326686214),(235,15302393983),(236,860287595594399847),(238,12986917703841965842464),(239,14094726672423999463471),(241,8560320683380504297574),(242,1585317652275109905),(244,103064173140964010541621273),(248,6235684113884566429720),(251,1153027620029538348),(255,563000534916046884),(256,819747502366670951),(259,11342651478),(260,10847144907794593128457),(267,14362927207),(268,8560181062994285076582),(269,14094726672423999463455),(270,1783450743219552262),(271,35666521794944841510477849),(277,92919806599212),(281,139103590523037),(282,7084364968756828586048),(283,125908376952995),(284,1062946280089681964),(285,125905155678252),(286,31435871586986662495100969),(287,139099563565109),(288,139104127393836),(289,125905424130092),(290,130307497500716),(293,1062946280492335148),(295,1062942981554798636),(297,119997251173943606440730630),(300,106114751733804),(301,102815814148140),(303,17181745367),(308,125906363687014),(309,855784546259722390),(311,4686022490505775341609),(312,7010587002410225549415),(313,139654017663079),(316,15570886759),(317,572025877991497753),(318,130307900350508),(319,139104127639596),(320,129205167022124),(321,1387159818225737781),(322,106114751782956),(324,27038940019215711862439869974381233780620670418950),(328,97318255829036),(329,8560050449808729817132),(330,97318256025644),(332,10920940890739064381445),(335,128657626185941),(336,1585317652275404817),(339,96218744381484),(340,97317853175852),(341,129204361715756),(342,130304007315500),(343,130303604662316),(345,15385147558010628513812),(346,1148534464554106945),(347,6899875010021461950508),(348,995408229403279404),(351,6085386449600359341903236829511696),(352,3984735435443277037580),(353,106114751643692),(354,869299193029853228),(355,105556404969513),(356,125357210869805),(358,8449590663947169660972),(359,8707894633220663484460),(360,8560320694373674410028),(361,1044961021389742124),(362,8560320691627646812204),(363,7822230218758794944644),(364,216059135696900),(365,127557778587750),(368,12885606464),(370,76472638606789032333582380),(372,15369674845),(374,391859900516638745),(375,11400479697453019504660),(377,1053962173263577112),(384,563000534916046868),(385,210562181406745),(386,309521886043736398336889167897),(389,139101979516972),(391,17181614249),(394,25993897577256564964868112),(396,10920940895137379459110),(397,1153027620029595692),(398,97318121750572),(399,954868679756357677),(401,1058473471150039084),(405,9298190443027868352536),(406,729666712316706881),(408,140200685805670),(423,1062975417483559045),(424,563000534513328164),(428,125358554218648),(430,1523770),(435,12147785786),(443,1396149973036736550),(450,208915598254109),(453,572004985593061401),(454,128657491853511),(460,465545827186529631992651023750842288627751),(463,12544348967910376710169),(466,108312969625746),(468,14698373252),(473,1157564207220334710),(476,21475368977),(477,100067035111527),(478,105565264183360),(480,17114833125),(481,15638241382),(483,15637749862),(500,1153027619761160236),(501,109412279795844),(504,178125984538628),(514,1044961018973954181),(516,21878194247),(517,8376949638745488793423362256371778),(518,14430036070),(519,140203773485158),(521,102765373127239085037625426),(522,128108004565142),(523,1711436586065690709),(532,1765436344710070278),(534,1805968741356404742),(535,1841997538375368710),(536,1765446791144415238),(537,1824016129241743426),(538,125908511170713),(539,13221945476),(542,8560266639634079228068),(543,229251731456020),(545,95668317429913),(549,208915598368813),(552,562999987106652180),(553,12544182333624451440660),(554,17114833109),(555,17181630566),(556,14611532742964030554178),(562,11437445226701668032534),(566,1837526928123854914),(568,108203546859985418938933289),(569,1044961022464073892),(570,1806001730732261442),(571,4686036001304657371177),(572,2097254),(574,16980476097),(575,16980123750),(578,4612077878327904739353),(580,14027423888),(586,1751958535203815490),(590,129757741351014),(591,208915598581819),(601,103367511405016791359414303),(604,8560181062994285052006),(605,116560782983252),(619,17181614182),(624,1761382),(625,117108189233176),(627,11437512811483209588783),(628,130857454723174),(629,983017480915911197966488092676),(633,1387155418031431685),(635,3345258796717459895782673628447339088464445444),(639,125355600715879),(646,14496899174),(649,15637200936),(654,963875881360351296),(657,125358687838311),(661,12987070826228826218521),(662,103367511405016791560798230),(665,12885426200),(669,1744998),(674,139652943790238),(675,1585315453050920992),(676,1253478),(682,15238055509823473541175),(685,262470491963644309505084358662),(686,563009331411681309),(688,292763116058738720),(693,15369314393),(695,126035128763685774618337286),(696,27406478875789654846479911036718633560299039588368),(698,10404346509172259651611),(699,1391648022005620768),(700,128658163056844),(702,56493974883367756525363038385648746500),(705,188180789725234124029280960516),(706,51176616607988650182734148460234194948),(710,1876181),(711,3501339510450404123580894610960663816532262918),(712,1837526928325255234),(726,1044941227764777105),(728,1031441425945133208),(733,1148548761762881680),(741,1396146124611698710),(742,130857252995174),(746,69827377684565),(749,4612172453919945162777),(751,7464194160628172102771762962612230),(753,1148510274157289512),(757,9335106465118758871104),(764,139654017663150),(768,96768365985945),(788,175926222970927),(791,17181769943),(806,120897231099483473150951482),(838,163421384845592134983488684036),(840,14499438098204019703812),(841,1825580282690812405835944039596036),(842,14647012050793696116740),(846,15089733908562725355524),(849,3481897),(850,3449173),(856,3219725),(858,3350797),(869,3252501),(871,3252503),(887,3481969),(889,3383611),(891,3252517),(892,3186983),(897,3449129),(899,3547433),(900,3219755),(906,3416365),(908,3481901),(909,3547437),(910,3416379),(916,3547445),(917,292180447668694265357299515400),(922,3547447),(927,3383639),(937,3252551),(938,3252549),(955,37782916756040584928665625),(957,1387155418031357977),(960,125355198398596),(970,3514721),(973,3383655),(979,864780198695960640),(983,729666712316706840),(988,12617996332616766644249),(1013,117659959255191),(1022,415961757322706005379592093700),(1048,1396185707433091110),(1050,972894631258988677),(1152,1908838),(1154,169330495365145),(1188,175926223028269),(1189,7896161319036191219752),(1191,1396163717603188767),(1194,3416373),(1195,208915598770235),(1196,3449141),(1198,3416405),(1200,3547457),(1204,3383607),(1207,3416445),(1211,3514709),(1213,12886155328),(1215,169328347815977),(1219,1396172513024983062),(1221,1860053724232958034),(1233,100065961246871),(1234,3383679),(1235,12986931214640713572381),(1254,17181745368),(1259,1876184),(1265,1876121),(1266,12544177830023884120084),(1267,1900697),(1268,169328347684889),(1270,1384601),(1274,20670750773),(1278,126035128867282862048190484),(1279,127558718496932),(1280,16980443329),(1282,1745065),(1283,120960709206164),(1285,208915598639163),(1291,16980312257),(1299,3247009808024741158917),(1302,1585317101982449691),(1303,6085460710890110692861538700902412),(1313,208915733127276),(1314,1657384043480096785),(1316,1720444883556819006),(1319,1387238442971725877),(1320,1044961021926908037),(1325,170432221601799),(1326,4612172442925231693872),(1327,562985691509088301),(1333,3514649),(1334,11437512782895236112425),(1336,102761941677051505598177305),(1339,15839568036),(1340,17181630617),(1343,2097305),(1344,2097367),(1347,10921224649951651635236),(1357,1482810),(1358,15369732309),(1360,125907236102308),(1365,12544348967910376906777),(1374,3394597273064513642516),(1379,1135024762365378655),(1390,1026913077574344741),(1392,1044956624082018502),(1393,7969961814378463568020),(1397,31434026881047496407416852),(1406,563017029335293981),(1409,9445764406610513002540),(1421,141304223744064),(1431,10330573020586223763473),(1444,14093884494345342271571),(1446,1876183),(1449,14429978688),(1452,208915733127197),(1458,819742003801809045),(1462,175926222856217),(1465,292763116058648596),(1470,292763115588886548),(1483,17181605972),(1486,1531273906991308820),(1489,1932066781808173068),(1501,1441187618846269481),(1502,68725181423641),(1505,1585318751787196493),(1506,3137877),(1516,11400650838089365364756),(1525,89464347821974261319671843),(1539,12544348968460132958276),(1545,6369414464686187073490762770694170),(1546,572013781484757033),(1550,1157541660923494484),(1551,572004985391734809),(1552,871613163358842760323907887129),(1554,12544200349122673451028),(1559,4685864854623212724249),(1565,562996686625349657),(1568,1720444884832075863),(1581,1769577),(1589,125906229469332),(1591,14295793812),(1594,2097365),(1595,120960574849172),(1597,140204713033918),(1598,17114833128),(1603,2393557092557860895820887300947988),(1608,1157541660788949056),(1609,2810165),(1619,16980287681),(1620,4612172457769041207328),(1621,562996686222557209),(1623,140754468692181),(1625,382841706011557917),(1626,17181745305),(1629,2097321),(1633,47834460495901),(1645,1761449),(1650,99517144924293),(1651,14765695124),(1655,140754468692125),(1658,1026920231715643420),(1660,25502392427),(1665,169328347652115),(1671,140202028310681),(1679,15369699497),(1687,15906513040),(1689,208915733127213),(1691,1031438677166071941),(1694,140754468856043),(1697,140754468823269),(1706,66498742336049359281422377),(1709,119988322805682997972582406),(1720,1031445275242299525),(1721,100067705274396),(1724,12544200349672429264915),(1725,102762089264516544363667481),(1726,27984830484),(1727,208915598860396),(1728,17181941965),(1744,1026937273473998869),(1746,4612172453920750567456),(1750,169330495365149),(1757,25502392397),(1760,1441187617906696217),(1761,1387137825308483604),(1777,972865490979594373)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478316 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12b406a85b5149d 0xc441e6874512aa 0x25fc2df887a8207 0x40c20180d581aa) (w 0x3241e6874512aa 0x74c08d809b0622 0x25419a80130886 0x255441a80d4812b)) (q (w 0x13b43a284d9002a 0x3242dd83cd01a2 0x1ac0a082f50622 0x110c0e980d3012a) (w 0x7cc0fc83350026 0x15dc4bf40958086 0x140c6b888ea81a3 0x8a41a888ef09ea))) (q (q (w 0x1ac04d88ee81ab 0x10c06980d50282 0x25444f88f310d2 0x4c0fc84430236) (w 0x1982035c33503f6 0x227c2f580ad0766 0x1ac19a81fb0026 0x32405683b2812b)) (q (w 0x8cc00a851b19de 0x26e03583350026 0x34e172830b0029 0x42c56e83110ac1) (w 0x34c04a81d30136 0x4e4f6801300d6 0x1ae18e822b0279 0x4e00984df1bc5)))) (q (q (q (w 0x1ca431480f50ff9 0x76c3e8822712c2 0x369432d835103de 0x21ec43985bf0a06) (w 0x1e0204ac31110ca 0xd041a1801313c6 0x196c01387d08027 0x16a013c5bf0a06)) (q (w 0x16fc04c405b92aa 0xafc241860c8133 0x26e10e82df05ce 0x13ac359855d0772) (w 0x1ca438d84f301ea 0xf340db80990fa2 0x16c3a287ab078a 0x16fc188882f0fbe))) (q (q (w 0x4fc4604099907e 0x324c1a640d39256 0x232408082290f72 0x24c443d8939107e) (w 0x40e08c88f281ab 0x42085c5190021 0x8a4030410d8a36 0x42092c63b0233)) (q (w 0x1c6427b412b8356 0x21c160845b0e4a 0x21e1868abd12fe 0x2b401a81df0629) (w 0x5c40e4852a8263 0x27f41f686d50f1e 0x78426680fb060a 0x5360d880108287))))) (q (q (q (q (w 0x1ba0a7c0f91b85 0xd6205cc0f30172 0x16242ef40f393da 0x5c4f385490b7e) (w 0x21dc18b83c9038a 0x269c6d688ad01e6 0x2f643a2878f0f56 0x204448182b308a2)) (q (w 0x79c1ac892d0a16 0x7641e340f391de 0x1ba0a8c297051a 0x20da0a9c041056a) (w 0x1d146e0816193c6 0x5c60a98873125a 0x29145f584e70ae1 0x1c0c3a189690c16))) (q (q (w 0x2db43a486ef0e8e 0xd9426a80d28303 0x1c3c0c0803318b6 0x33e424a84330d5e) (w 0x1c541df831f14ba 0x13e46dd83851afe 0x23ec2df896f0cb6 0x20dc5b6874312d2)) (q (w 0x21cc496817113c6 0x22a419988c102a6 0x20244f188370102 0x54c439892d11f6) (w 0x24c41e0892c8067 0xce020803300de 0x20240408c1d1605 0x22a4020892d11f6)))) (q (q (q (w 0x54c4398033002e 0xa82019c92d02c2 0x193421684750a02 0x1e005800709ca) (w 0x20ba005c0e111b5 0x32cc008802b0026 0x301c48540d38622 0x166c68f8c7d098a)) (q (w 0x25744bf886b1206 0x3861f083e512aa 0x25241bf80d306b9 0x10403780e10e8a) (w 0x262c4ac828281a7 0x169415f87130e2e 0x16e430685a90b4e 0x2b428085910aa2))) (q (q (w 0xaec2e0858281c3 0x2f0c1f84153857a 0x131c4c5849b000e 0x8542e5814702d2) (w 0x89c0a98211053a 0x2b401580030012 0x1d541888cb30f1e 0xe1c1c4821d0d9e)) (q (w 0x160c21582a48007 0x10a43848a2f02a6 0xafc2d4860c800f 0x154c24681790b72) (w 0x21401784a30942 0x1c2451780070212 0x10bc21486b101c2 0x25dc1888cb3079a)))))) (q (q (q (q (q (w 0x94c39287190e4e 0xe1c1c483b9043a 0x24fc2b58144800f 0x8bc1148695012a) (w 0x3840208003000e 0x32cc21784290d62 0x1c9c4bb871f0f56 0x1f2c01287250e32)) (q (w 0xee410e825312b2 0x34c1e683870712 0xe18880330192 0x33bc69e80130039) (w 0xc3418c7b1b02 0xcc1888cb30022 0x104037835d0192 0xee410e400386fa))) (q (q (w 0xe24001895504a6 0x34c4a4837f070e 0x14a001c0330192 0x26403286831a86) (w 0xdfc1ae8013000f 0x324019802b077e 0x1a004c04100de 0x24e2003c02b077e)) (q (w 0x32404a893f086a 0xd740098006805f 0x36b4008804100de 0xc019874512aa) (w 0x8fc56e40078192 0xba009c683196a 0x1bc009809502aa 0x4e01980c90082)))) (q (q (q (w 0x253c2a381dd0b1d 0x97c26280af0542 0x2640328683139a 0x164413184310026) (w 0xddc00381bd00a2 0x1a7402d86fb0012 0x4411386e10d22 0x25fc07a834904a6)) (q (w 0x25743ca8dad09e6 0x1d143a586f312aa 0xac1df80030e86 0x324069804100de) (w 0x6ec02440038066 0x26341806e800f 0xcc020845500dd 0x2a7401940138056))) (q (q (w 0x12944eb402f8056 0xbe017802b0066 0xbc0158c6f0065 0x24fc015803307ee) (w 0xc5c0778b72805f 0x126020806f009e 0x1040378b7d009d 0xac256803280a3)) (q (w 0x16d465440538092 0x196020806f009e 0x93c17f82210ac1 0x6404980650496) (w 0x7b41a083430502 0x57c28f801d09ea 0x34401580330a32 0x3e400881ed00a6))))) (q (q (q (q (w 0x1bc027835d00a2 0x25845b640198082 0x104037804f0fa2 0x282c27a8c76803b) (w 0xcc0248019003a 0x240c04040198056 0xfdc019401d9022 0x6601780190056)) (q (w 0x104037801d009d 0xdea00cc019005e 0x4c00c401d8502 0x1bc3418cb48027) (w 0x4c07f80130036 0xfec0dd85688033 0xd0c3d7802f8b32 0x6dc090882b0682))) (q (q (w 0x15bc3a281a9079a 0x26441787df062e 0x1260098019107e 0x90c1a181130f5d) (w 0x2641a080491046 0x15d2027c0130032 0xdd40c4838103aa 0xee4106820f06e2)) (q (w 0x1bcc4b0868d036a 0x1f143e8810901ee 0x127c32081ff0602 0x140c024804f06ba) (w 0x1a441787df0132 0x4c00c883f077e 0x1bdc01880a08093 0x3641a583490d96)))) (q (q (q (w 0xc600989610e52 0xb5417985191539 0x208c2cd8243035e 0x12401983bf0656) (w 0x195a027c0130032 0x1904024803305d2 0x4c00c883f06ba 0xdd400f82a280a3)) (q (w 0x89438480dd01be 0xd2c1a484291ab6 0x6d41dc80d91776 0x1f4437989610e52) (w 0x190402780510f8a 0x20fc41787df06ba 0x59a00fc0130032 0xd0c19680070b36))) (q (q (w 0x7c1b6834100be 0x20fc1df80690656 0x12401980130032 0x8dc1a1832c800f) (w 0x7e024803314a2 0x178c002858b0a75 0xcc00c883f003e 0x6c03780070092)) (q (w 0x142f1401f8026 0x6c03785890b36 0x1c0098019107e 0x464271401b803e) (w 0x1c00d835d0c82 0x6441f80490066 0x2a82003c9e30026 0x296c00140198486))))))) (q (q (q (q (q (q (w 0x1582001c0ad068e 0x18a43e58311004a 0x6e1a489590e8e 0x10a00fc03311d5) (w 0xcc64840259a1e 0x13e124834e8093 0x11c2021c3310085 0x8ec16840518c42)) (q (w 0x17e1e181e280a7 0x7a2000c02b0001 0x2b40e340658992 0x206315821e80d3) (w 0x132042c35b0731 0x1a1c037404d8c8e 0x2661d6806e812b 0x1ba050c3a700dd))) (q (q (w 0xebc03740af8a82 0x34e1d8806e81a3 0x1ba06cc3b700dd 0x14fc03740df876a) (w 0x3d6207806e81c3 0x1ba07bc67d00dd 0x1a0403740f98cfe 0x42633285f880df)) (q (w 0x151208cc66504e5 0x63400841478cca 0x5560ce801082a7 0x420b0c18b0021) (w 0x67c00841678342 0x5c60c7801082d3 0x420bcc51f0021 0x4540084097812e)))) (q (q (q (w 0x45e08b8010822b 0x42087c10f0021 0x7ec00841818a42 0x6260fc80108307) (w 0x420c5c1fd0021 0x66c008418d8346 0x49e0938010831f 0x42094c1290021)) (q (w 0x24c008411b8236 0x6660d280108127 0x42048c0910021 0x7cc008419b83ea) (w 0x67e0d68010833b 0x149a008c1a70021 0xce411a41938326 0x22dc02b82e08343))) (q (q (w 0xccc29988e30ff2 0xe4438382888347 0x112c09c87d10726 0x182a09cc25d0b16) (w 0x1c1c3778287023a 0x1de43ba89690f36 0x47612e858b0ede 0x4746bc81391535)) (q (w 0x2d4c28e8333116e 0x2c6c47985bf0a06 0x14cc26688e30ff2 0x4e600b82c70346) (w 0x9743808969130d 0xce408987a6834b 0xa1c11088ef066e 0x22dc12e813f034a))))) (q (q (q (q (w 0x4e454088ed0666 0x14cc00b82c70b16 0x49c08a87a68227 0x4540d08354822b) (w 0x32ec58d88f30002 0x68c0898869066e 0xbb447640018a66 0x419b811509c2)) (q (w 0xccc29988b7077a 0x4036889e8003 0x4565de882c8227 0x44e47785990225) (w 0x444f897b0229 0x7a000c11311e6 0x172a000c0010b1a 0x4fc29a838b010a))) (q (q (w 0x2d22042c73f12d2 0x132c04284b50bba 0x1cfc056813f0a6a 0x1d42444085934a) (w 0x23ba03ac423083a 0x42c25440018002 0x67c148837a8227 0x4e6048819e822b)) (q (w 0x2c204cc09901f1 0xca068c0d301a2 0x86c2c241a18056 0x8220d1c0ad03be) (w 0xd943a882e30df2 0x1ca439a83f1069a 0x14b40348783144e 0x404245813f0102)))) (q (q (q (w 0x29c422982d880d3 0x19c49886ab0916 0x88401480bf13fe 0x24fc395834d02d6) (w 0x29ac396895d12aa 0xa609f85cb0e66 0x11a423080d70471 0x4c0644067811e)) (q (w 0xcb426d80c28103 0x7c0af83370672 0x7e04083bf0056 0x360413f810d0af1) (w 0x20ea015c65f0cc2 0x1522040c01f13da 0x236c040887700ba 0xccc19a883b118a))) (q (q (w 0x21da00fc017003e 0x694143405d99b6 0x240449a825d027e 0x42040c58909aa) (w 0x29e40c181730fd6 0x21dc18680811076 0x33941108039007e 0x231467a878106aa)) (q (w 0xce419b8a01142e 0x23bc34480170666 0x36040c9403f803e 0x329c477408f8cc2) (w 0x11f40b7808f003e 0x7c4778689002e 0x336c49a403f807e 0x13343bb848b011f)))))) (q (q (q (q (q (w 0x33940968127125a 0xcdc19c883b0f02 0x16fc00f88ef0172 0x2fe00b803f127e) (w 0x182c2f280950c65 0x30e26d853b0b16 0x2a0427080730129 0x30c496839f126a)) (q (w 0x1a9437780b71076 0x20441c287cb0f9a 0x16fc00f88ef1206 0x5c05f8877061a) (w 0x24d2061c03f127e 0x2dc270883b1842 0x1f3c39f86a50f2a 0x1cc20b87c50f96))) (q (q (w 0x23bc48188110c76 0x21dc00b85bf003e 0x1ce01f893f017e 0x20408e82210825) (w 0xccc291848b118a 0x2404540883b126a 0x18cc31884c5016e 0x24b42818073012a)) (q (w 0xc342df89031022 0x24fc00b80bf10ee 0x7e00f88ef007e 0xd5419b83a518dd) (w 0x30c00f833900fe 0xfe0c580b0803f 0x66c0c582c3018d 0x54c008407387d2)))) (q (q (q (w 0x206049878080ff 0x2de0bc80970299 0x79402a81311075 0x1e3c3eb8a790de6) (w 0x35f449a871f0daa 0x2b4661834b028a 0x191c00f88ad020e 0x1562828633098a)) (q (w 0xc6205fc0651849 0x330c49a40c384ba 0x32bc4968a790056 0x197c13f82410af2) (w 0x18ba063c01f115a 0x7c456809f082a 0x26402a88da81af 0x4d406b88c50676))) (q (q (w 0x13346be86d5006a 0x24b4330802b09da 0x9042bc8caf1b42 0x31c41d865f04fe) (w 0x115a015c01f115a 0x27c0808aeb04ba 0x7c45688771076 0x1a8c06184d6806b)) (q (w 0x7c456814f0e4a 0x1540c0866080ab 0x20ec56e8035125a 0x21dc186801f115a) (w 0x115c04f892c806b 0x7c45684ff09ae 0xac53f803500ab 0x236c2458086806b))))) (q (q (q (q (w 0xa64540833b126a 0x25dc3518b2f173a 0x1dec393872514d6 0x22b448188110202) (w 0x162431984c5003e 0x136c49640878c62 0xd44628633010e 0xac56e865f0b6a)) (q (w 0x7c4568a7f1076 0x40405f402b90ee 0x21e05080f6806b 0x24b2015ccbb0055) (w 0xabc1bd4099940a 0x5c409c819f0166 0x2fe2d784e8813f 0x2d2015c6890055))) (q (q (w 0x2400f88ad0026 0xae01588ef0082 0x2d606982c307b9 0x30e0d4856f0e89) (w 0x4ac0a681530101 0x39c08d87808103 0x35e0b08114818f 0x43608b81290f01)) (q (w 0x2bc49a41158102 0xf6c46282c3090a 0x24fc00f88ad07d2 0x20ec05080f90056) (w 0xf5a08ec09503ee 0x21c08e819b0176 0x21e04a892d0142 0xf741ec80d30585)))) (q (q (q (w 0x20ea05dc0950306 0x1f4439480bb120a 0x22b404388db1416 0x24fc4968503003e) (w 0x23ba043c8ef0056 0x8842ed40bb8636 0xb0c1eb40d38b6a 0x29e45de883a823b)) (q (w 0x7c45685d5126a 0xac49f8087125a 0x4b612d8148824f 0x24fc31d826f0085) (w 0xdf419d88c50056 0x1e04087807e8263 0xadc03881510456 0x2cc048813110ee))) (q (q (w 0x1c60c1833b079e 0x67c08d810f0291 0xdec12d82910022 0x60c1ea82c302c2) (w 0x2312038c02b00e2 0xc0406d80ef15c6 0x7c45689031022 0x24d426c802b127e)) (q (w 0x60c03888db0baa 0xac49f892d0a06 0x18ec13784e080e3 0x20ec4628485126a) (w 0xac49f801f115a 0x2314242893500ba 0xac49f837d0742 0x22b4038883b125a)))))))) (q (q (q (q (q (q (q (w 0x19c096405d803e 0x5c40a985250572 0x19e048814d0022 0x10fc06282250af9) (w 0x1e8c3ce872912ba 0x29e26680a680ff 0x102403f805109c1 0x1ec053821d0ea6)) (q (w 0x96416188770366 0x2314242893507aa 0xac49f863b1022 0x133400f88ad1b42) (w 0x17449680711076 0x34c12540518676 0x5041bd8155027a 0xf4c0c5819b0162))) (q (q (w 0xc041ae805107a2 0x49c038883b1b42 0x140c477801f115a 0xac49f8087125a) (w 0x15e40b0801c80a3 0x45408581790586 0x7602888ef07b6 0x1e0425680470279)) (q (w 0xd0c0b48155031e 0xb0c058814106f6 0xd0400e818b0336 0x7602888ef0142) (w 0x11e028802511dd 0x119202ec0b511dd 0x3d409f84f50382 0x72c2bc89350256)))) (q (q (q (w 0x3dc07c80e1015e 0x24fc00f88ad016e 0x7446d80510056 0xf6c12c88770586) (w 0xb4046407191de 0x18c5d186b50516 0x29b467c855b08da 0x25644b486a30f96)) (q (w 0x13e438f87270e4a 0x3bc180834b0a0e 0x21dc02a81b300e2 0xf6c17f82590586) (w 0x20441f488c500ba 0x236c47780ad1206 0x24fc00f88ad003a 0x76023883b0056))) (q (q (w 0x62c0cd80d10239 0x20ea00ec8ef003a 0x25400e402d8172 0xde4008401d91de) (w 0x17647780b30122 0x24d404489f5140d 0x307c27a806389f2 0x20441f488c501b6)) (q (w 0x7402888ef1206 0xac49f801f115a 0x2ec46d80471076 0xb0c05983d6808f) (w 0x23bc023818b0336 0x884155813c80e3 0x5e40cc81ff0af2 0x7c45684f50216))))) (q (q (q (q (w 0x1ee028802b127e 0x62c0cd80b10586 0x1c446d88ef008e 0x36c60f806280ff) (w 0x240c4088073118a 0xac49f801f115a 0x60c41d801d00a2 0x1c446d88ef008e)) (q (w 0xb0c1ea404780fe 0xa0402e837b02c2 0x14405b810b0af2 0xd0408a405d91de) (w 0xd04086805100ba 0x63c673405d80a2 0x2c40a0837b02d2 0x1741e8818b0336))) (q (q (w 0x176023805111de 0x7ac1ba8a2d0d25 0x8940d1800d090e 0x38c1be82c510ee) (w 0x1ca43ca821b020a 0x3f42d086f3134a 0x1f143e887cf01e2 0x282c18081ff0af2)) (q (w 0x240c40884f50216 0x236c00e863b015a 0x24fc00f88ad00ba 0x23bc012883b0056) (w 0x10dc256400d80a2 0x24c49a8c1f118a 0x2dc006814d140e 0x20ec02e88db003a)))) (q (q (q (w 0x3602888ef004a 0x13e4044833d1189 0x4a41a583010f02 0x240c00680ef022e) (w 0x17446d801d00a2 0xac49f801f115a 0x17403d88da801b 0x66c058804707a6)) (q (w 0x76477800d0316 0xa9c3e581750495 0x6341a5878112b2 0x22b407781170252) (w 0x144015893f003e 0x11c1e9805d11b6 0x340c5819b0162 0x14400e8ce711de))) (q (q (w 0x21dc0bd8066801b 0x36406f80c30162 0x24fc481881106fa 0xcc00f88ad0056) (w 0x13643f5401d801a 0x44067817d02e6 0xae2023c09100ce 0x58429280b10282)) (q (w 0xea4292405182e2 0x176008846b0126 0x1bc127803902b9 0x14405882f105d6) (w 0x59c0b08153008e 0x1740b8852508d2 0x1740a987810676 0x20ec015801d0102)))))) (q (q (q (q (q (w 0x3400f88ad0026 0x20ec1a080c70682 0x7c456800d0026 0x1dc0908876803b) (w 0x1bcc4b0817d036a 0x1f143e880ef09be 0x236c320849f0602 0x20440198503003a)) (q (w 0x20ec015893f1206 0x7c456800d0026 0x12ac1fc8780803b 0xcec06540338296) (w 0x15e414081770066 0x1f408980b70682 0x4c41d801d09ba 0xce00f88ad001a))) (q (q (w 0x10a406e87091825 0xee40058bbb044a 0x1bcc4b08031036a 0x15e43e287d10b42) (w 0x5e4505830103fe 0x34481881109ea 0x190400f88ad092e 0x2e015893f11b6)) (q (w 0x5f4005841b095d 0x1374089803313ce 0x4c41d801d00fa 0x7600f88ad001a) (w 0x21dc08f84dd0951 0x1e040b4815500d6 0xd04063837b0686 0x74c01580df0282)))) (q (q (q (w 0x740c4819d0162 0x22b400680131076 0x180443b4031803e 0x6d41e6812105fe) (w 0x1f4411086f312c2 0x140c24f81ff0f8a 0x4c41d89031022 0x22b400e81d3001a)) (q (w 0xc446d8641003e 0x12a200ec02b127e 0x1f426e81130016 0x20ec018801d125a) (w 0x7c456800d0026 0xd42005c00d0082 0x2c28180b915ba 0x7c456802b127e))) (q (q (w 0xa006c92d11de 0x240c408805b0e5a 0x22b4462802b127e 0x2c006892d003e) (w 0x6c4f68adc8007 0x24fc00589031022 0x23bc00f88ad0056 0xe4628003004a)) (q (w 0x154186823d09ad 0x20ec5de892d10ee 0xac49f801f115a 0x2ef44968095061e) (w 0xc41d801311de 0x22b4015893f0016 0x21da006c8c5003e 0x6e015893f024a))))) (q (q (q (q (w 0x760158d33127d 0x6e00f801b1159 0x24fc4968bbd0059 0x75c00f88ad0056) (w 0xb6005800d0036 0x144c26880851269 0x9dc00f88ad0a1a 0x1794620808e8063)) (q (w 0x743e289a50062 0x6c01680031076 0x3431d88c50016 0x24fa001c02b127e) (w 0x22b443b802b004e 0x12006c00b003e 0xac49f89e70b12 0x4c41d88770016))) (q (q (w 0x31d2002c01f115a 0x23bc006892d012a 0x1acc04d4005800a 0x1ca438d84f309d6) (w 0xee40a287d10966 0x16fc164865b1292 0x81c477848b098e 0x1df43d5883b001e)) (q (w 0x140c02d8bbd0e8a 0x2c05689031022 0x7c456802b127e 0x12001c0050006) (w 0xe001892d140a 0x21dc015893f024a 0x16005801f115a 0x2e41d8bbd0131)))) (q (q (q (w 0x24fc02088ef0172 0xc00f88ad0056 0x20440c34003800a 0x24fc001887711de) (w 0x240c00f88ad0056 0x3604a8a7e800b 0x20ec5de8c751259 0x7c4568095001a)) (q (w 0x36002802b127e 0x140128afd1259 0x7c456800d0c76 0x16001802b127e) (w 0x1ca400289e91075 0x22b40068b590fa2 0xc015893f003e 0x3cc2638206800b))) (q (q (w 0xc502892d020e 0x20ec002802b127e 0x7c45688ef0026 0xc05c80048007) (w 0x7c45680050016 0x4aa001c02b127e 0x3bc0bf819509ea 0x25bc1a583730cb2)) (q (w 0x1632089550e3a 0xfa005c15906d5 0x254318400d8336 0x4e0aa837a801f) (w 0x42200dc06d10f5 0x13a405f82db05f2 0x7e0518938803b 0x230a012c049172d))))))) (q (q (q (q (q (q (w 0x5041bd40279882 0x50417e402b8162 0xc60208000805b 0xce1d083d11aa9) (w 0xb0a01cc161033d 0x4c125403f81ae 0xb0c05980b10282 0xa009c19b0316)) (q (w 0x1664001404184d2 0x1262ce8002808f 0xa028c3f70005 0x91c001405587ea) (w 0x18e2b6800280b7 0xa035c2450005 0x15a4001406d87f6 0x1c613e800280df))) (q (q (w 0xa039cc6b0005 0x10140014077969a 0x1f669b800280f7 0xa03fc2d30005) (w 0x16c4001408194ee 0x13e0278002810b 0xa043c0a90005 0x1140014089893a)) (q (w 0x2362398002808b 0xa047c9e30005 0x173400140998646 0x2862c680028137) (w 0xa051c0c10005 0xb34001405380a6 0x2a61678002814f 0xa057c2430005)))) (q (q (q (w 0x3ac00140b18376 0x17e02f8002816b 0xa003c0070005 0xbc00140198032) (w 0xbe0b8819e8007 0x322030c63b00c1 0x2de0008007800e 0x24044ab85550f89)) (q (w 0x232460f89388173 0x103410c80888177 0x240400e40bf9202 0x66c059802a803b) (w 0x7405f402b8316 0x15602a8062803b 0xcdc19c807b0371 0x234292406380e6))) (q (q (w 0x4ec059803e80e7 0x5603f8014807f 0x1ee03680b100dd 0x222046c53b0975) (w 0x2e40b285b50442 0x2304498808d06ba 0x1ec29d88fb1012 0x6425c40899202)) (q (w 0xd0c1a081b907d6 0x10f431a40b19202 0x240400c8259015e 0x4040b680ba8033) (w 0x2404026803a8173 0x20a441787df1046 0x6400e80b9107e 0x1ec04480b106ba))))) (q (q (q (q (w 0x6605b80c91202 0x21c02f84110c69 0x24c403082210077 0x2dc06489010a76) (w 0x82c02c8068809b 0x27941cd8501069a 0xd403282ef0052 0x2ef44648939185e)) (q (w 0x9dc06480ad0202 0xa64808635098a 0x1dc01481f1107d 0x2b1c06a4029809a) (w 0x4944114035977a 0xa400e8035107e 0x32429d8019009a 0x10c05b8901001e))) (q (q (w 0xfac0254019816e 0xcdc31a833902ae 0x76051890108f2 0x40c04e8a5f06cd) (w 0x5c051801d0002 0x662a4853b0032 0x2a1a014c9010075 0x290c04d808b0bf6)) (q (w 0x1f2c2ee85e10436 0x102c37989a50d46 0x141c38f872512b2 0xd740ff834909f2) (w 0x24c44958873011a 0x32405688fb1012 0x18c404a80410a76 0x88403b8635098a)))) (q (q (q (w 0x240403d80190052 0x175441c4035816e 0xd32025ccab0077 0x24e408080830e3e) (w 0xd740258647107e 0x25406480350676 0x1dc02189010c62 0x2dc00c80290442)) (q (w 0x14ec0308930806b 0x17545de88388097 0x16619d8018809b 0x191c4bf80830e3d) (w 0x6c49c805906ba 0x88401a804b009a 0x32402180770052 0x240431880950082))) (q (q (w 0xcb2014c0b70032 0x74000833d0672 0xa400c85490146 0x18c200ec47f0033) (w 0x6400e80310012 0x1ac02a40099202 0xb200cc0af0092 0x66c00680b30586)) (q (w 0xf4095401d8316 0xb12014c171005e 0x16b4133812f001a 0x12412c80af051e) (w 0x16c031806e805b 0x3054004402f8092 0x45c02983ea8063 0x58c05a810b0252)))))) (q (q (q (q (q (w 0x240288047042e 0x21400c8074806b 0x11c02884db006a 0xd7400287d68033) (w 0x16d41be80b3019a 0x2bc05482c50b5a 0x2431d8047005a 0x4ac04982d6800b)) (q (w 0x12242134035833e 0x2ac036803700fe 0xde0728b650266 0x21cc43280770221) (w 0xcec0648019000a 0x21cc080816d06ba 0x6406480051046 0x7442768072800b))) (q (q (w 0x1741bd815b052a 0xf6161803f02c2 0xfe4148c3b1181 0xf5401e835d014a) (w 0x18ec00c804709aa 0x24c1f540418012 0x10e095814d02a6 0xe2022c09f0089)) (q (w 0x1141c68147012e 0x12f201cc0430132 0x268c0b08171028e 0x12f401c84be8087) (w 0xd61bd825b006a 0x1e201bc047006d 0x51c0e7807f0156 0xdc25e84ed0a4a)))) (q (q (q (w 0x11c021803500ba 0x1e40c240358032 0x54c0b8809300a6 0xde033812b029a) (w 0x4ca014c0e70051 0x26401480150686 0x5600c8047006e 0x2b84292807b0751)) (q (w 0xd410b803d002a 0x560048019008e 0x52014c031007d 0xa41ae82770082) (w 0x560648019000a 0x230c3eb895d1555 0x9bc06688291182 0xdf403b80090c76))) (q (q (w 0x1400c80c9002a 0xaa41568080802b 0xa1407482708063 0x4ca01ac00907aa) (w 0xc401a80110006 0xe03b83d5067e 0x53427780ed0321 0x1ec09940118022)) (q (w 0xeac0488011067e 0x5400183a1025e 0x64023800504ee 0x26944188026800b) (w 0xd744ab87c512d2 0xeec09e81550056 0x2a414985b504aa 0xb0c31d8047015e))))) (q (q (q (q (w 0x2403b85e50336 0x5605e88728023 0x29c08c82010039 0x504038817102aa) (w 0xa41ae80130056 0x3400c8011002a 0x1162008c00900ee 0x1f141a48cf91ab6)) (q (w 0x23ec49581370e3e 0x242c5863b1012 0x5661d803a8027 0x4c09b871f1a05) (w 0x162c00a88371256 0xcec12a835d1296 0xb409780090016 0x62c0cd80770022))) (q (q (w 0x1600c80c9000a 0x232402b80771271 0x64498890b1032 0x460048005107e) (w 0x292427a8bc51af5 0x24e41be80330916 0xb400d80770006 0x32402380110c62)) (q (w 0x14498883f099a 0x82001c0090032 0x4d4135833f00f6 0x122c4648c87025e) (w 0x1dc49c853500ae 0xc0e9818b001a 0x20fc49884cd0202 0x6400288191216)))) (q (q (q (w 0x2406480ad008e 0x10ec0bc829e8007 0x136c04280750872 0x24aa002c04700a2) (w 0x3104008c839177a 0x16fc32a87c5134a 0x1dc10b80050bca 0x2400180c90c76)) (q (w 0x13c697807c8027 0x56194833f0042 0x3241be83031491 0x541ea40198012) (w 0x24c402b88c9067a 0x20640238279000a 0x1dc49c890b107e 0x48c6aa40158012))) (q (q (w 0x5443d833b0192 0x6424581010996 0x242c40c80571192 0x11c13c80051262) (w 0x20fc06480771272 0x2baa00ac0090026 0x21ec114830d0b16 0x34005825504ce)) (q (w 0x232400c80150336 0x14498810100ae 0x20fc03b82791272 0xc00988191216) (w 0x3c00480c9008e 0xe5454d4003808e 0x35cc011800908ee 0x11c0078017005e))))))))) (q (q (q (w 0x9402b89388017 0x2c40c890b107e 0x1400783331ae6 0x11c001807704f2) (w 0x212001c08f0012 0x9ec41b4005940a 0x284023800f1986 0xc05080770022)) (q (w 0x24ac0a188388017 0x16fc3e289a51882 0x1431d85e5070a 0x65c03b8279001e) (w 0x11c001850b0016 0x7c00740058012 0x14140f0804700ee 0x20fc050893101f6))) (q (q (w 0x28040478003000a 0x60008003808e 0x1e00b8005800e 0xcd404e8a5f1055) (w 0x68400380050666 0x1605080030002 0x405081a101fd 0x400281028003)) (q (w 0x4780030142 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h48 h50 h56 h58 h64 h89 h92 h94 h100 h122 h123 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478316 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3914,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z807 u112 112),Z1757,(R u56 Z2869 56)⟩,⟨⟨Z263,Z4000,Z263,Z263⟩,Z980,Z2011,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z456,Z4088,Z456,Z456⟩,Z1184,(R u48 Z2340 48),Z3508⟩,⟨Z602,Z1555,(R (R Z2642 u113 113) u123 123),Z3722⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3939,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z864,(R u100 Z1867 100),(R u57 Z3010 57)⟩,⟨⟨(R u7 Z314 7),Z4020,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1044 u5 5),(R Z2142 u58 58),Z3333⟩,⟨⟨Z480,Z4123,Z480,Z480⟩,Z1213,Z2374,Z3564⟩,⟨Z687,Z1580,Z2700,Z3789⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3959,(R u65 Z68 65),(R u65 Z68 65)⟩,Z902,(R u101 Z1898 101),(R u57 Z3112 57)⟩,⟨⟨(R u7 Z340 7),Z4041,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1102 u30 30),(R Z2221 u123 123),Z3390⟩,⟨⟨Z509,(R Z4157 u50 50),Z509,Z509⟩,(R u121 (R u89 Z1279 89) 121),Z2427,Z3613⟩,⟨(R u7 Z722 7),Z1614,(R u56 Z2769 56),Z3868⟩⟩,⟨⟨⟨Z155,Z3980,Z155,Z155⟩,Z932,(R u101 Z1933 101),(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨⟨(R u1 Z398 1),Z4064,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1145 7),(R u37 Z2285 37),Z3445⟩,⟨Z547,(R (R Z1363 u25 25) u28 28),(R u57 Z2503 57),Z3661⟩,⟨(R u48 Z771 48),(R u37 (R u1 Z1666 1) 37),(R u56 Z2808 56),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3921,(R u1 Z15 1),(R u1 Z15 1)⟩,Z811,(R Z1787 u36 36),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R Z269 u5 5),Z4004,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z995 u28 28),(R (R Z2061 u112 112) u120 120),(R u124 Z3303 124)⟩,⟨⟨Z460,Z4094,Z460,Z460⟩,Z1193,(R u48 Z2344 48),Z3519⟩,⟨(R Z625 u5 5),Z1559,Z2647,Z3756⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3943,(R u1 Z38 1),(R u1 Z38 1)⟩,Z875,(R u37 Z1873 37),(R u57 Z3014 57)⟩,⟨⟨(R u71 Z319 71),Z4025,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1051,(R (R Z2166 u105 105) u122 122),Z3351⟩,⟨⟨Z484,Z4131,Z484,Z484⟩,Z1225,(R Z2378 u112 112),Z3570⟩,⟨Z700,Z1584,(R u37 Z2716 37),Z3826⟩⟩,⟨⟨⟨Z87,Z3963,Z87,Z87⟩,Z906,Z1905,(R u57 Z3123 57)⟩,⟨⟨(R u7 Z344 7),Z4048,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1114,Z2227,Z3413⟩,⟨Z519,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R u48 Z2437 48),Z3617⟩,⟨(R u71 Z742 71),(R (R Z1630 u30 30) u64 64),Z2788,Z3875⟩⟩,⟨⟨⟨Z179,Z3984,Z179,Z179⟩,Z952,(R u101 Z1939 101),Z3226⟩,⟨⟨(R u65 Z424 65),Z4069,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1151,(R u37 Z2294 37),Z3456⟩,⟨(R Z567 u28 28),(R u89 Z1381 89),(R (R Z2591 u113 113) u122 122),Z3668⟩,⟨Z775,(R u101 (R u65 Z1692 65) 101),(R u56 Z2815 56),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3927 u50 50),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u1 Z823 1),(R u100 Z1846 100),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z287,Z4009,Z287,Z287⟩,Z1019,(R u57 Z2076 57),Z3319⟩,⟨⟨Z469,Z4102,Z469,Z469⟩,(R u56 Z1197 56),Z2348,Z3525⟩,⟨(R Z651 u69 69),Z1564,Z2677,Z3760⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3947,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z887 u50 50),(R u37 Z1885 37),(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124)⟩,⟨⟨(R u71 Z327 71),Z4032,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1064,Z2170,Z3373⟩,⟨⟨Z488,Z4138,Z488,Z488⟩,(R Z1234 u120 120),(R u48 Z2383 48),Z3577⟩,⟨(R Z704 u94 94),Z1589,(R u101 Z2742 101),Z3832⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3967,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z910,(R u37 Z1909 37),Z3166⟩,⟨⟨(R u71 Z367 71),Z4052,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1126 u94 94),(R u124 Z2252 124),Z3427⟩,⟨Z529,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u48 Z2450 48),Z3632⟩,⟨Z754,Z1642,Z2799,Z3879⟩⟩,⟨⟨⟨Z184,Z3989,Z184,Z184⟩,Z966,(R u37 (R u7 Z1962 7) 37),(R Z3233 u64 64)⟩,⟨⟨Z443,Z4074,Z443,Z443⟩,(R u71 Z1165 71),(R u101 Z2317 101),Z3481⟩,⟨(R Z572 u28 28),(R (R Z1469 u25 25) u30 30),Z2606,Z3708⟩,⟨Z779,(R (R Z1735 u36 36) u50 50),Z2843,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3935,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u65 Z840 65),(R u100 Z1859 100),(R u57 Z2923 57)⟩,⟨⟨(R u7 Z303 7),Z4016,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1025,Z2124,Z3324⟩,⟨⟨Z476,Z4117,Z476,Z476⟩,(R u56 Z1201 56),Z2362,Z3531⟩,⟨(R Z678 u30 30),Z1569,(R u124 (R u100 Z2687 100) 124),Z3764⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3952,(R u65 Z64 65),(R u65 Z64 65)⟩,Z895,(R u101 Z1891 101),(R u124 (R (R Z3104 u92 92) u122 122) 124)⟩,⟨⟨(R u71 Z332 71),Z4036,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1083,Z2195,Z3384⟩,⟨⟨Z496,Z4145,Z496,Z496⟩,(R u121 (R u89 Z1271 89) 121),(R u48 Z2392 48),Z3591⟩,⟨(R u7 Z714 7),Z1600,(R u56 Z2757 56),Z3841⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3974 u50 50),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z922,(R u37 Z1913 37),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z387,Z4057,Z387,Z387⟩,(R u7 Z1135 7),(R u124 Z2259 124),Z3436⟩,⟨Z541,Z1358,(R (R u48 Z2459 48) u64 64),Z3644⟩,⟨(R u48 Z765 48),(R (R Z1655 u92 92) u94 94),(R Z2803 u120 120),Z3883⟩⟩,⟨⟨⟨Z188,Z3994,Z188,Z188⟩,Z971,(R u101 (R u71 Z1988 71) 101),Z3245⟩,⟨⟨Z452,Z4084,Z452,Z452⟩,(R u71 Z1174 71),(R u48 Z2332 48),Z3498⟩,⟨(R Z596 u92 92),(R u89 Z1485 89),Z2617,Z3715⟩,⟨Z795,(R u100 Z1753 100),(R Z2856 u120 120),Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3918,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z808 u112 112),Z1758,(R u56 Z2871 56)⟩,⟨⟨Z264,Z4001,Z264,Z264⟩,Z982,(R u56 (R u48 Z2025 48) 56),(R u124 Z3291 124)⟩,⟨⟨Z457,(R Z4091 u50 50),Z457,Z457⟩,Z1187,(R u48 Z2341 48),Z3510⟩,⟨Z605,Z1556,(R (R Z2644 u113 113) u123 123),Z3724⟩⟩,⟨⟨⟨Z35,Z3940,Z35,Z35⟩,Z865,(R u100 Z1868 100),(R u57 Z3011 57)⟩,⟨⟨(R u7 Z315 7),Z4021,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1046 u5 5),(R Z2143 u58 58),Z3335⟩,⟨⟨Z481,Z4128,Z481,Z481⟩,Z1219,Z2375,Z3566⟩,⟨Z689,Z1581,(R u37 Z2710 37),Z3792⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3960,(R u65 Z69 65),(R u65 Z69 65)⟩,Z903,(R u101 Z1899 101),(R u57 Z3116 57)⟩,⟨⟨(R u7 Z341 7),Z4042,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1103,(R (R Z2222 u105 105) u123 123),Z3395⟩,⟨⟨Z512,Z4160,Z512,Z512⟩,(R u121 (R u89 Z1280 89) 121),(R Z2430 u112 112),Z3614⟩,⟨(R u7 Z723 7),(R (R Z1627 u28 28) u30 30),Z2773,Z3870⟩⟩,⟨⟨⟨Z158,Z3981,Z158,Z158⟩,Z935,(R u101 Z1934 101),(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨(R Z410 u25 25),Z4065,(R Z410 u25 25),(R Z410 u25 25)⟩,(R u7 Z1146 7),(R u37 Z2287 37),Z3446⟩,⟨Z548,(R (R Z1364 u25 25) u28 28),Z2580,Z3663⟩,⟨Z772,(R u37 (R u1 Z1672 1) 37),(R u56 Z2810 56),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3922,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u1 Z814 1),(R Z1788 u36 36),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R Z270 u5 5),Z4006,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z996 u28 28),(R u57 Z2067 57),(R (R Z3314 u112 112) u120 120)⟩,⟨⟨Z461,Z4099,Z461,Z461⟩,Z1194,(R u48 Z2345 48),Z3521⟩,⟨Z628,Z1560,(R u56 Z2654 56),Z3757⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3944,(R u1 Z39 1),(R u1 Z39 1)⟩,Z876,(R u37 Z1876 37),(R u57 Z3015 57)⟩,⟨⟨(R u71 Z320 71),Z4026,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1053,(R (R Z2167 u105 105) u122 122),Z3352⟩,⟨⟨Z485,Z4132,Z485,Z485⟩,(R Z1230 u120 120),(R Z2379 u112 112),Z3572⟩,⟨(R Z701 u94 94),Z1585,(R u37 Z2719 37),Z3827⟩⟩,⟨⟨⟨Z88,Z3964,Z88,Z88⟩,Z907,(R u37 Z1906 37),(R u57 Z3124 57)⟩,⟨⟨Z360,Z4049,Z360,Z360⟩,Z1118,(R u48 Z2230 48),Z3415⟩,⟨Z523,(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R u48 Z2439 48),Z3618⟩,⟨(R u71 Z746 71),(R (R Z1631 u28 28) u64 64),Z2796,Z3876⟩⟩,⟨⟨⟨Z181,Z3985,Z181,Z181⟩,Z954,(R u101 Z1940 101),Z3230⟩,⟨⟨(R u89 (R u65 Z427 65) 89),Z4070,(R u89 (R u65 Z427 65) 89),(R u89 (R u65 Z427 65) 89)⟩,(R u71 Z1158 71),(R u37 Z2296 37),Z3458⟩,⟨(R Z569 u28 28),(R (R Z1392 u92 92) u123 123),(R (R Z2592 u113 113) u122 122),Z3670⟩,⟨(R u48 Z776 48),(R u101 (R u65 Z1698 65) 101),Z2817,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3928 u50 50),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u1 Z827 1),(R u100 Z1848 100),(R u57 Z2919 57)⟩,⟨⟨Z290,(R Z4011 u50 50),Z290,Z290⟩,(R Z1020 u92 92),(R u57 Z2080 57),Z3321⟩,⟨⟨Z470,Z4114,Z470,Z470⟩,(R u56 Z1198 56),Z2349,Z3527⟩,⟨Z652,Z1565,(R u124 (R u100 Z2681 100) 124),Z3761⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3949,(R u1 Z44 1),(R u1 Z44 1)⟩,Z891,(R u37 (R Z1888 u5 5) 37),(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124)⟩,⟨⟨(R u71 Z328 71),Z4033,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1072 u69 69),Z2191,Z3375⟩,⟨⟨Z490,Z4139,Z490,Z490⟩,(R u121 (R u89 Z1265 89) 121),(R u48 Z2385 48),Z3578⟩,⟨Z705,Z1592,(R (R Z2748 u113 113) u125 125),Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3970,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z911,(R u37 Z1910 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u71 Z368 71),Z4054,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1127 u94 94),Z2253,Z3432⟩,⟨Z535,(R u89 Z1322 89),(R u48 Z2453 48),Z3633⟩,⟨Z758,Z1652,(R Z2800 u120 120),Z3880⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3990,(R u100 Z185 100),(R u100 Z185 100)⟩,Z967,(R u37 (R u7 Z1971 7) 37),(R Z3234 u64 64)⟩,⟨⟨Z444,Z4077,Z444,Z444⟩,(R u71 Z1167 71),(R (R Z2325 u105 105) u125 125),Z3488⟩,⟨(R Z593 u92 92),(R (R Z1470 u25 25) u30 30),Z2610,Z3710⟩,⟨Z785,(R u100 Z1749 100),Z2847,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3936,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u89 (R u65 Z845 65) 89),(R u100 Z1860 100),(R u57 Z2924 57)⟩,⟨⟨(R u7 Z304 7),Z4017,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1028,(R Z2138 u58 58),Z3325⟩,⟨⟨Z477,(R Z4120 u50 50),Z477,Z477⟩,(R u56 Z1202 56),Z2365,Z3534⟩,⟨Z679,Z1571,(R u124 Z2688 124),Z3784⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3954 u50 50),(R u65 Z65 65),(R u65 Z65 65)⟩,Z897,(R u101 Z1892 101),(R u57 Z3106 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4037,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1097 u30 30),(R (R Z2217 u105 105) u123 123),Z3385⟩,⟨⟨Z499,Z4146,Z499,Z499⟩,(R u121 (R u89 Z1274 89) 121),Z2408,Z3594⟩,⟨(R u7 Z716 7),Z1603,Z2762,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3975,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z924,(R u37 Z1914 37),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u1 Z389 1),(R Z4059 u50 50),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1137 7),(R u124 (R u100 Z2263 100) 124),Z3437⟩,⟨Z543,Z1359,(R (R u48 Z2460 48) u64 64),Z3645⟩,⟨(R u48 Z768 48),(R Z1656 u94 94),(R Z2805 u120 120),Z3885⟩⟩,⟨⟨⟨Z247,Z3997,Z247,Z247⟩,Z973,(R u101 (R u71 Z1997 71) 101),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z453,Z4085,Z453,Z453⟩,(R u71 Z1175 71),(R u48 Z2333 48),Z3500⟩,⟨(R Z597 u92 92),(R (R Z1497 u94 94) u125 125),Z2618,Z3716⟩,⟨Z796,(R u100 Z1754 100),(R u56 Z2860 56),Z3910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3919,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z809 u112 112),Z1763,(R u56 Z2875 56)⟩,⟨⟨Z266,Z4002,Z266,Z266⟩,Z986,(R u48 Z2026 48),Z3294⟩,⟨⟨Z458,(R Z4092 u50 50),Z458,Z458⟩,(R u56 Z1189 56),(R u48 Z2342 48),Z3512⟩,⟨Z609,Z1557,(R Z2645 u123 123),Z3746⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3941,(R u1 Z36 1),(R u1 Z36 1)⟩,Z866,(R u100 Z1869 100),(R u57 Z3012 57)⟩,⟨⟨(R u7 Z316 7),Z4023,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1049 u5 5),Z2156,Z3337⟩,⟨⟨Z482,Z4129,Z482,Z482⟩,Z1220,(R Z2376 u112 112),Z3568⟩,⟨Z693,Z1582,(R u37 Z2712 37),Z3801⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3961,(R u65 Z70 65),(R u65 Z70 65)⟩,Z904,(R u101 Z1901 101),(R u57 Z3117 57)⟩,⟨⟨(R u7 Z342 7),(R Z4044 u50 50),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1105,Z2223,Z3397⟩,⟨⟨Z514,Z4161,Z514,Z514⟩,(R u89 Z1282 89),(R Z2432 u112 112),Z3615⟩,⟨(R u7 Z725 7),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2784,Z3873⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3982,(R Z163 u36 36),(R Z163 u36 36)⟩,Z940,(R u101 Z1936 101),Z3211⟩,⟨⟨(R u65 Z415 65),Z4066,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1148 7),(R u37 Z2290 37),Z3449⟩,⟨Z550,(R (R Z1365 u25 25) u28 28),(R (R Z2588 u113 113) u122 122),Z3665⟩,⟨(R u48 Z773 48),(R u37 (R u1 Z1677 1) 37),(R u56 Z2811 56),Z3899⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3923,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u1 Z817 1),(R u100 Z1799 100),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R Z272 u5 5),Z4007,(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z1017 u92 92),(R u57 Z2070 57),Z3317⟩,⟨⟨Z462,Z4100,Z462,Z462⟩,(R u56 Z1195 56),Z2346,Z3522⟩,⟨Z631,Z1562,(R u124 Z2675 124),Z3758⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3945,(R u1 Z41 1),(R u1 Z41 1)⟩,Z878,(R u37 Z1879 37),(R u124 Z3095 124)⟩,⟨⟨(R u71 Z321 71),(R Z4028 u50 50),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1054,(R (R Z2168 u105 105) u122 122),Z3353⟩,⟨⟨Z486,(R Z4134 u50 50),Z486,Z486⟩,(R Z1231 u120 120),(R Z2381 u112 112),Z3574⟩,⟨(R Z702 u94 94),Z1586,Z2722,Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3965,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z908,(R u37 Z1907 37),Z3129⟩,⟨⟨(R u71 Z363 71),Z4050,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1123 u94 94),(R u48 Z2236 48),Z3424⟩,⟨Z525,(R (R (R Z1312 u25 25) u28 28) u58 58),(R u48 Z2442 48),Z3619⟩,⟨(R u71 Z748 71),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2797,Z3877⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3986,(R u100 Z182 100),(R u100 Z182 100)⟩,Z956,Z1957,Z3231⟩,⟨⟨(R u89 (R u65 Z430 65) 89),Z4071,(R u89 (R u65 Z430 65) 89),(R u89 (R u65 Z430 65) 89)⟩,(R u71 Z1161 71),(R u101 Z2304 101),Z3469⟩,⟨(R Z570 u28 28),Z1447,(R Z2593 u122 122),Z3703⟩,⟨(R u48 Z777 48),Z1712,Z2821,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3929,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u1 Z830 1),(R u100 Z1852 100),(R u57 Z2920 57)⟩,⟨⟨Z291,Z4012,Z291,Z291⟩,(R Z1021 u92 92),Z2086,Z3322⟩,⟨⟨Z472,Z4115,Z472,Z472⟩,Z1199,Z2354,Z3528⟩,⟨Z659,Z1566,(R u124 Z2682 124),Z3762⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3950,(R u1 Z45 1),(R u1 Z45 1)⟩,Z892,(R u101 Z1889 101),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124)⟩,⟨⟨(R u71 Z330 71),Z4034,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1076,Z2193,Z3380⟩,⟨⟨Z493,(R Z4141 u50 50),Z493,Z493⟩,(R u121 (R u89 Z1268 89) 121),(R u48 Z2388 48),Z3579⟩,⟨(R u7 Z707 7),Z1594,Z2753,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3971,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z917,(R u37 Z1911 37),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u71 Z369 71),Z4055,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1128 u94 94),(R u124 (R u100 Z2257 100) 124),Z3433⟩,⟨Z538,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R u48 Z2456 48) u64 64),Z3635⟩,⟨Z761,(R (R Z1653 u92 92) u94 94),(R Z2801 u120 120),Z3881⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3991,(R u100 Z186 100),(R u100 Z186 100)⟩,Z969,(R u37 (R u7 Z1973 7) 37),(R Z3235 u64 64)⟩,⟨⟨Z446,Z4078,Z446,Z446⟩,(R u71 Z1171 71),Z2329,Z3489⟩,⟨Z594,(R (R Z1472 u25 25) u30 30),Z2615,Z3712⟩,⟨Z787,(R u100 Z1750 100),(R Z2853 u120 120),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3937,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u65 Z849 65),(R u100 Z1865 100),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z305 7),Z4018,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1030,(R Z2140 u58 58),Z3327⟩,⟨⟨Z478,(R Z4121 u50 50),Z478,Z478⟩,Z1209,Z2372,Z3540⟩,⟨Z680,Z1572,(R u100 Z2689 100),Z3786⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3955,(R u65 Z66 65),(R u65 Z66 65)⟩,Z899,(R u101 Z1895 101),(R u57 Z3110 57)⟩,⟨⟨(R u7 Z338 7),Z4039,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1098 u30 30),(R (R Z2219 u105 105) u123 123),Z3386⟩,⟨⟨Z500,(R Z4153 u50 50),Z500,Z500⟩,(R u121 (R u89 Z1276 89) 121),Z2420,Z3596⟩,⟨(R u7 Z719 7),Z1605,(R u56 Z2767 56),Z3861⟩⟩,⟨⟨⟨Z141,Z3978,Z141,Z141⟩,Z926,(R u37 Z1915 37),Z3198⟩,⟨⟨(R u1 Z392 1),Z4060,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1141 7),(R u124 Z2265 124),Z3439⟩,⟨Z545,Z1360,(R (R u48 Z2461 48) u64 64),Z3649⟩,⟨Z769,(R (R Z1658 u92 92) u94 94),Z2806,Z3886⟩⟩,⟨⟨⟨Z258,Z3998,Z258,Z258⟩,Z974,(R u101 (R u71 Z1999 71) 101),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z454,Z4086,Z454,Z454⟩,Z1177,Z2335,Z3503⟩,⟨(R Z598 u92 92),Z1553,Z2619,Z3718⟩,⟨Z798,Z1755,(R u56 Z2862 56),Z3912⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3920,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z810 u112 112),Z1765,(R u56 Z2878 56)⟩,⟨⟨Z267,Z4003,Z267,Z267⟩,(R Z992 u28 28),(R u56 (R u48 Z2031 48) 56),(R u124 Z3297 124)⟩,⟨⟨Z459,Z4093,Z459,Z459⟩,(R u56 Z1191 56),(R u48 Z2343 48),Z3515⟩,⟨(R Z621 u5 5),Z1558,(R (R Z2646 u113 113) u123 123),Z3754⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3942,(R u1 Z37 1),(R u1 Z37 1)⟩,Z869,(R u100 Z1870 100),(R u57 Z3013 57)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4024,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1050,(R (R Z2164 u105 105) u122 122),Z3339⟩,⟨⟨Z483,Z4130,Z483,Z483⟩,Z1222,(R Z2377 u112 112),Z3569⟩,⟨(R Z699 u94 94),Z1583,(R u37 Z2714 37),Z3823⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3962,(R u65 Z71 65),(R u65 Z71 65)⟩,Z905,(R u101 (R Z1904 u69 69) 101),(R u57 Z3118 57)⟩,⟨⟨(R u7 Z343 7),Z4045,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1112,(R u48 Z2224 48),Z3408⟩,⟨⟨Z515,Z4167,Z515,Z515⟩,Z1288,(R Z2433 u112 112),Z3616⟩,⟨(R u71 Z740 71),(R (R (R Z1629 u28 28) u30 30) u64 64),Z2786,Z3874⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3983,(R Z164 u36 36),(R Z164 u36 36)⟩,Z948,(R u101 Z1937 101),Z3225⟩,⟨⟨(R u89 (R u65 Z421 65) 89),Z4068,(R u89 (R u65 Z421 65) 89),(R u89 (R u65 Z421 65) 89)⟩,(R u7 Z1149 7),(R u37 Z2291 37),Z3452⟩,⟨Z559,(R Z1366 u28 28),(R (R Z2589 u113 113) u122 122),Z3666⟩,⟨(R u48 Z774 48),(R u37 (R u1 Z1678 1) 37),(R u56 Z2813 56),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3924,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u1 Z821 1),Z1817,(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z285,Z4008,Z285,Z285⟩,(R Z1018 u92 92),(R u57 Z2074 57),Z3318⟩,⟨⟨Z467,Z4101,Z467,Z467⟩,Z1196,Z2347,Z3524⟩,⟨Z635,Z1563,(R u100 Z2676 100),Z3759⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3946,(R u1 Z42 1),(R u1 Z42 1)⟩,Z881,(R u37 Z1880 37),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨⟨(R u71 Z322 71),Z4029,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1058,(R Z2169 u122 122),Z3372⟩,⟨⟨Z487,Z4135,Z487,Z487⟩,(R Z1233 u120 120),Z2382,Z3575⟩,⟨(R Z703 u94 94),Z1588,(R u101 Z2729 101),Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3966,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z909,(R u37 Z1908 37),Z3158⟩,⟨⟨(R u71 Z366 71),Z4051,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1124 u94 94),(R u100 Z2251 100),Z3425⟩,⟨Z526,(R (R (R Z1313 u25 25) u30 30) u58 58),(R u48 Z2444 48),Z3620⟩,⟨(R u71 Z749 71),Z1641,Z2798,Z3878⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3988,(R u100 Z183 100),(R u100 Z183 100)⟩,Z964,Z1958,(R Z3232 u64 64)⟩,⟨⟨Z440,(R Z4073 u50 50),Z440,Z440⟩,(R u71 Z1163 71),(R u101 Z2311 101),Z3479⟩,⟨(R Z571 u28 28),(R (R Z1468 u25 25) u30 30),Z2594,Z3707⟩,⟨(R u48 Z778 48),Z1730,Z2824,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3930,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z833 u25 25),(R u100 Z1854 100),(R u57 Z2921 57)⟩,⟨⟨Z293,Z4015,Z293,Z293⟩,(R Z1022 u92 92),Z2117,Z3323⟩,⟨⟨Z473,Z4116,Z473,Z473⟩,(R u56 Z1200 56),Z2361,Z3530⟩,⟨(R Z675 u30 30),Z1568,(R u100 Z2683 100),Z3763⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3951,(R u65 Z63 65),(R u65 Z63 65)⟩,Z894,(R u101 Z1890 101),(R u124 (R (R Z3103 u92 92) u123 123) 124)⟩,⟨⟨(R u71 Z331 71),Z4035,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1080,Z2194,Z3382⟩,⟨⟨Z494,Z4142,Z494,Z494⟩,(R u121 (R u89 Z1270 89) 121),(R u48 Z2389 48),Z3589⟩,⟨(R u7 Z713 7),Z1595,(R u56 Z2755 56),Z3837⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3972,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z919,(R u37 Z1912 37),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z386,Z4056,Z386,Z386⟩,(R u7 Z1132 7),(R u100 Z2258 100),Z3434⟩,⟨Z540,Z1341,(R (R u48 Z2458 48) u64 64),Z3641⟩,⟨Z764,(R (R Z1654 u92 92) u94 94),(R Z2802 u120 120),Z3882⟩⟩,⟨⟨⟨(R u100 Z187 100),(R Z3993 u50 50),(R u100 Z187 100),(R u100 Z187 100)⟩,Z970,(R u37 (R u7 Z1974 7) 37),(R Z3236 u64 64)⟩,⟨⟨Z450,Z4082,Z450,Z450⟩,(R u71 Z1172 71),(R u48 Z2330 48),Z3491⟩,⟨(R Z595 u92 92),(R Z1473 u25 25),Z2616,Z3713⟩,⟨Z790,(R u100 Z1752 100),(R Z2855 u120 120),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3938,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u89 (R u65 Z851 65) 89),(R u100 Z1866 100),(R (R u57 (R Z2929 u25 25) 57) u58 58)⟩,⟨⟨(R u7 Z306 7),Z4019,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1032,(R Z2141 u58 58),Z3328⟩,⟨⟨Z479,Z4122,Z479,Z479⟩,Z1210,Z2373,Z3563⟩,⟨Z682,Z1579,(R u124 (R u100 Z2693 100) 124),Z3787⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3958,(R u65 Z67 65),(R u65 Z67 65)⟩,Z901,(R u101 Z1896 101),(R u57 Z3111 57)⟩,⟨⟨(R u7 Z339 7),Z4040,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1100 u30 30),(R (R Z2220 u105 105) u123 123),Z3388⟩,⟨⟨Z503,(R Z4156 u50 50),Z503,Z503⟩,(R u121 (R u89 Z1277 89) 121),Z2424,Z3610⟩,⟨(R u7 Z720 7),Z1606,(R u56 Z2768 56),Z3866⟩⟩,⟨⟨⟨Z153,Z3979,Z153,Z153⟩,Z928,(R u101 Z1932 101),(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨⟨(R u1 Z396 1),Z4063,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u7 Z1143 7),(R u124 (R u100 Z2269 100) 124),Z3443⟩,⟨Z546,(R (R Z1362 u25 25) u28 28),(R u57 Z2499 57),Z3651⟩,⟨Z770,Z1659,(R u56 Z2807 56),Z3895⟩⟩,⟨⟨⟨Z261,Z3999,Z261,Z261⟩,Z977,(R u101 (R u71 Z2000 71) 101),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z455,Z4087,Z455,Z455⟩,Z1182,Z2339,Z3505⟩,⟨Z599,Z1554,(R (R Z2641 u113 113) u123 123),Z3719⟩,⟨Z801,Z1756,(R u56 Z2866 56),Z3913⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
