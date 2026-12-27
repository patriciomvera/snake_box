import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2480750 : Store4 := (node (node (node (node (node (lf 1204357) (lf 3557179428) (lf 9298167940976811344028) (lf 3227925)) (node (lf 100615582834835) (lf 1564735) (lf 1892455) (lf 123155772080156)) (node (lf 123705863954589) (lf 8560226109437932765320) (lf 139104127590605) (lf 139650460008506)) (node (lf 129205167038635) (lf 1761367) (lf 7986667575) (lf 129205167038635))) (node (node (lf 110511187435657) (lf 12282290327) (lf 1144037465621479582) (lf 3277149)) (node (lf 2147688468) (lf 140200551833759) (lf 132506789404901) (lf 126455112319016)) (node (lf 11208532131) (lf 15906513101) (lf 140203773485231) (lf 138551887888456)) (node (lf 15906218125) (lf 123709622509721) (lf 16846119099) (lf 15906218125))) (node (node (lf 11678236816) (lf 105565197238424) (lf 141302345441489) (lf 1638472)) (node (lf 837756402579759250) (lf 125907840344261) (lf 16846266603) (lf 100067638165556)) (node (lf 125906229436579) (lf 123709085524113) (lf 9445818464107210014928) (lf 126458870415456)) (node (lf 62126769446957) (lf 16846151899) (lf 572024230805094462) (lf 62126769446957))) (node (node (lf 1220629) (lf 12550774941) (lf 1053968771944571042) (lf 109961363914776)) (node (lf 14966595743) (lf 1646665) (lf 68726792429645) (lf 117659958689846)) (node (lf 127005875364007) (lf 981902380739747986) (lf 2056419) (lf 127005875364007)) (node (lf 3691421747) (lf 105180088500219139439820828) (lf 141304359002305) (lf 3691421747)))) (node (node (node (lf 10000343173) (lf 99517816152213) (lf 69825498701911) (lf 3326241)) (node (lf 118209782161559) (lf 69823216705591) (lf 7919747175) (lf 138548935098396)) (node (lf 88521223381137) (lf 181426532859980) (lf 9298240007368016167084) (lf 123158187999296)) (node (lf 1053937981860438178) (lf 7919616087) (lf 8389615707) (lf 1053937981860438178))) (node (node (lf 900812294115631236) (lf 12282405033) (lf 53332690051105) (lf 3211631)) (node (lf 10805780629) (lf 4362584112) (lf 132506789404841) (lf 98967589650476)) (node (lf 12013854883) (lf 15906611405) (lf 1144045712696983726) (lf 125358553464916)) (node (lf 12819243183) (lf 119311307448473) (lf 8389607516) (lf 12819243183))) (node (node (lf 14026940553) (lf 549473243359428634) (lf 9445746397716005126304) (lf 1867876)) (node (lf 18143888236565) (lf 125907571875973) (lf 16040943787) (lf 116560312827956)) (node (lf 125906229502117) (lf 1008921229187940496) (lf 9445818464106941382832) (lf 131956697071716)) (node (lf 106114751783081) (lf 9224371956933029675162) (lf 141304358985951) (lf 106114751783081))) (node (node (lf 46732801187861) (lf 12953493661) (lf 59380406698052) (lf 125354526933016)) (node (lf 14966579351) (lf 5369307204) (lf 132507057873125) (lf 131953610063926)) (node (lf 1384489) (lf 50583239802900) (lf 1859763) (lf 1384489)) (node (lf 12550840499) (lf 139103053766869) (lf 141304224686305) (lf 12550840499)))) (node (node (node (lf 13221601413) (lf 1499191) (lf 123710025195679) (lf 3178821)) (node (lf 819742003801809042) (lf 140200686117039) (lf 131407143526567) (lf 100066832859176)) (node (lf 123708011454621) (lf 15705260236) (lf 69826572574823) (lf 138551351017536)) (node (lf 26941055131685) (lf 999917878962176150) (lf 17114833147) (lf 26941055131685))) (node (node (lf 95118293049477) (lf 12282306713) (lf 53332622835744) (lf 1245208)) (node (lf 14563942553) (lf 1581233) (lf 128108474212521) (lf 116559775957036)) (node (lf 1351717) (lf 62128917192777) (lf 508967238280806448) (lf 139652204838996)) (node (lf 16040452267) (lf 1008925627905540248) (lf 139105067180253) (lf 16040452267))) (node (node (lf 7674638256168252833928) (lf 9224227823600260169882) (lf 6913040483) (lf 2080894)) (node (lf 414348759850450956) (lf 125908377182341) (lf 1941613) (lf 126455917625396)) (node (lf 8412526040113757855906) (lf 5839167571) (lf 974899) (lf 138553901154406)) (node (lf 132504104607917) (lf 68725718605853) (lf 140203773386943) (lf 132504104607917))) (node (node (lf 117110136283283) (lf 16980123805) (lf 130307497681093) (lf 94568469331996)) (node (lf 35736342732825) (lf 110514274869385) (lf 130307900350637) (lf 109963645616186)) (node (lf 3221561380) (lf 121510330785989) (lf 974951) (lf 3221561380)) (node (lf 12282388643) (lf 123709890928797) (lf 1157564759124345056) (lf 12282388643)))) (node (node (node (lf 7231862348606289805445) (lf 7919296562) (lf 140202699612375) (lf 3260747)) (node (lf 1253401) (lf 140200551866551) (lf 1071984270166999206) (lf 116559507521576)) (node (lf 123708011454609) (lf 7315497029) (lf 140203907735783) (lf 123158724870216)) (node (lf 11879686315) (lf 123709622509781) (lf 17114816747) (lf 11879686315))) (node (node (lf 918828892453707908) (lf 12953395353) (lf 141302345490653) (lf 1474612)) (node (lf 102814874558611) (lf 55531042086981) (lf 1925227) (lf 126455380754476)) (node (lf 55528894341157) (lf 132506252353741) (lf 132507192107217) (lf 131955757547606)) (node (lf 8781505959783715651750) (lf 14967087323) (lf 16980484317) (lf 8781505959783715651750))) (node (node (lf 10403111059) (lf 16980123835) (lf 15369789603) (lf 98966247473176)) (node (lf 8117288054694580748428) (lf 127008023060679) (lf 68727060930661) (lf 102266795671606)) (node (lf 127005875314855) (lf 14295916691) (lf 811091) (lf 127005875314855)) (node (lf 132503030800529) (lf 68725987057693) (lf 1153061708313116862) (lf 132503030800529))) (node (node (lf 117108525670533) (lf 16979959965) (lf 1062977070778040484) (lf 105563585773596)) (node (lf 1297089471455658008) (lf 128106595147913) (lf 132507057823917) (lf 125356808634426)) (node (lf 8560081976655523119240) (lf 990910679573217428) (lf 8523800663) (lf 8560081976655523119240)) (node (lf 6863008549520194945170) (lf 139103053717709) (lf 1157563658807279808) (lf 6863008549520194945170))))) (node (node (node (node (lf 1335429) (lf 3557179412) (lf 9298167940976408625308) (lf 3326229)) (node (lf 118207768879251) (lf 35738356244535) (lf 64878568857698) (lf 125354795368476)) (node (lf 106113677910169) (lf 8560262138234951729288) (lf 139104127590573) (lf 109964048269376)) (node (lf 102816082649251) (lf 64877494984786) (lf 2056315) (lf 102816082649251))) (node (node (lf 110512261177481) (lf 105015642742935) (lf 1144037465621446814) (lf 3211615)) (node (lf 88520954929301) (lf 7084410014100092207262) (lf 128108608659657) (lf 131952670539816)) (node (lf 11476967587) (lf 14832738501) (lf 140203773452463) (lf 139651399532616)) (node (lf 8707655931444491223180) (lf 119311441666201) (lf 2072701) (lf 8707655931444491223180))) (node (node (lf 14026940557) (lf 1531963) (lf 9445746397716005191888) (lf 1736788)) (node (lf 981871590655615122) (lf 112713432342661) (lf 15906726059) (lf 102266661453876)) (node (lf 125905692598437) (lf 132505178546321) (lf 9445818464107210014896) (lf 131956428636256)) (node (lf 62126769446953) (lf 14967070875) (lf 572024230804963390) (lf 62126769446953))) (node (node (lf 29139004497941) (lf 16980074669) (lf 1876069) (lf 116558433779736)) (node (lf 10671579287) (lf 5369307204) (lf 68726792429613) (lf 123157516910646)) (node (lf 819750800968704162) (lf 1744981) (lf 2056403) (lf 819750800968704162)) (node (lf 3959857203) (lf 123709890978005) (lf 141304358904033) (lf 3959857203)))) (node (node (node (lf 11074084997) (lf 1482917) (lf 1576312652513886294) (lf 3260721)) (node (lf 100615985488019) (lf 140200686117051) (lf 131407277777063) (lf 139648446742556)) (node (lf 123705863938201) (lf 1794253) (lf 9298240007368015970476) (lf 125357211287616)) (node (lf 1053944579064430763) (lf 122610110881991) (lf 8389615675) (lf 1053944579064430763))) (node (node (lf 900812294652559497) (lf 12282405017) (lf 53332555735073) (lf 3285391)) (node (lf 10268876937) (lf 4362584096) (lf 128108608430249) (lf 100067101294636)) (node (lf 15235080355) (lf 15906480269) (lf 1974385) (lf 126458065109076)) (node (lf 16040468655) (lf 123709622395033) (lf 68727664902236) (lf 16040468655))) (node (node (lf 11879587985) (lf 12819325107) (lf 9445746397715736690848) (lf 1884262)) (node (lf 18143888187405) (lf 125908377247941) (lf 15772442795) (lf 117659824472116)) (node (lf 125905692565637) (lf 1080978823225868432) (lf 9445818463007429755056) (lf 138553766936676)) (node (lf 132503030849705) (lf 1810525) (lf 140204578824415) (lf 132503030849705))) (node (node (lf 1243039678521868309) (lf 16980123829) (lf 59380406698020) (lf 131951596797976)) (node (lf 14966841503) (lf 114912455614661) (lf 139104396091627) (lf 138550679928886)) (node (lf 3221561380) (lf 46734747664404) (lf 1728691) (lf 3221561380)) (node (lf 12148170915) (lf 121510733455517) (lf 141304224686273) (lf 12148170915)))) (node (node (node (lf 11074183301) (lf 4161200178) (lf 140202833862871) (lf 3162443)) (node (lf 963857191877664914) (lf 140200686117023) (lf 127008828350631) (lf 102265856147496)) (node (lf 106113677861009) (lf 6241787981) (lf 1648379043718709350) (lf 139650862661696)) (node (lf 26941055082509) (lf 972895731106496662) (lf 16980599019) (lf 26941055082509))) (node (node (lf 774704907479523460) (lf 12953493673) (lf 53332488618016) (lf 1277980)) (node (lf 7969714099905612644488) (lf 1581217) (lf 132506789159081) (lf 117659287601196)) (node (lf 29140078370853) (lf 1513271052884082760) (lf 62129789599792) (lf 123159664394326)) (node (lf 12819226791) (lf 1794139) (lf 16980599021) (lf 12819226791))) (node (node (lf 10134659219) (lf 12953542837) (lf 7181492323) (lf 85772107743256)) (node (lf 10805813403) (lf 954875284611965060) (lf 68727060930667) (lf 131953475846196)) (node (lf 8412526040113757855876) (lf 6107619411) (lf 1007715) (lf 139653412798566)) (node (lf 132503030833297) (lf 68725987057749) (lf 1153061709118554334) (lf 132503030833297))) (node (node (lf 117108525703317) (lf 12148121757) (lf 130307766132933) (lf 98966515908636)) (node (lf 53328528777241) (lf 119311039013063) (lf 139104127639725) (lf 116560715481146)) (node (lf 11879653541) (lf 119311307415701) (lf 974935) (lf 11879653541)) (node (lf 12282388627) (lf 139103322218701) (lf 1157564759124345024) (lf 12282388627)))) (node (node (node (lf 110511187370117) (lf 7919353911) (lf 122610245099679) (lf 3293515)) (node (lf 2147688468) (lf 140200551866543) (lf 1044962122311188646) (lf 117659019165736)) (node (lf 7084274890716363292816) (lf 7315628109) (lf 132507192058031) (lf 125357748158536)) (node (lf 11611234469) (lf 119311441764553) (lf 17114816731) (lf 11611234469))) (node (node (lf 1302673) (lf 105565331554472) (lf 123710025179345) (lf 1490998)) (node (lf 120409073885339) (lf 1459212463857270853) (lf 7449976939) (lf 131952938975276)) (node (lf 99517145063587) (lf 123709085556881) (lf 132507192107185) (lf 138552827412566)) (node (lf 1450033) (lf 14832853203) (lf 1153060609606910172) (lf 1450033))) (node (node (lf 12013723795) (lf 12550840493) (lf 15772475619) (lf 100065759117336)) (node (lf 10805829787) (lf 14362935495) (lf 62129722662957) (lf 105565330604086)) (node (lf 100617059360931) (lf 14698602707) (lf 811059) (lf 100617059360931)) (node (lf 132504104607889) (lf 68725718556749) (lf 1148555359906676926) (lf 132504104607889))) (node (node (lf 117110136348821) (lf 864793395117523100) (lf 1044961022799544484) (lf 109961632350236)) (node (lf 1297089473536073756) (lf 119311039013061) (lf 139104396091597) (lf 126456320278586)) (node (lf 1400875) (lf 972894631594852500) (lf 8523800631) (lf 1400875)) (node (lf 1482805) (lf 121510330736797) (lf 3187075) (lf 1482805))))) (node (node (node (node (lf 1335443) (lf 29140413874196) (lf 1826911) (lf 3211553)) (node (lf 100615985504407) (lf 69823350956091) (lf 64878568857698) (lf 126454307012636)) (node (lf 123705863954585) (lf 8560262142083443769480) (lf 130307497500845) (lf 116561118134336)) (node (lf 129205167022243) (lf 64877494984786) (lf 8523849851) (lf 129205167022243))) (node (node (lf 110512261243017) (lf 855784546461073558) (lf 1144036915530088606) (lf 3318163)) (node (lf 10268893333) (lf 9371810785588751483038) (lf 128108608659625) (lf 138549740404776)) (node (lf 12013838499) (lf 15906480325) (lf 1144046262788374702) (lf 117661971955796)) (node (lf 11879702699) (lf 123709622493385) (lf 68727664902236) (lf 11879702699))) (node (node (lf 10805715081) (lf 549473243359494186) (lf 8302034753247350751392) (lf 1753174)) (node (lf 981886983952621714) (lf 125908377215173) (lf 16040943843) (lf 105565196386356)) (node (lf 125906229469349) (lf 132506252353681) (lf 8892402629997261095088) (lf 138553498501216)) (node (lf 1369155862660481064) (lf 14698569883) (lf 572024230268092478) (lf 1369155862660481064))) (node (node (lf 46731190542357) (lf 16980074653) (lf 59930162520101) (lf 117657945423896)) (node (lf 12819095707) (lf 598084) (lf 68726792233005) (lf 125356540198966)) (node (lf 1035923583082487970) (lf 51132995510293) (lf 2056371) (lf 1035923583082487970)) (node (lf 3959873587) (lf 139103322218715) (lf 141304358904001) (lf 3959873587)))) (node (node (node (lf 13221568645) (lf 1482901) (lf 123710025195735) (lf 3326257)) (node (lf 118209782145171) (lf 106115691372719) (lf 128108608413863) (lf 94569274638376)) (node (lf 106113677893777) (lf 1925325) (lf 9298240007367613317292) (lf 126456722931776)) (node (lf 1053944578930204834) (lf 119311441649815) (lf 8523833435) (lf 1053944578930204834))) (node (node (lf 86321394720901) (lf 12953510057) (lf 53332622934096) (lf 3252619)) (node (lf 14563877013) (lf 4362469408) (lf 132506789388489) (lf 102266124582956)) (node (lf 12013887651) (lf 8707854109071898083468) (lf 62129856946225) (lf 131955623329876)) (node (lf 11745452199) (lf 1008925627905638552) (lf 8389492828) (lf 11745452199))) (node (node (lf 14027071633) (lf 12819325099) (lf 9445746396616225063072) (lf 1966192)) (node (lf 51129505521685) (lf 117111747289221) (lf 16846250155) (lf 123157382692916)) (node (lf 125906229436549) (lf 1080987069898653840) (lf 1007735) (lf 139653278580836)) (node (lf 132504104607919) (lf 68725987057755) (lf 140204578824383) (lf 132504104607919))) (node (node (lf 117108257235091) (lf 12953428125) (lf 55531914428452) (lf 138548666662936)) (node (lf 8191210140627843104918) (lf 119310502125765) (lf 132507057873069) (lf 139650191573046)) (node (lf 335908) (lf 50583239688212) (lf 137454121795762) (lf 335908)) (node (lf 12148170899) (lf 123709890928845) (lf 141304224555201) (lf 12148170899)))) (node (node (node (lf 13221666949) (lf 64875347238962) (lf 123710025162911) (lf 3195211)) (node (lf 963870386419859607) (lf 105015911309487) (lf 131407143297191) (lf 105564391079976)) (node (lf 123705863905425) (lf 7315529805) (lf 132507192090855) (lf 116561655005256)) (node (lf 59926672416805) (lf 999917878962077846) (lf 16980599003) (lf 59926672416805))) (node (node (lf 918820095555379332) (lf 12953493657) (lf 123710025212121) (lf 1376296)) (node (lf 1269787) (lf 1613893) (lf 1049465172316979368) (lf 123156845821996)) (node (lf 55528357437477) (lf 123709085556937) (lf 62129655382064) (lf 125358687682646)) (node (lf 16040452263) (lf 6376104027) (lf 141304224653533) (lf 16040452263))) (node (node (lf 10403094675) (lf 12953542829) (lf 15504023779) (lf 92369177608216)) (node (lf 10805813397) (lf 1026932878649892996) (lf 68726792478821) (lf 138550545711156)) (node (lf 127004935774371) (lf 14430150867) (lf 1007699) (lf 138554572243056)) (node (lf 106114751733905) (lf 53332555767837) (lf 1153061709118554302) (lf 106114751733905))) (node (node (lf 117108257235077) (lf 16980025517) (lf 130307766132901) (lf 100066027552796)) (node (lf 53330676293661) (lf 114912455614601) (lf 139104396091621) (lf 117660227125306)) (node (lf 15637749925) (lf 121510330671253) (lf 974903) (lf 15637749925)) (node (lf 12550824099) (lf 123709890863261) (lf 1157564759124213952) (lf 12550824099)))) (node (node (node (lf 110512261111941) (lf 12819292339) (lf 140202699612319) (lf 3342667)) (node (lf 204820) (lf 140200551866527) (lf 1071984270166769830) (lf 123156577386536)) (node (lf 8265006124671624773784) (lf 14027432133) (lf 140203907735727) (lf 126457259802696)) (node (lf 11879686309) (lf 119311441764505) (lf 17114816699) (lf 11879686309))) (node (node (lf 1433745) (lf 100067639099544) (lf 123710025179297) (lf 1523770)) (node (lf 120407194820755) (lf 1459221260487196741) (lf 16040960235) (lf 138550008840236)) (node (lf 125905424130211) (lf 132505178579089) (lf 141303419363561) (lf 139652339056726)) (node (lf 35737416605737) (lf 16846135515) (lf 2089087) (lf 35737416605737))) (node (node (lf 12013756563) (lf 12550840477) (lf 15504007331) (lf 102264782405656)) (node (lf 10805829783) (lf 15436677319) (lf 68727060930637) (lf 109963377180726)) (node (lf 127005338427555) (lf 14430134419) (lf 679987) (lf 127005338427555)) (node (lf 7084346957107568115856) (lf 68725718556701) (lf 141304359002353) (lf 7084346957107568115856))) (node (node (lf 117110136283269) (lf 1135012671697289372) (lf 1062975421309026468) (lf 116558702215196)) (node (lf 88521357631641) (lf 8560262142083443769540) (lf 139104396091565) (lf 131953878499386)) (node (lf 96218878664867) (lf 990909030104334484) (lf 7986798679) (lf 96218878664867)) (node (lf 29140480991253) (lf 139103053717661) (lf 3285391) (lf 29140480991253))))) (node (node (node (node (lf 10872832132) (lf 3557064724) (lf 69825498701915) (lf 3277089)) (node (lf 118208171548823) (lf 69823350956087) (lf 7919689826) (lf 131951865233436)) (node (lf 123708011454623) (lf 8560262142083443753096) (lf 139104127393965) (lf 117660629778496)) (node (lf 837765199746654370) (lf 7919558738) (lf 8389615723) (lf 837765199746654370))) (node (node (lf 756688309946753156) (lf 12953510069) (lf 1843297) (lf 3309933)) (node (lf 10805780631) (lf 1581121) (lf 132506789404873) (lf 139649252048936)) (node (lf 11476983971) (lf 13758931085) (lf 1144046262788341934) (lf 123159530176596)) (node (lf 11879702695) (lf 123709622493337) (lf 8389607532) (lf 11879702695))) (node (node (lf 11879456905) (lf 549473243359494170) (lf 9445746397716005191840) (lf 1835104)) (node (lf 1286173) (lf 117111478853765) (lf 16846282987) (lf 109963242962996)) (node (lf 125905424130181) (lf 1080987069898653896) (lf 9445818464107209818288) (lf 126459138850916)) (node (lf 132503030849709) (lf 16846119067) (lf 572022031244836926) (lf 132503030849709))) (node (node (lf 46732801155093) (lf 12953493677) (lf 59930162274341) (lf 123155503644696)) (node (lf 14966579355) (lf 655433) (lf 110016382146554406048989228) (lf 126456051843126)) (node (lf 1035927981531660455) (lf 50583239802948) (lf 1859795) (lf 1035927981531660455)) (node (lf 12282405043) (lf 123709890977949) (lf 141304358772929) (lf 12282405043)))) (node (node (node (lf 10000375941) (lf 12148056213) (lf 140202833862875) (lf 3350935)) (node (lf 118209782210711) (lf 140200686117047) (lf 131407143526599) (lf 98967321215016)) (node (lf 123705863938193) (lf 1925339) (lf 1957999) (lf 131954281152576)) (node (lf 1417261) (lf 999917878962176198) (lf 8523833403) (lf 1417261))) (node (node (lf 112710479126669) (lf 12953510041) (lf 53332622934048) (lf 3219847)) (node (lf 10805780617) (lf 1581247) (lf 132506789388457) (lf 105564659515436)) (node (lf 8338730055520019054755) (lf 1712209) (lf 62129789829168) (lf 138552693194836)) (node (lf 12819226795) (lf 977398781112287384) (lf 17249050875) (lf 12819226795))) (node (node (lf 14027202705) (lf 12819325083) (lf 1859683) (lf 2064508)) (node (lf 51129505521677) (lf 125907840311429) (lf 9224444023324234498218) (lf 125356405981236)) (node (lf 6641602578041397330052) (lf 1728595) (lf 974947) (lf 131956831289446)) (node (lf 132503030833321) (lf 68725718605909) (lf 140204578693311) (lf 132503030833321))) (node (node (lf 117108525670547) (lf 16980123821) (lf 59380406452260) (lf 92369446043676)) (node (lf 1318945) (lf 128106595147973) (lf 139104127639781) (lf 105565599039546)) (node (lf 393257) (lf 119311307530389) (lf 1040503) (lf 393257)) (node (lf 12550856883) (lf 139103322218709) (lf 141303419248833) (lf 12550856883)))) (node (node (node (lf 13221798021) (lf 64875347238962) (lf 140202833862815) (lf 3244363)) (node (lf 963870386419851410) (lf 105015911309471) (lf 1071984270166999238) (lf 109962437656616)) (node (lf 123708011454617) (lf 6241755205) (lf 140203907735787) (lf 117661166649416)) (node (lf 486415151055273996) (lf 999917328870719638) (lf 16980598971) (lf 486415151055273996))) (node (node (lf 918828891648401540) (lf 12148088985) (lf 123710025212113) (lf 1409068)) (node (lf 102815008792731) (lf 55531042054213) (lf 1080992019110232232) (lf 125355869110316)) (node (lf 55528894308389) (lf 132505178579145) (lf 141303419363565) (lf 126458199326806)) (node (lf 16040583343) (lf 6241869907) (lf 17249050845) (lf 16040583343))) (node (node (lf 12013707411) (lf 12953542813) (lf 15772459235) (lf 94568200896536)) (node (lf 10805813389) (lf 1026937276964839556) (lf 68726792478765) (lf 139650057355316)) (node (lf 127005338443943) (lf 14698586323) (lf 1007667) (lf 139654889193596)) (node (lf 132504104607913) (lf 68725987057741) (lf 1153061709118423230) (lf 132504104607913))) (node (node (lf 117110136316053) (lf 16980025501) (lf 1062977070778040516) (lf 102265050841116)) (node (lf 53330676293657) (lf 119310502125705) (lf 132507057823949) (lf 123157785346106)) (node (lf 15637815465) (lf 990910679573217476) (lf 8523800679) (lf 15637815465)) (node (lf 12550824083) (lf 139103322218653) (lf 1157564758318907584) (lf 12550824083)))) (node (node (node (lf 92919001391241) (lf 12819292327) (lf 140202699579551) (lf 3178833)) (node (lf 262169) (lf 140200551833775) (lf 1071983720075411622) (lf 125355600674856)) (node (lf 8265006124671490523280) (lf 14832771277) (lf 140203773485287) (lf 131954818023496)) (node (lf 11879686285) (lf 123709622509769) (lf 16846250171) (lf 11879686285))) (node (node (lf 1433759) (lf 105565331456152) (lf 123709890961617) (lf 1572928)) (node (lf 120409073901723) (lf 117111747322053) (lf 15906726115) (lf 139649520484396)) (node (lf 125905692565667) (lf 132506252353737) (lf 132507192074449) (lf 125359358771296)) (node (lf 62125695672361) (lf 14967070931) (lf 572024230805094494) (lf 62125695672361))) (node (node (lf 7748434236364146507923) (lf 16980074677) (lf 15772442787) (lf 105563317338136)) (node (lf 12819112095) (lf 15436792007) (lf 68727060930605) (lf 116560447045686)) (node (lf 127005875298467) (lf 14698569875) (lf 549504032302579762) (lf 127005875298467)) (node (lf 1466419) (lf 68725718491165) (lf 141304359002337) (lf 1466419))) (node (node (lf 6641530511650192507012) (lf 1135009372759752860) (lf 1062977070777794724) (lf 117658213859356)) (node (lf 106113677910173) (lf 7969930299079227113608) (lf 132507057627309) (lf 138550948364346)) (node (lf 129204227498147) (lf 990910679573102740) (lf 7986798647) (lf 129204227498147)) (node (lf 29140413874196) (lf 8265136760400524181660) (lf 3350935) (lf 29140413874196))))))
set_option maxRecDepth 524288 in
private def p2480750 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19d23cbc7970cdd233e1948310919b0d1421b87ed0bb1213e08b85e70756213c22548c784fe22ec34a84030db509fe20083cb04fe08bc46385e31199231e45d827f045e1a544638299119d231e200827f045e23541e585d70baa104c1dc8707119a0f2c28b831107ea231c33c48d591761a542ce88cf90b21bba13fc8bb080222cc32f86550bce0a3c13f85d70b3a216432e427f8bce063c1e585a303f6104c1dc8665119219ac13f85d50a2e0c441fa88ce917722cc45d8231045a197a0e4c1d50391232e14f82a1008122ee45d88b30796232c45d83cb04722332468c51f062122ee20088b3117608e4468401f803e0142468c8d103ae178c1e5865b03c2236446d828b0cba162c46a854b09a216aa46dc65b03c2075c2f188d50a960ca43af85d691b3178c1dc88d50a96152446bc3290a2e0c4246ac4af0402234e09c866884ff16743af83f504fd23462f18345067210dc3af87ed0bad233e32988c780d221ca45dc6db03c222ec33c88bd80d2080a45dc40107ea0f9c18885170ebe07842f187830e1612bc2748541086e174a200c8b3079622ec46388cf08021a5425788bd118604c415a889908fd10062d18363079610044688239117618d2468c2570fa61972467c3cb1166234446988cf0cd1234e1e588bb0b5a138c11c869e91a31c2c467c13911792336464870e919719ac464c4df0b59231e1e585ad118b137c32648c38b5223062aa8366917f0d441c348bd9012080245dc8090f09100e099888a8803100c18584009173154410148b78b0a16a2454c455115122d61e5888691670f2c03388869163202410148af89920622456c14708f122ae2c285c29153146424b48a787260e541ad8420914b01a4443c8870405228e1be837f06aa0ec2450c58b113f0f642d4489d80c6080a30ec61d0611226e0338202913313442d648978312094244ac1e10431224e1f483c885ef0e4417b83969123155c2d5488f804a0c0a446c3d306d1222e0f0820091130814443c55d06d1085e2c08216910b070415641ff826e07fa441c1c110e92206030820290ff06f4156487d856a0b9243dc0eb084921e62b18878815b158c1bb80ad06f921e6226831d06ed21de2c8865081cf039c06241a5834a062a43ac0f5055921ce1a8836890e30c9c23e486f894211e2436c33108651bb62ba86ec8c2f185c184486b81e20aaa434c56310cf02241c94865856e11ba431c0f70135218607980a08ea715c43a9485f894a11e2411c06706d518863f985930ac6208a30cc2cb08f917f631083090bfa18623b4c56108ae1da42dd485d859211ea42dc5ab0aa611aa42cc1e30f0920b622a84a51059215e0a387c88f1704143c5485586620b9a429c45505b2128c24d485188d6154c2d3484f882e2082423c3e9108d054e033820682a305440018152909b13642d3484b81c2012c0204849829604fc003484786ae0df2422c455058a128c23d484385960c42420c14705a211ea41fc5190ebe125c2e9841305b520f628c854910420a4c20b85d890771e0422448398a2e13ac2a048378a2a116c24b4835881a0d6c1c7483381de0aaa418c131040120be1ab8376905b04f423c482b83960102414c4e908ae11da413c07506f5208e3b78822904b16443ed4823857e0dda410c1db039a010240fc4eb0c2520761a180408c2713ec18845fb8bf6184c184481b81121f6240cc1e30401205e228846a902b16142d3411f85b21f642b3849a823b047401d811e9027039c1e1842090230d441c245c780ce080c2ae836a8b8b171c2a685c4901f14740e58548901b15ec14482169017078434848098aae16a2403c3cb06f92016162847690070b641cb40ed8c2a0c2205bc0b701d90a7614d829d008120062ef87ff8826175a389c2890e251e760f8879c8ffb01cc3fdc3fd0ff30d541bc45ff8bfe18723fbc4090b851fd62b383788fe7164c2ca83108fe30fdc08587ef867e0eac22647ed85220a4c02047eb83ee07d400347e988aa11da3f3c50308f11f9627a84788fc713441e585ba8fc30c9419185ba8fbf147402047dd8b2216ea3edc5190ba91f6616c83928faf161427185a68fab0d641bd47d38b1616a23e8c4950bb51f3e162847a8f9b0a3c2ea47cb8352037c02041c9839201023e4c13d000d1f1e1ab83788f8b159c22c87bd06f51f0e1ea836c8f8301c43dd47bf867e11323dec06d000d1eee1ac805e8f731a5408b869c8f6f13bc3cd47b58512170a3d9c3f106f11ec61f783788f5f0d541c947ad80e2001a3d5c3d501ea10ba3d4c5970ad91e9e22a84a509311e960f580068f47038c02c80908f4303c4156479f82820534003407d80e201f4003479d83e6001a3cdc50106211e6607283c88f2f0fd41f383108f2b0d541c7479389a2169a3c8c06d06b20de23c7c37906ee01b400a80068f1b0f742d4478b822a01023c4c1e50506085a2bfc57f090a156c10c478783ca0862081c103022601023c2c13304011e0e09c82008f03041c08c80408eff1144242421583c208523bec4f9029211e23bdc13704011de60f182028eef0fb4188477581ee0aaa3b9c34508911dc60f082028edf0fa43b6c3f906211dae147829904f51da61f283f306211d9e01d803d05451d961f785ba8ec7162c2d34761868a07642a4475f8b32166c188475d821e0404020475b858a0dda3acc1c10551) (ReplayFast.packedGroup 6 0x6d40b149a1879e16a24cfc4df0b4d2676046835d0fb11e860e187a093370d4418fc579063d266627b899789d20c424cac35f03da15b246fc3d311bd264e1ee88b693130f4c45b497d87a616a23bec9530c7d181622a877c81f718f431886430bde18c4321868b0b1626243b185a913220a9c1e983cf07b625f426b80ed0c0a03ec04f49918b161e324c7c559090d2626345858b131216a24c6c5170b32174a4c4c9890c7e262e0de816e93131a2c1ee89878c6e09cc319498587a6191a4bac41312e9260e253898188ba057c24c4627811e01022f7c9050c71139e2f786468613139c184862692ff1a1c13986ba8bfb1a0413986b487c317f41f0497d84d2099c338497b843218ea4bcc455094611e2345c68b0c6925de14787fe92eb0e7c223497383821a324adc0f1110925561a88573070d23de22c847c8d17193c34586429047070c154468b8c62255434588f70ac216cc4ad86c300ce080c0a9855d026204dc41186f9056a11f24b8c1bf122523de47b86fd12be1be44ad86c3026e054a4afc4f50b75256e135827504ee1bbc3568677129b06f43d048f792b61b0c033895f0406054c377855d026204dc099894d10461be435686f7056a23dc3b4847c92b709ac13a82770dde25843d086768d17256c34546cd8f361b324b7c31109f61c3a4b6c33908911b3630987488d171b3404e806500ce18e443b85bb0d1625424b5c6d309ea1b3a4a3c4fd128d20462b98810922f1aec27a86b68fb71a1c27a86828d17134413b827510ee1a2c4a48687123213d414087db122d1b36366895b92b602724b2c9590d51256e033863900ca256a366c877013a019c032896512ce1b5c36685ba92cf09dc319496592ca19cc138894d0d8925964a689508d9b241436684d112ca1b1413786a9037e14d4297832f0a1e11243e6896692d303dc1564967880a1b3436084130c361b2a4b2c4d10386241429a852f0d9a0cbc28784490baa103c140891912421aa24b1c5750d8125860df81c30d5d25564aa863c91ef134428186f9026e23da4afc26f02a604cc356495592aa18c24aec1e3048d255e07a82aa92ab250c04e806512aa255c4adc94912a22566142891892af09dc34085df0d1525564a9806512a1254e07b809e92a309ac13b8678929f1784328494d81ee252e0e182ac929309d413b8670928f140c3a449458dae178436249438c722506033809c927f140c31b493d850a170a496c285125924ee22c800692730b042518476926f02d420283c8919b0a14435461f8502143c2ea45fb82662332199c3330bf6187a3fbc58f050a1fda48bc6710d0a245c3414935826a11aa499c053012524c607b80f10d0124be0298006925b163c2bb492b88aa14d4268847712530ad417147f78af21fda2bbc5770a221702493c451090d249607280eb0791248e30986ba9243141c2798310923f0e441ad8310923b159c1c7491b89a214d248cc1bd0551245e09a8816922b06fc29a4913826a05c2488c51f092d243e2b1837882f302ac0bc490d8a3e116c267490b8b420f22484c4570ad90ca6194832506f9224e2b1837a8c5f15ac1be462d8cde04dc341462589da0c4230dc5811021183e2ca88928c1b183c30646098c1e1822301c60f0c050c2631283088c0318b430040ed8c5e03b2184c61b061121e61f6887891270d5c44948398bba20e2406c1e5101922be0d888ae91d3179c209844691bb23a41ee88dc91d323a4319490785b2125a447c2d9111d241603387789207225431d49018a1e121247fc3d30b491f2e02587ca91fb116409748fb8ac2126247cc75f0622103c2eb47d18fa2089247bc46b11eb156c102462b83a6071c020462982fe04ba30ac50509e20c42289c3090a26185431786288c170eac19f84448c0f182c315860682f705ec47a863681ff03fc02048f591d223d431f43bd877a0ee42eb48f5879609543e988dd0ced23ce28e854691e302241ca48ef8ace158c26748ed8b0a16aa475c655026e19a2474c26d0c7d239e09b874891cb13e423f48e3825215b2470c5750431237e03388b091bb01a445845ff861217fc30448d980d21de246bc2d9072918462fd861091ab1f4c31e46ed8ade1bb2466c1370d6d22562ba8894918f15cc2ba86e0917713fc2a348b3894e14642a4489183c21dea427c2d9071d20fe1a883668f2f020c1c8417b82f618fc1e588b70f2d1ee61e588b68f2f0f2c2d487d30aaa1c041b4806904ae1a2a3a9c5490a960ca425e831087770eec1dc838e880315bc3a9431f88120e1213fc323063e0bf20bdc3cb117609fc0bd840108062324351440191921ba20bdc401118e179c13f88bb11660f2c0bd833f0f2e08040f081e30cb61b6408b83ab0896104c370887300d223523cbc33f0bce109c099883d0caa1ee425683ab109e112c2a4854b0772235a0bdc3cb02f61e5c41e888b0dca138c4488200907b04e4099869e8f2f179c2508455107a0ce441f417b91b222d403488cd096a05ec0f088dc82f7179c3c287970b3213a422b84cf02f6237c2ec828105161a4c2c5824491bf179c21b84171042151a46ec6910cea216412b86d8919b179c1e588cd0aae07840f185ab0db213441458541086e1762466c5e70f0a1e0c3cb869f09d223342a048d98a2e236446dc0691017081c1018133101523663cb813310b2222c36c88d584ae)) (q (ReplayFast.packedGroup 6 0xd541cc8455094214641c885d904461262583c4130b222c162e98af70e5614643964af788260d541cc83ef0a1a0e44556844700a6035403f4a7785b61cdc454873893b72c04581839f15ee29dc4ed875495ef2bdc39549db873e0fbc4ed4b038e4a1ce41d28a769603177c2f1875495ff070c0b74a77858a0cfc256830705fa29dc16f835508262aec1bd839100122bf6029807e94ef2114459800b14ed2bee28c84a10a820b9e19782e695f304dc40c4af78e4a1cb416c88a895eb1dec39f4aef8736278a3bec77d0c8d29c62ce8aee80930d5416284a307360b6418182fd14e20122579c84306f92bc636e867b03e207cc00382d100f20df2577c1ef0ad92bb61bd83cb00c222c2575c54d094611543c9880492df1c3c275896e95d30a041554ae789f60cdc2a04ae58ef61cd215fc2bf06212b8e2b786508fbf232c2eb85d5083e1f7a570c55115852b7e35287210e9623d43974add93ba1c1256dc9dd0e612b6609b855104012b5e1e580d895ab11540a1847a958304c456041638242058a569c1bb065e152a568c133159f06f40b54acd8a321262565c55111392b262cc8310958f09e43a549e38a9a15444f14ac580c602822fdc83d0bf61a32561c89b0e5d2b062688478957f154410081370c912af62b0814308f2134453744cd899a04ba55dc3f115730d545544a3986ae0c42161c45509f2201200ec01d058628e255bc13709b211aa55ac6910dca1b7c559c067154d2ac64098390955f0ad41bf4aad86ee00541bc49af86ee0de43f089ae87830f042b64aab8aa22aac1bc418188b6167c0c04aab80c20812554c39b0eb52a9e2a881fe954b1c5c39288f50e691c7e3a4871f11ea1cb2551c30f07d22a5a550c379153f00543ce4917922e1af427c8754953b1bac36f83fd0ce92a6e2a6884c95330b141bf4a978e5e291c3444a95850a0aaa549c28305512a4626e85ac951f0ad42374a8d81de027a545c141029a277a544c12702c52a1e077868a950b05143f24a838266081a540c28312ad25a60de896894ff0f4c53ec2b7118529ee09b816c84371ca403386688427086c2a8821294f302944eb4a77808e009a53ac4490c8d239e35188e70da5186609f85050c3129ce1fd831094e30b1c03c837a94df15342d3462f85a218ba536c5490642150a2acc2b70ab129ae274847894d307dc003479788260d743cb4a6789c20f5c2d64a0d893a125c2b0845d0f9a28340b1490b88260e84223462589fe18920c0c18109da145426744c38b3e130c12840bb8176242a532c56708ed26a64d4847694c7201416283a913511ec643b83e90b7514361aa87b0867b117c19e45098a120c34286492f8ace24ba40dc3a3103526862c489a0946b078c44e49478bca28d2437c45510dd0cf60fa833c9273115449c49239242248a302c4f50c09245e4a38916921b1664486491188b62442530c12702c9297e1dc8424809301240134a5d858a0dea52dc33105c5296607583bf0841295e0ac89ba94ab01bc00349bb894a26ea497c37706f200544974a5385aa0df24f4ca1f13d129462c285be949f167414c85d4949b09e43574a4b8272205a524c3e70791290642082d11482115c523c3fb07d60c42522c0f307b210ca521c553090d1316262856c9483210403c856706f9263e4c783869467137c40a405980b228ca1a6c321069914c6287853086d301941ee8368947f0f5413b8674947b0c9416b4a3b8e0e07043594a3985b20c0a51bc7ad06f128d6148851d0ba928ce07180928f630e643d84a31881e166c2eb4a2f891a0b72516c00302c9003600682d6945701a403186629453161444f4a278ade0a1c2e14a2589560b6424e41b3835e06cc0974871865621c202ac35f00aa0f22511c6ab144304cc34847bf874a1efa50fc58709aa169a50ec13914372864100455986d615642344a198ab611aa50bc1e10f052856044839d0f5d27ae1ec806311610f461e889ea942704e42718a118402283e2ab85a6941b148c14885d494170f5445249ab85b226aa412c5dd104928262ad877a940f00941824a058402156c236460589421fa2086c4a10c0903fe08680fe9407145422d8498903b22cc4ff881c9153128445449e793ce169a500c4130bc6174a4ffc5190ba603ac2ea49fd8a1e12224fdc06510e527e60e7854293ef161c26b85a693eb1ab427186f893c7080c4f185a893e7156c24349f188320c424f7c07306fd27b61e689eb8b1216a24f4c5a90b4e0c6c1e6861693cf154c23449e580c6081a4f1c06113c30f2c1bc48f5856e23d2269c4d30b0e169a4efc359000d277603388b893b70d543ad49d9879616a24ebc1f102be08924eac393071e03a4029809093a70c8c16b49d1826605c24e3c9c708ed273e1aa8376939b0fa41bc49cb858e209a4e4c54b0a8206ac294486180c621824e3c01705a5271619885329387136c29749c1837e05c2489c1bd122523d603388f4937f038421249bd8f6e11f24ddc455093526e62b58378936f21dc4af47e5895e1f924dac3a906f526ce36c858b0dd520ae0ec882a91eb04dc47a813708d926c606e8090935f005416a41298252058a45dc3e3081e111a449c8930646243a19ec185025d074e0e9833d117526b616289a908f526ae20987949353159c1bd49a784d219da290c5210ba926962bc84090b7d24d627189349347) (q (ReplayFast.packedGroup 6 0x28c42eb85d50e6e0ba439284170a460b2c102843d013a0184031837d005e19fa102c781040902461c78443066a0b7202dc39908260e442f387ff051e0a4c14880910f02016c47488bb12121dda017c35906de010401780d904ae0312102c3ed089a0cec02041d18ade15cc39e840108aa1bb41aa83990ada07cc0f8800705a22bb4556412981fe088c09481d10bce15c42b98575040a1bac3a8873b051e104c3ff8a310bb2158c2cc852306221e042a7884f15bd153e1cc8878840b15d42f3809903f61644102841313561ffc147829305221b9436f88f50f02010436e8341073e112a102c5730e6a04dc2a882710cfe018c10241d1844603fc094856f0aa21d5c3a68573026e1cf40e8873100ce08120e8c3ef06aa0e645554129813207ec2a88129113607421fdc33b06420c7402087e9011e122c11242e98bce15cc2b888c70e6e0a3c3e68a3111a107462b981d10ac616442cc859b0e5e1cec188884307320fb41bb41d18bce15d42b981d10dd625dc39d41d18bce15d40e889ab0ffe0a3c36f41d18bce15cc39288c716061d9414784ef11f104a62b9856f0dda100439e875708aa21dc56d83ef06aa0e642b68aa1139d03fe4ee822315c603fc2c8859d02521c9c39789eb0cfa1bcc42c826d0d6104a657180ff0b2215c42a8812907f60ba40e8854f13d6191a2a7c62d0401074657180ff0b2204a40e843fb8efa1d42174cae301fe04a42ce859103a21a0c3408a350ded0746565868882532b8c07f857102520744174874683a304a457180ff0aa21efc57a856304461c7417481ff03a10ba62b1854f026e2a9c2368061056a0df41fd875e83a316742a686f90e921c6c21688590bca14642d382b50d6e134417481d1065e151a38ec9db100e1c724edc5730aa22b92403c573155e2bbc39a47bf95c603fc2c8864e82532b8c07f859b0b3216742c88571108604a43a8842d0df504a657180ff0b32166c421859d0b22158c2b081290d0610b437b468395d616642cd88430b3a088c0ff842d0dfa1bc42f287be885b158c3bc87d300c2201a0ffc8550c8104a642180c70dfe0c4454b837d00f201bc003861910b21af207fcae30aa204a439380ff113a19f207fc5511602088c2b8872b0aea1b7c2f0872d0ae61c9404c82710e5e03fc42a871481ff214c0b080ff04ae1bcc34180fa80170b64251845506b60d740038311059224e4190847b00160c02094c57103fe04a4216877d8e8227ac3424129825207fc2b88223085a1d1c50989f0885b2b8c2ba842d0c76088c2f0864c8e3b088c0fd855113b6239c100442d83fe04a45578648825307fc57185750ae615c41118129085a1d0439986e30d0211541aa806314e21de437b442d8aea15c44f586850cea11542f0868715d610b2094c1ff15c615d42b98571013204a43a087330dc611541aa80490ada29c40f981f10dee001c16880790d06228a094c1ff15c615d42b985710446026438e81290dce1cdc3a7828f0bca1f342eb851708321df455b8061108629cc4514ab78aa2081409989f184da1ae23bec28f0bca175c20c8355155212b43be87de825315d42b98571044602642a6845515d629dc1aa81290ada1ba40f981f1000e0b4403c8ab70b511c760ff85730ae227c439b835510aa2bbc38e49f183fe031c571857508aa2bac21688550db910b62ba8573085a0d5442a856d14e22bc4378868387961f4a216c8550e2d07fe21681ff0c9d17862f285190f9907fe111855104e21784340873f00c607fa2f0c22304e2218456c8682885b2b8c1118551085a178444e86888bc315d42b9857104462bdc2f08b030e821ccc371828f0f9a175c28f89f095ef2bdc1114b0795961a12581c3f90a021f7257bc5e10aea15c458183f907d22bdc43083110cea2c1628f87cc960715443ee850304061e14031867095f70b1422a84a30c0a201439c87b706aa0fa45544af790c21a1256ec847062110b62ba85730ae2026406382710e8a1bac3a8873b051e115402483550ada1c8409481f303e21d54003833105a201e41be83cb152e147c2ed840508592ade1e588a2955f153c55b4aa588b215b2094c9470bca115428c84a10ada12643e68128941b0b2c282847e93b7179416c8519094e28323bec1db06861d4a386c5191401088e111870d13ba1a62386c2230efa2b8c2b9869b073207ec04c89ab0d4a0d544f142238efa2b8c1118add0ae61c1c20985710e1a0e643ca82d90e06027403080630cf20fc455782e49357177c57b484f873e213a3dfc99915f5088e4ee877d15c6026457f82230f7e26ac55289da96031dec3944aa58826178c2ba857111661cac36f85191402176456885990b36232c35881d30621276e2b985710aa229dc57249ab8ae61ce439688b386aa0e644f147bf8ae615c42a687bf0bc60cfc4598413073e276422148b38ae215cc3df85e303f615445818ae48f7f1ce439689ab0e9d088e57f85750ae615c43be8ae3013207ec58082230f7e22cc39787510e761d543a583550732146409b8a0113ca166454b8aaa916715c404c81fb0b2222cc2b98aa50e721d9427e8ad10d651efe58085730ae21efc39787510e7626ae1d289aa8f7f15c42c887bf1167104c58247bf8ae615c439288c70e6e1ce41d283ef104a0cfc3df829f1166212c22142239602276c53b8413160e1cbc37587510eaa) (ReplayFast.packedGroup 6 0xb1455d84b115520dec1f683e300fe0c4422b884080931544024811f0aea226c36f41d18b22177c2e9411f80921bb40fd8099003a15d446389ab0dd622cc46340498a1a012408f802f02b200742a8836f08261c6c0e885191586086c01784a50aa20cd41008a6f0262134443e847e866b154444d871483a300bc00e836f0aa21e9c0e88ae10437086c2a6855104062134033872c83a312a40e8421b8132086c101411f809214340178159003a047c1cc835513c600742a8820306aa0e6403080630f661a2208fc5730a9a1cec21e8735023e0b6c42687390952146424e411f8ae610f439a811f0a322a6c39c411f895615cc21e87350932158454d87390bc6047a0e8c8fb1401047e19f89ff0ec2203c02040498a1a15bc2a887570dca15bc2b9873d005e056400e839906aa047c391862d094a11540e880490932131c1c8840d0eee0cd2316c5510e9a080435c8a6e823f0e6425582d9023e126c41a845b08ba0c441f6892e8a1b007428685910bbe1c64140862d06de104c2e9851913ba1544382872d0406018c33e875904f21ac238dc39f09560b6448e849a86df15cc1b7462d8e320a042b9801d0b4600bc04c81fb0aa226ac383862d0e72080c031867f0eb20c9238cc573003a177c2c88551104a1ffc2ea8a310e72143c28f83110e321d9444d87248e3313442838a3b0a5d14362b785510dca15bc2b9873d003a143403088b88dcb226c398401d8aa2226c00e86428d0713bc23e46818ae215cc39b401d8aea00740ecc1d90c750e362a6855104022b042d341d9845a00ba00ec63f0ae2192c2ba863b15c61a0c28c802f09521a040ec854d0aa2056400e8499093a15a422a838d0e321cfc10085a70d73119c172438d86aa03dc4f1838d0d432ba411246838aea18ec0178ae30d0205641aa81d90a9a254c3a1884d0e7e129422a89bb083e12642b285cd13c60e34112401d82b20d541cd899d05b212ac1c7849b1222106422e8007003a0c42340c1d90ae62b8c017854d118e1ccc0ac89eb0cfe10f439a884d0e7222e4254851900c2280c24e849905b6159c523860d86f20bb41be443d95d60b6c4dd41d983b218fa20fc4a508aa210430641d98ae22b8c2b78551083e07643a885dd0d0226dc3ee874709fa10f2340c57107fa2c1a21ec7830d710766571857503b21b8c375882505021dd20ecc02f15c618b41aa84a90a3205645018499093a15840ec874501ee22e40308063087a0aac1bc82810716176a0ecc5dd0fbe174c0ec841914da0c42316c4a90a3215cc463873b02b216442ee8825093a27fc14f82db1056207220fc571083e18b44a987408c5b0d542ba8ae3005e15444a986e30e8a164410180630d020804316873f027209e435a462d894a1154520860d8f3a15b2171c31705c510f61b1876f152d107e2b985510e661cec39c80f704060ab40318a3b04f219fa192c2790d65088e22a82c5100a211c3db42058c3a18340e24129908611ea07fc35d0ad901262b785730e7a0d5420084550dda00bc0ac84a510821e742b688770eae1264263808d157a001c42b812f08f606c442185a1031500be2b78551044600bc35385710ae615d4350869b0d220a3c02485e7082628c43ff82e90bb20c4429187810a9e080c0338698809315bc01786a7044615d4348828f0ae61a6c2b886a101fe277434c80490d3e2a6c35185e50a32178417485d90b3a166c20f8693062220842168325063a151a024c02f044615bc35385710d4215cc34d85750d22081435184550d3a03fc4f5866f01320d540248a7102521a4a102c28f0bca146425085e105d217642cd841f06222084536412981fe00bc34b869d01321544198820300c21f4c1e58929114503fe01782230d4a09c43378259012328d431e402f84460a9c07f8129005e2b8c2f380910ae215d40bd8205051e231c37386df08260f8c1fdc7770b32147c2e94205854e05ec2b885e70a9a28c419d84130ffe17642cc87770e521cac28c884d0e59024611180ff15c6179c0178091051e0a442ba88c708261e0422383991569024611180ff15c6179c0178129013215342b8809107f6104c3ff85d90b3a081431680670e56213421e462d8132088c07f802f15c615c404885e707f6104c2ec87ff0b3a2a9c102443d81fe088c57185e7005e02441fd84130bb2148c28c871f0f0225d2102c2050e8d0fee2b9873515661c92048c5e714620cec20987ff0bb216640488310867715cc32240918ac6104c2f383990a9e0244291878085d31664582402f825203fc11182a715c6179c2ba802f0b32166c17485cf051e0a4c14888c7062201043c0854f06761b7c0bd844885d32b8c017859b0b32167409480ff04460a9c174817b0eee1bcc18883f5146a19f2174c22301fe2b8c2f382e908261764017859b0b3216742b285750ae2026419a83fb00ce10f4102c523040910f63bc86fa87f70cd42f384130bb21cac36f83110a460fec41d43358732210c4e742e995c600bc2cd85990ae604a407f8223054e0c44174817b06690ba62b98ae3005e166c2cc85630aa20ba41b7c9dd0e490ba6421805b91020df2017c575044603fc57185e702520a9c04c802f02f60ba43ff828f00b50ba62b982e9066b0fb439242058f0203ea017c22301fe2b8c4ee8575013200bc14788c700b71b7c1aa805a805f15cc2b885e70ffe)))) (q (q (ReplayFast.packedGroup 6 0x1bfa244c0ef0912098435089270d3d1a8643f89270d6d122616480d700310d3643f82790d59054612284810052010c044813102a2006c14a834d05ea1e740038121044a0a0414b80eb07220d6c098898910321a4c37f8919091205c435689210dfa06ec09f85450df2143c3bf434d8112219c1ca856b000e29640908224852b006c0448245114e012417a879d000e056c1128281035206dc14a82f99312206434986ff1232122435686fd09fa15120a8c4810052010c044822b016603bc07e810900822a544c481510f3a001c0ad8225052a18f20a8c017060e0cbc21884050722159c1ad82f902a2098413c86fe85f311dc1908997069900de23d8479056a0b0430a8367006e2b5a018c245090200a4044803105f2219c43488a7072a15ac01f8405102629641128a6104a21224243855308a2170c14286fd095a1be2177c81902da1a4a018c245090200a40218089045602cc07780fd02120104018879d000e056c350403181de249c45382ef0e1a006401886bb0d3e21fc35b46bb895a1aec244c51109111c36386815113122b1a386c131095a052c38686bb8d4621fc35d470d8a22120c2ad82008053022416e8867114e0e542b5803f007603f452c80b3044a28b4014424584620912384c25f0c791c063688a0b0d091bb62c7893c848b08ac12246e7835a2982122c6470ca21b9c1ce86430ca20c94122863e8a9f1a342a742458c8e194412286e78d1a191235cc6570c85153e365867f14161c92122c635073a091435f82630d7203d443f86b10a9e1aa235cc39d0d711b96142863c8d7f1ae44ab82850d86153c37946b98ce6153c33e46a78d361fdc349468d88120e22333ca5b0da5195e45f86448c3f18cc2ffca290c9d17e64c486888bc303d443f45518aa2173e07a8a950c79154633f87f70ced0ba619182e88a9f282c3194401880222dc31e8285152a10a445544018e761fdc37f43fb8c0201aa1dec6b30fee1ab21c6ca0908d5091613c8265048a1b5c35386bf10b21c02122c2450d1e25943614245871a1a4c34681e30b1e0a1440c824503220aa21c6c63d050a0cee48c8636864b262432742e98c0a13d4169801710dd076628985be83a3058414a8224808707cc1ae808d1562017a00ec45d03b1002e00585710c95002e19285ff046218d4174804300162b8c0e885e7054e15d400e88c70cb61bac20983a1022e23a40bd86df11760fea174c04300162b8c0e885e70ae600741478a31045e179c174828f054e05a4332866d0622104c3ff85d90b3a148c3c0854f0cc605ec07d41d183a20c962ba863a83a307440218169003a15443368325067623ac100433b803a199c2a6833b003a2b8c2ce865d0b361664421842c864b0074571800b0aea196c021866d0cce15342f0866b109a19a4192833b92fa198a192c455003a15d432d85730cca15342a883550ada07cc0f88203000e018416889d906f9010e02181d1001605a42ba8551040209bc51141d1845e002a021c00b003a154413787850cad002e00e800b0676010c1d08630808718fc323800b008617fc19d839d064a190a021cabf08aa118c2d1833b00161544021839d0746080c10087850262074448b886f0e5a1aec03482790d0d07462a882010262191c3208331071a24a423e4043803a154433382010f0a04c432b850310de19ac0e1827910ea194a005cae30aea15cc2a885ff0016173c38386db08261e5c0448391072a15ac2b1835506b610043e887050f160a8414c88cb018a0744388817b117a080c222867900c2010c06c41d18826074428f83bc8b9f15d42ff800b0c762b8c19d841301120e441ca856b0ac61c343e8828110461932200c523053e176a1dec4130bbe1e2c48583f3123d002e0058abe809f0d541c8840506f20f2c217400b8a9a002c0278709077a25f438843bd8016013c2a8820300d219e43c28a4c871b134428189610a69013e0058647009e0c96200864e809f168c231855115fe080c03482010f0a04c448b886f0d0e09e435d400b8bfe2b8c2ba857300161c1c36d83bd0e09002e2ff8ae30aea0c942e786df0e4e013c39785750dbe1154571800b0e2a21541c684a10e59013e393859100161c5442a804f0e59002e16c881b0946214c488815f0015173e2ff857515c60ef41aa85cf13c61baa2e7c57515c60ef437185910ffa19d42e486e9009f14642ee84f5009d17260e18874877b0d54286845501120e443ce856d0b3217242e783bd13ae1ef2192cae30ae615c4392832514ee2bec575873a864b15cc57187330a56070c192873b0bf22bac38b89e31046158c30f89c4864b070c2b9873310ea05ac33f8133064918b6278847c8bff0074318450d85a2209a1dec37b06f20ef442144c785a211fe0a5847c887b12a44fc404f88aa128430289070a82150c3f0804f0691050e0a187e6880315344be436f87fa27ba19ac04f0a8505ae0e1816a843717fc07c41d982be126a08fc909108501260108040805f12ec289401d803a15d40ec401d8aa201242b8821b009215c42ba86e7003a10043408413005e0e641aa879507220b74047811f0bc612cc19f882b08860f8c3a9411f8092007420086810ae207ec04c89ab0ea2047c3a38a9b0e9d047e02485710aea1b9c00e84010d02104c017809903f6154408f821b91361caa08fc39906aa1e541c882dd011a) (q (ReplayFast.packedGroup 6 0x12263c6864e821304244a084888e8705641124489891218e239fc0f10f4225cc156448989121d0c39f87450eb225223a2c28504ee19da3a1c25f09111cfe08486a981e2027a244c52b0ade1afa084c56f091214ac084873e89131224084821289131aa429581090d7e0aa40e086ab091201a435487418ee218ea0a1c4a502851aa629581090d521cfe3ac86bf0e3718dc13c86328043099401046a98c6214ac38d810905521aa439ec06901f91aa60e0852b0d7e1aa413a86388d5308ac354473789561cda07dc16901f5085600582148e6f0e8c447451188aa144239ac3a913951cc62be89268e57129456a42c389420b0a30cc4590c3107460f781d08e4f118c48b472386c62a8a17bc32705ed1c760d68a88828711540a1471b8d7e042415481c102550426084871b0e2d1afe327864d0d7e1c744a082870e321c6c31d471f8c46102e45f840a8e3b1afc142899314661c74361867704e61ab238ec6391466096e12d86368d7f16142e086bf0b4d1c6e11886308e33193438bcaff0c691c361ed84e10b491c062818769028512fe30a847888c312fc23046fb87ee2a1a35fc52d05511af61b282068d770514350c5e90d411ae60e089c28d6f17a425784f50ed211da353c3a111e11a8627a87690fc90d361a686ff04ea1ab21a6c25f0699187e30f86468d0b1bac11486a48c3f16f4153861e8d070d740468390805300a42a3461f92a6006a2ffc4ad0a89006e00d86308b8704dc099830885d3257c17486048b1b115c23c44078b1a101c2e145f98ac616842cf8af284470b1411188448037006c328455b80ea1f12169c8ad05a5154622b86828a9f0d5c4e64511894a11ea249c3e90f6d122613a86c0886311740fa87a8802f005c003440187d2210a043c08707290c9613b846c860713ac491401b803618fa17cc0690ee1006e0b2801b0c750bde00882d4852b126c24b8121134509160f487a882cb0a1c1094109850e18ea057c287050a1b6200dc6510462006a012c025058a12c4181404f88ae133a00dc6470c7e18d4115804f003617fc192863300e6190a00dc01b015e013c03080fd02c9006e057804f00360914084807300ea01b432582950ce6001c07a8ae914f10a56039868d05ee19fa084c0af04ca153a057c04f003609141c080af00e601d403683550f3a001c084829512ae18ca14ac281050a29e437d41098f52117436882f70d0902be027806102121afc24486bf0ef209e405741098702006c12282950d920bdc08442958112006c12282650e020a5417c8672852b0e0412282f70c65013e0278634844705340a0829482a3128c111404f8456013c2e7804f0c6610c4200804f0862059412281510d7110c61228431064a190c1aa89e1116e193a218c2450ffa013c35f843109131b0c4ac846d84f21aa2218c04f0d7e2b441dec2790c6d013e115804e869b096c35e42f184ba19fa027c01b05e209142ff868d01ea0bdc36886cb01120be402786c885f303d43d583d5080a0e4446b834f0d8e0d9c43682b5056e1b4c30286ce85ef03d450582ab0502192c321864503de022411287af06aa124c3d442f18d1a18cc31c82650c8a09145688297131222dc1e587f905e10bd6504846c85e30984358429784c21af200dc01b0c8d0a563ea8006843b06f4356416582ca1b2a0d9c4511269068616284ad05f905963fb86c28213099433e401b803618fa01bc4ad14c5006e00d822b006e059408486c90d8601cc14289570ce506663bc869282cb00dc00d822b090209140cc86c90d861fdc365808902c9066601b801b033209143218401011212040b24199806e006c122819901121a9c321855102a32b440a84199806e006c240824503321a640b286a6833300dc00d8481048a2b4432181510aa205963d7835505ba0e441bc837b07720bc421080e1016505463fe8279077900de11586390c6a00dc30f8ad10257098c31b403784c22b4431b401b8c7e006c052806104560d8c12280370d7e042434786c30b1e0a144ac87f70b861aa4365840507220d3c44682790da9042603080fd8ef218f2057ca830d5900de11580370d1e262450586a504ca19ba01bc037008708ac31c40378036018450580370bf2098c5418670806f262400d826500c2098454186bc8063098431b401b8c7e1a34322822b003618e2014c32f0865006e115801b1312282c01486890cde121c2ad82630f0a19c2014c3630d7d00861318670803700c40958245090200a407e801b0f3a042401080af02a2010c0448199006d04ae1228481005203f400d879d021202bc0a88297006f12040448989034200fc12280290042006c1128165025600dc178847b124e192201bc481005202244338395069e0d6c409803705de17ec13c86a5026e1d2a0ccc989007e1204140821d043e03ac0728391072a159c1a7835b000e0bd40978037036605fc294827903321a943a5813705f106ce0ee818b0bf6132417c41a184c2099435e8ad10d4904261228481005203f400d80af02a2010c044822b114e012414a82f50f3a001c0ad8225035206dc0d9844f0ace116417b85fb102610841dc80d9034215144738511090503f60a88245090200a4021808906c602cc07780fd021201041a680070f3a056c11281b30ace11641c8840508420c2c16b8307065e10c21a6c0ef13122a542448693069a) (ReplayFast.packedGroup 6 0x11b414b420b859e19341b482810b32166c105831105a6186c22489910c65112619c82290bc6160c1b1809907ea112420285cb10221a6c07d80ef0b4e13442a381bb0559186e2cc859b062207142f7863285a7178c2c1875f0bfe1bd43c6867705a611222ffc75f0bde071433b42cf84160b3c37e82830dd10b3e1b4820b05020b3c2ff460b8c56151a304c5990b360c442f781c50ce917fe2f185830db21d7c3c686770bde1bd430d8405089117be2f1841308930ce41fa85d9089214743ae459d8eba0fd43b9436986d212ee07c865086d30a0414b836908db162c4c285a886d3027c07883690b161934220c5a709be261a1b4c5e30ffe175428c86810cad0cee07d869285a7101440842cf850618ea14bc20b0c7905c6415817084c3167432841c58f1a15541b4419d87b62a4207cc1c5128615bc14b82ab01de0aa4130819d0d7e04241b180990b0a22dc40a88ab0b820f2c1e783db09a2101428784bb01f608143eb86490c6a15bc30f81bb01f212bc0a285430a8a11e443784410ace0b741c78656852f1b94130c94304171aa43a341c58c9e06762b7861f021206740e2820b0d5217bc10ec6fd0cee1b0c13c81530d5a04c409c86a10df1082e3548966838b097c4a1419d8ade187c1b1819d038a063c13a86a9052e241413c8676838b168c04c81c5041619bc34983f7050a20cc345420b8b46082c142895905561bec338420b8b4619dc35683f7150e21fa0e2c0f1119a0ab410e8692833b1aa43ef41718046014207cc33f0bfd02de084864d016e03e413a81c5067605c207cc0f9033a1cf431c41c58dca06763e88043016e03e42cb87510796097c452863882e7271c23c4171821219340b880f9018e02dc02187d1054e05cc31a85e90d7612bc380827a82e7165c3a883cb07e6097c0b988a50d1d05ce27a85e90ed207120b8c0f9016e042402187d10c9a031c15384f50bd20cfc25687690a9611e40ce8171041609ea0b8c13104be17140b9868e81f302dc38d80f9016e06f413089590cee097c0b881330fa9098607c81bd016e099437282a881f302dc318810900861f4407c82610c9a0aa40dd80430fa215bc27a85e90c660fdc3a885830b82143c31a84af0a8509861428287059e1ba413080ae859f0b3c34382650df90b3e13082310d2509862f484f50ed2165c132895f0cde0fcc0e2c6b7095e0b4a07cc0b70c6204243e881c50426098407c82310d450716142828704c203e40e286fc84c31ba43f38674838b03e4132868681f31f9c118866e816f193c4c981c5016e182c45b40b7850e071407c856f0d7e18c402187d1116e0f2c1e783db102a11b405b8261015d02de268856f0b0a0a14140810908c602dc35686f506120e8425d85bf080a1a0c478884910de0b7205bc56f0b0a042423181ef0c8a022411280b7145e182435340b783de022411283a109a2118c304868311e20e4405b82dd06b62994338818102be001c16783108c1310143df85be816f042c04483a1016e23c422282dd068a074402041c5838a262c31a40f98ade1afc31887d101f21822305c3db079e16142b781090086118c2e087bf102918262b788b7079622ac155840501de182a07cc99301f10b06472863681f30a1407c86310fa2010c2b786bf095a0eac2c2810908c622dc1e783db102a11b430480af05821bd2304c2870756161408486450c12098613086aa8c1315bc23182c181120c2426884b9097616fc2028391123e0b04532446d8ade22fa07cc815116e0f3c4c981c50fa2109c3c086350c1203e443f41c58c9e19ec23681690fa2109c0848993038919ee327846d0fa2109c4c988b7079e0f6c15589f7043511b63188287060708c431d40438086190a14bc46d0ce5098e36882d90d95010e02182630425010e31d86490c620a5c13187d10e12010c1818607846218d2181caf9026e1714303891902120c0c33d86f08c0f0adc17a45c580d2081a244c2750c6d0c0e19f83ab0bd20aa415581bb01de1fbc22583e5080a171428783030a8d0a5e32484890c62098c3e88427052e010c34486070c9d1a2657c86bd0dfd0a5e244863104c61f44213840b052e181c11886a48c0f04243eb81c585520aac0e2860701f10a5e48c86bd052e1a2235ec6bd116d102e31c822b0c61098e32182870c760a1431e840b0c62098c3ef47e78bd21fc23efc2650c651c26084864c84c71c240348231040e098c2fd4709850a1c2431c467b85ea0adc132867a8fab0994339440b88161f462b7861e84c3098433a46bd826e1af417a46238c6e0984319440b8c92102c32142f5826e0bd2205c64f0ade04242138585143e22dc38683cf01da188c3a2840b03b11f3609c8a0485e30bc437a47bf89760c223dec3db06110e0e1b18675153a0e0a3d4c1c10d4510c621887a88f67079410b47a994d21ea21cbc3970f460f22017c815116e0c6c1da802e8f2f205445b89f70f170c6c1f0478189ca135c30e477d89ee11da3bbc5a10ad91d962d08842890712ec229848287070e0c1bc4761955a28da1c1caad14a90d4e1da835307051d5e22b8a6a8ea70b14258855b8f9e156c4d647518bd2257a3a7c2d100ea0dfa3a6c455094221bc23b801d002d02de04280b68e97158c2cf85a110860dda0c2c2f701b1059e0c2833d099e06d40b3474784ba18ca3a2c56f124d122624485850c9d))) (q (ReplayFast.packedGroup 6 0x1ff622a856c8ff3172c03882228fef0b6404147f18ace11f23f7c4f50eb91fa628c85d28d9b0e6c36647e78b26116c28a84ce8fc712a42f581d709d614542a1467f875219fa3f0c45d03e215b23edc061108d1f6627787dc8fab06fc4e846a7865e1a9a0eac0770d69007e0ea801e8a13063c28447d186aa15b23e4c3d30b591f061ec85ac8f7b04d443247b582aa12723d5c39b071d1ea60df852e804712cc1a180228f4f12a40ac849a8c97147414885d885af0b5c32545cb8b96192a3c6cacd0c95019e033864a85a70b4c32544318862192a3a1c8370c9512063a1864a82cf12040b3474d8e9a192a230c48108c11e0652b864a8287050c32542238446192a288c5110c950ba6174864a852b0a5432541d183a2192a340c4810d011df63d3864a887b10f432547758fd2192a20fc41f0c951cae395864a803b007432547378e6e192a0a8c1510c951b9e24086e685870b0c32541818302192a3b9c8030c951da6512864a821b04343254765890227223afc9070c951d76437864a8c0b181432547519152192a3a4c9390c951cce4bc864a8e13260c32547019302192a37dc92b0c951bde416864a8dc7211432546d190a6192a366c7d90c9505760ae864a82c30584325415782ae192a24ac4950c951236246864a82ab0554325415f82be192a16cc2d90c95146e28d864a8917122c32545238a46192a28fc51f0c95145628a864a891f123c325445d88ba192a0acc1590c9512a6254864a894b129432544ab8956192a25ac4810969128e251864a894f129c325449f893e192a24ec49d0c95126624c864a8937126c3254497892e192a28cc5190c95149e240852689231244325445b88b6192a22ac4550c950b7e24082de8a53120429442dd89020b72250c4a10c9512de24084b68d7f13a42a040cd819a027a316c14908ae18b235ec58b133d1aee1e986b789b216b2012c3a900491ad61aa839d06f1156e16283a90ab51ace1b6887e8d5b17743ee46ab83da1f022d2c589079a1692353c4df12291a862c787b48bfb138c4f3455f86fa0ca416a442b89a22a3a05bc021016d0db626f84d30b4e16b429a858908560db2232c61511ed0ede09a85fc872704cc26f8a10864f169c18d83e108ca0edc2af42d788aa217a073c3c301cd0046008832705ad020e1ae808307251a761ec88c8898b166426285d48d13028c02989b08d0f12ec10045218b32148233fc753096221043e44573801615cc365467b858a11f409882068ce3070429a438b87160b6a12ec25d0cf119be2cf87648c3f161c26a85a48c370d0c2a4452d850a00be2c2856f1156170415488150a5a00ba241c5a70b520c6c24183088c13078c3c145ff849a06bc0c345fd89c621422fdc70b0d5e04d434a45ef837a1ea22e6c5a90b5a162c4fa45cb8f3e21122cec35906ae03122c6c8c712f51566278858c88a7210c3be436d86260f8207cc2b70b8d008607c80210ca10b3e2b9865684e7143c10ec5710efd054e2b88926823b155c4bd4021804203c4229406789d62432010c2730042177c16740218c6600841b6827304ca24142ce86f680430db4139821d02a6019c08e82030552078c0e080210ced054e10e836d00ce09cc44383cb02a624143ee8677004204e43ed421d86da09cc1328279043a241408e87590d590876139827904ca0fdc1b681fb01f2054c48286fd043a26dc2fd44bb83c2078c36c4453823a0aaa1b6c36d0c710f9e3db86cd09d61d2206fc0df05450db64b3827286d30adc2ac87e306d9008e011830084e709cc4a142f19342154c22884530b521ef42d3427386d2193c31982f112aa047413983e712321aca1f3c11d1046167425d85fd12fe178c20983e70c36175a25dc11d12310bc64aa827305e218dc08e87590c990bc6178858b0976167432344bb8bc6172c15084bb1196104c2e883450d3620ac3c985468b97172c114869a8b97178c2f742f184ba167437b82f10bc6104c25d85ff0bad0fd627b84ad0a810da6327863312aa0974167827306d219142f183f486d304741b486ab0eb21ba21fac4130c120fd42c1859b0b32173418887930b950fd63048413054e0fd2304c7ff06d218222cec11d0ee91106114863487cf0a7c465875d0b3a1dcc1f38ac9088112ee14f88cb0eba1dcc1e583e70882160c2d443f58ba606dc28b82a30eba03941fa84bb062117be3ff8a310bde2b222e5c3f506721f2c2a344bb86b62922236c1c10c9911062e9851706220fd61fa896c86d3084c08ec11d09750b4e3f085010fd1047608e800b117e03e41698877023a019c140809f01e20b3c400867f0406078c13286f484170a0c375411d92aa0a0415382d3023a1b2c105873904ee19fc07882ad04ea28ea105c0f910ee17742eb85d5080a145c13b867f04161eac399420b8bba28c418884fb07e61f7208ec2d306d218e414080f910ee2004141811d08820a041058229129618d2105c0f910ee200437182770cea0194431411d850203e443b8801023a09dc498411d85020a0c236822901f221dc400824304160d8c153809904ee047434583cb04ea16dc2eb8405085e1a7443f86b488db03e443b88010dd21b8c2ee80f70bae28fc224c405085d110607b864686d318f431c825f05a7082c32742cf92a6191a14bc6cb04be1bd2105c9410c7212ec10583690b060714220420b8416) (q (ReplayFast.packedGroup 6 0x177c40d855f00fa1184238837c8abf000c22c820d0abd12ae255880e8963116425848d187d216541ab89ae905f0fa4417434382160e9c1f8844682e30d0c0b848cb955a2bf41bc44cd88be13342b648bf81c60f2245dca7508960fbc1d748b9882229d2459c3c5079122b620783e514e91e363c68519094e1b5e16d849e816f1b2405b86d68ef3051c00340c9952a22ac06487789157163c142895c851f0a3c32848a98b3e16ea222c4250889229e2b8898e914713643e0488f822a0414020427b831e09ea446c341008121ee06a811a853b174c2eb88cb053a06dc06f4879822a0d04225442b885616ea407c45d02aa203a437c1e1042d21a62128a7490cf0e94431c33f0899217e185833910f629d2429c3a707de1e42017c287005d1ed619f854084bb1ed4129825c8f6b269c377475388aa129442087b5000d102620485750711051e0a3875290a3115423c46a3894a1284351484f84b21b12422c25f04d61bba41dc5eb0d7d03fe0f680fe8ec30e7428644b189621f3a038c001000a01c43b0837d074a0b52416c4e30b59206e1f785ba821f043c02047e588ee0c742a047bf881e1fa2290c1a90a4111ae1f985ba854b146c28c82a4889f11ac22786748f570b641dd479b8ade22aa083c10702320102368c4d910b51afe0ba895e8d630d1422546af807a0d22259c4b310351a8618d87be8b3f0f941f983108303115428a8757105213a42cf84cf030209d40918016872b0eac04486d105b20e540b0882c8cfb139c08c81070d4104a63ab81288cf30d5c1f1875a8cef0b1455c88290b8d19d60f3856c8ce7145435f465f901a1a4a329c3550f550aee30882ba8b8f0fb42d8c3e306210f06207831082eb05d41e0863e8b5f00f4294854688eb08bc36043238672113213ac001000a053a0bac26b0c7209c413a813102ea165c10081e308ea081a13cc1450c6909d613a86390b2a164c18885610a0211f415a81750b2e09e4101855d03c60dac379427984f205d42cb832303c609c423a432384f205d443b859704e216bc51583228b5f11d4117880d0aef19d403486de88eb1bcc0348676864719f444d865284f305d413a859706460f0434a86c50e0a1bbc0f188590d5e080c03482790cf10f060ba8877064b02dc32143238ac21f940ba827510ee16542c985970b060c8c18886c50e0a140423e82d7056a0c9411885c70cbd0c8e2b087e502ea21dc2ca85930b2e02dc18886f30e5a140449682d684eb05d443b85970b0615843f9850104ea09ac13b83230fca0b5c1148237064a02dc31886b10cfa256c39643258dde1c3c36d82890aed0c8e3f985610a0211f4191827510ee05d42cb826b078208ac19280b7078f1bbc40686da864b1bcc1928698878309dc13585a30d1603bc1e383c10d310f1e13580b712a2197c050c06501410f06382867d0cc6253435843258e0a2564358420f816e18fa0bac5950b26158442189bd02ea164c2ca88430ac616c43f983f906fa0c9410783c70d1d0c960a087ac841f164c2ca88430ac61fcc1fc837d00c20f0423a813110ee165c2c185af041e15bc3cd863f040e1b0c142895910460aac2e082a9064a1b4c28781bb0ce6151c07a83388f37164c2ca88430ac61fcc1fc837d041e16c40ba827104de053c05688028b6316542c9856300260c441fc837c8783164c2ca8843078105d62c98595108615840ba85b080ff031c03f41758b261654421856102ea1e6c23e45b18f6e11da1e3c5970c7a078c2c985951086158c2b0877904020184098837d0b6211f21e0c5610f3611da1dfc3bf07810f161e283c70ad920de0108630906b26cc4be4833873e0e3a416c3a3082a010402483410609209e19c83ed088520961a287ec8ff30e943fc48058946115440247ab85b21eaa026c447009a110a40ec4131319206e19f854a8fef104c2e946a18082208428d85488b030eac08b844c870b16041c2468d854e2372325c4db1439114e1858452804b0ea401245798af21a320b8c03b02e1044e1d187f6803f044c00f46478af61a821fac33707e918861d286208be31794325401b8bd6006a213c4270be117d621385f4875b109c1d643ff884e0ffa1d8c427076117de21385f68693109c1a44347884e0d1a210c4270841108e21384228897112c3234445888a191a223c4470c8d110e2218646889b11343234115822a191a08cc1190c8d04060808646820b04143234107820e191a206c40d0c8d0f961f2864687c70f8c3234117822e191a1ccc3990c8d0e861d08646873f0e7c32343ab8756191a21dc43b0c8d10fe21f8646868b0d1432343418682191a19fc33f0c8d10de21b8646882b10543234417882e191a208c4110c8d103e20786468827104c32344398872191a19cc3390c8d0fb61f6864687e70fcc32345e38bc6191a1f8c3f10c8d042e0858646821f043c32343f787ee191a21ac4350c8d0e9e1d3864687df0fbc32345e98bd2191a2efc5df0c8d179e2f386468223044432345ed8bda191a1d2c3a50c8d0e3609b838c803717742f4801a902713bc402438d8b7613441c648118a021d22407c2d90935006e31f864712a6002c00d4807858a0ea43e24803800a000c03f480185b22752359c1bf00421aca3a9c4b110b9088e1d48222834f069c0b14025858a1d4c012813d028e0b7c003835500da0dea3ffc9470081) (ReplayFast.packedGroup 6 0x25e00a803d0b2217a43f4800509f613f418888ad0202011c3218067849e183a023c5910ece190c1d2835708c209ea00ac0050b3e16442f4829d14e900162c885e90a2e174c2c884eb0e92145c40e85e9082e267c41c85470c1614844158041008e268421a83f70c66001403384cf11de0b7c2b48457098a12d417f82b5002a1dac321822b0fee18c41a8806506d500564d084eb0b22145c00284cf08ae1d2440e806705be17a44cf8547082e14840208047086a20e441584b505fe274c000801507ee18cc1e5884b012e02cc4d340058996105c2f4851709d6267c2a3882b10421644290860b0e92207418785d50f1a1b9c12685ff054600140f8812309991e363c6871d02be293c0c349a78c62190c4fd87f6934313ac356499f89d610dc35647f78b2217a43fb8644933b17a427d83f30a8e0c8c0d4884a92c306f44b0870e932f002c2bd86c0931b284c31c49638016258a4c2c6511307010c31f407b80f618ca2adc07714ba2a2c2ad4981857611a24bfc35507362972304c6090d1d1efe3df865092fb102434d497988c625de32883630c0f23ac31f431d9426193a085c10b0c6502b61f7881b0fe6243c056831d0c0d250e2268a5f08951e061e583d906fe01ce039863284db09b4319473787ca250a33fc2c90e6d12c6162867f00da0d644da441f8f02129422a841f108212c247ec3f10c6505f6031863282b7056c0be88fc8223044431949758e761ecc37f497395f218f2096c12d0bfd216e2f6881a86a707ac5524313862e0f82171c35307c20c4c17147498bbe206a366c4f90eb9086e1aa86cc833b137c0e089a1033a134c15687c90435044e2558113000d1abe2ba87888a63103c2984677836e223a2a2c6af0a8913de09a84e310b5119609f846483430e9419f84ad058a068433c867710520c4416f84f70e9125be1bb8aad05aa0c2c19c8827137e11323e2c9e914ce235a160c4f9058211dc4d480130f8913fe27f831092db08c437049318b7a1ec4498466d8cda008439747158b2213f440d46618cc2008438a4607815211321bac6310c0e18ea0bfc45f02fe133a00ac375002a274a3eec50107e61f72334c25b04ce1bba31bc6db0dbe008432d41ad8e5219a43854149829218da0c7c18f035911c60c7847091cb063c472460b8c1618da263c4c70c6d09d60c782748e571cac31b410d821a18da161c2c30c6d10f621e86368bff063c2ff45cd831e1732314c6290c6d17ee0c785fa8ab3156431b473f831e1cfa25fc4bf0c6d050e0a1863692cb283431b46258c4a18da490c9210c6d185630a86368c33186431b4849909218da4b0c18f12c118ae3158636834b063c0d2417d82fa18da0cfc19f0c6d071e0e386368073063c01c417f82fe18da285c18f0a1513ce279863689e313c431b414f831e053a019c18f006507760c781dc8313063c0c44187831e061a0c5c18f0315068e0d186368a0b141431b45078a0e18da0c6c18f03191dae0c7876a84fb063c13e44ed89da18da27fc4ff0c6d13f627e86368297052c31b419b833618da0e7c1cf0c6d09b6136863692bb0d2c22548bd83ca22f2266c361099918a622f86288d1b1a3431b478f873a0d543c746038c0601aa316c0610ee105260a48077058a1cd431688cf08f923860f288e092ab1c442c8896f1035201e03b88f48e270a0c389426784ce18da39ac5670e6a201a4a8c88f064514be19f83ab0bd20fbc03b88670886153c082842488cb119431b450389a2140c29781bf0c6d25264ef894783e615b248ac4db1229250e20684468177103c05d4531838222143ac80ef050229d42ec832f0a6100a615681bb005124f625087e589ee1f920e9c1d30c6d24e62f184130fd124de253875e90bb134426f847d10af052431b470d829a128c42e42b98572230438645b7876a0f82258c35506b2277c16d8857096100a61e585b7005113e627c8636926b0e941f78a52922f0cfc48b493186220fe4356492d87da0c42200c05703f10ba630286bf08020ba2495c33f0b0119f6273867d0a9629d42088820827f04fc31b48cf94ba2a641ab88ce8cd30084334492388ba001a48fc4df0a5d247620b844a915f0eac1d288ae922f223c22542e982ea0ba223fc47f0c6d24461978a74921b1edc40d48af8d92213e010865884ab095431b41a9835217520d6c8af030e06b424c426f84de18da308c84f0d850af630882bc8fe71fcc40d479587321e52087c231142a1a6a080c101021d1e96447844c869303fc3d24335866a0d22264c1e70ace0d541ac83570f3e11e423e8843058a0b4400382db096e057c26488fc86df04f42584343881219120c2c6c108121b2a073c07307fa0d0c08583a710a6039c0c2836e8ff70e643fd490b84e218fa483c131138123ee1be88fb06fd24163c2863488df04e423748fb86aa0ec2323c1e50512163c12389370c8d23e6079886c911b041c223844d082e22323f8c7f100b523de26c89e691eb0d541cc8378903b178c40e4679874a19e2478c07706fd093628b84cf049a1752062c001018923ae01080428993132424f48e98bbe2c0a473c45903ea15b2472c45508f611f4250850a8f471e8c1c848dd80361afa46bc5870b12185a44bc13102d91ff60ba87fc901f139c25945f18bca17c40838a748abf177c1fb87dc88e3024c02c803f112d11860f3856d07de))))) (q (q (q (ReplayFast.packedGroup 6 0x292c37c40a389020902021c5e9001e0f9435f80470b2a0c3c18580430132012c1ab87f311a21f1c55684d109fa0cfc433879d088603bc06a8411078609ec401811b007a062412882810556025e3858a1d0d89010e0078097082218c404a80050bd20f9435f8043067e250c4c280a90f8d010e32886bf0085025e00286510bd2003c1f286bf08860cfc021c8d100850256007840d06b60254318808907420e4204ac00f07ca011c00285e90d7e025c05183990129028e00783e5081a16541ad83c90bd2034c2234095873e19441e080950c8623ac07c8702812f026400783e5081a16541ad83c9008e00142f486bf0b76134427e827b017e025c223804d0235025e32883990782287404ac0b70d89011e00286510bd2003c1f286bf012a025c1f2840d0b2a0d6c1e482770c660c2c023873707320e7c1e0864311d601940514047813218cc06d804702360f04321804d11d601941cf80a386d21c0a04bc04b012a17a400783e50b2a16ec26882770c66097c24480050d7e194404b870b119a1be204bc651012e03c415681bd0c6a0aac11480ae812f0d5c2ca88450e0e131436d844f045217ea04ac5e9001e0f9435f80050c6202541ab83a7100e14bc4b74095801e17a41f280050ca21afc4c1407191d6190a025c5e9001e0f9435f817680870f0402189790e09003e2f480710146207c21f83ef0fe6206c19c85610ac6165c23081bb071603bc02580ad016218c404a80d7001e0ab4485400f809603bc0dd830d012e18cc08d803f01b6003c1be87bb059a001c06e8489055a1b1425d889c81bb09ec0d281dd027600ce0aa812e801f0dcc196819f001e00ca06bc443121e038443d40b187161184038881f0bd210fc40d859707de035c21a83a701ce223c48781c700ee09ea056c461071601c440f843f07de17a404b80a301ba122c05880ac8917122c12040dd8f9620ac06e84808917012c244827703ba00fc08d438b88c20014038881f0bd210fc40d85970b0615841f787f30672035c051844d14ea0e9c1cc84050716109401f803b09161e9c0ee84890481122e328848b144e18ea245c4cb0ddd11862f48071103e10fc1f787f30672028c2a585470952146c2308241014617a440f843f0fe60ce41f785470a3611843188a8d0915025606e868911ea0252245c5e9000a01c440f843f07de09dc31980a30fe60ce42a584a90c6a12242a3851b08c218c42458097089a29d41cc885f084a03a4112894d108a132e38386db098b1c4c3d94461874e254221fc071086a05da051c0a3086b17a403880050ca21afc1f7820f841e190a0e5c6070c85028e05184eb0bd201c418687f302ed028e05180710bd20c4427d80d702ef001432883c112f2190a06bc6211035028e00280710bd20b7421a83110b3e13ec19c8765096a1184321881b0ac6160c2cb843f014625bc1d384c51216035c29481770a8d035e00286510bd20ef427d83390ade00fc0e584250a8e22ec28780d70b820cb414282b50d861f3437c44c58bd20b740388005086a0c442cf84fb08c2190c40d8563087e028c2cb83390eca12d413d81cf0a8e14a401e803f0989028e1cc88f50f5e0c8c06a80a3119510fe0388005086a0c4427d85e908c2190c40d856306721d9425a859f04ee05dc2a38529007a00fc26281d5073210fa262c071000a17a44b783a7023621a2230c071000a25da21fc33909f600142cf85e90646110c070882b0b5e046a21ac5e9061a13ac3f986430bd213ac18687f3000a181c32843c18e1623ac394407184e218cc12c80710c62024405043af89761e121b5c101035a0bfe25d82df907a0802038c07104e20964275859310b618cc135822f0c860b7c3608577097609ac10186c085bf09ac17c8638853b2164379424f8d821b7c034824d8976080a0d6c80d0d8506a60b481018d8212ec510820080e3028413780710167096431e407190b201c2050c26b0c7101c613580710c71025e2b285ba80e317a418883f30d7e09c4319825904de01c4349883d103101c611c8067812218c200ac27102fa1dc2002c00500e213ec1e08101002a17a42f8882500cd01c605980050b3e17a400a80710b22257c2f8892b082e20842a3854b0a3208e425a4071802a09ac2c887490bd218c403880b30142041c08085f1012e105c12c8271104218cc407868f146a1a4a080c0050b3d02ce00a83450fda16442f480b280e300542c885e900e20d143f680b380ce105c3ff407180e200542c88749000a17a405081070b3e025e2f8844d08260eba038c33f0bd20054050810702d216443a485a300e2025c21a82590d15025e00a80050b3e17c2038c5e9002a0cfc0508071012d02860e688f2812f0104083891c80e300542f48005007a167c44640158b2217a400a80a10e92025c1f987dd06720c8c038899d0166104c2878519111e06b42288681090902ce28e81a90a8d01c600a85910bd201c2050c4fb012f005400285910bd20c4420783e500e3111c026829c802b001400a840f0c26005421a86ac802b16442f48015087e174c29c86ac80cf16442eb40158b2217a400a85d6808f097c03880c0802b16442f487e9000a168c2958015007a025c2cf8a7501de045408080a10e0a1c544aa8067008d028631980a10c61025e00a85e9000a025c0108631022a167c53a4097800a17a404b89310c85) (ReplayFast.packedGroup 6 0xd541cc82410721131625387b4897f250432144b580e61ad2258c3e30f8d122e0378079000d121606a87c689030a6420e447f80e623f41bf446984c20a6421f442186aa086c329880101d2153c210446181d2108222fc45b082610d424f824105b510ee276860a87e30fc420e427b874a10ec2a3827b0a950ece28783e708a20eca13dc4b507cd031e063827a84fb031c13e43ff818e0ffa08dc0c7023500e60638038806b031c01a40c3818e030a060c0c70181036606c863287ef0fdc319402d805a18ca03cc0790c650ff61fe863280df01bc31940b9817218ca22cc5bd0bed109e2de842688a716f42fa444f8b7a17ca210c5bd0841108e2de8422888b16f429344438b7a1492212c5bd084910fe2ed8650886b174c32844298bae194220ec5d50ca110662ec8650882f105c32844158bce1942209c51f0ca1104620e865085370a6c328429385261942148c2910ca10a7e14f865085430a84328440f88321942206c5230ca10a2e145865087e3147432843eb8a2e19421f3c5190ca10f862e8865085330a6432843db8bca19421e1c5dd0ca10f062cd8650877b166432840298052003a0e3c1c70899041e0f98106876b15bc2df42198af608620b3c45f02cd0ae61ed82b8876715f42424181894206021cfc175121905261d48148872b115449e438b8756245a1b6c13f097d0da62518394867316142e043358752156a0adc13f02b50cb622a870c864f0eac43c4319894219ca18bc45710250c364ef8a36809f164c027417788c605da166c4eb0fcd092605a871083fb243c44985b083270f2c2d6417d80fa0ca2068c4550ff21b5a027c4ef009d02ee1d388f0816b003c326409f8e0e09ac36540318e6a12c2002c0310c9e027c32681fd0042190c15380050086237407b83cb07fa0ab4319806301a2064c103409f813e00c43ac80b4813f027c0788633017605f43ef82490dca1942124c9530042190c1f881fd0bbe23a42af87d906221344298417d8062193a05dc031016b010c327403192a6008432181fd016a008416681ef04920c5c100813103fa190c0be80310176185443e87f08177008418c403183de18cc010864302fa0ecc18684d3017600c431e431983820db4442431789a6155c40485a709ba0f82186c1fd0042190c05ac0b5013907be031809c817707bc3e9403186ae02ec0188a330ca10b3616686408617103c32842cd8042190c0be81fd074a1d6c54c856700c219ec10184d1141d05f61e583f102fa22c20fec1fd0c920a9c325864d12a60c2a047c08f082a0e420fec2cd0c6619241de81fc861700140fe42cd81e22b120fec1fd0c9d010e1de812b0085019e09583bd00ce18ca152c8370c850a562ef865085130c3422942778942115c28a849884e3099400586430c72282c31983bd0c860084318823104d32b4431a400b8016193a132c9030c71002e132800b0c71099632183d3004216a44f687c91186155c2c38319043218e4318897b040208c41ba87170b85095e21485b6848f178c32840b58c9a02d4123800b0c8a0e1c453855d10621b32123c64d034202d416d80630042095c3a886510f2e22dc1da824684af02d4005898f0c8907f64a981fd0406095c0be41fd83c607f410380630c66284c018863c83fb07f404e42578016287c06380210402095c2c185530aaa16142c4865104ca16b41f0831708d1099600584d90c9a121c49c83870c89095e50f83270b5109262c4802113da16a41da809d048f002c3218389016a1912120c4130ca107be3c5876283bb018c4858632838f177c22241bb866a15020dcc357074e0f8c1bc41a780220c020d2c45902821f3a0cfc2690c65041e0468355078a0efc02f83730d05022e273877505a2214422a851b0a2a041c421835707c619f41a280410822111c1cc837305b60a543ce874d01160f1402f4191834e15140b1418d8e3a133a0bbc3e713321d520acc7930eb904ee268881481f3095c31940e784e218ca070c6c10812098a06ec3570b2a19d206dc1ef0eed035e2c289a481ab0fac31940d3881a1e8c1e440bf82c2126205bc2c908fd02d6030806311fa23d2058c66d0e2102b628d8542815306340dc409b812e026a051c09d012f019403186c8812b1b2450e8728801f0014138800f0c65012e2088798801f00141358639000a09bc007813904b2206431e400f801e0f9400285e900961afc39488d904b21be2025c0050bd2003c1f286bf009624ac1d388d0809700141358631009618e2049c2890f65012e002804784b209c4021c0910c6500160238639001e17a402583e50d7e001431883a711a21f1c0548866800b0014328863f001e012c021863b0b2a0d5c1f281e1050e21ac43782030c66018413287fb0c8e1bd2021c04b0bd2003c1f286bf008e0c2c3f984d109fa025c002865100860e9c318800f0b2a17a418587f309fa13441ab83e50d7e011c2b78093015a0a142c786ed055210141e480b5049222ac123819114321b3a049c00f0bd20f9435f80950086024c1d38047016202dc0514093874e0d5c18580590126104430740b780860e9c31885e9001e0f9404a83a505b60c2c3f984fd05020aac15480ef01e206f431982650c6a12a40ac849d0a7222e415240b1812a010c1d282db074e011c2b487a70481024e1d389330126000449a40ad813e03c431982650d86)) (q (ReplayFast.packedGroup 6 0x302179c28b08390046185801081fb03f422642ed94ea02842a342eb8a1e15fc1f342cd87ce1524536834502e108561438214858f0a3c20e411f86e20b443ce811e835f115c09f84c7129221220c3c0f3085d05c604a800d04a1021e1d08417010d03de050850881c713340f481e7058e0f2c07b82cd01c6254c2e6820b05d5038e07b82c701c6008432184cd03d60f2c0f485650ad2168c1f783f907d20ff40b8831105da0bcc2678187035e112421f42f387d6256c32642ed8aca16d425e8ae908390b3616384cd03d607b400380210c8615a4168814d08fa124c26680210c8603dc16380e3110a0a9c0f581ed000e05342b482d108fa0b3406a89990c9903de2668489058e13341e581e703be03dc4bd420b84161bfa07bc54d0aea16a437540e38042190c07b80e285d70084321886b11f90b360f4827c858f13340f681eb0042190c003856b155a079c0ef80210c86254c1cc858c857f0f9c20e42b38e0e001436542b192ea1bfc14187108523104c1de818d093d0a3622a88510a16104c1de827f892e02f416d425187ce0f6c20e424f84a200ec061423d86ba1de2089c67f0225086632781710c721924127823d0c9a08643ef8071003604ac09c859701ea09fc2dd83f907d20c440a98515005109fe2688a1a8433093c2e78071047a193410c81390036001431883fd00e609fc1c6868704621824349427f800a18c4038856306fa0ad4343823110320bd4349424f801e1934324823d8c9604ac10c421b8c96192210cc71b019218f20fcc4cd0c6107362bc864482e3193c4b381710c9e12240d3c9570552003c23641718c9e097c372415d8e7e1932059c7ab0165049e2f08634820702ac3aa40fd8142112c2a383b9084a0f82074c4d111d9038e07888fc81c304d40b640bd848210d2050c00f0142193a056c2410f2902ae007864e8153197c34840a583be0862032c065013902861e58898813f162c2d5409b8efe0f9a04bc643118e195a04ac2930522010203fc24700b300343df831080ab091c21a405388aa19d2008c28f085100361e083bd062100262f5800107ce21dc157841c800317ac05084a7013600045738009103e0c442c985ba8013000404d883b04d6039c13782590142129c2f5830f001220842698549008200440298055093a055c0ae800d04360e6c497893680a7003c1b581570ed2093a013c6c300472034360401182c21c2414680a88013165404d883b04d6039c1378259001e17ac00480e901c6000c307835b0b761344127808501290026008835706b60022008c09b0142009c004802300a60044306405585d60bcc41740238472008a029c0a1004e002402a80010142129c24b856900a6004402f400d85fe003202ac0bd00a7000405084a7092e248c16388470023018404d883b04d609bc31c883d040d002604d826b01ce096400785a300120042013c41b0ee50046127822f05661a2a004c26b01ce0964007822d049d000604d85eb000214e405083370a2a0c442ca85ba800703a445f40018a2a026c41d826b01ce09bc12c80a1094e003c04f84fb0b660004001809700a60e6c0528009004e004400e89df06fa0afc3ce80590ada12441578224804f0e6c1b9807f06020c4402a80270076108a004c2c706220c040048846814b0284000800f094e039c135809b0a2a027c27d85b30006025c0298311091e0bb41ab88470ada01840ef82030c71014e188854f105e0d5c163807f00aa014c02b821b084600ec4928027060a08f424a8224812f000c000809f09f6145404d883b04d609bc12c80a1094e003c1d483110a9e08bc05580a5060a086c00684bb01c1000e000809f0b6613ec04d826b01ce096405084a70006008c1d48a0680470284116800f004601461cd8420804708b404d883b04d6039c13782590023003425d82030d0e018c469400d830a003a001c22d0a2a0c442478357047218342b6805700fe000c0fc400184d6039c12c80a1001e0004116800d05b2093a006c0a10002027c2d984fb0a36145404d883b094e003c0068011047202b4188401180460acc0088170800309ac04f853b0b6613ec268851b0a2a143c04d883b01ce09bc12c80a1094e003c2d18311024e00ec04b800d00a20eb41ad868b008a0c0451e800101820f2420280fd0d86163c1da40fd945603f2028c03b020601240d38050812f003c050825904de039c135809b1076027c2688096824f049c04bc2d9049e08bc04ac631012e02541ea8873110e1b2a093c00d015a0e8c117824e815b01041d6835b083611841cb409f8142129c2f582b10a95026e05084a70bd616e404d81cd0159026e04d826f04b2027c0c382cd0edd027e050809b07d20fe4253845d0622145416681270931026e32180e704b21cf4050809f001e129c07382d904fe0e8c135809b0cb109fe1dd827f07fd026e007826b01ce03cc04d409f8796039c15382fd0e4a229404f42fd8c86266c007424f85fa102412742fd8e4a1b8437a88bd0d95003617e800d06091186313877285bf117447140e185be03821bac9970b8102ce10d84610ca50286050826f06ea2164059437586ea17ac17484dd0d3d0ba6007817505d213d425082d30a2a06ea26ec5eb0fc60ba4324437581ce285c12c809106e910ae1f4842b108d134e253861a80b3016430780e90845133600286388997) (q (ReplayFast.packedGroup 6 0x32c04e80030c9203f432d8a13044e196207ec003019602743248a13045e08d436040f787ce1cc436540eb8b162132065c09d0006032c348822f0ca9032e04e8631000619241338475026e09541178686813b193c31a8649019603dc04e80eb01fa198c4b8866b05d6285c32c8003082a106420b88210616083408280cd04a20c442b181fd065209ea082c1b30c9103ae3248003142608d431c409d81ee032c3188649000603ac08283a712e2027411a86d2813b0a4c410809c820b190c07ec3dd09ed03de32480cb000603dc075819f0cb103de00181110c9204d4271819f06e619242718003082a03ac32187bd0d8e03f436982eb05fe0cfc410837101ee151a07ec1350da20f2c353858081d704d444540cd877a104c20e40cb8006099c0658634813b045c20a8293013a0252065c0cb0c9102761a28105048203f204dc30b0621025e066809c80ab09b4001c649000618fc04b8055001e1934075809b023a256c318411d801e065c326409b8912026c08dc0670c71026e43b82951036141c279812b013503ae007864d0e36259c05ec64b0c71015631f800302d2015400280eb017a1a1436a40bd817a0154354863e817b025c1b18649023618fc05e805481d718fc02a86a90c7e025c02a80eb000a1b5447e807b11ea1d1c15840eb80aa18fc32480eb09c6047208dc4e30b4e162441689f7062617f2075c6a9017b001402cc9870c71015631880030c9202f4055863900aa284c11886ea80ab02f431c809705fa193c04b83a700061924075864d048e073c493805502360c84276805881d723dc42686b7056a155c1e5888106fd02f611b80028157225431c409b86220c2c04d860e812f18fc0758877052a003c32680970156090421482810eb102ae001863f0c860084318835d059e25b204bc0030c7e190c01086310462000c075863f0c92190c0108631012e0e841c583f703860a541208877017a10a40db850f070202ac1938041010e08dc10e8262815704ac05541c380d21d02075c63f054a03ac3278649000608dc4c641978c9608dc31c411b87ce12a42a44115854a18fa075c649000603ac31f4105822a1ac2075c64300420414123864d0c6208c432783ad01d5041632180210c62190c118864f046e03ac1ee86b70c9a073c53e89030b5a1b1c26884b281d7261c13240c587ba16b2055c00f052a21dc12083a1071602f421483f3036e037c3b3895c81370fbc1d38853020901561f3843c800718d431f811b032e026c318863f018a000c14a82470f421d52001c649032e026c318863f015603140fc84890f421d54001873b0766026c062863f032e07e4244863101d61e8402a875481d7031431f8197013607e4075811b92261922075c63101e2096c244820b0555026e31f8197018a03ac04d82470c99026e062863f032e026c43f80f10c61026e32480c50c7e065c07581c30c9a026c2b883e700ab015408d409b8c7e065c32480c501d618c4078864d05560a0404d811b832e02ac062841d0832003420b839b07da0c8c0e9811a838707e40e183b704b5070e318886b0c760a0c31e40eb8f4218c202ac29f054201041a280eb0616015204dc50f0135065e324863f01560cdc0cb81c3016a18fc0558337032e192408181c380ee06e40e1834d10ee0a5440d897112410d3611586ea8387070c4b88a9306990cde31f8649032e08ac31d83b704b60a6e357863c823b08442ba811d0b4d065e31f80ab0e2e19341238649019e0e9c065863b066e0a6c44783eb0b8e0daa067c9730c71032e4488638815718fc32180210c62192432180c501560a54123864d075a193a055c3a30c8618fc06283b5019602ac32640cb8386032c12080cf10ee10a414082a8819f09044118281045610a4130820a8197070c32483b9026a136c35c850f1232252c0cb8281019e032c20e887310ee1cea1dcc4890c9d0ed63248643018a0f741d6864d076a0cfc17f83b90ae211442d684d109c6240430543b987ce226426243b587ba29f432043ad87ba1ada1d1c649018a18e432181370b890d6e21a8429064e103415080408007090426583550732209c1ad831107820f8c0018447009a046a1adc3bd07d602f2075c43b06b5015602a841907820ef415080ea8737105c185862b0c4a09ea1cbc56301790bfe01f82fe87170a5443b8241017a111c33b842886e30eac43140c58c6a19240628135159e18fa062c0c50c7e261c0fc436b848e11342238345082e0a6c02040eb89fe182a062c649018a0dac07586a5001e19344b3864b0d1d03ae06280ab0c920dac09a837101d6193432184db06e70e9c547847e81d721dc14a83f712ce192409a810b0c9a136c1b9864b0d72143c05e841d086a2454075830b065e21940e388af0d8d0dce4b3821b0d890dc61b580c50e221d54324813502d50dae06283658e36193a182c413099d0bde206804085ab0ef422f42b7856e17f2062c649018a0edc31a40c58c920c1432183a708fe0ad406288f70c9903161d3847f00e623f4085824710ce0c8c22382f705aa105c1858623018a036217ec57305fa258a182c635130e0c121aec5750cad0d6e0e98310860b192418286390402081c17a836510110cde1308480860b04dc31c429b84c20a6c1f84301881a223a17fc41707150bf604484ca83af075c25482cd882a0b32082c447020a) (ReplayFast.packedGroup 6 0x1c6c32480f70006069c06b8071102904764a9806280e3018c0d380710c7e035c3248055000204740628137130e1b0209bc165000504760d380d70c92138426a84d9000615bc031863f0b0a000400289870d820a1c08e837480e301c40d3813701ad054e0d3863e80e3069c06b800300c6114c32484d900e2193206bc00304321c42038c4d1120601c431a8001039e12a4173854a80e3134431a80030ade01543218063000210f428780d714a210144c3807081d7215437840718d96194c363405580060d8c038863f00aa000413740558c9e01540314065869629d2031c0eb034e018c321815300ca18c20a9c0eb0002099c0a986390c920794075415382a603ac00082550327264431e415381d600040eb800101d6240c118826f0d4903ae00181cb00c7054c0c983630002000c32480eb00c607f41d3847f130e0ad4311881505ea22dc50f84e10366065c12b879a83fb018c000898703f2082a031c19302a6018c32481fd14f618e20fec0030002096c11581fd0c7602bc10940638326000c318864900c618e4000825b0416233431e420b82a618fa0fec00300021b6c406866881d703ac0a9c1fd02a504de40a800280c704dc10380630c6107f6324819303cb000412a897283af09bc36a41c993722a7c4e74193832618d20d3c00104d9064e0e481a7032608dc0018639042a18ea0e4c231034d064e0c9863e834f000c0c986310002069c0e481d384b6070c4c341c9800607240b2805883931b1444a86da83870f1c057886a83671b0c14286c4834f064c0d38631000a18fa0d3c2290c62133436241978d8a2a5436141938326000c00082550c7a08c4406863a8327054c318800101230954048826c82a70004133863880ab2624001400180aa193c000826b01d5000631c821b000104e647086fe826b2034377411d880e144a000c00100ab000c3eb864880030154326800301d6000432740f78e8a000a075c003017b086431f406b83ca25ea005c3c1081e10a2001c0bd01ee000c005806b04aa03aa08dc45b0826126207bc64f001601ac13740bd801609b4035c06b0c9225c407b406b8c9a000c08d806b00aa002c1ed83e7017a067c1ec85cc8237193402a800b0012193a07bc63500d608cc005406b80d618e205ec26105e501ae035831d0c91027e34c82310dbd01ae324805500160024325864c80ab054c324400b8c7e015400580031106000c02a800b0c92027c03587c10c9d027e32481530c9a0f0c43b805500160afc14081a680d7138c32740558c7e01544b3806b0c92015400587df0c72001409c88190cb901ae31f805512ce002c324806b017a1932035c055000609c41fe80730c9221dc00583c30b76134427d84eb15ba0ad4237863880ab002c00186490c7e015432781f900d60b84152836309c6169c2d685890b0e0f5c15d85fc80d701ac03d806b105a17f41e582b511f501ae32182b70cc1016632d80050d81015602a8649001608dc18e86388017002c02a805909120c0c08d40598c7e000c005805901ea04ac31e82830555016638d800b8c7e000c4a9864f0c7e0154001864900b2002c318806b013e138426a816901ee261c08cc639020b08c4481409f86c616b42d383d7079a154c2c3898080d705a404f84d509c203dc4c3806a81ef21d44f6820480d7027c1b186390f8a1804172806b08ce081a04fc7c1130e1d8c1b185ad013e287c2d3855704060f5c2d283fb0c2d027e31186c28017190c005810509aa138453f898707a603d404f843280b3000c32480f711460162082c7c90c8503de26c86bb0d6e169c1eb83d90aae235c1fd8202819f21b434b40558c6a03dc001863f019e06f443a805512ce18fc06781bd000621d432480cf026a18fc02a8877000609c41fe89710c9a0f0c1c685bb0cb2207c039842a819f015424480550c9204ac06740fd80d20f54444405580aa03de31f89530005015631a80550c9d03862b383550dad03661be859d01b1015602a80030c920edc12d80e101d70f6446a40e18c920edc4c3405580aa000c32483630c72031609b8a1b09aa13843bd820713da202430e83d90c050156324800300aa18fc04e86350c9e190c1e983b70572187c4c380f5086629f404fc9ed0665027638b863e80ab000c005863e8007000c02a826b0c72192402a800304b218f40f1878304dd0156327864900060274062864d00aa027c271823301c2075a04fc003082a192404f81d701ee090407540f7800610541368239046603f407b841881fb000c0eb85710c9208cc11c826d080a03f404883890d9503f6398866481ef192407e809101ed03f61d9866481d709cc20c40e1902e04e431c40c580061924075809f84a6263412a40558c92000c20a828b012a046408280e109c60154326834514ea0f2c04f863c80ab0154070864909c604140018095051e0a2c140841501fa064c1cc80c50c8503f607e864881c301540828003012a046404e829303920a2c20a811d068a0bb453a83eb04ce171c070411d80060a2c08e41938326013208ec64d01d6192202ac0030c9201540cf898c820b000c147828b05020904322863d0f6618ea07ec84d0aae162c4d982170de903ae075863c81c3038436189910c8503863468642813b18d404e80e10c91032e130863c813b18d400182670c721924001809d04da04dc4f2409d8c9e)))) (q (q (ReplayFast.packedGroup 6 0x23f4038856301e205f447a82db045200ec139802d06ba104c24f8161043e010420b843e8077075c00c802b008a00ec06c407180a60df41de828a80c7079c07882f50702261c08280f3012e013410c83bd066a088a026c28b062207a40e54035845601c40f382f5006a05040af812f009a0ed445b811d07960cf40c1806308860342026c15f028218c40be844f03ce0bd44c3827902b618a407984430622034407083e3077e0e64047804d008100d63188071006a0b140b4811d0e8e0574519870e823b04742968a330df900d6318807102fa161417a898701e600d43c98374806b1eb431882c50b0a169c45b83d109a20f2c1ef800711ea0b6c01a84b904a21e8431f403587020bd40e581db03ce0c441e286ab0442127c22181b1007a06ac01a81a2858b0b141ca863481e703cc0bec2bd05ce0bac0d2832d0702277c029817d0982142a038c3b3021a0b440f382f50282057c380812f00e204a428d80db03150ece17a82d10766277c02982c5102a134444b82ca858b08a434a852d00fa1a4c3dc82c4876b18c4062c0c508810ece0eb814d0429047e01782270c71000608f800085d30ba400043ad9276000211ec23d0001044e089800080a7014c00041af835e00020acc15900010a261448000873f0e7c00041a183420002045c08b000102de05b800082ef05dc000404f809e00021d1c62f000109de13b800081a3034400041a5834a00021cdc6cd00010e5620f8000806300c400042c1858200021c6c97f00010d4e1a9800082b7056c000414b829600020a4c14900010e2e2818000871324fc000438190ae00020a1c14300010dd6263800086e70e54000436d86da000209fc13f00010dc6467800086df2174000432d865a00021b5c8dd00010da6473800086bb2394000434586de000219bc7fd00010af640280008007000c15e4335899200020bac17500010cce3f28000865319e4000432386d20002190c75300010c7600186a0825304a40004319863200020c0c18100010c5e18b8000828f051c0004025804a0002189c82900010c26408800086071fbc00042ff894a000217ec77d00010b5e16b800085eb115400042f38dee0002169c2d300010bb63998000821b043400042eb89460002173c6e300010b8654c800085870b0c00042d189420002167c46500010b36288800085971d7400042c98e9a0002162c5f900010afe33780008577185400042b98006120a15bc5cb00010ac61fa800082e705cc00042ab8e9e0002150c79f000100de01b8000853f1544000428d8a1a0002145c843000105460a88000850b2ae4000427b8e4e000213cc619000109ce438800084af2a1400042558c0a0002128c003061108fe3db8000846b000c4b542338df60002111c909000108764208000843713a4000421989e2000210bc4ef0001085623d8000841b11cc000413d827a00020a6c14d000105060a08000841712b400041fd859200020f4c50500010796280800083b70b2c00041d785a200020e9c4770001073e23c8000839711f400041a789f200020cbc4af0001064627a8000828b05140004171858a00020a9c00109420b1440283a91052233a040c6290886127a036c00108aa128414482c309f20b6c263874d0f3a1d0c03680810f760f141884137882a0f0400840db86ae036a017c02f0c9d0156000845508fa0a44421402f80aa18e409b8631005e054c11b81658e3218fa0b1c00100ee088a0a9c00108aa12841f380f1066a125c2b581ed03d60b6c3b08006805f04dc31d802f0c7d04de31c8055046a18c207bc00108aa128427c83e70d9a0a240c8849880ab015432740f18002115425083e70512003424b87d10ada0b6c1ac85ca812f0f0418583e306ae22ca038c00109421d5a02ac055013218e4038809701e203dc0b4823e81ef04dc31a80010ff203dc16d80bd04f904de000895307b21a540a2889905ad03c6000810d10ae041431a825b026e03c44a5864c826f000437184550e061c3c377858b0b4e21f442e40f392a603cc38741058002215c22a84a5108225942ac831107820d5c4ca8353000d03ce4a980f307b221b43814097800201ec4c380970e8e031447e87f911ea0b6c082811d0d66193208ec6ef0d7a1c3a082c00108aa1284144874300fd03de0008455094a051416b847b092e0b2c1f384130a15025e31a8001028a0b5c26887470ec618f2038c0550c72074c03880970e8e0f1c06bc0af123103164b4863e80e300042c28071028a1e4c16b40718d2a00bc348405580aa18e40cf807104a6099c35e863c80e305a404b80710c9902f6000845503d209843e84097812e22da038c00108aa128414483e707b605c40068499092e10d401e81db09a6058c16d840f0251015602a852b00e202f406284150c72099c26f80d704a6169c2c5869281af00043fc8455094a051423d82cb05190316062869d04cd031600083d90d1e23e436382c50d3a1caa05ec6391466099a038c05504da1af40cf80f90d85018e000845507321d2c3e840558002193422a86a30512015403183e707b605c40ed82cd0a920cbc52240638002193440a84d10eba09e431c4055833e18e2001c4630003082c0318003000228a410c4001834e000c00085a3017900060d380d70002054c324806300aa00140628631020a18d2000c1530002047420540018002) (q (ReplayFast.packedGroup 6 0xef41e08261051610b4349405786ae277c13c815f027e18a4188404789a207a410c87630622036c3494003800618c402b8005008e18fa037c13302d90176002831103ba036c0cc4057802a000c318801d05ea015c02e81e5042e01bc03cc31106ae037419b80e30d8901be037826b046a06fc0b7405d801e05d41ca801d00a6216c34786c50da6256c41187df0365015e00a800305ea015c0f2821700ba18e2037c21703ca05d41ca82f50d1e017606e831080af0054318801d02ea0e5415e805700a61a3c4b486c480a705d41ca805306b20cd4150830280af0bd413580090d1e036436982b5138200ee09881ca803b05d400e827903e2057c09f862914721f8200ec2f507120dd44ef800703e60cda001c6310006006400a801d0c9e001401d863e80870bd415e81d300ba0b6a01dc13b0b0a28cc32682bd045a07ec17a82d1011605640e9870104ea005a00ec019000a024431f40038c620064002863f0032010c0fd801506c60bd4116801d00061a943ea88590eaa1bfc168828901b606041884003902a190426b84e513da000c172401d8c9e005400c804313d6015c26881a703d2086447683cb0c9a017c01d83b105b60c443e3835700de0ddc003820d003900ee02f801505ea0d5401d80bd0575017e0eb807911f500ee2688763057600ec0754057803227ac021801505ea0dd402b83b105b6017c040835900de1ee41bc40818f3a02cc17a800702b6057c040405f85ea0b44144874305920c44037848480af0bd400a801906ea1e744f5804306aa015c049809702622064059806f011a017c05c86f110aa1bf205ec00701aa01bc08388fa812f0bd40e582b50c9a296c320409385ea0b44144839b0376074c09f8515002e0176083828a80af0bd41ba879d0fa208b421382d10736074c09882bf05dd010e15e84d1102a193a00ac01501a20bd401a8175008618c414a881b03ca085c02b80050c7e096407383110616025c214860f01ca02f202bc175052a206c1c482f500ae03cc02cc175052a206c11f830b012e10a430780e30496039402e86c50182039a02bc175052a206c17a80a502ee09240718096808718c4021809300ae0164078880a80b301640788771040e1b74098804586620112078c00503b9016617a82ff043a0b9c1a2813113be08040ef833680af024c02182f500ce015c07880590262270431a405980b209ac34a811d0e0503c60ba82f505fe08740a282d7059a085c1458357132a00aa02bc067012614ac02182f50d8e0cc402b868f120e04ba02bc17505ea0bfc10e8045027a08cc4ef800703820cdc4a287eb00ae0b4c0c780f11252211c11f40f182ea0bd43d883050621019e1758067065a06944ef833703da0ada033c2e7057a05c411f8357108e0cdc009812500cd024e06880930c9a034e1e182e8814b002413586d2812705c415e82e702ee0d5c42383370026049410480678fd61002021c04307120af40a180f70912193442a86c6808b0bfc17a804480a30bd43aa83db07ce0b441b9800d037610d424b8177081e0b6a00ac03500a200540338631001e03cc326405992b6259a00ac0670c6200540988059023d01f615e83290612085c1884015801e18c400a80590d82288434889c10dd1016631c80050149005631883ef02ea0b3416b8217051601f400a86c100b2077436d820304b212ea00ac0150426024c1438611014b07840ee8202802b1b2c00a82b280fb0d5c1cc80d280a300d4078815d00fa05340a089df00a2019c06881050d2202941d8826b0706178436d4105829a050420480a507621a6c18683fd0bc209ac38340a582ea0bd407f82a080fb00d40ae863b081204c40ba82f5014a1f4444586ca80a301440a0807d02a1014602882bd042e0c240b8813106221f6c08282070d81057607882e7006a0c0c03382f502ba05f434886dd023a1ba20bec2e7081207fc0be411d8662296c0df82b5023905f6181817505ea1ce41aa87d101fe0d4c003807d03ae0e8c14f876e82bb03c417380350606019c17a8903025f036436386d30d1e0ad40df8331023b246c0e540f1806a03c431881450262047408fc6c100b20774103411d82621024445813d028a0bd417f821d02ea001c36587d103ee06b2082c40902a218b436540f18c6200d416683030c9a0b9c082890301e10416181864d00ce03ce135896712b618fa078c6c7066224a2033c0f1070204c40a1806702da1a3a078c38902ea03c4318871b10b604ac0e140f185ea0e240e5830307120af415a848900ce036633386c681a3168c01a40c5832e1932061c64d072618d205ec05d018102ce09f800680e312d4322406381660a12026c8c5102901164948214807716841b4403592060062017c48b11f500b61a1863a80570d4c0034019805e18e408f864f045600d400c863102be079c17a8141025e00ac01680f1018a00ec114863504fa258405e80d10a1e057448f870e807701ec47e88f50e8e03442068413031500b6314804c80570bd41e083570ce9006601a863100fa079c17a8063018a025c00c814d13be014c03883bd1259006601682f503ce025c078817d045209f413080bd053219d41ac833513be075c00c8413098611a420b80c280330c44238832b03a200640c4824f005500b617a81e7012e01ec47e874700e20d644ef82a103ae0bd40f3809700f6) (ReplayFast.packedGroup 6 0x190c01586eb0e8e20d2015c01d0c7e09942ba87890e8e18f200cc265003a0bfc0a282370002190c17a80190161009e3e18131056a072a00ec26504d6099400e800304ce193c011c3d505ea1f2446184d109be0ad432682d103a500760cf8264803308540e782b509a20f4c46088fe802b103402c40138002083a008c6430c9a042431f400b84e218fa002c0050c9d00260a282d6800b2624001c643000300740088175000600240238019000a002c01a800107de0e9c429800f073e0aac2f6864d0c7e17bc00381f102be1f84070850f055a03bc154853305020cbc1128085038d002e0088019047e014a002c00305ea0e741aa87d1051a1e72000c009003a0004009800500bd0006008800902ea0064005800104aa005432683fd079600d4023863f0b9203d40674015800608bc004400b8012000c00a81f100150056008800900320074023803502ea008c16d8015066e09641a7800305b60c7c365810f10b21bd200ac175047e16ec00a84588047000c17a839d03921f4200cc17500060d5c1f487e1066e002e0f98019000d00260058011000600241328163046e0b6c00f876f000608dc00f8023051601dc1be8add06b20a840f280548047000c03b817505ea0d5c1f48995066e0d4c1d18006803f0bd410b8290803301d41d14009802205d400182f5073a0d54146800901fe00aa004c0030022005c17a839d06aa0a340ba87d1001200743f580c6802f0ff425a400b80120074008800b00fa006416d8017003e18fc12f80d70c69007e008800b00fa003c004801905b6005c326863f12061b0434782871045005e00183ef074e0aac007885305ea0bfc00f823f05ae0bcc00b81d2803f0bfc00183a7061e12c4003832102aa04f40364019800600441f7801d02ea0bd43e881d5096a1e3c0fa80c6801700b4008817500060bd41ce83550fa20a341a4800b05ea00440ba87d103be0064013801c8017004400c8003073a018c004801d02ea08dc17f863900861164169800b0622085c2dd80c707f9002e1f480c70969002600880030046253c00483a7022e01441cf4009802209ac00880230016002412c894f02ea0bd401784bb006a0b6c00f81e5042e0c441ab83e900b6083424d82df0099007e008817505ea007a01ac011000605c41d482eb06120c5c4178310805f008c00580090022253c00e817505ea029403386c70d1e0b6c19881bf0a6a134400fc5bb0f620a443b640098022253c004801d02ea000c17a803105fe087407382db05a6126c01c8497068e06d400f8413012a010418884110851002e0088023129e05d400182f5073a1f4401a802f03ca085c18883e9081e002c3c884b50c1e0a4c060402f803a00440ba82f50b761ec41fc83110826033409684ce804700441538003006a00bc1d385ed04d60e7c2588061049a008c308402f806a004400e805d00f200bc13583af030901e602e8011006a00740ba82f50fa2077c1358027804e1e14054406d888606ac0bc405d8472000a01ac259002100be4be86908033000c1ce8355051a006200ec011003a00441c482bd005e017406980350912050c32689030d8a1b0434786c30506208a02ec02f006a004424480270c7a18fc064871a8087006c174403582560042017c26f0021006617a8430802300bc01a801100860064023863f03f61c64009c04700060bd41f382d10e02125c02e82db05ce004c0a9405d80060e7402e4043802200bc01a804300bf1934023809c80870bd41f382d10512069c1cd8701092e00341ba81af0086001a02cc15705f9015e16a82eb0235004e009814e80a30c2c1f18446809b0bd424d89a3092d00be01a802f0c9e006402381fb009a030c00183a7008e0bd416881a100ba0b6c24d8497002a058429c853701421e92026c019009a011c0fd805100b2015c02ec2d105ea0a24023800301120d541c8828d0f3a0efc0948311029e057c13b4059808e07ec001839d00af205416d84d100290146001817107520af43c080e8808f08c4001402f800600d4008802f0076000c1d382d100da069c1cd808906aa023c09f83910c561e3c21c84370a9500be0088003006a114c017803b8c9a08c404e402f800601b40d382c30125005616582750591004601a8005845e000e00a8003005e18c401d80050c7e011c002863f129e05d440d8011047d011e00a8003005e18c401d8175072a0bd41478009129e09bc066841d0852143c202804709a2079432687a900b9011e0ba80e70b760f2c0c3403b802a000c0178631007605d417a829500b2206c06e823e80770054001802f0c620bd4023803b03ca085c03c403b802a000c017804702ea0e5417a82bd00a6034c06c868f0d8a1b4c15a803b02d5011e00e8175072a09ac4a780a50d1e0b1c0df850f138a0e2c15e86c6805f18c400c80050c7e0054116802f003201bc31a402f8032001431f801900060054147802f026e105406682bb00320bd414581cb02620b3c1ba89df10321e74065856c805f0054001804703d20864040805700a21c84188886114b60d5c1e08723056a1f840174057800627ac02b8a39002a0bd43f0856d03e60c4400380d500bd020610c81e905ea0b9c09f814b13be0c4400383c1128d015e1e08310808f08b402382f506ea1e7402b856d077a0f0414588970395011e17a86a5008e0dd43ce80570ada))) (q (ReplayFast.packedGroup 6 0x44152863100221aa401089670c9e00440108027005623f43a3800500f623d41b189f7005a262c000857100461f4c349402d8042259c013802b11fa1d1c00289f700f623d41b182290c8200b4000857113661b8417185a8805b0a6c008402b8c62254c0084027930e0082011c69705c61a6a010c1f9002318fc006c00d044e18ec00085710f0e18f4129800d801a004200fc0010afe143c00a801f04820e841cb838e803f1cec0078738803b005432240118c7200440f78630802318e4008826d10b2011a00cc06f0c71005645380008023004431a4013827a04a2008c22d04c90036117826480170ea40b8820b05810026030863907b222c2002c3a511fa01ec1704003841605c41d48073006e0c4c1b84001801200141158005000600041358114800b00140068009002608c4001863900860592002c011001a00240098231000605d400082eb001618fc138832507560c8c14a800500660d6c1b084170fc201240208007068207f418340118002003432180090026000c0ba8389002a006400e8069003e004414a88b50b75004602180010021007e000864300d20bd401380fc803b0e240008643046205d4362868f04e202d4084829500b216ec1f2882306220a040664019871200040ba82f506120bb405b813f0f3a001c19b835f062218fc19284130336133a00ac71b000500360048013046200040018211001a09641378639003200540f18904802b01a454186928027000408a800d0002028c318400d81ce000a005c1f304ea0cdc176835f047d000e00480030456193c00580010c860714318400b80060024115800300020a940cf863e8007004c004800300020054005800d0075004e00a801280330a7404f4015800608bc004400380060004321802b0c62000425f40038006193a002c2f5081a02fa001c0050c72000c1ee8001145622c2002c009000a000411686390032003413680150069006631c80010c86237c3184015854e05ec0888001003a078c07c833a800b0014022864e800b0004152863f000a0004004811101f218e400a872f128218c200ac019002a1a3200cc001116e0f2c07d822d0d31005651985850ade205445b831b09ae0f3c076871f03b1002600c8021004602d41358009005a0a5402c801f002a0c4414a80b502ea0c2c21486350502208a00fc295003e015c246802e80670a540ba83e50616111c1808434802b0a5402c8695002a0c42017c41302361c740274015852a05d41f2830b0b7610d4287838a80130064010802304d6003c0ba82f5028600240f28217005a0a5400a825f031600bc0198007065a0c441f2830b08521d9c06f8064806705d44ca823e805f051417a81eb006500b6010802300020064135804c80470064010800f00720a5402c80550046012c0298767005e00b41a580c700320a5402c817500020fdc2dd82170c7e0c44152830b021629d2016c019004200e40008055004600bc14a8059001e19340ba802d07ee16ec10b863f06220a9418583ab0216111a017c29502ea0e2401788a88097008c000800f0c9a190c14a805902ea04ac3ef88db0d1e1b140288822805b000432188db0002190c360868f0d8a00ac0df805b0059008e14a8059001e05d417a80150046014c151876701be105c21a841306220f940258a75088e0d7c1a5814705f6001c09e82cc80470a5400a82ff02860004007864d0c86016417a802302e6240c26882950d8a00ac11f888f07ca0c2c488867080470a540a1800f0c9a01640ba80230db60704154805185020142011c023052a1f7c1218001001e193432182f90286000432181750d8a0a5c0e0805b86a20aa41408429080a0e1202ac019004200e4137805504b20404073863905f209bc25d805500021e1434c405982ea07942354055852a05d417f82d3055e014e14a817500a310a4066809a804712ac011403980020064010800f00720042026c00f002100e600c802100720004026805501ce258c029825900d6014202ac69104b206a2029c6c908061a62026c2390099014617c86c2809b008431880010146039a01cc00f000209bc00840218c9e000400c8039001a1934321802107ba232413280210002190c12d8192804309943a3800104ca006401c800d0c9a0084026898709be190c04c8763033a1bba010c265003200e400680210002190c1ee864d05ea16b446182b506dd00860008265003200e4006864d130e137c0108642809b0004006864d0c86067c1ee88c904cd011e07c863c80431d8c3a3825d0042197201cc0390c9d011600080448073000401c80459326190a01cc63b04ca067c0008747064a04d2006c3e705a2091c006833f05620c6403f40358d320e4c396402f85ea104c1de8219031a015a016c2eb05ea1b2c13182410ebe021c19382f6801b00b417a83e7048e0ccc006402d85ea0f9c123827e8057213c362402385ea090416c823d1065007644d863080330064132801d004600ac24481270c7d00ae000864307aa0bd412b81450c9a0b3415a883f005618dc36d86e101ea044c43686dc8057051416682b500020bd412b864d0c860f540ba804506ce0d3c1a98337048a07b4003832d0e062a0437840238032259c132401980560064000801d0c8600b401186a50bc21c42016c01d00560064132810d0c9a1c5c38888a104b61bba015c2650002) (q (ReplayFast.packedGroup 5 0x2c0048717000a0004001800b00ee06e41d3801702d2001c007885307de08fc150802b0fea12dc0e740078036001c4c58016800f000400280070016000c0a482dd00260d343aa8247003d004e0028001000e000c005814905ba02b44c3825b045615c41e880151366004a00ac8e1002a1bd2003c0170036000c00c8103000a00044ac81bd02d2000c005807703720e9c3dc82a901761e44155890f000e0a1c40a828b04560a8436c84d102cd0066002801b001608ac12d80af003200040058571130e0ce440a88b707a20c7200dc00d002e000c124870f0002003400181a105ba006c05680150e0d006e006800303421c0c0028001001a006c0b48003001601dc0dc8571074e0d8c40a88b713ee13441e581d501761e44155890f0e0e0a2c150800704560b8c0b3827c80370014006800b0456096c36d88e10ddd005e00e800a80270ae4000400b8002002c31c8061040615c44f9400b8002001400183a70372002c0b4801302ea003c42983ef073e00ac15588f506fe26e43fa8017052a12dc00381db051608fc0e781230242133c22281b7007a00fc112834b014e071a009c00b02d2004438b80130c9e00041e58571004d004e00280030c9a002c0b481b900220e9c3c882ab121e0dfc4dc87f5000e0a2c009801715a2001410d8003074e056c1b6817f111e14f429f844c802f003411d40138002001400183a706f20d3c47a8571070e1b2a001c01700261224001801101ea21fc00e8016803304e437540038006193c4b380178036006400b401b802e004400d85e10041006e00080110c9a15c4001827b004603d431c801306d627f401440178c6a005c0028001004a07fa00bc0170c9a004400981910c720dac00d83cb0c6a03d406282ad15a610ca00bc00500e60084009801707fa00ac055802d10aa1a5a016c005002a25b2015c00507520b82011c00306c90086326801307fa0dac31c40138c9e000e00085710006008400880130045009e52185a88047262c4c340218006007631a8009846e0012001c0050012000c005801982d21c5c008400b8c720054000800500160b740878902801700141c680310d35000e00280030013002403940038006006400085710016004e521889e80170054326801300161912009c005116e0f2c0384003802200840018639113e21d42ab8201032a1f02001c6350c9a031400e8001000a000c16e8355073a0a340418485075a004c0034021802200841ec80f513da227c15684330b0e1f0418a820480430084326801d00170004002800b05ba069c1aa839d051a020c242837b000e0a2c1f583bd02fd00860028a29116e0f2c25a81cc800b) (ReplayFast.packedGroup 2 0x110006262c31a80090001000e00084890006000412d864f000a2352001c9870003004400080030e2d00161ee800680070464002400180020994008800304d218e2001c23100090006001800d000e1934005864f000e00042b882f1090d002e00782710d8a0dac1e588a50e35001e32180038022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2480750 : (runProg 6 (evenMask 217) (s2480750,get4 s2480750 0) p2480750).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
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
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h28 h44 h52 h58 h64 h92 h94 h122 h123 h124
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u9 := (R u3 (R u1 Z9 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u3 Z303 3) 7)
  have u15 := (R u7 (R u3 Z311 3) 7)
  have u23 := (R u7 (R u3 Z312 3) 7)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u3 Z3911 3)
  have u97 := (R u3 Z3912 3)
  have u39 := (R u3 Z3917 3)
  have u103 := (R u3 Z3918 3)
  have u60 := (R (R u3 Z3933 3) u124 124)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have u188 := (R (R u60 (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) 60) u64 64)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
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
  have good : Claims4 f s2480750 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2378,Z3415⟩,⟨Z522,Z1553,Z2594,Z3973⟩,⟨Z788,Z1867,Z2796,Z4064⟩,⟨Z1058,Z2170,(R u57 Z3015 57),Z1058⟩⟩,⟨⟨Z185,(R u92 Z1375 92),(R Z2432 u103 103),Z3746⟩,⟨(R (R (R (R Z572 u4 4) u28 28) u44 44) u140 140),Z1598,Z2674,Z3994⟩,⟨(R u65 Z840 65),(R u101 Z1934 101),Z2847,Z4112⟩,⟨(R u94 Z1122 94),Z2256,(R u121 Z3150 121),(R u94 Z1122 94)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u92 Z1446 92) u124 124),Z2478,(R u3 Z3915 3)⟩,⟨(R Z646 u69 69),Z1750,(R u101 Z2734 101),Z4017⟩,⟨Z899,Z2055,Z2906,Z4148⟩,⟨Z1197,(R u101 Z2316 101),(R (R Z3233 u64 64) u191 191),Z1197⟩⟩,⟨⟨Z440,(R u94 Z1534 94),(R Z2537 u97 97),Z3948⟩,⟨(R u71 Z740 71),Z1818,Z2770,Z4042⟩,⟨Z961,(R Z2112 u97 97),(R u121 Z2939 121),Z961⟩,⟨(R u57 Z1239 57),Z2351,Z3294,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1322,Z2388,Z3475⟩,⟨Z529,Z1566,(R (R (R (R Z2619 u19 19) u35 35) u52 52) u179 179),Z3978⟩,⟨Z795,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2801,Z4072⟩,⟨(R Z1072 u69 69),(R (R (R (R Z2195 u11 11) u35 35) u44 44) u171 171),(R u57 Z3111 57),(R Z1072 u69 69)⟩⟩,⟨⟨(R Z190 u67 67),(R u92 Z1422 92),Z2439,Z3820⟩,⟨(R u92 Z584 92),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2680,Z3999⟩,⟨(R u65 Z851 65),(R u101 Z1939 101),(R Z2858 u103 103),Z4134⟩,⟨(R u71 Z1163 71),Z2264,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z1471 u30 30) u157 157),Z2485,(R u3 Z3927 3)⟩,⟨Z653,Z1754,(R u101 Z2742 101),Z4025⟩,⟨Z908,(R Z2059 u103 103),Z2910,Z4154⟩,⟨Z1213,Z2325,Z3240,Z1213⟩⟩,⟨⟨Z459,(R u94 Z1538 94),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3954⟩,⟨(R u71 Z749 71),(R (R (R (R Z1844 u4 4) u44 44) u52 52) u164 164),Z2780,Z4046⟩,⟨Z970,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2943 121),Z970⟩,⟨(R u121 Z1268 121),Z2361,Z3304,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1341,Z2412,Z3632⟩,⟨(R Z540 u67 67),Z1588,Z2633,Z3982⟩,⟨Z800,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2811,Z4077⟩,⟨Z1077,(R Z2219 u123 123),(R u121 Z3132 121),Z1077⟩⟩,⟨⟨Z290,(R u92 Z1428 92),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u3 Z3895 3)⟩,⟨(R u92 Z591 92),(R u94 (R u92 Z1643 92) 94),Z2689,Z4008⟩,⟨Z864,Z2028,(R (R Z2883 u64 64) u184 184),Z4139⟩,⟨(R u71 Z1171 71),(R Z2274 u124 124),Z3192,(R u71 Z1171 71)⟩⟩,⟨⟨Z386,Z1499,(R u57 Z2490 57),(R u3 Z3937 3)⟩,⟨(R (R Z678 u30 30) u142 142),Z1758,Z2753,Z4029⟩,⟨Z912,(R u57 Z2067 57),(R u57 Z2922 57),Z4160⟩,⟨Z1223,Z2339,Z3257,Z1223⟩⟩,⟨⟨Z476,(R u94 Z1542 94),Z2573,Z3961⟩,⟨Z770,Z1848,Z2786,Z4053⟩,⟨(R (R (R (R Z996 u4 4) u28 28) u52 52) u148 148),Z2148,(R u60 (R u57 Z3001 57) 60),(R (R (R (R Z996 u4 4) u28 28) u52 52) u148 148)⟩,⟨(R u121 Z1276 121),Z2368,(R Z3311 u124 124),(R u121 Z1276 121)⟩⟩⟩,⟨⟨⟨Z87,(R (R (R (R Z1365 u11 11) u19 19) u28 28) u155 155),Z2420,Z3666⟩,⟨Z546,Z1592,(R Z2642 u123 123),Z3990⟩,⟨Z804,(R u37 Z1911 37),Z2837,Z4107⟩,⟨(R u94 Z1104 94),Z2250,(R u121 Z3142 121),(R u94 Z1104 94)⟩⟩,⟨⟨(R Z298 u69 69),(R u92 Z1437 92),Z2464,(R u3 Z3903 3)⟩,⟨Z631,Z1729,Z2700,Z4012⟩,⟨Z882,Z2051,Z2888,Z4143⟩,⟨Z1177,(R u101 Z2304 101),(R u94 Z3204 94),Z1177⟩⟩,⟨⟨(R u65 Z424 65),(R u94 Z1530 94),(R u121 Z2523 121),Z3942⟩,⟨Z700,Z1799,Z2764,Z4034⟩,⟨Z952,(R u121 Z2100 121),(R u57 Z2926 57),Z952⟩,⟨Z1227,Z2345,(R Z3262 u123 123),Z1227⟩⟩,⟨⟨Z484,(R u94 Z1546 94),(R Z2589 u122 122),Z3965⟩,⟨(R (R Z780 u8 8) u15 15),Z1854,Z2792,Z4059⟩,⟨Z1019,(R Z2166 u122 122),(R u57 Z3011 57),Z1019⟩,⟨Z1282,Z2372,(R Z3316 u124 124),Z1282⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2381,Z3420⟩,⟨Z523,Z1554,(R (R (R Z2615 u35 35) u52 52) u179 179),Z3974⟩,⟨Z790,Z1868,Z2797,Z4067⟩,⟨Z1060,(R (R (R Z2191 u35 35) u44 44) u171 171),Z3105,Z1060⟩⟩,⟨⟨Z186,Z1384,(R Z2433 u103 103),Z3752⟩,⟨Z573,Z1600,Z2676,Z3995⟩,⟨(R u65 Z843 65),(R u101 Z1936 101),Z2850,Z4113⟩,⟨Z1125,Z2258,Z3158,Z1125⟩⟩,⟨⟨(R u71 Z364 71),Z1447,Z2482,(R u3 Z3921 3)⟩,⟨(R Z647 u69 69),Z1751,(R u101 Z2736 101),Z4018⟩,⟨Z903,Z2056,Z2907,Z4149⟩,⟨Z1200,(R u101 Z2317 101),(R (R Z3234 u64 64) u191 191),Z1200⟩⟩,⟨⟨Z452,(R u94 Z1535 94),Z2541,Z3951⟩,⟨(R u71 Z742 71),(R (R (R (R Z1839 u35 35) u44 44) u52 52) u164 164),Z2771,Z4043⟩,⟨(R Z964 u67 67),Z2117,(R u121 Z2940 121),(R Z964 u67 67)⟩,⟨(R u57 Z1242 57),Z2356,Z3298,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u94 (R u92 Z1325 92) 94),(R (R Z2404 u15 15) u39 39),Z3548⟩,⟨Z531,Z1583,Z2627,Z3979⟩,⟨Z797,(R u101 Z1891 101),Z2803,Z4073⟩,⟨(R Z1073 u69 69),Z2201,(R u57 Z3112 57),(R Z1073 u69 69)⟩⟩,⟨⟨(R Z192 u67 67),(R u92 Z1423 92),Z2450,Z3823⟩,⟨(R u92 Z586 92),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2683,Z4000⟩,⟨(R u65 Z853 65),(R u101 Z1941 101),Z2859,Z4135⟩,⟨(R u71 Z1165 71),Z2267,(R (R (R Z3183 u30 30) u58 58) u190 190),(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z368 71),(R u94 Z1474 94),Z2486,(R u3 Z3929 3)⟩,⟨Z663,Z1755,(R u101 Z2745 101),Z4026⟩,⟨Z909,(R Z2060 u103 103),Z2911,Z4156⟩,⟨Z1215,Z2329,Z3251,Z1215⟩⟩,⟨⟨(R (R Z462 u2 2) u9 9),(R u94 Z1539 94),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3956⟩,⟨(R u71 Z751 71),Z1845,Z2781,Z4048⟩,⟨(R (R (R (R Z992 u19 19) u28 28) u52 52) u148 148),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2944 121),(R (R (R (R Z992 u19 19) u28 28) u52 52) u148 148)⟩,⟨(R u121 Z1270 121),Z2362,Z3305,(R u121 Z1270 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R (R Z1362 u11 11) u19 19) u28 28) u155 155),Z2414,Z3661⟩,⟨(R Z541 u67 67),Z1589,Z2636,Z3983⟩,⟨Z801,(R u37 Z1907 37),(R (R Z2829 u23 23) u39 39),Z4078⟩,⟨Z1088,(R Z2220 u123 123),(R u121 Z3136 121),Z1088⟩⟩,⟨⟨(R Z294 u69 69),(R u92 Z1431 92),(R (R (R Z2461 u44 44) u64 64) u176 176),(R u3 Z3897 3)⟩,⟨Z594,(R u94 (R u92 Z1644 92) 94),Z2692,Z4009⟩,⟨Z875,(R (R Z2034 u8 8) u39 39),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4140⟩,⟨(R u71 Z1172 71),Z2276,(R u94 Z3193 94),(R u71 Z1172 71)⟩⟩,⟨⟨(R u65 Z415 65),(R u94 Z1527 94),(R u57 Z2499 57),Z3939⟩,⟨(R u94 Z681 94),(R Z1760 u97 97),Z2755,Z4030⟩,⟨Z916,(R u57 Z2076 57),(R u57 Z2923 57),Z4161⟩,⟨Z1224,Z2341,(R Z3258 u123 123),Z1224⟩⟩,⟨⟨Z479,(R u94 Z1543 94),Z2579,Z3962⟩,⟨Z771,Z1849,Z2788,Z4056⟩,⟨(R u92 Z1007 92),Z2158,(R u60 (R u57 Z3002 57) 60),(R u92 Z1007 92)⟩,⟨(R u121 Z1277 121),Z2369,(R Z3312 u124 124),(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨Z182,(R (R (R (R Z1366 u11 11) u19 19) u28 28) u155 155),Z2421,Z3668⟩,⟨(R (R (R (R Z569 u11 11) u28 28) u44 44) u140 140),Z1594,(R Z2644 u123 123),Z3991⟩,⟨Z805,(R u37 Z1913 37),Z2839,Z4108⟩,⟨(R u94 Z1107 94),Z2251,(R u121 Z3143 121),(R u94 Z1107 94)⟩⟩,⟨⟨(R u71 Z320 71),(R (R u92 Z1442 92) u124 124),Z2466,(R u3 Z3905 3)⟩,⟨Z635,(R (R Z1734 u2 2) u33 33),(R u37 Z2703 37),Z4013⟩,⟨Z892,Z2052,Z2889,Z4145⟩,⟨Z1182,(R u101 Z2307 101),(R Z3205 u122 122),Z1182⟩⟩,⟨⟨(R u65 Z427 65),(R u94 Z1531 94),(R u121 Z2525 121),Z3943⟩,⟨(R u71 Z733 71),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2766,Z4035⟩,⟨Z954,(R u121 Z2102 121),(R u57 Z2927 57),Z954⟩,⟨Z1228,Z2346,(R Z3263 u123 123),Z1228⟩⟩,⟨⟨Z485,(R u94 Z1547 94),(R Z2591 u122 122),Z3968⟩,⟨(R (R Z782 u8 8) u15 15),Z1855,Z2793,Z4060⟩,⟨Z1023,(R Z2167 u122 122),(R u57 Z3012 57),Z1023⟩,⟨Z1288,Z2373,Z3318,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2382,Z3470⟩,⟨Z525,Z1557,(R (R (R Z2616 u19 19) u52 52) u179 179),Z3975⟩,⟨Z791,Z1869,Z2798,Z4070⟩,⟨Z1067,(R (R (R Z2193 u11 11) u44 44) u171 171),(R u57 Z3106 57),Z1067⟩⟩,⟨⟨Z187,(R Z1393 u123 123),(R Z2434 u103 103),Z3756⟩,⟨(R u92 Z575 92),Z1603,Z2677,Z3997⟩,⟨(R u65 Z845 65),(R u101 Z1937 101),(R Z2856 u103 103),Z4132⟩,⟨(R u71 Z1158 71),Z2260,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u71 Z1158 71)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z1469 u30 30) u157 157),Z2483,(R u3 Z3923 3)⟩,⟨(R Z651 u69 69),Z1752,(R u101 Z2738 101),Z4019⟩,⟨Z905,Z2057,Z2908,Z4151⟩,⟨(R (R Z1205 u8 8) u23 23),(R u101 Z2320 101),(R (R Z3235 u64 64) u191 191),(R (R Z1205 u8 8) u23 23)⟩⟩,⟨⟨Z453,(R u94 Z1536 94),Z2548,Z3952⟩,⟨(R u71 Z745 71),(R (R (R (R (R Z1842 u4 4) u35 35) u44 44) u52 52) u164 164),Z2773,Z4044⟩,⟨(R Z966 u67 67),Z2135,(R u121 Z2941 121),(R Z966 u67 67)⟩,⟨(R u57 Z1248 57),Z2358,Z3299,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u94 (R u92 Z1326 92) 94),Z2409,Z3551⟩,⟨Z535,Z1584,Z2630,Z3980⟩,⟨Z798,(R u101 Z1892 101),Z2805,Z4074⟩,⟨(R Z1074 u69 69),Z2205,(R u57 Z3117 57),(R Z1074 u69 69)⟩⟩,⟨⟨Z284,(R u92 Z1425 92),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3854⟩,⟨(R u92 Z588 92),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2685,Z4001⟩,⟨(R u65 Z854 65),Z1957,Z2863,Z4136⟩,⟨(R u71 Z1167 71),(R Z2272 u124 124),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z369 71),(R u94 Z1475 94),Z2487,(R u3 Z3931 3)⟩,⟨Z665,Z1756,(R u101 Z2746 101),Z4027⟩,⟨Z910,(R Z2061 u103 103),(R u57 Z2919 57),Z4157⟩,⟨Z1217,Z2332,Z3252,Z1217⟩⟩,⟨⟨Z470,(R u94 Z1540 94),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3958⟩,⟨Z754,Z1846,Z2783,Z4049⟩,⟨(R (R (R (R (R Z994 u4 4) u19 19) u28 28) u52 52) u148 148),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R (R (R Z994 u4 4) u19 19) u28 28) u52 52) u148 148)⟩,⟨(R u121 Z1271 121),Z2366,Z3306,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z1363 u19 19) u28 28) u155 155),Z2415,Z3663⟩,⟨(R Z544 u67 67),Z1590,Z2639,Z3984⟩,⟨Z802,(R u37 Z1908 37),Z2833,Z4105⟩,⟨Z1089,(R Z2221 u123 123),(R u121 Z3137 121),Z1089⟩⟩,⟨⟨(R Z295 u69 69),(R u92 Z1432 92),Z2462,(R u3 Z3899 3)⟩,⟨Z599,Z1712,(R Z2697 u124 124),Z4010⟩,⟨Z877,Z2048,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4141⟩,⟨(R u71 Z1174 71),(R u37 Z2278 37),Z3198,(R u71 Z1174 71)⟩⟩,⟨⟨(R u65 Z418 65),(R u94 Z1528 94),(R u121 Z2516 121),Z3940⟩,⟨(R u94 Z690 94),(R Z1761 u97 97),Z2758,Z4032⟩,⟨Z947,(R u121 Z2093 121),(R u57 Z2924 57),Z4163⟩,⟨Z1225,Z2342,(R Z3259 u123 123),Z1225⟩⟩,⟨⟨Z481,(R u94 Z1544 94),Z2580,Z3963⟩,⟨Z774,Z1851,Z2790,Z4057⟩,⟨(R u92 Z1011 92),Z2161,(R u60 (R u57 Z3003 57) 60),(R u92 Z1011 92)⟩,⟨(R u121 Z1279 121),Z2370,(R Z3313 u124 124),(R u121 Z1279 121)⟩⟩⟩,⟨⟨⟨Z183,(R u92 Z1368 92),Z2424,Z3670⟩,⟨(R (R (R (R (R Z570 u4 4) u11 11) u28 28) u44 44) u140 140),Z1595,(R Z2645 u123 123),Z3992⟩,⟨Z807,(R u101 Z1932 101),Z2841,Z4109⟩,⟨(R u94 Z1113 94),Z2253,(R u121 Z3144 121),(R u94 Z1113 94)⟩⟩,⟨⟨(R u71 Z321 71),(R (R u92 Z1444 92) u124 124),Z2468,(R u3 Z3907 3)⟩,⟨Z638,(R (R Z1737 u2 2) u33 33),(R u101 Z2729 101),Z4015⟩,⟨Z894,Z2053,Z2890,Z4146⟩,⟨Z1193,(R u101 Z2310 101),Z3211,Z1193⟩⟩,⟨⟨(R u65 Z430 65),(R u94 Z1532 94),(R u121 Z2529 121),Z3944⟩,⟨(R u71 Z736 71),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2767,Z4038⟩,⟨Z956,(R u121 Z2106 121),(R u57 Z2928 57),Z956⟩,⟨Z1229,Z2348,Z3292,Z1229⟩⟩,⟨⟨Z486,(R u94 Z1550 94),(R Z2592 u122 122),Z3971⟩,⟨Z785,Z1865,Z2794,Z4061⟩,⟨Z1050,(R Z2168 u122 122),(R u57 Z3013 57),Z1050⟩,⟨Z1296,Z2374,Z3324,Z1296⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2385,Z3472⟩,⟨Z526,Z1560,(R (R (R (R Z2618 u19 19) u35 35) u52 52) u179 179),Z3976⟩,⟨Z794,Z1870,Z2799,Z4071⟩,⟨(R Z1070 u69 69),(R (R (R (R Z2194 u11 11) u35 35) u44 44) u171 171),(R u57 Z3110 57),(R Z1070 u69 69)⟩⟩,⟨⟨(R Z188 u67 67),(R u92 Z1421 92),Z2435,Z3816⟩,⟨(R u92 Z578 92),Z1606,Z2679,Z3998⟩,⟨(R u65 Z849 65),(R u101 Z1938 101),(R Z2857 u103 103),Z4133⟩,⟨(R u71 Z1161 71),Z2262,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z1470 u30 30) u157 157),Z2484,(R u3 Z3925 3)⟩,⟨Z652,Z1753,(R u101 Z2740 101),Z4022⟩,⟨Z906,(R Z2058 u103 103),Z2909,Z4153⟩,⟨Z1212,(R u101 Z2322 101),(R (R Z3236 u64 64) u191 191),Z1212⟩⟩,⟨⟨Z456,(R u94 Z1537 94),Z2560,Z3953⟩,⟨(R u71 Z746 71),(R (R (R (R (R Z1843 u4 4) u35 35) u44 44) u52 52) u164 164),Z2776,Z4045⟩,⟨(R Z968 u67 67),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2942 121),(R Z968 u67 67)⟩,⟨(R u121 Z1265 121),Z2359,Z3300,(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u94 Z1331 94),Z2411,Z3613⟩,⟨Z538,Z1586,Z2632,Z3981⟩,⟨Z799,(R u101 Z1901 101),Z2806,Z4075⟩,⟨Z1076,(R Z2217 u123 123),(R u57 Z3118 57),Z1076⟩⟩,⟨⟨Z288,(R u92 Z1426 92),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3868⟩,⟨(R u92 Z589 92),(R u94 (R u92 Z1633 92) 94),Z2686,Z4002⟩,⟨Z859,Z2011,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4138⟩,⟨(R u71 Z1169 71),(R Z2273 u124 124),(R u94 Z3188 94),(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z370 71),(R u94 Z1476 94),Z2488,(R u3 Z3935 3)⟩,⟨Z667,Z1757,Z2748,Z4028⟩,⟨Z911,Z2064,(R u57 Z2920 57),Z4158⟩,⟨Z1221,Z2335,Z3253,Z1221⟩⟩,⟨⟨Z473,(R u94 Z1541 94),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3960⟩,⟨Z758,Z1847,Z2784,Z4050⟩,⟨(R (R (R (R (R Z995 u4 4) u19 19) u28 28) u52 52) u148 148),Z2147,(R u60 (R u57 Z3000 57) 60),(R (R (R (R (R Z995 u4 4) u19 19) u28 28) u52 52) u148 148)⟩,⟨(R u121 Z1274 121),Z2367,Z3310,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z1364 u11 11) u28 28) u155 155),Z2418,Z3665⟩,⟨(R Z545 u67 67),Z1591,(R Z2641 u123 123),Z3987⟩,⟨Z803,(R u37 Z1910 37),Z2834,Z4106⟩,⟨(R (R Z1102 u30 30) u150 150),(R Z2222 u123 123),(R u121 Z3138 121),(R (R Z1102 u30 30) u150 150)⟩⟩,⟨⟨(R Z296 u69 69),(R u92 Z1434 92),Z2463,(R u3 Z3901 3)⟩,⟨Z628,Z1726,(R Z2698 u124 124),Z4011⟩,⟨Z879,Z2049,Z2887,Z4142⟩,⟨(R u71 Z1175 71),(R u37 Z2281 37),(R u94 Z3200 94),(R u71 Z1175 71)⟩⟩,⟨⟨(R u65 Z421 65),(R u94 Z1529 94),(R u121 Z2519 121),Z3941⟩,⟨(R u94 Z692 94),(R Z1763 u97 97),Z2762,Z4033⟩,⟨Z950,(R u121 Z2096 121),(R u57 Z2925 57),Z4167⟩,⟨Z1226,Z2343,(R Z3260 u123 123),Z1226⟩⟩,⟨⟨Z482,(R u94 Z1545 94),(R Z2588 u122 122),Z3964⟩,⟨Z777,Z1853,Z2791,Z4058⟩,⟨(R u92 Z1014 92),(R Z2164 u122 122),(R u57 Z3010 57),(R u92 Z1014 92)⟩,⟨(R u121 Z1280 121),Z2371,(R Z3315 u124 124),(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨Z184,(R u92 Z1372 92),Z2427,Z3689⟩,⟨(R (R (R (R (R Z571 u4 4) u11 11) u28 28) u44 44) u140 140),Z1597,(R Z2646 u123 123),Z3993⟩,⟨Z810,(R u101 Z1933 101),Z2843,Z4110⟩,⟨(R u94 Z1116 94),Z2254,(R u121 Z3149 121),(R u94 Z1116 94)⟩⟩,⟨⟨(R u71 Z330 71),(R (R u92 Z1445 92) u124 124),Z2472,(R u3 Z3909 3)⟩,⟨Z641,Z1749,(R u101 Z2732 101),Z4016⟩,⟨Z897,Z2054,Z2891,Z4147⟩,⟨Z1195,(R u101 Z2313 101),(R (R Z3232 u64 64) u191 191),Z1195⟩⟩,⟨⟨Z436,(R u94 Z1533 94),(R u121 Z2532 121),Z3945⟩,⟨(R u71 Z739 71),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2768,Z4041⟩,⟨Z958,(R u121 Z2109 121),(R (R (R u57 Z2929 57) u58 58) u185 185),Z958⟩,⟨Z1235,Z2349,Z3293,Z1235⟩⟩,⟨⟨Z487,(R u94 Z1551 94),(R Z2593 u122 122),Z3972⟩,⟨Z787,Z1866,Z2795,Z4063⟩,⟨Z1056,(R Z2169 u122 122),(R u57 Z3014 57),Z1056⟩,⟨(R (R (R Z1309 u28 28) u30 30) u154 154),Z2377,Z3328,(R (R (R Z1309 u28 28) u30 30) u154 154)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2480750 ok2480750)
