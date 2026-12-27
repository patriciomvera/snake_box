import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2479660 : Store4 := (node (node (node (node (node (lf 1204357) (lf 35737416622125) (lf 130307766132933) (lf 1204357)) (node (lf 46731190542357) (lf 8523341871) (lf 60480387940400) (lf 46731190542357)) (node (lf 720662262378037388) (lf 14832738445) (lf 141304157438144) (lf 720662262378037388)) (node (lf 125906229436579) (lf 1810525) (lf 116560312827956) (lf 125906229436579))) (node (node (lf 9731907717) (lf 3959857203) (lf 9076870068535266164902) (lf 9731907717)) (node (lf 117108525670533) (lf 4362584096) (lf 17114783975) (lf 117108525670533)) (node (lf 12819095703) (lf 14698569875) (lf 3195179) (lf 12819095703)) (node (lf 15503515811) (lf 123709890863261) (lf 1572928) (lf 15503515811))) (node (node (lf 112711552966797) (lf 99517749035156) (lf 15906726059) (lf 112711552966797)) (node (lf 18143619768341) (lf 125908377247941) (lf 16846119099) (lf 18143619768341)) (node (lf 87045020344130017658339344) (lf 770135) (lf 105563317338136) (lf 87045020344130017658339344)) (node (lf 102815948431523) (lf 140202833862815) (lf 125357748158536) (lf 102815948431523))) (node (node (lf 10805715081) (lf 102816351084699) (lf 1067481769849749676) (lf 10805715081)) (node (lf 102814874558611) (lf 119311039013061) (lf 69827176546366) (lf 102814874558611)) (node (lf 123708011454617) (lf 123709622509721) (lf 139648446742556) (lf 123708011454617)) (node (lf 1062946280693907596) (lf 9445746397716005191888) (lf 1062946280693907596) (lf 1062946280693907596)))) (node (node (node (lf 9463472261) (lf 3288702993) (lf 1062977070778040484) (lf 9463472261)) (node (lf 99516071190675) (lf 106115691405471) (lf 999474) (lf 99516071190675)) (node (lf 990879889489035404) (lf 6510223433) (lf 3195149) (lf 990879889489035404)) (node (lf 12148056197) (lf 68725718556701) (lf 126455917625396) (lf 12148056197))) (node (node (lf 13490069641) (lf 12148170899) (lf 7047274597) (lf 13490069641)) (node (lf 7822230218758660702340) (lf 141300197630113) (lf 8523849851) (lf 7822230218758660702340)) (node (lf 1318945) (lf 696340) (lf 3195229) (lf 1318945)) (node (lf 11879620745) (lf 139103053717661) (lf 125357211287616) (lf 11879620745))) (node (node (lf 148437157003280) (lf 4161159190) (lf 8389501029) (lf 148437157003280)) (node (lf 88520954929301) (lf 1026937276964864197) (lf 8389607516) (lf 88520954929301)) (node (lf 123705863954589) (lf 122610110881943) (lf 117657945423896) (lf 123705863954589)) (node (lf 129205167022243) (lf 1144037465621479582) (lf 138552693194836) (lf 129205167022243))) (node (node (lf 7674638256168252833928) (lf 1126004372998013082) (lf 8523735143) (lf 7674638256168252833928)) (node (lf 120409073901723) (lf 8560262142083443753096) (lf 9445881521099734106334) (lf 120409073901723)) (node (lf 11208532131) (lf 119311307448473) (lf 1409068) (lf 11208532131)) (node (lf 4228259887) (lf 9445746397715736690848) (lf 4228259887) (lf 4228259887)))) (node (node (node (lf 13221601413) (lf 106114751783085) (lf 1062977070777794724) (lf 13221601413)) (node (lf 117110136283283) (lf 140200551866543) (lf 2023603) (lf 117110136283283)) (node (lf 4228112407) (lf 123709085524113) (lf 3260687) (lf 4228112407)) (node (lf 125906229502117) (lf 123709890977949) (lf 1523770) (lf 125906229502117))) (node (node (lf 147336437301261) (lf 1482805) (lf 860261) (lf 147336437301261)) (node (lf 5838675991) (lf 1153027620231053472) (lf 17114833147) (lf 5838675991)) (node (lf 53330676293663) (lf 121510599237829) (lf 3252619) (lf 53330676293663)) (node (lf 127555161342116) (lf 1826911) (lf 1736788) (lf 127555161342116))) (node (node (lf 11678236816) (lf 1531963) (lf 130307900350637) (lf 11678236816)) (node (lf 972865490711134356) (lf 127008023060679) (lf 141304224653533) (lf 972865490711134356)) (node (lf 88521223381137) (lf 9076798002144061571222) (lf 94568469331996) (lf 88521223381137)) (node (lf 1417261) (lf 53332622934048) (lf 138552827412566) (lf 1417261))) (node (node (lf 14161191059) (lf 35738356244527) (lf 140203773485231) (lf 14161191059)) (node (lf 981886983952621714) (lf 15705260236) (lf 9445881518900173848766) (lf 981886983952621714)) (node (lf 1351717) (lf 1008925627771322520) (lf 125355869110316) (lf 1351717)) (node (lf 11745452199) (lf 15369789603) (lf 11745452199) (lf 11745452199)))) (node (node (node (lf 7231862348606289805445) (lf 106114751766673) (lf 9076870068535266394310) (lf 7231862348606289805445)) (node (lf 99516071190661) (lf 1144019321196232862) (lf 1859795) (lf 99516071190661)) (node (lf 12819112095) (lf 14698586323) (lf 3178785) (lf 12819112095)) (node (lf 1368103) (lf 123709890928845) (lf 123157785346106) (lf 1368103))) (node (node (lf 112710479126669) (lf 29140413874196) (lf 15638257893) (lf 112710479126669)) (node (lf 86871620378770) (lf 125907840344261) (lf 17114816747) (lf 86871620378770)) (node (lf 53330676293661) (lf 972894631594852500) (lf 3342715) (lf 53330676293661)) (node (lf 127555161325704) (lf 123710025195735) (lf 1884262) (lf 127555161325704))) (node (node (lf 5436219409) (lf 549473243359428634) (lf 130307497500845) (lf 5436219409)) (node (lf 1269787) (lf 1646665) (lf 139105000063196) (lf 1269787)) (node (lf 123705863938193) (lf 123709622509781) (lf 109961632350236) (lf 123705863938193)) (node (lf 130303739076749) (lf 123710025212065) (lf 126459138850916) (lf 130303739076749))) (node (node (lf 12013756563) (lf 4362592287) (lf 7449976881) (lf 12013756563)) (node (lf 144131132739452940) (lf 14832738501) (lf 141304358772929) (lf 144131132739452940)) (node (lf 12148056227) (lf 16846151899) (lf 102266661453876) (lf 12148056227)) (node (lf 16040452263) (lf 7248609381) (lf 16040452263) (lf 16040452263))))) (node (node (node (node (lf 1335429) (lf 3288719405) (lf 130307766132901) (lf 1335429)) (node (lf 46732801155093) (lf 8523341855) (lf 60480119504944) (lf 46732801155093)) (node (lf 990879889489084564) (lf 15906480269) (lf 3350935) (lf 990879889489084564)) (node (lf 12148121765) (lf 68725987057749) (lf 117659824472116) (lf 12148121765))) (node (node (lf 10268778629) (lf 483379) (lf 9076870067985174806694) (lf 10268778629)) (node (lf 117110136348821) (lf 35738289045536) (lf 17114783959) (lf 117110136348821)) (node (lf 14966579351) (lf 1744981) (lf 3178801) (lf 14966579351)) (node (lf 15503581351) (lf 139103322218653) (lf 109964048269376) (lf 15503581351))) (node (node (lf 918820095555379332) (lf 99517749035156) (lf 16040943787) (lf 918820095555379332)) (node (lf 13745439023113) (lf 117111747289221) (lf 2072701) (lf 13745439023113)) (node (lf 87046200935750735069642768) (lf 6308945942) (lf 1245208) (lf 87046200935750735069642768)) (node (lf 129205167038635) (lf 140202699612375) (lf 138551887888456) (lf 129205167038635))) (node (node (lf 11879456905) (lf 855786745484361882) (lf 1135037413930401964) (lf 11879456905)) (node (lf 120407060603027) (lf 8560262142083443769540) (lf 69827176415294) (lf 120407060603027)) (node (lf 123708011454609) (lf 119311441666201) (lf 98967589650476) (lf 123708011454609)) (node (lf 1062944631225090188) (lf 8302034753247350751392) (lf 1062944631225090188) (lf 1062944631225090188)))) (node (node (node (lf 10000343173) (lf 4362477585) (lf 8707908163813707907236) (lf 10000343173)) (node (lf 117108257235091) (lf 140200686117051) (lf 2056439) (lf 117108257235091)) (node (lf 2214846487) (lf 5436416017) (lf 3162383) (lf 2214846487)) (node (lf 15369412773) (lf 1567320846287667228) (lf 138550545711156) (lf 15369412773))) (node (node (lf 13490135177) (lf 12550824099) (lf 860263) (lf 13490135177)) (node (lf 7822230220957683957892) (lf 106115624206496) (lf 8389615675) (lf 7822230220957683957892)) (node (lf 18144022470681) (lf 6174711828) (lf 3277151) (lf 18144022470681)) (node (lf 15637815461) (lf 139103053652125) (lf 138551351017536) (lf 15637815461))) (node (node (lf 1302673) (lf 3355754518) (lf 7315693613) (lf 1302673)) (node (lf 119307280490633) (lf 954875284611965060) (lf 8389492828) (lf 119307280490633)) (node (lf 106113677910169) (lf 122609976533143) (lf 125354526933016) (lf 106113677910169)) (node (lf 837765199746654370) (lf 1843297) (lf 139652204838996) (lf 837765199746654370))) (node (node (lf 10134659219) (lf 1126002723126591642) (lf 7449927727) (lf 10134659219)) (node (lf 120409073868947) (lf 1794253) (lf 9445881521099734106302) (lf 120409073868947)) (node (lf 12013838499) (lf 123709622395033) (lf 109962706092076) (lf 12013838499)) (node (lf 11879702695) (lf 9445746396616225063072) (lf 11879702695) (lf 11879702695)))) (node (node (node (lf 11074183301) (lf 12953460911) (lf 1892455) (lf 11074183301)) (node (lf 86321931657349) (lf 140200551866527) (lf 2056419) (lf 86321931657349)) (node (lf 6375596055) (lf 123159329734856) (lf 3326223) (lf 6375596055)) (node (lf 125905692565637) (lf 139103053766869) (lf 109963645616186) (lf 125905692565637))) (node (node (lf 147337511043085) (lf 29140480991253) (lf 7047258185) (lf 147337511043085)) (node (lf 1252047977422454807) (lf 1153027620231053472) (lf 16980599019) (lf 1252047977422454807)) (node (lf 35736342732825) (lf 121510330671253) (lf 3187075) (lf 35736342732825)) (node (lf 1044931881714614408) (lf 69825498701911) (lf 1753174) (lf 1044931881714614408))) (node (node (lf 1187857) (lf 279255615845777434) (lf 139104127639725) (lf 1187857)) (node (lf 972861642219094152) (lf 14362935495) (lf 1153060609606910172) (lf 972861642219094152)) (node (lf 106113677893785) (lf 9076770979996205891734) (lf 98966515908636) (lf 106113677893785)) (node (lf 3984712917445207425036) (lf 53332622835744) (lf 139652339056726) (lf 3984712917445207425036))) (node (node (lf 10403111059) (lf 35738356244511) (lf 140203773452463) (lf 10403111059)) (node (lf 1286173) (lf 14027432133) (lf 9408965512754617893054) (lf 1286173)) (node (lf 55528894341157) (lf 14967087323) (lf 126455380754476) (lf 55528894341157)) (node (lf 12819226795) (lf 15504007331) (lf 12819226795) (lf 12819226795)))) (node (node (node (lf 1122313) (lf 12953460881) (lf 9076870068535266394278) (lf 1122313)) (node (lf 117108257235077) (lf 1581121) (lf 1859763) (lf 117108257235077)) (node (lf 10671579287) (lf 14295916691) (lf 3195173) (lf 10671579287)) (node (lf 6912598055) (lf 139103322218709) (lf 125356808634426) (lf 6912598055))) (node (node (lf 112711552868493) (lf 3557064724) (lf 15638257865) (lf 112711552868493)) (node (lf 117658348617879) (lf 125908377215173) (lf 17114816731) (lf 117658348617879)) (node (lf 35736342700049) (lf 990909030104334484) (lf 94568200896536) (lf 35736342700049)) (node (lf 1400875) (lf 140202833862875) (lf 2064508) (lf 1400875))) (node (node (lf 9731940489) (lf 549471593488007194) (lf 139104127393965) (lf 9731940489)) (node (lf 155035032076315) (lf 6979977289) (lf 140754468831452) (lf 155035032076315)) (node (lf 123708011454621) (lf 119311441764553) (lf 116558702215196) (lf 123708011454621)) (node (lf 792728653582860428) (lf 123710025179297) (lf 138553766936676) (lf 792728653582860428))) (node (node (lf 7748434236364146507923) (lf 8523358271) (lf 7315529777) (lf 7748434236364146507923)) (node (lf 414348759850500116) (lf 15906480325) (lf 141304224555201) (lf 414348759850500116)) (node (lf 15369281699) (lf 14967070875) (lf 105565196386356) (lf 15369281699)) (node (lf 16040583343) (lf 59380608049188) (lf 16040583343) (lf 16040583343))))) (node (node (node (node (lf 1335443) (lf 4362477615) (lf 130307497435301) (lf 1335443)) (node (lf 46732801187861) (lf 96114251527134608856825886) (lf 59380607877168) (lf 46732801187861)) (node (lf 990879889489084556) (lf 8707854109071898083468) (lf 3293449) (lf 990879889489084556)) (node (lf 11611185285) (lf 53332555767837) (lf 123157382692916) (lf 11611185285))) (node (node (lf 110511187370117) (lf 12550840499) (lf 1908841) (lf 110511187370117)) (node (lf 117110136283269) (lf 4362469408) (lf 16577781975) (lf 117110136283269)) (node (lf 14966841503) (lf 753749) (lf 3277119) (lf 14966841503)) (node (lf 126455515504802) (lf 139103053717709) (lf 116561118134336) (lf 126455515504802))) (node (node (lf 918828891648401540) (lf 12148048020) (lf 9224444023324234498218) (lf 918828891648401540)) (node (lf 17593863946260) (lf 125907840311429) (lf 68727664902236) (lf 17593863946260)) (node (lf 88521357631641) (lf 712726) (lf 109961363914776) (lf 88521357631641)) (node (lf 129204361715875) (lf 122610245099679) (lf 117661971955796) (lf 129204361715875))) (node (node (lf 11879587985) (lf 1126004372998078634) (lf 1135037413527748780) (lf 11879587985)) (node (lf 120409073885339) (lf 8560226109437932765320) (lf 141304358887647) (lf 120409073885339)) (node (lf 7084274890716363292816) (lf 123709622493385) (lf 102266124582956) (lf 7084274890716363292816)) (node (lf 1062946280693858444) (lf 9445746397716005191840) (lf 1062946280693858444) (lf 1062946280693858444)))) (node (node (node (lf 10000375941) (lf 11215908654132681342992) (lf 1044961022799544484) (lf 10000375941)) (node (lf 99516339626131) (lf 140200686117039) (lf 2023651) (lf 99516339626131)) (node (lf 4228128799) (lf 6510223377) (lf 3211535) (lf 4228128799)) (node (lf 15369281669) (lf 123709890978005) (lf 139650057355316) (lf 15369281669))) (node (node (lf 900803498022609028) (lf 12550824083) (lf 7047274569) (lf 900803498022609028)) (node (lf 1237015) (lf 140750441922736) (lf 8523833403) (lf 1237015)) (node (lf 35736342749213) (lf 6174711828) (lf 3318163) (lf 35736342749213)) (node (lf 15637815433) (lf 9298167940976811344076) (lf 139650862661696) (lf 15637815433))) (node (node (lf 1433745) (lf 4161060886) (lf 8389500973) (lf 1433745)) (node (lf 720660063086346376) (lf 1026932878649892996) (lf 141304224768237) (lf 720660063086346376)) (node (lf 123705863954585) (lf 9076798002144061571270) (lf 138548666662936) (lf 123705863954585)) (node (lf 1053937981860438178) (lf 53332690051105) (lf 123159664394326) (lf 1053937981860438178))) (node (node (lf 10403094675) (lf 1564735) (lf 8523735087) (lf 10403094675)) (node (lf 837756402579759250) (lf 1925325) (lf 9445881521099733975230) (lf 837756402579759250)) (node (lf 11476983971) (lf 1008925627905638600) (lf 117659287601196) (lf 11476983971)) (node (lf 12819243183) (lf 15504023779) (lf 12819243183) (lf 12819243183)))) (node (node (node (lf 13221666949) (lf 12953460909) (lf 7382827111) (lf 13221666949)) (node (lf 99516339658901) (lf 864796144299262110) (lf 2056403) (lf 99516339658901)) (node (lf 6375858207) (lf 114912656949392) (lf 3227927) (lf 6375858207)) (node (lf 125906229436549) (lf 121510733455517) (lf 116560715481146) (lf 125906229436549))) (node (node (lf 86321394720901) (lf 3557179428) (lf 860233) (lf 86321394720901)) (node (lf 118207768879251) (lf 140750441808032) (lf 16980599003) (lf 118207768879251)) (node (lf 53328528777241) (lf 990910679573217476) (lf 3195259) (lf 53328528777241)) (node (lf 127554490237064) (lf 53332690001951) (lf 1835104) (lf 127554490237064))) (node (node (lf 5435957257) (lf 549473243359494186) (lf 139104127590605) (lf 5435957257)) (node (lf 972865490711134344) (lf 15436677319) (lf 140754468946156) (lf 972865490711134344)) (node (lf 123705863938201) (lf 9076798002144061472918) (lf 102265050841116) (lf 123705863938201)) (node (lf 486415151055323148) (lf 53332488618016) (lf 138553498501216) (lf 486415151055323148))) (node (node (lf 12013723795) (lf 69823350956091) (lf 131407344877742) (lf 12013723795)) (node (lf 18143888236565) (lf 14832771277) (lf 141304359002337) (lf 18143888236565)) (node (lf 160535408902181) (lf 14832853147) (lf 138550008840236) (lf 160535408902181)) (node (lf 16040452267) (lf 15772442787) (lf 16040452267) (lf 16040452267)))) (node (node (node (lf 145137145610249) (lf 1466419) (lf 8781695141208057757862) (lf 145137145610249)) (node (lf 117110136316053) (lf 35738356162593) (lf 1728691) (lf 117110136316053)) (node (lf 12819095707) (lf 14698602707) (lf 3309861) (lf 12819095707)) (node (lf 161635054764071) (lf 123709890928797) (lf 138550948364346) (lf 161635054764071))) (node (node (lf 95118293049477) (lf 12148162724) (lf 15638241481) (lf 95118293049477)) (node (lf 117658348609682) (lf 117111478853765) (lf 17114816699) (lf 117658348609682)) (node (lf 53330676293657) (lf 990910679573102740) (lf 98966247473176) (lf 53330676293657)) (node (lf 163830319906859) (lf 123710025195679) (lf 2080894) (lf 163830319906859))) (node (node (lf 10805715085) (lf 105015911276699) (lf 1135037413930598604) (lf 10805715085)) (node (lf 102815008792731) (lf 6979919880) (lf 2089087) (lf 102815008792731)) (node (lf 106113677861009) (lf 119311441764505) (lf 123155772080156) (lf 106113677861009)) (node (lf 1062946280693907620) (lf 141302345474265) (lf 139653278580836) (lf 1062946280693907620))) (node (node (lf 1220629) (lf 8523341883) (lf 60480388137040) (lf 1220629)) (node (lf 121506840682651) (lf 13758931085) (lf 141304291885280) (lf 121506840682651)) (node (lf 99517413499043) (lf 16846119067) (lf 1474612) (lf 99517413499043)) (node (lf 8781505959783715651750) (lf 6980149284) (lf 8781505959783715651750) (lf 8781505959783715651750))))) (node (node (node (node (lf 10872832132) (lf 4362477613) (lf 1062977070778040516) (lf 10872832132)) (node (lf 86321931657363) (lf 106115691405487) (lf 1007667) (lf 86321931657363)) (node (lf 990878240020267148) (lf 1712209) (lf 3178765) (lf 990878240020267148)) (node (lf 15369347237) (lf 68725987057693) (lf 125356405981236) (lf 15369347237))) (node (node (lf 10268844169) (lf 12148170915) (lf 7047274597) (lf 10268844169)) (node (lf 6641530511650192507012) (lf 141300197744801) (lf 2056315) (lf 6641530511650192507012)) (node (lf 8191210140627843104918) (lf 6174711828) (lf 3342673) (lf 8191210140627843104918)) (node (lf 11879637129) (lf 121510330736797) (lf 117660629778496) (lf 11879637129))) (node (node (lf 918828892453707908) (lf 4161159206) (lf 1941613) (lf 918828892453707908)) (node (lf 17593863946248) (lf 125908377182341) (lf 8389607532) (lf 17593863946248)) (node (lf 106113677910173) (lf 122610110881991) (lf 116558433779736) (lf 106113677910173)) (node (lf 129205167055019) (lf 140202699612319) (lf 123159530176596) (lf 129205167055019))) (node (node (lf 14027071633) (lf 1126004372998078618) (lf 1957999) (lf 14027071633)) (node (lf 102815008776339) (lf 8560262138234951729288) (lf 141304358756543) (lf 102815008776339)) (node (lf 8265006124671624741008) (lf 123709622493337) (lf 105564659515436) (lf 8265006124671624741008)) (node (lf 3288719403) (lf 9445746397716005126304) (lf 3288719403) (lf 3288719403)))) (node (node (node (lf 11074117765) (lf 11879702701) (lf 1062975421309026468) (lf 11074117765)) (node (lf 117108525670547) (lf 140200686117023) (lf 2023635) (lf 117108525670547)) (node (lf 6375612447) (lf 1513262256791027728) (lf 3244303) (lf 6375612447)) (node (lf 99517413499013) (lf 139103322218715) (lf 105565599039546) (lf 99517413499013))) (node (node (lf 1155085) (lf 837768498751226002) (lf 7047274569) (lf 1155085)) (node (lf 2080579607) (lf 140750441922720) (lf 1702429936701104186) (lf 2080579607)) (node (lf 35736342749209) (lf 119311307530437) (lf 3285391) (lf 35736342749209)) (node (lf 96768164659336) (lf 9298167940976811278492) (lf 1638472) (lf 96768164659336))) (node (node (lf 1433759) (lf 34088216215574) (lf 139104127639781) (lf 1433759)) (node (lf 7969714099905612644488) (lf 1026937276696404100) (lf 141304224768221) (lf 7969714099905612644488)) (node (lf 123708011454623) (lf 8191327264458147414166) (lf 139648178307096) (lf 123708011454623)) (node (lf 1053944579064422562) (lf 53332622934096) (lf 125358687682646) (lf 1053944579064422562))) (node (node (lf 12013707411) (lf 4362592315) (lf 140203773485287) (lf 12013707411)) (node (lf 981871590655615122) (lf 1925339) (lf 9445881521099197104318) (lf 981871590655615122)) (node (lf 8338730055520019054755) (lf 1008925627905540248) (lf 123156845821996) (lf 8338730055520019054755)) (node (lf 16040468655) (lf 15772459235) (lf 16040468655) (lf 16040468655)))) (node (node (node (lf 13221798021) (lf 11879686289) (lf 60480119693350) (lf 13221798021)) (node (lf 117108525703317) (lf 1144019871287591070) (lf 2056371) (lf 117108525703317)) (node (lf 10805829783) (lf 14430150867) (lf 3277083) (lf 10805829783)) (node (lf 8412526040113556504708) (lf 139103053766813) (lf 117660227125306) (lf 8412526040113556504708))) (node (node (lf 95118293082253) (lf 3557179412) (lf 128108608659657) (lf 95118293082253)) (node (lf 118208171548823) (lf 117111747322053) (lf 16980598971) (lf 118208171548823)) (node (lf 35736342732817) (lf 990910679573217428) (lf 3219847) (lf 35736342732817)) (node (lf 127555161342088) (lf 1576329145188270110) (lf 1867876) (lf 127555161342088))) (node (node (lf 5436088337) (lf 549473243359494170) (lf 139104127590573) (lf 5436088337)) (node (lf 972865490711117960) (lf 15436792007) (lf 140754468946140) (lf 972865490711117960)) (node (lf 106113677893777) (lf 9076798001593970114710) (lf 1277980) (lf 106113677893777)) (node (lf 130303739125901) (lf 123710025212113) (lf 139653010145376) (lf 130303739125901))) (node (node (lf 14161207443) (lf 4362592303) (lf 139654017663150) (lf 14161207443)) (node (lf 51129505521691) (lf 15906513101) (lf 141304359002305) (lf 51129505521691)) (node (lf 11611185315) (lf 14967070931) (lf 139649520484396) (lf 11611185315)) (node (lf 12819226791) (lf 1876069) (lf 12819226791) (lf 12819226791)))) (node (node (node (lf 84122371432581) (lf 434227) (lf 9076843046387410583718) (lf 84122371432581)) (node (lf 99516339626117) (lf 4362584112) (lf 1126035161941164210) (lf 99516339626117)) (node (lf 14966579355) (lf 14430134419) (lf 3227943) (lf 14966579355)) (node (lf 11745419427) (lf 139103322218701) (lf 139650460008506) (lf 11745419427))) (node (node (lf 112710479093893) (lf 12148162708) (lf 16040960235) (lf 112710479093893)) (node (lf 1253401) (lf 125907571875973) (lf 16846250171) (lf 1253401)) (node (lf 53330676293649) (lf 1761367) (lf 102264782405656) (lf 53330676293649)) (node (lf 102816082665643) (lf 140202833862871) (lf 116561655005256) (lf 102816082665643))) (node (node (lf 11879456909) (lf 105015911211163) (lf 1135037413930598572) (lf 11879456909)) (node (lf 120407194837147) (lf 128107668906183) (lf 69827176546398) (lf 120407194837147)) (node (lf 123705863905425) (lf 123709622509769) (lf 138548935098396) (lf 123705863905425)) (node (lf 8707655931444491223180) (lf 141302345441441) (lf 139654889193596) (lf 8707655931444491223180))) (node (node (lf 29139004497941) (lf 69823216705583) (lf 60480388137008) (lf 29139004497941)) (node (lf 121506572230805) (lf 15906611405) (lf 141304291655872) (lf 121506572230805)) (node (lf 125905692565667) (lf 9224371956933029675162) (lf 109963242962996) (lf 125905692565667)) (node (lf 1450033) (lf 59380608049188) (lf 1450033) (lf 1450033))))))
set_option maxRecDepth 524288 in
private def p2479660 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x76a399c4bf04c91cc610b80508e5f01f4396c1710471097e082825f03b50c0617f830103c11cae042868c8e5312fc0e182648e4f02142fd4725897e10fc220865909d51c8e01380cc8cb3124413245198a3201220a0c0490282146628585330a310d560b885fc869f0d3c24783548a3714dc28d4653894a0b441aa452f815a0342292c6590b210a16142852500911446297851084d305dc0b4867f0ca6076a131c269092e098a390c07d064d1c7e0c281b88e3b12fc178471b87020c9238cc0b506a1102e0c383ed08151c5e1c0870a8e2b00ac06b464f8436193a389c07d0bf513c6013806889df13c424584ee8e230fbc204470f86121212386c44d09951c2e25484c88e1302b41a8468d8d1a08da383c0ad07620d42382c44303991c0e0c684088e0305dc0e081da8dff07040b746fd82e205dc0c28239000e01f407081028df700dc0a881088df300ac0db46f7842a0ab237ac085064d1bce25586f1870e1322377c22504851ba622384d88dbf020c11b46c5843e092a361c07f046d1b0618b835b066d1afe1c9837e8c971124265462b80560b9a2e5c383064d148e0588248842308641088050841b083429180488a9f04d41ea418184b6133425884b3099e172c2fc8671096e167c24a84930582103c19d86c10122060212dc4b1099e172c338825b0c96177212dc4b10d7e153c25984cf0b9617e433884b70b3e129c315858d0d8a096c258807d0c561b0c2c646c5896212dc2cf86710c561634110845b0d8918ae25884cf0c56172a286c50d00911b3610386de8c97115432546bf896212cc26785cb0bf219c425b859f092a1ba42c686cd0bba0b0435f833a8d9b12c433884cf0b961bbc2bb84b70b3e1ba436646ef88b6192a376c6bd06751ba625884b3099e172c2fc8671092a027437446eb813a08fa374c33b05f6192a366c6cd0b191b9e051823e84b7088411b823500fe05c40b9825a8dcb047c07846e382661b3a36fc139054918fe137829e899f12c42678497047a1b7c2ee8171030618fc2bb46e185ee0bd426d46df892e1b760c5823c8db7064412146d985fa103a36bc30907a91b5625885bc8da704cc1504433892e08f21ffc43307fd096e2bb825b0ac11ade03986b68da309bc150432d870a0cb2366c1730bfd1b26249843d08111b163078576899f12c4267858c8be301f408445ad81060ca2267c4b70962167c11084cf0be21582267c4b70962167c11086bd0d8a133c26684b70962167c2d6867084b7010408381e301b206ec12d45ad84421b342d68493046e020c2a781530d911b36249829b09fe08dc041854f02aa1b2611a810902e20bf4020840f0aee05cc2ee46c5896219c425986c500fa021404185610a9e105c36485ad0d9a136a367c20705491b3625884b3082e19c4181845b021215dc365c20702520a92364c15309b61b1e18181088d8b12c4361c4b70c16167a360c58d0d7f088435ec07d046d1aee02081e48d7307c40b681ce8d6f046c07846b5857e1032359c1c303c51a761f684390d391ac622685f28d5f10e40d846a787261a9a356c15d04360aca292c5110a5e1492355c449098d05fe0c9817f000d1aa616083348d4f0c6419d46a587da0aec21b840c8d470634163840c8d4309ec14f469f86320cd234ec17b08111a6e1f784068d33026c19c469780ca07bc028430d861a121234ac2d708760b4a349c4a9098d1a4621f847703f607d4132405585ba015416d467f842a19fa347c27d049119e61b586788d1b121c2644681837e1a02345c2bb080d1a2616883568d0f0a4414980508d0b13d4341c3bf094613b2340c0dd00a119fe0bb81ae8cfb0704135467b812e0ea418b83368cf305540674289850e0a2233bc26704d619ae08c866a8ceb083c0284673811a08fa338c4b3096a0bc2337c28d051e01420b4c1b702d206e2336c22d0456001a335c1f300a119a61f6840682fb05f4121466788ae1022332c17d0479198e1f6840c8cc30bec17c84d28cbf0224120465d85a212941a9465b8712196625584c88caf12342044655857610321fec42907f908e610f82388ca705b421d81a485130a24028465183da0464028464f84260142326c1790479192e26a84db096617e2324c49907e218cc19c46478712132a322c4a306a1074e22581d28c8708a4320c089047d18fe225863d88620ffa31dc43107f918e610a8183035d18de22b84d48a4314dc2904635844a08f2319c08b000d18ae24b862a8c6309f4271432f89320cbc206462f8752135a316c229012208fa315c23d047e02442f64629896e127a313c3ed0872106a312c229044e001a311c11b00e602e20c0c181032a001a310c31706a1187e1d484d88c3b04741bf461b888e135230cc3170699185e045831b066d031e1c483268037006c06346158146090a289c09d0489140e02485030a25184e1c383d08c2306640d7460f82e608d2306c16d0349182e11082368c1304f4150460783160902302c26f0c0704e415046018642127a2ffc221046917f610f82348bf7087c11b45f9872617de1d282f08beb012c02682948be712ac26345f1810a08da291c50b0a66148a2f7c159029201422f6c1790bd7062400345e981620d1220bc39707560bc20cdc19b08d6105a2f3c2bb06691766218842b0bb1179613785e3840e0a7a2f0c23d047e022404c8179000d) (q (ReplayFast.packedGroup 6 0x1d9a40ec0e50e7907261fa81c888cb0e0c385445f88be0bb423247b780061eda3dfc0030f7d1cfe115873e8a63130429841c9845607223b0c3ed0ec11f5625f87d490370424081803d01c2001a138c29f054a09c409f850e903312343a34817838609aa40ac2bb0671204e22984d4902302c43a5442d861210b416d480f86120b6a3f9c44d0fe51f8e0258027017a0352179c2f3062914c6075822d000a000417785310fc609aa406c44707f1202e21d841a8d370aec21e869a90130284403c08f000d1e6e21c879a900b12cc22784d48bb711342ed406380c600b40da48038756136a010c21b004206e2005c00300161f0400a81b9081a07ac1f681a490030fcc0d0841a8fff038408347fd87660d023fdc01505951bf622581730df91fe601a81008fe31a8c16387f107de1fde1d3839505e11fd619c833705f20b323f9c38709951fc635180a109320cea3f7c44d0d251fb60c681b88fd7111c34947e9848a08fc0bc877983121de2326c2270c991f9e04f87e6818f020406347d9896e1f623f3c189048915b62d382070ad91d4e13e87528fcb0cdc04880068fc707cc0e642df88360b7c21147e1812e0da419e40638362018c0da47df810a01fc2a346f189521bc23eec18d0fb705ec00347d9844a099a3ebc27b09c51f5626082f08fa707cc0fb816e8db30c0c36c43fb82e60fea307c21f0c1d1a361c3807f0d191f4624384c68deb0e1437a47cf826e1ec23e6c0d7022e034a3e5c51f0a1d1f2601581b88f8f055c0a380508d87087c36147c588921a4a39ac735083d1f0e09180bc8f83002c00981b48f7f061401e81e503b611040e74613826a184a383c38100fa1c1a213c4270f7b11a420a47bb8bfa15e23dcc38309951ede1f8840d0812115416540b986a60d34091806b01711ece2b28665830619943d982450452026604c80068f6b012428380308f6708f40c786650c83190400343d386120f4a3d8c20b05491ebe18b83348f5b0e4c19b47ab857a1a623d4c44b08fd1e9e25a839309ad1e9610d82b48f4705cc11d47a1896611823cfc091014a001a3cec45505e11e6e1f6841e8f3302b41d8873a8f2f127419b479586d20ce23c9c2790f2304c4150478f83ee07e4275416d83e205b239bc22b0e6d1e3611680e104cd05b60b681cc8f17060c31a4707818a1c1c1e84789822e02e23c3c07501791e1624384e0839307240b747838576103424c83388f0311c427544df8766137a3bfc5510ce6001a2acc76f0ab11df603e83288ef70c84114849e8ef308a4003477182760a922aec7710ab91a2625286888eef0fc4207474b826a03122b3c74b0acd1dd609e82a48ee704440624771811a1dbe04f80068edb088c244476b8b1a13dc2bd476988ae1362087c10d021e138a13fc4ad04fe11b4270476788ce106a3b2c2750ea502a600180a88ec701b40544761857210dc203475f81b20ec41bf475d8966113c26c475b88aa113c1784759887e11d23abc13d0266157203bc077093d1d560ca86b48ea712b4134475183de11d2092c11d024a0dfa3a7c45b0e9b114c1784673845219ca3a5c4d709b612cc25a845b05e11d2610384848e8f103420482fb059501ce08d807301791d1601b81da8e87125419b452f833214bc1254741842a0aaa39fc1c10e660bc2394c22d0e520bc239ec4c106fd1cee1a78351094a0b52396c3ef093d1c1617e833a8d7f0bfc17d833a8a63130429882668a730a2402880dd04c514de115826a8a6b035c066835d017914ce24e833a8843087c124441d883a1234210453181d6001a296c4b50d7d141629685048a3f14c428f45158a621452285c5370a1514a629b85288a1314dc28440498a660122257c539095d142e29a84ae8093142c024450f8a1e0122205c43908151afe18c86be8d67114c35946fd88520fea0bec22702f91a3e111868e8ccb089c332460d83e2183233fc1f50e09032e065867e8d030efc1f2467f8e56155a337c0b1068518ae168862a8a231444024466388ce13ca17bc4390cc5097e246840e8197097c06582f7043e032c36f853e8ca30fb420441fd834607f231ec0b10b2d0bde30580830a85097e11883230e361684065825f04621bf417b417f895205fa12fc25f051109a623484e08197168406582aa82ff0e0c26240cb8b421c6c134866f0ca209b439d80cb00fa040c06c811d053207cc0ee8171030e1cf42cd84490c79032e32882690cde1a042da873b098605fc01e804104da1cb40288125023a040c04380cb0cea001c0cc867e8e5b07cc39681dc8e7709b4223845d00fa040c06c873b0e7b088425582568e771a4c2cf4735833219d610f8246819700ac065831507c51176305859082ff04140848675023a01b414c80f103e60bac17781db02fe1172340c2b5098613f61e584fc8ceb04140f0811d03e60a62134c651009a012c01b86fb05320414043809301e20bac003804d09e2009c13482b509f20c4a328c289006e1bec04380930e02001a032c0650ca1069e0d380cc842f085c33a42f78e761a0417b425f806e097c084810500260384054472b87121caa340c0410e690bde3408109020a076c07280e1088202a4178800b05ee01a239dc1dd0d7607940e081c3007a001c178866d01c213041334739815a066412547378382099239ac03d03ae19b4131826501ca1c72340c1050d02) (ReplayFast.packedGroup 6 0xaec21e865510d21e0a2b9c2c701360cf22b8c017000d15ae085858088db1d3c26c42c9874e0e5438e410b8592042c232c329010615f2164c2c9084b1644256876c859320d419442978c7616da0a1c35f0ca504de0408328821f1e14291410b821e042c13f85908217119413d83cb026e0a7c150820b0216050a087c54309ba119423c827b053622bc0aa83a3052e10942158431086a178c08784b70ae615c42b58893114600ac04c882d0a62024c003817b0342011402f81b2852f11e445784650746150c26e827b026e12dc1e58323053611b43208421015a15a414b81d90ed20b24003464182aa223c32042c982aa008c04981850cf20b22236c20705461ba4453846d08fd22be09b8556914f042c3d9c057090919062a985630746043e32080931035042e085810f090e092209bc8af04f60a7c1508857040e04dc3d9851f8e4e15e209bc1370a3e1d9445347b38f6614fa457c7270a8617842be46678872199a315c43b0c552186258886080170634005462b86c618aa3d5c3690f5522b625b82668e470574391488d85fa2232333c3ed0ccd224e44988a30ae111e623c85ba915310ac3de48a7833a1d12328c4390ca111e613d84a908f104be09788a8831f063c37748218abe0234453481b83b2206a40bc4c10f191f563ea882105e11c7638e88168f53081c3d448ab831618d229dc53f0f1614ea454c13b0a191d9e3a2876709c1157607981d90ab9229e3b7855e914b0044165446589ba0a6c23248a38756228a232c4650b691de61228779047d119613d860908c9213e1cb884e88cb11942a148a388aa1362450c4b709ad11e6270829f08f21a4a416c3971059227e1d5889d88b6136244dc27b0c1122662d885ad0a8521a604d864888cb16f423285b48cbf08a432f47d787de21a22f0c2250bc11eb618c87ac88cb168423287d70b7518b6122862d0bd921f610f88948cf718bc26d8495096a12cc35f82f088cb21f4232887f0cf609ec301855690fb11941ae887e88cb21f423285a50fae1722232c87d08ca16ea423c0e5072e211a43ec5b1011215f41928381043e21f425384888c83076414b8006831317b412240898c9a02240c486250c81022632680890489209625a875a8f330f3419245378bfa05cc2db420f841e2092271c79909c50b0e29b849d092a0c6418d800704ca0b0c44bc1c305e122562dd84a909110476132811d04d5224e178875d0ae122061f9822b0c511f5e254827b0e1622043eb4891857e104208ec11d01dd1c0605b834e8c0308b43004297896e021c11680e10f1a09ac0e181bf052e040408180410e01205e11680e1102e0bc2447c09510651c26248821d093a1c2412448478126211a41ac07d106504c60988834911b00441664055845a015214bc119052d0266072809880af015c0a1488b88ae21e2444c46703321072164c03d0591015618f80548feb1fd400b8338910f00ac173c2bb087a0b9a1a1c7030596101a088c1110685212e06e884a910b0ea43a184d8910717b41204663828a198a440c3cd0541212e0a2810081330e5c08140898112026213ac221095a09d4425860b01ea095a09bc12d026e143a43fc7fd0b6521f627f84d690f70eac01f810890f312dc26a48778632207200cc2c500310b26084801907560b2202ac0e100f5007616e8055003921d601c810890e711442074699858e1a62438c02300561fd2437c4bd0f19064e1638193081d21b60ae814b00a1199e0c3866690d70d7433d40d181a2035c05b802700a1215e13b88568cc7054402844818cc6120234ac4230d2a106a434c44f081d219e21a84310b811fde19185f90fed20ee18b835b107521961c982f090c70b04178486189ee18ba42fc3f1093d171e160845908210b0e1d382c284b7096c317455b8b8e0e8c2ad485d80f20dfa42dc3b107a521661168006876f17a41db4853862e214a42bc205053d0dd6080810906ea03c2161c0a105860cf23eec7dd0d5d215619a8015066d0de61bc849e90a70d6c2f348518722213e18e881c909b0aec19e47f78b921fdc2af484b84ea0a823d8c13d0d9d1dc61058770827f04fc3d840cb842a032a424c4ab0d55211e01e8106908b0ecc1a14843896e1362420c31b000d20fe0c186ee906b04fc281482b830a20aa3a2c22310691cfe1ae86188e030e5c17842ff840e1a820f1c71b0b4907660ec8701038207640f1822b0e8a0374131826b00ca1f5417f810483c707040ec817703c519f61d3810883b3000c33e804103b21cfa37fc1a10dfd14de0e080030cfa14dc39f8263008203743a2c2170e011cc625b862e8a6f07643a2806503da14dc08e87308a6f0704001867d020a14dc1d382f0907b114441e47d3843e148a0ecc1c1000619f41158041006e0bc4144868707ea14dc25f811d052e1f4c0fd81d908891d160e080030cfa08ac0bb87010e8a010417883f50a6e1f4c08e8050907b1164178458984d2162241dc2b7074e0cd241cc4d505fe135a41bc103020e0174022483584fa091a419c225047d19f607284c10cda19f2418c3a3099e135a417c2c70a6520b60728104905700f40f24829850e071c1324827892613b229bc4bf0a6d20960df81da90471304410c0e504cd1cce2208732903f055c01a81088e33001c113823e8a330c7c38c41438a32050a37fc22b07e605dc37f47678332))) (q (q (ReplayFast.packedGroup 6 0x104c2c4460d8dfe16e216fc2df0b7117c63cd85b88bdf1cd42dc45ed8cd216e22efc7610b7107f60fe85b88817102c2dc45db8d3a16e22ecc6a50b71175e35785b88bab19742dc41a3834616e20d0c1a10b710b4616885b888e711cc2dc446f88de16e21f9c3f30b71128625085b8894b12942dc4439887216e221dc43b0b7110de21b85b88b9b104c3064475882611d20d2c4130349108e21185b8883b10742dc441b883616e220fc41f0b71106620c85b88b33104c2ec43ed87da16e216bc41305ad0b5620982d48b1b085415840fd81fa098a2c2c19107de21ca2bbc4bf055e086c144457582a600ac1b180d68adf0da4443411b82060aac08d864e84330ad41578219051115b606e88ac8acb0b24081456380461fb2095c31706ba0cda062c4ad0c6102be057812b0189123624688268ac3059c301419d8f9606722afc03d0ca515763ae82c70aa31a9c178452b812e0422288c3350eee1f5c18c879c82f3089c0bc86148a130e9c15b87e089cf00ac21d81b489c710f4448435386f61b92010c18d004102d618f80b506a512fe15a82ad02ba0a22064c0c900d61e22240c4b90f01119631d843d0d461f6a221c43107f50f8e13786d287c309f427143d5895612221dbc4bf0cf10dd62528317093e089c320430588fe12142358056859f1fa4326879e84930a24399420b8942202a100c2eb05de11820eac0910ddd059e09e83870e161dd40f4861307aa045402c85110a560eda0a1c0a30a6608fa089c1130841019e0b285690286019c14d850106b20efc25186cf0252113426384cb094e0e041f183070bc609b414e848080cf019c2b487b10b69019e2dd814300ce05962f485b2823309dc100829e80cf019c08c826d04de1a0c25e856482331b4c150855102520e7408c4067817e0a6c1df84a3089a132c2638381094e0464033868309d207ec2f7406786b20efc18b864502320f8408b8066828700c42d8413b88a21c42097c7f1000d04661ac868080cf019c0b240ff80fe204207dc5af085a16e2060c2070f52176c23f4033820e01740814031821616f40198133006101b60b983fe806300c41504033806603ea024c119052900ce085803309ea20c42ab403388ca17a42dd8033007312ac3b64033806612f42c84033806216441128033088e01242af829f040e15d40ec81830071012601882a1098e121c12480c1065100ce019804900da03ee2da80310c1101b62ab84e700620a7c0ff82070b6615a40c188510d76225c0ee40498aae00c4150813d0b6a16cc018829f03fe128c1df84e910a2081c2b481830d76077422182f0806700c4150829f040e01b2018c031021604bc0248081026609bc01940498062042c02485df01f6133c2b0844704da09bc13b82790b3e089441182650e6606ec178845b0aee081c3b887b503a903ee018810b01f61634041810b009200c42ef84cf064e0e0426c40fb8062042c02485df099e09b4137859f0fb2089442180d9070203ec2b0878d01fe220a07dc133010203ea097c5ad0b1903e633084550cd100c62d68030809b1b1c26c40318bd200c201cc821048100c6137803104da01242eb858b0b061a142c2813d0af20a940ff82070ac61cdc19480810aa621bc003803d030a20ac359845b05e20f0c42740318092175c13680310b3a165c3428599053602fc3d887750aca07fc0c1832900fa02041218555045218943df803d009a013c0b38374806300e411280310b9a04f414d82a50ada060c02ac77d048500c601c82250092175c13680f90fb2099402a8133027604f414e875710de09dc09785090bda06ec11282430aba03fc2b786e90061015607c8055010200ce13b8279054a081c105803280ab09b405f87d90c4608941528207065201f412181830bda01542a840f9807201242ea878b0f6215d201cc0490bae09b401c82250ba213d441c84d509ae099422085f08073012413685d70d0613d425183bf09e608941328267088607d401c807d0102157c06e80f90fa900e613680490bae1a0c27a83bf017e08941338623094613cc132844303ea11d40a184670092170c21a85d704da089413383230c8604cc14e855f08fe120c43780dd0faa111c18385ed00a20e841218039060a208404f869d059d190e13c82770092089413682a50d9e082c2ba87370306090c01988208be30e3c17845d7896212f42ce4517821a1dca024c04908c913261c084c88a0f11343dc404984de01242c840f98bde01441d0887480db042c0948133027a15a42ab822500da208c13281c30b6a0bc41d080410efa0422024c10b0092036e25e85bc809317a4024813d026604a4112826d021616d42ab85bd0b66208c133826501ba128c1df84f303ea110c17883a100a20ca401c85f080db12f425f84c10bae15dc2b082f103b20e84020881b020a01b43b7403180620752024c2a5040e031c3c5864d0efe1f9c2a840338092141c28885170066036c07c46358306090a17ec7ff00821c7207bc2fd114903d607b80f5064d17ae08585b08313190c32685eb012a06222f5c5550bd618d21d9c3b30cdd201e19a82b705e11f9624c83f30c8118a644086288f0b088c291462990b218a2396c4bf0e591d3e446833a8cf31304431424d849a0cda329c0a10211138e25684e30d1d190642a87e4849b2154403410f8162043c444824c8c77) (ReplayFast.packedGroup 6 0x12b4324435386a61682185c30b09090be6317861f0752028c1e5846105e21aec18c82f901c605e400343cb85f60c0c19e83df02110d4e07984fb02b61a541e58495096612d417883a909b61b8435f830307ce023c1a981048db30c5c1b745778db215da375c28704cd1a5e0d186f884af088c13e84ad04ae1d7c062454f892e135a1b4c3870a9d083618b80b90f5a083219cc3690dd6127431282bd014a0ce20a7c14f0d2e0ab2106c4a504191d4627d871c8e9f0c5c1ac833686eb0d941ba4735892a16d403d874e8d070e8c39a40998132024c336467388de13ca204c6830199047e08f8408848b028c0bc82450ce615c21f8c3f10456127a39cc6230e751ace03986b280b311fc02c847c8c2310f401586110e7206d22eac07b09ad0a8e03d82a2841b0c5c1ad85d480b30164106469589f61a523a6c381105d1cce1ac87ae8c830e6c1b286410e660cf2374c43b0dd11d2e1f886528bab0b442ea861902460f2234fc3930d3d0ba6174835b05ad03661ac80d88e6b13d426b42598be615e2129c253090e096238fc0230e3d1a9625684de8c2300ac1b580d48757009c308415f887a1a920a6c15f029a0142026c2f107560132267c3230bd6133a399c31b057a001a397c1990d8b02b4362472386ce0e6c30b471586d61c52382c4fd055d1bfe1c283248db3084c436441d87da10e4351841d000d1aee052855c801b040c00681048ce30684003466b831a1aea333c22d0d0a039c028465f8892195621883f88ca710f432a41eb83d6069231ec39b09a505660ac8050873f0e7c26943cb896e0f2a31dc44b07f109ce13987908b1307940ee805d0cd515ae0a7816300a1155606680d706c202f2249c4f50795086610c82ad02c60a22235c4a904d10f2e1e584d680671304072803288670e3c1cf82f088130dec1e4437586320e342f342f9906e1c1408342c58eba228c178425585761bfc2a84181894a0c5c33340d98ca60dd203dc18101b212dc2c7807b02e2062c2ff857a8303060403d837904aa062c2b54255830201ec1bc84b702e217fc085859481b319c41628181096e129c17c857904aa036421c4255904a0954249840705720dc62bf834f886a203a17cc35500f50b160c5807a84ab13ec391407b896a124c3ad8409087210cc03d8181096e15e425380d984fa162203dc4b509660bc41bc84b700f608dc11083290b2901ee10f807d0926115420782c505f20ae436c846b06f2060425884b5096e16e416a807b1006041c084814709f61adc0ab82a902a60f241b8834f005a06bc0cc863a80f701f42538495092e124c2aa868f04fa1d14056825704aa066406c81bb02de01ec00345558b2a02142aa463b8e8a092c31e853e88d718ec0c084b5096612dc25382f108aa11ac2dc463b86f2060425a84b3096e042c178859508aa1d942dc446b8c76163a1bcc4b3096a218c24983790eb6101a053c0f3014d0de625984b510c6124c1bc8439031612cc2fc84b3096a218c0c084b7092a0cec39787530af10de63ad840e86ef0ddc1bc437d86fa03c2101c46b0406120a1afc31102c60fa21a6c35f06990dce0c5865e866b0dcc1bb83348d1710dc1f6868a8ccf0b443334723873e136a374c3f303421ba238ec5b50d2b0e6c26b40cb8536032a295c1530a5501b6225806c816b0d8c05a44f182ba13c22dac3650d29156e1ca887687970e6c2ad436d87960db21b8c3cb06e10ebe1e583ae875b0f2c1d6436f87960dba27fc3cb09fd14061e5850086270f2c18943c987960f221f4c3e90b690f9e1f385b487cb0f942da43eb87d616d20afc15f0b69058e0b185b4829305242da414d829a16d20a7c14f0b690ee61dc85b487230e442da438f871e16d21c6c38d0b6905860b085b487b70f6c2da435986b216d21efc3df0b690d861b085b486bf0d7c2da436b86d616d2188c3110b690f661ec85b487af0f5c2da43c1878216d21dec3bd0b690eee1dd85b4877f0efc2da4399873216d21d0c3a10b690e7e1cf85b4873b0e742da415582aa16d20acc1590b690e8e1d185b487bb0f742da436786ce16d21cdc39b0b6913d627a85b489f313e42da415b82b616d227dc4fb0b690d961b285b48e23013c02585388dff113c34545df88aa177a34ac495096612d434a46e9894a0b4420f4677830e16e22b7c3690add197630f889f0e990b0e0ec82c30499192613e865c8acb0aec1b48648831f02940c740b9894a0b4405c40e181c21592019c0330cee040a372c79f04811b1e233842289cf068427346bb887a1ad231dc27d04d115be15d863b0ade05ec0c682d7000e0c5c04583388d671c8c02246af87e2001a352c2bb0f060cbc19d42a387da127a05ac2d1016909de102827705451a761ad85d48d2b17e44034689889e1a6a232c36908c904b6139812d05411a1614482668d0702b4210468181621a3a278c21b09e1047600281c103b2047222fc1d108bd19e632782aa8cdf0c5c252849e849314cc40f82488cd3007c29a441d83421072333c35b0699194603f874a8827104c3a845b98ca216e21bac3750b71082e10585b889cf139c2dc466188261d6207dc41301f503e607c85b88c5318a42dc465d8ece16e2329c7e50b71043e08785b88c8b20042dc46438cce16e217bc2f70b71189e31385b88c5718ac2dc46318d2a16e230ac7dd0b71184e34485b88b13)) (q (ReplayFast.packedGroup 6 0x124424081530a010b2622f820f807a07ee0c2820e82ff198c0e38497093603f4222815502a608940fd82c9088e17ac2d5817f0b490b26227830d0bd609162d486fd0af507ee177814502aa13741e48153093a12443d582d50e7e07ec27f873083f713743fe85a7097e091207ec663038e05540a981fb08e203f42de84ff1142087444a40e1811e0382051c0a30aad00ce164803289c30c5c1ad8814858705542ab4121804e0b143f1407380e609ac13181210f0d025e04b855683db1b0c2ab4017873a0764161824d1082028401e8453067a013400b81ec88b30c3417842a788b20a9a15fc2bf0c55119615d846501160c6c3ca41b7894a06da26fc2ab04da0a240138408899b0e742ab424980f60ea4124411f823e155a0adc15b0aad03ae2a685d10f0a1672073c22710bd00ee116826504ce06fc07580e700a20df410b803b03c90fd618b869c830f08540c341b78dd202d400340a5814a064c24d83f4812308a404883f482d305a40db44bf8ba212a42e9419183220be420742fd870a1c820f9c215056907b60f981ed03b500ce01982fc894f19942b44187830e15a20e8c71f0ad105260e88148800b0744002400183a2000208fc11f0ad1122e41f8568890b22742b44219843215a20c9c1930ad10bf617e856888db16242b4418f831e15a208ec11d0ad1118e32e8568842f085c2b440e181c215a2230c6770ad1102e205856888b718342b44459902615a222bc58d0ad1114e2af856888a311b42b4406783a2019a221c6350ad1083e107856885930b242b4413b827615a221bc88b0ad110b632185688837227c2b44401908e15a21fdc5c70ad107660ec856887eb1b6c2b443f3907a15a21f4c7370ad10ed60e8853087671bdc2b4437d8e5215a21b7c7410ad10846108856886030c042b4435783a219fa1a9c6fb0ad105f60be8568867f18e42b44037806e15a20ebc1d70ad1011e0e880468387070c2b4430f83a2118a186c4530ad10c2e2288568807b00f42b441c1838215a210ac2150ad107360e881cc83bf077c2b441e183c215a2020c0410ad100ee01d8568860711642b442fb88b615a20eec1dd0ad107960f2856885f3115c2b44185830a15a20bbc1770ad1060e0c1856885eb0d841f242eb814200fc33e40cb819615a20f8c3e907ca0bd418a41c58f1615a20cfc1f10ad105be1fa819f038a05ba16fc09b0c65013e027814b01a10b761ae82dc837f06fc2b442dd862e185c42a8006859b15dc25f4113822a044a0edc1db0ad10b0e1618568858b035403580d685870e7416142b789321eac2b24273861e140c29342718e8a13840cc86c6827f04fc1398271040a143a154c20906150a9e21984d6832306442b44195832a10dc35a426986ca179a12dc5850ad109263b48568848b09ec134420d873613620c3c43d030e1f22100c06f045d07f61f9800683e301ec31b41a5830e15a20b4c1690349079e226847e82230ed408841cb8e1e1eca0dec1e7037906e625e868709e506ce18383e682f300c429e416d9012154a0acc29104c9052633f81cb03e2106a0a1c3590c31047e03d83a30ed101360a48158800b00042d785b107520134002862f0baa1e8426d40058b6215a400287510b6a187c08f85a90286028c0bc8640828710c422383fb0af5047e2da83a906ea0b12002c0050b4103c6104830c81c705ec3a540058b62001402683a901c60aec42982490e26065a071c5690b62001443080e301e2065c30785ce81e30ea41ad86c110d6083403e85990c7617ec2c340e390c215a419f87fd032e183c2ee40058b620ea400240c38ffa1522026c5b1075215a441d82b7009a169c06180e30ffa03c40a1876a81c715a417685b505f2187c45180e30af503c627f84b10c3e228c071c447088616a2061c83b0b4e096c3fe871c809b20ec3a88861056e15a4061804d023e01f4051816d01c612dc45180f082db182c2c1876b08d21a92071c5790b3e165c23484df01c6129c451411f90c20ea419d8533092a228c37380f1832e1bf42ee87fd0b9d01362b480c30ea2218415b850910760bb417583a90bbe047c19e833b0a66126424784950636013430f8147054e0c0c08380f10d2209940b682de823f01f4051811f032f160c3fe876a823f218430580e3096e187c22384430a9617741d985ce81c71e8c2cd40c390761d441d4862f0e62096c2ea84db092a111c35f807d014600b430584430b35017e3fe85c4800300042d8404585ba030c1a2402d8ffa160a000c001075215f4002c245028500062d0886106a60ea416c82310e261214022861f092a122c25b807b096a1d0c19d888d0212041c29581470f8e055c154811f0d6e0dbc1be83570002001416a802d032e016e0d181ae808b0b641d4820103fa157441b804510d61acc295404587520b6410081fd0aba20dc3ae824910c6038c0038405080206e4084804500be016c0d9842d034106e61d482d9090a0804124855d080a10040ab82a9005a06e2124c3a90eba1542100c3a905f60c0c35f833d0a561b620fec2d904020ea423081fd06760cf418b831b06de14ac0a98249008a012c02d85348493054c08182010492002435b80cc83fb10fc22082d9090a133443083a9111a0b3408481070a5600040a387c7054e0aa408f80f11052124424e87970c460dbc1ab82d503f912161d4867a8797) (ReplayFast.packedGroup 6 0x2fc25b800f801e0e4c2a1804b088e195400783930a86012c17c85b68097187c421804b0aad003e00784630aae150c025c07f08b9003e231815905e20c34421820d0aae04e40e1830d054a0a840ff826d001e098c1be804b01dd05661d28484827f16c40188542826312cc186861f0b6200141d1810b09b602ce27a85bc806708b4019404389f612d426b40058b6205642be816709ba019c00283290466122436788570bca04c425740058afa05cc02185b102ce133c37a85570062150c1948325068201f41c08793000a164409f826f0a2a02cc21040678bfa15f2002c00500cd05ce0ac85ba808705642dd85b10afa059c26780430dea155c018817f0a860ca41928591000a01f41c0806780ce0d4c0b9417f8f321b3a021c5b1064a0f34368400f83c20c040ee800f008505ce02886870ad9059e08585bc82b316c4097c383064903862a3868d0b01019e0df8158808b0bec40140178cbe1dc400b8557026601fc36982a50d9e08ec28b81e902ea146c28640178986005c3f780670b79005e01885b1025e0e740aa8591002e0d941ac80e10b5e16cc094843505b60114152823708f61f42070c0e103b2114c003412f806216c432f85b70c12059c13685570f6206940aa859103b205cc09d83fb025e205c1784173887a03ec21c415584420f520a0c39d03b2005c25e886f000e114c02683df07b606fc32c84ec82370d142d94117877e16f2000c07f010600042ab4113842a076a081c31906ce0e3419b41018212155a07ec1030aad0346414866681930ba417240c18616064a05dc3970aad02661ca855681030cfc10a86b903b501ce3ad863c80db123c24c84ad04e1015e1dc873906fd014e1cc86a8807f0ee417a40358bf61602017c08100fe160200cc3bd0c39003608b80c90e9e02ea004c14d06c20342002c22b10b2125c24d8093003203f401a8009013221ec00282f1064600fc0298155038e16f40368023001a015c15580cd0cd607fc32780ad00e6212c0dd802f108a173c0b981d280db002402980c10032024c01f815501fa00d400282250646065c02bc0930aea0032029c03f044a03f401a800900320264049887b05e2061405f857b00a620141a34053844a15ec02b83810456125c248849b01e613fc0bf867309e610ac122835708e2098c33580dd0b46014403683090dae014c08982030281015e24b84911142136408184ff087e0974279403f806a00241d188a109f6168200fc2130555003601182ab019a035c32780b706d9002601a818501fa0064049822b093a0024105800d02aa1c140498019001206142ad80fd006a1274115820b001a0bac1788155045a125c24884f306ae11c438886690a710036112857b0b56085c2de860f0e161d342d44009806a061400c80930012007c006815503c5003601a809300320614004801f0922003424b81e3045603f42798357041d00360498019030a002400f80c1006a00340f1401f893a2074084803f05e1003604980230e0a033406b83dd02350026049801901fa061401a80570b7a00343f581b90182007c0498019092e126c0048444801b06e4060809300320934004c261001a04041ee800901ad093601a85ab012600640aa820f8e2219e20dcc0c10126006407e8185006a015c27e40c18126006401a85a102aa0aba00fc22b01fa0d5c0498019006a08b42d08711003e0554060401f85de0bb4049801f103e0eb42aa40c18a7207bc15540578456125c248817f09da13cc1ab84710b420bbc17684f90a720eb440f4035841e00d41c883a105e203f40c280190126125c24880f3017e0bfc2de817f0ce613cc233820708560a942f18483021a215c02b403581fa093424e822b041e082c0c280190126124424d881d021200fc0078011006a0bc4060840f087e06e417f85bc8183127440e8109007e0bc401a8497092217ac2de817f0ce606e423385990181093624e822b041e082c24b8683058d083e00c8093041e09341d4853300220422126c24d058f17ac2de424d8032083c04c809310f60bc40c28497092205fc33984f308ce10ac20a420f8536061400c8093092e124412685eb041e16f2126c29b030a006404982170b7a1ff413d85b306ba1c2210bc4970922083e0bf850109d9061600c8093045a06120aac1550511071e0bf84f7038d0616011818484170e741b3824c80db08942bd830900da0f3c2d483810eb9071e24b872509a9061606b80cd06921f0a0bfc68702ab09743fc40fd807a024c00c810104c2212c069c217030a076a00cc663041e00640a982250afa1b2c1a3401982a603f401180d302a2198c0aa849b031a00642808497092211e42de868709d61e3c0f781ae8033024c011818d003216ac0c6844d061e103c16387b90b49006601f801881fb034c331815502a604a4112849d092e126c07e841711421364223817f09fe071c451866b05e2168c42d881c838f15ec2d4824502e60ffc23981a30416168a0bfc0d30d9603f624b840108360bc2069c0d302fe198c0e38497093603f422284910346189c16440d38cc6071c24b849b01fa1114186844f02fe05440a98093044a124401181a30c62108c43580d30b7a17ac2bd83478c1e16a2069c1b9068e0d2c069417f8cc6071c24b849b01fa11140a98129044a05fc227830d0d9e09120bfc66302a205fc2de868702aa)))) (q (q (ReplayFast.packedGroup 6 0x6b411e8159038609dc0c180c102c614fa060c2ef031e075406041c38986070c2be423d8b6200140188385030614fc39086ee835b130c0e1823d035909de43282e4847b15f40c185128387181409c8277043e1f3c3c9850d0a1612220d6c4a70009058e049823c828b16840a2800f0062024c18085b0828b012c2db814508621b5411884d9088e0fe42db41458b42072c00282450a85037e0a280df01f905460d681510385053e0f0816303721b540f082af029e07a41ec84d682030a4c3b18100861b10c42db426782c606e20ffc21504cd079e0f082b303fe079a10cc2150431079e32781e303d2119c0f342b18c8e16c20a7c14f055d099e0ad82b083db050408e81d903d908460f08161042100361ac8117053200341f2413d8542099c09e43018afa028c22141cb8b6e09e40e5428d8b0617842cb4279889619520e5c28d0095071e13c81ca8097012c2db41c38386071c02842ff87620d0217dc65f0b6d077e35c81de812b0b0c04a871485eb08ec26b41d781b6075a0d6c1c3038e06b408042a782b607840c282ae84230ad415781bb0421023e04780a1000d03060608006851b1b5405982a681bb054c07e80dd0c9e137a0ebc22b051904160728293020a0a240eb8262839f0b44252843b083e10640d1843f0409034e00082368007000c0e780d285d70e3c0b0803e85d310ac23481e6858f1a1406e805082c7058c3d242bd843606e2133c26d04f604a20e1c0db0386099a0e3c0db038e0b1a133c0dd04cd06b601b8050835307840b0802703720acc3278213035a06a40f181e90cc211d432b82b7823a07ea152c49b0eaa1892138c36103c61c02113c32d0b9104a606d82a481270b6c04980310b620894094823107c61642094c09305b60e0411281290a4a04f6137859c8253024c15080310b6204f41384093825200c42d880bf05b6089c11480070f3e127442a882f044a0ba415b829b0a020d642db884901250ade09480310b620b6c1138229000e1e7c29982bd105e0adc059886705d6203c2e042eb892e0b9640684d882530b6c11380310b621e7c1148007105e14cc15e888d044a153c09482e50da21672172c2e505d30b6c1128590825304a4099810085cb0b6c01885b1044e08a4003879f105e21242db42db801e15f2075c5a7001e160a049c0eb0b3a09bc2d5403d807a024c08042c7837e099215fc15f0ca60fbc3fb41eb80061f040f58562851f0c7c335800684eb0afc0db41fd8b5a17220e6c69710d906062dd82b70afa16dc0c085eb0536183c10b82c7039a08c426b84db0f4e12cc17d82f08303003c2a185eb07360d9c2db860f0302073425b81fc83030d9c1cd8181092a0a3a0fec4510e261eb20e6c2750b21060604b87ad08a101de18b87ab039a060403b84a50cda07f41bb42c98462083426d87430e6a0f7c08042c7896e056443c87a708b10a96152848a856f0b3c2f542ab814608fa152c3e90f3d09c609984cc8287045c08a8142837306ec0dc805084d704c408e82f081730d6c05c41cd87ea09c40c040a985de03941da868504d6055c0e680a901f90a760a982b485330c5c1ac8115022e044c39d4293806e0412148c3b1015a184a147c367012e133419b412b812e04aa146c1c10182039413540b9862e0fd40c080b90246082e3d6820a851708c426b42718246082a130c46703d10096012809301ad01a60148311006e01a212ec31100d1027e04f808d000d093605d82f084930b442f485a6848b02543f440f381e60eba055c0f30155011e079804681db03cc0764105820a155a083c1070aad08ee1d1855684670e442ab4145828a155a0a3c1470aad00de01b8556807b00f42ab40938126155a050c0a10aad027e04f855682af055c2ab415182a2155a0a9c1530aad08c61d48556810f021c2ab408f811e155a046c08d0aad025604a855684430e9c2ab40e581ca155a06fc0df0aad037606e8556842f137427f420f89ba0a62105c4dd0791081626e8476840713a42de41fb89da16f20f6c4eb0b7907a627785bc83c70f042de41e189f216f20ecc46f0b79074e1e385bc838f0a442de41c3852616f20ddc28f0b7906e614685bc832f0f0c2de419588e616f20c2c28b0b7905fe27285bc82cf13dc2de4141894216f2098c4bb0b79047625c85bc822b128c2de411386b61882039c07b00e50426260860081df060c08940c18456047205ec3ed03290196032846c816b0fbc0604043871e010a03bc4a5016901360c684e2808b02f43c3807680670adc2324017809a155a007c045002e00cc2f1800f0b7501160228031006603bc099829d021216c41bc84930d4216f2084c0170b7503be13780ef04f616f2077c0330d9e003c00b859d04da011401885b1028207b2007c0310b6202fc1bc800e808b17ec304826d0eea081409e87b10ee2005c01980310b620a6c03e807f0aae05fc1248501034a01141c0815f0b860f4c08a850d0a520e2a022c3d10dae0ec42e1848d0ca501061dd85bc806714dc2db803301de012a019c6c30aae00c42d880bf046216dc0bf839d00660884025800f026212d417882fb0082011435e810907be2212025c65f0b7500ce3618557006216c42db865f02fe0e74025859d03b220240198167000d012e025859082ff226c2de4167807a114c0fd804c81df00c42d880bf0962003a025c0310b62) (q (ReplayFast.packedGroup 6 0xe0c009814101ce17ec007807f0002035c2d140e7865a0cfc11e830b01c605c44208235043a0a8a009c141002601ec196833f047a060419782f703e60a5c18c877b01cd004e0a0837106160604185836301aa098c18c86a70546004c0b5866d040103ae0b3819e80cf0be40c980670321034e03d869480eb024c37180a30485015e1c180b500ae150c05a833f00e902d61b18357068207cc1784057873601ec399805700ef09dc14b407585a601d403b810f04f602d410f80d2816b01ec34a857a80ef01ec34a80ea80eb01ec2bf800f0d2a168a02bc31906b2015a033c2f900f6024426c8007066605f2031c067016a01dc03a84c300c502d603b80a18282069419680390b220cfc22d83a1047a04240034077873a019e0b8818100cd01d62a1832d007217a42c885b3094a0c5c03a80db00ee127c1b9857d045a1a3400380a107220e04110809905e21c3405a40758bd216cc18b84a500721644261832d112a087410f82e5093e15f426082e70de2028c19d822105e1018e1858141065a0cfc11e806303ba06840e18841000e0e8c169829904d601d424f43a3867e05041968419061f0cfc196832f03ba10fc0e1830e8743077409d829681830c6407280c10e790e763498447065d0e5e260837283d70cb408483cb0b25039e0738006809707ac02541a98352012a1cac6af00950a96152804a851f0a3c02542bf857e012a13ac2750095047e08f804a80a7014c025407380e6012a05ac0b500950e46417804a814b029402540918122012a1c5c607009500ce019804a8713138402540e781ce012a0c8c191009506960d2804a870b1a240254187830e012a17cc2f900950e0e216804a833f067c025437d8816012a1bdc4610095064e0c9804a86f30fec0254377886e012a12dc25b009509a6134804a817b02f4025437587e6012a1b9c3f10095038e071804a86db184402542a38546012a1b1c68b00950d86402804a80f701ec025435786ea012a1a9c65300950d2e20e804a82bf057c025425584aa012a1a4c66b00950d1e2b1804a868715bc02543418bbe012a19fc43900950cde313804a865f16e4025432d87da012a191c5ed00950c462ed804a81f303e4025430d8be2012a185c5d900950c0e426804a8603175c02542f785ee012a17dc51100950136026804a85cf0edc02540218042012a09dc13b00950b96396804a85830d0c02542bd8ae6012a15dc8ab00950ae6173804a856b1d1c02542af865e012a14ec69900950a5e431804a8527214c02542918c2a012a145c69b009509fe40c804a8017002c02542798f6e012a13bc75d0095098e3ad804a84bf097c025424f8e06012a126c6dd009508f6351804a84631b2402541f58616012a0f9c44f00950776206804a831b100c025417b82f6012a0bac18d0095016e02d817483ab0c0c02541c588aa012a0e1c2c100950706202804a836f101c025418b8822012a0c1c3ef009506060c5804a828b0ae402540d58576012a04ec43d0095026e025809d07da10e435183730e3101de02583ed044a036c3374065854e15e202dc3f70097012c2db842700ee026c2a185a1038a16c402580650ffa016c2d9409b809601943fe85b3038a16c42db80d5084a060c2be8651015a0c3421383f5101e16ba03bc04b036e060202dc04b028a0c5c1ae807707c2016c2c8809b0116116c0034177838205dc0ee407780ca012c03b80c50b2103560e281d50b6201940a2804b01aa130c1188181042e159a06ac1c303aa03540f941c383aa070c0f9c04b030216aa0eac1c50b62012c2db81d504620c341fc8447108610920eac1d50b7505560aa859083ab012c25485b703e610a41fc804b0952111c21281f3028a08542db81c50b620ff40b8848903ba087c0e081d483e7012c0e285b1028a1224212821f08b607562be848b02db028c0b641c583aa02fc0258323028a109444c81c50af907560ea86ff00c9075619481d5009601f42be88330849075602583230bd616840258145052e05c4212854302a608f20e1c4490b6d060e0a281c480cb012c0c185eb0b420bec032815b028a07542dd41378fbe08da032c1830b62019409b854280cb01940a284a680cb07d403281c3028a07ca11ec21506de09b414483ab0ce907d60e18145071207ce393816103aa162a0e1c04b030606b62f585a08307070c2db81ad0305070e2db81ad0385075627d81f28387012c2dd84fb0736228421241b7895206da0dfc051037e098a0dbc6ab0b6d06b63e2804a833b1d1413f819c8307012c0c085a0826318ac1b181b7002a06b207ec1f504090316168827d018a1a3c036829081df1b0c2a640d58d26012a060c09906f603f2040c1150262065c0fd40658c9616da025c5b70cbe012a030c2b304da06e401381af0182035202ec183042a0ecc15a81850372019402e806101de1104040404b8b76012c2db830d0385058e0b38162839b085414e41c382ce1b540e141cb9072093426b41c38c360fe206bc1670daa0a2a02dc35d0fea21c402780d70c9e016c43641ad805610ec06b87cd0c9e07320c7c0a30c59058e0b1821b0c9e06e40a382ae82c70ab415a81570371027e326809f0ef1030605680c082bb0574090415982a6059c15782bd0539051613c85b6809716dc025830d0c7503060cc824e809716840e5814500961b542db84310c0a) (ReplayFast.packedGroup 6 0x2fc10f85af086a08d400bc05b003a141428e400d800600042d8804f001305e42bd4003801e008c0098017028201140f08003039a003410f823700fa0024169830d0332091c125826d015a069c1564003801e008c022800100062264006c58b0d620192001c00f054e078400980170002115c00681bb037207540fa803700060bc411981008047008c02ac0010359008e022833f0002003c196815b00aa01cc03a80790b3a09f430585fd00fa05c41e58409004609fa03cc7ef067e00041968215034a074415a40758b1615e4358815b00ea08540d2836f06ea0c040fb820f0466037c043807880e7015419f804f065a14f42bc85e9079612942c14055801e0114000805500e615f43f785c9043e1af438d80dc803f0a1c00f4073801e011402a800101021fbc0394081801e011402a87ef0b15015602a800c808b003c022857d002602041b5802b04ea005c10f823700fa033c056811a81070d240034081800222642be407182820cb408b82d1051e0d32027c21f009e01a636f854280af078410a81ff00d206e2022c001035a003c0ad807100ae01142be407182b60dac01582c5004a001c0bd84e6808b0cfc02285bb0fde032a022c001065a16542a3827d0fa601142e2406f818a160a02bc00f00ae1fbc2dd405786f601561ba823300ad011625282d10bdd00c636280cc801f003c00086ff0b61003e04b806f008a003c0a08001030202040f981c5070601ec2d8834f00e200c42f281890a7e089402a4071865a022417885a30a821dec05e8249000e0684186406f808a000400285a0808b005400780970afa087c000804502c61bd404d40458002058c09b8163002621b40a08001065a0d2413a802b008a0334055806f00e20a8a022c16700f601140dd812303f501fe0a2818a80bf04bc2dd401382820654009404f800216c2007c00f00be00042d880810ffa042c2d3804f069e168a02fc001001e025c002857b0ffa169c25280010b620cb419f86f50796163c02f817b02ea001c18f822d0545017e03d832f042e07cc0e5400f801e005619f8011849a19343f482290016001a007c0970116003c02f81f3038a004443f86f5069e0cb419f84a5079609d4178859303d602ec03f864f00f10046016813106e1003e04b808b05f207cc0e2800100be01ec3fe80a1005a030c17886f5010602ec11c860b02e2165c072800f05ee19b400a8011020d0286045804f000222641b8408b812e0cfc188832d049e001c1978171011617f4016408b865a129418f83cb054608b43dd405f8002160402f808b009e026e1a785be812f00040b9408183020cba03ac001067e069410a837d00ea06c407b82ed03bd003600081a5042a00341be407f89820c74092814b016e0f14074812680f30cfc1a38671052101d60c38001067e08541be8347059501ce2e485ad0a99015e072810502ae051c14481be809f0cb40e7400f81520394375400d81ee0792000c04f001a003c00082d302820cb419f841903b2015c14b8323038a0bc202bc04f02820034196833f047a000400782d3061a068442082a3083201ec1c9800700f214b40bf84d680030004006832d009e050402b835d062e0a7403d866f014219b403983a505e207cc0ec8445065a0cfc188814880e701dc3d74057862e0d741c9819700fe04ac30b80570a59013e006804f016a01cc169800107360d9c15e8723065a0cfc03a8263065e0c442b881b680eb0cfc1778007069606840bd80b880e70004006872306ce0e6c03d832d094a0c5c337812b05ba08ac106826307720dfc02bc351016e03b2027c00d009e01ec19f821701f21e9c028c36105e1013e0068001009e059c028836702c2015c0394051809e01d400681670282028403d8001065a00cc19f823d02b20b4c07c841f008e106418981f909e207640dc805105e2074c0fd4075809e00041ae8317053a00340b380a100f600cc19f815901f20c4c02384f1037202040f682f0809f0034000804f07360d9c05a84fb02c201cc1f5803f0d3e0484179404f80ea003404b81f310fe0cfc000809b00f60cb4252866f009e08bc0bd80c0812f025c045c355065d013e000808b06ba12940274097867e000404d802d06ba129404b81f304c60e4c34f82dd0382030632281a1017308140f781b0812f1294000835d067e0cb41978311036e15c416f804f8a32013c1054075801a01ec34a8075014200041968033067e08f416682d3017207140f984d10626025c02384f105120bc4196833f047a0284006807b076a19b41a580fd04c9025e04b81530aa2030414b40b9865a0cfc11e807b00020c4426c81b707260cc4003829702ba08b4068407580020d7418b829d00e902861c1800c80eb0cb425286288027068c19b400d80ea00342dd801300c71134031401381b60504196833f047a004c187817b1082216424f4013865a10640008033047a191400982d280eb01d42dd407f863204241cb829d000d01d600680a080c717cc2c8405780820e341f2401390b219ba007c03300010036000809b10fa15f2000c0630b76150c0078001073602cc0068164801f150c03185bb00f60e0c007839b016a015c06c80d30b660b4c2d086e300ea09ec05182c9031a043a007c0630b761ff42d980b9069e16ba000c0010026003c1a78544801f0cb419f821f068208dc03e82548003))) (q (q (ReplayFast.packedGroup 6 0x2c016801100120054006826d000206a40b0801a801b00040d4816103c2000c16a86ad0566193c10981e304e207a40f884130cc20d9c0c182ed023a07ec16081ab04be1fec06680ad043e08dc00e800d010a0d142e2401d868a174200ac00b005a00240a7858a8013002c008802d0012007400a818500c50056000842b0029007600081a902c2078410a82b304da006e2fd807d081100260f0800904ce0004001857f085e00560b081e6801307840048215034a08642bc822302c20784030865b06ce1602008c54300221b0c2be40118016004400685ba802315f4008857d005a055400582a680231b0c2a1400b8002000c07d4009800208540d2815306de06e40138037035e17340ed4003801202240008009002205841b580150006002c00640118022002400d8003005a05640b382cd003a1bd4015809d0b2a17ec03e85ff02e21f240da864f0332052c018401d800600b40ac86ff0b01006e00083430013000c00484fb007e010c02840158ea2000a004c0110011004e17c8067012202941ca40098012000c01681630026151c393853c8027000c0168163001200bc19480348013000c004853d043e08dc03e83850bf20052004c009000600b40b180d510220e1403e86a70bee0052004c003005a058c09a80090d86160a004c31705260e2408a835b0e0d000e004808900050026001801b00020d0c001c011004a002400e801f0006084419c844d0562004a00fc02100110076004801b00020d0c004401b8002000c0b0836b0026002e04e802b0e2a012c027400980220024009800b0e56031c29e400b803a151a004c0090002006c16b80030026007c0058003073207841b2835701aa027415c82e300520f5c0dc81e905e210fc145401f8006004c25484c900170d94134830309320c6c005401b8006006c38b829280370d9418b805306ae078408b811506be0bc40dc82b680170d2405340038016000c00d83390b92004c04e82a505fa0e2a00dc00b0026162c00d86f50b91006e00083430005002e0018013070e1c340c340038026002c001809d03020a94120800900fa089a005c023000500260c080e3003e126c37240038012000c2a685d10b1603fc00940038026006c001803b001614f201dc387005e0c9a00dc09d0026002406a8387003614f410f8235099605c4223818a8037000406a81350d1a0da42c183070162006c0644009801216ea012c01301de162a004c00900470aec00986f30b21007e0c0835280171f7c2e540098026002c004857c80170e241ad829301aa004c1c3809d003e002c08a80a700d6044c19a80f30e1a006200fc6f10027004c00f80950046162c009801f06d6056c0158025058a087c003817b06d9008e009801f030e0084153806280431fbc0c3401f8022004c00f858b0a9a07f4266801501c6023a00fc013003e0084011844d098e121c0344023889a1a4c26384cb054e121c2558381046e165403e8014804300040ad842b0f7a015a00fc0010026007c16c842b089a0964153846b08d20ba423e828105060824139401f8002056c14d8057042a06942358469085609b4140827d050615e402c8447009a08c40bb803b000d004e00982450002004c01080230a0e162c0a9809d005600b4023859d003e05a410d8044808f182c2fe807d02e2033439781b4808b036c33382c7093608ac041402d91520002011c1870025008601985b08027017c0094011813a0042009c0130b6100660d2809d03aa01fa009c18f0025005607180d50031004e07180130b16023c1aa82be8027005429e821f002608dc03e85fd089a05c4265838102bd0056009809d002a113406a84c70996121c1c08237046a1bb403e8171055e0c0a00ac00101c6035414d816d071200b42c1844d08561ac40788015098a0e0400cc15f067605d44204015800210ac243852303360444142401381c602740d2837902760bc404c808f02bd003e114808d047d002637a800381c21722000c015001e000c0118021016600fc0a0807b065a004c0008055052a17d402481e304060764178838f00320f9c1f28321062a0d24170800702f60bda000c0b3008e004c19f8383000216c401f832d008a0b043938447016615ec004857f04c6053421a838f008206cc3a44045808a02cc0238251000216c43938383000216c40a0807b0af600241468207053e09b417f81fa808f08ec4504021801e000c0118020807f01ec0e2839e8043003407580b3028201ec000832d067e004c07c856b00aa06ec0dc864f008e00fc16081f305e20e3c0208021000e0c8442e82a2808f0d24023802904b90156059814100f607ec0f6804105e1011637480708047008c02a403f82f609e2011c00f0006003427d800100f60cb419f80f9008a0584166805b058207cc0b0800d09f600fc28f802304fa13ec03d826305d6019201fc07b000210cc1788595007e09f4032c2d300da095a02dc001065a0d241b5802b0e2a013e16280aa808b003c00183830a86013c000800d005e0cfc27d807b01f20cb416084470bf602bc022857f0af210d4154819c809f150c000800d005e17ec02285790d0201ba022c4fb10f22284011c38f04c500760178034801b13ec03d82f480070054000857d00061c9c2d84003808a000c00680bf003a16ec2d08207089a16bc21a86cf0232071c2f1401d8afa) (ReplayFast.packedGroup 4 0x2e006800a800b003c002401181ea0042000c19b0001007e085801080130224004401d864a004200dc32b0021006621580008027021400840078022003c0048003000a0b0c08581d7007a004c00340178b7605542be40158e4e0042009c087045a0542008c5b1001f0b3c00787130af9003e00885bb00120004006842b0afa17f40b88343001e0e0438680170b5d003e004821f001e040c1b38617057a0cf43cb8007052e05bc0a6852f03920552008c009001e0d9c1cd8723057a001c0bd82fb020601da007c00101f600cc004400d817e0022005c0010856081c22686cf053e04341824009800604fc2a1800f000604cc36780010016004c0068009002200b416a81430bd21742008c003001e00b400586d304da04a401c8590801f000c04982ab00150036001800d0d9a003c00580130a9a0034001802d0de6180c29f826d0251003e00680030d9a000c0058013001a158409c813c801b150c00187b10016028c00184430126150a005c54305b6000a004c01901aa0d5c12d82f08007168400180890011000e016800b029e16ec01680090006078400680110b210036358805c8007000c184800d0de6003a006c009001e0da43f9853a80070034379800900060aec2c9401185760022007c09f0011003600480030fd2193400785588013)) (q (ReplayFast.packedGroup 2 0x6414f826d00160034269400b8166111c131847f00820982000c0070006001400f80b300f60be408f84d307020004009801a8003000c00c8007000a047c00f80b306ee15e409687cf0c7e0004137850d054214840de801104a5001e2be801500060014003800b0b75001e2be8015002e001c006c3810039) (ReplayFast.packedGroup 0 0x12001c0018005003e02cc03d8001040e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479660 : (runProg 6 (evenMask 217) (s2479660,get4 s2479660 0) p2479660).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h27 h28 h30 h33 h44 h56 h58 h59 h60 h64 h84 h92 h94 h122
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u91 := (R u27 Z1341 27)
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u45 := (R u37 (R u33 Z1882 33) 37)
  have u53 := (R u37 (R u33 Z1883 33) 37)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u67 := (R u33 Z3913 33)
  have u39 := (R u33 Z4081 33)
  have u103 := (R u33 Z4082 33)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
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
  have good : Claims4 f s2479660 := ⟨⟨⟨⟨⟨(R u65 Z21 65),Z1184,Z2579,(R u65 Z21 65)⟩,⟨Z453,(R u27 Z1571 27),(R (R (R u56 Z2883 56) u64 64) u184 184),Z453⟩,⟨(R Z699 u94 94),(R u101 Z1940 101),(R (R Z3316 u120 120) u124 124),(R Z699 u94 94)⟩,⟨Z899,Z2329,Z4025,Z899⟩⟩,⟨⟨(R u84 Z179 84),(R u57 Z1242 57),Z2645,(R u84 Z179 84)⟩,⟨Z484,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u121 Z3036 121),Z484⟩,⟨(R u71 Z748 71),(R u121 Z2109 121),Z3519,(R u71 Z748 71)⟩,⟨(R u84 Z947 84),Z2370,(R u33 Z4065 33),(R u84 Z947 84)⟩⟩,⟨⟨Z293,(R (R Z1338 u92 92) u122 122),(R u101 Z2736 101),Z293⟩,⟨Z547,Z1755,(R u121 Z3150 121),Z547⟩,⟨Z779,(R (R (R (R (R Z2191 u35 35) u41 41) u44 44) u59 59) u171 171),Z3945,Z779⟩,⟨Z1054,Z2418,Z4108,Z1054⟩⟩,⟨⟨(R u71 Z365 71),Z1490,(R Z2802 u120 120),(R u71 Z365 71)⟩,⟨Z631,Z1855,(R (R (R Z3233 u59 59) u64 64) u191 191),Z631⟩,⟨Z803,Z2256,Z3979,Z803⟩,⟨(R Z1126 u94 94),Z2482,(R Z1126 u94 94),(R Z1126 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u56 Z1198 56),(R Z2589 u122 122),(R u65 Z62 65)⟩,⟨Z469,Z1582,(R (R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u59 59) u185 185),Z469⟩,⟨(R Z704 u94 94),(R u56 Z2028 56),Z3373,(R Z704 u94 94)⟩,⟨(R u84 Z904 84),Z2348,Z4029,(R u84 Z904 84)⟩⟩,⟨⟨(R u84 Z186 84),(R u121 Z1271 121),(R u60 Z2649 60),(R u84 Z186 84)⟩,⟨Z490,Z1652,(R u57 Z3106 57),Z490⟩,⟨Z758,(R (R (R (R (R Z2141 u34 34) u41 41) u44 44) u58 58) u170 170),Z3743,Z758⟩,⟨(R u84 Z1008 84),Z2374,Z4073,(R u84 Z1008 84)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u56 Z2764 56),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z573,(R Z1759 u97 97),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z573⟩,⟨Z788,Z2203,Z3952,Z788⟩,⟨Z1067,(R Z2432 u103 103),Z4138,Z1067⟩⟩,⟨⟨Z386,(R Z1497 u94 94),(R u56 Z2811 56),Z386⟩,⟨Z641,Z1870,Z3258,Z641⟩,⟨(R u65 Z840 65),Z2264,(R u33 Z4003 33),(R u65 Z840 65)⟩,⟨(R u7 Z1137 7),Z2486,(R u7 Z1137 7),(R u7 Z1137 7)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1210,(R Z2593 u122 122),(R u65 Z68 65)⟩,⟨Z476,Z1594,(R u121 Z2938 121),Z476⟩,⟨(R u7 Z722 7),Z2055,Z3386,(R u7 Z722 7)⟩,⟨Z908,Z2359,(R u33 Z4051 33),Z908⟩⟩,⟨⟨(R (R (R Z269 u2 2) u5 5) u38 38),Z1288,(R u60 (R u56 Z2658 56) 60),(R (R (R Z269 u2 2) u5 5) u38 38)⟩,⟨(R u27 Z503 27),(R Z1656 u94 94),(R u121 Z3132 121),(R u27 Z503 27)⟩,⟨Z768,Z2154,Z3854,Z768⟩,⟨(R (R u84 Z1018 84) u92 92),Z2382,(R u33 Z4085 33),(R (R u84 Z1018 84) u92 92)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1447,Z2786,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R Z595 u92 92),Z1799,Z3198,(R Z595 u92 92)⟩,⟨Z795,Z2219,Z3961,Z795⟩,⟨Z1076,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4145,Z1076⟩⟩,⟨⟨(R u65 Z422 65),Z1555,Z2847,(R u65 Z422 65)⟩,⟨(R Z651 u69 69),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3262,(R Z651 u69 69)⟩,⟨Z864,(R Z2275 u124 124),Z4011,Z864⟩,⟨(R u71 Z1167 71),(R u121 Z2523 121),(R u71 Z1167 71),(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨Z87,Z1222,Z2641,Z87⟩,⟨Z480,(R Z1605 u91 91),(R u121 Z2942 121),Z480⟩,⟨(R u71 Z739 71),(R u121 Z2096 121),Z3469,(R u71 Z739 71)⟩,⟨Z917,Z2366,Z4058,Z917⟩⟩,⟨⟨Z288,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u84 Z2677 84),Z288⟩,⟨(R (R Z540 u67 67) u91 91),Z1750,(R u121 Z3142 121),(R (R Z540 u67 67) u91 91)⟩,⟨Z774,(R Z2167 u122 122),Z3872,Z774⟩,⟨(R (R u84 Z1022 84) u92 92),Z2409,(R u33 Z4093 33),(R (R u84 Z1022 84) u92 92)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z1471 u30 30) u157 157),Z2798,(R u7 Z344 7)⟩,⟨Z599,Z1818,(R (R Z3209 u94 94) u122 122),Z599⟩,⟨Z799,Z2250,Z3968,Z799⟩,⟨Z1121,Z2465,Z4153,Z1121⟩⟩,⟨⟨(R u65 Z430 65),(R u27 Z1559 27),(R u56 Z2863 56),(R u65 Z430 65)⟩,⟨(R (R Z673 u30 30) u142 142),(R u101 Z1936 101),Z3300,(R (R Z673 u30 30) u142 142)⟩,⟨(R u84 Z892 84),(R u101 Z2316 101),Z4018,(R u84 Z892 84)⟩,⟨(R u71 Z1174 71),(R (R (R (R Z2562 u34 34) u49 49) u58 58) u178 178),(R u71 Z1174 71),(R u71 Z1174 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u56 Z1186 56),Z2580,(R u65 Z22 65)⟩,⟨Z456,(R u27 Z1572 27),(R (R (R u56 Z2884 56) u64 64) u184 184),Z456⟩,⟨(R Z701 u94 94),(R u101 Z1941 101),Z3328,(R Z701 u94 94)⟩,⟨(R u84 Z901 84),Z2341,Z4026,(R u84 Z901 84)⟩⟩,⟨⟨(R u84 Z181 84),(R u57 (R u27 Z1248 27) 57),Z2646,(R u84 Z181 84)⟩,⟨Z485,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u121 Z3037 121),Z485⟩,⟨(R u71 Z749 71),Z2117,Z3545,(R u71 Z749 71)⟩,⟨(R u84 Z950 84),Z2371,Z4067,(R u84 Z950 84)⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z1339 u94 94) u122 122),(R u101 Z2742 101),(R Z295 u69 69)⟩,⟨Z548,Z1756,Z3158,Z548⟩,⟨Z780,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),(R u33 Z3946 33),Z780⟩,⟨Z1058,Z2420,Z4112,Z1058⟩⟩,⟨⟨(R u71 Z366 71),(R Z1494 u94 94),(R Z2803 u120 120),(R u71 Z366 71)⟩,⟨Z632,Z1865,(R (R (R Z3234 u59 59) u64 64) u191 191),Z632⟩,⟨Z804,Z2258,Z3999,Z804⟩,⟨(R Z1127 u94 94),Z2483,(R Z1127 u94 94),(R Z1127 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u56 Z1202 56),Z2590,(R u65 Z63 65)⟩,⟨Z470,Z1583,(R u121 Z2935 121),Z470⟩,⟨(R u7 Z710 7),(R u56 Z2030 56),Z3382,(R u7 Z710 7)⟩,⟨(R u84 Z905 84),(R (R Z2354 u38 38) u45 45),Z4032,(R u84 Z905 84)⟩⟩,⟨⟨(R u84 Z187 84),(R u121 Z1279 121),(R u60 (R u56 Z2652 56) 60),(R u84 Z187 84)⟩,⟨Z491,(R (R Z1653 u92 92) u94 94),(R u57 Z3112 57),Z491⟩,⟨Z759,(R (R (R (R Z2142 u34 34) u41 41) u58 58) u170 170),Z3754,Z759⟩,⟨(R u84 Z1009 84),Z2375,Z4077,(R u84 Z1009 84)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u56 Z2766 56),(R u71 Z320 71)⟩,⟨Z587,(R Z1760 u97 97),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z587⟩,⟨Z790,Z2214,Z3954,Z790⟩,⟨(R Z1070 u69 69),Z2435,Z4139,(R Z1070 u69 69)⟩⟩,⟨⟨(R u65 Z415 65),(R Z1498 u94 94),(R u56 Z2813 56),(R u65 Z415 65)⟩,⟨Z644,(R u101 Z1891 101),Z3259,Z644⟩,⟨(R u65 Z845 65),Z2267,Z4005,(R u65 Z845 65)⟩,⟨(R u71 Z1161 71),Z2487,(R u71 Z1161 71),(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u84 Z1213 84),Z2594,(R u65 Z69 65)⟩,⟨Z477,Z1595,(R u121 Z2939 121),Z477⟩,⟨(R u7 Z723 7),(R (R Z2058 u103 103) u120 120),Z3390,(R u7 Z723 7)⟩,⟨Z909,Z2361,Z4053,Z909⟩⟩,⟨⟨(R (R (R Z270 u2 2) u5 5) u38 38),Z1296,(R u56 Z2659 56),(R (R (R Z270 u2 2) u5 5) u38 38)⟩,⟨(R (R Z515 u3 3) u9 9),(R Z1657 u92 92),(R u121 Z3136 121),(R (R Z515 u3 3) u9 9)⟩,⟨Z770,Z2161,Z3866,Z770⟩,⟨(R u84 Z1019 84),Z2388,(R u33 Z4087 33),(R u84 Z1019 84)⟩⟩,⟨⟨Z334,(R (R Z1468 u30 30) u157 157),Z2788,Z334⟩,⟨(R Z596 u92 92),(R (R (R Z1813 u67 67) u97 97) u103 103),(R Z3205 u122 122),(R Z596 u92 92)⟩,⟨Z796,Z2220,Z3962,Z796⟩,⟨(R Z1099 u150 150),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4146,(R Z1099 u150 150)⟩⟩,⟨⟨(R u65 Z424 65),Z1556,Z2850,(R u65 Z424 65)⟩,⟨Z652,(R u101 Z1932 101),Z3263,Z652⟩,⟨Z882,(R u101 Z2304 101),Z4012,Z882⟩,⟨(R u71 Z1169 71),(R u121 Z2529 121),(R u71 Z1169 71),(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨Z141,(R u84 Z1225 84),Z2642,Z141⟩,⟨Z481,Z1606,(R u121 Z2943 121),Z481⟩,⟨(R u71 Z742 71),(R u121 Z2100 121),Z3489,(R u71 Z742 71)⟩,⟨(R u27 Z935 27),Z2367,Z4059,(R u27 Z935 27)⟩⟩,⟨⟨Z289,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u84 Z2683 84),Z289⟩,⟨(R (R Z544 u67 67) u91 91),Z1752,(R u121 Z3143 121),(R (R Z544 u67 67) u91 91)⟩,⟨Z775,(R Z2168 u122 122),Z3941,Z775⟩,⟨Z1023,Z2411,(R u33 Z4099 33),Z1023⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z1472 u30 30) u157 157),Z2799,(R u71 Z361 71)⟩,⟨(R (R (R Z625 u5 5) u9 9) u45 45),(R (R (R (R Z1839 u34 34) u35 35) u44 44) u164 164),(R (R Z3210 u94 94) u122 122),(R (R (R Z625 u5 5) u9 9) u45 45)⟩,⟨Z800,Z2251,Z3971,Z800⟩,⟨(R Z1123 u94 94),Z2468,Z4156,(R Z1123 u94 94)⟩⟩,⟨⟨Z436,(R u27 Z1560 27),(R u56 Z2875 56),Z436⟩,⟨(R (R Z675 u30 30) u142 142),(R u101 Z1937 101),Z3306,(R (R Z675 u30 30) u142 142)⟩,⟨(R u84 Z894 84),(R u101 Z2317 101),Z4019,(R u84 Z894 84)⟩,⟨(R u71 Z1175 71),(R (R (R Z2563 u49 49) u58 58) u178 178),(R u71 Z1175 71),(R u71 Z1175 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u56 Z1191 56),Z2586,(R u65 Z31 65)⟩,⟨Z459,Z1577,(R (R (R u56 Z2885 56) u64 64) u184 184),Z459⟩,⟨(R Z702 u94 94),Z1957,Z3357,(R Z702 u94 94)⟩,⟨(R u84 Z902 84),Z2342,Z4027,(R u84 Z902 84)⟩⟩,⟨⟨Z182,(R u121 Z1268 121),Z2647,Z182⟩,⟨Z486,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u121 Z3039 121),Z486⟩,⟨(R u71 Z751 71),(R (R (R (R (R Z2138 u34 34) u41 41) u44 44) u58 58) u170 170),Z3610,(R u71 Z751 71)⟩,⟨(R (R Z969 u67 67) u91 91),Z2372,Z4070,(R (R Z969 u67 67) u91 91)⟩⟩,⟨⟨(R Z296 u69 69),(R (R (R Z1340 u92 92) u94 94) u122 122),Z2748,(R Z296 u69 69)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1757,(R (R (R Z3179 u58 58) u64 64) u190 190),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨Z785,(R (R (R (R (R Z2194 u35 35) u41 41) u44 44) u59 59) u171 171),Z3948,Z785⟩,⟨Z1062,Z2421,Z4132,Z1062⟩⟩,⟨⟨(R u71 Z368 71),(R Z1495 u94 94),(R Z2805 u120 120),(R u71 Z368 71)⟩,⟨Z635,Z1867,Z3245,Z635⟩,⟨Z805,Z2260,Z4001,Z805⟩,⟨(R Z1128 u94 94),Z2484,(R Z1128 u94 94),(R Z1128 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z1203 u20 20),(R Z2591 u122 122),(R u65 Z66 65)⟩,⟨Z472,Z1588,(R u121 Z2936 121),Z472⟩,⟨(R u7 Z713 7),(R u56 Z2031 56),Z3384,(R u7 Z713 7)⟩,⟨(R u84 Z906 84),Z2356,Z4033,(R u84 Z906 84)⟩⟩,⟨⟨(R Z189 u67 67),(R u121 Z1280 121),(R u56 Z2653 56),(R Z189 u67 67)⟩,⟨Z493,(R (R Z1654 u92 92) u94 94),(R u57 Z3118 57),Z493⟩,⟨Z761,(R (R (R (R Z2143 u34 34) u44 44) u58 58) u170 170),Z3756,Z761⟩,⟨(R u84 Z1015 84),Z2376,Z4078,(R u84 Z1015 84)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u56 Z2768 56),(R u71 Z321 71)⟩,⟨(R Z593 u92 92),(R Z1761 u97 97),Z3186,(R Z593 u92 92)⟩,⟨Z791,Z2217,Z3958,Z791⟩,⟨(R Z1072 u69 69),Z2439,Z4140,(R Z1072 u69 69)⟩⟩,⟨⟨(R u65 Z418 65),Z1553,(R u56 Z2815 56),(R u65 Z418 65)⟩,⟨(R Z646 u69 69),(R u101 Z1892 101),Z3260,(R Z646 u69 69)⟩,⟨(R u65 Z849 65),(R Z2270 u124 124),Z4009,(R u65 Z849 65)⟩,⟨(R u71 Z1163 71),(R u121 Z2516 121),(R u71 Z1163 71),(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u84 Z1219 84),(R (R (R (R Z2615 u35 35) u49 49) u59 59) u179 179),(R u65 Z70 65)⟩,⟨Z478,(R Z1600 u91 91),(R u121 Z2940 121),Z478⟩,⟨(R u7 Z725 7),(R (R Z2060 u103 103) u120 120),Z3425,(R u7 Z725 7)⟩,⟨Z910,Z2362,Z4056,Z910⟩⟩,⟨⟨Z284,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u60 (R u56 Z2664 56) 60),Z284⟩,⟨Z523,(R (R Z1658 u92 92) u94 94),(R u121 Z3137 121),Z523⟩,⟨Z771,(R Z2164 u122 122),Z3867,Z771⟩,⟨(R (R u84 Z1020 84) u92 92),Z2389,(R u33 Z4089 33),(R (R u84 Z1020 84) u92 92)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z1469 u30 30) u157 157),Z2796,(R u7 Z341 7)⟩,⟨(R Z597 u92 92),(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R Z3206 u94 94) u122 122),(R Z597 u92 92)⟩,⟨Z797,Z2221,Z3964,Z797⟩,⟨(R (R Z1100 u30 30) u150 150),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4151,(R (R Z1100 u30 30) u150 150)⟩⟩,⟨⟨(R u65 Z427 65),Z1557,(R (R Z2855 u103 103) u120 120),(R u65 Z427 65)⟩,⟨Z653,(R u101 Z1933 101),Z3293,Z653⟩,⟨(R (R (R Z887 u2 2) u17 17) u20 20),(R u101 Z2311 101),Z4015,(R (R (R Z887 u2 2) u17 17) u20 20)⟩,⟨(R u71 Z1171 71),(R u121 Z2532 121),(R u71 Z1171 71),(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u20 20),Z1235,Z2643,(R (R (R Z162 u2 2) u3 3) u20 20)⟩,⟨Z482,Z1614,(R u121 Z2944 121),Z482⟩,⟨(R u71 Z745 71),(R u121 Z2102 121),Z3495,(R u71 Z745 71)⟩,⟨(R (R (R Z940 u3 3) u17 17) u20 20),Z2368,Z4063,(R (R (R Z940 u3 3) u17 17) u20 20)⟩⟩,⟨⟨Z290,(R (R (R Z1336 u92 92) u94 94) u122 122),(R u84 Z2689 84),Z290⟩,⟨(R (R Z545 u67 67) u91 91),Z1753,(R u121 Z3144 121),(R (R Z545 u67 67) u91 91)⟩,⟨Z777,(R Z2169 u122 122),Z3942,Z777⟩,⟨(R (R (R Z1046 u5 5) u17 17) u53 53),Z2412,(R u33 Z4101 33),(R (R (R Z1046 u5 5) u17 17) u53 53)⟩⟩,⟨⟨(R u71 Z362 71),Z1485,(R Z2800 u120 120),(R u71 Z362 71)⟩,⟨Z628,(R (R (R (R Z1842 u34 34) u35 35) u44 44) u164 164),Z3211,Z628⟩,⟨Z801,Z2253,Z3973,Z801⟩,⟨(R Z1124 u94 94),Z2473,Z4157,(R Z1124 u94 94)⟩⟩,⟨⟨Z440,(R u27 Z1566 27),(R (R (R u56 Z2880 56) u64 64) u184 184),Z440⟩,⟨Z682,(R u101 Z1938 101),(R (R Z3311 u120 120) u124 124),Z682⟩,⟨Z895,(R u101 Z2322 101),(R u33 Z4020 33),Z895⟩,⟨Z1177,(R (R (R (R Z2565 u34 34) u49 49) u58 58) u178 178),Z1177,Z1177⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u56 Z1197 56),(R Z2588 u122 122),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z467,Z1581,(R u57 Z2925 57),Z467⟩,⟨(R Z703 u94 94),Z2011,Z3372,(R Z703 u94 94)⟩,⟨(R u84 Z903 84),Z2345,Z4028,(R u84 Z903 84)⟩⟩,⟨⟨(R u84 Z184 84),(R u121 Z1270 121),(R u56 Z2648 56),(R u84 Z184 84)⟩,⟨Z487,Z1642,Z3105,Z487⟩,⟨Z754,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z3696,Z754⟩,⟨(R u84 Z1002 84),Z2373,Z4071,(R u84 Z1002 84)⟩⟩,⟨⟨(R Z298 u69 69),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2753,(R Z298 u69 69)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1758,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨Z787,Z2201,Z3951,Z787⟩,⟨Z1064,Z2424,Z4133,Z1064⟩⟩,⟨⟨(R u71 Z369 71),(R Z1496 u94 94),Z2806,(R u71 Z369 71)⟩,⟨Z637,Z1868,Z3247,Z637⟩,⟨Z809,Z2262,Z4002,Z809⟩,⟨(R u7 Z1132 7),Z2485,(R u7 Z1132 7),(R u7 Z1132 7)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u84 Z1209 84),(R Z2592 u122 122),(R u65 Z67 65)⟩,⟨Z473,Z1589,(R u121 Z2937 121),Z473⟩,⟨(R u7 Z714 7),(R (R Z2033 u38 38) u39 39),Z3385,(R u7 Z714 7)⟩,⟨Z907,Z2358,Z4050,Z907⟩⟩,⟨⟨Z247,(R Z1282 u91 91),(R u60 Z2655 60),Z247⟩,⟨(R u27 Z499 27),(R (R Z1655 u92 92) u94 94),(R (R Z3129 u45 45) u53 53),(R u27 Z499 27)⟩,⟨Z764,Z2145,Z3823,Z764⟩,⟨(R (R u84 Z1017 84) u92 92),Z2379,(R u33 Z4079 33),(R (R u84 Z1017 84) u92 92)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R u27 Z1367 27) u59 59) u155 155),Z2784,(R u71 Z330 71)⟩,⟨Z594,(R Z1762 u97 97),Z3187,Z594⟩,⟨Z794,Z2218,Z3959,Z794⟩,⟨(R Z1075 u69 69),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4141,(R Z1075 u69 69)⟩⟩,⟨⟨(R u65 Z421 65),(R u27 Z1554 27),Z2843,(R u65 Z421 65)⟩,⟨(R Z647 u69 69),(R u101 Z1901 101),Z3261,(R Z647 u69 69)⟩,⟨Z859,(R Z2274 u124 124),Z4010,Z859⟩,⟨(R u71 Z1165 71),(R u121 Z2519 121),(R u71 Z1165 71),(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u84 Z1220 84),(R (R (R Z2616 u49 49) u59 59) u179 179),(R u65 Z71 65)⟩,⟨Z479,(R Z1604 u91 91),(R u121 Z2941 121),Z479⟩,⟨(R u71 Z736 71),(R u121 Z2093 121),Z3446,(R u71 Z736 71)⟩,⟨Z915,Z2365,Z4057,Z915⟩⟩,⟨⟨Z287,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2676,Z287⟩,⟨Z526,Z1749,(R u121 Z3138 121),Z526⟩,⟨Z772,(R Z2166 u122 122),Z3868,Z772⟩,⟨(R (R u84 Z1021 84) u92 92),(R (R Z2408 u39 39) u45 45),(R u33 Z4091 33),(R (R u84 Z1021 84) u92 92)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z1470 u30 30) u157 157),Z2797,(R u7 Z343 7)⟩,⟨(R Z598 u92 92),(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R Z3207 u94 94) u122 122),(R Z598 u92 92)⟩,⟨Z798,Z2222,(R u33 Z3966 33),Z798⟩,⟨Z1112,Z2463,Z4152,Z1112⟩⟩,⟨⟨(R u65 Z428 65),(R u27 Z1558 27),(R (R Z2856 u103 103) u120 120),(R u65 Z428 65)⟩,⟨Z656,(R u101 Z1934 101),Z3294,Z656⟩,⟨(R u84 Z891 84),(R u101 Z2313 101),Z4016,(R u84 Z891 84)⟩,⟨(R u71 Z1172 71),Z2541,(R u71 Z1172 71),(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨Z178,(R u57 (R u27 Z1239 27) 57),Z2644,Z178⟩,⟨Z483,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R u121 Z2945 121) u122 122),Z483⟩,⟨(R u71 Z746 71),(R u121 Z2106 121),Z3501,(R u71 Z746 71)⟩,⟨(R u84 Z944 84),Z2369,Z4064,(R u84 Z944 84)⟩⟩,⟨⟨Z291,(R (R (R Z1337 u92 92) u94 94) u122 122),(R u101 Z2729 101),Z291⟩,⟨Z546,Z1754,(R u121 Z3149 121),Z546⟩,⟨Z778,Z2170,Z3944,Z778⟩,⟨Z1051,Z2414,Z4105,Z1051⟩⟩,⟨⟨(R u71 Z363 71),Z1487,(R Z2801 u120 120),(R u71 Z363 71)⟩,⟨Z629,Z1852,(R (R (R Z3232 u59 59) u64 64) u191 191),Z629⟩,⟨Z802,Z2254,Z3978,Z802⟩,⟨Z1125,Z2480,Z4167,Z1125⟩⟩,⟨⟨Z452,Z1568,(R (R (R u56 Z2881 56) u64 64) u184 184),Z452⟩,⟨Z685,(R u101 Z1939 101),(R (R Z3315 u120 120) u124 124),Z685⟩,⟨Z897,Z2325,Z4022,Z897⟩,⟨Z1182,(R (R (R Z2567 u34 34) u58 58) u178 178),Z1182,Z1182⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479660 ok2479660)
