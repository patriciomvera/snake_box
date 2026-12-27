import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2472505 : Store4 := (node (node (node (node (node (lf 286725) (lf 8486285992611741450374) (lf 1008928926708908190) (lf 3424599)) (node (lf 42333143965709) (lf 101716973625493) (lf 1117020816129196200) (lf 1491079)) (node (lf 10537312389) (lf 13490495621) (lf 25233924214) (lf 136350717116456)) (node (lf 18143888220177) (lf 6107619411) (lf 3490065) (lf 13893173320))) (node (node (lf 2483101701) (lf 8560118005452542083208) (lf 1153045214564843680) (lf 3424615)) (node (lf 1695919) (lf 101717107875993) (lf 8389501005) (lf 15436144742)) (node (lf 7896026205551422750854) (lf 12101460469257547055112) (lf 16980599019) (lf 12483723316)) (node (lf 123705863905425) (lf 52232641372183) (lf 3522845) (lf 123159664394326))) (node (node (lf 1105927) (lf 11068532859376786292772) (lf 15906709701) (lf 3424633)) (node (lf 1204243) (lf 137451504222362) (lf 7449960551) (lf 117657945423896)) (node (lf 101715094446217) (lf 1925315) (lf 1007727) (lf 1695926)) (node (lf 29140078370853) (lf 48934106505241) (lf 3522861) (lf 29140078370853))) (node (node (lf 40134926082057) (lf 3288703017) (lf 127008828350631) (lf 3408255)) (node (lf 29138736029701) (lf 1597507) (lf 811091) (lf 123155772080156)) (node (lf 10477894764999764770828) (lf 1695943) (lf 3350935) (lf 13422362691)) (node (lf 12148121765) (lf 53332555816989) (lf 3227973) (lf 12148121765)))) (node (node (node (lf 9518817198302440767492) (lf 26940786647049) (lf 53332689952801) (lf 3277149)) (node (lf 86321394720901) (lf 103366241058964) (lf 16040960235) (lf 1105987)) (node (lf 1237015) (lf 1630279) (lf 25233924184) (lf 12483657772)) (node (lf 53328528777233) (lf 1794259) (lf 3211543) (lf 136352864600136))) (node (node (lf 2483200005) (lf 102816082665643) (lf 7181492323) (lf 3285391)) (node (lf 2214731785) (lf 136901614280873) (lf 16980484331) (lf 16912539772)) (node (lf 18143619751945) (lf 1044949476249747652) (lf 16846119099) (lf 12080242740)) (node (lf 6644080675) (lf 103367511432038939215052822) (lf 3178789) (lf 126458870415456))) (node (node (lf 581639) (lf 130304812884133) (lf 129757943185572) (lf 3539321)) (node (lf 3422740499) (lf 103916399599773) (lf 7449976913) (lf 138548666662936)) (node (lf 828746454143238280) (lf 6241787981) (lf 1720442135784570974) (lf 16644489336)) (node (lf 95119098552483) (lf 66526963769369) (lf 3473717) (lf 95119098552483))) (node (node (lf 92918464454789) (lf 401449) (lf 1071984270166769830) (lf 3539327)) (node (lf 99516071190675) (lf 811075) (lf 2056419) (lf 94569274638376)) (node (lf 103914386186389) (lf 53331750395977) (lf 3547567) (lf 1695939)) (node (lf 1368103) (lf 68725987057693) (lf 3424585) (lf 1368103)))) (node (node (node (lf 1204359) (lf 1333091880732491784) (lf 12986944728738600452128) (lf 3408225)) (node (lf 112711552966797) (lf 12349530278) (lf 16846282987) (lf 1695751)) (node (lf 87421443301523) (lf 127008023060679) (lf 17181909176) (lf 11543371820)) (node (lf 6509830161) (lf 14698569875) (lf 3375385) (lf 15033172047))) (node (node (lf 11074084997) (lf 102816082649251) (lf 1925347) (lf 3457393)) (node (lf 5436219409) (lf 1116994424628740264) (lf 16980484269) (lf 98966247473176)) (node (lf 10330320810210796666888) (lf 876621) (lf 208915598770268) (lf 126455917625396)) (node (lf 15235063971) (lf 122060220809366) (lf 3375401) (lf 138553901154406))) (node (node (lf 1630343) (lf 8707709976289488437388) (lf 1892455) (lf 3391869)) (node (lf 10403111059) (lf 139100905971885) (lf 1657385143260282928) (lf 12215091228)) (node (lf 102815008792731) (lf 7315628109) (lf 17249009888) (lf 13423296584)) (node (lf 11611185315) (lf 6241869907) (lf 3375425) (lf 11611185315))) (node (node (lf 92919001391241) (lf 3557187603) (lf 15638257833) (lf 10470088732)) (node (lf 12147925139) (lf 1859779) (lf 991351) (lf 11274838056)) (node (lf 846764701413179532) (lf 53331750363153) (lf 3244301) (lf 15033983072)) (node (lf 100616656707747) (lf 1826911) (lf 3162443) (lf 100616656707747)))) (node (node (node (lf 873787397950718084) (lf 101716168319113) (lf 141302345490593) (lf 3514795)) (node (lf 1695889) (lf 12282282134) (lf 1941613) (lf 14362402902)) (node (lf 118209782145171) (lf 1646665) (lf 8389615723) (lf 126455380754476)) (node (lf 123705863954585) (lf 14094467220) (lf 3490073) (lf 16643981391))) (node (node (lf 11074183301) (lf 1417261) (lf 15772442787) (lf 3359091)) (node (lf 11879456905) (lf 103366643761306) (lf 1957999) (lf 13087473688)) (node (lf 10330573015638421438472) (lf 1679555) (lf 1153060609606910140) (lf 1491011)) (node (lf 1351717) (lf 53332287348809) (lf 3195179) (lf 1351717))) (node (node (lf 40134925950981) (lf 16040452267) (lf 13208400238163494748198) (lf 3506557)) (node (lf 29138736029715) (lf 1135011022429913260) (lf 974899) (lf 109961632350236)) (node (lf 120409073868947) (lf 647239) (lf 3227907) (lf 15033909344)) (node (lf 99517145063557) (lf 14967070875) (lf 3506497) (lf 99517145063557))) (node (node (lf 7379382255801213173892) (lf 1387137825643986964) (lf 16712016073) (lf 11543830572)) (node (lf 99516071190661) (lf 13758963909) (lf 974935) (lf 13892911144)) (node (lf 10671579287) (lf 123709085556937) (lf 3260687) (lf 16644595832)) (node (lf 100617059360931) (lf 6376087639) (lf 3342667) (lf 100617059360931))))) (node (node (node (node (lf 548869) (lf 1384489) (lf 1004422578034032798) (lf 3490135)) (node (lf 9887797112474236461060) (lf 103366442524836) (lf 7449976939) (lf 1523719)) (node (lf 12147990677) (lf 1679557) (lf 206716307161176) (lf 138549740404776)) (node (lf 2214830105) (lf 5839151123) (lf 3522835) (lf 117661166649416))) (node (node (lf 4630585349) (lf 1400875) (lf 1153045214564843680) (lf 3457383)) (node (lf 927837191354318982) (lf 136901614297257) (lf 8389500973) (lf 16643981319)) (node (lf 1253401) (lf 12101460473106039095304) (lf 16980599003) (lf 12080144436)) (node (lf 1008894837821472912) (lf 103367511432038939215151174) (lf 3178785) (lf 126458199326806))) (node (node (lf 73735) (lf 11068532859376786292748) (lf 15637979301) (lf 3449251)) (node (lf 1543675923) (lf 103916399665325) (lf 131407344877774) (lf 123155503644696)) (node (lf 6789122479188201341064) (lf 1925339) (lf 974959) (lf 14362787926)) (node (lf 29139809902597) (lf 66526426882073) (lf 3375413) (lf 29139809902597))) (node (node (lf 79790579942186610048679940) (lf 3288702993) (lf 1071984270166999238) (lf 3441023)) (node (lf 29139004465157) (lf 565315) (lf 811059) (lf 126454307012636)) (node (lf 10478164982626875818004) (lf 1827023) (lf 3416479) (lf 13423370312)) (node (lf 11611185285) (lf 68725718605853) (lf 3342661) (lf 11611185285)))) (node (node (node (lf 1204357) (lf 10920688686960707141640) (lf 53332555735073) (lf 3211615)) (node (lf 95117487743109) (lf 846777897163456660) (lf 16846266603) (lf 1597575)) (node (lf 47830433718291) (lf 56630687899719) (lf 141303956185273) (lf 11543273516)) (node (lf 6509830173) (lf 1728659) (lf 3227927) (lf 138551887888456))) (node (node (lf 4630683653) (lf 102815948431523) (lf 6913024035) (lf 3375473)) (node (lf 3288473609) (lf 136901614280857) (lf 15906726061) (lf 85772107743256)) (node (lf 48930482233365) (lf 1044945627757707400) (lf 2072701) (lf 13893009460)) (node (lf 2886000675) (lf 103367511432038389123694614) (lf 3195173) (lf 136354475212896))) (node (node (lf 1122439) (lf 8707709976289488486564) (lf 127558517031076) (lf 3187075)) (node (lf 82814444134824463330082835) (lf 139100906021037) (lf 7449747505) (lf 92369446043676)) (node (lf 828750302635278472) (lf 7315529805) (lf 141304224751841) (lf 16912924796)) (node (lf 99517145063587) (lf 66526426767385) (lf 3506485) (lf 99517145063587))) (node (node (lf 110510650499205) (lf 3288670225) (lf 1071983720075411622) (lf 10200743943)) (node (lf 10268876947) (lf 1614019) (lf 2056403) (lf 98967321215016)) (node (lf 720662262378037388) (lf 5436448841) (lf 3178761) (lf 14362001475)) (node (lf 1324080283297005574) (lf 68725718491165) (lf 3457353) (lf 1324080283297005574)))) (node (node (node (lf 1335443) (lf 101716168335525) (lf 12986944728738332016672) (lf 3440993)) (node (lf 148439304372230) (lf 12349530262) (lf 16040943787) (lf 1105999)) (node (lf 100615582834835) (lf 7896134315035445444742) (lf 16712007864) (lf 13892943916)) (node (lf 10625756950164750401552) (lf 14161584277) (lf 3408153) (lf 15034081376))) (node (node (lf 13221568645) (lf 129204361715875) (lf 1859747) (lf 3482023)) (node (lf 82209907429036952849055752) (lf 1116994424628641944) (lf 15906480301) (lf 12215058456)) (node (lf 10330573015638421454868) (lf 745539) (lf 141304224768237) (lf 136351522422836)) (node (lf 11476983971) (lf 118211594469526) (lf 3424553) (lf 138555109113976))) (node (node (lf 1122313) (lf 11879702695) (lf 61029808136231) (lf 3416479)) (node (lf 14161240211) (lf 139100905971869) (lf 202317522141232) (lf 12483526684)) (node (lf 102814874558611) (lf 15906480325) (lf 3162371) (lf 1523791)) (node (lf 12148056227) (lf 6241869851) (lf 3408193) (lf 12148056227))) (node (node (lf 110511187435657) (lf 1482805) (lf 136904835915977) (lf 11274616839)) (node (lf 86321931657349) (lf 1613893) (lf 8121147495) (lf 13087604776)) (node (lf 10805829787) (lf 5436416017) (lf 3162383) (lf 15435874371)) (node (lf 127004935774371) (lf 53332690034775) (lf 3195211) (lf 127004935774371)))) (node (node (node (lf 1089541) (lf 6789194545579406164104) (lf 140752589668560) (lf 3539297)) (node (lf 1302663) (lf 101717107974313) (lf 8389501035) (lf 15033171975)) (node (lf 118209782210711) (lf 44535120453641) (lf 8389615707) (lf 136350985551916)) (node (lf 88521223381137) (lf 14094467220) (lf 3522841) (lf 16644694136))) (node (node (lf 13221666949) (lf 26941055082509) (lf 15906709731) (lf 3252619)) (node (lf 14026940553) (lf 137451571470506) (lf 7449960551) (lf 109961363914776)) (node (lf 101715094462613) (lf 1794255) (lf 140754468946108) (lf 1597622)) (node (lf 24741763391523) (lf 66526963769431) (lf 3244331) (lf 24741763391523))) (node (node (lf 22541666230281) (lf 16040452263) (lf 13208400242012120989734) (lf 3539325)) (node (lf 29139004465171) (lf 1135011022027194524) (lf 1007715) (lf 10469629980)) (node (lf 981871590655615122) (lf 778319) (lf 3252619) (lf 15436562534)) (node (lf 12148088997) (lf 14698569883) (lf 3522881) (lf 12148088997))) (node (node (lf 7379454313395251101828) (lf 169328347742228) (lf 16712016041) (lf 12080021511)) (node (lf 10268876933) (lf 112713432342661) (lf 7986798679) (lf 117659019165736)) (node (lf 14966579355) (lf 941365585509941392) (lf 3293455) (lf 16912449603)) (node (lf 127005875298467) (lf 12913153249393756520526) (lf 3178833) (lf 127005875298467))))) (node (node (node (node (lf 286739) (lf 26940786663461) (lf 1843297) (lf 3539287)) (node (lf 9887797121270329483268) (lf 103366442524820) (lf 7315742819) (lf 1523847)) (node (lf 12147925125) (lf 13758931077) (lf 206716307161176) (lf 98967589650476)) (node (lf 53328528777241) (lf 12470404365078690807826) (lf 3178773) (lf 123158724870216))) (node (node (lf 1409392645) (lf 163834346430498) (lf 140752589553824) (lf 3506535)) (node (lf 1187857) (lf 136901614297241) (lf 7315497005) (lf 16644104312)) (node (lf 18143619768329) (lf 12101460473106039078920) (lf 16980598971) (lf 13087703092)) (node (lf 1335331) (lf 103367511432038939215151126) (lf 3244321) (lf 136353804124246))) (node (node (lf 188423) (lf 11068532859376786243596) (lf 15906414757) (lf 3473785)) (node (lf 5570207763) (lf 103916399665309) (lf 131407344681134) (lf 126454038577176)) (node (lf 720660063086346376) (lf 1053962173398220994) (lf 974943) (lf 15033876576)) (node (lf 29140078338053) (lf 66526963769417) (lf 3391797) (lf 29140078338053))) (node (node (lf 79791760533807327459983364) (lf 401453) (lf 1071984270166999206) (lf 3473791)) (node (lf 10182728842672787832836) (lf 581699) (lf 679987) (lf 136349911810076)) (node (lf 10478164982626875817996) (lf 1958095) (lf 3449251) (lf 1695811)) (node (lf 12148056197) (lf 68725987057741) (lf 3227975) (lf 12148056197)))) (node (node (node (lf 1335429) (lf 1333091880732508196) (lf 12986944728738600517712) (lf 3318163)) (node (lf 95118293082253) (lf 101717107859607) (lf 15906726059) (lf 13422362631)) (node (lf 1252013892092182534) (lf 98530627489893313900199942) (lf 17181909224) (lf 13087637548)) (node (lf 2214797329) (lf 14698602707) (lf 3277079) (lf 14362001487))) (node (node (lf 4630814725) (lf 129204227498147) (lf 13060772241828601151522) (lf 3408241)) (node (lf 5435957257) (lf 136901614182553) (lf 139104127639725) (lf 92369177608216)) (node (lf 48929945329673) (lf 1044949476249747592) (lf 208915598884972) (lf 117659824472116)) (node (lf 11208532131) (lf 118211661586583) (lf 3211559) (lf 138553498501216))) (node (node (lf 1237127) (lf 8707709976289488486540) (lf 129757540286628) (lf 3219847)) (node (lf 10134659219) (lf 139100906021021) (lf 202317522370640) (lf 94568469331996)) (node (lf 828750302635262088) (lf 5436448781) (lf 17249042680) (lf 1523779)) (node (lf 11342749859) (lf 1794139) (lf 3522869) (lf 11342749859))) (node (node (lf 92919001325701) (lf 401425) (lf 16712016103) (lf 10201653272)) (node (lf 99516339626131) (lf 1630403) (lf 1859795) (lf 12215189544)) (node (lf 846764701413228692) (lf 6510223437) (lf 3227913) (lf 14362894422)) (node (lf 1324114368157466630) (lf 12839366271999406604316) (lf 3490121) (lf 1324114368157466630)))) (node (node (node (lf 1597587) (lf 128105521160359) (lf 12986944727638820388896) (lf 3473761)) (node (lf 1302673) (lf 101167352037526) (lf 15772442795) (lf 1695879)) (node (lf 100615985504407) (lf 8486430125394151096454) (lf 2056315) (lf 117659287601196)) (node (lf 88521357631641) (lf 1720516) (lf 3424537) (lf 15435874383))) (node (node (lf 10000375941) (lf 129205167022243) (lf 15772475619) (lf 3506545)) (node (lf 10805715085) (lf 1116994424494424216) (lf 139104127393965) (lf 12483493912)) (node (lf 10330573011789929414664) (lf 12175328519692063703106) (lf 141304224653501) (lf 138550545711156)) (node (lf 15235080355) (lf 122060220711062) (lf 3457321) (lf 15235080355))) (node (node (lf 22541666164741) (lf 16040468655) (lf 13208400242012121219142) (lf 3441021)) (node (lf 945840594210685075) (lf 139100905906333) (lf 202317387923504) (lf 10469531676)) (node (lf 120409073885339) (lf 1695823) (lf 3187075) (lf 1695930)) (node (lf 99517413531813) (lf 14967070931) (lf 3440961) (lf 99517413531813))) (node (node (lf 110512261243017) (lf 169328347856932) (lf 136904835915945) (lf 11275395112)) (node (lf 99516339658901) (lf 1459208065340948484) (lf 8121147479) (lf 109962437656616)) (node (lf 10805829783) (lf 6510223377) (lf 3211535) (lf 15436636262)) (node (lf 100617059377319) (lf 6510338139) (lf 3244363) (lf 100617059377319)))) (node (node (node (lf 872488965) (lf 8560118009301034123428) (lf 123709957996704) (lf 3309923)) (node (lf 1433759) (lf 101717107974297) (lf 7315742765) (lf 15033491552)) (node (lf 6715326495144419672198) (lf 12101460473106039095364) (lf 1007723) (lf 138550008840236)) (node (lf 123705863938201) (lf 1605780) (lf 3195163) (lf 16912449615))) (node (node (lf 13221798021) (lf 59926672416805) (lf 15638225093) (lf 3375481)) (node (lf 11879587985) (lf 137451571470490) (lf 909419) (lf 10201194520)) (node (lf 101715631349911) (lf 1925327) (lf 139105000063164) (lf 13423263816)) (node (lf 29139809902627) (lf 53332287348761) (lf 3391789) (lf 29139809902627))) (node (node (lf 40133852274697) (lf 1450033) (lf 131407277777063) (lf 3359103)) (node (lf 15944596496389) (lf 401441) (lf 1007699) (lf 13892812828)) (node (lf 1286173) (lf 909391) (lf 3285391) (lf 16644522104)) (node (lf 11342749829) (lf 1126021967331868826) (lf 3547567) (lf 11342749829))) (node (node (lf 1155085) (lf 103916265447589) (lf 15638012073) (lf 12080701492)) (node (lf 12147957909) (lf 1646789) (lf 2039929) (lf 123156577386536)) (node (lf 14966579351) (lf 1008921229322190992) (lf 3326223) (lf 16913031292)) (node (lf 127005875364007) (lf 123710025195735) (lf 3227987) (lf 127005875364007))))) (node (node (node (node (lf 548899) (lf 22542605918217) (lf 53332690051153) (lf 3178845)) (node (lf 9887797121271134789636) (lf 101167217803412) (lf 7315742763) (lf 548871)) (node (lf 6641530511650192507012) (lf 1613957) (lf 206716307161176) (lf 12215222316)) (node (lf 2214830097) (lf 1761491) (lf 3227925) (lf 126457259802696))) (node (node (lf 2483134469) (lf 96218878664867) (lf 1859683) (lf 3539303)) (node (lf 1140957193) (lf 101716973658265) (lf 68726792233005) (lf 16912449543)) (node (lf 48930482233367) (lf 128106595147973) (lf 16846250171) (lf 109963242962996)) (node (lf 2617548835) (lf 103367511405016791359471638) (lf 3277089) (lf 138552827412566))) (node (node (lf 319495) (lf 130303739125925) (lf 129757943185604) (lf 3506553)) (node (lf 1812127763) (lf 139100906021045) (lf 131407076245678) (lf 136349643374616)) (node (lf 828750302635278484) (lf 1679437) (lf 909407) (lf 15436529766)) (node (lf 10773096719422698307588) (lf 53332287234073) (lf 3424565) (lf 10773096719422698307588))) (node (node (lf 79791760605864921497911300) (lf 3288670225) (lf 1044962122311188646) (lf 3506559)) (node (lf 86321931657363) (lf 680003) (lf 13651140118577370775602) (lf 138548935098396)) (node (lf 10478164982626875768844) (lf 1712209) (lf 3482023) (lf 1597519)) (node (lf 6641602578041397330052) (lf 53332555702301) (lf 3342663) (lf 6641602578041397330052)))) (node (node (node (lf 1597573) (lf 1333091880732508168) (lf 12986944728738600517664) (lf 3375457)) (node (lf 95118293049477) (lf 101167352037526) (lf 16040943843) (lf 13422878792)) (node (lf 1252047976952643590) (lf 98531217785703672605851654) (lf 140754200363192) (lf 109962706092076)) (node (lf 6509830169) (lf 14430134419) (lf 3326231) (lf 14362992726))) (node (node (lf 10000343173) (lf 129205167038635) (lf 1892579) (lf 3441009)) (node (lf 5436088337) (lf 833265998702641304) (lf 16980484301) (lf 94568200896536)) (node (lf 48930482233353) (lf 1044949476249731208) (lf 208915598884956) (lf 123157382692916)) (node (lf 11476967587) (lf 122060220809414) (lf 3227943) (lf 136354877866086))) (node (node (lf 1368199) (lf 8707709974640019669132) (lf 129757942939812) (lf 3375485)) (node (lf 10403094675) (lf 103915996946589) (lf 202317522370608) (lf 98966515908636)) (node (lf 155037179535378) (lf 7315497029) (lf 17249042656) (lf 1597626)) (node (lf 99517413499043) (lf 6376104027) (lf 3350935) (lf 99517413499043))) (node (node (lf 110512261111941) (lf 3557187619) (lf 15638257865) (lf 10469212167)) (node (lf 10537312403) (lf 1728707) (lf 16779067602) (lf 12483625000)) (node (lf 846763051944411276) (lf 6510223433) (lf 3178765) (lf 15033172035)) (node (lf 96218610196643) (lf 12839492372788972978204) (lf 3539273) (lf 96218610196643)))) (node (node (node (lf 1597603) (lf 128104447402121) (lf 141302345490641) (lf 3490145)) (node (lf 1433745) (lf 101167352037526) (lf 9224444023324234498218) (lf 14362001415)) (node (lf 118209782161559) (lf 8486466157489704943750) (lf 1024123) (lf 123156845821996)) (node (lf 123705863954589) (lf 1720468) (lf 3473689) (lf 15436734566))) (node (node (lf 11074117765) (lf 1053937981860438178) (lf 15504007331) (lf 3539313)) (node (lf 10805715081) (lf 138001260044443) (lf 1135037413930401964) (lf 10201096216)) (node (lf 10330573015638421454856) (lf 1695949) (lf 140754468946156) (lf 1523894)) (node (lf 1017906985415508131) (lf 999917328870719638) (lf 3522857) (lf 1017906985415508131))) (node (node (lf 40133852209157) (lf 11745452199) (lf 13208400242012121219110) (lf 3473789)) (node (lf 1220629) (lf 851282596235411612) (lf 1007735) (lf 13087506460)) (node (lf 102815008776339) (lf 663631) (lf 3195139) (lf 14362820694)) (node (lf 11611218085) (lf 16846151899) (lf 3473729) (lf 11611218085))) (node (node (lf 6198790635083801870468) (lf 169328347856916) (lf 128108608430249) (lf 11543085063)) (node (lf 10537345173) (lf 13758963909) (lf 974951) (lf 11274936360)) (node (lf 14966595743) (lf 101553310987325458780586000) (lf 3244303) (lf 16643981379)) (node (lf 127005875314855) (lf 6510338135) (lf 3260747) (lf 127005875314855)))) (node (node (node (lf 1409359877) (lf 8560081976655523119240) (lf 140752589668512) (lf 3359079)) (node (lf 1695903) (lf 136901614297269) (lf 68726792478765) (lf 15435874311)) (node (lf 7895918115861830975622) (lf 12101424440460528091144) (lf 1007707) (lf 12215287860)) (node (lf 123705863938193) (lf 1761367) (lf 3277083) (lf 16913129596))) (node (node (lf 7231862348606289805445) (lf 11068262641749675245580) (lf 15235326117) (lf 3408249)) (node (lf 14027071633) (lf 1126003273486385306) (lf 909415) (lf 13892780056)) (node (lf 101715094462601) (lf 1794243) (lf 140754468831420) (lf 1491023)) (node (lf 29140078338083) (lf 66526426882121) (lf 3457325) (lf 29140078338083))) (node (node (lf 40134926016521) (lf 3288703017) (lf 128108608413863) (lf 3383707)) (node (lf 29139004497941) (lf 21475229728) (lf 1007667) (lf 117658213859356)) (node (lf 51129237020685) (lf 1712335) (lf 3326211) (lf 16912957564)) (node (lf 99517413499013) (lf 68725987057755) (lf 3178821) (lf 99517413499013))) (node (node (lf 24740957921293) (lf 103916265447573) (lf 136904835670185) (lf 1490951)) (node (lf 99516339626117) (lf 13490495621) (lf 206716307161176) (lf 126455112319016)) (node (lf 1318945) (lf 1728595) (lf 3457297) (lf 13422420040)) (node (lf 6715398561535624495238) (lf 123710025162911) (lf 3359063) (lf 6715398561535624495238))))))
set_option maxRecDepth 524288 in
private def p2472505 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e21bdc35f06f50df61af837c823f013408f4121809a048208ec04d02390806027820083ff013c0ff440186c61002261c365098513161b284c4898f0d94263440386c6100a18bc2ed062d0c4e1768312862b0bb418a488386c6220a3fec04d0ff924ce1b1835f125d15e62bc8092926309c413781c30ab1155e2ab8008925f10743c9492d8972115a495c291027a0a6232fc433036d16a608c82928aa700240e385530c9616a2273c65f09cd24a611582ba924f149c15d4925845a06da491c65d0c7924861f883ae923f046c149491d8036156248dc11707692466026804f051d245e27684eb092d245616489138a4e08bc15d450789e6141a488c3f91025243e04985730c96168a486c5170a5d16ae32685aa92170c441da462980a605122bcc6290af124263ac83f70ead21761498291022a2172483c5ff0c7924161b784d491ff10bc23145c791fe13642e348ff8a061f1c47f48898a2e13c4328c6510a5d171e13b84d70b8e2224297490387e20ec2480c22b036d23fe43d88a4905f0e041f983a2811b02340cd81708bc318ec2f046418c82190c317456d8c7615b2300c40f105e180247ec3b3076a0e3420045f98faa16c219ac5f9066923ee161828891f3153c28848f783d20a6247ac29f052523ce09b88b505bd212609c85938b2609da41ac4990a79194642486508b6b20d42da46598a5a202c26a459b861611622ccc6590b31165632185948ad315a42cd48f184ca23722bac575012523be2c9813891db0ab428848eb84be2372474c0fd0509239e44f850491cb040c142424f8122093a425c84b0b69159e2b385b491c7024c2fd864b0ae523860c588dc91bf06b414847d38fa608422d9c6430b6523762b2850891b7042414947d38fa616ca46cc36f0829235e08c82948beb17d419a48d583d20832469c26505bd23461528290919f045c14948cd88f21432465c0610271232608b88c785420a4a452c8a50a0523160f882909187229428445f7860611322aec609066a15742fb48c183d2116245ec061079622ac45e8134917f142409988bd8c8e22ee30c8598917313a429b48b78602112a45ac7d30b2922ce165822f049d22462178471112122c61e28508915f0dbc19148ad822e0a52455c3cb0a1122a6217831108de119a442c4731109229e1e28504914b1f1413b48a189de0b041c488a091470aec15c8529114305e40ad47db831e1f6c296489f8f8a09d22ffc65f0bfd02f605e80a28b0b002407285530c96161244ec3030729226e1c4839a913310bc17e846f0895225e0ee8307089522561fe838d075d224e1c4839491230734224488f81f60e62446c2f7072917c627885008aab15542f8833491170c5c23b83129113190c32a48878912131412c82ba910b0c4442384ed08cd220e0bd83d90801220619080ad063921fe278850290fb13042a4487b89be14ba0a8c8790146054415e487984520aea43bc2fd088d21d625f84cc90e713a429e487182a6206a2f9c5f3066921be28b852c90db076c143486b85a60a12434c5510a75219e11582be90cb03dc431c387072d121e0fa828e848b08fc12284870449218627683968fbf03b414245db85be176c3ef850290bf0de421248158776140a30fc8150c3d21760fa80a290b7007c13d424b8456092a42cc1cd0441215e3e2850090ab10bc2234853839e0a22428c1e1109f12c422445c586a614da2b1c27b0ac61712426c65706560cb417c837c9097159c32245638ac6174c16f48498ac618fc27f484786220eca2b2c6410aca21162ea82de908703ac420c38b073120fe41582de8b7f09142df852c907b0bf4225483b80320bac176832a907307c414746598c32196241bc1cd089520d62b385c88caf0d7c1b0832c8b4315a42d045bf8cae18cc2df483383960a0a418c389072d20be2b28612903b13b4219881d073120b62b286410a0120ae2ed87df0a01194e18884668b3b19342ce45bd8ca616f2414c0e90509209e2588538904b1f0c2e9482381d605222dcc64d0b712086276844a903f0bf422384ed07292076075801890370e2c06a474f8e9e1a1400c4819853e144240bc46d0a19205632f862a9027024c19a85750c9a17ca3edc7db05bd185e30c86169023110c1cc480f8556144a308c40f0ca2194c308480d870e0eca405c7d90c5920262eb85670c621fea403c65d0c55201607882848c43190c310465d8cbe1972401c52509dd200632186408fff10bc23884648ffb05e4068811c8ff712fc26747f987ee103a3fbc25f0feb060c16f47f38bb615242b486688fe307dc14847ef8cc61fb632186008fd70e2427747e987861e0a2e6c5690b991f9e1c383ae8b27171432985928fcb1264296463981d615ae1c5839689cf18e427340678126019c2b9864b0ad5179e081828884a30234128457d8bce158604985610af91f8e1f4840e8fc3070413a47df8ad219223eec7cd0ca91f6e2e987d98ca619423ebc2a50a211f5632f861e8fa7190c2ea455b8012024c2ab864d0ae91566004855b0ab11f462b485da8f9f002419a85590c7617d23e6c5650b8d1f2e29687c98a021f1e32886530c7d1f1631f87c38ca617123e0c19f032e028a1a0c34100311efe1b683e708291ef61f083f3081d1eee3dd83bb078a1e0a3ddc7a1077e1e123dcc3bb07921b023dbc2fd07291ed63a183bb0e89) (q (ReplayFast.packedGroup 6 0x160430984d30a8e104a4d8c4b9097e26c43ad49f58a9614324f9c7550a4614844f785f70ee906160c281328c2b15ec30a49f184d224f24f2c9e505bd27be3aa84a9095e1dd24f6c54f102d27ae21784668fa71f4c16f49e9878a23824f3c39b088a14f24f2c5810bad278e15489d88ed303842b182df00421da24f0c5950271276e12b89da93bf2774494864293bb054c15e49db836608da264c4c9063927660ea82c305050c6e2e885d50bae1f542ca858108aa04e418d84d293af17543fa49ad838626b2186c30d08a915f63e887f4861b15f4186485790ae09da4eac0f7072d037602a80dd0271274e14e829493a30e041c187ce939f045c40649cd846a06da4e5c10b0ab5272617e844b138f13b41cc480b90de202c26749af8c6e19a4269854906ce26ba4e2c4f907ee15224b4c4f90bfe19741d189690a91096e12d81fe8cb3128c1308658938711e44a649bf83c207940e989be938307942fe49bf8d9a1f7c2fe40ed8dc603fc07649bd82320e3c42349bb86ae0d644c4894106451fd613487f481db1b8c076861893731574409442586ce10924dbc4e108b126d60f48290936719bc36a8812936310dc0fd8464935f0fc420e49ad8aea26ae0de85568abb099c0c682de87db15741f644cd86ae0d7426649a9885e11bc22449a7830623c24d2c5ff074d268e0c6855e934325b409b499f886611324cec211034e083a4c7c98f08c9266e0f6820e92db25b410748e391c60dda4ccc79f002e003c00a8642932f20042f8477d8a46148435f800f0ef9060602d81810271265613782710386156a4c9c8f7041926460c188dc8efb1afc29085230ef9263e0f481b904192636094821093170114021813693130d5c1ae84d2930f0b4416986cc930b0bbc17884ee93070d5c1ad8412928711bc4a14981896214f24bfc4050aa125f61ae835b0a9121ce439844c92f71be44bd457f8cca15fc22a497b801e005c00a860292f316bc0f6497787e225d625f84f70a910be617c846f088d25ce27c87a492e31484254853c92df209413a496d83d2042414c4771801e1dc24b5c045008604d24a8c951076525a618484b908c5259e0e0856292cb1a3c2af49638b6e15a44ae4961831e0b7a4afc4af095224ee395893a92bb084410781b903d20a1c14a80d7021204d24adc0cd023d25660c781830dc1255e3a08017001e005431849558bfe16424a9c1ad0401254608d8401075d253e217846d0891253614f8512929711e4289494989d213ac233828d076522a6236842f0bca0c444548463009e0a340fe81fb108e13141c7834109120c042234947853e0a0a4a2c46308ce096c2624943862210bc454846304b613140ff8489035a11223f7c5490fde0e8a2f2c4730a250c3e2af85e5061d25062f4862e8eeb003c3ba476d801e1db249fc3f5102524f603082108fd3003c3f4493b802e005400786228ef31d543bc4939839e0a0a445c4050a9d1de64458778916b0db4409488b8a7614fc2908523096a003a3f4c015002e17f23bec017002a18ea3bcc53b0a7e148429184b50eeb005c00a874e8ee3005c00a860c8edb005c00a86328ed322d409c457780fe0dcc2bb421f89d60e5a0a0c21f02820872128c49b1025050e1648250822303ac08981110286121c03880a28ecf08ac49380168ec7244c00a473b8f260f2435f46f38de61e4a392c7b90f420f0c361470d8a520f72379c3bb0f1d1b5e39e83cb0d650566294815907fa0f7235cc6b90fd21aea35cc3bf07961b0234cc6990d860f2c3c2469987920f1435d4693886213ba347c26f04e21562345c353073519e62948671057904461c5811102ae0352338c159067d1936175839a82a30b240a840198d3a0062321c6a90c8518ee336863a8c671a9431946318d0218c2311c67d0c45187634c861c8c331a8430c460d8ce21832301c6750c0517f633c85fc8be71a3c2f9464b86c2222a1a2c6950689173e34985ce85db014417642e18d120b8218bc361062d0c4e1b08312862b0d8418a45ed8d2a17b2187c359061d0c361ac830c861f0b94187430d85ca0c321a2c68b0689005e00b8344801f003c1a24015802a0d1200cc7710031190e3be80188c771ae400c46338ef20062318c73b0031188e39280188c3b1db400c46198eea0062306c6d70031180e37980188bfb1c3400c45f38ec600622f6c7690031173e3b38018867f0cfc00c42ed85da0062170c2e100310bbe177801886730ce400c42eb85d60062178c2f1003100262e780088b1f173c2c740938c1a024a1c2c63b070916be31d85ae8b1718ec2c545878c76161a2f2c63b0bc9177632685f28aaf19342ab45738c9615ca065c5dd019516de2ee85b68b8317742e045e98c8617a22bbc6190aed17ae30c86028b0718642f640b38c6602ca2c0c6330c6115fe31986228af718cc2f5442d8c3a10b21c2c5fd0709032e2c180ca816715fc05945778b0202ca049c57b012515ce2b980928abf15dc04940098abe002249bc29b0fe12176150885c910f0d94443481d85e22072033c04300cd24d62798500916712b4459488b85da222a0f6c04703d907ae02381ea821b0114086438585ce0e12216c2e908590fee1ad83fa85eb0b8c17a406580860192031c04300c50c3e024830e861b0124186437786ae0dda087c045021d01ee025807a80ef012c03b40798096) (ReplayFast.packedGroup 6 0x15d40e189cb0aae036409a49fb92960c343af829f0a161c844fd865b0b9a0bf43db839d09da035c22581b904f527e617e8899073a06e44f9c0d704f525a61fd84f9061a1d7c28b812d0d6a032c1fc838113e60a8c28586ef12d21d444fd864f0cba152425f89f90eb527ee4378499103d25a61c083f9061a1d7c28b89e10eb627e44378499085e253c4b481b90b6227c24fcc64f085e25a24f9c30d0ebe145c1fd80cb0a2611e43a88a1f13c30e041fc84f9097e27824d7c49b135d26c61288813135f14642964965897a204a308c6110a5d21d61b788748b2f07a422d43fb87f61d5a2bfc47f0a250fee09686b5061a1d7c2bf851305461bbc1fd87f50b2e1b4a498c277126209ea2cbc269070e0e5c08080ef0e9e26c4219880b0932128c22485970e110fee2bf851305461bbc09686b50baa0fec2d981b913e21d444a0c3870f6d1a160dc89f08aff142c23c86850afe0c5422f82908aff142c148812d0d6a142c186875f0a2e153c23c8293023204243a880cb0fce0e1c20c8395072e035c01d874f03e207ec377875b00c209a425f84f7026a15a44d7412d854a04b4152851308f21d44186875f0a2e032c341874d0ea613e4445875b061612fc23d86ef04d2202c24d84a10c4a24443f7854909c215fa312c05f06e618944a084d291170a9431ac46d0a25030e061810c8c4b0c2c19142978b160432096c8cf0ead032e065851308f204b435a86850c4a1d5c08b89cf052e0c52312c0cb0a2611e43a8830d0ebe145c09686b50d061d343a984f90c6a128424d84a30e1211ec23686ef0eb609a425f830b1116189430f845506e618844888a189117165c1c580eb1021189627084270196144c186875f08f21d443428635025a1ad4236875b061612fc24d84a1093213e43aa86830e9a1d4c226830705260a440848113022a07a43a7845b03f2189405185eb014a24441d54635861a1d7c23d846d0dde18d43ad460b861a222a096c0cb061a1d7c342851308f611b423c86ef0eb60c543a8806107820f1c3ab87590fce1064134851709ee12fc4d785b7136a083a095c277024f035c1cb40cb854a1ad414f872105461bbc0658269024e04b409587d2824f09ec2b185c90ace04bc16e821081970c343af85170ea61d3434182a30dde0a7c39082a50d6a24fc296852f06a2126428581b9038606f4224894f0c161d6c3ac84f7097e09a41fd849b05be15744dc855f02fe049c09583d107a61a3c2ac80cb135d24fe32d88b98fa217342ae88b9038606f42adc55b12ca09da2adc0d90ab522e613d827501c22592305c43309da1a141f486d3072e27e407782f087f7175c2c085d30fb2174432e8269061a1d7c10186850d061d343a9851710de153c297849906a2126c202894f0eb613dc25f84d30a920d9c1e788130bba02941b9860b0ea20fec23c839f089e144c18b8301054a01dc19648458b66275a3f6c3e9121918d613484bf1015165e0e881e30e9d0ebe0fd829886db0dbc209430d861a1cda08ec3b3075e05f4066811c861b22e431a830d06da1d6415182a50dde1ad41e385970bd3035c431436d8eb20dbc3ab8909077227cc37782690e6e0a9435a818f14290c3631a88b90eb21fb41348737054a1ad40c7884511721d6431a8737054a1ad40c787510bd21fb4134839f0d061d343a9862111521d6c25f82df0ba2175c32e858109a613dc25f837506da0c3426d8429127e15223f6c9ff0c6917a631a8a2f0ea21d5c45c89090bd227ec18486350eb21a0c3a687530e6e0a9435a818f108a063c27c87ed074620bc26e89fd0a9212f445a8a1493fb281c33449fb8c6a22e43ac83bd13f917a62f487571172242431a850b13f628b4517c26913fd28b63ac86b5031e0b7c35a83bd0baa17642ca85b30c2e104c1b3832d00a604e406b873705461bbc10881b91391247e48f88fc94570c2c22d40838ae615bc0414a2981fa0e5a513c26d05bd28961ba855e944712fc4e2851d1025286e28e8a1a941b09a416f46358a2618d45064a2193ca134a31ac5130c6a287e236875a942b104c507ca070c3519960c882de8c6b0c6439b88b90a26283c3ac868508a20c5431a83f10fce242231ac3190d0a114418a84f7097e0dbc332854909b611ec3778269115e187c31a830b0c2e1d5c209818f1429199633386650c2e160420982dd09a528761c383949437147c4094a1189c21152507c8b90a2628445074a17886a13ba508c7590e6e28445098a17141928663318548942f0f1c50ac9cf0d69284e3428479062928462398751078e1ad408b89cf052f117c14b4a0f8eb21d5c1dc8a0d88f21d42505c2ff111d22d61ba88b4941313941d24a058faa11522f4c5110bd227fa2c9c5930265187e30f84d28bd317a439b48af86de134a412c82504ed1de63bc87088bd3281413488b90eb2063c4f288b90eb2063c13482df0baa16cc2f4850d08f211b43a8875b06de0f1c03084d3041e114c4574a078fa20b7a502c7d70d69187e30f84549407115431286210bd6198c1d184dd138922e62a588b90a1927be2a58510917322e44f78441112523562b388d49403139c2e149ff93e61bba4fec9fb0d6927ce15187369173152c45c853709d627cc1ca84430a1927ee152873693f30c1c01c844e93ef0f1c2cb49e186161fba309c06113c1165e0c7826900c20dbc09c85970b2a))) (q (ReplayFast.packedGroup 6 0x1cee16382848de71bcc39d4ac783c223ea562c3e91111246e1b0836307862afa379c36106c6246c3794ac38a4a0cec050809f05760b04166815b01a2004c100829895830c2c3c74abf8fce1e3a55ec263102523fe1b0836511fd2aee17e832895730a6c14145ed852a03342f64ab784be07041204ab584ca1fea495c4bf04a717c43d740bd817a094c4954ab383f60ebc09d829094cf13e43964a5f854a22b24bcc9790abd27ee29282ba839307cc0e447c78f8e17c24d4c7c504f52536292853a806f08ac164803709d60aea433c2690dd51d9e2a7850c8bef074425985f687b709a437e432f89560cba1bec1cf13f50cbe259801680a71bf437a86fb14e61bfa01bc867059222743b3403185460a94018846d129a22a401b87a0806311b4217883d08da10bc23280530a9e122422284af098a025c1be832f006201da029c46d085e21da01bc2b508da0abc39786fd04d21b0c3c981e9009e07ec02987ad135206e4397842f0d861e4c2b186e110ee14cc25784b1095214d427781e7007200dc00783db02dd26a621789a9089614cc25784a9060213bc52f82ea80a711b4217883d08da09a4217805305be174c3e189f880a7014c097c0d7024b0bf41ce4053837209a413d85c30b921f342ff85670caa082c0298125025e2acc1958447061212645588a66956706e44f882fd0f09158e06f81830ac52ac626b852c955f1f0c3ec887b04ed2ab616f827b04ea099c555c55f127b038c3474867859205542948866915714944b8853d095e255a425c8ab109624f2554c68f0a1d2a9e0e98288954b16dc1084aa38a52055415e448d891a249a550c5790b1a043a49fc93f0a5d2a7e1f28530921f07ec148490181ea2972386c1c3037a1562312c90f0325072621b81c9120109ae0aa870c822309ac31240118022044233cc0110cf1273621c89cc936309b44d84a35930628d24b2c35d12c922d61ab88b483030d6c0c049cb808a272a488c35b122104461508110942313ec5084a7789da29da4f0c51f13c1277e16489de93a30b9c4e849b38db626ca54ec2a1118929362388a4c953713d440a4a998546280a17cc42f05f105661c781588fd31c4c3f447758eaa1dd23b6c79b0ed929460278a509493149c524464b80a2192a18bc051062d0c5602883148ebb032c3ae4a978366080254ac26904192a4e2da8274952303e40ec8286946f28dc09040b7816e01ea15fc22f057d2a3e00f8584951b02ec03b4a8b85fa0e62544c36f063926ae13b827501c626aa2c9c3c10b2500a601480e4950f1c9c539872c950b0e1c3d24a83878e0ee436389cf0f4919e6009800b0cf12a061858a118bfe1f5450883a694ff07dc1104a7d820218ca4f5c47d088d0c4e08080ef0c45088623889ea817301441894079817201e41104a7b83ea0a4253cc61706d929de1ca8397007603341784a758932128c4a781d70e0d29ce25f87ee94e30e3c08c83b694df0dc42094a6d8592054c0b74a6b8a2e1522534c1cb03b20bba532c30714c9299e29684dd074d299644b8101138d298e1c580cd073526de4db83a694c3128c437411f81a2047a52fc39100292976162828494b7149416382bc94b3099438c4a5786220caa52ac397072a03c41754a4b858e1d720bcc18f1495047e0bc811e94a7038402b813894a3117c18a421d801a080205cc21d01720882527c5170c230fa43084a4d885e07740e682ed08cd1dc636e877081a710bc2368467128a118c0fd85270912124c277894f088e0b04069803d05dd280e23a85128fdf0c2c27c83b907ee280c26d84e10fdd05ce3cd84a9095e1db205ec1730179292e03083c70271292629285291331291e0e98282948b0054007810694871c1c0e086ec913f227c2844a4187c20fd420745c787d2037c1e485c6947f17d4305c3e30c1528f6106884b0a091f1e3e3886e9477191c2804a39830e289a51bc14d02ea052251ac4150162157a519c1870abd0f4e0b383d3029d28c63478a1e945f07dc516c2a10521287e06d82769433008c17a44d1936e0e8a25ec4bd09a128560df855a9427069c13a45198a32127c296425184da128412849ff870e04741cb49fd82060e5a4fdc2cf0bcd25a626f852c8197032c39b496381ee0e723f9c47b0a2519961ef860b8a3614ba287c52f0a5a0d441ef85f487e70644409430d84ce19920c0c3f31025032e065818110321c820c0c1810dde0a8c2874181861a1d7c28b80cb0fae1ad4341874d0ea6182c134875100c2143440b875b097e202c250849b0fe61d5c1c381810b62170c2e88211133a15740e1855a8fe713dc25f82690782278431289b912221fca477c0df030623bc13d492184f609d4070868e908b1a3c06c82768c17032c466450f819614421fdc2a308f6143a0c0c65d0eb613dc186875f0a2e12fc2a48a13124104b632a886e81970c343af860b0a2e04b435a80cb0d061d343a9896913f61d441fd82a3053e1bbc0c0872087f727ec3a889690c160c343af8517025a1ad4065874d0ea6144c23d86ef04d201841fd872112c60a4432d81e9135e14bc437820f094221141f643fb8c1627ec3a8830d0ebe11ec37789690a2e04b435a80cb0d061d343a9818187f6196c4d7852f10de12844dc881307da175406f859503010fee2db85690fa20fec09686b501961a0c3a6875304d201842ae89f1133a) (q (ReplayFast.packedGroup 6 0xf1c27c84f709ae15163d189410f0d135e295840513d90d960c784f909ee135c26c8713037209a42a283650fb60b7c24c85d30f8609dc06b894f0e81151638981b909ee13c43d788990f121514050436589f213dc1b287a30e820e1c06b87b713ee1e1a1b2c71309f213dc1a9c1c1037211b4217894f08960d4c1b284b109521fa43aac5230fd50d961af836501ae27da3a0c8630f451c4e0c78269081f13644b782de86cb1e9c3d8874b11521e2a1b1c40f0692104a1afc8630f4d0cf621b84ed108e013453b403380661e6c1b285f080670cf43cf835f06c600cc3c9854b083500ce0198ad686c311d4156851280670d840198a730f0211fc3a086dd8546144a1b0c36106c62afa1b2c3650f3600cc36e82a30e811b761b2879b0a2611ec019451d85a6147235fc2cb10d10d9635f87550eca0cf43cf86450b0219243e887810dba14f44c084990e26099426784bf06ca1e5a36ec33d0f3e0b3416586dd0e26099416f89e902fe24ca3b2c33d15961e7a395c30b15111be60c88a268de70424147436580660d841b2842f08e2118a35fc03306c20d7c23e8aba8d2312643e3403380661be22d3c4f10f9514be25f851f84ca20621fcc4f30f950d5618583a2867b1d041fc879700661be419e886f0caa200428f433d80661be4250849b067a0d5428fc9350a3d0d5628b87650d220d5431e86490c7e19743e887d912ea0b7c29783cf04a10fee1ef8250867b14ac01986f90eca1a441aa817f067a1e4c2a7819107f6204c3cd83df0de6222219ec0330df20cf428fc79b08430a8c3f943f980661be41b08a7e867b14ac1af836309fa1534211409f89422a7a019c269013e145c019879b0a561d94348835506be0d8c278854d0a021f2c324863f0942126c3e887d905be14bc0bf84210f260f7c1f9433b89420fac2984337894614b204fc79f00661e6c3a0809f12360fe4134835f06c623740bf841c813f00cc3cd809f0be1034607e8acc813f19142c086490b9a1f4419e833b066e1dd4292851f057a0fe4202826905be027c057883509a9027e35f833b0eca1a441aa809f0abe15e42ba85a7032605740ad80c101a20a4c14e872b0e1a26ac32bc93d04f5147e19e833b066e1dd4019879b09e209a43b2869106aa0b1c16682cb0e561dc438981c10a0219243e885cd05be09ec3f081871555147607a8acc87f300cc3cd86f30f260cec19e83370eea0fe4019879b04d20cec19e8337059a23843b843f980660cf419d83370eea02662a8894c80ab023c079817080671d041b083630fce1e3c32b805504060fe43c0840506c202641af851f006621321fcc05507ee195c35f83bd014107fe292853c8143063c1348a0f06d9015605080550f26152c3cf851700aa1e4c2a5879f04d214740ae876506aa0d7c1b1841d02fe0b7c2e885d30cba1f644d7886f06a223fc3cb897507f20fb2050c65704060d8404c835f11fe1e5c050879314e6147c0ff87808143028439586570d7e01543b2869106aa152c3cf8517127d1a5616a853c8caf0a9402a86570f3e152c289851f0f25195e295851d00aa0d7c1b1854f033a107228fc8ff08f21e5c53987808a3b195c31087cd01421cac28f81c311fe1e5c134833706760cf43b8851d0f3e1d943488355097e13dc3a0880b0936128434a86bf0fea037c2e982770fb21a3c51f469591fe1e5c15282910a260a4c0f48479022e116c56087808caf09a419b833b067a1dc41af83630cad147e134833706760cf43b8835f06c6147c32bc5d505be05fc0c5892e8a3f0284395833706760cf43b882690ac61afc2d98a9503d223443a0451d95ae015419b833b067a1dc42a58793031609a416f85d70b02174432e87650d220d841b184bf09a61f9c3c789c50a3a147c45a40a181421a5432b879e8d2b23fc3cb80a104d21a5419d833d066e1d5416282c30ee21c4c25188090fea1afc407c0fd0556203c1438811104f074c0f285ed87160bba050c203014223fc3a0829f128e291c14281e5040217b2130c4bf04c22066251880a8caf0b1c3aa405580aa1cac40c87408c5b06e43e941ff8652195c1808076815b06cc0ff405595ae12fc228874104d213f4101833b01420cf419b875d015a1e7c5248ac3152e0a4415286bf00aa133c24c853905960b3438987710382158a02ac74109fa1d74050820315ae1144056879f15862a5c14882a50d7e088c19b8a4904d21a441aa86370b8216dc316882700aa0fd438981c1047e26e42b180829373129455b482780b62b52316c2690422070438983f58596209a056c74115ae13dc25f82690eca1a441aa880b0942126c05683f509a618dc31687d10b6e26e410786bf03d223421fac3f506e623343c043f584d22b5c05684bf1016126c250851709ee1d94348835506be0d8c4098a210a920fd420d879294431a441aa85790b4e09a43b286690cc21f442e685b70fb20b7c108899d0a5e182c20581c30ab6064a056c4bf1016126c250851709ee1d94348835506be0d8c05688130c5a134c51089750cd219843e887d905be14bc0bf840b08421e4a510c7650d220d841b18911157d18b628b862b0c5a19743ec8549079e14ba056c0a9015a288256bc8ff0f2d2b563eb86be91ff11b447f4ad382120ea2019c329006601da568c29d050d2b3e0e0827a959b0a741424acb8a4a1d52564c0b11025) (ReplayFast.packedGroup 6 0x213a29cc0150c751366165853889af113425984ab11261db220cc1fb08cd0ed60f8885881130774044803e86c31a4c47e407380e6066c0a6414b84d222ba018c14b0e92106401886b306c2106423686ed08320ed415180310d6627d43a5826912861cf448d82690e7e1ce433f84d904ea135c3e6805f10c6195407b886f135e1b44250860b1025106627b8746876b11b41da41ff893207fa1dac2a30a1a153c21780cb0a4a242a151c4f90e85052e018854302961b1c27b84f905421ebc3d281f71159085e0fb828e8297247c47b864b1532045c151857f0dba144418a83b50832297c10b814a923f0a8c32588f7022e1a14289847508fe0c5247bc0310546280c48f464b85461fc4497456791ee082a2a1c64b0e0224fc3d98567037209a427b87af085e13e43d283870a861d744058499051a11322b3c0310d8e13e43d281170acd24fe01886c709f21e9408b8567127b070438d84b106be1d722b3c26909b209d42e4856713251e6e1f4839701ee1b92325c64b0f36233c49e445f88be144a49ec635125d1e6e0188635123d192e3cd8031054a1ab448f86c9102e0a94285864a923706e44a784990a86202a325c031085e09a427c86c1070e1ad42a1880b09de126429485270c951e6e48d89ef123600c4152879b123d246e48d87d70062247c48d881688bf273c22f8a5e926702340a8491b923600c431a891f125e045c4a583150d0924be27b84f90f45247e27b86c49237153c01882a509f21b0427b86c50a160e1c21784ef0a42148c299864b91fa21522d4c5a90c651196235864b08c9068e0778a7c82eb12a422640b582da05bc0ba80b50345194e16682bc867b0cf4329490f91fa2872485c38709dd23fe00a800f002e00620f3c00f03cd23f6183830311a30d1445ac015002e0baa454c015002e003c30c4885886613ba42ec3030966113a426c2ff05d520d60238978904b0334083481984d22372404c569021204da3e0c2ff07391e7e00b85f28f2f0c0c1cd479385aa26023c7c04d00a20eca3c0c1e9051d1dd617983248ec709944b04741873a110429b40bd838a2852019c03301790cbe019832e806f00cc01b471380662912342c033123d003e019800e802b00cc00a40118066004200bc033002d16d6019885c891f00cc47e415180660542051c0330145105e01987c085f710bc224406f80de0bec52b438d82020d96182839c86a700cc4898763001e2612017c02f073900c6278803109f22a143ae84f109ee1ebc1ca828d885e0c0c27785270a521db203cc47100f109e6166894c84d70e5401d839680f310bc526889700f1096612c84c4806313dc27c803104f2136443180d704d61d1c37684750a1a0a342a5874b14ea0d4a146c4f70e8e0e1c27887750a9d09ae27b803104d60a321a9c2770fba21ba135c35309ee13e4018827910c60e1c1ca803b01ae136423685130a1a1b742a58703060610bc13582770f9a1954277886f0932128c4a786e903a20bb408c83b107fa25ec29386ee86a713dc018835305190d7e16581fe86a711b427b84f9006209e41c3850d0dba153c21788030ddd0cb6151857e851b108437f42798df61e8c54c874284d720341468466825b013c2334127871a09aa018c4f909e200c43d2838704f2049c0964279870e0184389412d89b209dc2e588bb09e200c43a48123040609cc15a812d11b604c2096c4f909e200c43d287490246080c13982b509ee1ebc0c186e5070e28741cb830701de1e02018c03306a613e427b84f100620c6409687a30e8e1ea418a8387112a203402681190e82287401d830305d610cc00b84ef0a4e1d72096c46d00620c6413c812d0b921f342b3865510de1264342894e825b10bc27c84d904ea09dc3f081b901ae253c43180b90e2a12ac4a2403189f213dc2a2827909f200c43c1806b88e610bc4fc88770f9a1264096403180660d4c0188279040613c4091827309b20cb403583650db2218c06b80ef020209dc2f987cd0caa21bc3ae84a3006e1c3a196c2af0c6901ae239850d08e6144c4de832d08e601aa196c033062222542398469110a119c247804d086e0bc400782fb06f20ca2035c033062225244de804f03f607f4146898512160ffc20b80a300d60cb2018c7450f0a18d4018881684f30d4c27c84f709e216d435487b30f5a1e9c3d8874b06ca1b9c3c7835f04f21e2c3ae831101a50d7e06b835e8f1f1ecc0dc81c10e3a253c25584b313320ff41c6826b0eb916d61a984f909ee1e3c2da87a90a961e4c466878704f20d940e086e30e320b54258853e8f27035c3a045b58f2628743cb427989b209e42da89f08f2f0d4c27c87968f270d4c27c87930f2f1e6c3d0479386a6080c09182730f261d1415789ee8f270d4c3c987970f37152c40b4797870e218c01d8019086e13bc29287588f270d4c3c9886306ca03bc3704793871e04641d9854b0a1a117c14c478f840613e427b84f1024609cc3d787a5056a1d245428863072a16a401d82b50f03243c31944d789b22a4c108436589b2037c41287f486a713c427b8365078e135c1a987b70f0e1e2c3bac75d0ee31494207c42f09dd0d4e27884f709f210141b283c709ae1dc40c783870f4609a41a9840e8ee31ebc3d28749150a1e24188833d0fce25443b2c3d709dd135e1b283c709f213c426b8a850e271edc3c444d786ca)))) (q (q (ReplayFast.packedGroup 6 0x2c0c3e886cf15821c1201fc03f0dee1bc4339814501ae04ec07b80fb01d61b2c30183630df60e1c43e88030e060fa4557863f0a0121f60da8298828b00fc33986f10dee0514365836310c61bea3dec7ed123a193a1b1c18b07ee0eec54d85db0c7a191c32e861708260d8c3de887c828b00fc33986f10dee2aec38188a5028a1bea452c3f707762a6c444863d0c92191c1f283df0cba1f4430b8a6b0982204c0c882df0162104a0a2c45112820512400c655100224d201fc9350c9218fc3e885cd0fb200fc06b813b01ee04fc518827704f61b5433786db04de09c40e18557061a15d209fc451126a19242e680f70fa2035c13d81c1027e062c53782770e220b7c385867704e22b5a102c9350c92173413d863d0cba1f5445284df09c609c44be88e104ce081422c804905ca26b209fc52513721b3201fc9350c7e1f6432485cd0fa218f42ff829d0246291408481170226045409f8aff007e28c436a866f0dbe0fdc1dd808b94420e9201fc04d126a19242e687d10a4a2c241dd87bb15861b7c3c686970ed60b2c494887903162ab44c280a30372022c17f803e9613042449a86470c2e19242e6863d0cba17fc56c82e707ee2b2c1d483a506b213741c08383138a13045108a0f03160d8c2fa4aff926a19242db85cd0246057455d8aff07761dac5478b07860a1c5257fc15d126a19242db85cd0c7a17fc09182e7151e0c1457e4a8f84be07043f0821104f609bc1388043151d291649a863f0fb219242e687d10c7a197457f8a4514621b9c10e8ae10dbd28c60c582df04ce1fb43ce877b0d4e2ab42af81c31462283a10ec9350c7a08744064a4595fe24d432487d10b6e18a45808b0314892c160c58a0c960711445374a4595861b3433b87110e160eec5224b0188a220341c38a8b06292bfe55d8903860a24d432487d10b6e18a44818afc8c53097c0e08a7d0c52084257ec9350c7a197438e871515c30fdc5704903926a19242db87d11206159e12f81c114fa159c314c17f0c51240e49a863d0cba1c741c3890315c12bee567870894df1494537421d86120872537c2cb0365123e52482bc843b12fc14c87d50b2d051608b8315091e027404a8195028a0a6410e807a9447115426984db08520dcc1b589ab922225d20ecc1cb03b20062307c0f30c1d239e2a38597051d1e062ab85ad03d5183e07380188b13072c0ec861c852f17fc3ea83a309c21e0422c418994e61e22086c1c50ab102061fb830b0102199c2f5861707520e8c0c482968103062c1fb830b0c1e0ea441783a309ba0e0c4e2810d098216242c6859d0bba15e40a783e701020d8c0b285a10c35183e0c583f70bfe183c520818906c6288a014ca7902ba00a439887270e5a0c2c27f8907075100a6281863d0c9218fc2ff865d0fa21f6417380290d3e1e544d587b08053140c31e85ff05ce191c30b863f0fb2197453783a50752139426e838306b20c2c2a4878b0982143c47388c30b0e00a2537c78d0f4e1a5c3c1888914d60f941ef84c1102606445374adb8a0618f448ec65d12e9086e3b586970cae06e410d81e903e2115c30e842b12392b26543873094f32b243c386e30316140c53c86469593140c31e86470bfe197430b82e715f22b2c1d283a909ba0e041ac8adb0a92062c26085db08260d8c5644af98f061b7c0c5818915f121f60588a1b10fa204a57cc36313061a5c36f8a1b0ac229042a484c10669032606483a495ef0bbc3264af594f6028a243c919090e028a579c9010d952bc656682c70ddd2bbe12f870889b3149426c4aed85760a44575c257152d2ba6117849695cf12fc0a54ae584ce189214bc383052e157a571c50f0b16032256ec5030c7a17fc32e815d02462b745708909060b0b241824ae18a2e25d256ec2e70f4e2b743c542e785ca0b9c3b583f707452b761fb8adc87e714641f98a7c95bf097c0e08a7d042208060548624836706cc1004add861628841d14adb8dc60c2c36c4ad98a1219242e6872d0d2e1e343b586df13ea238456bca0f142d2b5612f88e09597011402483a895871b7c5608714948b062c16f826714892b060c58a7c957f0b344344abb859a026255bc26305bd2aae258899e83670a640d982ba84030a6415d825704012aa6305851914fa0cd40c38560953f2b3454cc2c70eb12a4e28b83f70c23062c3084a7d84be0b7a53bc29d120129d614e829294cf0a744674a5f92021d6252bc63d09fd291628186490b9a27d4507855e831306245374a3f819215e42c64a218a0619242e684e50706229413a81c3037a161250bc2670abd283e386865693eb09c406d88a493730b2c4c049ab911221bc4bdc97b14d50326061810d01922292187c359061d266613285da8caf195c13a4993831620624bdc3df07ca22b624188ac860b03dc4388037011a013c0a884eb0a4e14a41cd82eb060a003a027c04d009d25be28186490b821734292825f0382176c13d817f01ae0aec111823f00fa05c229fc5510a7d013e027829892cf062c52749498a322aa24a1c1c104be0b7c0c8855f0d1e09d43e6865514c121c60898870927f097c4b3491f83fa0a6248dc521142d106621b841891ef03c40828984910300c45334063864222040314539801e005c29c48ad8df2204a447c34506a500c6278803090b30c1c447484f860e192e0f1844c89f313e43d3454383ae) (q (ReplayFast.packedGroup 6 0xb7c13387530d061d3439080810abd087631e865d0bfe026c09186d310c61c8410e875f0a2e25f4341874d12121d5c1dd8a21064e0d8e51f83a4843b026c31e88630e4219242ff887d12121d5c1dd821c864f099c0c885da8137026c2f8829d119e1cec324863f0c8e1f443ec8617064e062c1b183f707761f8c53e828506cb0b0c38e436382ba264a193c63f0fb219243e8829d119e1cec19383bb050a240416186e70d9a222453e851907be0f940c889b2864f0a7448086de813700fc04d850103160d4c470832686a718fc3ec83530fda1cd21a9c63f0fb219242e687d114610c9e3248327040b17343e8815b040a09363c686970ed606d2102c117053220341c384611005056e2e687d10d3e1dcc3ca81b481371404091863d0c9218fc2ff865d0fb209341cf83f707762b2c17382050d9e1b6c10e809b06c61b9a04dc6cd059614941cb838907160c140ad809b12520d4c1b2860c860b0b2c29282bc843b173410e4205849a0e7c31e85ff07760b9c1fb8acb0c7e1f6432487d10cba2aec1f983050e6a1ca4382886f040a24321f9c30507760fdc2e6812307e6087610e87e1021228221f9c39f07760b9c1fb8acb0e3a1c441b1c51710de29ac510848315c60e92126c24d10c61b7a193c8630e59093655d863f0fb219243e888630f1a1a5c3b587a710de24341ef835107e62c1a10ec5b70fa2159a102c3df06a20fca01fc03f0eb200fc3d582050dfa087407e872e843b1a6c3b78791024624d432487d10b9a16dc0da86e115be183c01b8716840b1d6437e869b0ede1e44102872f053a1cec3d685170a02192431f87d10fb229dc37087cb121a0d44554871705860a12102c69b0ede1e4409189350c9218fc3e885cd0b6e1f640da86e115be1c5c01982050f5900ce164869d10de126404681510a4e14a447f809102de05c415b803304990816164869d0a4a24ca0dac0730103283c1388a1e80e728cc50b82de807f01cc3ae8073007e020406b80fd01ee233c369875707761bbc1028720810301cc10e8073007e218c040851d050a0b4437786d303161d5c1dd8aef11b90206522872080e701cc06b80fd01ee03ec07580810f321ddc35187010c521cca040c07301ee03f401f8081119e04fc1dd8903109904fe4008992811714a4277408180e603f407580fb01ee035c01f8081036a022c37b86f10ce60d8a045c07301ae03f407b80fb01d600fc04081b507761494284863d0c9217fc3e882e70116062c1028a7d0c4617ac382408b87760fdc284863d0bfe2b2c09186cf011604fa0dac5250df61cb436f861d031624fc2f587148103149408b8387052a24644c281b5100501ce01f807301020c9c3d94871894614c2193c517119e1e941fb83270f7b1ef437243278e02145c46787a507ee0c9c0bf819b0f361c6c53e891d0ba11e6e3528870864f051c084832715c1020601f88cf010201ce01f88cf0f3601cc37d884d8e0619cc37886f7114901ce4678073050a2404161884d07761b7c38a89930316196c3e88a7c909b142431e86490c7e191c2ff87d10fb2185c173899307ee2b2c426818b0fc629f438e49938f4e1fb436f4073919e24d4324863f0fa217343ec807312060eec3968a310dbd240e49a863d0bfe0b9c56c83f71596240c49a863f0fb219242e687d11462213637386db114901ce49a86490b6e1734467812302ba21341dd87bb0ed61cb40398a8f0e2a2464438c21f02a1213649a863d0bfe233c173884d07ee2b2c43889038e6a1ca44524871926a18f42ff88cf109a0fdc56582e702ba048c481808b8212022a426c9350c7a17fc173887102ba19242db85cd02461a5c3968903151e013457e839d006e213456e479b807e233c3cd86f70de219cc55d86fb06c70d8c365479b807e1494467879b077624d432487d115761afc561479b807e1cec55d879b13261b3a3cdc73b0a1218f42ff88cf15b20fdc56582e70c8e185c3cd818b13060d8a3cdc73b0a1218f42ff88cf15b20fdc56582e70246288446d83a48e9f0b1c141413b94960a1201fc03f0eba00fc14e87330e021a8c3bb87990276035c07b80fb01d618a63728633031618a43d987ed0cb61f442e682df04f609dc13389948c531ccc06b893f0e3614942f5c2cb12510c9e1fb86610cce1f642f5890d073a0bf43cd878906fe0c2c1d5413b807e218c09d87a4804b0094122413b873a0bf40c4408182462aec37287a508a20c5c0408a830275020635187770f32020409dc1250f1100fe14e803f0c5204ec39086ef01ae24d4324863f0fa217343ec80f701f603ac3a786d30ea61a0c3a68afb04f628c41b1820503721d5c1e28433155612c4224880d064e1d42314c03f053a1c8401f8629043b24d45378117043929be31e865d0ebe145c4be86830e9a22943ab4629807e18a408b8a458dde24d432485cd0b6e2914091815d10fa1d345474629807e1bbc01f89350c921f442db862910fa218c522c6d30ea61a0c3a683630ead21f63848145843e0b54434403f853a00fc3758145027603dc07d80eb0d9e188c43e8735135b24d431f87d90fd921f60c5887d0e5a23861dd881890fb14941c3887d09dd051614e803f028a042408b872d07ee0eec284863d0bfe0e941bf8396828b0a7401f87290e4619ec0a28735160222943964145853a00fc37588630e5a0eec28486491576) (ReplayFast.packedGroup 6 0x9439b8525058e21a21b1c03f004a0e1c514871e807f0094426803f0dda048c3a4867f0e7e21c43a187b5064e0dfc1fb8a9b06c618f201fc0250dda213401287490cfe1ce439f87430f6a2a6c32482050e6e1b44166803f12de1c1a438c67f0e721cfc3a5821d13aa1b42426c0250dda009443287490cfe1ce439f86d1104708140644145897e0512400c1af0c610afe0a982bf002903d607a82ab14b9092e0e7824a8fc7074c0f286328f7b074c0f286188f770aac39d457b83a615ea1b1c5ff06c51e6e43489710e8313ac291869d91fa0e6a342c0250e89096e2338463035a096a326c0af0c4918a60f280188c37186c3a144d98962136230dc74714e61cf2307c1df0511180e0a989dd09d603522fcc1e503a6180a2bdc1e50c61072e13782710b0906261148a96805310bc0fd81d1036e11ac113822d09890096012802901d30a840e580e90311072e036804b01fa0a1c0e585ed072d132e19082978af619120c4c0fd02920a1c548804d039629a432641458faa197422b84db12e903a60748113029100a6012802905421fca014c025145e00a43d58025028a232418b824d0f7505163d487ab004a0a8446487a1062e04fc1268784827f0a5c185887f0c7a04fc0848547142104fe31e87d511cd00a60a28025054200a43f887b30a2e1ebc46487a507ee1ef407b86a5054204fc0a680710b6904fe46381150d4a0a842fc4029804a28bc0a280250312183c01483bb027e1e8a014c1230c360fdc2658075118e042401444cb8c360fdc314887f0c7a17fc32386170c92173432e82a1118e04241d284e509ba09dc4e280d7029a05fc2ed84cb082518a636789670e69186e3d38ac50dbd183e01282a11232231c08a860f00e22bd2307c8c7022a03dc150814d0bf3066c57a43b5904603ec1764145804a28bc0a2424d80ea086e17e847d065506264648024828b00941508919049a0514464831700ea0a8423e83b506560c0404d883a828b00941508919062a051410d82a10bf206243d745f987ee1eec2fc421b85421e9439687830f461e3434b876b0dbe1eec4f489f510fe097431e86490c8e1f5432e85cd0c2e2be42a385b50526029403881130436157a2fcc8db14f10a5e43f830b052e18f2126c55101ee258c1cb821f071214dc25488fc82b7087c3a0402582b6009415288f882b700942b38025054a144c23c815b0e5e0094152824d0f4218d43c286fd054a1ea425f830b0eb2163438b85eb83820a440f48a950b7717e422d458d8a4a26e2126c025054a0934289415b804a056c2b3c2a50a3b246407e8287073a0e5c01e838b11be0bba1f9c9bf128d0a5e2ff8ad3052d056e01287d702b6153a1a9c37f0745056e1f9815b004a0a94289835308f2014a0adc02506a6056c1f9c88b00490db632b855e82b7056c15285130e6211e4543428f85961c120adc2a50a2611e4152851306da032c1f9815b0f0e1a343bf86d90ec209a425f818b05be174c2eb87c30b02020451284d282b70fdc1dc8a730dc6062c0ad828e87e7149416683f288c31b8c53986d887e7258c220853c86db0a943d1878304d212fc065814b0a4a18dc3e882df03162bb416686de851f186c1b6424d854a045c1268a51051d0d4e15288ce849b0a940a2c1170d0900ce2e687d1049a1b7a012c0250dfa1eac019829d028a1eb428080fd050e1a6c3b787910c9218fc3e887d914be243437083eb072e0e74554838b007a1c5c0e78018828b03f454f409b82260a4a019c0250f561cbc04d87ad0a021bf434d876f0f22048c324863f0fa217342db87d9036a1b8407b875900662b7c38b409b804a1eac39785010dfa1a6c3b787910c921f442e681b50dc203dc3ac821f157d00fe07b8144804b00fc04d87af004a0a7407e828705260a4408981fb0c6600f41ce408d8ba61f64438402581361c0435187770f321ccc01286e5043a1ecc046875c843b1fb432d82058fa217340da408d8e66062c50685d30f86149435187770f32020403f86bf0e3501fe2dd87c30b7a097c0e087e10abe09bc03f8244804b1ccc3ae815d02462aec3d980250e3603dc164808d0f35009635187770f32081400085d30baa1f0c2d98a8e8003070412f8a7d032215d42dc80010cb62982000c0010b9a1704012827a840b070428b89430ba61f0c3ec894904e9026e102803f0dfe026c07d80eb1566180a102c09b01fa026c01f82050a0219241a987d10b9a03dc07d80eb08c20fca102c501040a026c32487d10b9a1c843a986830e9a03dc0da86d2840b140410e809b007e18f432486470bfe1f442e6861701ee03ec07583f3040a2acc31142058fa2173407b83f3040a0fdc1dd8acb05ce14740c589830369147607580fb01ee1186559860c840b081436f43f38d3e1dcc3ca8731036a1b8a10ec09b007e0e7c08b80f701f603ac406838705da0874559875a843b200c21b87310dc60814064c6490a01026e04d80c9053a233c37d83bb053a2bc438185030c7e1f6437787ed15e5032604d86730de21bdc43186fb07ee2a6c31e86490c7e19743e887d901921c0c437897b1219032604d86eb10c61bec54d86470c2e19243e8863d0bfe0eec37783f70ce61bdc0918abb0d96062c20982df016215e41cb858d06fe032204dc50101360a741ce8287072e00f41c5891903a62bda04dc6490b9a1f4404d821d0316))) (q (ReplayFast.packedGroup 6 0xe1613482050fe6196c305886f070a12640c3805f0c5a253a288c2690d8a12fc288880b10d71aec407c499103d144636282030d7a1adc33584bf0a3e1ad435787f30d5600dc28882ab072d1fce134880b0936128410286370cb6134c30583731025144616484eb009a08ba0c4c6b30a5614442a786b10062144c10186bd0d6e19ac35a8291052607a431a84790d8a0c5435d84bf0a5e1abc3f986c1023e0c2c0c4845b0592189c10286aa8fe70e1c44a811910c6243c1358915020d04b609680d28acf0b2448a851d954614e2155c0ef020218ea074c0e905561b1c14e874885570a7c15586b281d3147407480fd050e18e42bd451d81d21aca09dc10310d503a609d851d0ace03a438045678ace147609d86c70fe61ab209dc51d101e250c3d980fd0275250e2b3880f8a3a1b1c06586c88f770414078863a8a3b147440780fd0f760a1a407c919101d147628e86c70c6a1b123ddc09b0fc5147628e87ba927f03e40f282869267080410844598092011c22c491f83ee0a62063c0c70add085e14d8216923b054c30c49098c92060c503480183aa23ea39dc73714b61494163874f0e760aec01c80cf100115f62be86489207003c00b89849203149455181b312e21db2422c84511f5150e238854291170d5c44540a1858e27ea021c3c701410076021801c88bf0a9422f464d83a22aaa02ac2c900a908a616482288b6b0a842da403f89f600fa0a2c3570c99029e27b8144803b029c00e48ed806227d2208c4fb15010226166841080d301a4044406f88ee01ba187c049061d092e161824a857f0b2415f46538a4a194a40fc479103d17de21985f684af00c428040ad84ae02b22a1c42f0a850a3e163828e80ab277449480550c611ed613882768bf7010c023867304d2083a1bbc5730bf612fc3da84cf09a60d2c1bb48e1830e0b7a0b0c5cd0b42195c13b8161004e1a3a2eec499099d0bee23882fa882f09bc4704229806e1a9415d89dd045218cc20b808f02e108060218200872317741c882de91cf12cc255893a91c7147c38348e18d1e156c4d18a2691b724dc35948d5897e0c6a469c4af0fd11e7e00a800f0f3d23064a687368573077c47d418985222bb415c85270312276a456c99d133522ae2ca85b312b922960218047041d223e236842f131e253a02dc18d0aba016c2ea85950b6625b4098488b84d2084402d806111c5201e4be8807131116ee0248043008e16ec10742bf857e149c00a45998b3204ca076c947080e237c07643f38ae21b3416283f290fb09a453081c1154a196a2e4c25f038209ec14888d50b9121c604d86428f7709a425f86b50f76202a2d4c8c50b5121363d789c30f0d21160ef81cf0c65209e4f786350f611f6e18488c085d30b9417484548f7715c425186ae8f6b0c2c25f89e109a6133c22a834b06e610a44094779819e0b0234ec6ef058a1b2a2fcc1db0bf116d648c85b500e206840a6436586ca1d7c168870886cb0b1c1b24391831a15d205ac153016a29b406a809109d60e4415f46858c2e260a2b8c2c303c20a0a2b7c04515410e3e1c78119076114ee3a280cb819614941638a5b0576101c067829f128e246401c81af1309134614d8284803b007404144bd8aa214ec2928778846f247c11b4407853e0a121c2c4a112c906ce257853c809b01340d942678a322af2059c68f070a139a043c517031e248413d85710abe03842ae826700b617442e985d70fb619743ec890d0a1e0f9428c8483010e152420380b288eb09a40e189610fb6174c24d87c30fb2143c422870c821f001408744118a4a104401b89150ca60554447446188621122208c4b50a79008605580210ab50f8605e892086c712c429f434d89d614a4293869c84770bf411d8898855b0bf4144823b904e0e6210ec0fb103901fe23a843700fd0096012868483b30764145417590520062058c43102e90096000802511da02c42a740258162009411d87490f6a087211dc02501621d2c3a488650da21f243f6421d8cfe1ce439f874b0e921d0c28b88890a060f941ef863d0c9218fc32e87d10fb22714456886e82cb118436f40b1800202c4071c2ad0fe502c60128749016205943a18a9b0e6e192416682cb0da21c1c0c580e282cb2194368818b0e6e0b2c38380f58192038e3e888d28163009404c8736810b105451a80b10cae15e42b9859f0ade053c0b1816501c60d3411d8084811b01b40a4407f83e6119a000c02500021d1201fc3b906161342000c0250dda01fc01f8025000203d43a5871f0da203f4155818b07d21cdc14282c30e0e097c04682de81eb000401f80250e3e03d439b400180fe0094000867f0e721cfc3a5821d0da1000603f80250e6e1d2c28b83630e0e00042e983378fb20cda1b1c68101ee0e5c117c037059213ac1c4838b05de0aec1c6822f001d000639f87390cfe1c1c000894280ff0094376803f004a01fc065871f01fa1eea03fc363004a1d0c1fb8737109a1b440c58a0d0ba6175c2ec85810c2e09a43e1818b0e6e149439f87390cfe02042af807f06ea1c1c20882cb07c20f9c29e85f5093212f2426c9d5059a0e24455461181fa218a1b1c02506c515ae21b880286c71cdc292838710b2218c07588850c6100fe012803f06c621343a4874b0e861c7c3da851707ee03f430886d10e6e0b14144856b0af5213601f80250e3e) (q (ReplayFast.packedGroup 6 0x584085814e84c312fc018851704d21fd42ae85bb100e202c36a84a1093622e4409865b0cd224341e7897481a7034c3ae826108f61b7438f42a9871613ba130c47b0dba0aa44f186350e8e12fc47140d38eba00a4069871f04c21bb4236842f0a5e0dcc383452f83c22b1c225839307e71884277437388a2128c134873d0e7e19fc03083f30da2060c3fa87d30baa175c0dd85b30b02083c26a837312f10fce4fe82c50bce0e2c2bd42618dda03b438382c3158e04140788631125217dc293852912ad03b6130874681a700a4076867d0dd6219c31083f3085e13bc1c380b901a50fce39380610cfa145c18a87310a5e1c1430a86cf03061fd42e885d50cba16542d9897513420fc41e087e70e5903b614f86350ae21f7c4da829f0ae200a40768061109a098438740ed853e09a410785b30baa1fd41f9826101da0b1437147df8dfe14bc37446298e5e1b8414f82c50fbe251c523862887e70a7c1f947dd92421c3406c893080e7060c06f88ef109204e40e180728f8304040b845cb8c2a1d720bcc3c7031e01842e587cd117617540bc81370aba1a1606c856e8ccf145c4be87910cce063c34244e58bea204c347855900ba0364424437186e2204a035c031027221242c884e50bfe1f5403583a28b27272c2af868f0b25010e1fb804280e7165434785d500e5185611786148cc703bc08080188cb3262c4aa8aca8c2b00dc2a3460184d629522dac82f07be1802209c4130c2a0c8a2a3c397072a09ac07782ea870b0b1447242d78ed62a4c3b742a5878e0f043d040e9879e0e041d140e3806224843478a00805300a407181b900aa1b1c35280e90e02087617e847d107a08744e440e98052038c0dc80550d8e03a439986a503820bf438d862d103a135a014c055005216d4380402980aa03a43998029127a038a014c02900aa16d2014c75d00aa1c043d9874900aa03a439980e303821c6c3c486c70f321a8c3bb862d0c720e1431980b9006e00a437287af097e1fca071c0550e92038c02a85470d8d038e02a86c701d20a9431c80e3088618cc17e87b70866258c32684eb071205cc29e844d0cb20b5a221c0fb0f81038e02a870101d21ccc01886c70eba09a431c862d0c660e1405c84430f4a1e2407186270c6e1924334866288872acc0fd841910620e7422189cd11f918b6183862c8cc71a8c3bb87af12560c2c51140e381d20154380873300621b1c01284050f321a8c3bb87d1040a038c5728a0c854b01543a482a50cc6015436387d7849a0a8446487f1062d198e15280550d8e198c372867581ee0492331c0e900aa1c0415287b30e661b1c3cc86a30eee0574102865b10de126417e87b70c720e7427684eb0eba03ec22686330cb306b40d788a1053118b607d839c854b015415285b58d8e1d242a3c0e90e6600c401286390b6a03ec54e863288bf12fc22a42a580aa0a943c44385870e273c50e828d851a0c5201ec03d05d50a963ae805501d21c043d987330d8e00c401284050f321a8c3bb826901c6196c43789af14c2128438d8621054a1b9407b8228854b182c409805f030e1f4a071c7d10b6e081449982de80d7151c22a405580d6038c074806b00aa0a94376845f006200941c2854b102e1d1a1c2c45f070a1d2c40f84990e8e21bc3ee89f8870b1d2c1c2839f01721d1c236842f128a118c12d84c38912253a1c2c73f0e86218c39c867f0e8e03dc36883850e790a9622f8031004a1f5c152894b0a26152c41386350f0e1e5437f89190eba18842618aed0e320b6c0ae801c80ab03a4035845f0062009402a854b0fae14ce29986ec8bd7152c4664533897e09a43ae84d90a4a290c29b8499095e12a426789570c6e20c428ec5cd13e50156074806b08be0154381874b0d521144152894b0a260c543c589cf097e1e9c185875d0a3a130c38e451d806217aa02ac06b00aa1bb433a8451054a144c25f851f0dd2130c377405581d201ac22f851d00621cfc01284bf04d216ec28f880b0e721cdc38384990c42207c39e87f30da2067402a451d88be0a944a5851d0a25130e31c86210c5a10f426184930a660a4a316c6390c4210f4276862b09562ba2315c38911fa0e7407d82ef0bee005a21ec395087a13ba310c4eb0a4e14a42dfc8fd072914762288315139e246401884bf04d216ec28f875d05260a4408981e915d614742998859072e0e5407b8303087a0bac45085270a9f14a400b451d897e1c54385870f0a7228aa22fc45f0e6218d4152871e88bf117c012851d0dd6114422f87230cf612fc134871f054a252c18a8727139e1cb41858539136a116a29cc4bf0a2e1f54310862b0cc6133c2698975093612841b989108a6713b4275822f1141147639a854b0fae1c7a22fc4f711021cc422f871e80d703a4035418985961ad2035c06b0d5a11ec36e86b280d701ac36485390d8616fc362818903161aac35a85250a39062640b826905be175c2c085d50b6610bc2a784b9111e14cc0c445bf84d212fc35a85250a9e18dc3e882df03161aac28ec2cd12e206cc28e454f915e21ac26745398a96143435a85250a6e10ec0c4c4af09521fac29c406b84061ac40c4806b055d14462a788cc80d714442df806b0d7516fe35a842f08da1af435b866b06320e14355801d0d5e245416489451546243c05c401d84d2145c25181c10cb221f42df836b0039) (ReplayFast.packedGroup 6 0x220c1c383b080af032c16388c0806702e429280cb11821cec15d854b0a1602b429d861b08ce11a424a8258803b022429282cd0ca614f415d811f091a276c14c400980661d2400480330f661e243cc86a30eee00a43ae806b073e2a1407687ab031e0f1c039873305461b9400e871b006e09840d18796803b0f1c0c7805701d2196c437890d0a3200741a883df0b1e099c3b488f3021e1392074c18f0fa215a44b08139026e098c342405780ae01742af8561003a196c2e680e3942a248200ec86f121a0f7c00e407383b60a6c15485a880d700cc00480b914fe1ebc3c480290f4a25cc3ae87b30f321a8c3bb810b0e6629cc3d580730e36075c03586e5059200dc13081a3096602441278229056e05ba035c30b0782060c06f80e31092138c03540e381be060c185805700ba164c137842b04ee170c3ea845e80e70c2c1e0814f02f201cc2e680e3031a0f844d140e38ad2053c1e08a5301c501ce302865b121a03a403940e38fa215a416f813704c6157c07189ca82f3053c18583c100ae01742af80e31396156c2ac85c307062692071c68f0a2e06fc215827501c61f341c0865500e5053e1e0818301be053c09c884911de165413781c50baa2adc2c9414f81be060c28b805700ba157c2bc859303d6167c00281bf0856053c1c080e2821700cc00480b914fe1ebc3c480290f4a0f043ae81db05360c6c14386e501ae041407881830c6620e408481330b2212fc208400980121d72039c86f121a14641a883ec803b129c24f8334801300cc3c480290e0201843cc86a30eee048c00482b50e6600741cf80ed05261eac084818f078e05e447987dd142d0076019870100121ccc01486a30f321ddc09182b50f1201843d283c100e61b9400e871b006e0b2413081a3012205bc08f8292803b00a401987b30e661e2438080610d461e643bb87a5078201cc00e400980661e24014806102161c6c12f80090f56063c1e389610baa16542d989a0801300cc085871b01ba1b94076800882bf149c34940ed870e287414680ec82172b1c161810501e2244c31985f70a9e24a206ec103058a179c55187e30c06298c4ee852711f9002612f80330f1200a43d283c100c21ecc3cc86a30eee060c47982df0216174c2ea85bd0fb216542d9813901ba21bc48685190c16129c0af8335001206ec10581ab047d0c6e14d83848547293c15183f102120edc48f831485530414143426185922454551876c84431f0c3ee404d858a179a019c033009a08843ae831b0e950886019804d0eba1eb405c82210f6204b43a542218f4e29cc3c5404d8066013423d86dd0e9504d623d842f140608844a284630426130a026c0330e061d2c01980290eba01340768315085e0982076c6210af501363c580b909f21e9c1e08061080a013439a83c104d20184353877b0f3a04b43d884bf0222157c07689f1133a070c38689cb01b210442c8813481db16c42d987d50c5e0dda026c269053e03b445589d70dcd00ce026803308f61d9a151c0df0b321fb2019c04d00521d74091803305460e1c4ff831508da10bc47c82af09de149c29488fd07320a0422542a3806627b415282a30cce1bb439e87390cfe1d0c3a2874700c2063c154403380660c6e4f680d3870e1e3c18a8863101a25440668529143a09ac277843305d500ce4f68053054a00cc06942a5854a0c6c3c240d3869e034c18dc2a5077a1e0a069c34f031e24bc33380d306e20fdc32c83730e460c6c393437381da05921b8c72d01da1b7a069c15d01a50d3e3c2872f0c520a9407680d2810f14a447e403380a600c401986670a2e0d3c0c7808707ee196402187610f0e22e43348974810f00c428b87830ed61a5c0bc8475010d0d3e01886670d361dbc3c287a10f5222e4030830b0bde1814313865b064221bc486834f01d20fb424182d788521152019c0310cce057416b837115261fb437d80330cb50dc634d87850dfa0184039431b8e620184154c3f706161fbc2da841309820da41b840ed853e0e12069c95901a62a4c3f686fb0f061cb432d8061101223d2069c72f0dfa0a7c47a857102121c5c12f895905be23cc2e980610fb21e143f686d8809b0134069875d08f610bc44b86dd00fe098405c407f80fe251431885270551034e026847b0dba034c0148123062a27fc07641eb8abe058432d886f0a32182c253881281db00a439e873f0e7219fc34087470e8612fc28f870703ae172c36880df030612fc01883c101da202c16f84990636109c22440ed84da157c2ba859d06e501363ae80290246034c139804d055e18d418a84050dda1a043a380ed03d6172c383404d809a10bc13080b9025909861c383f2825b10bc236812c809b0c54202802904c20574310804d0af614e437f87870f2a007438c457b870e2254349890e809b172c164804c8a7300c425f851f0dd21c3c38586770e221c5413488b90a720f0431b811106ed098618a81eb0dfe1e543b9869f0dc609a406f87f500b6174c2af87c3010107ae0188517097e09842e885d30faa19743e187d905d225f44ba886f121a26bc25083cf0bea0fb42d780df04ee138c137845708b202040f542618a2e098437b86730de21bd4365818301be0b7c136855f0aea16741b986fb0fce0fc44ba86610fb22abc297c60b07d626c21b9c0df030612fc1e089e104a221bc327865b0822))))) (q (q (q (ReplayFast.packedGroup 6 0x85614d886c8427200c35a420b8d5619b41be838b0c0107ae4d48500816b03bc05a41d587922b120ddca37029106ae0f281d305dd068e44c81d303ca0bb20b2c7250f4a0594363418d834200920bcc4f50b3505ce1c389fc816b0b2405a416f895611820b4c3e911b1047e084811e82cb0ef43d5416189b6187a0adc2e505c62a243b0415986920fb20a7c32f089904de1ea8402826b0a4c48f82b482671d6c35081510e3104b60ea8ab8824f042448f411f85260a6410a82b482230dd420a4073851201cc142410b868a042a087c18d04da176a085c015120503fe28c8267072103b607f860e81d325f428b879c81bb157c4d18ab6812305bc048848e81a729b404882be819700dc30c40bd8c7a19744be40bb838a09ea056c3bf09fd026600484f1104500a6502863c801300bc3a4802f0052048c004806b05fa02643db839d07160e240b9844d13d61f8c01c82b511be18ca044c56b0a8d01de29282c70a7901ce0ea82b280d700bc03580730e6501ae004802f01320bf403b806b0e361c040eb84d680d700bc35280770e36172c37287b30f321a8c3bb80291172196c437890d06a201aa03bc02f00120bf43cc86a30eee00a403b865b0fa2173445c870108fa0224372839d0f6e068c2768836811300a401787990d461ddc0c180df05be09ec13180bc80e71d7401787b300121a94014807301ba1c6c372818300a21c0412f82df0bae160425187b707161f8c44c87fb0f5d01de0178a610f65014617e847d03b6112c4e484e900a101ce004802f0eba0b0c4898073125213ac294839505ee1db2039c6a50c0213ac1c588f7108900be0048941001200bc039857f1132084c526838b0f6d01ce0048317005e086c17e847f0a26086441087b680a310cc47b404b89d61484291826b072a0bdc46840418e3200dc15f8618805f00244a08029009600240918041055e1794017404180120104028847305fa215400488990052048c3ae8621091a0af415d811f035e091c11b4051801200a4091802f862e11e417e832b065202ec0178076809700240208029024601cc02584730bca2264217828104b6014411d407f89da10dc300404b8052048c0048041062e11e417e832b0652012c05d82ad020a01da039c947053e101c2f2829112a602744ad88f48083010400484790a1a14d440f405d8daa0b2438540418012144400485eb011201740188517001201fc327865d12fa196c2e687d100820cb423f80290cfe1ce4039870703ae20f404cc4ed0f6d02260208009065a1d2a020c00908f2017413980410e0602243db881f09da20f404c824905b102663548098811309a400482fd04e600a416d86e701121fd42b187b10bae06e425f85810bba113a04cc2fd08f20e743db8621020205a407784ed058226140d7883c80831d74004805d00520bf403f865b0062145c327865d12fa010437886730b4217343e880730dd20b24365818301be0b7c13d827704da09c420b855f0aea009c0b0859d07a501ce23c826505be268c3db892109da06e441e40418fa200a403987f50eba026445c80410cee185433740998d121b5430a870a80ff203c437407394c2070432d851d073901ae4d787f50c16174c11085f480bb00242f5805d001201ac004805d08f2101403f80730f6e207c16c84ed049220f203fc8670dd6002417e87350cf600a436782db0fea022403f873081130bf444c824910a901fe2eb85810baa16cc25f84cf09a61264250844f0372222a039c62105fa11e41ce87b7020205a407784ed0c4620f40d782c080d70cb438f405d8012017413e894a80bb11e44e4827f1295015e00e86cf05921c1200ec2c505861b32004c75d003a016c01481230012015c02e80990a4a0e1c431853d04d605cc1fe8159024e041a02ec75d003a01743d5805b0e6600a400482cd0dca037c0c182cb0e36149402b838700621e2420788030f5e109c1e3876304ca235202ec01d01da015a02dc00900ae0e7c00e86a5150a180402984331215015e3ae801d001201742c6871b00ae1ccc3d287890f321a8c3bb80291202016c372405d803a015c399802900120b3437282cb0e361e943c487990d461ddc02dc0df03060f04132856305be1da40df85d90b2601742bb4057803a0024292878900521e941e082c70b1a14f438d817304ca19e43f1874f009a0a2437280d703060b7c02b85d50c261c0202bc01d05361d22029c4eb0a42148c2df40438bfe0d4a019c10305a60a2200ec0090052048c3ae801d00860e1c01989ff0ee20c52021c0b90842010c3a280b908f6186c217889700fd010e292854b04f214dc09a84d90da212643a38707030612fc13289e5099d007601480090eba048c00e805700660abc31a831513fd00ce1c38525100610bc18a857b01a5007601480090eba0074376873d0e8600cc0218744806700a4004875d00660074035854b102e14cc3a3401d806601ac2928123003a01cc05c812d00a62564152826901121dfc3b087830db2037c2b187f50ed2016c0de85d513961654099408984d20a9403089bb0112059406f89f6811309a44ac87a10d361dbc37087a901be158c25f81110ed206f42c940738a9614dc28684af095210ec0ad87eb0e2501ae292871f00d61cbc05c812d159101ae2a585370a1a257c1c4843c80670b1c01940578196296c02b87fd0a96) (q (ReplayFast.packedGroup 6 0x1cc2048c52b005e1ebc07f8731006a1ea43d880a50d8901061af84b5095a22a4165852b05da024201ac00901ce1ec407f8731006200d418382fd06061e1c06583c50a0208e432386170eb603cc37182c915460102079c18b02d100d601a839c81cf032c2c6875a819703fc3988031080a1c6406782d68073039c07980ca806b1d6c01c86c5006a1c6407f8731005e1ebc067c3c90062063c4cc4039880a03fc1498730806b00d406786190d4207440a7843307e500d617686e301f600e401a86c505ee1ec41af88b3096a22a41c4826a85ef03fc39885c70011033e17686e301d61b1406787b103aa0022067c0cf06090bb608080ef01950b6601b816d056e2472059c0310165008613b826f04f600c40c781390042176a16bc0250d8903fe07f8746854b041414540ff81fe0e2c078839681ff00bc3d786a101fe035c082810301fa186437186c503060a9414d81f100a21b143c383cb0de622fa152c02f0f5e03fc07e86c502061b8c082861909e21bfc41582a4829f0e241c9814e854b060c53e875b0e320b0c2fb822b054a0aea0e7c82b14f903fe07f86c5053a1ef414340ff805e1ebc07f87b110c61e8c1e182d70c921f440e786e305a61ef414442d7805e21fc3d741cf83061d6c163828909a2073c37f8a7d0e3103fe01787af01fe0f2c1e187870f460afe1c38a8a81ff00bc3d787950ee61a7c43f86490c7e1f443ec875b057e1b8c444860b10de0d4407f8719039e23ea15fc7bd0099073e0ef81cf0c310ade04787c0855f28744a08053062a0e1c44a8360855318f428442a58a52149c45440b1872a267c058838903d50a8e3ca87730dc603dc0ac87b111360b3429289710366042a0acc5010c8a160431f87d9094626bc3e5853109aa146c2058158853f0cbc4cf414f89da0e2c0a782ee84e716dc499411f823e1e543b9869f0267060c06f803110fe230c2ed864904de17342b4827b004204e2052c0310f2a1dcc34f80a50dc6060c08f887f1112176c31f83eb07c61f644d840a5814a047e1e183cb0a8902963a3875b02ba101427e8123006209cc3ca877310fe222431e863f0bfe1f64437849906a202940dc8a61135e1c641f68915079a0f441e7890f11fa1e8c227811f0749029643f86490b9a1d6c01887950ee61a7c490827b0abe268c06b80a50bb60d341318132852700c4012427d8062070413e428d81b21ed213ec4a304ea137c3e5427980ea0a8408b89cf10720ed40a4425b8062215a048c1550121093e2808008811302243624247935e182c19d88131362238211bc2ff05ee22d210dc21d08fa093444b81cd05d9084e01884f50e5907ae257801482fb0bf4018844d037207aa076c5c510be0de41ca8a1d01d905de13285090c82135200ac345002e003c00a813785d60bbc1ca40878a4e021a09ac52709dd022600484f10cda1af435b866b026e140432480890d5a05dc35582050d6201fc09a8387042505de04480090d6605dc431839d05fa1ae20bbc6ad001213f406b82ab02061ac415a85c90d6a05ce01b86ae8113002409b866d02e61ae41c3817701121ad20bbc00902e61ae41c3826b0d66218c0fb8177002624dc08341778c76033414c41738cda11dc09341378d9204dc358800909e2140432485cd0d6a10bc31089f909de0e1c35c4137801204dc3558173026904de00484f10d66145c35a8137072e0e1c09ac1350d7104de49b86ad02ba1af435b866b0f7603c41d781fb052209fc451822b0d5e14043e586490c7e129c3e887d9155104d6336823b1132074c3dd4127885e22643db8897039a17b2076c41b02ee04da061c6b3026a002407686c309e213f4061847703ee0cf423486c102ca12e454d83f70c7a17fc32e89c509ba049c1d240c3801203b427e86ad018625040b240c3801205f435880ed06321b0c22884f10d7a1adc335887f0c7a19242ff87d10b9a0c342af830f0b1624c406b80c30436218c360421b87ee0ea209ac00902fa03b436184f109fa0c2418886c102ca2a6c1fb863d0bfe0ea408481350d6505f6076800909fa19b410d8165070e0c4442387e702fa10041eb807f09dd086e11b824704361b22123c0ed001213c4123423781da002427882370d92091e28b85030c7e1f642968499085e11bc43b4237801213f4434813b8a4a1ad2076c00909fa08dc35880ed0d9204ec16888690efa12d429f413b81da1b2411b86b100121a6436184fd0d5e04ec12788690f3625c4291828111fa091a127c2d3049d04ee07686c9046e1ac400486990d8604ec127c24f0d5503b611b86b100121a6412d80ed0d5e0024130c4f10a06082e31f87d914c103b636183e90d560b3c1be80ed041618ea12dc8890011093e0c5800911d6236c356423780121a6443f86b5046e1aac31f87d9049e298435780b5006e18ec1558259860e0e72127c00909fa1ad411b86ab15761b2211bc0090d861adc33586bd0d3221fc35a86490b9a1aec27884fd03162b142ed86c904921abc11b826306d9092629286be847b051426a42378d9208dc18c86b50a4a1acc11e86c514fe103c48f83ad017108f601786c7078a13c428186450b020dbc43a84bf047a134a123c87310d212bc3be4237805e1b1c0dc86ad03821ac4458825f0c921f4411086b5009a1aaa017c4fd005d08a625d82d68443062c16f421b858e1ad210cc9c70899) (ReplayFast.packedGroup 6 0xf2428186490fa2191c30b89830ad2262c01040258dce1dec099400f800202141e4818f0062140c3238617130619242b4898b0fa20174059877b001e008601080dc801f01740598031004a1d7c38e82c9001d02ce0008085019e13f405982d5097902ce27e8abb0e110086018818f0792176c13185030c8e185c4c186490ad2262c2e6802101c2038a042c05d0062009427e86c90d6a14940428abf0d550216018802500021adc33586bd016a140c35a86470c2e19242d085cd0fa218f432e805d0d92030c27e818b148223b4110808507ce092435782631026157c50d84c10852195c4e281c5016502d6018802502390176018802502ea017408e82170d5e00c428186490c7e1f443ec86b510de0b2401b80b509320aac1a4834d022e078c0a8825d0285085e35e866b0d6e00040188265023a140c44485db0c7e0f7c1f281910fb21464409411d80021ee44a0869880bb0004018802502ea085c3a680cf02ba1c2c02e800f806e02d448a8aa3026e0474007421780020f240c780310a06191c30b89830c9215a44c5863f0fb2176c44483fb10dd05d60ba8031004a0004324863f0fa21f643f686d50fb221bc00086ab079222241ef86db12c219bc12841758062093a08ec037016a0e3418d410785fa0c5a019c0cd05321f6c1d9400d802600340834019820a0ae2000c759005e1eac0ba803307b61bf410e812700021b0c3fa86e10592006408bc2df02fe0ada02ac253023900ce019811709fa015208bc7ab00661b0c12c803109e613d439787a10e8a045c10b425980660df200cc21d006e02d400c40338066048c10e8759006e02d43318259003100ce01787ab07221cbc12b803312b21b841c8872f01be1a6c3b787910c9218fc3e887d9155e14bc16f43918e8a087414d89d90eb10e1628b87ca86f307ec0db43358a020994484421d8e2e00cc01787ab09461f1a03ac2fd00ea087412681cd03ba026419a838706c703ac1cc41d988660bc20d1c1a301e208ea019c0090eb21eb4019871709fa09220bac9970ba90596276844c81f30a7449f403380661bf427e87ad09e2000428086c30c921f443ac8abb12b229f2019c3790e5e1eb40198a9906f21cbc1538833105203e40ec40338d8613f41bc872f0f5a076c0b289410d3205d438b803312b223c20bac2d106c505961bc872f03b61b0c27e87ad02ca05d41c8852109520e121c8c7ad00a60e142578441112623fa1c2c7ad06f21cbc29e82d105a61c5c4d386e082eb13f4361817502ca1eb41bc872f0896214422483030e2e12a447f82651062040c4ac88dc82eb0de439784ed08660d3a07cc3790e5e03e40ba438383ee13ba13cc2790122273a1c0c2cd0a790de601787ad06f21b8455d875886f31d643d585510a4a057401883f50e2e099428086490fa20de21bec0250d850de616f802512b21b0a18ac7d5097e0c2c2cb831486ef0a8418743758fa20b7c0e0827286e70454051414f8bfe1f544db40418082053a01ac041006906ae02081aa846f010411b403d808200f210dc04104350146020805086e30104481436d8082151a03fc04100fd0876020821c86a30104315434f80821802117c041045d08ee020823a855b0104156434980822bda1a2c04111ed0d060208a68867f010452a433d808219c2175c04105d50bc602082f08673010419f4335808220ea196c04106810bbe02082ee8637010419c41518082054218bc0411039028e02080a281ff07cc07f418581be061218ac4bf0de6104209bc041026d049e2788008806b049c01a42fb85f600d2061c0c30069068e0d1803480ff01fc01a4311923e00d210bc21700690c3e3f88034861b29fc01a43098a8600d211dc23b00690c162b5803485ff246c01a42f98ffe00d217bc40f00690bb620c803485b3119401a406f80de00d203cc079006907260e4803485af293401a42cb90aa00d2157c9bd00690a8e17c80348527224401a427d913200d20fec1fd006907ce0f9803483f707ec01a4253862200d2100c45d006907de21b8034833b07dc01a416988e200d20a2c4770069047e2378034821b11ac01a40ff88d200d2079c467006903b6231803481cf114426340b1886a00d2052c42f0069026622883168123114418a404f88a21202020c04f0d0100e612b87c504f900d63ad800900821ec401c871914b200d4048809902ba03fc39881230d3e128c01885010c9219143e88581047a0b7a01cc0350f52024404c819d059200e416c409980821ec437180ff0e621e543b9869f01321bfc01787af04ae192431f85cd0fb2020430589af067617d204cc74701222a74048862d0c721862020c75b014a1c6404880ff0e621e543b9869f0c7201041af86e3095a12d44548389013209ac3a386ff153a1862052c0a50012024431c80ff0e621d6c292862d0c3210cc07382fd024a02c406b81af02fa14d415d40e7806a1ea404886390c5a18640d28009055e1e8c13280ff0e6213f43ad812300621e543b9869f0f0e0efc12985db0c92191c2e685830196051410087750545032e4768a33021a195a052c009006a1ea43ad85250a6e126415787a301961e1c1df80a4819700d43d48537095203b43db83891151029607f8731006a1ea4018899902fe10940bb40918eb6029437180910f620b3429281b312e22a8c45440a581fe00bc3d786c5023e))) (q (ReplayFast.packedGroup 6 0x15c366804d02060d3202bc00907960bb2026c7050d9a015c02689dd05bd06c6382829d01fa0a1c31c82de826b04d42928708826b01443878705001206c41c38715077e0a3c37481350d5e0d040dc804a86831abc1a986e8851f0e2c14d8341050e23141a241b18e0a06c409a86ae83631c14277800900a21c3c1e585090c9215a40d884330e120a3c4f38354836300241e580d702060d1436681b10306232c38486e905361d3a1aac525051e0d14144435386a61b344c385e686a7060c40c800885bf074c4e041f588660c52028c70500a207d215dc29b10660d4c26841f583ea1abc15d82df0d990aee1aa87050206179c15d870886ab0d5402b870886ab07d435782df85be250438a42df8012060c37483c3103107d6382829d01fa0a1c17e884103e904d614e88e9058e1c22058c0b102690aee1cb821f073a0e2c16f82ba86a7201408285fc852312a4469427984d620941cb41f581f207840e985fc831b02e40864157822a29d204dc06d06560042046c00900da0e7c15087d701721c9c18683bf042e18f4283406d91920a84036872d01fa0a1c2c48113118d01b6150809b00620a840468115153a18741aa806d029a063453d80a2811b0a8441c861d06aa023208ec1790856154a008c4f3023a03ac089881b05421d44008818d02ae121a08ec4f3054209e43c18a9d0be601b407d85f10c7a05340c6829103d207d41a9811c86b317c432285810c7a197425f84f304ca134c41f84cf069602bc24e825313550d5e201819686ab03ac07d861c86a70fdc053432b877e0c2c279814f14ad086610c834885b3131416c42ef88fa272210cc1dd060e08620a1c143023b047405142ab87160bba0b9c6b50d5605cc15540ff814a05a444b80ff06710ca60528448863715942f8431781e2041418d42a59272201430681df05490c5623e883c860b12142418028805b08d4493402b805a00ac13d40ad87be0872014c0ad061600a217fc5010c921f4415440dd81ba028a17cc6490c7e1f443ec824685db060c40c42e787de061430341f183e2197a16fc1af00790ae61c487b6855f1784067407f80fe242a154c2df094618fc3ec8ab1048e0562151c11313a5003e00783748267003c0994273801e09ca065c00f019505660078158852f003c41a4247801e091a133c00f0f9d031e00780c684c7003c4d14259801e099a129c00f143506d600781b4840b003c1024251801e28ca127c00f0c49092600789b0846f003c287422f801e156a041c00f0105088600789d0843b003c40941e7801e0fb20c2c00f0aa905d6007856082c3003c2bc4145801e15d2049c00f012503a60078572819f003c2fa40bf801e157a033c00f00cd02d6186819d11ae02e2059c19d05f1021600b81e680870f543b2400f808613c400780e9124617c2035c11f03460bf413e823b06560ca40ed81e501fa2a3202dc11f014a21da02ac185017e05d2021c06b001f002400784f300aa02cc3948387069e010c02d82690dee20cc14d873e80b70d741ac835702c2201a021c00f0166010c39440558f1a002400780b30e5201541e186bd01fa08741cb4055855213ec1ad83590109012e134884a80870b1c3a9400f801e1dfc05a8729024e016c0218989105a18ba021c26904ca1bdc1848710801f010c0078728808700241ae83570086051437b80cf132e18ba021c0550f1a012c00480430d7a20c410e839905fe08da10ec4f106b60d641bf85010c7a17fc1d5810914ea1cfa021c4f106b60d641e1887f0c7a010c1cb404b80aa1e3400484f106b60d6408280f101fa04dc35e81f7078621fc025863d008613ba02ac253070e18441cb810501e201541768136842f13dc18a40ab89f602aa0d0c0470f0100d60b48034815b13ec056419f89ee117a0ccc405080100062118000832f10740004185883e00020bac41b0001050e0d080008273065c000411d8332000208bc3fd0001038e1ff800081bb067c000400f805e1e6400786f706ba0d5c01885010c8a1604067c26909a5030e254887680df12bc151400f80de00bc007879880df02cc05a877f028a00bc3cc835b06b200c4067887f0c7a17fc32e897d0e7e145426e819d07461e3412980c3055e225417680b10b9e01bc1b840cf816602d43bf8145005e1e6406786bd07861e34129838710c620341358055019a0bb42e740cf816a1dfc22186390b9e2a7439f40c384a603ca05ac02f0f3202d437b80b3006214043228581099a262424c82650e2202f60eb82fa816b0d5c1ac80bd016a0c7401787990062141431e85ff05e600c41ad8359143a1e341a98394816b00c41ab8359005e1e6405a86bd01660efc3c683870a0218f432e80e90c7209ac2e783050ea502f6018802f0f32160c51d40b58796018419182970a0902162ff87d50746138404240b381660022055c0ab120e02b2059c0b309b600c405e8500816700c404287d50c7a1402055c3bf06a902161ac835d08a9017601883c90a0619241ef83e5031e191c30b89830ad2262c31f87d91362176a012c037045e0db2010c5210e81003e0078001010a0f240c780310a06191c30b89830c9215a42e6863d0bfe176c14680210daa0b9c0c280df073e04e4055856e8043000401880850792140c324805d031e15a44c586470c2e260c007802509fa04cc369802104921b32010c031031e) (q (ReplayFast.packedGroup 6 0x52184c06d0e8508b621c822d092d077e184828903be0aaa18fc2cb089100164738004819b0334002431990020012152c2a500090c4e427800481a7034c00240198032001211cc6950009021611c8084817b02f4002404180820012188c939000907260e48004856f0adc00241ef83de0012184c853000901ce0398004825b04b4002416f82de0012178c35100090bbe2c6800485bf0d7c00242db8612001216bc57100090b56326800485a321740024037806e0012167cac700090b2e1978004859324a400242c38bee001215ec9d900090aee4ef8004855f21e4002415182a20012113c227000908b61168004853f08e425b429189560012047c08f000908ae1158004851f0b54002426189660012127c4b100090936161800483bf077c00241e383c60012125c2c9000908ce1678004844308e416d41f5849600120f7c439124907b621c81ef046606da03ac47d00e907ae49a82050c9107862788ada804b009400241dd81fa04920ebc0e90d61041e2768a0b020d062614f800482e71e9c4a0878a80171f64005414b85a2001209fc499120904ee018813e819707840024089916219040a5407f83ca047c45b400d8112001400686ab0d6a05cc1648567006e2a8c069838d0c75003603f86c90012003443f863f0fb219243e8866b0d6e091a044c00900fe1b24006826080ff04ec03f86b10112032c002858d0d69032e004800d10fe19242e681270cd61adc4cc86b507021aac0658251037e195a044c009001a21fc3228581093212a425884af000a00541328389099e12fc17b407f80fe01dc35a407f801a00240938499095212c42578005002a099415c84ff0c8a160426784bf011201fc05c4089801213f435980a5061a13bc0288389007712a40f540338a2e169c004400d8112003436481890cd61adc019803b03a100ce006818901121b2433586b70066074600487c70be2128424d863d0c9218fc32e87d10fb2091c4ba890d079e079a006c00d0d6906c64c08004801b0024044800d0a4a14f44b884af002a0ae415e86b901220f643f341898012022425f85150a2e1b2435a85f10c8a16042c6800504ca133c24c800d0a7900ce36480330cd61adc0048517024e21fc32880930c9218fc1f287d10fb21be44d7821c815b0e1c1c582ab01720b5c0fa403b8d5a09a400481270cd61adc36485010f8e20fc31f84a1093606443ec80ad121900ce0048089078a12fc35d851f05fa11f400281d70d22113a006c00d0d560b3435a400d801a0624002400d82ba002404481270cd61adc35a82c70d620d642f886c10c7a19244318a1d070e1f542e680d7001a00ec13b81370d66138c0194165805e21fc3994149811a1c7a09cc32314320c7209ac1d1000904be0fb82f08243075c00241118946133a074c02f0e660f0c39683cb12821c9a05ac64b000901e605a819d00f1039618986ce81bb0b8c15782f481b701b44e786fa819f1bec35688650d9503360298792818b04e406e40b7828e02dc0a4405189da0e1c1c583890356112422688fd05fa0c1c19680b9009e07ec028865e8153035c12d40a79246271204dc221074d02661c583870241024e28d83df0ca102060b28394800b001438340698286065a032c19102210146249810c809b06ac144401d80a60bda005c33b0c1602044d780ce800b002400e80310016140432485b70b9a1f44134870b0cee0014108899d038601342ae822e809b007400580090062140432485cd0e1619dc357804d0e1e014405f812f1261014600480310a0219243e88a0d030e19d4366404d803a002c00480310a0219242db8269000a08440e181b90fa2083c4ce8a0d0c8a16043238583040613f43858677063201342ab85590b5a051412881ed032202bc11e804f09a61264229844f05e60c7a026c01d001200c400585010c921f4413485b7000a083c4ce8a0d0c8a16042e6867704e209dc06b80db063207a402680af09a6218c43084b9097e0632026c29715ce093a002c01d001200c400585010c921f4450686450b02173431e82690e1619dc0548205017e03a4049856d0b0e24c42d1801f0252064c34780e500ca0014062814b120a120c25f8541085a139a005c04d0d5e1c2400e80090e1619dc00584eb07120e1c38a83c302661b34028829107010146004887f0c7e1f6432485cd0dd200c438586770e3a145c437810f0932128405f8051124205a40dc832880171c240af800a80bb149c25483808017002402686af0e121ba400e870b0cee002c274851500a614a4043871d0fd20d1c0288169033a0c44165844b0d16033416b4051806214041fc863d0c9218fc24d865d0fa21f641238975121a0f3c02e81e680170134357801d05ee002c27780090062140432485cd0c7a1f5425f870b084e10cc22b85fd00360142005c0990012007401886e905ee12fc384801309de002c21389db053204640668715005201a204cc6e9039a077409b870909de002c21f89db14c60a62034c2ef0e1d002e00582c10ef20cf41b0839a80af04040344051851a06841378a12809b01340f486e900da0e7c1bb80990012007401885010c7a1f5425f80a708b60e84126809a809b28b4374401d8e0a014438781350e3a06c4357804d0e1200241e586e9057621fc31f87d90c921f443858677048e0072026c0510e1e06c435787090e0a) (ReplayFast.packedGroup 6 0x92a0a7c68d034a02ba059c11b000600d401885030c92009406386f50c7e1f644d7802701be004c06b868d0b9a053c29685310ea2137c0f38275068e06e400a8173037a122405080b30e7905ce10c82fb0142034a0a7c0130932128c10c80d30ea1009601880350a0618fc3ec88c309be14b424c811b0c92173439e827b03721d44271863d0faa18840128861073a0e5c4188303060e1e7c1558235139a125c0f4892d03f5009601a811b0062140c32485cd0ea2188431f87d91186137c296849904f606e43468003029e13bc219836d0049053e27683930899046e01a80310a0618fc3ec87b7024a13b406b817d118612644b4403587960f0c058814f02e6046c001803912821a5c37d80a1006905ce15c87b7024a13b406b803b02f9046e1e583c302e5038e08d80e30761053e15c814f037b09841488014829b0024006824f04720b7c009874d0d0605340994145820203bc3214083828a16e412281bd01060cc411241bd848208fc2528082836313cc0e74167824208ac0f841638496004a007c25f001d04c616280128137097c17f406784f6072c13a40258266004a003c32b060a0c2c0d3809a8007000c1e583c3016225043b54003800e000c34380310a06043c32487d10b9a0094009818301be1fd44cc827b038e16ac0a240258062140c31f87d914c200943a64027804e146c01880670a0618fc3ec852d094619441e7849903c202f2013c3330a3600c403380c7004e004c281863f0fb214b425180250ddd031e01885030c9216dc2e68203103217ec3ee826280cf0f2c05883c30a36019c29684990946053a033c0310f91009e28d803107c6182c0c180df0ca2196c1e583c30fa217342b485a1141a28e413d816302ce031c01380670261024e01883c90125068e0ef839682e305c4009419d8866074c41e419385220c4a08bc043071d029e28b84f1014e2052058c1230dae048c35c8387072a02c444280870ea102c609186b903260e1c1e4826b069e0db42f98279071e203408b80910f3e02c43a8419382461ae41c3889c831317a413b40b5860202d20a7c7b71282050c276838b062618720a6c3c307961d444a08756820700bc39940f78206004a078c0f101ed051e185814e81e303c437782c70e06093433986f1014201aa078c6ed0dde0b1c381824d0d3a051c35680fd053a03e40788113016d051e37a86730de20f2c0c184f1111221fc2ed83e307d618fc3ec825882870bf415c818881ef00bc38040f18bf20a1a06cc0f70025030602981b0815b0bf4421821a81330c340b4819d014a0bdc44b80ac80e3050c0a6814700e20dca04ac1f9044e197a03dc3b90e55002e3e1800a80e701cc15983110209017e03d80950131004e369802f0dca17c431f87d90c921f4402f80130daa19bc17786e7135e21bc28b890d094207441ef86f9043902be2ac80be814313cc03bc26505fd006e12f801a80bf00bc37285f10c8a160400984f30daa19bc132831b05fe1b9c029805f094a127425f835909a61b7c0578387143a08741e6836080bf004c01786e50be219142c08ab480370cb40504013805e1b9436a866f00ee1b3c2f886450b02004c02f801b037207040e281bf0d960bec0b480a50932225c30680c10ab2099418d84d5015e02fa00dc6cf005e1b942f886490b9a1b4c06c86e70a4a09d4138826f04f600c436a866f014a0bdc48582ab0dbe006c3478585078603c206cc02f0dca17c432485cd04ea137c19b863e80bf01dc367802f0dca17c432485cd00be1b4c009863f0fb2029417786e704ea09ec26f80d70a5a0d3424c84ef06260aaa02fc05f01b21b2a078c10f017d036601786e500ee1b3c01880bd05b612641c286e680bf06e403b86cf040609a413e86d9005e1b942f886490b6e1f4436a866f00be048c03082b5041e03c406c8a0d0e1a098a078c1e9005e1b9445e8109052a1b4202fc1b900ee1b3c134827d0db202940e181bd002603c436982ef005e1b9403b86cf0be218fc3ec86490b6e173436a866f0dce26bc13b89310636137c13885a5046e155c0c985ad00be22b2078c1c3037a00bc37285f10c8a160432487d10daa19bc2c280c10c1a0c4c24c8269141a241411e4013805e1b9403b86cf0be219242db85cd0fa21b5433781a503ee004c36586d304d203c4050822b036e07ec36840a183822b3c3f08a7d01420842078c0130d9609a401786e5034a01dc36785f10c9216dc2e687d10daa19bc0dc8211026a2b3c3f08a7d0143007c13881290b09004e01786e503e607dc00985f10c7e1f6436981c914c21b9c36882990a4a22844858231046a0b6203bc0f10da6068c37382c70a4a01dc082828903ca0aac17b407781e21b4c0d186e7058e01dc14481af0141068e132802f0dca17c432487d10daa19bc15440778dce0a94369828100ee149413f81f7110e1b440fd810d821a068c05c428183ee0e1c40186d281e30a9407886cb05361b42097c31903920412078c02f054a080c36982cf00320a0407e80f1020a0acc097822b06f10a96187832f05490c3e18783410d9504160788105026d0d06369802f0dca17c436a866f068220141428283020a04dc0d7833d01421b9a1a0c02f0dca17c436a866f058e1b9c19ec6490fa2097c154432f849a1b4a187c30f0da10a5e0c88296865b06f4137889e831304d40c443299546)))) (q (q (ReplayFast.packedGroup 6 0x2b4203cc7030f661b24080805705d9015614d8078808703c40c64037809200dc07e80f9053a233c56880b903a60aac17b8811010d00de004800d00fe01ac0fd81d3001a01242a68009014a0404161809303de07542628017006e062402180e300aa028a03fc009001a01fc035c20b00d501fe0248101001a002403f857d00d501fe052808b09de02641a2838b01e20132024c05b04fa047c0ce807f01960aac17b804909160a7a045c08b053604141a686ee811701e400380f10505021e05280f301da07f424884c4800f03c440285f8800b01cc39a8007000a023437581030cf613c404d400580e61cd400380a50e42022c00283130c72188c09a81fb0586273400b404b82f60662003c00703ae082c0b2400783ae059432485b70fa21ac408180a50e42034c04586eb000e06f4433805b0fea1c9c02580610372083c22681e9010e0d8408682aa81170e24045407380e61d2a070c0fd047501ce38f8073001a05b400484f101c219fc04d86ec81c31c7c039800d01fa0b3c39b40738e96002438f812300e601ac32487d101ca080c15987f701ee038439b406b90fe01ac02b40e58a2e18fc3ec86ed03b61f9417d4073824601cc10182b305ae1cda039c1230e6e04bc03940d382d2030a047c0d9043e023c15780d280e71bac03986ee817703dc072408f843e043c009c01302e202ec0478136831f0a6c15e41818d5a034607880d10dd904c635980030e3d0386098828481a7034c07080a280cb10340328180831b041414440c5818a037c09b418989da0e1c0c6417d82621d7a039c24d00e505e63a686830439012e001804b0e4d03260188009040a0322005c257001618fa0bac03110562c120b9c5f10f8a1f82088c641022105b607e816b854e21b20aec389127500960128622828f051c145875f026213cc0c580f482b3000c39641558e6a00c43c588a70c8e185c2c186490fa21d2c0aa86f903161a9c0ba85e306de0f143df813910c60c2c3d341558e6a000c36480fb01d62a74321415380061cd20a8c20504e5053e0c581ce829b03f41b28acd0e95006600c875e820303dc08081a2803305341268019059201f20a6c4eb111a29220a3c29d0e95051607e8acd0ebe0d945608130825b1d2c1b2812c81d304c414440c385de0484168816f127614a406180990e3d030e39a812105a205bc49d87230cf6145c1c48529001213c425f85f10c7a192431f865d0fa21f642a4824707e2030a050c0e90e4619ec0508265134e1cd426780cd03fd0436115810d021d030e06183dc826703641cb4129845a08040f7411d81b2218a08dc0df0555043e0b182c8821b13a40db410982ba0882009c16d00250406119801281df0a3c00940e1832a004a047c08f0025037e080801281a7066c00940cd859a004a063c2d30025031607780128187055400940bb82a6004a039c02f00e5003e001800e816707ac00440b1877e085a057c4fb028d01e60138078805313ec01440ad87160bc2010c02113cd02a6279845680e30a840384095826a0c7a049c135012901fe052807e810310c4061407d85560cfa02ec4310325015e1e580b080930c5c3454037814a043201ac1070159009e036830d073e02e2012c2ab06c5000e0018008803703140094007837a0c4a001c0350062140c32487d10b9a16dc00382690fea20640098003019a2b3c0e0898c800700d401885030c921f4400387f5002620640bf85b7040617ec2e680030ef6006c01b4007804e060c01280070092015c2f486ef00a61d3434187570e6e0d6404c4057806a00c42818649004e060c00380490b9a009402b8569021e25ac461826f0e9a08ba024c05300260b3402e81b30651001e01a80310a0619242e6802500ae009c0c1801305ba05fc00186a70ef61c0c3af8049028a001c4318a650f4e0d640b4405781c202ea024c1a500061dec35380350062140c32485cd051a043c057400790c61e9c1a686a70062140c32485c10c7a17fc15583490f6e054c3c580d5058205ac084822300fa08fc12181b9038a1264252800705f500960138183002605fc0018025006f1d7c01b824b028a0adc1a682ba804f000c01a8031133200943818027000600c401a8999004a1dec28186490ad2262c3af813300260aec0a8830700ad009e01880351332048401285030c9215a44c585cd0c7a1f54087800309d20c543c58a530f161dec14680bf045e1a3c0c482750f4e02e40d3811d061a1d2a012c12300a60532001c0350062000c28186490c7e15a43ec8025031e024c4c5810f135e027c10e40258166009406f8013006a00c428186490b9a0a3432385830c7e1f642b4863d0faa000c01380c70236230c0c480a904ea03840dc814f037a0204179830702b201244c58553034a069c0d482eb01a61bbc3ab817905f501260948321064a01241b5824882b300c401a85030c921734001863f0fb2009406f8027023609d40dc80b3029e06f404082f3118626bc08786470b06176c0948321064a01241b5821c829f000c01a8031029d02ce06f80b30025053e13281591331046e4d784df10f614b425081e681bf00c401a85030c9215a400180df12d604ca059c0350062140c31f87d9000605741e689af10de12840f38888804b046c01a80310a0619242e6828d0c7e1f64001802501be0384009810f029e02cc3a88aa314c2) (q (ReplayFast.packedGroup 6 0x19a00ac04b00290076002830b09e624d432485cd0c7a0f1432386170b0617fc19388dd003a0da43fc882f07de0584304401d80260c7419180230412019a00cc00509e600640c580f5003a093c029802f006d0076001800500320044381807502a9006600180d9003a0474092801b0026001413284f30a0218f432386450bfe1f542c185810032033c37a83bb061601ec1b78905105e08a41918023094a037200cc003000a13cc28086450b02191c2c186490b9a099441f81910c7a00cc18483c5120a008418584a5003202fa00ec003000a004401887350e0601d4048878b078a1d2c06d82a1027500460048003000a00444d680d8802300142798011126a18f43ea801d097e0ba200ec005126a19243e886f90c7e1f64332809f135e080c2db85fb0439004600883bb078a007401986f48023000c00285070c7e1f64332809f135e191c2c1802b024a056c0c285df0086004437a4043800a0dbc02a403380060014008c0110e7900ae0028003003a024406d88630e85007600182bf006a1bea00dc00302921baa00cc5e10ada006401582f48033004c1908063038a216a009c1230005003600284a3009a096a000c17f0001000e00284f7001200340098335001213f400d800300c200743a5801900f100760028009002600340c180030196006c27b8517107e0fe412e82690dde12640fa80428037004c00681830006006c030812c8037001400484bf09ee145c2f8883f0c7a192431f83f904da1f543e887d90936128417482470c1605e40c7867e8007004c00680030e4619ec0eb81650c9218fc3e887d90e420bbc1238152802700340048013003a006c132802700661c0c024807e804f031c02980f7051214f40138445073500ce0028009097e04442f8401d8036076c07b801d042a1cda00dc005001212fc009800d0006075c28486450b0202843904017800a002449a863d0faa12fc271826f034202a2009c101000a00c400484fd001a054c28b8013056a17c431e865d12ea0fc40198091011a000c38f87e701620562009c00d002e000c390871f02ce058c062834d00260abc00d4017800a00340188153001212fc053815900061c8438f80c308fa005a00ec0f701d1005e1c3815f003a0b0c0398016804300140228047015e1a3200ec0bb000a0e1c0488087073a0d241818021023229c400e83d901a901561858138809b137c1fc404b826a267a024c0f7024900ce17e8143073a046c1ca40278716013200ec4e90862042a00ac39b09da13ac1c482ab06260174130810a800f2b4453a8113035500160178009002a00140298007003a026c019804b004e084c02486390c5a099409b81fb0706062425c8501107e19140bf858109a60d9c14c811506ad012e025800480a31c9c04486ea8093001404d8053007600de4bf8536804f001c01a8026803b0014003862d003a03f403e8aa7058e1cda00ec005012600dc05c801d000e18e409382b10e3e140432487d10b9a19fc01e87390dda06d406c403d8c5a0e5c0dd805f016d0076003862d0c7202940b4801d00760bec149803d088d00760b48007068620c419c80ff03e6073400e4037800a014c019c0a51215009e00a800505fa047c13e806f0102224c042401d898a09540a04015800a02941278313004e005400e403181de0302013c73705de0012005c03100721bc403b4005800e048c0058009024e009c002803700661c0c353877b0382097c2f88173107e192413785b7041a0a5c0a84033894600ca01bc377000d00160038123000a0124070829d02da03f40c080f904be1d844678ad10ed606e40e983bf05c228f40f482a2804f00240058007006e012401386a70ef617c4324875f06ee1c0c1028163011d009e003800b006e01240938009014a014401380330932128424d85010626192431f85cd0b6e1f642fd801509de0e5c31081330256035c305826f04e209ec3a686ef0386099a028c69100b501263918004806f03f40658ad080171ce40054007805e001a00ac38905560b0c0fd813503de005a003c007002a1ddc35b84f10092014c04c86f1012600da025c0a50eaa00ec0284049802a1adc0018048806f0b8c172876100ae00da024c0150eee1dec35b80070e4601ac3bb81010092060c02a805710321bc200ac009001a000c003808b001a012c25784a9002a026e1c4801c8097014c04980570096014429e89a7019a1c82028c0530132014417b404b80060184029804b058607ec09a81ef02ba0e0a025c0a5049e0c4c155801c80430e1c010811914e2012c06a4087860e037c1ce4021822e0ce2003c7390012022c043800d0126015c098809b03b6074c0f282b305560414003802104be2644063409b811604c4006809300ae021c4d380f7018e0a22049c05b057201bc2548014811b000c3934087849e0b7c39b4061849e014c0a5853c806f141403084ca80171d2c0458005001619fc004803100ed002e004800b0cfe00240528037060e021c3e380c9093202f43764087814a0364099883109d60aac0568087059604a2045c00500060032005c67f024204d40f186ed0556002c0994087889605bc47e40738a52221201bc691089900160178073000a00dc3d9804900aa1c0c03c807f001a03f407c829d15a2074c438407f84d21e2c02b884b134e06e407b817d051101e6065807901fa) (ReplayFast.packedGroup 5 0x4c13281c5107e094434782e5033d004e001800500ea002c06b800d003600cc12d84e305de1cdc25f802900d9003e1778720801b000c00289350c7a0034381874b00ea0064019400d8006001400580d7126a19242e6801b04f606e412d84e309be191c2c180eb01f60764017800d07f2010424c87b7072a1124179804f0066003c03683bf06161324014400f8006001449a863f0016036432487d10fb2006c06b825b0c160cec4d784f30c7a1f54271845914721ce410e400b800a000c008802f1062002c101800f00a618e4092862d10c60e744308013009e0d2418188fd007611240d781ad092e039c04b809d11be0a641bd813d06ad003e0028003001613cc28086490406004441886390c5a0e7400e834911fa005401c875f001e04240164015800a080c27985010c9216dc2fd8723067a1cd2009c02f0562004a005c005106200bc005812510c6218401d84bf002a1bac02786f50df6112401483bf0372138c44f4015800a000c0088831073a23f41cb803b0c7218b41a481cd03da01c40738917046a1cda005c0150dd61c0c339800b003b000c0028831005e049431c862d10c2013c04a8348802b001427985010c8e160c00a401980da0a840584015800a000c03a8033002220c431c862d10c60e741cb834906120bcc47e837f039a0efc185831d015607b41b383f100d1004e001863910c600f2008c00900060014009801100c20054132801915aa27a41dd801d01221e0c4e7873c803b000c0ee80128033000c009801900220184132801501fa27a40b586f48033000c07e803501e20ab2008c003002603f4008801902d61c0a00cc005005e00443d984f3002a062c0e78003002205340094015805e004400e87b30006004400e8015002603f400f802100321e2a010c0050006004400e8015002603f417e8399071606ac0a3401f800a000c38181db028d00760138012803322c432487d100221d2c00180130022051200ac1010027002400284f30032004c0a7801300320044134801513d205d43938003049e0bf408380b505aa009200ac1750e69004e002801909e609a400a8935107e19240c885cd0b8216dc452801303821f84567821104de007c0414013800a006449a86450b0209a40088031003a004c09f878a803b000c06c8124802b000c00280d90032080c27980110e4619ec39a8031023a1cb409283bb0e4e01440b2836f061612ec31e864702ee17fc30b84a5105e0b9c0324013800a000c04880190022036401887350d4e1dec3c58935078a18f432486470bfe1f542e685830e96273c3d3801d00260bcc00a4013800a004c185831d0642102402c803f040e))) (q (ReplayFast.packedGroup 3 0x299c1b38403000229f2003c003000a004c005800d01fa13cc28086490b6e0e5c2fd80070e7201da009c0030016003407e801c801f000c00580d1001b05b4001400b80060014279800b01ae0364006800f04b61404271863d0faa116425f82e90165003e0028003002619ec391800d001603642798501001e18f432281b10cba16040bf8187000a09a400884bf09a6133c1b3834b032e094c4bb401380060014005867b0e460364279873505f21402006c0050016035c006801b04b624d413886490b9a09ec00986f10dde0bbc0e280168027000c002801b0016035c49a86490b9a09ec06c84f304b6138c31e87d508b2) (q (ReplayFast.packedGroup 1 0x431c8125072e218402781ab00761122000c005126a001400186450b0219243e88007001e09a4009800b002203f4418802f097e15343a584d302ae) (ReplayFast.packedGroup 0 0x240018005005e002c07e8831001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472505 : (runProg 6 (evenMask 217) (s2472505,get4 s2472505 0) p2472505).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h31 h32 h52 h56 h58 h63 h89 h106 h108 h110 h114 h122 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u95 := (R u31 Z1553 31)
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have u15 := (R u63 (R u32 (R u31 Z1563 31) 32) 63)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u50 := (R u114 Z2541 114)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472505 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z966,(R Z2432 u127 127),Z3719⟩,⟨Z262,Z1328,(R Z2698 u120 120),(R Z3906 u27 27)⟩,⟨(R u106 Z484 106),(R u114 Z1754 114),(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64),Z3996⟩,⟨Z769,(R u57 Z2076 57),Z3397,Z4104⟩⟩,⟨⟨(R u1 Z38 1),Z1020,(R Z2485 u110 110),Z3787⟩,⟨(R u71 Z332 71),Z1428,(R u56 Z2767 56),Z3930⟩,⟨Z545,(R Z1842 u52 52),(R u121 Z3136 121),(R Z4018 u29 29)⟩,⟨Z802,Z2188,Z3458,Z4140⟩⟩,⟨⟨Z88,(R Z1098 u30 30),(R u114 Z2579 114),Z3860⟩,⟨Z387,(R (R Z1499 u89 89) u95 95),(R u63 Z2817 63),Z3952⟩,⟨Z586,(R u101 Z1899 101),(R u63 (R u31 Z3226 31) 63),(R Z4040 u27 27)⟩,⟨Z875,Z2232,Z3534,Z875⟩⟩,⟨⟨Z161,(R u56 Z1195 56),Z2636,Z3882⟩,⟨Z454,Z1659,(R u57 Z2926 57),Z3973⟩,⟨(R Z673 u30 30),(R u101 (R u71 Z1997 71) 101),Z3328,Z4079⟩,⟨(R u114 Z908 114),Z2333,Z3635,(R u114 Z908 114)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z982,Z2444,Z3746⟩,⟨Z284,(R (R Z1339 u89 89) u122 122),(R u101 Z2729 101),Z3913⟩,⟨Z493,Z1765,(R (R (R (R Z3078 u28 28) u52 52) u58 58) u64 64),(R Z4001 u29 29)⟩,⟨Z773,(R u121 (R u106 Z2096 106) 121),Z3424,Z4111⟩⟩,⟨⟨(R u1 Z43 1),Z1051,(R u57 Z2499 57),Z3823⟩,⟨(R u7 Z339 7),Z1435,(R u114 Z2784 114),Z3936⟩,⟨Z557,(R Z1865 u108 108),(R u121 Z3150 121),Z4023⟩,⟨(R u1 Z821 1),Z2195,Z3488,Z4148⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1120,(R (R u114 Z2589 114) u122 122),Z3864⟩,⟨(R u1 Z401 1),Z1534,(R u56 Z2862 56),Z3958⟩,⟨(R Z596 u108 108),(R u37 Z1907 37),(R (R u63 Z3232 63) u64 64),(R Z4047 u27 27)⟩,⟨Z891,Z2242,Z3568,Z891⟩⟩,⟨⟨Z179,(R u56 (R u32 Z1200 32) 56),(R Z2645 u123 123),Z3886⟩,⟨Z469,(R u37 (R u1 Z1678 1) 37),(R u121 Z2939 121),Z3980⟩,⟨Z684,Z2022,Z3339,Z4084⟩,⟨Z917,Z2345,Z3654,Z917⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z996 u28 28) u52 52),(R Z2459 u64 64),Z3759⟩,⟨Z293,(R (R (R Z1389 u89 89) u95 95) u123 123),(R u101 Z2740 101),Z3918⟩,⟨Z520,Z1799,(R (R (R Z3101 u108 108) u122 122) u123 123),Z4006⟩,⟨(R u32 Z778 32),(R u121 Z2109 121),Z3432,Z4118⟩⟩,⟨⟨(R u65 Z64 65),Z1060,(R u121 (R u114 Z2519 114) 121),Z3829⟩,⟨(R u7 Z344 7),(R Z1442 u96 96),(R u114 Z2797 114),Z3942⟩,⟨(R Z567 u28 28),(R u37 Z1876 37),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4029⟩,⟨(R u65 Z847 65),(R (R Z2219 u108 108) u123 123),Z3508,Z4160⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1128,Z2594,Z3874⟩,⟨(R u65 Z424 65),Z1544,(R (R u56 Z2883 56) u64 64),(R Z3963 u27 27)⟩,⟨Z628,(R u37 Z1913 37),(R (R (R Z3315 u96 96) u120 120) u127 127),(R Z4053 u29 29)⟩,⟨(R u114 Z897 114),(R u37 Z2281 37),Z3614,(R u114 Z897 114)⟩⟩,⟨⟨Z184,(R u57 Z1245 57),(R u114 Z2677 114),Z3898⟩,⟨(R u106 Z476 106),(R u101 (R u65 Z1704 65) 101),(R u63 (R u57 Z3000 57) 63),Z3985⟩,⟨(R Z704 u110 110),Z2029,Z3375,Z4090⟩,⟨Z945,Z2382,Z3661,Z945⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1010,Z2471,Z3763⟩,⟨(R u71 Z322 71),(R (R (R Z1393 u89 89) u95 95) u123 123),Z2753,Z3924⟩,⟨Z535,Z1818,(R u57 Z3110 57),Z4012⟩,⟨Z791,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3437,Z4126⟩⟩,⟨⟨(R u65 Z69 65),Z1076,(R u121 Z2532 121),Z3833⟩,⟨(R u71 Z366 71),(R (R Z1494 u89 89) u95 95),Z2806,Z3947⟩,⟨(R Z572 u28 28),(R u101 Z1890 101),(R Z3206 u122 122),(R Z4036 u27 27)⟩,⟨Z864,Z2228,Z3519,Z864⟩⟩,⟨⟨Z157,(R u71 Z1171 71),(R Z2618 u52 52),Z3878⟩,⟨Z443,(R Z1548 u96 96),(R u57 Z2922 57),Z3968⟩,⟨Z644,(R u37 (R u7 Z1971 7) 37),Z3321,(R Z4058 u29 29)⟩,⟨Z904,(R u101 Z2317 101),Z3618,Z904⟩⟩,⟨⟨Z189,(R (R Z1312 u28 28) u58 58),(R u114 Z2687 114),Z3902⟩,⟨Z480,(R u114 Z1750 114),(R u63 (R u57 Z3011 57) 63),Z3989⟩,⟨(R u71 Z742 71),Z2048,Z3386,Z4098⟩,⟨Z954,(R u63 Z2394 63),Z3670,Z954⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z970,(R Z2434 u127 127),Z3722⟩,⟨(R Z269 u5 5),(R (R Z1336 u89 89) u122 122),(R u37 Z2703 37),(R Z3907 u29 29)⟩,⟨(R u106 Z485 106),(R u114 (R u106 Z1755 106) 114),(R (R (R Z3075 u28 28) u58 58) u64 64),Z3997⟩,⟨(R u32 Z770 32),(R u57 Z2080 57),Z3410,Z4106⟩⟩,⟨⟨(R u1 Z39 1),Z1023,(R Z2486 u108 108),Z3789⟩,⟨(R u71 (R Z333 u69 69) 71),Z1429,(R u56 Z2768 56),Z3933⟩,⟨Z546,(R Z1843 u52 52),(R u121 Z3137 121),Z4020⟩,⟨(R Z809 u96 96),Z2191,Z3469,Z4142⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1100 u30 30),(R u114 Z2583 114),Z3861⟩,⟨(R u1 Z389 1),Z1531,(R (R Z2853 u120 120) u127 127),Z3953⟩,⟨Z593,(R u101 Z1901 101),(R u63 (R u31 Z3229 31) 63),(R Z4042 u27 27)⟩,⟨Z878,Z2233,Z3563,Z878⟩⟩,⟨⟨Z162,(R u32 Z1196 32),(R Z2641 u123 123),Z3883⟩,⟨Z457,(R u37 (R u1 Z1666 1) 37),(R u57 Z2927 57),Z3975⟩,⟨(R Z675 u30 30),(R u101 (R u71 Z1999 71) 101),Z3331,Z4080⟩,⟨(R u114 Z909 114),Z2339,Z3641,(R u114 Z909 114)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z991 u28 28),Z2450,Z3752⟩,⟨Z285,(R Z1340 u122 122),(R u101 Z2734 101),Z3914⟩,⟨Z497,Z1773,Z3096,Z4003⟩,⟨(R u32 Z774 32),(R u121 (R u106 Z2100 106) 121),Z3425,Z4112⟩⟩,⟨⟨(R u1 Z44 1),Z1054,(R u57 Z2503 57),Z3826⟩,⟨(R u7 Z340 7),Z1436,(R u114 Z2786 114),Z3939⟩,⟨Z559,(R Z1868 u108 108),Z3158,Z4024⟩,⟨(R u1 Z823 1),Z2196,Z3489,Z4150⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1124,(R (R u114 Z2591 114) u122 122),Z3866⟩,⟨Z410,Z1535,(R u56 Z2869 56),Z3960⟩,⟨(R Z597 u108 108),(R u37 Z1908 37),Z3302,(R Z4048 u27 27)⟩,⟨Z892,Z2243,Z3569,Z892⟩⟩,⟨⟨Z180,(R u56 Z1201 56),(R Z2646 u123 123),Z3895⟩,⟨(R u106 Z470 106),(R u101 (R u65 Z1692 65) 101),(R u121 Z2940 121),Z3981⟩,⟨(R Z700 u110 110),(R u56 Z2023 56),Z3351,Z4087⟩,⟨(R (R Z938 u23 23) u27 27),Z2349,Z3656,(R (R Z938 u23 23) u27 27)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z998,(R Z2460 u64 64),Z3760⟩,⟨(R (R (R u7 (R Z317 u5 5) 7) u15 15) u23 23),(R (R (R Z1390 u89 89) u95 95) u123 123),(R u101 Z2742 101),Z3919⟩,⟨Z522,Z1813,(R (R (R Z3102 u108 108) u122 122) u123 123),Z4007⟩,⟨(R Z780 u15 15),(R u106 Z2152 106),Z3433,Z4119⟩⟩,⟨⟨(R u65 Z65 65),Z1062,(R u121 (R u114 Z2523 114) 121),Z3830⟩,⟨Z360,(R Z1445 u96 96),(R u114 Z2798 114),(R Z3943 u27 27)⟩,⟨(R Z569 u28 28),(R u37 Z1882 37),Z3186,Z4031⟩,⟨(R u65 Z849 65),(R (R Z2220 u108 108) u123 123),Z3510,Z4165⟩⟩,⟨⟨Z141,(R u71 Z1161 71),Z2613,Z3875⟩,⟨(R u65 Z431 65),Z1545,(R (R u56 (R Z2884 u52 52) 56) u64 64),(R Z3964 u29 29)⟩,⟨Z631,(R u101 Z1937 101),Z3317,(R Z4054 u29 29)⟩,⟨(R u114 Z899 114),(R u37 Z2285 37),Z3615,(R u114 Z899 114)⟩⟩,⟨⟨Z185,Z1288,Z2681,Z3899⟩,⟨Z477,Z1712,(R u57 Z3001 57),Z3986⟩,⟨(R u71 Z733 71),(R u56 Z2030 56),Z3382,Z4093⟩,⟨Z947,Z2383,Z3663,Z947⟩⟩⟩,⟨⟨⟨Z35,Z1017,(R (R Z2482 u108 108) u110 110),Z3764⟩,⟨(R u71 Z327 71),Z1422,(R u56 Z2755 56),Z3925⟩,⟨Z538,Z1825,(R u57 Z3111 57),Z4014⟩,⟨Z795,(R (R (R u106 Z2168 106) u110 110) u122 122),Z3439,Z4127⟩⟩,⟨⟨(R u65 Z70 65),Z1088,(R u114 Z2568 114),Z3854⟩,⟨(R u71 Z367 71),(R (R Z1495 u89 89) u95 95),(R u56 Z2807 56),Z3948⟩,⟨Z575,(R u101 Z1895 101),(R (R Z3207 u110 110) u122 122),(R Z4037 u27 27)⟩,⟨Z865,Z2229,Z3521,Z865⟩⟩,⟨⟨Z158,(R u71 Z1174 71),(R Z2619 u52 52),Z3879⟩,⟨Z446,(R Z1552 u96 96),(R u57 Z2923 57),Z3969⟩,⟨(R Z647 u69 69),(R u37 (R u7 Z1973 7) 37),Z3322,(R Z4060 u29 29)⟩,⟨(R u114 Z905 114),(R u101 Z2320 101),Z3619,(R u114 Z905 114)⟩⟩,⟨⟨Z190,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u114 Z2688 114),Z3903⟩,⟨(R u106 Z481 106),Z1751,(R u57 Z3013 57),Z3991⟩,⟨(R u71 Z746 71),(R Z2060 u120 120),Z3388,Z4099⟩,⟨Z958,(R Z2404 u15 15),Z3689,Z958⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z971,Z2435,Z3724⟩,⟨(R Z270 u5 5),(R (R Z1337 u89 89) u122 122),(R u37 Z2706 37),(R Z3908 u29 29)⟩,⟨(R u106 Z486 106),(R u106 Z1756 106),(R (R (R Z3076 u28 28) u52 52) u58 58),Z3999⟩,⟨Z771,(R Z2086 u42 42),Z3412,Z4107⟩⟩,⟨⟨(R u1 Z40 1),(R (R (R Z1049 u5 5) u23 23) u29 29),(R (R Z2487 u108 108) u110 110),Z3791⟩,⟨Z334,Z1430,(R u56 Z2769 56),Z3934⟩,⟨Z551,(R Z1844 u52 52),(R u121 Z3138 121),Z4021⟩,⟨Z811,Z2193,Z3471,Z4144⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1102 u30 30),(R u114 Z2586 114),Z3862⟩,⟨(R u1 Z396 1),Z1532,(R (R Z2856 u120 120) u127 127),Z3955⟩,⟨(R Z594 u108 108),(R u101 (R Z1904 u69 69) 101),(R u63 (R u31 Z3230 31) 63),(R Z4043 u27 27)⟩,⟨Z881,Z2240,Z3564,Z881⟩⟩,⟨⟨Z163,(R u56 (R u32 Z1197 32) 56),(R Z2642 u123 123),Z3884⟩,⟨(R Z462 u42 42),(R u37 (R u1 Z1672 1) 37),(R u57 Z2928 57),Z3977⟩,⟨(R Z676 u30 30),(R u101 (R u71 Z2000 71) 101),Z3333,Z4082⟩,⟨(R u114 Z910 114),Z2343,Z3645,(R u114 Z910 114)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z992 u28 28) u52 52),(R Z2456 u64 64),Z3756⟩,⟨Z287,Z1375,(R u101 Z2736 101),Z3915⟩,⟨(R (R Z514 u15 15) u27 27),Z1787,(R (R (R Z3099 u108 108) u122 122) u123 123),Z4004⟩,⟨(R u32 Z775 32),(R u121 Z2102 121),Z3427,Z4116⟩⟩,⟨⟨(R u1 Z45 1),Z1056,(R Z2511 u50 50),Z3827⟩,⟨(R u7 Z341 7),Z1440,Z2788,Z3940⟩,⟨Z561,(R Z1869 u108 108),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4026⟩,⟨(R u65 Z840 65),Z2211,Z3500,Z4151⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1126,(R (R u114 Z2592 114) u122 122),Z3868⟩,⟨(R u65 Z415 65),Z1536,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3961⟩,⟨(R Z598 u108 108),(R u37 Z1909 37),(R (R (R Z3312 u96 96) u120 120) u127 127),(R Z4051 u29 29)⟩,⟨(R u114 Z894 114),Z2276,Z3570,(R u114 Z894 114)⟩⟩,⟨⟨Z181,(R u56 (R u32 Z1202 32) 56),(R u114 Z2675 114),Z3896⟩,⟨Z472,(R u101 (R u65 Z1698 65) 101),(R u121 Z2942 121),(R Z3982 u27 27)⟩,⟨(R Z701 u110 110),(R u56 Z2025 56),Z3353,Z4088⟩,⟨(R (R Z943 u23 23) u27 27),(R Z2351 u42 42),Z3658,(R (R Z943 u23 23) u27 27)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1005,(R Z2461 u64 64),Z3761⟩,⟨(R u71 Z320 71),(R (R Z1391 u89 89) u123 123),(R u101 Z2745 101),Z3920⟩,⟨Z525,Z1814,Z3105,Z4009⟩,⟨Z785,(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),Z3434,Z4122⟩⟩,⟨⟨(R u65 Z66 65),Z1067,(R u121 Z2525 121),Z3831⟩,⟨(R u71 Z362 71),(R Z1446 u96 96),Z2799,(R Z3944 u29 29)⟩,⟨(R Z570 u28 28),(R u37 (R Z1888 u5 5) 37),Z3199,Z4032⟩,⟨(R u65 Z853 65),(R (R Z2221 u108 108) u123 123),Z3512,(R u65 Z853 65)⟩⟩,⟨⟨Z155,(R u71 Z1165 71),(R Z2615 u52 52),Z3876⟩,⟨(R Z436 u89 89),Z1546,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3966⟩,⟨Z635,Z1958,Z3318,(R Z4055 u29 29)⟩,⟨Z901,(R u101 Z2313 101),Z3616,Z901⟩⟩,⟨⟨Z187,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2682,Z3900⟩,⟨Z478,(R (R Z1737 u42 42) u50 50),(R u57 Z3002 57),Z3987⟩,⟨(R u71 Z736 71),(R u56 Z2031 56),Z3384,Z4094⟩,⟨Z948,(R u63 Z2385 63),Z3665,Z948⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1018,(R (R Z2483 u108 108) u110 110),Z3773⟩,⟨(R u71 Z330 71),Z1423,(R u56 Z2757 56),Z3926⟩,⟨Z540,(R Z1839 u52 52),(R u63 (R u57 Z3116 57) 63),Z4015⟩,⟨Z797,(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),Z3443,Z4128⟩⟩,⟨⟨(R u65 Z71 65),Z1089,(R u114 Z2570 114),Z3858⟩,⟨(R u71 Z368 71),(R (R Z1496 u89 89) u95 95),(R u63 (R u56 Z2808 56) 63),Z3949⟩,⟨Z578,(R u101 Z1896 101),(R (R Z3209 u110 110) u122 122),(R Z4038 u27 27)⟩,⟨Z866,Z2230,Z3528,Z866⟩⟩,⟨⟨Z159,Z1182,Z2627,Z3880⟩,⟨Z451,(R u32 (R u31 Z1614 31) 32),(R u57 Z2924 57),Z3970⟩,⟨Z652,(R u37 (R u7 Z1974 7) 37),Z3324,(R Z4062 u29 29)⟩,⟨(R u114 Z906 114),(R Z2325 u110 110),Z3620,(R u114 Z906 114)⟩⟩,⟨⟨Z247,Z1325,(R u114 Z2689 114),Z3904⟩,⟨(R u106 Z482 106),(R u114 (R u106 Z1752 106) 114),Z3052,Z3992⟩,⟨(R u71 Z749 71),(R Z2061 u120 120),Z3390,Z4100⟩,⟨Z961,Z2409,Z3701,Z961⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z973,Z2437,Z3742⟩,⟨(R Z272 u5 5),(R (R Z1338 u89 89) u122 122),(R u37 Z2710 37),Z3911⟩,⟨Z487,(R u114 (R u106 Z1758 106) 114),(R (R (R Z3077 u28 28) u52 52) u64 64),(R Z4000 u27 27)⟩,⟨(R u32 Z772 32),(R u121 (R u106 Z2093 106) 121),Z3415,Z4109⟩⟩,⟨⟨(R u1 Z41 1),Z1050,Z2488,Z3792⟩,⟨(R u7 Z335 7),Z1434,Z2773,Z3935⟩,⟨Z553,Z1847,(R u121 Z3149 121),Z4022⟩,⟨(R u1 Z814 1),Z2194,Z3472,Z4145⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1109,(R (R u114 Z2588 114) u122 122),Z3863⟩,⟨(R u1 Z398 1),Z1533,(R (R Z2857 u120 120) u127 127),Z3957⟩,⟨(R Z595 u108 108),Z1905,(R u63 (R u31 Z3231 31) 63),(R Z4045 u27 27)⟩,⟨(R Z887 u50 50),Z2241,Z3566,(R Z887 u50 50)⟩⟩,⟨⟨Z164,(R u32 Z1199 32),(R Z2644 u123 123),Z3885⟩,⟨Z467,(R u37 (R u1 Z1677 1) 37),(R (R u57 Z2929 57) u58 58),Z3978⟩,⟨(R Z678 u30 30),Z2011,Z3335,Z4083⟩,⟨Z911,Z2344,Z3651,Z911⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z995 u28 28) u52 52),(R Z2458 u64 64),Z3758⟩,⟨Z290,(R (R Z1388 u89 89) u95 95),(R u101 Z2738 101),Z3916⟩,⟨(R (R Z519 u15 15) u27 27),Z1788,(R (R Z3100 u122 122) u123 123),Z4005⟩,⟨(R u32 Z777 32),(R u121 Z2106 121),Z3430,Z4117⟩⟩,⟨⟨(R u65 Z63 65),Z1058,(R u121 (R u114 Z2516 114) 121),Z3828⟩,⟨(R u7 Z343 7),(R Z1441 u96 96),(R u114 Z2796 114),Z3941⟩,⟨Z564,(R Z1870 u108 108),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4027⟩,⟨(R u65 Z843 65),(R (R Z2217 u108 108) u123 123),Z3501,Z4159⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1127,(R (R u114 Z2593 114) u122 122),Z3873⟩,⟨(R u65 Z418 65),Z1543,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3962⟩,⟨(R (R (R Z625 u5 5) u15 15) u29 29),(R u37 Z1911 37),(R (R (R Z3314 u96 96) u120 120) u127 127),(R Z4052 u29 29)⟩,⟨Z895,(R u37 Z2278 37),Z3613,Z895⟩⟩,⟨⟨Z183,(R u57 Z1244 57),(R u114 Z2676 114),Z3897⟩,⟨(R u106 Z473 106),(R u101 (R u65 Z1703 65) 101),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),(R Z3983 u29 29)⟩,⟨(R Z703 u110 110),(R u56 Z2028 56),Z3372,Z4089⟩,⟨Z944,(R Z2354 u42 42),Z3660,Z944⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1006,Z2469,Z3762⟩,⟨(R u71 Z321 71),(R (R Z1392 u95 95) u123 123),Z2748,Z3923⟩,⟨Z529,Z1817,(R u63 (R u57 Z3106 57) 63),Z4010⟩,⟨Z788,(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z3436,Z4123⟩⟩,⟨⟨(R u65 Z67 65),(R Z1072 u69 69),(R u121 Z2529 121),Z3832⟩,⟨(R u71 Z365 71),Z1493,(R Z2803 u120 120),Z3946⟩,⟨(R Z571 u28 28),(R u101 Z1889 101),(R (R Z3205 u110 110) u122 122),(R (R Z4034 u27 27) u29 29)⟩,⟨(R Z859 u89 89),(R Z2222 u123 123),Z3515,(R Z859 u89 89)⟩⟩,⟨⟨Z156,(R u71 Z1167 71),(R Z2616 u52 52),Z3877⟩,⟨Z440,(R Z1547 u96 96),(R u57 Z2919 57),Z3967⟩,⟨Z637,(R u37 (R u7 Z1962 7) 37),Z3319,(R Z4057 u29 29)⟩,⟨(R u114 Z903 114),(R u101 Z2316 101),Z3617,(R u114 Z903 114)⟩⟩,⟨⟨Z188,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2683,Z3901⟩,⟨(R u106 Z479 106),(R u106 Z1749 106),(R u63 (R u57 Z3010 57) 63),Z3988⟩,⟨(R u71 Z740 71),Z2033,Z3385,Z4097⟩,⟨Z952,(R u63 Z2388 63),Z3666,Z952⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1019,(R (R Z2484 u108 108) u110 110),Z3784⟩,⟨(R u71 Z331 71),Z1424,Z2762,Z3929⟩,⟨Z541,(R Z1841 u52 52),(R u63 (R u57 Z3117 57) 63),(R Z4017 u27 27)⟩,⟨Z799,Z2170,Z3446,Z4129⟩⟩,⟨⟨Z87,(R Z1097 u30 30),(R u114 Z2577 114),Z3859⟩,⟨(R u71 Z369 71),(R Z1498 u89 89),(R u63 (R u56 Z2811 56) 63),Z3950⟩,⟨Z580,(R u101 Z1898 101),(R (R Z3210 u110 110) u122 122),(R Z4039 u27 27)⟩,⟨Z869,Z2231,Z3531,Z869⟩⟩,⟨⟨Z160,(R u32 Z1193 32),Z2630,Z3881⟩,⟨Z452,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R u57 Z2925 57),Z3972⟩,⟨Z670,(R u101 (R u71 Z1988 71) 101),Z3327,(R Z4063 u29 29)⟩,⟨Z907,Z2332,Z3632,Z907⟩⟩,⟨⟨Z261,Z1326,Z2693,(R Z3905 u27 27)⟩,⟨Z483,(R u106 Z1753 106),(R (R (R Z3073 u52 52) u58 58) u64 64),Z3994⟩,⟨Z758,Z2064,Z3395,Z4103⟩,⟨Z964,Z2415,Z3716,Z964⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472505 ok2472505)
