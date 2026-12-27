import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2478316 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139648178307096) (lf 155653) (lf 155653)) (lf 1368103) (lf 6241755149) (lf 8523833451)) (node (node (lf 1433745) (lf 139650191573046) (lf 1433745) (lf 1433745)) (lf 12819243183) (lf 1777753) (lf 3260687)) (node (lf 30238247673875) (lf 104465886920854) (lf 15772459235) (lf 3277119)) (node (lf 14966579351) (lf 1441187619047604256) (lf 59930162339885) (lf 3457393))) (node (node (node (lf 2483101701) (lf 94569274638376) (lf 2483101701) (lf 2483101701)) (lf 100617059360931) (lf 1827023) (lf 2105565)) (node (node (lf 9731940489) (lf 117660629778496) (lf 9731940489) (lf 9731940489)) (lf 4362477609) (lf 6376087579) (lf 3244315)) (node (lf 118209782210711) (lf 1532077) (lf 1044961022799544484) (lf 3342663)) (node (lf 2214797329) (lf 11953868503918561476612) (lf 110621361574202983892762670) (lf 3408255))) (node (node (node (lf 581639) (lf 102266124582956) (lf 581639) (lf 581639)) (lf 10920940892388331913224) (lf 14295916691) (lf 1153061709118554302)) (node (node (lf 46730922074131) (lf 14227767375) (lf 46730922074131) (lf 46730922074131)) (lf 3959840787) (lf 14832803997) (lf 3375401)) (node (lf 32437673631771) (lf 69823350956091) (lf 1071984270166769830) (lf 3539287)) (node (lf 15235063971) (lf 13356277897) (lf 1007735) (lf 12482723847))) (node (node (node (lf 11342585993) (lf 13893009460) (lf 11342585993) (lf 11342585993)) (lf 11068262641749675245580) (lf 990910679573102740) (lf 3350935)) (node (node (lf 86321931657349) (lf 139652339056726) (lf 86321931657349) (lf 86321931657349)) (lf 169328347742228) (lf 6376071201) (lf 3375413)) (node (lf 10478164982626875817996) (lf 140200686117051) (lf 1908905) (lf 3424613)) (node (lf 29140078338053) (lf 1794253) (lf 1728691) (lf 17046757502)))) (node (node (node (node (lf 1204357) (lf 100066027552796) (lf 1204357) (lf 1204357)) (lf 56628003282983) (lf 15906513101) (lf 8255135803)) (node (node (lf 1433759) (lf 12482895930) (lf 1433759) (lf 1433759)) (lf 16040452263) (lf 5973385241) (lf 3358995)) (node (lf 47832447000599) (lf 11584834533905444192282) (lf 15772442787) (lf 3440961)) (node (lf 35736342749213) (lf 141300197744817) (lf 15906480301) (lf 3359091))) (node (node (node (lf 2483200005) (lf 105564391079976) (lf 2483200005) (lf 2483200005)) (lf 8486285992611741450374) (lf 5436448785) (lf 69827243663455)) (node (node (lf 14027202705) (lf 1695811) (lf 14027202705) (lf 14027202705)) (lf 106114751783081) (lf 14967070875) (lf 3391773)) (node (lf 10330320810210796666888) (lf 1581237) (lf 56631493189671) (lf 3342667)) (node (lf 88521223381137) (lf 15369674949) (lf 1144045712696787118) (lf 3539327))) (node (node (node (lf 1630343) (lf 13892943916) (lf 1630343) (lf 1630343)) (lf 1044931881915957384) (lf 46734814781461) (lf 2105599)) (node (node (lf 29139004497941) (lf 15301640271) (lf 29139004497941) (lf 29139004497941)) (lf 12148170899) (lf 6376087639) (lf 3522857)) (node (lf 50031738724379) (lf 69823350956079) (lf 57731273498665) (lf 3277151)) (node (lf 1351717) (lf 15637979273) (lf 1007715) (lf 1597575))) (node (node (node (lf 15944059559941) (lf 126455917625396) (lf 15944059559941) (lf 15944059559941)) (lf 15906218149) (lf 103367511432038939215151174) (lf 3514795)) (node (lf 117108257235077) (lf 34638307680279) (lf 1585318752055656528) (lf 3506485)) (node (lf 4228128799) (lf 105015911309487) (lf 7181459499) (lf 3359079)) (node (lf 99517413499043) (lf 1794243) (lf 8523800631) (lf 98966247473176)))) (node (node (node (node (lf 1335431) (lf 13087506460) (lf 1335431) (lf 1335431)) (lf 56628540203047) (lf 8707854109071898083468) (lf 2056379)) (node (node (lf 1187857) (lf 125356808634426) (lf 1187857) (lf 1187857)) (lf 35737416622121) (lf 1777879) (lf 3277079)) (node (lf 84023517438318590189256710) (lf 11585104749883086422042) (lf 13134568226422340206660) (lf 3547567)) (node (lf 4362346527) (lf 811075) (lf 8523735147) (lf 3539315))) (node (node (node (lf 11074084997) (lf 13892911144) (lf 11074084997) (lf 11074084997)) (lf 22542605918217) (lf 5839167571) (lf 14093884496544902529118)) (node (node (lf 12013707411) (lf 14362001475) (lf 12013707411) (lf 12013707411)) (lf 1466419) (lf 51133398294557) (lf 3391779)) (node (lf 10330573015638421438472) (lf 1482925) (lf 108203214782563847118798886) (lf 3424597)) (node (lf 2617548835) (lf 8412670172895966150788) (lf 7449747505) (lf 10470088732))) (node (node (node (lf 22541666164741) (lf 126455380754476) (lf 22541666164741) (lf 22541666164741)) (lf 32438613270563) (lf 12544182333624451366932) (lf 3162371)) (node (node (lf 46732801155093) (lf 17046683727) (lf 46732801155093) (lf 46732801155093)) (lf 12550824099) (lf 6376054815) (lf 3309867)) (node (lf 10404368998033204142098) (lf 69823216705591) (lf 15638257893) (lf 3408225)) (node (lf 29140078338083) (lf 1044949476048404616) (lf 811059) (lf 14228185172))) (node (node (node (lf 9887652997286160605188) (lf 12214362166) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 4228259887) (lf 103367511432038939215052822) (lf 3211529)) (node (lf 117110136348821) (lf 11437512784544503578646) (lf 1585317652275527712) (lf 3424567)) (node (lf 6375596055) (lf 140200551833759) (lf 16040943787) (lf 3506535)) (node (lf 125906229469349) (lf 5436448837) (lf 17248887001) (lf 10201096216)))) (node (node (node (node (lf 873787397950718084) (lf 117658213859356) (lf 873787397950718084) (lf 873787397950718084)) (lf 100616656707747) (lf 778319) (lf 17249034477)) (node (node (lf 3288473609) (lf 13087801408) (lf 3288473609) (lf 3288473609)) (lf 26941055115281) (lf 14564368537) (lf 3473689)) (node (lf 118207768879251) (lf 1581243) (lf 13134568224772871192612) (lf 3342661)) (node (lf 35736342732817) (lf 1859779) (lf 8523735087) (lf 3219847))) (node (node (node (lf 13221798021) (lf 126455112319016) (lf 13221798021) (lf 13221798021)) (lf 10920940892388331929636) (lf 5839151123) (lf 14093884494345342271550)) (node (node (lf 7748434236364146507923) (lf 15435874371) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3557187603) (lf 51132995575837) (lf 3211559)) (node (lf 972861642219094152) (lf 1564735) (lf 128108608413863) (lf 3359063)) (node (lf 6644097059) (lf 15503909063) (lf 1657385143260479536) (lf 12080021511))) (node (node (node (lf 92918464454789) (lf 105565196386356) (lf 92918464454789) (lf 92918464454789)) (lf 10994736881380318601250) (lf 117112149942421) (lf 3252619)) (node (node (lf 46732801122309) (lf 126458065109076) (lf 46732801122309) (lf 46732801122309)) (lf 169328347856932) (lf 1144036915530023070) (lf 3522861)) (node (lf 1286173) (lf 69823216672799) (lf 15638257833) (lf 3514795)) (node (lf 55528357437477) (lf 876635) (lf 2056403) (lf 15301927012))) (node (node (node (lf 385055) (lf 116560447045686) (lf 385055) (lf 385055)) (lf 4228243495) (lf 999917878962176150) (lf 3244301)) (node (lf 7822230220957683957892) (lf 100617327796375) (lf 6778806307) (lf 3359035)) (node (lf 14966595743) (lf 35738356162593) (lf 59930565189677) (lf 3285391)) (node (lf 8412490009117514285188) (lf 6241755205) (lf 1900760) (lf 116558433779736))))) (node (node (node (node (node (lf 286739) (lf 92369446043676) (lf 286739) (lf 286739)) (lf 30239321546787) (lf 100344827939109294114897932) (lf 8523833435)) (node (node (lf 1695889) (lf 105565599039546) (lf 1695889) (lf 1695889)) (lf 16040468655) (lf 5973401685) (lf 3293455)) (node (lf 47830433718291) (lf 855784546461073558) (lf 15369789603) (lf 3350935)) (node (lf 14966841503) (lf 1441187619047604256) (lf 15906726117) (lf 3482023))) (node (node (node (lf 4630585349) (lf 98967321215016) (lf 4630585349) (lf 4630585349)) (lf 127005338427555) (lf 1958095) (lf 1941725)) (node (node (lf 10805715081) (lf 125357211287616) (lf 10805715081) (lf 10805715081)) (lf 3288670225) (lf 8255135771) (lf 3277083)) (node (lf 6715326495144419672198) (lf 1532061) (lf 1062977070777794724) (lf 3162443)) (node (lf 4362346521) (lf 11953940561512599404548) (lf 140203773485287) (lf 3441023))) (node (node (node (lf 1122439) (lf 105564659515436) (lf 1122439) (lf 1122439)) (lf 792726454291169416) (lf 14698602707) (lf 1153061709118423230)) (node (node (lf 29139004465171) (lf 14228774996) (lf 29139004465171) (lf 29139004465171)) (lf 12282405043) (lf 14832738461) (lf 3408169)) (node (lf 50029859676187) (lf 35738356211759) (lf 1071983720075411622) (lf 3359067)) (node (lf 11476983971) (lf 14564253833) (lf 974947) (lf 12483354682))) (node (node (node (lf 11342651529) (lf 116560312827956) (lf 11342651529) (lf 11342651529)) (lf 11068532859376786292772) (lf 1761367) (lf 3416479)) (node (node (lf 99516339658901) (lf 126459138850916) (lf 99516339658901) (lf 99516339658901)) (lf 12148056213) (lf 6376005665) (lf 3391797)) (node (lf 10478164982626875768844) (lf 106115691372719) (lf 1925227) (lf 3457381)) (node (lf 55528894341157) (lf 1925325) (lf 137454121795762) (lf 85772107743256)))) (node (node (node (node (lf 1335429) (lf 102265050841116) (lf 1335429) (lf 1335429)) (lf 56628540153895) (lf 14832738501) (lf 2089211)) (node (node (lf 1695903) (lf 13893058618) (lf 1695903) (lf 1695903)) (lf 16040583343) (lf 14564384981) (lf 3490067)) (node (lf 47832446984211) (lf 11585104751532957909034) (lf 1876069) (lf 3473729)) (node (lf 2214846493) (lf 565315) (lf 1067481769849749676) (lf 3391859))) (node (node (node (lf 4630683653) (lf 11274838056) (lf 4630683653) (lf 4630683653)) (lf 8486322024707295297670) (lf 663569) (lf 69827243663423)) (node (node (lf 1812127763) (lf 1695939) (lf 1812127763) (lf 1812127763)) (lf 97318390276241) (lf 1810525) (lf 3440925)) (node (lf 10330573015638421454868) (lf 12953428125) (lf 65428391780391) (lf 3440973)) (node (lf 106113677861009) (lf 14295801989) (lf 7449976913) (lf 10200743943))) (node (node (node (lf 1122313) (lf 116559775957036) (lf 1122313) (lf 1122313)) (lf 1044931881915941000) (lf 51132995510293) (lf 17249067201)) (node (node (lf 46731190542357) (lf 15302516836) (lf 46731190542357) (lf 46731190542357)) (lf 12550856883) (lf 8523604059) (lf 3162411)) (node (lf 50029859659795) (lf 69823350956063) (lf 7047274537) (lf 3318163)) (node (lf 24741763391523) (lf 15638143185) (lf 1007699) (lf 1695751))) (node (node (node (lf 24740957921293) (lf 139650057355316) (lf 24740957921293) (lf 24740957921293)) (lf 1433647) (lf 103366625961301253300994070) (lf 3547567)) (node (lf 117110136316053) (lf 34638307581975) (lf 1585318752055656480) (lf 3522869)) (node (lf 2080595991) (lf 105015911309471) (lf 109412288176133265261609002) (lf 3408231)) (node (lf 125906229436579) (lf 1925315) (lf 7986798679) (lf 100065759117336)))) (node (node (node (node (lf 1335443) (lf 10469629980) (lf 1335443) (lf 1335443)) (lf 88858040197222780681601030) (lf 1695823) (lf 17114816747)) (node (node (lf 1140957193) (lf 126456320278586) (lf 1140957193) (lf 1140957193)) (lf 3288719401) (lf 14564384921) (lf 3375385)) (node (lf 84023517546408279781031942) (lf 9224227823600260169882) (lf 13134568226422340206628) (lf 3178821)) (node (lf 18143888220177) (lf 1614019) (lf 7449960495) (lf 3252619))) (node (node (node (lf 13221568645) (lf 116559507521576) (lf 13221568645) (lf 13221568645)) (lf 26940786663433) (lf 6107603027) (lf 14093884496544902529086)) (node (node (lf 10403111059) (lf 14362894422) (lf 10403111059) (lf 10403111059)) (lf 3691421747) (lf 6241820749) (lf 3424547)) (node (lf 84122774184073) (lf 1482909) (lf 108203214755541699262988326) (lf 3473749)) (node (lf 2885984291) (lf 1630279) (lf 7315529777) (lf 11274616839))) (node (node (node (lf 22541666230281) (lf 139649520484396) (lf 22541666230281) (lf 22541666230281)) (lf 58827831877675) (lf 12544200349672429617172) (lf 3187075)) (node (node (lf 29139004465157) (lf 17047347326) (lf 29139004465157) (lf 29139004465157)) (lf 12550824083) (lf 8523603999) (lf 3391789)) (node (lf 10404369013426501148690) (lf 69823216705583) (lf 128108608659625) (lf 3440993)) (node (lf 55528894275619) (lf 1044953874094915720) (lf 679987) (lf 14362001415))) (node (node (node (lf 9887797112474236461060) (lf 13087719478) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 7449485359) (lf 122610110881943) (lf 3227913)) (node (lf 6641530511650192507012) (lf 11437512780695877238806) (lf 1859683) (lf 3473719)) (node (lf 6375858207) (lf 7084410014100092207262) (lf 1941613) (lf 3539303)) (node (lf 125905424130181) (lf 6241787981) (lf 17181769944) (lf 13087473688)))) (node (node (node (node (lf 1089541) (lf 125354795368476) (lf 1089541) (lf 1089541)) (lf 100617059377319) (lf 909391) (lf 2105595)) (node (node (lf 5435957257) (lf 12885549120) (lf 5435957257) (lf 5435957257)) (lf 3288703017) (lf 14564368537) (lf 3490073)) (node (lf 100615985504407) (lf 12550840477) (lf 13134568226422339960868) (lf 3211591)) (node (lf 2214830097) (lf 1613893) (lf 69826438324327) (lf 3416479))) (node (node (node (lf 73735) (lf 139649252048936) (lf 73735) (lf 73735)) (lf 89464347790445215167578120) (lf 6107586579) (lf 141304358887615)) (node (node (lf 1220629) (lf 15436636262) (lf 1220629) (lf 1220629)) (lf 3959873587) (lf 14832853205) (lf 3227943)) (node (lf 972865490711134344) (lf 35738356244535) (lf 1071984270166999238) (lf 3408215)) (node (lf 87650737709102135901454371) (lf 8486466157489704943750) (lf 1657385143260282928) (lf 12080701492))) (node (node (node (lf 10268778629) (lf 12080144436) (lf 10268778629) (lf 10268778629)) (lf 1053937981860438178) (lf 990910679573217476) (lf 3260675)) (node (node (lf 99516071190675) (lf 139652204838996) (lf 99516071190675) (lf 99516071190675)) (lf 169328347856916) (lf 6376104017) (lf 3359023)) (node (lf 18143888236557) (lf 96114251527134608856825886) (lf 1908965) (lf 3539297)) (node (lf 29139809902597) (lf 12175328519692063703106) (lf 2056371) (lf 15435874311))) (node (node (node (lf 9961593105864873607174) (lf 117659958689846) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449468967) (lf 972895731106496662) (lf 3162383)) (node (lf 7822230220957885309060) (lf 104465887019174) (lf 7181492323) (lf 3391803)) (node (lf 10671579287) (lf 1441187619047604256) (lf 7315693645) (lf 3375473)) (node (lf 8412526037914533249156) (lf 7315497029) (lf 17181769944) (lf 117657945423896))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 94568469331996) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56627600613411) (lf 14027432133) (lf 8523833403)) (node (node (lf 1302663) (lf 12482797626) (lf 1302663) (lf 1302663)) (lf 16040452267) (lf 48934106603545) (lf 3326223)) (node (lf 30238650343447) (lf 1531963) (lf 15772475619) (lf 3375425)) (node (lf 1318945) (lf 175926222913568) (lf 15906676941) (lf 3506545))) (node (node (node (lf 2483134469) (lf 100066832859176) (lf 2483134469) (lf 2483134469)) (lf 127005875298467) (lf 1712209) (lf 140754267504860)) (node (node (lf 14026940553) (lf 126456722931776) (lf 14026940553) (lf 14026940553)) (lf 4362477585) (lf 104576584825608357357961242) (lf 3326235)) (node (lf 7895918115861830975622) (lf 12953493677) (lf 1892455) (lf 3195211)) (node (lf 4362346513) (lf 14295867589) (lf 140203773452463) (lf 3473791))) (node (node (node (lf 1237127) (lf 13087637548) (lf 1237127) (lf 1237127)) (lf 1044931881915957412) (lf 14430134419) (lf 1153061708313116862)) (node (node (lf 46732801122323) (lf 14362001487) (lf 46732801122323) (lf 46732801122323)) (lf 12550840499) (lf 995415378645057692) (lf 3424553)) (node (lf 32437539397651) (lf 35738356211743) (lf 1908841) (lf 3473755)) (node (lf 15235080355) (lf 15637995657) (lf 974931) (lf 12885426183))) (node (node (node (lf 6198790635083801870468) (lf 117659824472116) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11068532859376786292748) (lf 48934106587207) (lf 3449251)) (node (node (lf 117108525703317) (lf 139653278580836) (lf 117108525703317) (lf 117108525703317)) (lf 99517749035156) (lf 6241853473) (lf 3424565)) (node (lf 8117288054694580748428) (lf 106115691372703) (lf 7315742763) (lf 3506533)) (node (lf 55528894275589) (lf 1794255) (lf 8523800679) (lf 92369177608216)))) (node (node (node (node (lf 1597573) (lf 105563585773596) (lf 1597573) (lf 1597573)) (lf 30239724199971) (lf 15906480325) (lf 2056427)) (node (node (lf 1695919) (lf 116560715481146) (lf 1695919) (lf 1695919)) (lf 1450033) (lf 14564384981) (lf 3211543)) (node (lf 47832447049751) (lf 11585104751532957909018) (lf 59930162520133) (lf 3506497)) (node (lf 35736342749209) (lf 581699) (lf 1957999) (lf 3424627))) (node (node (node (lf 4630814725) (lf 13087604776) (lf 4630814725) (lf 4630814725)) (lf 1384489) (lf 114912791199888) (lf 69827243532351)) (node (node (lf 82814444134824463330082835) (lf 14227767363) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 106114751733905) (lf 6241869909) (lf 3490077)) (node (lf 10330573011789929414664) (lf 1581229) (lf 61029808136231) (lf 3375445)) (node (lf 864779649745649808) (lf 15369543813) (lf 7449976881) (lf 10201653272))) (node (node (node (lf 13745036271621) (lf 117659287601196) (lf 13745036271621) (lf 13745036271621)) (lf 32438747504683) (lf 12544200349672429731908) (lf 17249067201)) (node (node (lf 29138736029701) (lf 15435874383) (lf 29138736029701) (lf 29138736029701)) (lf 12282388643) (lf 6376087583) (lf 3195179)) (node (lf 50031738740763) (lf 34638576148527) (lf 7047258153) (lf 3342687)) (node (lf 29139809902627) (lf 1044953874766020804) (lf 1007667) (lf 1695879))) (node (node (node (lf 24740957888517) (lf 102266795671606) (lf 24740957888517) (lf 24740957888517)) (lf 3288719403) (lf 103367511432038939215151126) (lf 3383707)) (node (lf 99516339626117) (lf 11437260579116744491030) (lf 1585318752055590944) (lf 3359031)) (node (lf 4228112411) (lf 140200551866551) (lf 16040960235) (lf 3424615)) (node (lf 95119098552453) (lf 1925339) (lf 7986798647) (lf 102264782405656)))) (node (node (node (node (lf 1597587) (lf 13892812828) (lf 1597587) (lf 1597587)) (lf 88859811084653856798556166) (lf 663631) (lf 17114816731)) (node (node (lf 5435957261) (lf 139650460008506) (lf 5435957261) (lf 5435957261)) (lf 4362477615) (lf 14564384921) (lf 3408153)) (node (lf 87421443301523) (lf 12953542837) (lf 107598382910851810972958756) (lf 3195205)) (node (lf 35736342732825) (lf 1630403) (lf 8523735143) (lf 3449251))) (node (node (node (lf 11074183301) (lf 117659019165736) (lf 11074183301) (lf 11074183301)) (lf 26940786647049) (lf 5704933395) (lf 14093884496544902398014)) (node (node (lf 12013723795) (lf 15301640259) (lf 12013723795) (lf 12013723795)) (lf 3959857203) (lf 6241820701) (lf 3227941)) (node (lf 7969714099905612644488) (lf 1417373) (lf 108203214782563847118569510) (lf 3490133)) (node (lf 2886000675) (lf 12027664488512300269574) (lf 7047094321) (lf 11275395112))) (node (node (node (lf 9739988966106397196292) (lf 100067638165556) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 58827831861283) (lf 121510599237843) (lf 3195139)) (node (node (lf 46731190509573) (lf 117661971955796) (lf 46731190509573) (lf 46731190509573)) (lf 1482805) (lf 105785658223678075989245982) (lf 3440941)) (node (lf 102815008776339) (lf 69823216705567) (lf 1908967) (lf 3473761)) (node (lf 29140078370853) (lf 1044953874766020744) (lf 13651140118577370775602) (lf 14362402902))) (node (node (node (lf 9887797121270329483268) (lf 12214460470) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3154468903) (lf 119311441649815) (lf 3178765)) (node (lf 7822122132367603810436) (lf 11437512784544503480342) (lf 6913040483) (lf 3506487)) (node (lf 10805829783) (lf 9371810785588751483038) (lf 7315742821) (lf 3359083)) (node (lf 125906229436549) (lf 7315529805) (lf 2097384) (lf 10201194520)))) (node (node (node (node (lf 872488965) (lf 126454307012636) (lf 872488965) (lf 872488965)) (lf 127005338443943) (lf 1712335) (lf 17248919773)) (node (node (lf 5436219409) (lf 13893107776) (lf 5436219409) (lf 5436219409)) (lf 4362477613) (lf 1777817) (lf 3522841)) (node (lf 118209782161559) (lf 1532085) (lf 1062977070778040516) (lf 3227975)) (node (lf 4362346525) (lf 55531042086981) (lf 69826438324271) (lf 3359103))) (node (node (node (lf 188423) (lf 98967589650476) (lf 188423) (lf 188423)) (lf 10920940888539839889416) (lf 14430150867) (lf 140204578824415)) (node (node (lf 15944596496403) (lf 17046683715) (lf 15944596496403) (lf 15944596496403)) (lf 3691405347) (lf 14832853149) (lf 3260711)) (node (lf 972865490711117960) (lf 35738356244527) (lf 1071984270166999206) (lf 3424599)) (node (lf 11208532131) (lf 14564253893) (lf 1657385142991847472) (lf 12214255623))) (node (node (node (lf 11342520453) (lf 13087703092) (lf 11342520453) (lf 11342520453)) (lf 1417261) (lf 990910679573217428) (lf 3293443)) (node (node (lf 117108257235091) (lf 125358687682646) (lf 117108257235091) (lf 117108257235091)) (lf 1387137825643986964) (lf 6376103969) (lf 3457327)) (node (lf 51129505521685) (lf 96114251522628260181950494) (lf 15638241449) (lf 3375461)) (node (lf 55528894308389) (lf 1695949) (lf 1859795) (lf 15436144742))) (node (node (node (lf 1187975) (lf 125356540198966) (lf 1187975) (lf 1187975)) (lf 7449600047) (lf 999917878962077846) (lf 3211535)) (node (lf 1237015) (lf 104465887019158) (lf 6913024035) (lf 3522875)) (node (lf 14966579355) (lf 175926223028272) (lf 7315693613) (lf 3408241)) (node (lf 8412526040113556504708) (lf 5167947789) (lf 17181769944) (lf 125354526933016))))) (node (node (node (node (node (lf 1106053) (lf 98966515908636) (lf 1106053) (lf 1106053)) (lf 30239724216359) (lf 14832771277) (lf 8255266875)) (node (node (lf 1433735) (lf 13087752250) (lf 1433735) (lf 1433735)) (lf 12819226791) (lf 5973401625) (lf 3457297)) (node (lf 47830836387863) (lf 34638576050203) (lf 15504007331) (lf 3408193)) (node (lf 18144022470681) (lf 17248559295) (lf 15906676909) (lf 3539313))) (node (node (node (lf 4630618117) (lf 102265856147496) (lf 4630618117) (lf 4630618117)) (lf 6715398561535624495238) (lf 663629) (lf 2089087)) (node (node (lf 14027071633) (lf 139650862661696) (lf 14027071633) (lf 14027071633)) (lf 91880723694654925561987088) (lf 14967087323) (lf 3375389)) (node (lf 1253401) (lf 12953493661) (lf 61029808365607) (lf 3244363)) (node (lf 106113677910169) (lf 15369609413) (lf 1076488969238724782) (lf 3506559))) (node (node (node (lf 1368199) (lf 11543371820) (lf 1368199) (lf 1368199)) (lf 1044928033423917192) (lf 1744981) (lf 1148555359906676926)) (node (node (lf 15944596496389) (lf 14362992726) (lf 15944596496389) (lf 15944596496389)) (lf 12148170915) (lf 1826911) (lf 3457321)) (node (lf 50029725442067) (lf 69823350956087) (lf 7047274597) (lf 3539291)) (node (lf 15235113123) (lf 15638143173) (lf 974899) (lf 12886007872))) (node (node (node (lf 1155085) (lf 125356405981236) (lf 1155085) (lf 1155085)) (lf 11068532859376786243596) (lf 47834326425623) (lf 3482023)) (node (node (lf 99516071190661) (lf 139653412798566) (lf 99516071190661) (lf 99516071190661)) (lf 1499191) (lf 5973352481) (lf 3473717)) (node (lf 1302559) (lf 140200686117047) (lf 7449960491) (lf 3539301)) (node (lf 88255274378863047984037892) (lf 1925327) (lf 8523800663) (lf 94568200896536)))) (node (node (node (node (lf 1204359) (lf 10469531676) (lf 1204359) (lf 1204359)) (lf 56628540137507) (lf 13758931085) (lf 2056411)) (node (node (lf 927837191354318982) (lf 117660227125306) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288719405) (lf 119311441764505) (lf 3227927)) (node (lf 84022336846697872777953286) (lf 11585104751532957843482) (lf 59930162274341) (lf 3522881)) (node (lf 2214846489) (lf 680003) (lf 7449960551) (lf 3473779))) (node (node (node (lf 10000343173) (lf 11274936360) (lf 10000343173) (lf 10000343173)) (lf 26940786663461) (lf 1728595) (lf 69826975096895)) (node (node (lf 10134659219) (lf 14228676692) (lf 10134659219) (lf 10134659219)) (lf 864788446912544912) (lf 6241869853) (lf 3522845)) (node (lf 10330573015638421454856) (lf 1581213) (lf 108203214782563847118798918) (lf 3391829)) (node (lf 1335331) (lf 125908377182341) (lf 7449944113) (lf 10469212167))) (node (node (node (lf 22541129293829) (lf 125355869110316) (lf 22541129293829) (lf 22541129293829)) (lf 58827026571307) (lf 12544200349672429731860) (lf 2105537)) (node (node (lf 46730922074117) (lf 15436734566) (lf 46730922074117) (lf 46730922074117)) (lf 12282388627) (lf 8523604055) (lf 3244331)) (node (lf 50031738707987) (lf 34638576148511) (lf 15638257893) (lf 3375457)) (node (lf 55528088969251) (lf 972891882010476680) (lf 811091) (lf 14227767303))) (node (node (node (lf 42334217805837) (lf 105565330604086) (lf 42334217805837) (lf 42334217805837)) (lf 3288719399) (lf 103367511405016791359471638) (lf 3178761)) (node (lf 117108525670533) (lf 11437512784544503578662) (lf 1585318751787155488) (lf 3408183)) (node (lf 4228112407) (lf 140200551833775) (lf 16846282987) (lf 3457383)) (node (lf 125905692598437) (lf 1053962173398220994) (lf 7986667575) (lf 105563317338136)))) (node (node (node (node (lf 1597603) (lf 116558702215196) (lf 1597603) (lf 1597603)) (lf 88859811120685952352403462) (lf 647239) (lf 17114816699)) (node (node (lf 2214731785) (lf 12885450816) (lf 2214731785) (lf 2214731785)) (lf 35737416605737) (lf 1777877) (lf 3424537)) (node (lf 100615582834835) (lf 12953542829) (lf 13134550210374361710628) (lf 3227973)) (node (lf 2214830105) (lf 1728707) (lf 7449927727) (lf 3187075))) (node (node (node (lf 13221666949) (lf 125355600674856) (lf 13221666949) (lf 13221666949)) (lf 57727112224777) (lf 6107619411) (lf 14093884496544365527102)) (node (node (lf 14161207443) (lf 15302418532) (lf 14161207443) (lf 14161207443)) (lf 3557187619) (lf 6241755165) (lf 3162407)) (node (lf 972865490711134356) (lf 864793395117523100) (lf 131407277777063) (lf 3539285)) (node (lf 3422871587) (lf 12027736546106338197510) (lf 1657385143260479568) (lf 11543830572))) (node (node (node (lf 9740061023700435124228) (lf 102266661453876) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 10994736874783114616866) (lf 121510330785941) (lf 3227907)) (node (node (lf 46732801187861) (lf 125358553464916) (lf 46732801187861) (lf 46732801187861)) (lf 1387137825643986964) (lf 1004422578034032798) (lf 3457325)) (node (lf 981871590655615122) (lf 69823216672815) (lf 15638257833) (lf 3490145)) (node (lf 24741763391493) (lf 1044953874766004360) (lf 2056419) (lf 15301640199))) (node (node (node (lf 918828891648401540) (lf 13893025846) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449468971) (lf 999917878962176198) (lf 3195149)) (node (lf 7822230220957885309074) (lf 93696104730988573316399126) (lf 7181475939) (lf 3522871)) (node (lf 12819112095) (lf 1581121) (lf 7315742765) (lf 3211631)) (node (lf 8412526040113757855906) (lf 5436448781) (lf 2097368) (lf 13892780056)))) (node (node (node (node (lf 1409359877) (lf 139648446742556) (lf 1409359877) (lf 1409359877)) (lf 127005875314855) (lf 1695943) (lf 2105581)) (node (node (lf 82209907429036952849055752) (lf 116561118134336) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 35737416572945) (lf 6376087635) (lf 3195163)) (node (lf 118209782145171) (lf 12550774941) (lf 1062977070778040484) (lf 3260743)) (node (lf 35736342700049) (lf 55531042021381) (lf 69826438291503) (lf 3383707))) (node (node (node (lf 319495) (lf 100067101294636) (lf 319495) (lf 319495)) (lf 10920940892388331929608) (lf 14698586323) (lf 1153061709118554334)) (node (node (lf 29138736029715) (lf 17047249022) (lf 29138736029715) (lf 29138736029715)) (lf 3691405331) (lf 14832804045) (lf 3326247)) (node (lf 1269787) (lf 35738356244511) (lf 1044962122311188646) (lf 3490135)) (node (lf 12013838499) (lf 15637995717) (lf 1657384043480219696) (lf 12214919222))) (node (node (node (lf 10268844169) (lf 12080242740) (lf 10268844169) (lf 10268844169)) (lf 26941055082509) (lf 972894631594852500) (lf 3326211)) (node (node (lf 99516339626131) (lf 126458199326806) (lf 99516339626131) (lf 99516339626131)) (lf 1387137825643986964) (lf 6376071249) (lf 3178801)) (node (lf 10478164982626875818004) (lf 106115691405495) (lf 15638241449) (lf 3391845)) (node (lf 55528088969221) (lf 1679555) (lf 1859763) (lf 17046683655))) (node (node (node (lf 1302673) (lf 126456051843126) (lf 1302673) (lf 1302673)) (lf 91277957943850287122169894) (lf 999917328870719638) (lf 3244303)) (node (lf 17044108140563) (lf 100617260679318) (lf 15504023779) (lf 3244351)) (node (lf 12819095703) (lf 175926223028256) (lf 7315497005) (lf 3441009)) (node (lf 8412526040113757855876) (lf 7315628109) (lf 2056315) (lf 126454038577176))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13aa474c29d06f9 0x13c2475c4af0992 0xbc2476c427096e 0x13441a2846d0ba6) (w 0x174417748ef821a 0x62478c20b0a62 0x1e5c36f43eb87d6 0x1e6c37146df8cf6)) (q (w 0x23d633286e491e7 0xf6c32b87930e4d 0x1e6c39748f7800a 0xfba47dc70711f3) (w 0x1c3a47ec4bb097e 0xacc16d48ff8cd6 0x240e3c187629203 0x241e28989058dce))) (q (q (w 0x1432bc6590cad 0x1d40a286790cb3 0x19f2484c16302be 0x1403d86550f32) (w 0x24360a281411217 0x243e0b1815f00da 0x1bb2488c7950e11 0x245638289138f3e)) (q (w 0xa5c105837b05de 0x1e7c3b449178bda 0x17da48dc75d1233 0x1e6c383491d8936) (w 0x248615a82da923f 0xb62491c6690e69 0x23ec227492583ba 0x24a60f182d8924f)))) (q (q (q (w 0x1a12495c1d505b1 0x1c84330c07b0cc2 0x19ec3cb866e8d0b 0x147a496c07b00ae) (w 0x1e242ea492f8392 0x24c649186e88f13 0x1b8c499c79b0d29 0x24de21e8476926b)) (q (w 0x1c12375c66b0dd5 0x10fc2f149398f3e 0x24f63ca873c9277 0x2506236893f8f46) (w 0x1e8c378c7950de1 0x251633587a89287 0x13aa4a3c1950709 0x18442f14949899e))) (q (q (w 0x253616182fc9297 0x253e3b687950f45 0xe024a8c79f0f39 0x6742754953833a) (w 0x19ac37b4955896a 0x1db63ca876c8def 0x18d24abc94f0a61 0x1e72387c70f128a)) (q (w 0x24e61c1879d9272 0x1dea4a2c79d0c65 0x25662dc863112a2 0x17e24adc43d08f5) (w 0x1d643ab495d8936 0x17d24afc70d0eaf 0x23fc1c249618a9e 0xbfc0bf812492c7))))) (q (q (q (q (w 0x1e64392496585f6 0x259e03d83db0cfa 0x1bb6376879f0d25 0x17da4b4c79f0ef5) (w 0x14242f1496b891a 0x25be4a8874e92db 0x17ca4b8c33b122d 0x25141be49738a9e)) (q (w 0x1af63bc86bc928b 0x4e24bac49d0bf9 0x193c42c497781d6 0x25de24e897692f3) (w 0x624bdc55b0bf9 0x1d82443c8870f86 0x37400c47618f2a 0x1f44461808e92fb))) (q (q (w 0x17f632785fc92ff 0x147a457c8af0031 0x1e6436649818bbe 0x260e47987068d9b) (w 0x1d7a4c2c55b0bf1 0x1e5436a491f923e 0x1e6c36949878dca 0x1a343cc869e9313)) (q (w 0x261624e89848d3f 0x117a4c5c43108a1 0x25f62ee850312fa 0x1d4a4c6c49d0bf1) (w 0x10141d8498f8cca 0x17e2202c3d507a6 0x264e24e89918ac2 0x1df44cac79b0ebd)))) (q (q (q (w 0x2666154808e932f 0x1aba36bc7830dad 0x12742fe46af8cd6 0x107420f83d48bfb) (w 0x267633386e69337 0xc024cfc177011d 0x268e10d89a186c6 0x26963b187830e65)) (q (w 0x269e16e89050a2d 0x26a61c9839507a5 0x10b24d5c3670c81 0x26b61ea83d3074a) (w 0x17d24d7c3a90a41 0x125c2fc49b18c9e 0x10124dac5611367 0xee423d49ad935a))) (q (q (w 0x26e630b8312936f 0x10b238fc7790e3d 0x266c1e983d5074e 0x26f630586249377) (w 0x102e206840b0c49 0xb824dfc37105f9 0x270e1c289c19306 0x147a354c79b0d51)) (q (w 0x13fc28e49c58b0e 0x199c37382e0938f 0x17da4e4c5170ec6 0x260c1c249cb8c9e) (w 0x114421887fa939b 0x17ca4e7c4810922 0x24c422849d18c92 0x275610d808e93a7)))))) (q (q (q (q (q (w 0x1da24ebc35f05f9 0x183c1f7476992d2 0xce41c049698c1a 0x276e2ee845c93b3) (w 0x984133856504b1 0x27762b0897484c3 0x18d24efc36d05f9 0x16542de49e1899e)) (q (w 0x130421e845c93c7 0xe024f3c0e513cb 0x1cbc19c86630e0e 0x1ab633486ac93d3) (w 0x26c2392c72507b5 0x16542db49eb8ac2 0x27be1d4851c93db 0xbc24f8c42f08f1))) (q (q (w 0x6b24f9c5e906a2 0x1e5439849f582ea 0xa2414182488e63 0x27de48282d88507) (w 0x27e62e385cd0c69 0x18da4fdc6050615 0x14c231bc6390b82 0x11b231cc4f50bca)) (q (w 0x12a426c49fd8862 0x152c478417d82fa 0x12a62f483470b2a 0xee44db85dd0a7d) (w 0x28062ac83ba93ff 0x280e152842b0b7d 0x144a502c7990ca9 0xad416c4a0789ea)))) (q (q (q (w 0x165426786369413 0x194c39183da9417 0x283e074845e941b 0xdf22b7c56f0bc5) (w 0x15442904a11868e 0x91a509c4ff0752 0x28562ae81f383e6 0x1c0634087790e01)) (q (w 0x7fa50bc07b06ba 0x1ce20fbc1f70016 0x34417041ff8f3e 0x1c8c3cb86748e73) (w 0x109c21583db00e6 0x17342e389449433 0x15241058238928b 0xf401f82f29437))) (q (q (w 0x17b410582ee943b 0x27fe2aa89fe943f 0x13fc1dc85510a7d 0x288e08e82fe9443) (w 0x1a5a512c2b51255 0x28a61bd8a279222 0x3f4515c3390256 0x1482516c2ff05f6)) (q (w 0x1d6434d4a2f875a 0x28c60eb82408d37 0x147210cc21905f5 0x3442284a33874e) (w 0x23944948852946b 0xbf251bc5850b12 0x28dc4b44a39823a 0x225415a88bf11a6))))) (q (q (q (q (w 0xe1251bc6110c16 0x156c28f4a3b833a 0x238251ec5d70392 0xa844e14a3f8862) (w 0x290e2ae883b1483 0x1204522c39b08a5 0x147a523c5f30a3a 0x20ec4298a4303de)) (q (w 0x28ec150829d033a 0x1b8c33187070bae 0x225415a8a3d05b2 0x182c43580d70c22) (w 0x291e2eb8a469487 0x291a524c4950bed 0x19a439a84b50ab6 0x290c453864f0dd2))) (q (q (w 0xad451e82d901ae 0x182c4358611112a 0x291e19c82fa9487 0x804105888106fa) (w 0x15142a7823911ce 0x175c14b8a330bb6 0x1b8c33187070d86 0x292e2ae85f49467)) (q (w 0x229c4298a331076 0xb644b4832f066a 0x184444a82b5147a 0x234c521881f10d6) (w 0x28ce30d860b117e 0xe1251ec61b0be9 0x12742fb4a438542 0x19c1e58410949b)))) (q (q (q (w 0x65c22981630736 0x17dc2fa8481096a 0x200437286650d56 0x1ba43ac8735149a) (w 0x207c06b82b505b6 0x25a4435864f065e 0x184444a88bf11a6 0x12442fb40678c16)) (q (w 0x10c4208c8e10797 0x19c2558489089e 0x1d6439a8a4d1002 0x207c06b82db0dd2) (w 0x21ac15a864f065e 0x19e3058611112a 0x1b962b08a431075 0x12042488a3f089d))) (q (q (w 0x12d40ce86e50be6 0x198c3838067114e 0x1ba433487350dc6 0x225443582b505b6) (w 0x1142334c60b0c22 0x200239ac5170b9e 0x17d4372849d0346 0xb6c37186630e0e)) (q (w 0x15f428946e3856a 0x15544738a3f89ea 0x78c37185f30a8a 0x19a440f833510a6) (w 0xb6c37386670ec6 0x21ac51988e5056a 0x19c4538611112a 0x293440040678c16))))))) (q (q (q (q (q (q (w 0x182c435806701a2 0x19a627a88e680cf 0x4aa371c4950bf1 0x19a519c4890346) (w 0x19a428940678c36 0x4aa334c5450aaa 0x19a42fa4a4f89ba 0x1b9c0f186670ec6)) (q (w 0x162451b88e510a6 0x19c2b986190b0a 0x21ac45f88d312d2 0x47423d40678c16) (w 0x1866199881e8b13 0x1cba3b1c9950d85 0x1e0c34c472f9266 0xdfa34cc1310d8e))) (q (q (w 0x1c9c1ed4933832a 0x244648886c48e4f 0x1b1251bc95f09e1 0x24441204a518f2a) (w 0x16cc2e785129223 0x32c25a84f1089e 0xca40334a53832e 0x295e47f838094ab)) (q (w 0xe1251ec5611479 0x249e15084b5124e 0x19a2333c6670d8d 0x1c1c2be86630ebe) (w 0x6742ad86e511ca 0x4040a780ac8cd3 0x1c8c002821707b6 0x19d432986510d6e)))) (q (q (q (w 0x173c2e884f500e6 0x9341298093004e 0x144c28d82410472 0x1d7c362826304ce) (w 0x198c33286890da6 0x1c1438387090cda 0x17ca0a7c57d0a9a 0x76447246538aaa)) (q (w 0x214c2fa86690ab6 0xccc30d8331103e 0x20ec52a88a700ce 0x287a033c60b147a) (w 0xb7a331c7090de2 0x13d42974665920a 0x151424b85f28cd3 0x1ade24b845a8cdb))) (q (q (w 0x236c30688fd0bb2 0x182c45f88d300ce 0x22fc4698969074a 0x1b16305806711b6) (w 0x1a7233ec67d00f5 0x1e5434b466b8cd6 0x1a760cb84f08d2f 0xa9e15386df00f5)) (q (w 0x1b4e08485ef05e1 0x113a363c99d0d8d 0x1b9616e86df8ba6 0xb72391c20105fd) (w 0x23f60ee875f8566 0x25a608281011215 0x113a4cec2b305b1 0x24543694a3d8b96))))) (q (q (q (q (w 0x295619d82bb06f6 0x12742b0806307a5 0xbf4143899e94b3 0x24d416d499f85fe) (w 0x1d8c2894a5b8262 0x297627a85491436 0x297e0978a270709 0x29860ee854d0481)) (q (w 0x298e24480d114b5 0xf6a532c91506fd 0x24c422743db8e52 0x2464360472985b6) (w 0x23842f788808d83 0x239c2f6888094cf 0x11f422184d894d3 0x263c39e444388f6))) (q (q (w 0x4240cb846d09d6 0x158403183d68e7b 0x1e4c339498f893a 0x1c5e3c987168ce7) (w 0x19463cb86510009 0x96a535c2b505bd 0x131c23c425b8ae2 0x23a536c0fd0ae3)) (q (w 0x17143944a6f8f86 0x1740f94a718b8e 0x7ce27f853a80bb 0x87610e85a50a79) (w 0x113a2d2c43108dd 0x47409d4a738b8a 0xdbc1b8808e94eb 0x2666156899886e3)))) (q (q (q (w 0x150253bc2b31255 0x20da53cc0470092 0xf3253dc1e303aa 0xd8c0474a7d8736) (w 0xecc53e436386ca 0xbec08d89d486cb 0x107c2a049d585fa 0x10c42274a7f8846)) (q (w 0x46608c84789503 0x11262e784490a2d 0x1b1e16e86c70471 0xec2541c3b908ed) (w 0x133c44743b18726 0xecc1e84a85912a 0x287a543c39b084a 0x7744274a898566))) (q (q (w 0x1a063bc86809517 0xa8c1ad870100f5 0x2834389435b8526 0x2a361dc847c8e03) (w 0x1ff2547c20105dd 0x29ba548c7e503ba 0x47423e4a6f9116 0x1b7e36f82da9527)) (q (w 0x11da54ac12105f9 0x195c3504a97898e 0x242a32bc151000a 0x1e7c3c44a99818a) (w 0x2a6e155808e8f13 0x144a54ec5d105b9 0x1e7c37c4a9f8ba2 0x1bf638886fc8df3)))))) (q (q (q (q (q (w 0x12550c9030a35 0x281434646558caa 0x1a0403d4a05800a 0x10c4084846c8d03) (w 0x2a961dc853a9547 0x1654553c4f50a61 0x5f6210817c9553 0xeea12dc28504b5)) (q (w 0x108426b4285872a 0x135e21185a88777 0x8aa26cc42109b1 0x11c113422b808e) (w 0x169e21185a6844f 0x48a114c0470451 0x1140924123808a 0x10b620e842c824b))) (q (q (w 0x442032c04300c9 0xf40894111807a 0xed602083b48227 0x1521dbc041076d) (w 0xec02b40558076 0xe861c583a080af 0x168226ac41909a9 0xe2c1d145a18836)) (q (w 0x85601f82148747 0x84a087c03d021d 0xfc10b4213807e 0x16a615d89f2842f) (w 0x2802053c0a713e9 0x12444ff49f3872a 0x27fe2428aa293eb 0x1012496c03b1259)))) (q (q (q (w 0xe644be44059352 0x23be2f788ee92fb 0x28624e7c49d139d 0xf44b44a01882a) (w 0xd6e150835a92d3 0x294a4d4c9a91359 0xa6c0a749ad8912 0x28662b684d6829f)) (q (w 0x1232fc65f0009 0x1974002465b8cb6 0x197633f807a800b 0x1ea33dc67b00f5) (w 0x1a1c04f407b8d06 0x19fe34580ac813f 0x6ea056c6890159 0x1acc0dd46838d62))) (q (q (w 0x1a1e36e827e8377 0x100a13fc6db04fd 0x1d1c25244038e56 0x1a2e3a184a48d13) (w 0x15aa252c7450949 0x1e2c2ea456b8eea 0x1ace3c685d48d63 0x175236dc7910ba9)) (q (w 0x1e7c05645d58f1e 0x9fe3cf827e815b 0x15aa345c79f0d15 0x1e0c3b7456b8f3e) (w 0x1cae3c187808dbb 0x1a1a04fc783013d 0x1d6439f46878f06 0x19fe3ac867e8e7f))))) (q (q (q (q (w 0x1a0a37dc79b0df5 0x1e6c35846838f36 0x6ee3ca81ba8d63 0x1b62359c7950d65) (w 0x1c4436446d98e22 0x1b2e3cb86ca8d93 0x19da33dc7970cf5 0x1e6438a46778f32)) (q (w 0x19563cc86548e23 0x1c7238ac7990e49 0x1e4c347471d8f26 0x1ad63c986b48d1f) (w 0x196a35dc7930d75 0x1d2c002465b8ef2 0x1ee3a5807a800b 0x1afa352c7030d49))) (q (q (w 0x1c0c32f46bf8e06 0xe661cc80188cbf 0x621c9c3930031 0xe5c00c43df87be) (w 0xe561ca8018872f 0x621f4c3e90031 0x211400c47039156 0x1d0e41680188e4b)) (q (w 0x623a2c8bf0031 0x204400c4747916e 0x1d6645d80188e97 0x623b7c8b30031) (w 0x226400c477590ba 0x1e0643980188ef3 0xfba00cc7f30031 0x341f74015802a)))) (q (q (q (w 0x5e00b83ee801b 0xed21f7c7c907dd 0xe341db43b5871a 0xed620b83b4876f) (w 0x1c0a1dbc417076d 0x107c14247038f9a 0xe560248394850b 0x27ca1f7c7cd07dd)) (q (w 0x1edc3924783883e 0x1d0e3da87428e4b 0x1d1a3a2c7e10e89 0x1ec43a547478fb2) (w 0x1d663ee87588e97 0x22ba3b7c7d50edd 0x1eec3ba478b8fa2 0x1de63e387788eeb))) (q (q (w 0x623c0c7bf0f01 0x17bc4ff40198f5a 0x1e3e15d89708f1b 0x53a3c8c9bb1351) (w 0xacc177414f83b2 0x1e5615982f08f27 0x110408a81550171 0xae432c40b985a6)) (q (w 0xdb44dc4115856e 0x14042f141558596 0x1e6647986ee8f2f 0x1e6e159879505b6) (w 0x242a3cfc5d908b9 0xc2a3e3c82f1056 0x9343e4c2ef0b82 0xbba3e8c2bb040e)))))))) (q (q (q (q (q (q (q (w 0x80446d87f38bd2 0xee42f9853f0c92 0x236446a85070aaa 0x1c1448b8a551226) (w 0xcec4998195052e 0xaec3c58329113e 0x236a408c8170ff2 0x17cc07e86490b52)) (q (w 0x23542228555136e 0x245c52a891311b2 0x24cc0ca82970e0a 0x227a416c2bb0676) (w 0x204441688458652 0x212c40b88330ff2 0x20b610089f49023 0x16a4177885d81fa))) (q (q (w 0x124446a48738bd2 0x65414b8a551133 0x212c40888451157 0x1fe44198879102e) (w 0x1a0a408c88d10c6 0x12e41ed46838b86 0x128c2e58607089e 0x25a412683090616)) (q (w 0x40406582bb0cbe 0x10541c589688947 0x32c25a84f108a6 0xbbc2e181ba915f) (w 0x22bc10181cb04a2 0x1be448982bb0fa2 0x1d5c38388f90e0a 0x14c028812b0e1a)))) (q (q (q (w 0xe1438486970262 0x6ee0ca80cb052e 0x32c17785c5124d 0x15e413148b3832a) (w 0xe8c39381d9049e 0x113c22884b90962 0x81c38988b30ba6 0x32c4b486590ca2)) (q (w 0x22244428101052e 0xaf410188b28963 0x1c1448981bb0962 0xec38388f91312) (w 0x4ac098805300a2 0xa5c1c287090d2e 0x8e2258c0cb032a 0x19240e585f30a8a))) (q (q (w 0x2214444889512d2 0xcec1a3834305d6 0x14c0288a510962 0x1c2434b812b0262) (w 0x32c0ca8297070a 0x14ec50c851e85d7 0x10140de82230c92 0x17cc2ee8445072e)) (q (w 0x15544db83b913ea 0x2134428804b01fa 0x1b4c50f81310256 0x1c1438489130d2e) (w 0x210415d833b1266 0x88e065819505d6 0x18cc215856712cd 0x18144fd84d30996))))) (q (q (q (q (w 0x200427884eb0bd2 0x192425a819d11da 0x1f443ff85550be6 0x1be44a88757143e) (w 0xdf4382870d1226 0x1fd414b82bb0676 0x1f9c3f687f10f56 0x12d40b142238446)) (q (w 0x12c225cc06b0963 0x8343e444b180da 0x12c4251892d04a2 0x4ac09881050972) (w 0x1be435488f90d2e 0x1c1438387091226 0xcec49980cb032a 0x1ecc41587e50576))) (q (q (w 0x88c4108827105e 0x1924439881e841b 0x206440e85550be6 0x1c1448986d3143e) (w 0xa5c15d833b06fa 0x201440587e31006 0x21cc400420d841a 0x1fec2aa85f30c92)) (q (w 0x244c50f87ff0906 0xaec19d837d0e0a 0x88e14b84890fda 0x287c2f9855510a1) (w 0x88c24487e68963 0x88c24487e48447 0x76451f420d841a 0x155443e887f0973)))) (q (q (q (w 0x1f262f9897b0a8a 0xe5c34681af0ca9 0x2ac23c8113088a 0x13ac0af84c709a6) (w 0x1f243248881096a 0x3f43de887110f6 0x220425a89488d1b 0x14434687c90c92)) (q (w 0x1aa4065812b0262 0x1c2434b8707132a 0x6541c2870d0eae 0x1fac4048489052e) (w 0x2044106883f104a 0x22bc1a684a2841b 0xe2c2788415007a 0x128e06584b508a6))) (q (q (w 0x220a346c29b0b7d 0x1bb42d448739396 0xca443348af825a 0x2972459c57d1146) (w 0x229445188b783b2 0x76450348bb8536 0xbbc41688a4917f 0x3f43498913143e)) (q (w 0x17a415d88af0262 0x80c4b4482d86a2 0x1be417787d1124f 0x14c02882bb1226) (w 0xe6c21283d692e3 0x1cb43a7845309e2 0x244c4b885a89353 0xd442f4804b1352)))))) (q (q (q (q (q (w 0x20b408488a09353 0x15f4451482d915e 0x26a42aa855b1176 0x32c25a8197105a) (w 0x225c44d880d114e 0x21cc2fb864f0c92 0x80c035890e905b 0x1aa417787d102c6)) (q (w 0x1a4c34a89130df2 0x272c3f748738576 0x22ee4e58842915f 0x20b24d4c9cb1051) (w 0x272c437482d8912 0x22bc45d89a9105a 0x195a106c811041a 0xc3431a82510942))) (q (q (w 0xaec2f4860513f6 0x72c1288682905b 0xcec25189710406 0x223c45888c50576) (w 0x4ac02880530212 0x23e434b87570262 0x1c1c384870d0df2 0x32c0ca83850e0a)) (q (w 0x68c52a4683852e 0x1244341880b1032 0x2192341c2970902 0x190a457c8a10652) (w 0x1b4c3c68339098e 0x220c19488569177 0x201c194880c92e3 0x229c19c86429353)))) (q (q (q (w 0x131c267887300ce 0x12d40cb873d0256 0x32c3e288971136 0x21ce08484310bde) (w 0xca419c864310d5 0x1a4c03389130da6 0x1cf409584c7099e 0x17bc06584b5032e)) (q (w 0x1cf24dcc1090862 0x26e4439473d899e 0x12044d48491115e 0x1cf2439c9710576) (w 0x12442f488a10862 0x192440684b5114e 0x1cf624088730c9e 0x1cf2439c207124d))) (q (q (w 0x1962457c8110d06 0x10ac32e890f01aa 0xbc4177810b0406 0x67447785ef09e2) (w 0x120424887fb096a 0x7fc3fa87ab0fe2 0x1c343ab87070d52 0x1c1448986f90fa2)) (q (w 0xcec15d829706fa 0x249e19487ee81ab 0x1fb43f487e301aa 0x22be1068811115e) (w 0x124443d84b51501 0x6541c2870711f2 0x26a60658481052e 0x20244d4832910dd))))) (q (q (q (q (w 0x204445788550fd6 0x42451948af841a 0x1244384884d0d2e 0x32c420833b1266) (w 0xca442149b9900a 0x20f43f3883f1372 0x22be1068811115e 0x1b4c4f9c4911069)) (q (w 0xcec49987051226 0x20a24ffc7e50576 0x200c4ff8a078652 0x22bc4118827104a) (w 0xcc4431420d841a 0x3f426389f0915f 0x21cc53982ee93e3 0x13c422984150716))) (q (q (w 0x4ac0288053096a 0x122450cc0cb0262 0x1c343ab870711f2 0x1a5c15d87051226) (w 0x65419d89330e12 0xe6c2178450947f 0x12c07e83d3136e 0x294e1dc81310256)) (q (w 0x2a8e00b80150e95 0x28fc555c331100d 0x2abe1988856955b 0xcc43f44aad955a) (w 0x2192457c8af155a 0x1d5c50c4aad8922 0x1c3448988f90d2e 0x24cc38287070e12)))) (q (q (q (w 0x2ac619d82bb032a 0xbba559c4911509 0x12240dd487390e6 0x1ec43d6833b0377) (w 0x204410687b70f86 0xa5c1be420d85ce 0xc3437d87068f63 0xe0a37dc29706fa)) (q (w 0x1f0e0d187b78542 0xbbc178885d111d 0x177423b48118da6 0xee455bc53b156b) (w 0x18cc2638a850b1a 0x155440885cd13f2 0x24644a884a91126 0xd1c1c187051226))) (q (q (w 0x225414b81a30bd2 0x21744344ab99082 0x245c2d482ef10ca 0x68c2f4891314aa) (w 0x20f44358705052e 0xaec19d83330f86 0x245e2fb86491572 0x1a7e0a8869f0221)) (q (w 0x245c55cc3330fd1 0x5400b8724922f 0x2af624888e09577 0x1c1448986d31559) (w 0x245c199883d0f62 0x245e55c833b0576 0x245c556c33310ad 0x203c416420d841a))))))) (q (q (q (q (q (q (w 0x23640dd881c922f 0x244c50f85f30aaa 0xcec15d87b10e0a 0x1a0c45588168377) (w 0x244c25841bb8376 0x212c49989b90e0a 0xcec15d81bb100a 0x287c32987fe8377)) (q (w 0x3543d887051226 0x6ec3f387f90fc6 0x23620ddc33b0576 0x245c51f88d513ea) (w 0x3f408081050402 0x17a42d48a1d05de 0x287c36989510df2 0xaec3e187051226))) (q (q (w 0x28fc46d44b18676 0x12c632484b1103e 0x212c55889b90445 0x23da258c4b1100a) (w 0x27ec476820304a6 0x1d5c0a2814905de 0x1c3437d89130df2 0x6742f486050e0a)) (q (w 0x200406a87b10446 0x1fc43d587f50fc6 0x192425887e70ff2 0x6c15d833b0376) (w 0x88c17540d5841a 0x210444687ed0d06 0x219206ac0d51016 0x1b4c19981bb8796)))) (q (q (q (w 0xaec3d887051226 0x216c41642238676 0x28741998101020a 0xaec0ac85e90b52) (w 0x1c144a886f91226 0x21aa175c33b0f62 0x88c32482eb0666 0xccc41e42238036)) (q (w 0x3545568ab90446 0x83645780d5841a 0x1600286d104ad 0x259a111c1a30705) (w 0x155429e42eb884e 0x35419a820c8963 0x83624885f281ab 0xa841be46838aaa))) (q (q (w 0x1f0e47987070df7 0xcd43f180d705b6 0x20b619d82b30ff2 0x1c1c455c1a306fd) (w 0x26e616d88af91e6 0x2ac61598a3f81a2 0xb6a3e1c33b0f85 0x32416d4ab981a2)) (q (w 0xcd43e18ab9102e 0x24aa416c2b3105a 0x1ec455fc70711e6 0x212a561c7e71583) (w 0x2b0c3e18ab91256 0x1f0e159833b105a 0xe141a3834506b5 0x23cc0ca870706fe))))) (q (q (q (q (w 0xacc19a8ab91016 0x270a1adc8890f82 0x20b614b81d50346 0x1fb4068835b1082) (w 0x35606a87c3111a 0xd6e2c682010961 0xc3426781450221 0x17a430285a90c6a)) (q (w 0x18241ed47c38576 0x94c0ad806f061a 0x1b8437c826304ce 0x15cc14d86e70dae) (w 0x1a443e180670c4a 0x66c0c586810cc2 0x25443fa87ab0fe2 0x193c19687e70fa2))) (q (q (w 0x1b8448982bb0df2 0x1f9c0ea82bb1256 0x181c185415b865a 0x198448783db04a2) (w 0x5040a4806b00de 0x1b8437c815f02c6 0x56c25a86e90d5a 0x1f4419787e301ae)) (q (w 0x244c3fa87ab0fe2 0x1fe449586e10df2 0x1fa419687e70576 0x1c4c1d189ce82b7) (w 0x15142a6867b0be6 0x16e4035806f00da 0x1f8c06b829b04ce 0x190419785730b1a)))) (q (q (q (w 0xd3440080670c4a 0x56c19c8351069e 0x1b9c49186d70e56 0x1eac15d892b0dd2) (w 0x1fa40ea87f90fea 0xca4327832d0fce 0x250c319415b8fde 0x17a4103859905de)) (q (w 0x228442e88a48317 0x1b4c50f85a905de 0x243e19688588f87 0x155455b49cf8662) (w 0x228445284910772 0x131c267858d0b2a 0x1bc43d186350c66 0x229c2f486050f86))) (q (q (w 0x1f0e15d864f0c92 0x5c00a800d0ef1 0x1cf639e85f6956f 0x227c3e18ac58666) (w 0x2b1e4e788591086 0x5c00a800d0ee9 0x20f4197873c9593 0x2b1c39ec32910c6)) (q (w 0x229a563c9cf0f86 0x2162565c64f0c92 0x2b2c44f8843158a 0x2b1c1a88acb0e7a) (w 0x10d4227473d939e 0x2b1624888a0939f 0x2ae437089130da6 0x1f0c15d889f0bee)))))) (q (q (q (q (q (w 0x2aee0068aba958f 0x286624481971431 0x14434081a114c5 0x20140a889170d46) (w 0x4140808a1d1432 0xc3425084190b52 0x18142f486350576 0x1a6c37c818b065e)) (q (w 0x244c37487571246 0xcb455c86e112a2 0x205a48bc6050576 0x23cc16b832f0192) (w 0x235442e88d89433 0x1b4c50f85a90f26 0x212c0ea8a190dde 0xaec2f48917065a))) (q (q (w 0x12442aa8a52922f 0x1b4c4268489032e 0x28764028a1f10a2 0x20743cd885d0f25) (w 0x244c3698819143e 0x16842dd4a538576 0x9c38a8a010eee 0x29c422884ad0966)) (q (w 0x204c4078a530b8a 0x1cac374892301a2 0x244c37c87d1143e 0x98c12982670dc2) (w 0x1b9c36b81d50536 0x9e24482bb1572 0x65c24484a30255 0x9c251c06b00da)))) (q (q (q (w 0x1a6c37086f901a2 0x99c37487571246 0x75414d826304a2 0xaec55c86e70dae) (w 0x1ac13340278ae6 0x9c50e42998532 0x1ba4489869b1246 0xaec0688ab90dc2)) (q (w 0x1b14312832f065a 0x1704486830c804f 0x1b412889690f2a 0x1be4133826300d6) (w 0xb5c37386d70dc2 0x1f4414d82bb0192 0xb5c37786e10df2 0x205c0ea80c91432))) (q (q (w 0x1f3c45688c11096 0xcb41978573004e 0x2b1c48b86c50c4a 0x2b12013c2bb0f86) (w 0x190c2fb84c70f1a 0x12d427545a1914e 0x131c2ddc489032e 0x1dde42988050c86)) (q (w 0x16e440c85450419 0x1904263858d0f1a 0x944251881f0c86 0xce414d826704c6) (w 0x7fc37c857306a2 0x1f0e028823c8947 0xcbc3bb81d50945 0x1b5c39585a1065a))))) (q (q (q (q (w 0x7fc34d89230eae 0x2ae437086e90dce 0x189419c82bb01a2 0x128e1a88acb0d8a) (w 0x19644b4843b0159 0xc1c128825307b6 0x99c131806f00da 0xd34330865d0576)) (q (w 0x1b5c14c829b069e 0x32416b86e10dce 0x212c19781d5102e 0x22b4460889f065a) (w 0x18942b984a30f9e 0x9c1a88acb0d8a 0xaec06a815b0e7a 0x14c0d08130804f))) (q (q (w 0x132c2698966815b 0xb5e3cc82dc82b7 0x287c44985e91021 0x29c40288872860f) (w 0x65c25a8a630256 0x15cc40582990912 0xc1c0338625065e 0x1b844898889110a)) (q (w 0x1b9c36b86e90d36 0x75415980d105ba 0xc1e327832d1082 0xd3e2dc858d0961) (w 0x1a8c08084cb02a5 0x1a0409584eb02be 0x12240568197096a 0xd641ab832f1016)))) (q (q (q (w 0x202a21dc8890f82 0x190c263832f0b76 0xce421d889500ce 0x1a6c3568757060e) (w 0x3440ea82dd0dd2 0xcb44b888410566 0x220c44687ed0c9e 0x17e2013c0d5004e)) (q (w 0x15fc0ad40d58922 0x10ee4798a24860f 0x113a251c49112f5 0x14ca2d0c78d149e) (w 0x16822ddc20b09ea 0x1ba40ff869b1246 0x42421884890dc2 0x197438e83b68b43))) (q (q (w 0x17942ca86328e7b 0x1e662aa85f88eef 0x179c4f047d18922 0x21ce2c887149023) (w 0x1f9a486c7d10ffd 0x25c62be89178662 0x12442fc855b0ffa 0x1ddc3d2872b0b72)) (q (w 0xa8440085950a96 0x193c324890d0fde 0xb04055830c93c3 0x1a4438f83b69403) (w 0xd043028a01021e 0xb9419980f4821f 0x8a4009800b037a 0x59c08785250e3f))))))))) (q (q (q (q (q (q (q (q (w 0xbf417f828706ea 0x1cfc4fe846901fa 0x18d43d487a70dfa 0x10c42f38483099e) (w 0x18141a089e10ff6 0x193c32487ef1002 0x43e3f582c30fda 0x245a0b3c1d9122d)) (q (w 0x254c3f149e18536 0x19c32083330672 0x16e42c685951002 0x1d9c4ca88ff0efa) (w 0x13d44b881670a26 0x156c3ff87fd13c2 0x249c2fa85450aaa 0x2712087c7e9021e))) (q (q (w 0x2a440b3c4ff0a9e 0x1ddc50487ff0392 0x1c14383895111e6 0xd04150837d1586) (w 0x19243f788010c0a 0x2a62493c2b50c9e 0x25c60d281cd03b6 0xd041be879d0eed)) (q (w 0x16342dc49c58c0a 0x19c31286410ae6 0xdf419c83411002 0x1b9c479872b0e0e) (w 0x12cc1ed49e19412 0x249c1e54a01895a 0x287649f84689433 0x156c2fa4a4f8c62)))) (q (q (q (w 0x278615089e094a7 0x94406280d911ed 0x98c16f85bf07ee 0x1df4303860904ce) (w 0x26543c486d90dd6 0x13d4289875d0ece 0x15f42aa87ff0bd6 0xcb43f385f50536)) (q (w 0x1fc42a689e10fde 0x10c415a87f50f56 0x1fec52987fd1522 0x1fb408789271432) (w 0x15b40de851e821f 0x14ec14484d7044e 0x249e1dc84ff1442 0xf4c279839b0a2d))) (q (q (w 0x904100804b0a7e 0xa2426b49e18472 0x20fa50cc53b0a7e 0x27840ec8a218662) (w 0xee4493887d0a9a 0x27862aa86490922 0x21fc4f0881110f5 0x25444ca8a510eee)) (q (w 0xe0c38287070e12 0x22040d186050682 0x2786150864910aa 0x21a2538c79d06f9) (w 0xa84324886b138a 0x2b0e2ad80d49533 0x2072562c6050eed 0x2b1e51980cb0666))))) (q (q (q (q (w 0x2b1451980cb0c31 0x80417f80fd158e 0x254434b8a510472 0x19241be87050e12) (w 0x186654c82c30542 0x8e4333870b0709 0xbec10081a3158f 0xb0c15086190672)) (q (w 0x3d2566c5451532 0x8a4567c0130016 0x28cc07e82fd050e 0xe1451687090d2e) (w 0x68c24483330176 0x17e456681c905ca 0x1f4454c82c30922 0x1c3c1be4a998542))) (q (q (w 0x18141a085e7099e 0x1c3e324886b10ca 0x11442f380cb1031 0xef429d858d0c66) (w 0x178c28e842f0736 0x13fc30d861f0666 0x114a1dec6050902 0xef440f80cb096a)) (q (w 0x187c199851d0736 0x1c14383895111f2 0x120427f82c306fa 0x1c3c324854f0bf2) (w 0xe5c0fa8a2e877b 0x1f8411285e3016e 0xd044a682fb00ce 0x13fc2a783bd0672)))) (q (q (q (w 0x7d638782c30c92 0x2bc172833103f1 0x259417f80090026 0xef62a682390402) (w 0x186e16187d511ba 0x2392517c6051021 0x186c51787e1077a 0x1c14384895114a2)) (q (w 0x1c3c32482c306fa 0x153456343bd8542 0xbec47282010346 0x7d41de83390682) (w 0x2a6438782c30c92 0x153c28f41f58542 0x76442643bd89fe 0x764429461b91ba))) (q (q (w 0xce430d8a2f11ca 0x1a5c51980fd05fa 0xe14382870912a2 0x2ec1de861b8346) (w 0x72419882e50c3e 0x1c3c161864903ea 0x239a0fac2a11532 0x152c4a888df145e)) (q (w 0x19241be86190e0a 0x152c56346198542 0xbec47382010346 0x192430c83390682) (w 0x1866150870f0586 0xbfc563c2870451 0xeb407a80af05fa 0x156c28f85230a06)))))) (q (q (q (q (q (w 0x187c19980bb0c36 0x18640e4833105ca 0x2a6438782c303ea 0x43c150864913c2) (w 0x32c25a844e83eb 0xccc40643ad8912 0x186647c83ad0a3f 0x186e218864f0f42)) (q (w 0x3f423686190e75 0x186c4088339129a 0x228421885e7099e 0x1224565864f0fa2) (w 0x186e3ab87848c33 0x48609084d908ed 0x144c387c9970b71 0x210c14d81d90afa))) (q (q (w 0x2b0c45184f50662 0x193c45285950a96 0xa1c38f47859596 0x27f407e82fd05fe) (w 0x133c31887a70e7e 0x17942ca87851142 0x18141618619114a 0x21bc56589790912)) (q (w 0x193c013810f03ea 0x15f44ca851283eb 0xe14420870703b2 0x2b0c44884f50662) (w 0xa843e888930a96 0x186632788830346 0x11b4349c1ff0d25 0x1c7e21884891466)))) (q (q (q (w 0x1c1c3c2c8f90759 0x2a661c2880b13c3 0x1c3425a875709d5 0x2a1419983851016) (w 0xa840d184890c32 0x43c0fa888310ae 0x7d6324864f004e 0x5c00680150f01)) (q (w 0x26543e4461990ee 0x26a40ca83850e0e 0xcc4199883f1012 0x4923e4c2a110aa) (w 0x15b42d349a9815e 0x189432085370512 0x65417d8067103e 0xdf41c283390682))) (q (q (w 0x155440888de959b 0x2ec07e812c95a3 0x72410082e505fe 0x8fe1618241047e) (w 0x18141a089c515a1 0x144a568c5f50542 0x22fc40d4ad383b2 0xb9245fc805103a)) (q (w 0xa1c0e48229159e 0x3f410082fd0472 0x22fc065812b145a 0xb0c0d185550ab6) (w 0x18942b985450902 0x1a5c5288ad100ce 0x1c1c3848951132a 0x17dc2fa8acd0e0a))))) (q (q (q (q (w 0xa8416183310666 0x21845644a2d8796 0x2b360d183849593 0xd044084acf8542) (w 0x112c0a74ad18c0a 0x98c28d84eb04a2 0x20f431f81d9098e 0x16fc19a858d084e)) (q (w 0xeb42a688070b72 0x216c3dc82a110ce 0x265447c898910be 0x1d5c385872b0e0e) (w 0x15cc52981a30e1a 0x2b4443580670c4a 0xf2c4328431090a 0x28b4567870512a2))) (q (q (w 0x202a0a7c10f0f92 0xa841998385032a 0xccc1d6880a8f93 0x23e4248888f0862) (w 0x215c2fb87c90e0e 0x144a0a7c10f029e 0x7641d687c9934a 0x22cc4518a2d89ea)) (q (w 0x15142aa855b114a 0x210c2fa88a10862 0xca4199880d0662 0x53c08785f70922) (w 0x1f260ec87c895ab 0x21a44598a2d10cd 0x10c42a285550ab6 0xcbc403849110ca)))) (q (q (q (w 0x243c41e85f70bea 0x43c0a78ad510b2 0x144a0a7c1f5004e 0x2b320fac4f50a92) (w 0x22ce49088f30e0e 0x278a34cc69914c1 0x27d41eb8893084a 0x28cc39a80fd0736)) (q (w 0x1a6c49189030e56 0x1b1c37486e70402 0x774248854d05ba 0x68c24486990096) (w 0x1972487c0d10542 0x44a4f1c3490696 0x1a5c31a8a3309a6 0xe0c382870912a2))) (q (q (w 0x45432d869113c6 0x171c2e682b70572 0x1a640288053121e 0x22143e082a101a2) (w 0x118c24481a31112 0x28b60ea89c2921f 0x23e45224ad59082 0x72438384b50a46)) (q (w 0xcd44e183851016 0x122448788910b0e 0x34415081a315aa 0x243e36e86e68a47) (w 0x4541da82dd0a5e 0x173416e4a458e3a 0x1c1c4a888f30eee 0x29144f183830e0a))))))) (q (q (q (q (q (q (w 0x224c27a85950bca 0x1a6402880530aaa 0x15142ad889103ba 0xa8406884630a46) (w 0x68c44488850f82 0xcd454c45238912 0x254431b46998346 0x10c434c4a998e0a)) (q (w 0x68c56a8523111e 0x34415088b3112a 0x138c31845238c92 0x152c2ca85e50b7a) (w 0x1b9c39586e112a2 0x22ce3e888a48d33 0x181432782db0d32 0x13aa56bc2b51596))) (q (q (w 0x124409583ad13e2 0x1a6c491875713e3 0x2ae440686e9096a 0x122432780d1066a) (w 0xd4c2bb830695b3 0x17943bb85b90c62 0x1f44452854b0b2a 0x1b9c02989510e56)) (q (w 0x210c5128a630dc2 0x1f140688ad715b2 0x1814327889b112e 0x14ea183c2b51596) (w 0x13cc2bbc3b30b1a 0x1e2445284690c62 0x1b8434c81ff12a2 0x203419a8843144a)))) (q (q (q (w 0x1814244864f032e 0x133c2f38431056a 0x24c41d646999596 0x193c19a880d1572) (w 0x28d454384ee95af 0x7fc491875708d2 0x298c37086e90096 0x1a6456b8843144a)) (q (w 0x228421885e7099e 0x1224565864f060e 0x15d40ad4307856a 0x179410485130c62) (w 0x155445284f50b2a 0x240c0568735073a 0x1b9c4a8869b1246 0xb7436386e10dd2))) (q (q (w 0x15142ad88a303ba 0x225c3e280d1060e 0x1814244864f1136 0x2282183c2b51596) (w 0x2034218819715b2 0xad4327833515ae 0x193c183829b1086 0x486090847a860f)) (q (w 0x193c29183071105 0x148e4c1837e860f 0x24ba34cc9cd1241 0x161c31289c30bae) (w 0x3440d1869915aa 0x270a497c2a1060e 0x68c34c889103ba 0xa84068892f14c7))))) (q (q (q (q (w 0xf401d812c925f 0x24bc2ad8a62825b 0x2a2a497c0d10542 0x345514a6383aa) (w 0x2a2e21883ac950f 0x148e49083410a45 0x248c2488a8b1141 0xad42f98ab90dd2)) (q (w 0xcd41968883101a 0x17940ad86309547 0x18942ff86c50b2a 0x144c2b9857b0aea) (w 0x155445284f50412 0x3443638a6100a6 0x226c44b87c50a8a 0x17fe4a881dd056a))) (q (q (w 0x1d5c3338903135a 0x1b8437486e71246 0x203415a81dd1572 0xcd419688831146) (w 0xc1c55185450ab6 0x2a8e44e8ab6935b 0x10d40a280ff0cfd 0x1c9c1ed86590cc2)) (q (w 0xad4128824d04a6 0x10cc36d414581a2 0x514293852b0c12 0x99c13185b900de) (w 0x294a295c03f056a 0x17fc451467f860e 0x2014545884c8bff 0x2ade54588de8db7)))) (q (q (q (w 0x14ac29385131169 0x16e445f8415156e 0x248c36d8a630b7e 0x2374545881a8a4f) (w 0x124436d85270afa 0x17fc19785550bee 0x14c02882391246 0x149e53185450482)) (q (w 0x144c2aa84f51125 0x149c44888410afa 0x1ba437085f50a8a 0x240c36b86670dd6) (w 0x298c17086e70e56 0xc1c49789ad0cfe 0x1b6a293c10f01a2 0x210c2fb8491065e))) (q (q (w 0x1ba449185270536 0x26b433f8a6305c2 0x43c497830701a2 0x94c5068674821f) (w 0xc1e133826300e6 0x98c037806d0289 0x1b5c374829904ce 0x5160ea87390dce)) (q (w 0x248c16e85d31469 0x145c3b387650dd6 0x9c087814e8a4f 0x23543e888d8821f) (w 0x25445688ac5029f 0xd0415083830e0a 0x192444f88db0346 0x1c041d0452b8c9e)))))) (q (q (q (q (q (w 0x98c28a82530bff 0x15f40ec88eb11da 0x236446b88d509ea 0x1442aa855b0922) (w 0x1a5c5288757047e 0x1c243868989132a 0x205c0ca83850e0e 0xca4199829b113e)) (q (w 0x17d42a288c1115a 0xcc442585f70902 0x8fe44687f90a56 0x205c06481950d31) (w 0x10ec3834515866a 0x145442581a3070a 0x1634320443b8542 0x218a28ac5b90672))) (q (q (w 0x260c16c443b8876 0x223421d87f88cff 0x1b6e2aa88d88877 0x1b9c481851309ea) (w 0x156c46b857d05b2 0xcb442581d50a8a 0x10ec44f85f510c6 0x8fc43182b50a56)) (q (w 0x43c44687f910f2 0x16544ac4027804e 0x154428e410f8a96 0xd5431a423f874e) (w 0x16442ba85b88877 0x10cc256844e8a57 0x15d427b85128e03 0x24be2d88636917f)))) (q (q (q (w 0x68c291495989de 0x16542f28630935b 0x85e35d82169517 0xbea35dc2b51571) (w 0x16f21c3c2c3070e 0x1d8c11d461b8c36 0xeb419788028477 0xb7c21886e91246)) (q (w 0x156c2488a7b106a 0x17dc2fa82b501a2 0x1d8e327832d1042 0x26b632489ad1075) (w 0x200c14e83351041 0x10c40d183ad0d32 0x1ba44918491106a 0x26b42fb80d11242))) (q (q (w 0xd0456249ad81a2 0x1d8c4d6882895ab 0x200a3b1c8330fca 0x13ac25a8ad78666) (w 0x2b4426787a70eae 0x2b6e2bd872695b3 0x1ac428988bf0866 0x9ac10981b70362)) (q (w 0xbfc35f817f06ea 0x804390871d05f6 0x1b742978531076a 0x13d43d087a5132a) (w 0x151c56a85950bca 0x1f445618839106e 0x20a4173882b105e 0x20d4413883b0c0a))))) (q (q (q (q (w 0x20ec0d1848915b2 0x209c32786491052 0x14541c041b78586 0x1cdc39988ff0e56) (w 0x2084401829d075a 0x189419883330ae6 0x68c56c883b00ce 0x151424888350862)) (q (w 0x20cc2fb84810bea 0x281c3b188230fca 0x208c41987e5036e 0x148a0dbc8270ec6) (w 0x1af4351451581a2 0x6d42508151042a 0x18cc080810504f6 0x27ec1868ad50c6a))) (q (q (w 0x1be44a885a905de 0xaec1bf87051226 0x1af630285e90676 0x9ec2b3809502b5) (w 0x18cc0b188ed09e2 0x1d5c17789fb0c6a 0x244c37c89510d52 0x24cc38287070e1a)) (q (w 0xcec15d80cb096a 0x18142f481a30912 0x1afe35987a2812b 0x20ec0d180950d79) (w 0x20bc32786491052 0x2563f2882b0f66 0xeb23b1c10913e5 0x131c3b18479085e)))) (q (q (q (w 0x254449188350c6a 0x1b8437480fd0212 0xcbc40182db0f36 0xaec3f2882301a2) (w 0x18141a885e91066 0x65c25a89f08ec7 0x1d5c45d88350912 0x244c0ff869b1246)) (q (w 0xb6c40186e10dd2 0x34441d8067065e 0x20a419488230ec6 0x209404a82bb0fca) (w 0x1d8e4138833036e 0x20cc3f289ad1045 0x200c4ff85f69177 0x2543b188bb0666))) (q (q (w 0x209c41981b7104a 0xe7438a4027804e 0x18ca04ac8bf0a36 0x18141a981b78b32) (w 0x16e421388728ec7 0x134c21d48738b7e 0xe443c4443b8c0a 0x106431848bb871e)) (q (w 0xfe41d149ad8836 0x195421a844f08a2 0x27c633d867d0e26 0x1a2a4ffca050225) (w 0x1a2e21984ad0996 0x28160c681710255 0x6360c6833f06fd 0x11422a8c551124d)))))))) (q (q (q (q (q (q (q (w 0x1142493c38f0716 0x13a21fcc44f07f2 0x13ba503c4270966 0x16e256cc4150832) (w 0x9e413e82390a1e 0xe642f14add8526 0xccc4024adf872e 0xfc42294ae18662)) (q (w 0x106c2de43f187e6 0xca428f4ae3882a 0xf401d812e8a3f 0x2b9e25684ea95cb) (w 0x62574c3410f61 0xdfa06fc0df01da 0x10ac33e40ed833a 0x4c2439c5bf10e6))) (q (q (w 0x278a575c053033e 0x144a576c1db0cb2 0xd5c33e41cf839e 0xa844214aef86b2) (w 0x3f417e4af18536 0x14c0c9813095e7 0x2bd619a87e28327 0x114257bc3410df5)) (q (w 0xf6c32f84350182 0x2be62bd85750a1e 0x22fc04a857b0e29 0x9940eb8072812b) (w 0x164c2dc41d784c6 0x2bf62b3825695f7 0x181c30483f907b5 0x77c1204aff8b96)))) (q (q (q (w 0x1445184b0180a2 0x2c0e2c7852e9463 0x1e020e7c4f9039d 0xc9440244f98592) (w 0xd9c17e4325864e 0xa7c0cf8384864f 0x2c1615d8a1e833f 0x23e41cf81df0e69)) (q (w 0xd241be4b07932a 0x6dc4b34b098522 0x2bea0dbc71515de 0x9cc11c4afb8526) (w 0x13dc5694b0b84f6 0x1a2e0a4868a961b 0xd4450f89431589 0x15544344b0f8576))) (q (q (w 0x2c4e32685f49623 0xaec51789430da5 0x61c0af4b1586a2 0x121454041878282) (w 0x251e1508946962f 0x262a58cc2c305c9 0x11144db498b890a 0xcac41e4b1b823e)) (q (w 0x1cfc37a432b900e 0x14ec1448226963b 0x15dc3184b1f8a7e 0x179c0ff895108d2) (w 0x179c26786309643 0x2c962ee845e9647 0x1952593c3a90a42 0x297215ec2bd057e))))) (q (q (q (q (w 0xafe0ec829b0afa 0x297608381031215 0x2ca616682cf0725 0x2c32595c2c305fd) (w 0x31c0984b0d8af2 0x1b7437940c780a2 0x2cbe34283b4965b 0x1d5c0958a6d09d5)) (q (w 0x8245974b318d36 0x149a597c5310a5e 0x1c74393452783ba 0x8045234b33876a) (w 0x1d433b867c948f 0x2cd60af816302da 0x173c4e9c9d305b9 0x149e0ee85270ba2))) (q (q (w 0x1c2a4ebc2cb13ad 0xe0c2988b378dba 0x2cde59b83829673 0x179410583471671) (w 0xacc1a382f09673 0x2c7658e878c9677 0x8c4e94b3d8da6 0x79416e49d38042)) (q (w 0xb740168a34967f 0x4c434a88f311f2 0x1902066c0cd13a6 0x24da4e9c2870512) (w 0x260c35d4b41891a 0x1cac3854b4386fe 0x4e40d480f8968b 0x6441bf40f98276)))) (q (q (q (w 0x117a1a2c345168f 0xea422f4b498932 0x2d3624b845e9697 0x14fa488c9110709) (w 0x19242fb4b4f89fe 0x2d4e31085f696a3 0x125c2fb445588aa 0x2d5e324864096ab)) (q (w 0x17d25acc55b1121 0x165459c4b5b8c92 0xe0a59cc54b0542 0x26025aeca1f122a) (w 0x157452582e50c3e 0xea435b498183e2 0x2d7e0cb812a8d6f 0x14c25b0c60b0bc5))) (q (q (w 0x82c2ca82f3165a 0x1a4c0954b2d8a96 0x294c4484b6388da 0xd1c3318a1096cb) (w 0x34429346638542 0x28462aa88928a4f 0x22da4d2c9a50899 0x3443cd48b7852e)) (q (w 0x2d9e4798ab88f37 0x2da606885a111f9 0x2dae23488f90e75 0x2db625a8431089e) (w 0x22345b7c49b0fd9 0x2dce32783ca96e3 0x3de07b800901f5 0x210207dc561104d)))))) (q (q (q (q (q (w 0x144c56981dd155e 0x2dde2e58b2296eb 0x2b4a5bcc49d1395 0x15f427a82e1120a) (w 0x156c413889114f6 0x15142aa88930ac2 0x32419688411362 0xcbc405832910ae)) (q (w 0x14ba5bdcb790fda 0x125c4e547698ed2 0x2dfe52687ec96fb 0x1b1432083390446) (w 0x16e42c68595112a 0x1d9c3b088ff0efe 0x224444984f515a6 0x220c150855b0aaa))) (q (q (w 0x258c3c34b8196f6 0x144c0ee8aae9707 0xce41118707132a 0x165444a86c50c82) (w 0x13d45c185b90b1a 0x156c2aa88911126 0x2dec44182a10346 0x17d45bf8b811082)) (q (w 0x77406482e0955f 0xcc419a88571016 0x23cc5b2857d1082 0x2abc15083850e0e) (w 0x2abe5bd88830346 0x2dfa5b2c8f9089d 0x15142fa4aaf955e 0x125c3294aaf955e)))) (q (q (q (w 0x2496159892496ff 0xb6a5c0c57d0b71 0x35c1c28b859306 0x12744bd4b87833a) (w 0xe8c32f87189713 0x1da63b485bc8e33 0x2ae25c5c5570be9 0x168615980d10b42)) (q (w 0x209c5c6c5610be9 0x6f458f4aaf955e 0x11b42e58810963f 0x7d60ee81f4971f) (w 0x121c36985d308d9 0x255c5054b918212 0x16542f383470416 0xe0c27385bc92af))) (q (q (w 0x1e9447f872b1727 0x2e562ca8a0b0f52 0xac430186bf0c61 0x10ac21382fb12ce) (w 0x16f4295820108ca 0x1b7439585310a5e 0x11962ca84f50bce 0x283a175c42b05d5)) (q (w 0xb344438b978756 0x80417d85e1059e 0x16f43bd89190a62 0x2c8c300860305d6) (w 0xd2c1a484650f4a 0x255c4368b950672 0x209c27a85950542 0x15542b088911126))))) (q (q (q (q (w 0x121c44687ed0ab6 0x223c54285e70906 0x22543e088851112 0x116a232c5450902) (w 0x122444689578756 0x11dc44387ed094e 0xb3c166811d0242 0x80417d83010bc2)) (q (w 0x12043b485310766 0x1fb22e0c5c90b82 0x2d0408e888d0912 0x22425cac48108fa) (w 0xecc297855b09ea 0x3ea5ccc8930a8a 0x180c17585c10542 0x2e5426386310c02))) (q (q (w 0x222448c89511732 0xd2c2a287c1110a 0x155444985e50692 0x225419c834710da) (w 0x1db43d186308b83 0x10ac1758b2f0c06 0x13d415085bd0a56 0x156c2b08891104e)) (q (w 0x22144448b95098e 0x179423185450f82 0x2e7630186309737 0x1da429584df05d6) (w 0x209c3d184f50542 0x156c2b0876d1122 0x1dec5cd83b31732 0x1f0444288890b82)))) (q (q (q (w 0x17941a4834b0a8a 0xd1c43685551126 0x15544498595112a 0x139c3b445c1912a) (w 0x23fc27a82a10706 0x15843b98891104e 0x15141d98b990ab6 0xa845c94b999126)) (q (w 0x1e9441388ff0e56 0x131c31b85610f52 0x16542f28b99172a 0x11725c9c5451126) (w 0x15545c94b958976 0x17e423285c1112a 0x220c55786490902 0xcc09c446596f6))) (q (q (w 0x178a2e0c0e908be 0x12043cc4b938a0a 0x24643bd85bc9733 0x82c59c853109ce) (w 0x224441384f50542 0x17a42a2855b0ac2 0x21b45cc88930b2a 0x225424085f908ca)) (q (w 0x2dec4418aaf0c92 0x11a42e7852e88cb 0x1b7425488269673 0x1ea43d2855d0dee) (w 0x172427a87771122 0x17343bb4b99868e 0x1db437b87a3143e 0x209c10585310ee6))))))) (q (q (q (q (w 0x224c2ca8b990ac2 0xd1c2f485f90a8a 0x192444a8b7b1106 0x15ec4b34b99955e) (w 0x17e42aa8b989737 0x28462ca8a109733 0x2cba538c2a114e1 0xa8421584e3166e)) (q (w 0x2cbc0d2838289c7 0x1dec3c3891911fe 0x179427a84e30b7a 0x1f0444485551126) (w 0x134c26782a10a8a 0x259a271c8950c6e 0x28442714b378c06 0x19242fc889514e2))) (q (q (w 0x2d645bd8883155e 0x10f422d44e38bf2 0x17e427180fa9423 0x13bc1bc85bc81f7) (w 0x1e9c3d287570e56 0xa9430d84ee89c7 0x2dd230dc42b034a 0x265430086031736)) (q (w 0x16f4271877d0c62 0xd2c3e088851112 0xa8432488950692 0x2dec4418aaf0c36) (w 0x2d6615882fa89c7 0x14c421b82010d62 0x1e843d286dd165e 0x2dd62f286030c62)))) (q (q (w 0xbac3008575021d 0x222430d84e316ea 0x151423287c1110a 0xd2c19c8b9910da) (w 0x224427a80fb0692 0x224c2f285950ab6 0x209c15088950aaa 0x2abc32485f90ac2)) (w 0x271cb7b1106 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2150098839976533167854894152990724),(6,1053962173398220933),(10,1053962173398220947),(11,1053962173398220963),(12,729666712316706840),(19,990908478737678488),(42,1188963496839159812),(43,1188972292932182020),(46,1044961018974093445),(50,756688309946753156),(51,16845357141),(61,14942214005766452543494),(74,7971868418978875625020946746196004),(79,128451320029296518781566984),(83,941357886042505367),(86,10330573020586223763473),(92,7859155235952030548115),(99,84628054184646193965113349),(102,217903139613398485610763853829),(106,1900759),(111,6678451024144356253720),(118,175926223028253),(123,954862087519273109),(124,4381525415372725074774249677324420),(125,118759738556474),(135,314473646569902882800573743145),(136,10256777031044749778962),(137,10256777044239291965458),(138,14647012061241271173124),(140,8191327264458147045523),(144,76774833298840821064843447),(145,819742003801809042),(146,963857191877664914),(150,1261056275853246471),(162,9866139701226494640779349021149481066978768789510),(167,116555078352980),(170,1148520721598988442),(173,2576128491666956894692379767996422),(179,127008962355364),(190,17047478427),(195,85837127659277656353087508),(197,38387896057571878250078249),(198,1441187618846138393),(201,84628054184644544429195281),(207,1441187617638129681),(219,34894767854672817187196531349469828086260268400646),(221,140749568655412),(231,13134568226422339739683),(235,49851485795126143728871316108232327184),(249,1071984270167023814),(250,13134568225872584024105),(251,1026919682631073957),(255,3383639),(262,17181769943),(265,10846928735012546469922),(266,10847144907794660253730),(267,14647174191377277050914),(268,855784546461098147),(270,9408884439714182324393),(273,1441187619047604249),(275,819750800968704162),(276,1035923583082487970),(277,1035927981531652258),(285,107900466539568310081847304),(287,1062976521022226637),(301,131403183644834),(304,6085460710890110692861538700902412),(319,124825649438156246720266278),(321,1076487866035806344),(322,126458200121478),(332,90673421170501635002310673),(339,1582186420220897410657437207363590),(350,14499438109751106387972),(351,463926290647719977),(363,1400648624526098452),(373,262470492148165804433898455046),(387,27404360062709763976092039114932252269254893764612),(402,106115019145244),(403,1148524020133937302),(405,869293687619026972),(418,175926222970911),(423,111229698818212720385261616),(429,127008760520743),(433,7600927858112060326022),(434,1044953874764980293),(440,9408767324130752200838),(451,1157531219388702886),(457,887298196832829572),(458,109412279795844),(459,950348591616016516),(460,1022406185653944452),(464,1459212463857246212),(465,1459221259950268420),(470,1531270608053313561),(472,1026937276964839556),(474,21878194247),(475,21878325319),(477,122610177982622),(478,129757876101284),(485,2097367),(493,15053020595190753755202),(495,923326993851793540),(500,986377388634980484),(501,1058434982672908420),(503,128657491853447),(504,12544182333624384331796),(508,12544182333624451440660),(513,126941195970631135958433804),(514,70126110225840184721735812),(517,140754267250885),(520,140754535039062),(534,14027423888),(541,1720444884563222559),(545,76774759507355977991307414),(548,107598235323379625314517013),(554,14832804051),(562,12482977850),(593,17181745367),(594,128150638308093626264731674),(596,108210298408848792945614889),(600,130857387704486),(604,13134550211474074476585),(618,12913288357382577635358),(619,139654017663150),(620,139652943790238),(625,118759738818618),(636,6715430092779994251318),(650,38386531012023421849829401),(655,12147228700),(657,4685765761137155244052),(659,257522056795314166893839196185),(661,13577375654233758277680),(680,9371986446866886082728),(693,124826092376219787239112746),(695,1076489518726135986),(696,972895731106103391),(699,1044962122310475847),(708,7969961829224420925593),(720,391859900516835353),(722,103367511405016791560798230),(723,131407344877742),(724,1396185707433091094),(733,886400735277397602011667947561),(736,7969952822022146015365),(746,15643388478538002350130),(766,15570837657),(767,262470492258846274375257702404),(780,1053962173263822902),(795,1720444884026638398),(796,108203546823957173890752550),(808,14351864145614343290884),(809,17181761752),(810,14499438098204019703812),(811,1825580282690812405835944039596036),(812,14647012050793696116740),(813,14794586003383372529668),(814,14610172612439680614406),(815,15089733908562725355524),(816,15089787958356128956422),(817,4685936901221664571433),(818,1607814207385141268),(819,3481897),(820,108203214782563847118823494),(821,3547417),(822,17181614185),(825,3252489),(827,3219725),(829,14351918195407746891782),(830,14462598659850004201478),(831,176475173437476),(832,14794640053176776130566),(833,17181761751),(834,12064521930267762491398),(835,128452426897000134244384806),(836,130568489947322884614144026),(837,124826276897694372537524253),(838,13577290084189959725097),(839,3252503),(841,2810137),(843,3449113),(844,2398342471100536193044),(845,3514649),(846,12986922207441122992153),(847,222855200083420924066255790098),(850,3350811),(852,3416349),(854,3514653),(855,3547421),(856,15385134061506068627506),(857,15532708014095745040434),(858,3252517),(859,125908847075538),(861,1387155418434150425),(862,314456417200018848218079264793),(863,14130755464493819117618),(864,2941225),(866,2056318),(867,257507548283359593711190442004),(868,3547433),(869,3186987),(870,3219755),(873,11437373172956055093273),(875,3481901),(876,3547437),(877,128107332550740),(878,3481959),(879,102770058275972434868215828),(881,15571017881),(882,841892317396766186440424194068),(885,3547445),(886,2547993),(888,3449143),(891,3547447),(892,3383611),(893,175926223028265),(894,3547451),(896,1531273906991308820),(897,113810326306948),(903,1607845547359404080),(904,3219781),(906,14499618272979467206722),(907,3252549),(908,247610979993596671374374518788),(910,3252551),(911,292182262238226999191393189908),(913,100617260548135),(914,774708206148550700),(915,14610298737421724516418),(916,27808540860944495759736852),(917,3481969),(919,2793753),(920,3449173),(922,7221379649562506678158901750562836),(924,1387155418031357977),(926,30830486412029406969200646),(927,3514711),(929,756693807639068712),(930,1144003375592931454),(931,1026909785281298532),(933,729668911339962396),(939,3514721),(940,1035916984536039526),(943,1387138925356941332),(944,3449189),(945,1720444884563222575),(948,292187098568775839153142677552),(950,3449191),(951,963859390498111574),(954,810737003167514676),(955,1720444884832018494),(956,864780198695960640),(960,819744202422255670),(961,1049456374277546118),(962,1878047779360841753),(964,15237560108916392214578),(965,954852191243370580),(966,12617996332616766644249),(967,31132238197548901095252000),(968,70125667458938719213518980),(969,11437512784544503603238),(970,11437512784544503603222),(971,1126029114828538034),(972,1892568),(973,35666447904377508301316118),(974,3137857),(975,1130524467246309524),(984,1441187619047579689),(987,1441187619047546912),(993,89464347758918368374235141),(995,3407558715987607596069618431606788),(996,103064911087296951567622185),(1000,1892567),(1017,11437553316941149913126),(1032,1720444884831887422),(1046,2398315445104255639572),(1058,116560379936832),(1070,127008021733399),(1081,500916747792812259683830465628748808175622),(1091,837758600931737658),(1100,119311239397460),(1109,175926223028249),(1111,169878909075481),(1113,118210385723456),(1115,32644797613773472068378665),(1117,1860053724232704050),(1119,1603340298196131876),(1140,175926223028269),(1141,12986917703841965408285),(1142,1585315452513681437),(1143,103374594954741094686318623),(1144,7261870196599025378302320429162537),(1145,3416373),(1146,3449141),(1147,2150158270771006118228631549427716),(1148,3416405),(1149,2793793),(1150,11363649243207575085076),(1151,3547457),(1152,169328482099220),(1153,3481957),(1154,2924853),(1155,11400574283493642354724),(1156,25942680000359466078481550488527759928556655788036),(1157,1582191371073917402547305542893572),(1158,118207701368856),(1159,2941237),(1160,31434469602905265302405128),(1161,3383607),(1162,2629943),(1163,99516003221528),(1164,3383655),(1165,2941285),(1166,17181614233),(1167,2924865),(1168,169328750534676),(1169,3514709),(1170,1387164214258737193),(1171,1531272257522393108),(1172,1387164214124494893),(1173,1387137825644060713),(1174,23575750763100529028571140),(1175,14093884481149256319025),(1176,2793781),(1177,1441187619047448601),(1178,2531609),(1179,999917878962200774),(1180,1724914395571945504),(1181,1126024166355148978),(1182,3449175),(1183,3137879),(1184,115759001083088888255889430),(1185,3137847),(1186,4685968426419525935152),(1187,1441187617638162457),(1188,12987079835627641561120),(1189,124258908332210),(1190,104465887043734),(1191,3137895),(1192,3383679),(1193,1441187619047604253),(1194,12986931214640713572381),(1195,990910679573217413),(1196,945892580172052998860176760864),(1197,972895731307823254),(1198,15571001497),(1199,2892097),(1200,17181761765),(1201,238048629882912),(1202,64684283659445641881469062),(1203,2150158270771006118235229424582662),(1204,1582191373794443236556237485244420),(1205,17181630677),(1206,1126029113553207459),(1207,3137889),(1208,947887850003480269401210233474581643500101638),(1209,140752992379096),(1210,17181769881),(1211,959366236701114504),(1212,141299324289076),(1213,17181745368),(1214,567045152502920110435027959940),(1215,954858789118541908),(1216,125906229469332),(1217,2629941),(1218,1876121),(1219,2531629),(1220,3416365),(1221,12544177830023884120084),(1222,1900697),(1223,114362364010649),(1224,1769641),(1225,1384601),(1226,3416421),(1227,3023205),(1228,7600927850414539522182),(1229,127557846032520),(1230,169328482099236),(1231,62266432020213634618753158),(1232,869295345141858454),(1233,869295345141883030),(1234,13171389648178554486852),(1235,257522057164172478927826354196),(1236,963857191877664917),(1237,9445881521099196866743),(1238,1720444884832141391),(1239,1044961022799683748),(1240,1900737),(1241,1900757),(1242,1745065),(1243,1040450275608510614),(1244,2398355981899552464916),(1245,8560320693276444328072),(1246,140754603049180),(1247,1148518522240098454),(1248,176475173322772),(1249,2398315446753187594260),(1250,572013781887442992),(1251,1062977070912282820),(1252,31435797993673398306504724),(1253,1769665),(1254,169878908960800),(1255,12544200349672429223955),(1256,17114661080),(1257,1153061709118038183),(1258,510088726914318432774606946438),(1259,106115422937238),(1260,1441256888481480736),(1261,1022438076189417620),(1262,17181253785),(1263,1148520721599053974),(1264,1445702215133274137),(1265,119688341966159519812812806),(1266,972895731307487380),(1267,972895731307487385),(1268,1535832480656261152),(1269,1581225),(1270,13577375654783514107984),(1271,1062977070778040533),(1272,31058024950335131328802304425309513900166809174020),(1273,119308286607400),(1274,127008022773910),(1275,196266382737444),(1276,1720444882952634419),(1277,11585127269531094761514),(1278,103367511432038939215175702),(1279,1744450650320982405170890815881220),(1280,15053020596840490975298),(1281,1657384043480096785),(1282,84628312650750550461325332),(1283,1585318751787196493),(1284,169328750534692),(1285,1720444883556819006),(1286,14352044320389790793794),(1287,7969952822025031721093),(1288,990910679707459780),(1289,127008962683044),(1290,1031417234541576325),(1291,2555776747748960717202868393869318),(1292,9371999959316109738182),(1293,89464311135655545251635236),(1294,115759001083088888255889478),(1295,11437445230550093021225),(1296,100067705274412),(1297,968374537145335961),(1298,1387141124380270633),(1299,2629913),(1300,1265547233580154912),(1301,472919693773339706811528429588),(1302,19647000139807061178581012),(1303,1720444882482872379),(1304,89464347790447414392070149),(1305,10330559522981481201684),(1306,102761941677051505598177305),(1307,1445706063827042336),(1308,968378385771675801),(1309,175926222913565),(1310,12544339963460102823956),(1311,3136239260594820497433),(1312,2398315442904896897044),(1313,175926222856224),(1314,36264825269981265463183259767545754283580166553604),(1315,100617259835431),(1316,17181630617),(1317,17181745321),(1318,2097305),(1319,2576168112700718162342902378414150),(1320,3449129),(1321,2097381),(1322,26296534919090384597680153),(1323,1950094376940470304),(1324,108864805871769),(1325,26598323611591230288461832),(1326,14456936645532034035208933836733857796),(1327,26598766324441800062976008),(1328,10920927384338698674184),(1329,1026915276597567525),(1330,170978420703264),(1331,1144031965311123575),(1332,1144040761404145783),(1333,1387141124380196884),(1334,972895731105652759),(1335,837765198806908986),(1336,210560839303209),(1337,12544321949061593341972),(1338,7969961814378463568008),(1339,1387138925357015081),(1340,130857454854279),(1341,1026913077574344741),(1342,1044953874766020677),(1343,127558852665510),(1344,12544200349672563974164),(1345,1040453574210543826),(1346,1144031965579305018),(1347,8634058124478226071580),(1348,11437445230550093045801),(1349,1720444884832018526),(1350,1040453574210543766),(1351,11437733491713040113714),(1352,8412471985915394564120),(1353,8191327264457341984921),(1354,968378385771675807),(1355,972895731106496607),(1356,1445725306757038142),(1357,62266210641276949939601542),(1358,1387163114612752404),(1359,13134568226422339821604),(1360,15680218908594258083876),(1361,1053962173263904832),(1362,1071984270166999255),(1363,108203214782563847118823462),(1364,108203546859985970909716518),(1365,95118225211420),(1366,102265117950004),(1367,17181392954),(1368,3136239260594954739737),(1369,1144033614846746682),(1370,1022439175701061830),(1371,102767181133343787298562073),(1372,1387155418031472665),(1373,8634058124478226202668),(1374,139652540383318),(1375,1445684620799877161),(1376,2398355981899552628777),(1377,1876183),(1378,1720444883556614203),(1379,1035932928931324066),(1380,1053962173263806516),(1381,17248010304),(1382,175926222913561),(1383,175926222856217),(1384,1720444882482896955),(1385,107598382910851810972770345),(1386,1720444883556638779),(1387,99517076930588),(1388,193519952715808),(1389,119687678009493448857075778),(1390,911213333262069033716014243881),(1391,9224173766658688598148),(1392,12147064860),(1393,202317119479856),(1394,1261056276323049479),(1395,12986931216290182504480),(1396,11806488200064876781609),(1397,84628054292737532555853841),(1398,1416203499172623380134376723092128883114377222),(1399,118479416146543790589607942),(1400,105564659392553),(1401,104465887019031),(1402,95117956579352),(1403,1441221704109482025),(1404,31058125321384038766863754439154514044222273798148),(1405,13577290085840837795881),(1406,10994759392781251469346),(1407,8276064954694311554513083642109972),(1408,89464348029139843910148101),(1409,108203214769053048236687430),(1410,11437445230550361497641),(1411,1032473428561955796012945801221),(1412,1441221704109383721),(1413,10920972448372451778596),(1414,13134563722822712401961),(1415,572013781484757033),(1416,128105185067060),(1417,17114661057),(1418,572004985391734809),(1419,12544200349122673451028),(1420,100617461989524),(1421,1040450275608289427),(1422,11474298200046774444057),(1423,574474002033319326497803395237),(1424,68626101373420936270873794360755544146),(1425,1720444884832075863),(1426,1022435876964696212),(1427,8560320693277451124884),(1428,887309743919513732),(1429,100617462005910),(1430,314472437090635883572606869526),(1431,3991994022093162792976291258330381132134219782),(1432,8701688575051048747328949752897556),(1433,32039855021073394857205826),(1434,25942680003083386629978382538154258800297690316804),(1435,21103989431933653823995548211418890246),(1436,59489889687646532752506192862141669446),(1437,93696437024588977114882070),(1438,28412966877252667945926681),(1439,11363649242107861958661),(1440,122060220833990),(1441,25692072022796068251238425),(1442,3023169),(1443,175926223028255),(1444,959382182505422996),(1445,1031443076219551892),(1446,117112082825364),(1447,1044962122512515238),(1448,2089176),(1449,1810648),(1450,2097365),(1451,140204511707326),(1452,104465886920755),(1453,2089192),(1454,255035295425001064963810598944),(1455,10330573013989154013204),(1456,140202900865202),(1457,2393557092557860895820887300947988),(1458,15384998937023700680724),(1459,1878047777414856729),(1460,30528587061574420576673817),(1461,103065279977135281921474630),(1462,292182262275129505536203268116),(1463,977398229610479640),(1464,977383379358400536),(1465,1761473),(1467,1720444884026581075),(1468,1581209),(1469,12953534522),(1470,1745089),(1471,17181761749),(1472,13577299091390623776813),(1473,202864257794080),(1474,176475173437460),(1475,3136239255646816829469),(1476,17181745305),(1477,17181761705),(1478,2097321),(1479,7748727257969557929808502066757654),(1480,846844682976075229385384714265),(1481,1126029114962755762),(1482,986407079945846932),(1483,972894631594500229),(1486,14093884494345342271579)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478316,get4 s2478316 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478316 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dec3b4852b05d5 0x2cbc38e8919076a 0x13d41a4834b13c6 0x186e15085e50b2a) (w 0x16f256dc57515b5 0x186c0d2842b1706 0xa8427184cf0996 0x224444988270b2a)) (q (w 0x3ec2ad85550ac2 0x221444485f90a8a 0x2abc32488950f82 0xe0a07dcb7b1106) (w 0x2aca271c349052a 0x186e55780fb0c92 0x7bc44986391121 0x9241258201043e))) (q (q (w 0x3444a6885683df 0x2234097813101fa 0x12c24e84970fda 0x21b4413884103de) (w 0xd1c14682a1053a 0x246431b85bd0672 0x1cac335874f12a2 0x7be277875b0eaa)) (q (w 0x17a41a389f905dd 0xa36100821f10da 0x179c31cc43108d1 0x124424b888f111a) (w 0x2e0e2a083b316eb 0x2e0c1468a43104d 0x7bc2c685951126 0x244c0ff895111fe)))) (q (q (q (w 0x7be277874f0eb6 0x19844f185990c6d 0x2cda146c7210e3a 0x2c8c1a488278c02) (w 0xa341db85951416 0x25445ba89fd020e 0x1f04442888903fe 0x12743f684270856)) (q (w 0x223c2f38497111a 0x18044b34b378922 0x16545058b230696 0x14c415887229707) (w 0x259c30084fb0d66 0x27f443680fd020e 0x1e8c39f86dd0f1a 0x16545c187a70f4a))) (q (q (w 0x179c3e088851112 0x41c34246b38862 0x22245ba89fd076e 0x223424e87ed0f82) (w 0x124444785e7092e 0x18042c88a4e8d0b 0x179c1468967076e 0xd2c49783828e47)) (q (w 0x1a1449e87a30e46 0x138c27584ad0d66 0x10c459b87050e9e 0x125c3f6888f111a) (w 0x10ac213849d0922 0x1f04442888903de 0x68c24e87ec83df 0x192444a861b03de))))) (q (q (q (q (w 0x17c42328b7b1106 0x19720f7caaf01f6 0x1c7427184ef0856 0x1e9c1db88ff0eae) (w 0x16445918a4f0f52 0x13ba30dc5e70c02 0x23fc3a784e305d6 0xedc5ba874103fe)) (q (w 0x222430d87270e3a 0x1fb40d187c1110a 0x12444478431093a 0x138a30dc497111a) (w 0x222459b82eb0e0a 0xe12342c7c1110a 0x138c33e86b3854a 0x1a14277875b11fe))) (q (q (w 0x1f0444288890e2a 0x276417e46858346 0x13bc07e886d0b6a 0x1d5c15889fd0f1a) (w 0x1e9c47f86b10e7e 0x13ec59187a90f42 0x186c2ca86850c02 0x22340d185e70862)) (q (w 0x125c3f6888f150a 0x192444a849d0922 0x11945bd8883155e 0x2b9a27dc1ef01f6) (w 0x125c3f6888d0346 0x132c59b874f093a 0x2c842ef82fc8c37 0xce41a3889310da)))) (q (q (q (w 0x2c8c40880fd0b2a 0x180c0ff895108da 0x10de21b85e70996 0x13a40d184ad16e1) (w 0x1244447468589de 0x186c342874f086e 0x220c32488950996 0x3ec2f8846516f6)) (q (w 0x2ab44054437955e 0x12743f683ad01a2 0x1244447843107f2 0x1d4447c80fb08ca) (w 0xfe424b888c87f3 0x68c5b743f981f6 0xfe450384ef111a 0x3ec2328b7b1106))) (q (q (w 0x3ec3248ab3084e 0x16bc1c143f9955e 0x1d6c4a888ff0c6e 0x1c141c145af8e9e) (w 0x16bc27785b5166e 0x13ec1a584d30322 0x3ec0f7843707f2 0x22545bd888308ca)) (q (w 0x1ca07dcaaf0c92 0xa120f7c67b0cea 0x250431b43f98922 0xbec17f833901fa) (w 0x17840c18a94886f 0x110e23e847b0886 0x1bc439f87a3171d 0xffc27444658dea)))))) (q (q (q (q (q (w 0x180c4b3887305d6 0x6440d285990b22 0x1e8c1c186371022 0xffe38487530efe) (w 0x24f43a787a312b1 0x2bc09144fb83fe 0x16be23d84770302 0x2aa22dac64d0bed)) (q (w 0x1654334461b8a8e 0xdd2334c5470bca 0x11e417f82870306 0x1c8e4a785348d0b) (w 0x1d423e0c4911321 0xa2c1ba488596ca 0x155c2a0488f8c76 0x25064a88776925f))) (q (q (w 0x135a4ecc5470a25 0x16444b34a858a0a 0xd2c4b34a958b32 0xae432a4aa98692) (w 0x15340ee8238955b 0x2ace21283cc955f 0x2cde2ed8181137d 0xb6a5b2ca9f05b1)) (q (w 0x197432a8115017e 0x13244b34b6f8cfa 0xa844a24b7189a2 0x198e1a386630b2a) (w 0xb625bac54f0bf1 0x17e25bdc2ef045e 0x3942304b838aba 0x1bdc5bd837c971f)))) (q (q (q (w 0x2dee15988ff0dd6 0x30606080cf0ca9 0x13625ccc39b1649 0x16bc0c0845d094e) (w 0x10f42468b4112b6 0x18d44b784ea8b5f 0xb1c16488869737 0x48e0c08122910f)) (q (w 0x11725cfc79d1155 0x13ba5d0c43d091a 0x146a04bc09b012e 0x174428b4ba383ba) (w 0xb6a5d3c2d9174b 0x9bc2984ba98186 0x5cc32e426f84e6 0x9c427884eb013a))) (q (q (w 0x2ec1cd89c89757 0x4e24e4c45d08b6 0x4ea0bac13d02ea 0x1c4c1d04bad8236) (w 0x2a7428b4baf8ca2 0x116c22e839b0176 0x474247895a953b 0x2ece08d83009763)) (q (w 0xab41548363011e 0x12bc26584ea8553 0x2be42198450855b 0x2fc16e43638a1e) (w 0x209205fc1dd0572 0x1502287c83f03aa 0x17e257cc5590772 0x20545434bb58aae))))) (q (q (q (q (w 0x2a1e18e8374902b 0xbec17f817f0502 0x23a5dbc2c3043e 0x9240bf836900c2) (w 0xe1c17d8649176e 0xbfc0228a7f1716 0x223c2ab821f0586 0x2edc12483c3125e)) (q (w 0x17e45c583870c92 0xbec17f817f0aae 0x23a030c21f0586 0x2b7c0bf828b00b2) (w 0x177c28382ff05f6 0x29fc497853f0bae 0x166021821f0aae 0x14f423a85df05fd))) (q (q (w 0xe1e10f8557125e 0x141417d863b09ad 0x1fc15744758bbe 0xe241ca888f03da) (w 0x135a282c2cd0596 0xbfc05b84750ade 0xb3c17d828b0c76 0x15be10f8b8b016f)) (q (w 0x9240fe82811535 0x14f41e184ff048e 0xbec0bf856f125e 0x3c00982cf05fe) (w 0x17e410f8a7f0012 0x2592030c0610aae 0x14f453c85df093a 0x11d20fec21f0aae)))) (q (q (q (w 0x2592140cb8b043e 0x127412382490a0a 0xa0429f80490786 0x7f45c5821f0516) (w 0x1fe2140c5570bf2 0xaba23ac0d70192 0x4940f6807f0c9e 0x127412382490506)) (q (w 0xb3429f83950786 0xa0417d83010bbe 0x17e43e8806103fa 0x18610f85571716) (w 0x26004801303f5 0x20d20fec2cd0729 0xec2140c8330906 0x89417f42838066))) (q (q (w 0x5ec0924225859a 0x544303830c82f7 0x141634086a312ce 0xc2c0d9826d1215) (w 0x15aa136c1a506f2 0x92a1bcc2eb0b62 0x1f9a125c56100c6 0xa0c1e6456f853a)) (q (w 0xa0e1ee841d083e 0x16c63fc84830ff5 0x16c4244848711a9 0x13d42a385308b63) (w 0xaec1a882f68c77 0x1e8c5bb846c85ef 0x18ec3b8876d0e7e 0x18fa485c4cf0b2a))))))) (q (q (q (q (q (q (w 0x1fea4b2c4230842 0x179430d4a9b8f82 0x221644284ea96ef 0x227a4ecc4f513b1) (w 0x1f044324b8b8c9e 0x150405b8058976f 0x17e410f82490786 0xce450540598ac2)) (q (w 0x1db407e87a305fa 0x16542f3863b1216 0x227c14e884a816f 0x165410084368787) (w 0x2de2f584cf016e 0x2b2a21bc64910a5 0x2da5dcc437053a 0x16342a04bbb8862))) (q (q (w 0x2efe3e0887a977b 0x12d45e0c3331011 0x2b441a089389787 0x13125e2c31d01f6) (w 0x6743f14bc787da 0x22125e4c333178a 0x18ca5e5c19d096a 0x167e2f283490b3e)) (q (w 0x2f3635887a11645 0x2f3e3d082b10d61 0xbec17f817f111d 0x5ea447c21f0a7a) (w 0x74432c417b8166 0x95612a856a97a3 0x92210cc2cd0431 0xbfa122c2450062)))) (q (q (q (w 0xeea5e9c045008e 0x2f56320863f0306 0x2f5e02280470601 0x15f40f1866513b1) (w 0x2f1e1f18bc68ccb 0x13125ecc3351085 0xfb42b686250666 0x18fc14585a707c6)) (q (w 0x14ba5edc60b0c86 0x5fc17d491b9236 0xe1c2fc417f85fe 0x111408f847e870f) (w 0x78c2be89d8823f 0xdc057839897bb 0xbea01bc45b08ba 0x2be165821b06d2))) (q (q (w 0x15f45ee899713d9 0x178417c847e86d3 0xd8e0e9836285f3 0x17223fc553169d) (w 0x132c599405d8abe 0xb2c17d4553899e 0xc8c40f435f86be 0x22aa2afc431075a)) (q (w 0x4ac07e82fd0672 0x157c39b88ff0cd6 0x68c06882cb0912 0x157c06a88e08abf) (w 0x15844d88561114e 0xb3c00d87448abf 0x26410c82fd125a 0x1a640c6833904e2))))) (q (q (q (q (w 0x2344068822d1686 0x3f435d88f50e12 0x296c374869b0256 0x27ac45381a30d76) (w 0x3442af80fb056a 0x1f04470401b8912 0x6e00d88810b42 0x1d120c6c5b306f1)) (q (w 0xde64698017002a 0x2d7a2afca650f25 0x4e2599c109090e 0x2d3e07e804b0176) (w 0xacc06882d705e5 0x152c150823885af 0xf6c1da8b0296bf 0x70c1144b038e42))) (q (q (w 0x10d432f8b028387 0x341bc4b038866 0x124142437991a6 0x1e0e0248782850b) (w 0x221a1fcc04907f1 0x37405c42c5858a 0x221e4248aba8173 0xcaa06fc0e301bd)) (q (w 0x13fc11f4325864a 0xbde2f482f6847f 0x1a2a141c2831335 0x2f4c4cf432b8c12) (w 0x1f1e3d987c68d17 0x2eba4cfc22d004d 0x177401b4abb8716 0x154e20c8552806f)))) (q (q (q (w 0x56a3c8c99b0f21 0x179c527415b8832 0x43e2f2810e949f 0x2cb252ec03d14b9) (w 0x17b44784b2d8bd2 0x2e462f78b9091e3 0xbaa5b8c41916e1 0x106c54a42eb882a)) (q (w 0x2b762a68adc952b 0x242a5d5cad91755 0x10540c6490b8bd6 0x6de4d681b6831b) (w 0xffa4d6c92713e1 0x155c1c343ff899e 0x154e1c68552870f 0x6da4f8c4831775))) (q (q (w 0x126459241b78bd2 0x147224cc9ef0752 0x120c3944b258bba 0x2ebe25a80d70862) (w 0x82c47e890f0a65 0x2cea487c4f50bda 0x15244874b3b8bd2 0x4bc37682f4921f)) (q (w 0x2eee4fc8a1e8ddb 0x2f7e0ed81cd0cb1 0x1a4634086910225 0x1e0208cc4450231) (w 0x23e4372444585a6 0x684029812e97c3 0x18d413e863097c7 0x13e616384f897cb)))))) (q (q (q (q (q (w 0x13a25f3c5950e1d 0x180c26586310b56 0x2fae068844e97d3 0x34459f836305b9) (w 0x2fb6069811486c7 0x186625d84bf0c31 0x24925f7c3510fe5 0x270a5f8c37d1306)) (q (w 0x20e25f9c0c9032a 0x238a5fac8370a8e 0x2fd65fa854d0a96 0x208a5fbc77710d1) (w 0x15541424bf98542 0x18d21ebc3d7079e 0x24c447e4bfb94da 0x2a2c1d98a9697fb))) (q (q (w 0x2a5e48c89510cd2 0x4aa5ffc5e710c9 0x19cc02a4935926a 0xbd42e382ec9803) (w 0x238c0ee886885db 0x300e2e682ee85eb 0x1ff2602c9831201 0x2762603c8d701a2)) (q (w 0x5bc0954be797ce 0x2f742a3870e9813 0x19245c6470f8afa 0x2f740f189f69817) (w 0x234c324863e981b 0x1c3a607c4230842 0x27dc0fa4c11853a 0x241450449f783ba)))) (q (q (q (w 0x98a482c1dd03ea 0x2952609c29703aa 0xd1c3f94c15832a 0x108c0f947f38566) (w 0x14ec11541f3883e 0x108c2ef82c3058e 0x266a115c41f011a 0xd9c3224c1780c6)) (q (w 0x266c1d580649833 0x20c20e8497079a 0x77411e499b883e 0x29fc28382269837) (w 0x107c04684230a76 0x4c1148302844f 0xc4c19181570166 0x18441f2808d0116))) (q (q (w 0x26cc46140b38596 0x10842118c1882af 0x14ee15d8bee8607 0x19825f7c20b05d9) (w 0x2ad42a14c19834a 0x154339865c983b 0x307e0ea82e08ce7 0x30861e6803300c9)) (q (w 0x19144b2861706e5 0x23404584210846 0x1554113437391a6 0xdcc113c663119e) (w 0x198e1bb822d05ce 0xf6a611c5550be9 0x144c265865f0af6 0x27e415b82b9003e))))) (q (q (q (q (w 0x14ac16c82e10ba2 0x1f2c20981dd14c2 0x23cc38289511152 0x1c245288707132a) (w 0xa841be870b0e56 0x7ce2a781f287b7 0x16f2612cc23119d 0x15fc6094c27968a)) (q (w 0x2cc0e182fa8aff 0xce41a080fb0596 0x198c43b822d011a 0xdf2059cc250a4a) (w 0x3ea0e1c945157e 0x70c42489c50642 0x309405982a10b2a 0x234c30589648167))) (q (q (w 0x233a059c0b30cc7 0x230c3d18b7f1416 0xacc3698b3d0de2 0xc6407d4965899e) (w 0x2cf64638a2f157f 0x4c4618b7f0451 0x275c07e812513fa 0x231c046808b06be)) (q (w 0x230c1b181f493af 0x156c24b88cf1196 0x104c4d885f70aaa 0x2cc44e88a90f96) (w 0x1cfc4eb888b056a 0x1e9c37588f9132a 0x21dc59e87a90f42 0x2cc44e822d12ca)))) (q (q (q (w 0x49c33184cf0bce 0x1fda059c8c7090e 0x12440598363949a 0x155411440b38bee) (w 0xbec092801312cb 0x118c046808b05fa 0xc024ebc22d024e 0xb34167812512ca)) (q (w 0x22c23185f513ae 0x2cc19c822d011a 0x1244463408d824e 0x230a046c5f7011a) (w 0x124424b88c70b42 0xd8c2fb808d10ee 0x27c42ad88ca811b 0x155446388c3119e))) (q (q (w 0x17d4059c491092e 0x23443085f70586 0x3ea181c30311a6 0x231c3318b15062a) (w 0x23443085f70922 0x29343fb830310ee 0x15545ed88d28607 0x17d421084970166)) (q (w 0x23604688610586 0x1c1448981ff1721 0xd1c24e87f70446 0x23443b8373099e) (w 0x231c181889d0542 0x193c046c5f70796 0x2f143e888c68167 0x192440a88d3033a)))))))) (q (q (q (q (q (q (q (w 0xf941f383dd0666 0x2cc44e82a1011a 0xd0449c8ac48607 0x234c445819d062b) (w 0xccc324831d102a 0x22741508303119e 0xf941f383dd0166 0x34c60040b3811a)) (q (w 0x270c5f9891113c6 0x1f2c20981d50386 0x234c2ca85bd0856 0xe14385872b0c92) (w 0x2cc430819d0542 0x2342a5864f113a 0xc0c19088488607 0x192446989c501f6))) (q (q (w 0xf941f388150542 0x234327889d07ba 0x80419c8b588607 0x2abc1ed82d910ee) (w 0x232c2a681dd124a 0x294418188cf03e6 0xe14383870911e6 0x2274469819d0542)) (q (w 0x2184046864f0c92 0xf941f388150166 0x125454941f387ba 0x3ea181c41f0842) (w 0xf6c1a083638646 0x22742a2855b1196 0x2184046864f0bf2 0x234a1b9c1f30166)))) (q (q (q (w 0x2341b983db8c92 0x19240464373893a 0xf96327889c87bb 0x68c27589630eb5) (w 0x234327889d0542 0xf7446984cf090e 0x2a521eec3730fee 0x254434b863715d6)) (q (w 0xce411187050e12 0x3f408382cb05fa 0x2274150871f004e 0x34425684b30c9e) (w 0x8b445487cb1186 0x12ac0598861011a 0xdcc3fb848707ba 0x266c083c4cf0bce))) (q (q (w 0xdcc046822d0be2 0xa0e4cd828287cf 0x10742ad8c211375 0x2a2a209c41f0106) (w 0x1d7405b89510b96 0xe6c1d585171652 0x2de27a84cf0f9a 0xf5c23080ef00c9)) (q (w 0x155408388cf016e 0x232c141854d03ba 0x20c20e83e70826 0x7cc0598861045a) (w 0x1fdc24383dd0956 0x2341ed88c706e6 0x68c28a83628107 0x218432488d303e6))))) (q (q (q (q (w 0x2d04461808d0166 0xc0c3fb841f0842 0x20e04683e50106 0x192444e822711a5) (w 0x23404188770c9e 0x2fb41704083845a 0x2ce105861a811b 0x20c410f855714fd)) (q (w 0x23fc1bf40b78106 0x21da083c7a901df 0x17438141f3816e 0xb9416382c90456) (w 0x20c41881f10aba 0x20e041883083e3 0x4243cd42278f82 0xa0e32f87208457))) (q (q (w 0x303a163c1a50d65 0x20a164c8d30c16 0xc7443043038ac2 0x21dc164889d0fe6) (w 0xc0e18189b086e7 0x231a1d5cc270705 0x127460b4227844e 0x282a1edc0830ac2)) (q (w 0x133c1a3878d127e 0x68c0838a0a87bb 0x227411383db0fee 0x21821f2c2c90606) (w 0x26a45b181f101a2 0x27c417e88cb01fa 0xce41a0888b0596 0x68c26784630116)))) (q (q (q (w 0xf7443b84830862 0x227411383db0fee 0x55c1f282c90606 0x1192045c0830ac2) (w 0xbdc4454157899e 0x804113815706e6 0x20c20f8423125e 0x233c05b8877068e)) (q (w 0xc0c44e82c90116 0x7c62ab895c8107 0x89c24381090105 0x22c46780b710ee) (w 0x20c1ed87f68107 0x17a40f988ce8107 0x20e04182c90bca 0x48402284a7006d))) (q (q (w 0xee424589b7126e 0xbfa01bc5070bba 0x2de07e808b8596 0x20520f9c34106fd) (w 0x89e26084bb097e 0x13ba164c68f0225 0x2d02181c4eb07e6 0xea423043738772)) (q (w 0x19fc1c243db892e 0x18bc1c143dd8b8e 0x1c241f3c4eb07cb 0xfce37488f50eae) (w 0x2074209c5551365 0x20220a7c14f0982 0xf7220ec8790982 0x10860d1841f8542)))))) (q (q (q (q (q (w 0x296c16d823507e5 0x179c2f2814e87e7 0x171c06483f2829f 0xf921f9c4210346) (w 0x1d4c09884eb046a 0x1cdc39888ff0cd6 0xfcc0a780d117d6 0x10840d185c50956)) (q (w 0x23fc3a983e6829f 0x17145f587370e62 0x159457d43e58346 0x3fc4d6859d0d0e) (w 0x1c5c506865113c6 0xe8c11b82310e26 0x4ac09880ad15b2 0x1d5c4938a3515ca))) (q (q (w 0x1c3447c86970e56 0x2b3438387090e16 0x17141f284b3095a 0x10840e681db03ba) (w 0x3fe15081a301a2 0x2ec6038ba111b9 0x24ec0248b288463 0x221c50c83af0c1e)) (q (w 0x161c2c1884b0a1e 0x13fc1de8521081a 0x72411686270a9e 0xdc2f1423783aa) (w 0x148c07d82cb0c22 0x237446b8231087a 0x189c093823710fa 0x7740d185e70bd2)))) (q (q (q (w 0x8c607f814f0842 0x237c46c843d0d6d 0x179416a823105ea 0x3fc0a784210bce) (w 0x240c2a6851681ff 0x238c0a7c2dd0dce 0xb542e185c705ea 0x23740ee814e8463)) (q (w 0xe6c05d82310fa2 0x171c35b845b08ba 0x53e2f385e50b86 0xf740ee823711b9) (w 0x68c21e88df0542 0x17a42f380ff0912 0x3fc240814f0bca 0x20641dc8120829f))) (q (q (w 0x4a2090c41d103a 0x105411a8b35007a 0x13b41c2819f07ee 0x1ab43ab870902c6) (w 0x76c37488f50d36 0x108416d834903aa 0x171c06489b90c5e 0x1304090419f8346)) (q (w 0x10f426088188243 0x12ac0cf84bb0242 0x17a42f28627029e 0x3fc24484810bce) (w 0x53e3cc88d88243 0x3fc24084890242 0x2e144a340ff8bca 0x2b4a090c5c70192))))) (q (q (q (q (w 0x144a0cfc57d0a9a 0x170c0cf42318a9a 0x8d63278c22833f 0x228211bc1c90779) (w 0x179c2f288a50fa2 0x8d611a80ff81fe 0x3fc11a8b7311bd 0x269a07fc5e70bca)) (q (w 0x2e8422d80bb0736 0x123421e85c30b8e 0x20d45da88de846b 0x2c4168878087cb) (w 0x3fc3e883e48163 0x9221f2c5e50bce 0x237a054c0a50152 0x3fc41c85e70f82))) (q (q (w 0xf962f283e507cf 0xfce14e89cd1571 0xf9407f85e713e5 0x2f4c0bf808e81ff) (w 0x213416580af0556 0x68c28a83f301f6 0x22642e388a100b2 0x26c410f85f51366)) (q (w 0x179c1f280ff0aae 0x1661f284910106 0xf9a057c49111bd 0x21ea02cc5e500b2) (w 0x17a41f285e70922 0x2444f1405980b2 0xaae0688a3281ff 0xf9628c839b08c1)))) (q (q (q (w 0x207a1f3c90705b1 0x107602c8121066a 0x1a2a047c083011d 0x20c4ea44218106) (w 0xdc604183708847 0x5200bc083002d 0x20c00640158106 0x110e0418442801b)) (q (w 0x2662154c0830551 0x2c9435b40838106 0x7741ee44658752 0x48c23b450f8542) (w 0x29ec53188208247 0x15962f5887a8a43 0x167643f85ef11bd 0x238a2b2c5ed0ac9))) (q (q (w 0x20d22f8c8dd0bd6 0x167230dc8390bd6 0x12fc55145658aca 0x16162c28aa28b3b) (w 0x77428985731379 0xf5a289c5c30be2 0x85c33c462f8736 0x23642f588d4842f)) (q (w 0x198e14e8acc8ca3 0x8d233cc64911b5 0x484470881f0982 0x239c56581dd0bd6) (w 0x192402c883b11ca 0x26cc2a2855b0aaa 0x214a090c0590cf2 0x2b2c0d183f3083a))))))) (q (q (q (q (q (q (w 0x192402c85c71076 0x17ac47041218242 0x10764da8120846b 0x48432480590035) (w 0x6e02c841d0cf2 0x308a090c23511cd 0x6c52942358036 0x239c2f58abc883b)) (q (w 0x16600d85f700b2 0x240c22784ab0a25 0xb7437486e71246 0x186c2f880d103ba) (w 0x171c24884970ca2 0x12042fa85450b8a 0x107402c801b0bee 0x6c2fa8561046a))) (q (q (w 0x1662b0883a8037 0x178a11ac2cb13bd 0x343ac441d8a06 0xe4a289c015002e) (w 0x17c61f78015002e 0xde20fec2cf03f9 0x11fa1bcc4bf0976 0x7f223fc21f03fa)) (q (w 0x177c10f853f048a 0x150c3c1853c848b 0x179c3e887fa8a7b 0x194600d861b9002) (w 0x19fe40085e50ffd 0x4842f285e711bd 0x1942343cac30243 0x1a1e3438b75093a)))) (q (q (q (w 0x170429c81fd1445 0x1e6229cc43d1762 0x1946328868b893a 0x20e445282f5083d) (w 0x143c472441f85aa 0x107c2f288a71076 0x110c1e2813b030a 0x48424a811d0bf2)) (q (w 0x6c34386510cfe 0x20042f387fa883f 0x47429c80d48a1f 0x8041d98bbc8a73) (w 0x1a1e0ce85228ca3 0x143c359c49d1769 0x2ed433f450f8242 0x6c28784910036))) (q (q (w 0x1c0c24a89908e07 0x107e20f801b0a1e 0x143e40085e90fd5 0x299c2f485e710f5) (w 0xf760ce83dc8e07 0x6c28786e30e05 0x17a443f46e38aaa 0x1b8c3acca690bca)) (q (w 0x1b8e5ad841f883e 0x9b202fc05f011d 0x1554371426d8322 0x1fec2f587fe8dc7) (w 0x1f3624e8b508f97 0x2d423fbc01b0f96 0x19242514815892a 0x2bd43f348318fee))))) (q (q (q (q (w 0x6c150857d07ba 0x20c43fe8a9113ee 0x171c40a87e50ffe 0x6b21eec7f70036) (w 0x20543f745c78102 0x6c37187f707ba 0x155c5ad43dd883e 0x6c4c987ca8dc7)) (q (w 0xdc421146e38dc6 0x1f04371437197a6 0x1b8e2b0820c8847 0xf7620f842307b9) (w 0x2d5a20fc4c1171d 0x12445a844238c16 0x5400b87468fef 0xa541be4815801a))) (q (q (w 0x5400c42958686 0xf7632783dc8687 0x6c61183cb0f95 0x23a00dc3dd149a) (w 0x9220d3c1ab034e 0x26fa0d5c21f0552 0xebc50742498236 0x161c57885be8553)) (q (w 0x5c1a143af8ae6 0x35c5e54343801a 0x87c02e847e87bb 0x6c5ff886a80bb) (w 0x2062418c33308ff 0x2352424c81f0bce 0x2792430c8db0bce 0x18345c940f181e2)))) (q (q (q (w 0x28244c18ae890ef 0x9b6062826c910f 0x28b2443c1d5110d 0x10c41ee488b852e) (w 0x3b43ce8ad09133 0x2bdc4c18a08913b 0x1bac4ca8ba69153 0x13aa461c7a90f42)) (q (w 0x25c449048c78322 0xdf40ed826c9197 0x202a136ca091242 0xb62405c81915a2) (w 0x16943e9408d811a 0x1cf22d2c03d0082 0x133c31c473d882e 0x2d1a469c73d119f))) (q (q (w 0x2f7c04649078696 0x6240cc865c925f 0x66614f89e28313 0x163417d85df0a79) (w 0x87c40886310672 0x2dc441453d899e 0x14f42e5860508da 0x133c10f81ff12a2)) (q (w 0x35c54040b79142 0x674402453d896a 0x24ee1be837f052e 0x17a4a3c2970709) (w 0x104238405f8086 0x27e4495495d807a 0x1c14383895111e6 0x1b7a4b1c29706fa)))))) (q (q (q (q (q (w 0xbf236fc8f311f2 0x2596165808b158e 0x2caa4b8c9a50a2d 0x18a42984983958e) (w 0x166c0ad46298b92 0x2aa20adc6330b3e 0xb922cdc6010c06 0x171c1ba499981ce)) (q (w 0x35c5b6417782ee 0x266e5ee88528b8f 0x16262f081fd0b11 0x28224d2c4cb15cd) (w 0x7cc58489071196 0x2b443d488ff0dd6 0x1bf4136837e9197 0x9b615a88ff0dd6))) (q (q (w 0xf0426c81790269 0x11e422e845f094e 0x129e4ad843d0783 0x129a1fdc3fb1575) (w 0x248444144a7823a 0x4dc0518420920f 0x7f2051c11d0272 0x110c051813900b6)) (q (w 0xc7407c4137823a 0x8841b5808f00be 0x22c17e80130016 0xb2c08e8bd312ca) (w 0x2b7c0e2894a81f3 0x47421e808b17a6 0x21320e2c6110596 0x1a1417e422195d2)))) (q (q (q (w 0xdae08e843d0b12 0x6241bf81990709 0xae45d441899612 0x6260c48199925e) (w 0x23fc3ed88b9119a 0x22b40c446858dd6 0x1bac47f88c10f9e 0x9b61a0826c925f)) (q (w 0x259642b8ad110c9 0x269e0ea89c10f61 0x278c15b806b04c1 0x7544b1892b0692) (w 0x1b3c4798989052e 0x23fc375818884c3 0x36c07383948313 0x4740518443044a))) (q (q (w 0x12ec2ce42258586 0x167643b845d0693 0x110a4d4cbd315bd 0x24e45fb49bb823a) (w 0x4ec0c2852317f2 0x2ec1e286050682 0x3e409b89bb01f6 0x219a4dfc5f9023a)) (q (w 0x218c43289f10ab6 0x275615089c4939b 0xc8442649d781f6 0x67406b888b13bf) (w 0x206a4f2c81911aa 0xf742ad89f393e2 0x283e26784830862 0x2c8c21583f50b35))))) (q (q (q (q (w 0x1ea42dc85bd1416 0x1654150892f0f0e 0x1f3c45688c1102e 0xb2c2a289e5141e) (w 0x275c1658323139a 0xc8c40e43f58bf2 0x10c426780fb07ba 0x236446f88cb0906)) (q (w 0x1f6c45c88cd10d2 0x19a21fac9bf07ea 0x15541fa459b8dba 0x20da1fac49d0bf2) (w 0x2b542ad87a50b36 0x3e44dd80fb0766 0x2b522cdc8390bf2 0xb2c07d86050d7e))) (q (q (w 0x20dc27a89f10562 0x166c41a84310ab6 0x155441985f91072 0xfd624e85f907ea) (w 0x170406e81c506d5 0x71608e843d094e 0x6642de842b13c5 0x2544479872b1416)) (q (w 0xe1438287070e16 0x1c3c4ef436b833a 0x237c46e82a10b2a 0x22d41b5881a894f) (w 0x165415088c90fae 0x166e5388a0a86d7 0x8045af86c10c75 0x7742cd833905f6)))) (q (q (q (w 0x27e21b5c59506d6 0x66416c81ad01fe 0x12c479813d02ea 0x24443d487070176) (w 0x67434283851386 0x22e446682f5103a 0x133c150836b0fb6 0x23cc4fc82d881ff)) (q (w 0xdfc382870712a2 0xc8c16580fe85eb 0x26342ad8545094e 0xdae4ea88de81ff) (w 0x129e3d488ff15ed 0x3ec1a0836b145e 0x291c50540ff81fe 0x165448c89510c76))) (q (q (w 0x166e190883c86d7 0xdac3bd85b90afa 0x2fe443285450596 0x21a42ad88670b2a) (w 0x254c4034685931a 0x23fc2be883d066a 0x18141a087a9021e 0x219c34280fb12ca)) (q (w 0x21945fc84cf0ab6 0x15544c680ff10d2 0xfd44c6849d038a 0x43e0ee88a881ff) (w 0x2082317c4250c5d 0x1d745ee86858642 0x20dc41a82cb06d6 0x263424e81c50ab6))))))))) (q (q (q (q (q (q (q (q (w 0x79445f46c19072 0x1ae4366865504ae 0x18ec13a81b50426 0x1b741858bdd0872) (w 0x1e9437e89950d62 0xad451787a90f42 0x1b0407d86050682 0x156c2ca883709ea)) (q (w 0x26342a282e71072 0x20d441187b31056 0xfd407f849d038a 0x228a07fc98d0aaa) (w 0x3e445089f10ab6 0xb2c44f85f9114a 0x3fc24e85f90aaa 0x10bc2b88a8a8427))) (q (q (w 0x1dac3b686b10f46 0x4744dd83b30cd2 0x10c45e643f589ea 0x228c27a83f51142) (w 0x17e445285950ab6 0x181415a8555093a 0x216444f82131106 0x84e24e85f901fe)) (q (w 0x2f741fac3211085 0x2294165836b0eba 0x117c05d82de8873 0x1ac428b842f0736) (w 0x1ea43d086eb132a 0x220c30282b51516 0x228c0ee84f50872 0x216441488a50ab6)))) (q (q (q (w 0x228426785f90a8a 0x3fc24e8213038a 0x3fe24e85f90aaa 0x2b54150819d1271) (w 0x7161a088df1032 0x84e1e281770275 0x17e408e89bb129a 0x7160e288348873)) (q (w 0x15c640b89f31039 0x20ca31dc48312a9 0x6741c0863b0542 0x1e9c47f87570ae2) (w 0x71426788110f52 0xd042aa855b0872 0xb0c18e80fb0c0a 0x127407f83330bf2))) (q (q (w 0x5dc1e4813c838b 0x11041cb81bd05f6 0xb94230845d0072 0x17e40758b53063a) (w 0x15c619982c317a6 0x229445189f11141 0x227c2aa855b0872 0xccc2b8831d038a)) (q (w 0x127407f85f90586 0x17342e483e681ff 0x2f5c0458374838b 0x1140238085010e) (w 0xf9e021813886eb 0x1de221cc5951821 0x264407f46c181d2 0x172454540ff893a))))) (q (q (q (q (w 0x1f6e48c89510a62 0x13c41d98425079d 0x4f407e818508de 0x1082465c39b0272) (w 0x4ec07081a90b12 0xbaa070c11d026e 0x240c4728ba30aea 0x11341ea87330ab6)) (q (w 0x1f7c27888cb084a 0x4f40c28431117a 0x3f44fe84c909a2 0x14b42de43d58272) (w 0x156c47282a1155e 0xe6c1eb83d3084a 0x1b2447c872b089a 0xf543ad87510eaa))) (q (q (w 0x3f4470843108de 0x18bc27843d58272 0x7fc47c874f089a 0x15142fc446f8e76) (w 0x9ac23783d489a3 0x5d40c281a9011e 0x10c426887e1027a 0x214a0bac8e10906)) (q (w 0x248444a831f183e 0x2ec22787370dd6 0x2384241843102ea 0x251c48f8bdc82eb) (w 0x6a60c2833510a6 0x298404a867100a9 0x1cec3648995160e 0x69426e89fd0e82)))) (q (q (q (w 0x4ec05d80fd1386 0x23940ee81a9027a 0x12b42fc82a10ab6 0x2384142848302ea) (w 0x234445e812701c2 0x38641d88e709a2 0x2ebc394843309a9 0x198450b874d056a)) (q (w 0x255414f829102e6 0x1c1c3a8838506fe 0x12d406b819d0dbe 0x2254150869882eb) (w 0x5d424188e101f2 0x38440f819d01ae 0x23443ef849d05ce 0x236c435883b114e))) (q (q (w 0x3e619980e181fe 0x23941cd84f512e1 0x2384218855b07ae 0x4f409b81c9014e) (w 0x239c2688b190272 0x207c25a849d0bf2 0xc740bb413781fe 0x4e608e894d0276)) (q (w 0x13d42be87c9089d 0x156c19888e510a6 0x239c26881370176 0x207c25a85f91076) (w 0x3e409c88e10862 0x3fc46d849d01c2 0x3e409c88e10906 0x127407f88db01c2)))))) (q (q (q (q (q (w 0x207a070c49d0f32 0xf142fc40f982ea 0xc7c42941379376 0x26545048bdd112a) (w 0x77453086c311e6 0x17e42ad88e50542 0x229c24e88e70096 0x120c07c80ff1076)) (q (w 0xb9c435813711c2 0x229c46d88d10fbe 0x38407f883b093a 0x1d9c19c8a5681f3) (w 0x15f40de8ad305f6 0x2c64198885303f2 0x20ec15088e50586 0x113c4f4894c826f))) (q (q (w 0x13d409b80bb0266 0x16c2ad88e50542 0x26ec47084830862 0x207c0ce84b5078a) (w 0x134407c85f90666 0x127445388db11ce 0x1e6407080ff1076 0x1642fc40e1893a)) (q (w 0x384099c22d01f3 0x2392070c49d01fe 0x21ac09e855b0352 0x127407f88a7131a) (w 0x107a09bc0e101ca 0x20ec24e81370792 0x3fc47380e1131a 0xadc2bd8aba826f)))) (q (q (q (w 0x265416c89d90a2e 0x1c1c00f80c311e6 0x7741c289111386 0x156c47282a109ea) (w 0x239c09b881f033a 0x229c41d84470fbe 0x21ac070898d0a8a 0x15c44c6855501fe)) (q (w 0x2632061c0e1093a 0x4e6116813780b2 0x21b2061c0ff0186 0x2eea07fc3470682) (w 0x14fa0bac91312a2 0xa0c1db4177963e 0x7e649588428353 0xa0e01e803f05d9))) (q (q (w 0x2402148c1911831 0x6743db43c581ae 0x11be18e80fa87ab 0x26c27844d18c0a) (w 0x131c2c68c1c8137 0x8042e689f90c66 0xbb607e82ed05e2 0x254448983b9151a)) (q (w 0x101401c83d28b13 0x35c602837e880b 0x13e027809e8c5f 0x2a9a04fc4cf0c75) (w 0x9b43d4474d8416 0x3fa3aac6050c6a 0x10d439447b78646 0x20fc18f80fa8f93))))) (q (q (q (q (w 0x21c43de89630eaa 0xccc42a87b710ea 0x9642bf47558186 0x16444c486cf0e4e) (w 0x36415b81150b32 0x269c56081c30e0e 0x21fa0e1c2a10f62 0xc7c41f457f8fa2)) (q (w 0x21c43de83050386 0x8dc43f41c390ea 0x8de2c38ad51152 0x1ea411b810f10f9) (w 0x1814443826d107e 0x21c43de81c301f6 0x215426587b710ea 0x20243aa80c30666))) (q (q (w 0x18da0e1c0c310f2 0x2a242ca86f10f46 0x233c3288636846f 0x1b74254426d8f26) (w 0x18dc3d487a50dee 0x21a2182c3470b2a 0x27d4434431f8fa2 0x181425386348ca3)) (q (w 0xcd441e44a7868e 0x3ea3dbc3330eab 0x129e0e18323094e 0xc3418580ab0009) (w 0x1be445d82830b52 0x1c140e681db1226 0x2bdc454818b0b22 0x18141a382b31582)))) (q (q (q (w 0x165bd87a90c66 0xc8c0c5c0fb0c0a 0x2fda45dc1c3068e 0x12a42e6876d0f46) (w 0x12a61a38525143e 0x82c2a586290eed 0x1bc43d186f30dba 0x2194254831e8c53)) (q (w 0x18a418f44a98636 0xd1c18d88650952 0x22ec25384cf0386 0x131c54688688637) (w 0x2c3c2d480fd0666 0x1c1457487b68953 0x12a607d84a91226 0x2c3c254879911bd))) (q (q (w 0x22ec18d80fb099e 0xc6e0e1849d094e 0x18d2253c5890e09 0x12a6302853b1286) (w 0x1ddc314894f11e1 0x20722c4c5950a96 0x1e6440e46f38fa2 0xc6c0e1849d060a)) (q (w 0x16242e68a1e9177 0xd1c37985898c52 0xc6c45d84cf1032 0x2bb44fc41c38386) (w 0x2e1c4e182b70572 0x1ea427682a10856 0x67406b81890eb6 0x12d443a88710f7a))))))) (q (q (q (q (q (q (w 0x165454c83828637 0x22ee0ce86f38542 0x22ee45d879910fd 0x215445d831d01fd) (w 0xc6e061849d0636 0x1aa4351815302bd 0xae40ed87070cb6 0x2e1c4e18385056e)) (q (w 0x67406b85230542 0x148e25a88710f7a 0x254459785c902b5 0x1c1421584271232) (w 0x133c26983830756 0x15fa0adc5950542 0xe043828951158a 0xa8418e80fb01fe))) (q (q (w 0x21ec0ce852310aa 0xc6c26584d3099e 0xc6e0e180c310f2 0x2e1c17a822f0abd) (w 0x8be1a3819d0566 0x3ec18e865110c9 0xbbc30280fd0402 0x27e431a809f05e2)) (q (w 0x1c3448989510eae 0x67415083830e0a 0x8be182822f068e 0xf543828175029d) (w 0x16220a7c347045e 0x129c1c1422f868e 0xd1c434886517f2 0x6dc1038c028703)))) (q (q (q (w 0x23b4278842b05d6 0x6de14184d30996 0x16fc2be833110a1 0x238c29581b709be) (w 0x15142aa88b91586 0x1c144a889130bf2 0x1c343ab870b0e56 0x6741a382a10706)) (q (w 0x6dc2aa88de836f 0xe0426785f9096a 0xd1c0ce862f045e 0x6de0a784cf098e) (w 0x6dc2fc822f0db5 0x12740e1831b029e 0x6de06289ce829f 0x1f1c08880d91501))) (q (q (w 0x20bc32e868f036e 0x10d408841b78f66 0x79c3af41c38862 0xed400080c50cd2) (w 0x209c35840018222 0x120c4678a070a52 0x1a3c35a81c30002 0x694148865d0e42)) (q (w 0x844107837f0322 0x1b744748b3b0fe6 0x1bac37b873f0eae 0x1e843d387a511fe) (w 0x49c2ca86370f52 0xd1c3d9882b105e 0x20cc06188250566 0x3bc3ad4111829e))))) (q (q (q (q (w 0xd1c0e1c4eb01df 0xa9446941e7904a 0x81e1c184e309f6 0x18dc277842b1529) (w 0x1c1438689510eae 0x27d441a810d040e 0x2cec3f980fd0402 0x20e41a387b31056)) (q (w 0x1e8c4ac8382840f 0x244c37887570e0a 0x12cc25682070dea 0x79e412834703ce) (w 0x81e59d885d0fe5 0xd1c0f3828114ca 0x20e441980c3104a 0x2a520f3c14f0222))) (q (q (w 0x8be31b86350c06 0x1cfc2268365119d 0x8bc3d087a711f2 0x10c450384e9084a) (w 0x233c14683b68507 0x2a12146c1ff12a2 0x1cf42a0853f04d6 0x1e9c39f88cf0766)) (q (w 0xa343a78a07045e 0x1fcc1038201106a 0xd1c3d9882b105e 0x8ba135c8390aaa) (w 0x1bc43ab87a3140e 0x1ecc415826b0dea 0x94038426b868e 0x100c33d85190cea)))) (q (q (q (w 0x16642e4857b073a 0x23a431b8635045e 0x1bc44ca87050f46 0x81c41b86ef1226) (w 0xa0427284e70aa2 0x79c0c881a504d6 0x20ac41781111072 0x20941a388330f66)) (q (w 0x208a012c14f0186 0x200c01280718666 0x2b541b14025829e 0xd1c08388390223) (w 0x209426788350fa2 0x1bac4748000820f 0x1cb439b891911fe 0x6dc390868f0d6a))) (q (q (w 0x84410782910cba 0x1ecc4178b3b0fe6 0x69426784d3068e 0x442000c4dd09c2) (w 0x20e400086f10f46 0x20cc09381070fa2 0x1c42678835104a 0x53c40180c3004a)) (q (w 0x6742688b9a8003 0x23fc0764025896a 0x20e42ca86370f52 0xd1c01282810fa2) (w 0xecc23b40719066 0x1ac436e842f0cd2 0x2b1427a87a10f4a 0x15545618839106e)))))) (q (q (q (q (q (w 0xc7407d82bb0c0a 0x131c26788350bf2 0x18bc411834700e2 0x20cc1a38001033a) (w 0x1274061814f104a 0x20a411b88b28003 0x2544136407190de 0x41e241891303fe)) (q (w 0x22ca088c1570f29 0x21bc26788a10b12 0x30c038814f9052 0x287431b40718002) (w 0x12c429f858d0766 0x15dc31b41b78aaa 0x1bc439f87a3119e 0x6dc10087930dea))) (q (q (w 0x6de2aa84310906 0x112c274842b0505 0x7742a688fd0a2e 0x6dc27984ff1146) (w 0x41c370874f0eba 0x225c11b88a50aaa 0x44408688290f8a 0x2284437889f0906)) (q (w 0x30c24e814f00e2 0x147c42c40718002 0x23f2083c00100e2 0x1b7447841118dc2) (w 0x152c3d487a50dee 0x228a0a7c5951416 0x155456188a50166 0x181431a87a50dba)))) (q (q (q (w 0x6de2fc831d1106 0x66c451855b0505 0x27f427580b3021a 0x1e9439f87570dba) (w 0x225c4528a0b0f4e 0x1e6424184b50f8a 0x30c43781b71142 0x11f41d985348337)) (q (w 0xbdc3d280fd0dba 0x82c2ca8629158a 0x151444188b3098e 0x133c45085f9063a) (w 0x41c03888590336 0x20a4061886f093a 0x8da038c001113e 0x16543ed41078b12))) (q (q (w 0x2a2c1da87228337 0x109c32e88270e3a 0x2bc20dbc5950856 0x1dec0db85bd0642) (w 0x82c2ca854b0336 0x22cc3e288971136 0x220c414835706b2 0x1c4061886f06a2)) (q (w 0x23f20dbc4630002 0x175437589950892 0x13d43b9876b0dba 0x2b0c45181dd0166) (w 0x18b43e888a50a96 0x21641598829036e 0x21bc1a88883063a 0x444f80710186))))) (q (q (q (q (w 0x79e191880c836f 0x152c0cd872d0a7a 0x81e24184cf0416 0x5dc50c85830779) (w 0x79a0bbc54f09fe 0x21640bb83b30b8e 0x228424180c3063a 0x79c4414177913e)) (q (w 0x14f211bc351045f 0x228c11b80d717fa 0x20a410388a502ee 0xd44441831d10b2) (w 0x133c03880c310de 0x227c0db88a10906 0xee417640018002 0x152454e4071936e))) (q (q (w 0x142443e861903ba 0xb444a541778a06 0x18cc2cf8afc836f 0x181415a88870616) (w 0x6bc0bb81b701f6 0x131c08c8b970f02 0x1ea43b3843d0de6 0x1c1437c88750312)) (q (w 0x1c1c47981990d9e 0x279c40487bd06fe 0x59c43e417790e2 0xbd441f81c903ba) (w 0x131c1b9420792c6 0x6740bb887f040e 0x11120bbc9e71012 0x18442808797036e)))) (q (q (q (w 0x2c420e8780846f 0x8dc30c8ba101ba 0x8de308843d0552 0x3a4058896d0f01) (w 0xe6c30c845f01ba 0x13d42a485171392 0x21da058c1dd0c22 0x2e8416c86190562)) (q (w 0x270c38380bb11e6 0x2c443f82a1070a 0x3fc11b887d03ba 0x10f40c4876702ee) (w 0x67443a88710f7a 0x27ba058c9e71012 0x141c0db41778ab6 0x9ae1908804846f))) (q (q (w 0xf0423d426d93ce 0x2cec48080fd0176 0x1c14383891311e6 0xd1c21e819d06fe) (w 0xa04136818a8503 0x2c415983471582 0x2c6061849d0002 0x201c0ce8bf90705)) (q (w 0x5d45368bee8317 0x1c4434426d9226 0x1c14489895104da 0x2c442a83470316) (w 0x12744f3843d0186 0x18845d040718002 0x1c4058c0eb0bee 0x2022038c001093a)))))))) (q (q (q (q (q (q (w 0x133c379819d0646 0x674103428393ae 0x2022103c87b099e 0xa0c43f8207066a) (w 0x21ec2678963107e 0x984190883e840f 0x21d443887bd0332 0x1c1c47980ff0682)) (q (w 0xc8c404819d1486 0x21ec267820701fe 0x14820ccc0710186 0xbd442881c91426) (w 0x67438284cf02ea 0x2b04402893b109a 0xc8c19082b3068e 0x18141a38004840f))) (q (q (w 0x40cc820701f6 0x1a4027400580e2 0x12dc54a87270cb2 0x42c08682eb09da) (w 0x180c2cc82a10406 0x18dc17782f10c02 0x25443ab89f91022 0x1c2c386819d1226)) (q (w 0xc8c0c588070e0a 0x216c42f84cf068e 0xc7443288550f72 0x215444e8bc0809f) (w 0x1c14110406990f6 0x287c2548913099e 0x1d520ccc2bb0416 0x25943d488ff15d2)))) (q (q (q (w 0x237a103c0fb0666 0x23fc57442218d16 0x2b4444e87a9100a 0x21920ccc1990442) (w 0x227455542618662 0x1a4103819904c2 0x1402780fb01fe 0x208a002c0710186)) (q (w 0x279c05888030502 0xcd42078076809f 0x4d40b280330142 0xc340c280fd027e) (w 0x1bdc37e81f31676 0x181456887a911fe 0x107c260832301f6 0x2094159834701ca))) (q (q (w 0x12dc21484ec80d3 0xa432c87c70e4e 0x9ec4ce89010362 0x42c08686010c06) (w 0x1d5c59d88110c6e 0x1c34489895111e6 0x3b42af87050e0e 0x20bc0348803033a)) (q (w 0x20941a387b31056 0x227456b4069899e 0x1a4411831d01f6 0x424e804f106a) (w 0x30c0028825068e 0x13e19081f8800b 0x1de40bc80330269 0x8dc23c82d309b2))))) (q (q (q (q (w 0x1e5445280fd0b3a 0x30c437891304da 0x6da019c43d08be 0xacc02740698a12) (w 0x216443780330dc2 0x2e8425d80c30162 0x25445fd87948067 0x41c45240719226)) (q (w 0xea44514077877a 0x181403886e1124a 0x21bc22f80331106 0x40588859087a) (w 0x1441480c3093a 0x228c13681108067 0x6dc11b8503114a 0x161c03b40a1887a))) (q (q (w 0x228c0e481d51086 0x1c4370892505c2 0x1de405088830c0a 0xcc05d80dd01d2) (w 0x2c442c843d10de 0x20a4061849d0002 0x136408c4033800a 0x1a45cb87790172)) (q (w 0x2e8425d84bf1546 0xecc5a04071887a 0x228c189890f02fa 0x8dc28181c7114a) (w 0x3a43bc82d1036e 0x184403880bb01ba 0xcc19c83511106 0x127421e80b110b2)))) (q (q (q (w 0x1441480c310de 0xd6c31b40338002 0x177448989510f26 0x1de370804e80e3) (w 0xacc08388a500e2 0x2e630e84608143 0x25cc2a783a90932 0x20a44378107114a)) (q (w 0x1ea4375892481ff 0x228c0508883145e 0x21bc000849d01fe 0xcc45084cf1052) (w 0x1612050c0c3000a 0x42e2a789c70b06 0x2292083c107114a 0x23f4370807102ea))) (q (q (w 0x2ec22c81071146 0x133c414886f0142 0x10fc00280331142 0x27ba038c0c30002) (w 0x25ec1d4855b0172 0x18ac3a640a18bba 0x152427a89190f12 0xacc21780770173)) (q (w 0x2dfa03bc3511106 0x15f455041078c42 0xc8402788430dce 0x153408384610736) (w 0x228c0ee8077114a 0x220c15988290142 0xeba027c86f06a2 0x1dec2ad84651566)))))) (q (q (q (q (w 0x1dc451854b0336 0x1de45282850416 0x12bc34481471575 0x146c0e2806f00da) (w 0x2bc42be826710e6 0x225c44d83211086 0x1cac2a681dd0f8a 0x1b9c37586d71206)) (q (w 0x1dc08588a311fa 0x11644068779035e 0x2ec07280e908ae 0xd641ab8883009e) (w 0x111c24e807106a2 0x133c41480c310de 0x10bc00280331142 0x13e0008441087e))) (q (q (w 0xe6c038c9950a35 0x210c23087a10afa 0x11540e48351145e 0x220c2a288a30662) (w 0xc744c680a105ca 0x1274027885901d6 0x228400080c310de 0x13e2f080050066)) (q (w 0x1de450814f1149 0x1a41698b970ef1 0x220c4618a2e80d3 0x2a8c0ee854d00d2) (w 0x12ec25f839b1146 0x117422f859d01fe 0x21bc41480771142 0x228c0e48a1281cb)))) (q (q (q (w 0x1ea4375892505c2 0x1de411b8883145e 0x39405d80dd01d2 0x2284414886f00ee) (w 0xbcc23385ba80ef 0x1d7448989190172 0x7742a484f50a2e 0x117c1cd8b4b1146)) (q (w 0x13c03b82b31142 0x82c24e80010066 0x20a4061886f114a 0x140c0db40e5800a) (w 0x119c17940ff9146 0x243c37089130172 0x3a43bc80ff11fa 0x82c07280bb01ba))) (q (q (w 0xacc4508829114a 0x13c03b83511106 0x21bc24e80010066 0x2a8a05cc0050186) (w 0x167425d84bf00d2 0x374360406988ba 0x220c05c823700d2 0x424e807706a2)) (w 0xcc00280c310de 0x69809e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,76774611829799703144292470),(2,76773873851942115623223361),(4,1026919682362613907),(6,128657491853445),(10,128657491853459),(11,128657491853475),(12,729666712316706840),(13,974901),(18,3671430610697710896205195725226013),(19,990908478737678488),(25,76774722510264145401602166),(27,9371986445767374708919),(39,76774574936311555725189238),(42,1188963496839159812),(43,1188972292932182020),(44,139653614125096),(46,1040457420286353577),(47,95668116070537),(48,15503646889),(50,756688309946753156),(51,16845357141),(52,76773873851942115623223349),(56,15385071003414905258020),(61,14942214005766452543494),(65,869292046204256390),(69,102816619479190),(70,119997251088368065554128902),(71,95668115996806),(74,7971868418978875625020946746196004),(75,1585318751786639369),(77,12986922207437901668361),(79,12987079832878660984861),(80,1031443076219560084),(81,7969961814379671527572),(83,941357886042505367),(84,1044950023857815697),(86,10330573020586223763473),(87,126458400653398),(88,972895731307683993),(89,108203546859985421019308073),(91,68626081048911097480280740300860358720),(95,11363649242107258019859),(96,118780098020886115820675078),(97,1144019870750548086),(99,84628054184646193965113349),(102,217903139613398485610763853829),(106,1900759),(111,815240603533221912),(112,9371900858130853208182),(118,175926223028253),(119,194068164886560),(120,972895731307683997),(123,954862087519273109),(124,139652473274408),(125,1523770),(135,4685927894022678290473),(137,10256777044239291965458),(138,14647012061241271173124),(143,999917328065290387),(144,139653413519479),(145,534855084482612888824553070738),(146,963857191877664914),(150,1261056275853246471),(153,139652473626750),(155,139648245415976),(156,139649319379070),(162,9866139701226494640779349021149481066978768789510),(170,1148520721598988442),(171,93998668479505280939835414),(173,1416257950665934521067539245898760393544957958),(179,127008962355364),(187,129757741859029),(189,117658147291287),(191,100617260679327),(195,85837127659277656353087508),(196,8782597818727640525625098340900870),(197,96720707153727373082869812),(198,562166742868225056456674742646906604994566),(201,84628054184644544429195281),(207,1603346895064113193),(211,869290396399902854),(212,30830228135087779023470596),(213,574474000815766656490729963654),(221,140749568655412),(225,3468402265405987995680),(226,4538385488073688784932),(231,13134568226422339739683),(235,49851485795126143728871316108232327184),(243,105565666148380),(247,1582216129874555527191914881269764),(248,127007888580761),(249,1441221704109482016),(250,13134568225872584024105),(251,1026919682631073957),(254,109413689352324),(255,3383639),(262,17181769943),(265,42207715202458977919124774529661083798),(266,10847144907794660253730),(267,9924807708507631837218),(268,104465886945443),(270,9408884439714182324393),(272,117658012663894),(273,1441187619047604249),(274,76775312914186735701106841),(275,128657693253660),(276,1035923583082487970),(277,35666521794940442994188313),(279,105557411708956),(280,13134568224772870971428),(282,140200283398294),(283,127007687401635),(285,107900466539568310081847304),(287,129757876101325),(290,8560329682332482404521),(292,1148518522240098457),(293,96768365985945),(298,1022575348745992497062811754531),(301,131403183644834),(309,102814806540316),(311,108203214755541699262816303),(319,124825649438156246720266278),(322,15436792007),(330,175926222970927),(332,90673421170501635002310673),(339,1582186420220897410657437207363590),(341,10330559522983360274454),(342,12987079835077885296669),(350,14499438109751106387972),(351,463926290647719977),(354,99517815881786),(355,21475368977),(356,14647102133782165250066),(363,292179540974397115527594188822),(373,32039854998548797636984838),(380,8191322751510859112615),(385,1585318751787130912),(386,4685936917165254303785),(387,27404360062709763976092039114932252269254893764612),(394,4685936901221932990496),(399,118209580417076),(402,106106362101788),(403,1148524020133937302),(405,15237582612070249488413),(417,1053962173263577112),(418,175926222970911),(420,1053963823135326272),(423,111229698818212720385261616),(429,127008760520743),(431,106115422937254),(433,1286202),(436,38387232159458100209164333),(437,1022593787373584388622794924119),(440,9408663734191557648528),(442,139650863128711),(444,1144042963045359742),(451,1071983719337091241),(457,887298196832829572),(458,109412279795844),(459,950348591616016516),(460,1022406185653944452),(464,1459212463857246212),(465,1459221259950268420),(470,1531270608053313561),(472,1026937276964839556),(474,21878194247),(475,21878325319),(477,122610177982622),(478,129757876101284),(481,954868685662224433),(482,1387155418165714973),(485,2097367),(491,972895181216448648),(493,125908847075476),(494,28413003770751811152420893),(495,923326993851793540),(498,7221082577807133477003678033133604),(499,972861642219094151),(500,986377388634980484),(501,1058434982672908420),(503,128657491853447),(504,12544182333624384331796),(505,25692071982258723265708057),(506,105565666148396),(508,15436816583),(509,32946327948270095409659908),(511,571695480031198206681654205408345860734982),(514,70126110225840184721973384),(517,140754267250885),(520,140754535039062),(521,1892565),(527,972894630655008921),(528,824256599149428880),(529,17114710206),(534,14027423888),(539,141298787926060),(540,4685936921013544984621),(541,1720444884563222559),(545,9371918885174753288342),(562,1062977070777991381),(567,1482810),(570,954846687443263509),(575,139652339499127),(588,8707908163812835139732),(593,17181745367),(594,128150638308093626264731674),(604,13134550211474074476585),(618,12913288357382577635358),(619,139654017663150),(636,819754649997312054),(642,234970917046957106232311787439121556788302328103043078),(647,1144014371111755800),(649,1053968771273293926),(650,38386531012023421849829401),(655,12147228700),(656,1026915284315185189),(659,257522056795314166893839196185),(661,13577375654233758277680),(668,8523368657785120546969),(669,1396185707433091110),(670,12544182334724164198429),(680,9371986446866886082728),(681,572015433168289863),(690,126458199982199),(693,124826092376219787239112746),(695,774702703153913880),(696,76774759498341081148727449),(708,38387748668288864333783081),(717,102816417218604),(720,391859900516835353),(722,12618536781614682906631),(723,131407344877742),(724,1396185707433091094),(727,9371914380475614281880),(728,117661972496473),(730,17114529985),(736,7969952822022146015365),(760,1053962173263945860),(766,15570837657),(767,262470492258846274375257702404),(781,1144041309146636312),(791,25692072022793869227982877),(796,103367511432038939215175750),(797,12986931214090957758493),(809,17181761752),(810,14499438098204019703812),(811,1825580282690812405835944039596036),(812,14647012050793696116740),(814,14610172612439680614406),(815,15089733908562725355524),(816,15089787958356128956422),(817,175926222888985),(818,3800484171886946000916),(819,3481897),(820,1612358492500041798),(821,3547417),(822,17181614185),(825,193132549882357630730099539972),(827,3219725),(828,141301472280660),(829,14351918195407746891782),(830,14462598659850004201478),(831,1144040759390822424),(832,14794640053176776130566),(833,17181761751),(834,102815611846696),(835,4685765761137155219476),(837,1892505),(838,13577290084189959725097),(839,3252503),(840,1744480360882367976155257424183302),(841,2810137),(843,3449113),(844,2398342471100536193044),(845,3514649),(846,12986922207441122992153),(847,222855200083420924066255790098),(850,3350811),(852,3416349),(854,3514653),(855,3547421),(856,15385134061506068627506),(857,15503532185),(859,125908847075538),(861,1387155418434150425),(862,314456417200018848218079264793),(863,14130755464493819117618),(866,2056318),(867,257507548283359593711190442004),(868,3547433),(869,3186987),(870,3219755),(873,11437373172956055093273),(875,3481901),(876,3547437),(879,15384998937023700443156),(881,17181630633),(882,841892317396766186440424194068),(885,3547445),(886,2393542229418190853983397860261896),(889,38387195225417763726368800),(891,3547447),(892,3383611),(893,175926223028265),(896,1531273906991308820),(897,139652339515511),(903,4058747622506614882349),(904,3219781),(906,14499618272979467206722),(907,3252549),(908,247610979993596671374374518788),(910,3252551),(911,292182262238226999191393189908),(914,774708206148550700),(915,14610298737421724516418),(916,27808540860944495759736852),(917,3481969),(919,2793753),(920,3449173),(922,7221379649562506678158901750562836),(924,1387155418031357977),(926,3763455571901072670726),(927,3514711),(929,756693807639068712),(930,1144003375592931454),(931,1026909785281298532),(933,729668911339962396),(934,886400735498763035597401940009),(939,3514721),(940,139653413257335),(943,1387138925356941332),(944,3449189),(945,1720444884563222575),(948,292187098568775839153142677552),(950,3449191),(951,963859390498111574),(954,810737003167514676),(955,1720444884832018494),(956,864780198695960640),(961,128107467563177),(962,1878047779360841753),(964,15237560108916392214578),(965,954852191243370580),(966,12617996332616766644249),(967,31132238197548901095252000),(968,8560262136582059917444),(969,11437512784544503603238),(970,11437512784544503603222),(973,35666447904377508301316118),(974,3137857),(975,1130524467246309524),(984,1441187619047579689),(987,10536517676),(992,1761449),(993,89464347758918368374235141),(996,27808540860928552639561747),(997,1035945572240908312),(998,2089113),(1000,1892567),(1019,2089175),(1029,115460311817415934993768476),(1032,1720444884831887422),(1034,1053967671761666148),(1046,2398315445104255639572),(1048,139652339310711),(1058,116560379936832),(1060,1144031963566235676),(1072,1144031967324332116),(1083,129208120131762),(1090,28413151358216850119065620),(1091,4685765761137155350569),(1093,2398315445104255696916),(1095,5213153742140512591261543649657001),(1100,28413003779760659674603549),(1102,4685864843628096479261),(1108,4685765761137155317796),(1109,175926223028249),(1111,169878909075481),(1115,32644797613773472068378665),(1119,1603340298196131876),(1123,12986931216839938154527),(1140,175926223028269),(1141,12986917703841965408285),(1142,1585315452513681437),(1143,103374594954741094686318623),(1145,3416373),(1146,3449141),(1147,2150158270771006118228631549427716),(1148,3416405),(1149,2793793),(1150,11363649243207575085076),(1151,3547457),(1152,169328482099220),(1153,3481957),(1154,3984960646212179370025),(1155,11364059142792415715348),(1156,25942680000359466078481550488527759928556655788036),(1157,38387195256955607179378710),(1158,118207701368856),(1159,31133566412661804620914708),(1160,31434469602905265302405128),(1161,3383607),(1162,2629943),(1163,99516003221528),(1164,3383655),(1165,107900983327660189825122374),(1166,17181614233),(1167,2924865),(1169,3514709),(1170,1387164214258737193),(1171,1531272257522393108),(1172,1387164214124494893),(1173,1387137825644060713),(1174,23575750763100529028571140),(1176,2793781),(1177,1441187619047448601),(1178,11400484171913575448596),(1179,999917878962200774),(1182,3449175),(1183,3137879),(1184,1860056473280503870),(1186,4685968426419525935152),(1187,1441187617906696224),(1188,12987079835627641561120),(1189,124258908332210),(1190,104465887043734),(1191,3137895),(1192,3383679),(1194,12986931214640713572381),(1195,990910679573217413),(1197,972895731307823254),(1198,12618104422856315822087),(1199,2892097),(1200,17181761765),(1202,115460311817429129133301812),(1203,2150158270771006118235229424582662),(1204,1582191373794443236556237485244420),(1205,17181630677),(1207,3137889),(1210,17181769881),(1211,959366236701114504),(1212,141299324289076),(1213,17181745368),(1214,567045152502920110435027959940),(1215,954858789118541908),(1216,125906229469332),(1217,69520282108335583481053334),(1218,1876121),(1219,2531629),(1220,3416365),(1221,12544177830023884120084),(1222,1900697),(1223,114362364010649),(1224,1769641),(1225,1384601),(1226,3416421),(1227,3023205),(1228,815249400096039045),(1229,107603769666379853054386229),(1230,169328482099236),(1231,990908478737547305),(1232,869295345141858454),(1233,869295345141883030),(1234,12987079835077885730848),(1235,2398355981899217051668),(1236,9224196293453992312964),(1237,9445881521099196866743),(1238,3791262811320206461029392480079714459777548292),(1239,1044961022799683748),(1240,1900737),(1241,1900757),(1242,1745065),(1243,1040450275608510614),(1244,2398355981899552464916),(1246,140754603049180),(1248,176475173322772),(1249,2398315446753187594260),(1250,572013781887442992),(1253,1769665),(1256,17114661080),(1257,1153061709118038183),(1258,572013781887442985),(1259,837739356592021545),(1260,1603340847884836900),(1261,1022438076189417620),(1262,17181253785),(1264,1445702215133274137),(1265,119688341966159519812812806),(1269,1581225),(1270,13577375654783514107984),(1271,1062977070778040533),(1272,55314923860273309646774357),(1275,3984960646211776692265),(1276,1720444882952634419),(1277,11585127269531094761514),(1278,103367511432038939215175702),(1279,1744450650320982405170890815881220),(1280,15053020596840490975298),(1281,1657384043480096785),(1282,84628312650750550461325332),(1283,1585318751787196493),(1284,169328750534692),(1285,1720444883556819006),(1286,14352044320389790793794),(1288,990910679707459780),(1290,1031417234541576325),(1291,2555776747748960717202868393869318),(1293,89464311135655545251635236),(1296,100067705274412),(1297,968374537145335961),(1298,1387141124380270633),(1299,2629913),(1300,1265547233580154912),(1301,472919693773339706811528429588),(1303,1720444882482872379),(1304,89464347790447414392070149),(1305,10330559522981481201684),(1306,102761941677051505598177305),(1307,1445706063827042336),(1308,968378385771675801),(1309,175926222913565),(1310,12544339963460102823956),(1311,3136239260594820497433),(1312,2398315442904896897044),(1314,36264825269981265463183259767545754283580166553604),(1316,17181630617),(1317,17181745321),(1318,2097305),(1319,314473646274691918979631038534),(1320,3449129),(1321,2097381),(1322,26296534919090384597680153),(1324,108864805871769),(1325,26598323611591230288461832),(1326,1764762774112797123438590556241924),(1327,26598766324441800062976008),(1328,10920927384338698674184),(1329,1026915276597567525),(1333,1387141124380196884),(1335,837765198806908986),(1337,12544321949061593341972),(1338,7969961814378463568008),(1339,1387138925357015081),(1340,130857454854279),(1341,1026913077574344741),(1342,1044953874766020677),(1345,1040453574210543826),(1347,9371810785588415938718),(1348,11437445230550093045801),(1349,1720444884832018526),(1351,11437733491713040113714),(1352,8412471985915394564120),(1354,314470320990737138909272211462),(1355,1022603762377029074486142230629),(1357,92918933798936),(1359,13134568226422339821604),(1362,1071984270166999255),(1366,118779396986073866154590212),(1367,10920927384338698674214),(1368,3136239260594954739737),(1370,1022439175701061830),(1371,102767181133343787298562073),(1372,1387155418031472665),(1373,25390246427773483714920452),(1375,1581114),(1377,1876183),(1378,1720444883556614203),(1380,1053962173263806516),(1381,17248010304),(1382,175926222913561),(1383,175926222856217),(1384,1720444882482896955),(1385,107598382910851810972770345),(1386,1720444883556638779),(1388,193519952715808),(1389,14610312254268725903426),(1390,111232096331939019871346729),(1391,9224173766658688598148),(1392,12147064860),(1393,202317119479856),(1394,1261056276323049479),(1395,12986931216290182504480),(1399,118479416146543790589607942),(1401,104465887019031),(1404,1071983719336976550),(1407,8276064954694311554513083642109972),(1408,89464348029139843910148101),(1409,267898183850559459647635643346037609508232057520701444),(1410,11437445230550361497641),(1413,10920972448372451778596),(1414,13134563722822712401961),(1416,128105185067060),(1417,17114661057),(1418,572004985391734809),(1419,12544200349122673451028),(1420,100617461989524),(1421,1040450275608289427),(1422,11474298200046774444057),(1424,68626101373420936270873794360755544146),(1425,1720444884832075863),(1427,8560320693277451124884),(1430,38387195243426663872405526),(1432,8701688575051048747328949752897556),(1433,10330568524683446263828),(1435,1148555908655538335),(1436,59489889687646532752506192862141669446),(1437,11437553318590417379350),(1439,11363649242107861958661),(1441,25692072022796068251238425),(1442,3023169),(1444,959382182505422996),(1445,1031443076219551892),(1446,117112082825364),(1447,972861633695227913),(1448,2089176),(1449,1810648),(1450,2097365),(1453,2089192),(1454,255035295425001064963810598944),(1456,140202900865202),(1457,2393557092557860895820887300947988),(1458,107605761626497342771732516),(1459,1878047777414856729),(1460,30528587061574420576673817),(1461,103065279977135281921474630),(1463,419240837358325359305714266051415610802180),(1464,262472003526792244405626601478),(1465,1761473),(1466,15504023768),(1467,1612358492500041766),(1468,1581209),(1470,1745089),(1471,17181761749),(1472,13577299091390623776813),(1473,15369699497),(1475,3136239255646816829469),(1476,17181745305),(1477,141301471936576),(1478,2097321),(1480,103374594981762692249215001),(1482,986407079945846932),(1484,1022435876964302917),(1486,14093884494345342271579),(1487,210560839303193),(1488,120960709206164),(1489,107598382910851808959569961),(1490,13134550210372348305444),(1491,107605761608481292780216356),(1493,980554899980744526055151501318),(1494,7969817686545936883848),(1495,391859900382593053),(1496,968391031162069145),(1497,855784545655709849),(1498,15503917225),(1499,98967388602420),(1500,141298787926065),(1503,100066900230198),(1505,819754644225564726),(1507,129207449059484),(1508,54709501719765363653476376),(1509,28413003770751811152224276),(1511,14131012171872944799826),(1512,982944340424173133789904551940),(1513,12282380423),(1514,9445881521099197071574),(1515,12752183431),(1516,105563652882476),(1517,9445881510103007002805),(1518,1603338098971156525),(1520,1032535083446714748774889324564),(1521,10330573020586223779857),(1522,14093884496544902397999),(1523,38387379737915390433820708),(1524,945892580172161096798119354456),(1525,102762089264516544363667481),(1527,11437445230550092947478),(1528,30527775301252385926938665),(1529,2398315446753187569689),(1530,126459139391593),(1531,115460902086188752681025588),(1532,810740296265924657),(1539,8412670144302153113621),(1540,84628054283725385901482004),(1541,2089129),(1542,463926290513543213),(1545,90673421260580225223573545),(1546,26296534919090384597655577),(1549,89464348029142592689324040),(1551,1387137825308483604),(1553,2097383)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478316 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x228c505894f0165 0x3ac22f88a50752 0x21bc18e888306a2 0x1a442c868b0186) (w 0x127401988a1009e 0x600080051052 0x161a385890609 0xce24e89910001)) (q (w 0x13e26784831131 0x18ea034c5950e1d 0x36459f407792be 0x37606287c88173) (w 0xe7c05c893108a5 0x134c46340b981b2 0x2ac250869e81cb 0x2cec186843b0c6a))) (q (q (w 0xd1c48986f912a2 0x228207fc6050566 0x67431741078f82 0xfdc12f80748217) (w 0x54c0af816101a6 0x1a0433d86a30cea 0x13c45d5809d011a 0x1c144a088de811b)) (q (w 0x34e30280ed113a 0x2712086c43f1729 0xc8c44a4111853a 0x2204474833b0233) (w 0x96209ac853114e 0xcec5868c130da2 0xd1414a820300f6 0xb1c474854d0afa)))) (q (q (q (w 0xa5c46887df155e 0x1b9c48186d70cce 0xacc49588f50e12 0x4d45c3881e827f) (w 0xa5c49588f50e12 0x220445382b310a6 0xa845c341359076 0x20ec09a8335103e)) (q (w 0x236c44088a70566 0xcc061849d0266 0x126c1d4841e8267 0x2ec0508b4a826b) (w 0x4d440f819d1386 0x22040ea813f11ca 0x28641d82a10936 0x25f209fc33510a5))) (q (q (w 0xea44f7849901d2 0x249447285870ab6 0x6741c2870711e6 0x284429813f103e) (w 0x220445387e10542 0x4cc09c883b0936 0x1d12050c0c30066 0x239a06dc0db01ce)) (q (w 0x22540ce878f0d16 0xcc418e881f10a6 0x28443581370666 0x30c0198881114e) (w 0x1f3c15587aa8067 0x28d43f840a1807a 0x30e1c7838b115a 0x44c06ec2b901b9))))) (q (q (q (q (w 0x1954338805681cf 0x14c0e689ac81d3 0x8601080d103ba 0x1f92089c8f317c1) (w 0x1f043f241339322 0x13c4d381398ff6 0xe1c3f5413f88ea 0x18cc3fd80ff0b1a)) (q (w 0x1c143ff8951145e 0x181414e88e9138a 0xe1a07fc8870fca 0x3fc3f641478b1a) (w 0x1f9c09f87e30646 0xef43ff40ff8066 0x53e23a8686827f 0xcd419087e30fda))) (q (q (w 0x4e207fc0ff0066 0x11d40ce804f1116 0xc8419187e70fc6 0xcc07f834101f6) (w 0x4e62698a9481ff 0x54e259842709e1 0x28cc269802d13fd 0x28d439c80c30142)) (q (w 0x23e434b88110c6a 0xadc15c895111e6 0x1c242e685d30566 0xdfc4dc87050e0e) (w 0xcc0d1848901a2 0x2bcc519416181fe 0x13c25a80e682cb 0x1c2434b8164809f)))) (q (q (q (w 0xac440488050cc6 0x23cc36f8ab9096a 0x13a073c48901a2 0x2b644f188050d1e) (w 0xb1c33180a11466 0x39c38386950ea2 0xce40d1848901a2 0xc84191834b068e)) (q (w 0x68c28a80fb02c2 0xdea027c03301fe 0x28614b81d51382 0x39e2e6877711b1) (w 0x2fc446c8551180d 0xacc41989a716ba 0x221c41940ff90f2 0x28bc46a88d9070e))) (q (q (w 0x586331870512a2 0x21e407f822d0d79 0x152c0ad40ff82c2 0x7740b388d682b7) (w 0x16544a241618392 0x23cc03082db11b2 0x59640b80ed0e0e 0x5940b3c90110f1)) (q (w 0x212c1e1888b1066 0x1c1c47980c90346 0x1bca0b2c81701da 0x1f3c0b088d902b6) (w 0xb6a0b0c8c1115a 0x1c144a8806101ce 0x205c076870711e6 0x5940b0883302ce)))))) (q (q (q (q (q (w 0x3b438388f305c2 0x39e40b80c90346 0x2e0c07e84810255 0x1a5c46b883305fa) (w 0x1c240f181d50596 0x198c5f980c910f2 0xf0c40b8339068e 0xc8419180e71096)) (q (w 0xf0c07f40e78346 0x2b540ac83351096 0x1c144a88a2f11aa 0xd043fc81a303e6) (w 0x3fc0a7881681ff 0x1c144a886330b1a 0x3ec302834103e6 0xcc3fc81a301ce))) (q (q (w 0x2b45b7404f809e 0x3fe028813081cf 0x2292097c097025d 0x1ddc24884c71506) (w 0x10bc2e588a10c6a 0x18d20a7c44f162e 0x229209cc6330272 0x1ddc450858d070e)) (q (w 0x53a0b0c8110c66 0x1f0405b414f8912 0x2be205bc9d9114a 0x2b1431988a50b1a) (w 0xc8c44141658c0a 0x2b409c860502cf 0x1c0434d87c5112e 0x12d440684b30912)))) (q (q (q (w 0x1b844a88923029e 0x1fbc06887390dd2 0x2a3c0b241758066 0x28bc0b088a110de) (w 0x244c0b381658c0a 0x248c0a784b5101a 0x1ce437486e112a2 0x20a401987ef01a2)) (q (w 0x584437416782ea 0x20a40b385cd0566 0x1ce4370895102ea 0x13c44f80330fde) (w 0x20a40ed80e682cf 0x18cc26981610b32 0x173415b89f910de 0x1cdc3758ab91202))) (q (q (w 0x1b7c34a87a1029e 0x3443e288971136 0x7545ec40e78912 0x39c25a81e6829f) (w 0x244c4a8816482c3 0x220c15a86bb0dc2 0x20340a7882902c2 0x1fbc44f80e7096a)) (q (w 0x39e019804f02ce 0x1fbc58b8ac31141 0x2cc40c7867c82c3 0x22844818491012a) (w 0x2c5c37486e7085e 0x226c38086e5089e 0x122406887c5112e 0x8c45f48726812b))))) (q (q (q (q (w 0xb7445f85d1022a 0x1cdc39986eb1206 0xe7c1ce8add012a 0x225c44d854d0a4e) (w 0x1df43a886c30f8a 0x44c34a80ad0f42 0x41a04ac0d10912 0x133c0834113962e)) (q (w 0x584451410789d6 0x1ce43748923012a 0x25601987ef01a2 0x248c04a81131051) (w 0x1fbc06887390dd2 0x13c0738033113e 0x12ac191899e812b 0x227c04a84b5101a))) (q (q (w 0x223a0b0c033009e 0xbf202ec4ff00ba 0x3f43bc8a1505f2 0x296c095811f0096) (w 0x2c8c26384dd1142 0x22941fc85951516 0x15745258b8300ba 0x86444182b50c0a)) (q (w 0x2dc2be8bd880bb 0xd44437805d1146 0x58441483231106 0x1b9c4a8869b1206) (w 0x203439c86e10dd2 0x12240688095096a 0xcc027889f0fde 0xfd204ac0e70672)))) (q (q (q (w 0x1d4408340b783aa 0x2dc083c6df1052 0xc8c4068197096a 0x1fbc44f848901a2) (w 0x1ba44918020816f 0x2034483819714b6 0x3443e2889b029e 0xad444f87ef0912)) (q (w 0x17408940219106 0x1ba44a8869b1246 0x122406886bb0dc2 0x220c1a8886f0672) (w 0x228c0f18bd880bb 0x20a43f7889f00ba 0x220c1a983550042 0x65c25a810680bb))) (q (q (w 0xd54010805d101a 0x34405b888306a6 0x13c44f87ef0912 0x8604a80e70066) (w 0xdf2027c2790a61 0x1fea02ec3310ade 0x9c44e86210946 0xccc18e87e301f6)) (q (w 0x8401987e9045a 0x2544c087e4812b 0x25601080330fd2 0x23b405bc2990271) (w 0x18144a889890eae 0x1c340ce832b0afa 0x1f9c07d87050e0e 0xcc418e805d0fc6))))))) (q (q (q (q (q (q (w 0x1ff43d587f10666 0x1f8c44e8a9a81cf 0xc7407d81078666 0x1fa404a80e70fca) (w 0x1fea04ac0210066 0x94267815b121a 0x7ac06f87e3033a 0xcc3d587f10fea)) (q (w 0x2754311813e81cf 0x39c18e80fb004e 0x8b401980210fd2 0xffc398844e81cf) (w 0x275c3ff41138862 0x44c3fd87d1063a 0xa8407387fd0a9a 0x1eac3f887f50fd2))) (q (q (w 0x25405d80210066 0x942678a9a812b 0x2543f283330fc6 0x9601080330fd2) (w 0x1f9c383857d00e1 0x1ff42a6833100ba 0x2da038c9910fca 0x18144a8832b1312)) (q (w 0x3ec38287070afa 0xc7402e87e30fce 0x1c41ce83330662 0x26443f287ab0fe2) (w 0x12042d88ac30ffa 0x8401987e9004a 0x1761a0846e804b 0x9425a83330fc5)))) (q (q (q (w 0xcc01087e900ba 0xdf414b87e6804b 0x29f422640718662 0x2c442e584910772) (w 0x56c09c886510d2 0x1094213842b099e 0x1d5c4d284f109d6 0x1c1c386895111f2)) (q (w 0x216c3dc82230e0a 0x2fe40d1848910be 0x2ad204ac021045a 0x16341dc8aa5098e) (w 0x18cc5fb86351622 0x18141a08ac50922 0xb2205bc0fb12ca 0x3941a389e30156))) (q (q (w 0x27c519809502be 0x201c06584b50326 0x1a5c3ab80b70646 0x1c2438689510d52) (w 0x2fe41c287050e0e 0x122442f87b9045a 0x25601280210346 0x259204fc09f176d)) (q (w 0x21a44a88633028e 0x1af44e2870510aa 0x3ec302829d0cc6 0x68c0ac83230f6e) (w 0x3bc04f40e59046 0x208c0d180e5100e 0x28cc5138acc813f 0x20f407e80cb053a))))) (q (q (q (q (w 0xc8c19082fd100e 0xd0442a80fb0596 0x27c072c339068e 0x2560128021012a) (w 0x4e2073c01d03dd 0x114c51e83f10716 0x1bb2077c48915ca 0x44e01e803b007e)) (q (w 0x254447c869701dd 0x269438287070e12 0xe0a077c48909e2 0x47e152842b146e) (w 0x1a5c3ab809b0261 0x28a204dc7090e1a 0x4fe0d180ad053e 0x1c343ab81a301dd))) (q (q (w 0x1224076809b01df 0x18841e540ed8346 0x20720a3c31d004e 0xccc0a380610222) (w 0x44618e80fb15c2 0x1a0450080cf0135 0x1a8435186a50cb2 0x9ec0da825302a2)) (q (w 0x14ec08089fb061a 0x44440482bb0b52 0x10ec4058633134a 0x244c37c89510eae) (w 0x12241bf87050e1a 0x3ec1a086050346 0x203c4098ae1063a 0x3b204dc3330f5e)))) (q (q (q (w 0x3b625a80cb0682 0xc7407d81018136 0x9604a80250066 0x219a04ac557048d) (w 0x33c07f41118946 0x51e49f89f881ff 0x920a7c03d0d21 0x963138377088e)) (q (w 0x58c035806f0271 0x12d44a8832b0d52 0x1f8c3828707033a 0xccc03880bb0fce) (w 0x940e48b190662 0xc7407d860500ba 0x189c01987f10f56 0x25843ff406b86ee))) (q (q (w 0x267c5ae87fd0c42 0x1f8c14b81d9033a 0xaec19883330fce 0xcc223806b0fd6) (w 0x17401283770c4e 0x111c080831d01f6 0x3ec1bb86270066 0x41c3f24025863a)) (q (w 0x3b4223809a80d7 0xddc313803300d6 0x17418e80fb004a 0x1ae07287e8804b) (w 0x12d40c5813f01dd 0x8b424481590196 0x1c144a880b680e3 0x1c440383231156)))))) (q (q (q (q (q (w 0x84012806b0fd2 0xddc3138033088e 0x943f4806b013e 0x189c01984470042) (w 0x15f45f3402586ee 0xe44297406b83b2 0xa745c04071871a 0x27e1d883ce8137)) (q (w 0x1442035c54b00d5 0x293a05bc38b0722 0x10c420b841b0832 0x143ff40e5918a) (w 0x275442840058fd6 0x3be4ea88e281db 0x2084290829d17e5 0xacc55c41019006))) (q (q (w 0x654065812a820f 0x31415c82da8273 0x4fe18e859a818b 0x1e4a0adc2c309f1) (w 0x6c3ca41618036 0x59e2ad846482cb 0x1e6a0bac0410e79 0x6c16b41798036)) (q (w 0x2ce2f280b282fb 0x14e20c2c5ef0455 0x15243a6418b892a 0x64e2a38368831f) (w 0x34a073c09301cd 0x6c52240d38682 0x66e2e28b028333 0x14f2046c2710119)))) (q (q (q (w 0x17b40c741af8906 0x39e01d80e6831f 0x1aa08fc1a5023d 0x10c40cd406b8536) (w 0x6c6191826a8337 0x94313861b0cfd 0x1d643e88702836f 0x7363e08838838f)) (q (w 0x28e42fc82130885 0xccc110811d092a 0x11fa0edc3770586 0x76a0f3c8690fa2) (w 0x189c2f385e5063a 0x189c0e38025036e 0x6c2f281e7004a 0xc7a0dbc627004a))) (q (q (w 0x2b820e3c47f0bca 0x265447183ad033e 0x88c3838ac311f2 0x67e2e282a10242) (w 0x20c442489e11265 0xc7407d83410b8a 0x1f4431381b7004a 0xc7407d8341033e)) (q (w 0x6dc31380250bca 0x3400b8ade833f 0x20d40308120836f 0x76c3e881cc83b7) (w 0x189c01285e50bce 0x2efc41241cd833e 0x67c01285e70bd2 0x2ac0a7419f839a))))) (q (q (q (q (w 0x6c0e340ab82d6 0x5ae0cf8627004a 0xfe020803f0a65 0xddc0cfc5e50065) (w 0x26c48b41c78c4e 0xb0c3fd836b0ef6 0x1fb20e6c5950bca 0x1f8c0ce8315063a)) (q (w 0x156c3fe40f181e2 0x17e407881cd03b7 0x3c62a582a1092e 0xa843e88bc90ff5) (w 0x5ac3fc80f10ffe 0x218424a822481e3 0x126c2b841cd91b2 0x71c00081cd03cf))) (q (q (w 0x8b40b5862706ee 0x26d43f240f181e2 0x71e078816b0ff2 0x1acc46c85e501c1) (w 0xddc0f386271066 0x71c078816b0c4e 0x143c292800481c3 0x104c3ff40f18c4e)) (q (w 0x1f0406940f181e2 0xccc18e87e30fda 0x3c43f28497176a 0x34e070816b0ff2) (w 0xddc43c85e90065 0x5ac06980e10c4e 0x4058870281e3 0x3843138377045a)))) (q (q (q (w 0x606980f10936 0x17a43ac81f11049 0xddc07880010066 0x606980e10c4e) (w 0x76404d835b0471 0x1c24528854d0542 0x146a058c70b0e56 0x7642be80b11732)) (q (w 0x2c638389950a9a 0x15f43d8891f0a35 0x1fe2069c54d03b2 0x1fa400d8025092e) (w 0x3c62b9816681c3 0x22a43f383210fd9 0x1ff41168a910872 0xe6c5d241c78ffe))) (q (q (w 0x2ec479846105b2 0xe144e187670e0e 0x1f8a0c4c19d0312 0x1eac0c481cd8646) (w 0x943fc87f50fe2 0x1fb42a682a10036 0x1ff41168a911152 0x2c419087e68313)) (q (w 0x21dc0ce8457070a 0x12ec26083430fc6 0x1fb41658189097e 0x2a440e382a11152) (w 0x6c01287f90ffa 0x3c42dc40b1845a 0xe140ce81cc81e3 0x1fb4078878711fe)))))))) (q (q (q (q (q (q (q (w 0xa842a5859513aa 0x3c600d80250ff2 0x2c40788b750ffd 0x160c280817681e3) (w 0x12fc25d834302ef 0x943fc80b101e2 0xa845f840b18036 0x1ff405887eb068e)) (q (w 0x3c45ba800481e3 0x1fa400d80e10162 0x1600080e10266 0x2c6000816b10c5) (w 0x6c31383770065 0x2c600280b101c3 0x11fc434818b10a9 0xcc31385e50bd2))) (q (q (w 0x2c4070862706ee 0x2442000c001000a 0x11fc0124005852e 0x6c01040b190c6) (w 0x160ec800481c3 0x3c614e81e317e5 0x2192099c0c91115 0x2822087c8dd021e)) (q (w 0x84431418983ba 0x2e7c568418b8c4e 0x218c00d818a838f 0x22ac3ce8ad48317) (w 0x51c5c841cd91be 0xc520a3c1570da6 0xd040e34157853a 0x79e15b8654838f)))) (q (q (q (w 0x6c440d84391039 0x7ae29082a117e6 0x174c25589db1641 0x1d5c16c84eb0b9a) (w 0x1c14383870d11e6 0x133c44589470176 0x7c62ad89b283df 0x29ca0f9c16b1065)) (q (w 0x12ac47c80250196 0x267c38388d51032 0x17407d88ab038e 0x49c2d8831d0666) (w 0x189c05841f98002 0x189c1bb847f0042 0x2c60f981f90043 0x3ec2aa81c70399))) (q (q (w 0x418e85f900ba 0x146a02ec0b1092e 0x15342be852b0bfe 0x1d5c06388eb0606) (w 0x1c344ca86970e56 0xe1438387090e16 0x4fc40381d9052e 0x121c26780fb0646)) (q (w 0x219c42f885b038e 0x68c223882310ca 0x31e058805d0002 0x4ce42681331031) (w 0x736190832303d5 0x43e07d81c7021d 0x3ea0f5c001039a 0x20e40e384390d0a))))) (q (q (q (q (w 0x15540f58835106e 0x7ce063805d0002 0xa845f981ef0361 0xc8c2908133090e) (w 0x7ac08781a30642 0x3c4401410f8002 0x3ec19083231042 0x43c41a8837038e)) (q (w 0x402e80c703e6 0x59a02ec0b1092e 0x17cc063c61f0c42 0x2c424b805d0ab6) (w 0x23540e380fa80bb 0x125c010816b063a 0x86000805d1322 0x17641081571071))) (q (q (w 0x17407680d301dd 0x18840138a110736 0x17e42fb855b0aaa 0x68c19880210922) (w 0x3ec1a08001024e 0x31c251405d863a 0x2d142ca809a8163 0x219c09f88690cc6)) (q (w 0x34c0e6810081a7 0xb2c4a5803717ea 0x431383210646 0x62441c4037887a) (w 0x131c49b83b911c6 0x2b5418f801b0c6a 0x1c14383895111e6 0x3ec1a086051156)))) (q (q (q (w 0x5ac0c58001006e 0x8402e83770922 0x18841df8a10806f 0xdc2d7896b01aa) (w 0x1740b5818b0162 0x4093862706ee 0x12444c880210922 0xbc59340218042)) (q (w 0xf3405280650062 0xb82017c3a907a6 0xe942f8403183ba 0xba01bc95708b6) (w 0x51a017c4970ab6 0x1760848487099e 0x57a032c0cb1795 0x121c4a440a58156))) (q (q (w 0x84410789688157 0x28e2058c2ef05e2 0x1c00c40d38586 0x35c17040d5801e) (w 0x3640f082e081db 0x170c0dc82f281b3 0x190c23985f681df 0xfb42d340f1929a)) (q (w 0x274c0c085370776 0x253432186410bea 0x2312080c2c305f6 0x2c5a087c4170c72) (w 0x42449a41338e5e 0x5a40b78b62828f 0xaf407786b082af 0x5a460440ef8182)))))) (q (q (q (q (q (w 0x5ae0b9815682d3 0x118c2d286930259 0x2dac0614173890a 0x57a0c5c01b071a) (w 0x173c0c641b9896a 0x24b401184510b96 0x4c449384d509de 0x63634087490e02)) (q (w 0x201c331895f12a9 0x190c2638323027e 0x11bc42b83390c92 0x3c209fc4890c16) (w 0x198c51040f18c92 0x131c275875b11fe 0x68c32486431786 0x8e20e3c02100ce))) (q (q (w 0x71a0e6c54d03b2 0x3c6010806701e2 0x4e20dbc015036d 0x10cc22740a5814a) (w 0xce419d80f0838f 0x2fd404d87b681e3 0x128c341872b10ce 0x2edc5fc8acd0e16)) (q (w 0x1abc16380a483d7 0x25543ad88ff0cd6 0x7ac40380cb096a 0x108c321858d098e) (w 0xcec42f833d0c92 0x19c09f80f10346 0x402052c3390042 0x219443d80f18c92)))) (q (q (q (w 0xce40108067014a 0x296244813f0676 0x131c19980651011 0xce408486490c86) (w 0x8403384850862 0x4061f781b680cb 0x4e409fc7850d29 0x3ec19d83331012)) (q (w 0x1942428431063a 0x19c231833901e2 0x72c52e40658042 0x1edc2b9833d060e) (w 0x10ac191862510ae 0x13ac27784ab095a 0x1a5c3ab80ff0606 0x1c1c384870d1312))) (q (q (w 0x217c24282a1070a 0x192432184c710b6 0x68c19c802100ce 0x2940328c0b1046) (w 0x9440eb40f182b2 0x30442b87b70ae6 0x1c6c19186250cee 0x13ac2f583b70956)) (q (w 0x27f42358a330606 0x7fc4c486970eae 0x1c1438387090e1a 0xa8452f838500a6) (w 0x1214218815901e2 0x190c263885b0f72 0xce401080670c92 0x19460588230346))))) (q (q (q (q (w 0x1dc56640c1814a 0x302c060880717f2 0xce43248643098e 0x294032802100ce) (w 0x1de21584f080cb 0x34401082a10319 0x1d5c491869b0dc2 0x2d9a052c1a30dd2)) (q (w 0x13437f8707022a 0x8450b835d058e 0x95c2b48788809b 0x2bfc3668003086a) (w 0x19f4330814f014a 0x1ba41f980991246 0x1aec15a86990dc2 0x4ac0b4801b009a))) (q (q (w 0x6c2001c0d10262 0x190c2638955053a 0x8419c80670c92 0x1c241c286e90eae) (w 0x136032810711ea 0x134052c48116a1 0x1b7c3838662809b 0xc84404883f096a)) (q (w 0x3440d1804d0646 0xa026c065014a 0x1ef4374869b0346 0xcec35d887510e2) (w 0x29402680fb067a 0x292c40140a580ca 0x174c0f183dd1036 0xa7444583f31386)))) (q (q (q (w 0x190c263806501a2 0x19c32483230346 0x30624483390042 0x12d436f875109d5) (w 0x131c24480c10362 0x19c0d186490c86 0x8419c806501a2 0x4b456c80028183)) (q (w 0x122406180d10912 0x2941738447024e 0x1d5c491869b067a 0x30407d86bb0dd2) (w 0x24b2052c1a300ca 0x1c62060c099052e 0x994133825103c6 0xcdc0ac80e70182))) (q (q (w 0x30616a837704ba 0x554092801304b5 0x8d40bd81810642 0x30e32486430846) (w 0xcd42b980c1107d 0x12cc404898b137a 0x2ebc49186d70956 0x1b9c39480cd14b6)) (q (w 0xcf435d82b50dd2 0x5cc43a804d01f6 0x1214218818b02ae 0x4240d18127088e) (w 0x6c068871f0206 0x19c3248643098e 0x29403280210672 0x2bfc27e8254809b))))))) (q (q (q (q (q (q (w 0x198452e896702ea 0x26f42b982c7090a 0x12cc2568469021e 0x7fc49187090956) (w 0x1ba447a8729019a 0xcf435d82b50dc2 0x1c7c02680c301f6 0x5cc0ab818b0346)) (q (w 0x2942318431090a 0x108c321858d098e 0x6c06880670c92 0x84223812700ca) (w 0x84208404d8672 0xa7434c4065809a 0xc8c19a889510a6 0x2b341388002814b))) (q (q (w 0x23443ef87070d2a 0x68c010804d117a 0x1f0401340038912 0x188418e8447024e) (w 0x194026802111c2 0x2ee419088948183 0x1c1c0018acd0676 0x29440f84b50dbe)) (q (w 0x68c026886b01a2 0x30401080650912 0x19615a87288007 0xccc43580d10149) (w 0x8402681a3014b 0x3060268021103e 0x1bac357808d0709 0x1c1c3a882b50992)))) (q (q (q (w 0x1ca41ee816b0e6e 0x11fc5f580dd0dbe 0x22f446887df10d6 0x10c42318021009a) (w 0x32c0ca8003090a 0x1a5c09c408d896a 0x198c4a6870901fa 0xcc419d88531102)) (q (w 0xce4046831d112a 0xc2428021009a 0xad45d740038182 0x2362a584b8809b) (w 0x306434818510fd 0x73c585821700e5 0x2340e6809b04ce 0x1ce2a681d90afa))) (q (q (w 0x13ac2aa84c717b5 0xc7460580270956 0x17d41bf870d0eae 0x68c2448127088e) (w 0x6ea013c6490006 0x1edc42b829d14aa 0x201c42a81a30646 0x23458840cd804e)) (q (w 0x444371820d1046 0x3c62ad8b5a81bb 0x219c2a68a0300e5 0x302c41180ff01e2) (w 0x26f43db8573053a 0x26544c482e7100e 0x1cac52886970e0e 0x1c343ab81530e16))))) (q (q (q (q (w 0xc0d1837f0e12 0x1ce0138489019a 0x208c126820904fd 0x3744328c0b16e2) (w 0x1edc4348857053a 0x190c2c685a306da 0x2b2426385630c7e 0x130c25e811f09d6)) (q (w 0x1d5c0a980730956 0x1c14383870d132a 0x68c24480cd06fe 0x201c01080670006) (w 0x1924013885b0f72 0xc5a180fa80e7 0xacc15a886c819b 0x3760018323147e))) (q (q (w 0xc06e8ab11011 0xdb406140dd80e6 0x3ec45786ba8187 0x3fe03980030646) (w 0x74404b80a101d1 0x4c426381b103c2 0x1d5c32180c50e72 0x1c341b688f30d2e)) (q (w 0x22ac06687070e12 0x203c3d781a30912 0x19c00180dd01fe 0x192403980d10042) (w 0x6f407a8b1880e7 0xdbc11480130016 0x2e161894d05fe 0x1bbc1bd80990161)))) (q (q (q (w 0x1b7c52d80b90e0e 0x744d640b18566 0x83c108809902c6 0x4141bd86ad1246) (w 0x1bbc3748a5b05de 0x41c15981790e0e 0x32c46288650dbe 0x2e600181950226)) (q (w 0x2e406ec1331665 0x219205cc4890196 0xc46288b10162 0x2e406e80cb032a) (w 0x2c624480cb096a 0x70a05cc0c111bd 0x19245ed84c7096a 0x1cc0ca8003088e))) (q (q (w 0x23ec45540c18912 0x2c443d8855035e 0x1fdc2b280c10172 0x308a058c0730006) (w 0xdfa058c0b10c92 0x2cc205cc1950006 0x1c3447c83ad085e 0x32c0ca80b90e0e)) (q (w 0x1cc24884b50912 0x3060ca80cc8173 0x2fe421889e106f5 0x302c06180c110ca) (w 0x2c405c802700ce 0x1cc0ca8003024e 0x164c2b540278042 0xe8c27b8579049e)))))) (q (q (q (q (q (w 0x19dc388871500ea 0x7402b892d0ce2 0x47c2298a3d0942 0x58c4aa8131140a) (w 0x234406584b50372 0x1c140108027117a 0x1a5c38388f90d52 0x1c343ab81530e12)) (q (w 0x12240d1800306fe 0x74052881e803b 0x8401381a3045a 0x15e1988852803b) (w 0x1f4447288e7011a 0x207a039c83b1586 0x23842188333075a 0x1c1c4ca88f900e6))) (q (q (w 0x740d1800306fe 0x214a039c0270042 0x34405080cd0642 0x7441d807310d6) (w 0x9c01080030346 0xdfc48a81648007 0x9e0a38900803b 0x212a039c1e31339)) (q (w 0x20ca03ac003136a 0xc33c8003171a 0x2863248b550c4e 0x2ce200ec33b0039) (w 0x72052c7410ee6 0x77412040b18212 0x3060d380328173 0x2c12066c2c31351)))) (q (q (q (w 0x1141f340dd8676 0x84327884281d3 0x3fe14d81cc81eb 0x2d42083c60b0065) (w 0xcd407941118936 0x2d8422b86248227 0x6fc45386c50c92 0x9a401a81fb0382)) (q (w 0xb8c4da850b03ee 0x189c0198112822b 0x142c0fb8009022a 0xb8c42c801b006a) (w 0x7c44514009936a 0xc40040098012 0x2cca01ac02111b6 0xad449441138196))) (q (q (w 0x47e2678470822b 0xb6405d85d107c9 0x67c453412b85c2 0x1a2c452849d16a2) (w 0xa8c1498966825b 0x38607088a68263 0x7d2099c7530155 0x6c27a85491236)) (q (w 0xad4064822e8273 0x2f1a0a3c2d905c2 0x4fc089414f892e 0x2d3c11e413f8862) (w 0x1bdc364875f05e6 0x5563b982b30dd6 0x8e20abc64901c1 0xd24230416383aa))))) (q (q (q (q (w 0x27bc4d785830012 0xd2435b40098752 0x156c00485dd0a02 0x189c24b80e08013) (w 0x1b9c4818bdc82cb 0xff428d4169822a 0x4020b5c58104ce 0xe5c22d4101821a)) (q (w 0x5c00680150726 0x261c133400d87de 0x560ea829b05be 0x11b200bc0630129) (w 0x40c0d4409596e2 0x51a081c46d08d2 0xd3a0b9c7ef03aa 0x199c39580ff0402))) (q (q (w 0x153414d81730dce 0x13d445284f30afa 0x1fbc375814682e7 0x5cc569876703aa) (w 0xca0b9c57d0a9a 0x5e600d81730f9a 0x239a0bdc64d0c85 0xc3ff80210f9a)) (q (w 0x19245aa4185914a 0x229401088e70317 0xca40c2418d8652 0xbf20c2c18d11b2) (w 0xb0c00981171306 0x45e39881328027 0x237c55b8197096a 0x63625a869c8267)))) (q (q (q (w 0x44a0a0c1410619 0x44e46f8ab70e5e 0x16d20cac64d0795 0xa6c518419f892e) (w 0x6de24d85fa8353 0x26aa0dcc2b50621 0x193c48e41bb8c96 0x845a888e6837b)) (q (w 0x6fe24b8b7d114a 0x70632786490065 0x1ffc001864f1149 0x7020e1c1bf11b2) (w 0x70c0c288690036 0xcbc45241c1949a 0x1ffc07b81c38006 0x6140df88d90382))) (q (q (w 0x6fe2498a7481ef 0xca0e5c2a11475 0x73600d89d10bfa 0x402085c33b0215) (w 0x102c3128bd50ada 0x75e3248bd48203 0x840f0c9cb1149 0x239c324810083d7)) (q (w 0x1e7c22e85e103d6 0x3dc5d0810d08c2 0x236400181e081ef 0x3de0e087ff01ee) (w 0xcbc40e40af815e 0x224c15a80af175e 0x21a400188a50632 0x2be0e087ff030a))))))))) (q (q (q (q (q (q (q (q (w 0x3dc057849711b1 0x13040e188d8815f 0xd9c43f40f7815e 0x44c47386c502f6) (w 0x13ac26383cb0266 0xc36f88a50ea2 0x32405784ab0912 0x20740cb818510d2)) (q (w 0x53c2fb410181ee 0x12fc25d851301ee 0x2be08088d9015e 0x192447340f78c9e) (w 0x3dc45280af0042 0x2bc0e087fe815f 0x78c2be8a9e815f 0x268c0d340f79252))) (q (q (w 0x406031811d037e 0x11c022808b14dd 0x1efc043808500fa 0x1c0ad8bd28117) (w 0x122c4ad410d8f7e 0x2f5a089c049008a 0x1f62099c74506ce 0x23cc0c4814f8ab6)) (q (w 0x3343dd86fb0e0e 0x1c008800f0c16 0xc0419c8b5b0116 0x6163df8045008e) (w 0x1de40c285610f69 0x2d6c0038011001e 0x44003800f0e8a 0x6143138374830b)))) (q (q (q (w 0x2b1405741858f7e 0x2544319858d0a86 0x6c02486bb0dc2 0xce417f85df0c0a) (w 0x3c003878b0602 0x4343dd808b0022 0x22e3df8045008e 0x6140458b790f59)) (q (w 0x22c5be81848117 0x1c00781850266 0x1ed2045c7bf0022 0x5d453c8be30ab2) (w 0x2c8c296858d0fba 0xd642e985cb05e6 0x17408f846d06ae 0x4360458109099e))) (q (q (w 0x35208fc1a1025d 0x4be3c5849d0006 0x15142a585410fb9 0x432099c049008e) (w 0x19ac37b873f0f46 0x3543b987710eda 0x124424e85310faa 0x14741e984f30902)) (q (w 0x17a40218011074e 0x82c3f085950266 0x1240238541015e 0x22c04383e309ae) (w 0x1c9418b8a6e821b 0x1c00780ff0a76 0x21c042807d0022 0x2ddc3b986c90dee))))) (q (q (q (q (w 0x1f64099c08b0416 0x150405787e1021a 0xf8c26b8049008e 0xc645374047810e) (w 0x1f84099814e821b 0x4cc2aa87dc8267 0xca43dd4047808e 0x6543ea813396d2)) (q (w 0x25fa0a7c0470116 0x21403e814f033e 0x2f520a7c047010e 0x128c2d3851d0bae) (w 0x1f6411f855b074e 0xf8c1f08087029e 0x16d20a7c0470c9a 0x11c0a787ad093a))) (q (q (w 0x1d1408381d6808f 0x1de43ea85ef0042 0x22c008800f000e 0x3a406f81ac820f) (w 0x28ac32340df8276 0x121c2ec80bb0346 0x11841dd85a70212 0x101c2aa87d508b6)) (q (w 0x125c1e783d312b6 0x114001897f074a 0x21403e80490086 0xf8c1f0808b010e) (w 0x44003800f0e8a 0xf8408340e98042 0x2e1c19a874a820f 0xafc39282a10566)))) (q (q (q (w 0x3c00880070116 0x53c06f87ba829f 0x1f64083895b0f16 0x15542ad80af0b4e) (w 0x12402180450f22 0xf8c043808500fa 0xa8407487ad093a 0x4400780070ef2)) (q (w 0x1e42023c04701bf 0x10c00385610922 0x11c3da807d0092 0x1f8458a810c81d3) (w 0x1e4424e80d51626 0x10c07487d50ac2 0x21c042807d0092 0x1c02387b50116))) (q (q (w 0x125c09740d58022 0x44003800f0f22 0x3a603e80490086 0x3c01080a10e89) (w 0x1eb2083c011000e 0x3543bc81071326 0x1c00780470f6a 0x12741e740478022)) (q (w 0x102420680490086 0x1f6206ac7ad008e 0x1f543da80df0266 0x12442b0855b0f16) (w 0x3541e783d1092e 0x10c0088007001e 0x1024206808b0092 0x14941424047808e)))))) (q (q (q (q (q (w 0x37e29285a681ab 0x2ba086c5250451 0x1564057412f8aaa 0x53e10f80ae8267) (w 0x2ba0bac507015d 0x26dc05741858772 0x67e10e80ae832b 0x2ba0d0c683015d)) (q (w 0x2dfc05741c19636 0x75e3e880ae8387 0x2fd2030c061015d 0x6ac05741e18a4a) (w 0x48629281208357 0x1f2a0f5c245015d 0x8dc05741ef8a4a 0x7de32980ae83e7))) (q (q (w 0x2ba005c5250015 0x1a2c0574017802e 0x4e2928012815f 0x124021842d079d) (w 0xc920fcc04700fa 0x1de409782bf027e 0x440458b690006 0x1d1c2fa800f000e)) (q (w 0x21c042897f0e86 0x44003800f00fa 0x12440fc41fb94a6 0x128c00380470762) (w 0x4400781fb0ede 0x156c1d841fb800e 0x1c24e897503f2 0x1c0fd8019008e)))) (q (q (q (w 0x27a0fcc011001e 0x1274074842d0ab6 0x1c00780030032 0x11c02480430022) (w 0x1f4043808512fe 0x11c3278778808f 0x7e40088007001e 0x3c3248744808f)) (q (w 0x11c5aa80070022 0x121c4858746810b 0xbe00c802f0212 0x11c089876f0092) (w 0x3c3a1820b010a 0x21e04580070022 0x1d1c05981dd02a9 0x21c0db85450ab6))) (q (q (w 0x125c089876f0bde 0x22c1058085008e 0x1c008800f0e86 0x1dd44bb802e810f) (w 0x1240218045010e 0x21402381130ede 0x3c3a1808b0416 0x1de432780070022)) (q (w 0x3c00380850042 0x4bc3c8402f8022 0x1c0238497005e 0xbe03e80490086) (w 0x1de44c681070031 0x8b40088007001e 0xbc2b089b1005e 0x3e091847a800f))))) (q (q (q (q (w 0xcb42fa855b0b15 0x19244de83df07d6 0x125c0064011800e 0x443bc80030f16) (w 0x1c1ef83e907d6 0x3e246800e801b 0x89c3b782a11829 0xb140ad800d001e)) (q (w 0x49c1f58395019a 0x2d8430580030f16 0x1d140508399072e 0x2d32007c0070042) (w 0x3c00684c101e6 0xe5c1c980210e8a 0x1c001878b024e 0x3e003808e801b))) (q (q (w 0x6aa008c0070105 0x1c0d34019800e 0x10e00380c0805f 0x1982003c0070201) (w 0x1c841378c1b00a6 0x1b9c1da89190cce 0x1b1c08481050dc2 0x3440be875f121e)) (q (w 0x82c27a82b30036 0x9c404c8672808b 0x2a240b78a1b1836 0x82c159801b05e6) (w 0x12654b81d6808f 0x7da022c54d0089 0x2ecc008407d893a 0xa6c0b140838712)))) (q (q (q (w 0x5d416685e2810b 0x22e2458194810f 0x17d2047c48f0145 0x27e3278099825e) (w 0x17e2051c22d0141 0x2c4a059c497025e 0x35452c40c18ab6 0x4cc0318018819b)) (q (w 0x3a64c888288033 0x59400488a302f2 0x229c07083211086 0x229c302804881e7) (w 0xc0c04b8a948093 0x133c5918a5b055a 0x1d5c0cb8605090e 0x1b844a8843b0dd2))) (q (q (w 0x6c06482b505b6 0x228421e8048812f 0x228c16d86e1012e 0x225c3e288a70012) (w 0x125c3f780c9056a 0x5cc0744049901a 0x2445183351086 0x3cc07d8049092e)) (q (w 0x12600d803301c2 0xc8c429816901f5 0xa845f9881f066a 0x25ec02c88e503ba) (w 0x200401084970be6 0x8400d8033006a 0xc407c40598092 0x10dc19a881f0192))))))) (q (q (q (q (q (q (w 0x1c1c479899517ba 0xc624b81a3070a 0x239401882a101f1 0x125c02c8801018e) (w 0x8400d8033006a 0x3f404540318092 0x2204058801d11c2 0x68c0f9808701f6)) (q (w 0x125c095401d8042 0x23cc4ca81e30afa 0x10da02cc6630e0e 0x31c4728059066a) (w 0x8401a84c11002 0x166024801b0066 0x18441d81dd1481 0x207c06480271102))) (q (q (w 0x2394063803480c3 0x68c470848700c2 0x255a030c0211002 0x7042d740878c42) (w 0x21c006848d030a 0x10f424686c5003a 0xd4400805900c2 0x84018801b0066)) (q (w 0xcc01a81c30092 0x3601880490036 0x7620b841b0a5d 0x20ba018c0031181) (w 0x192400640339256 0xcc42340498c9e 0xce02483351496 0x222408a8335108d)))) (q (q (q (w 0x57416d40598646 0x16602c881300c3 0x232403080331025 0x10542748ad900b2) (w 0x12433640338832 0x231425188c880b3 0x16400e80a509ea 0x6c37086eb1232)) (q (w 0x1064024841b082e 0x204c0ce889a80b3 0xad407d83230632 0xce56c80590066) (w 0x7427a897b1191 0x6c24b85f30a8a 0xcc3a789190092 0x945a888d08067))) (q (q (w 0x6c2488b731136 0x23443e687f480b3 0x2222012c0250006 0x2de43fa83190d76) (w 0x1d0437580251136 0x6c20c8059021e 0x158424e81cc804b 0x1864d8889a80b3)) (q (w 0x9601980251181 0x1bac1908a091111 0x742be8773108e 0x232427a813903ba) (w 0x128c41785450067 0x121c46286e3041a 0x106c20b801b0092 0xca024c7f5004a))))) (q (q (q (q (w 0x20bc0e685450ab6 0x105c00d804900b2 0x9601284810836 0x365ad89b10019) (w 0xa845714033825e 0x10e04080428093 0xc202ec5ef00b9 0x26344e887f5092e)) (q (w 0x226c010812f11a2 0x26d44174031813e 0x392040c0310a96 0xc7446888890c0a) (w 0xc4012885f16b6 0x20446084830a8a 0x120c31c4025918a 0x182040c419082e))) (q (q (w 0x1865ad88d10042 0x2df446040878ab6 0x743b8873f0102 0x9404388c909ea) (w 0x20646280310bd6 0x20bc04080491135 0x13d400e89190ef6 0x23142f580871192)) (q (w 0x18200ec031004a 0xf2c00ec01d0ac2 0x9601088d10c92 0x740128b731135) (w 0x1f9c0018842803b 0xc63278156804b 0x1c9a024c01d0cb9 0x7433d4061803a)))) (q (q (q (w 0x1ee00e807a8103 0x1982043c01d0cf9 0x7438a408b803a 0x29600e8a0c812f) (w 0x259a058c01d060d 0x740a240c7803a 0x39600e8aee81c3 0x2802079c01d0a09)) (q (w 0x7415340f9803a 0x41600e819a8203 0x23da073c01d01cd 0x740984107803a) (w 0x44e00e8ada821f 0x11a022c01d0089 0x1c5c030401d803a 0x53418640478742))) (q (q (w 0x39c049833f0162 0x2e8c0b58023049a 0x240c05c826304ce 0x1b9c37c86670dae) (w 0x7140c482b50dc2 0xb34086402383ba 0x52c18640618602 0x29404083390c12)) (q (w 0x163416087130846 0x94c1268abb0742 0x5ac28d809b04a2 0x26244ca872b04c6) (w 0x1c2c02980510df2 0x2b3400287050e0e 0x76414e857d0346 0x22343e788ad0a9a)))))) (q (q (q (q (q (w 0x235c198884b063a 0x8446d80a31066 0x164228a4d0ff2 0x12028c2c30491) (w 0x24543d8400594a6 0xb82049c33b01ba 0x1082015c02d0056 0xb60df811d0086)) (q (w 0x229a052c9b511b5 0xc05240dd8652 0x3744c98801014b 0x4360ef87c281bb) (w 0x156c0978c0d11c9 0x21ac42982b50bea 0xc64194832d112a 0xc7419488828247))) (q (q (w 0x174c174846c8257 0x19e01080668263 0x20e04180630485 0x18c1258bad0021) (w 0x1274041821b005e 0x354202401193ba 0x15844da8985093a 0x4400c8063000e)) (q (w 0x4615a8664800f 0x238200cc99b10d5 0xbe00388a10042 0x3340a780a9131d) (w 0x7ac0f682ae80c7 0x1c0a7819f002e 0x1dbc06683710bbe 0x18c1b882cf059a)))) (q (q (q (w 0x1e0c52c4007805e 0xf1c5ad4007800e 0x1f04017800716a2 0xc242e6830e800f) (w 0x27644cb809a802f 0x76411d402f8afa 0xa8402b8549011a 0x1274057813b0096)) (q (w 0x1084031c2011076 0xb0c0bf807f0236 0x144010898511ca 0x10c2f580ae80a3) (w 0x10c19981ac8087 0x3ac04788e106ee 0x2d4c230407f8586 0x126c03f813d0792))) (q (q (w 0x25203fc98d01d6 0x16fc2418a03084e 0x163c2cb81ff0efe 0x15f4017875d0ec2) (w 0x7240f48853011a 0xa842a488bd0fbe 0x20e47084310242 0xa640378b710c75)) (q (w 0x165c36c875704ce 0xbc3b387650b1e 0x1f7c04681d90afa 0x15c1508549117a) (w 0x20c17280e3103e 0x261447280af0586 0x29a017c0fd11c2 0xe409e83d70666))))) (q (q (q (q (w 0x1d1406d805b1332 0x12741618377005e 0x18c021800e805f 0xbc4a682ff050e) (w 0x261447282c311c2 0x14441d807f11b6 0x2a1a009c0af0026 0x4c0698a23050e)) (q (w 0x4e02882c306ee 0x26ac32286150775 0x60c02f402f86ce 0x28e4511802d050e) (w 0x10f42e0847903fa 0xb608e848f1762 0x212c064891d0fcd 0xe653180ed05c2))) (q (q (w 0xe40d889051081 0x15cc0fa87670dd6 0x187c04c884f0c3e 0x1d44f588428073) (w 0xe601c88210fce 0x1f9a021c0f5086d 0xa2417d4051949a 0x19142ed861301be)) (q (w 0x14202bc36702f6 0x10c52940518086 0x17e1e5884c80b7 0x3240cb8487004d) (w 0x9e021805f00a2 0x9e013832f1009 0x212a02fc0431719 0x125c491884d162e)))) (q (q (q (w 0x189437484ab0796 0x49c362803905c2 0x16c29080430bee 0x18e02880c900be) (w 0xf2c3ab80ab1099 0xb8431286e90956 0x65c02181270072 0x17c29080510192)) (q (w 0xe6402806300b6 0x4bc42689f11095 0xe42ed83cb092e 0x20fc2fb85f5109e) (w 0x18c02d8043004e 0x20f2013c32f100a 0x2d52013c0270652 0x49c012884b0086))) (q (q (w 0xfea012c051004e 0x2d9415b82b90056 0x402013c2d9174e 0x16e42db8271013a) (w 0x7c014823c8057 0xa60d28076803f 0x6e4185816d0cad 0xad41ec82530c0e)) (q (w 0x10e02c88288073 0x3a201bc497006d 0x9f4027405180d6 0x16e256844c809f) (w 0x17e0c881a5010d 0x2392031c4cb1739 0x193c09140198032 0x13d41ce810480df)))))))) (q (q (q (q (q (q (w 0x1de196802480eb 0x1fe2fb837712f1 0x392041c71d0091 0x1b245f1810d057a) (w 0x2fbc09887410cd6 0x121c084820b05e6 0x92043c549099e 0x2562be808f8642)) (q (w 0x21640108b5110d5 0x218c24b807f80fe 0x15a04dc8590006 0x21544d5802f166e) (w 0x276060809a805f 0xbc04d82bf00ed 0x26c326809d10ce 0x184193402f9046))) (q (q (w 0x1861b380890302 0x268417d80b50249 0xeec1f680df13a6 0xd9c02b863d00c2) (w 0xcbc40340578c9a 0xbc02b8855027e 0x2194431809b024e 0x125c04d864d171a)) (q (w 0x2c4c04d402f8922 0xbe03f802f1622 0x1fa4030c49d00fd 0x2f3c545402f805e) (w 0x17d458884f513e2 0x219421884cf08fe 0x1fc24b88630922 0xbc435802112f2)))) (q (q (q (w 0x71c1cf80ee8113 0x22c06380f900b6 0x2f941ac80e50b22 0x1745038b23023e) (w 0x1bdc47c874f0f46 0x1cec0ff893d0cd6 0x2154084878d0e82 0x120442d87b90112)) (q (w 0x133c23f80610fd2 0x2194218802f10d6 0x1fc24b88630922 0x16c3028abe80b7) (w 0xbc435802110b2 0x844bc85f480b7 0x219c2ad802f10d6 0x4b43f7402f80b6))) (q (q (w 0x13d435f8a8a80b7 0x1fec00188d480bb 0x1ff2030c49d092e 0x2614472407f8006) (w 0x228a04dc54d0113 0x16da04ec8e50042 0x95a053c5bf04e6 0x23d40dc82e10366)) (q (w 0x57c35386ab0df2 0x1b4425781490c12 0x5a03dc07b018e 0x244c37c816104ea) (w 0x15f43464017869a 0x2ae14d8b808153 0x2d601089eb0fdd 0x2d605a8c0b1001))))) (q (q (q (q (w 0x1fa4060c3310049 0x1bac4ca8189011a 0x1f8a063c7870efa 0xcc419a87e9009a) (w 0xccc07e800a819b 0x7fc5b887e908da 0x163c4828a03084e 0x15f4054875d0b2e)) (q (w 0x334012808d0156 0x19c06187ed018e 0x152c3d587f1006a 0x10c40f780b50fca) (w 0x42005c7fb0ff2 0x1fa401287e308ea 0xca4196832f0fda 0x125c00587ef0632))) (q (q (w 0x2e2fb84810922 0x76a02bc0570375 0x1fba005c5f50016 0x192432788010042) (w 0x19c005809880cf 0x7600f801c8017 0x23f2002c00510c5 0x1bac37b86c9003a)) (q (w 0x82c0c781dd0ee6 0x21bc0038828803b 0x7e14580de800f 0x92033c5870049) (w 0x97400c4025866a 0x2360f8809c8033 0x1cd203fc07f1145 0x235a05ac39f019e)))) (q (q (q (w 0x4c44040c380fe 0xc3f540138042 0x2c5a063c86f10f2 0x16843fe40cd822e) (w 0x77402240cf91ba 0x106068890f0082 0x2c7200ec5490039 0x203c40c8087099e)) (q (w 0x9a022c5e50f5e 0x264c3f14087932a 0x2034010881f0146 0x23cc04340a393d6) (w 0xc5678707010f 0x3da069c1dd0a9a 0x203206ac8f3132a 0x193c324881f0042))) (q (q (w 0x202206fc09901b7 0xca4017804100ae 0x1f8c40b8003101a 0x127424b83cb1036) (w 0x36c05188030ab6 0x182c5a88b5b01be 0x845be880c8083 0x294a02bc041103e)) (q (w 0x181402e40e381b6 0x27c418c82b101f6 0x133c21880451012 0xf2c52688190fc6) (w 0x15c40b80e31036 0x207c01085e5101a 0x200c06d80df0082 0x132457340418146)))))) (q (q (q (w 0x544304830a808b 0x85403c801704ea 0xad400d833b05de 0x3ea00bc6f91226) (w 0x61c12c40578312 0x1b2c04080bd095e 0x159c3898abb008e 0xa641d0827b036a)) (q (w 0x146c07f80ab04c6 0x15342be8b0102d6 0x2624354800303b2 0x1c245288707132a) (w 0xa6c51d870b0e56 0x30445e87df011a 0x37441d8127006a 0x102023c06f114e))) (w 0x11e02380798666 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8523358232),(1,5704785945),(2,140751716122676),(3,7084238822330750910504),(4,1031443076219404352),(5,12282167320),(6,1900597),(7,11678236816),(8,3800484175185682210836),(9,9371761233346251202614),(10,32642952709671524061315084),(11,4605504102417428520508054534401980302943813650),(12,107603769918611120544604205),(13,974901),(14,272377942209128767187700613126),(15,131407344558183),(16,1040449),(17,147019264522477417823751486172859942117404),(18,1286188),(19,881506399096678759251625410566),(20,1585317652275404817),(21,61146719138589014755740871110577864710),(22,9371914380474607411318),(23,1474612),(24,141301471772725),(25,835637),(26,139652205051969),(27,1053963273715228882),(28,427412432615927460145371988204940930629636),(31,13208400238713586335751),(32,1277980),(33,864775245390061608),(34,12986917703841965842464),(35,139650124464153),(36,1783450743219552262),(38,391859900785270813),(39,108203214755541699262930991),(40,65289078380928064205357101),(42,1188963496839159812),(43,1387210946589925417),(44,11342651445),(45,12885426200),(46,314473646569880363702925541426),(47,1765446791144415238),(48,119311373615169),(49,1720444884563640411),(50,27808540860944496162414612),(51,15906676780),(52,4685936921012739637293),(53,572013784303247401),(55,17047232638),(56,13208400242012188368963),(57,1387164214258737197),(58,487301631484067362342694024927938430943236),(59,1581100),(60,1482780),(61,9683295865479124995457071259450827542080608403462),(62,17181122662),(63,1026926278358106197),(64,1751925545827958790),(65,1472702368930988038),(66,10920940895137379459110),(67,126034354072502168459706374),(68,139648245416036),(69,1841997538375368710),(71,1531948),(73,3800322045599231090729),(74,12550250597),(75,1769972933713297474),(76,2097254),(77,1143998426448207913),(78,139653279121508),(79,1581158),(80,140192094945305),(82,1144007222540902425),(83,1657384043480219695),(84,13577272068142182801449),(85,13577299091390623752233),(86,10330573020586223763473),(87,1253478),(88,3345258796717459895782673628447339088464445444),(89,1744998),(90,7221379649562506678158899602989061),(91,1603340847951945795),(92,89464348029142593159110664),(95,11363649242107258019859),(96,1482796),(97,1026937276159164516),(98,169330495365139),(99,954868686333870134),(102,38386789365533937827520532),(103,68916667609099535292751925),(105,3726535066004918312966),(106,1878058225996570669),(108,1387155418031431685),(110,139650124816510),(112,1204362756497131427831292435307499367887478790),(115,2804112281281264459785),(118,1387155418031357981),(120,2089189),(121,28682973269609710580374689862505882422717125361670),(124,1837526928325255234),(125,1523770),(127,1333121018059104294),(129,3813588059175486950821527250347799596257820676),(131,262470491963644302907209203716),(133,3136239258945687298077),(135,262470491963644311155090112518),(136,17114505369),(137,1783485382601162818),(138,1387164214527172653),(140,139648513851450),(145,140754535587966),(149,12147228730),(150,12886155328),(151,1908838),(154,125908376854681),(155,139648245415976),(160,94905178124557991190716445),(163,11364059075721468084249),(169,1585315453050920992),(176,1396149973036736550),(179,129757741809877),(180,463926290916220973),(181,881503981245039526144649830436),(187,15772459221),(197,2089173),(198,12986904191393346068505),(201,4685936921014551617581),(204,4426847663431827182574088472016304797424599044),(208,17181630566),(212,10920940890739064381445),(215,1531271707766464541),(222,14295769241),(225,17181614182),(226,4538385488073688784932),(229,175926222856221),(231,13134568226422339739683),(235,1761382),(240,125355600715879),(243,118779396986073865080848388),(248,1876181),(250,13134568225872584024105),(255,3383639),(280,13134568224772870971428),(330,175926222970927),(332,90673421170501635002310673),(355,21475368977),(373,32039854998548797636984838),(418,175926222970911),(431,106115422937254),(433,1286202),(444,1144042963045359742),(474,21878194247),(482,1387155418165714973),(485,2097367),(493,125908847075476),(567,1482810),(593,17181745367),(594,128150638308093626264731674),(655,12147228700),(659,257522056795314166893839196185),(681,572015433168289863),(810,14499438098204019703812),(812,14647012050793696116740),(815,15089733908562725355524),(819,3481897),(820,1612358492500041798),(828,141301472280660),(845,3514649),(854,3514653),(866,2056318),(867,257507548283359593711190442004),(868,3547433),(870,3219755),(875,3481901),(885,3547445),(892,3383611),(893,175926223028265),(896,1531273906991308820),(917,3481969),(924,1387155418031357977),(939,3514721),(944,3449189),(945,1720444884563222575),(948,292187098568775839153142677552),(964,15237560108916392214578),(984,1441187619047579689),(998,2089113),(1034,1053967671761666148),(1046,2398315445104255639572),(1090,28413151358216850119065620),(1093,2398315445104255696916),(1115,32644797613773472068378665),(1119,1603340298196131876),(1140,175926223028269),(1143,103374594954741094686318623),(1145,3416373),(1146,3449141),(1148,3416405),(1151,3547457),(1153,3481957),(1156,25942680000359466078481550488527759928556655788036),(1160,31434469602905265302405128),(1161,3383607),(1164,3383655),(1169,3514709),(1173,1387137825644060713),(1192,3383679),(1198,12618104422856315822087),(1207,3137889),(1213,17181745368),(1218,1876121),(1220,3416365),(1224,1769641),(1226,3416421),(1231,990908478737547305),(1240,1900737),(1242,1745065),(1249,2398315446753187594260),(1253,1769665),(1260,1603340847884836900),(1269,1581225),(1270,13577375654783514107984),(1275,3984960646211776692265),(1298,1387141124380270633),(1316,17181630617),(1318,2097305),(1320,3449129),(1328,10920927384338698674184),(1333,1387141124380196884),(1339,1387138925357015081),(1341,1026913077574344741),(1348,11437445230550093045801),(1349,1720444884832018526),(1366,118779396986073866154590212),(1378,1720444883556614203),(1381,17248010304),(1408,89464348029139843910148101),(1419,12544200349122673451028),(1425,1720444884832075863),(1430,38387195243426663872405526),(1444,959382182505422996),(1449,1810648),(1453,2089192),(1458,107605761626497342771732516),(1464,262472003526792244405626601478),(1470,1745089),(1475,3136239255646816829469),(1476,17181745305),(1477,141301471936576),(1478,2097321),(1495,391859900382593053),(1512,982944340424173133789904551940),(1518,1603338098971156525),(1551,1387137825308483604)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478316 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x23602389851001 0x23942be88b7015d 0xca40968013011a 0x20ec06080471002) (w 0x674445401381ba 0x2360bb8378808f 0x9a033c06702cd 0x270c479899501ae)) (q (w 0x7740e5819d0e0e 0x4c43587df0a9a 0x22604480278542 0x324023808d00cd) (w 0x21ac0448801006a 0x9e01388e50026 0x9c4538acb0245 0x10419788a6804f))) (q (q (w 0x79c02f4035804e 0x31406c823904f2 0x1b2437d83851256 0xa5c0ea88ff0dd6) (w 0x19c3b3801880cf 0x23942a6800d025e 0xd445e87df130a 0x46200cc01310d6)) (q (w 0x21ac45e857d0046 0x10401a82970026 0x4d44724023804e 0x10400c88db0046) (w 0x10200cc09b004e 0x640138023804a 0x20043ef80d28033 0x4c43580350032)))) (q (q (q (w 0xc1ed88da80cf 0x22405d882c8113 0x200400188db0982 0x19c472801310d6) (w 0x10401a80190046 0x6609b8013804e 0x200441d80a5114d 0x4e03780130032)) (q (w 0x16a00cc3450091 0x49c013c02f0652 0x6f402140358042 0xd60098021006a) (w 0x2e2c41980590009 0xd60098021006a 0x4c0108b8b1499 0x2cb401e801c8087))) (q (q (w 0x7627a82b30b2a 0x2d2201ec1bd0085 0x145c1cd8a6b0176 0x1e8421786eb132a) (w 0xad4591805d0f52 0x133c27a801b0c0a 0x174047888280bb 0x21bc01688a100d6)) (q (w 0x7840ee801b007a 0x10c00e850b045a 0x4c0108127006a 0x10c05980130b2a) (w 0x84004809c803b 0x126c00e81bd0026 0x8409380270086 0x261404e401d8026))))) (q (q (q (q (w 0x1c6a016c49d1396 0x1d41da8789155a 0x13d42f289190cd2 0x1dec01540358a8e) (w 0x14440f281d3006a 0x13d45ee89d9016e 0x20a015c5950a8e 0x13c4f683b50856)) (q (w 0x1d8448c877f0cd2 0x151c27a85e50eba 0xd40fa802a806b 0x18c426986331646) (w 0x1a015c5950bca 0xbac3b4400780ee 0x145c1c58553021e 0x16542a384f50bca))) (q (q (w 0x154c334403589a6 0x77401a875d1232 0x3ec1a88763000e 0x15d42bd80950afa) (w 0x18c59180210056 0x16542f286330c62 0x1c52487d2800f 0x111c01885951646)) (q (w 0x1dc45040078042 0xae22380311492 0x2f7401581af0045 0x1c3d088f9132a) (w 0x8409380270042 0x49c18c805a800f 0x74003860501f6 0x1f401680130042)))) (q (q (q (w 0x1c327812c800f 0x1f92003c0130042 0xc00ec0130f9a 0x9e19488290042) (w 0x84015c18b0025 0x20cc1948829005b 0x1f340094027804e 0x1b5c05840358042)) (q (w 0x38400a84010dce 0xa6c15a8065144a 0xf60648c1e802b 0x127401086790bed) (w 0x1fe406980a08087 0x235c01080130f9e 0x4c32480050086 0x8400980f10042))) (q (q (w 0x10e1918040800b 0xacc027c29d170e 0x22d42ae8b5a80bb 0x23cc53b80731056) (w 0xcec02e80fa80cb 0x4c032870711d2 0x2f4416c405d8042 0x12032c0d9018a)) (q (w 0x3ec01782b3009e 0x19e474833b009f 0x29ea037c33b06c5 0x4c3248b8900b2) (w 0x3ca02cc02f0042 0xa44778153008a 0x25ec251848100c2 0x17c02c807f0c92)))))) (q (q (q (q (q (w 0xe400b80f90422 0x1ae40378161009e 0x74435086550cbe 0x31416c80650082) (w 0xf1406c8a7700e6 0x1be40ff88f30eae 0x19c38287070e1a 0xacc010801306ee)) (q (w 0x5e002802f00ba 0x12014c6490025 0x50201cc003005a 0x19245c44045867e) (w 0x601c80010026 0x9407d810b0081 0xa5400c4025811e 0x23cc3828065058e))) (q (q (w 0x9400b86ef1226 0x1fc400587eb0566 0xb400280010f56 0x227a000c03905aa) (w 0x4440034017800a 0x66244818c800f 0x2a2012c54d0155 0xe40a3404f8a9a)) (q (w 0x1764ae810280b3 0x4a02fc6170025 0xdb400940618c9a 0x19e1b0801280cb) (w 0x4a037c36f0025 0x190c00940738c82 0x4e31f801280eb 0x1312020c32f0081)))) (q (q (q (w 0x7c03a407d82b2 0x2d4c4cf401f8026 0x12444c88829063a 0x2c8a03ac12d088e) (w 0x65c30284eb12de 0x133c03c812b096a 0x12242ca80751142 0x1224442407580b6)) (q (w 0x32c0cb84b50862 0x1f4312407f80b6 0x7c1f183ed0ada 0x1e403f84c70026) (w 0x1d422386c51596 0x2b2c1e5401f9142 0x2b2a00fc075003e 0x228425a8197019a))) (q (q (w 0x16c065801f03ae 0x7e00f80990a3e 0x3600f800d10b1 0x1bac02c405b8ac2) (w 0x136c05340598ece 0x1740568b1716e2 0x7fc34d89230e56 0xb7437086e90dce)) (q (w 0xe7c1ce84891142 0x73c0d085d10b9e 0x7d4118851b117e 0x225c3e2803100b2) (w 0x7742a6801b088e 0x216402d882901a2 0x134011405d803e 0xc40d088a1009b))))) (q (q (q (q (w 0x1d6223801f10b2 0x6642d580190045 0x44c2868075009a 0x12243808527016a) (w 0x15f42a688970f8a 0x1ba43ab892300b2 0x25444182b505ba 0x21640ee80d100ba)) (q (w 0x6602d8829003e 0xc400c8a4d0fdd 0x66223801f10b2 0x64451855b0019) (w 0x344da8016801b 0x1bac04780568033 0x1df401281f50ece 0x13b40b8807a803f))) (q (q (w 0x65c25588830252 0x2b2c3628625011e 0x1d4434a88970f8a 0x127c08740318192) (w 0x1b843c48a8b06aa 0x15c15a8605158a 0x13d444b87c51106 0x8cc018808f0036)) (q (w 0x943d085b30546 0x15d42b982090efa 0x151c298801f0af6 0x1c3f784f50036) (w 0xc600680170ed6 0x50c26684af0949 0x41c2e685d30092 0x1bac05f82dd0cb2)))) (q (q (q (w 0xe6c28b87671206 0x12c0298497079e 0x16f45308b01084a 0x15ec3f780c90062) (w 0x82400f80070aea 0x14bc29883b3040a 0x3400b88970f8a 0x77400d84f50a8e)) (q (w 0x6e3be86c30ed6 0x65c25582051211 0x16b431282391602 0x27dc35685730af6) (w 0xad400886e90122 0x220c02b800f0192 0x1c032806f0fde 0xce40c18a8910de))) (q (q (w 0x2b2c362801300e6 0x1f1400d858d0b2a 0x151c0068017112e 0x1e36186ef03ba) (w 0x220a007c57d0045 0x1bac0118043022a 0x3e00781f50ece 0x265402b80950461)) (q (w 0x13d4007800711e6 0x64414400783ba 0x125c00b4007800e 0x3e56585f7001a) (w 0x302009c4970011 0x3400b849700a2 0x5c05988a3001e 0x3400b8013001a))))))) (q (q (q (q (q (w 0x3c0198858801f 0x2400388a28027 0x3c42c800d002e 0x3400b84970026) (w 0x160018004800f 0x2647a876116c9 0xddc01a802d0185 0x3419488a2801b)) (q (w 0x2ebc1e588dc801f 0x189425d88d70027 0x219c18c8891056a 0x663078041001e) (w 0xc6444882b50025 0x4e00788670082 0x12fc31285d9006d 0x6440a801311ae))) (q (q (w 0xf8c5be807c8027 0x1834312804107da 0x82c04240138026 0x1b1c10581a08033) (w 0x20dc3fe80cf01a2 0x6e00788670566 0x1b9c33380190385 0x660078867007a)) (q (w 0x70c0d080cf11ad 0x7e007886703c2 0x6c46b80190081 0x3c4338a7b003e) (w 0x1dc14d8a4d0ffa 0x10c400a4019906e 0xf2c1af88dd1122 0x1c040d480850402)))) (q (q (q (w 0x1a6c4918667015a 0x34439c86e90dce 0x3c43388b50fae 0x17d42a285f70902) (w 0x5424b88d6802b 0x15cc00c887d0bee 0x1ff403b8a7b0026 0x20dc0078867149a)) (q (w 0x4e0338072801f 0x3e3278b8d001d 0x36007800d1145 0x3b2007c0611499) (w 0x1c240e5401583ba 0xbc011801511ea 0x560608007001a 0x2444383803b010d))) (q (q (w 0x6742a682a10396 0xb4003401983ba 0x1b0a00ac015002e 0x9f407380b901aa) (w 0x941338191084e 0x1b543d88385009e 0x15f400487090efe 0x540ec82970a9a)) (q (w 0x26017800d000e 0xbc00c80d7008d 0x1c00a8009001a 0x1824022400980f2) (w 0x25c04082590582 0x19c433786cd0caa 0x1b41c581b500aa 0x3fc2dc82770ace))))) (q (q (q (q (w 0x98c133851b02d6 0x2654528872b0532 0x1c2c01d86f91312 0x244438287070e12) (w 0x6740ec8297070a 0x1c004857d0a9a 0x5a004c015001a 0x2400380030056)) (q (w 0x20a401c801d0007 0xa45c640038006 0x2600780038006 0x3e064801101f5) (w 0x4600180611719 0x1f940208319001d 0x3400880030012 0x16340124009805e))) (q (q (w 0x5a407d805f0026 0x1845ee87610efe 0xc006802f0012 0x262004c0030652) (w 0x26001800900c2 0xe00480770005 0x22c30084d31515 0x2638d8721012e)) (q (w 0x241da81c51645 0xfc334807100c6 0x109c147891912a2 0x64c034875d0856) (w 0x16542be81e317ba 0x1794006854709ea 0x27ac01340098006 0x840038009005e)))) (q (q (q (w 0x84003809f0006 0x1ac04f40098006 0x840038009001a 0x8400340098006) (w 0xc0048077001b 0xa004c55b0007 0x7c4001400f930a 0xbc00080028023)) (q (w 0x3401485f48003 0x26c2001c12f013e 0x3600680098012 0x4003c009000d) (w 0x11ba009c0c10003 0x2e3406387e50126 0x4c00080290016 0x1c0088005001a))) (w 0x780090006 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h28 h30 h48 h56 h58 h64 h92 h94 h100 h122 h123 h124 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478316 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3959,(R u1 Z5 1),(R u1 Z5 1)⟩,Z917,(R u37 Z1914 37),(R u57 Z3116 57)⟩,⟨⟨(R u71 Z321 71),Z4049,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1163 71),Z2223,Z3386⟩,⟨Z496,(R (R Z1392 u92 92) u123 123),(R u121 Z2519 121),Z3610⟩,⟨(R u71 Z749 71),(R (R Z1630 u30 30) u64 64),Z2772,Z3829⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3980,(R u1 Z38 1),(R u1 Z38 1)⟩,Z954,(R u101 (R u71 Z1999 71) 101),(R u126 (R u94 Z3200 94) 126)⟩,⟨⟨(R u71 Z361 71),Z4071,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u56 Z1200 56),(R u37 Z2291 37),Z3445⟩,⟨Z538,(R u126 (R u94 Z1535 94) 126),(R Z2591 u122 122),Z3651⟩,⟨(R u48 Z776 48),(R Z1734 u36 36),Z2832,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4001,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z996 u28 28),(R u121 Z2100 121),(R Z3259 u123 123)⟩,⟨⟨Z444,Z4114,Z444,Z444⟩,(R u57 Z1254 57),(R u126 Z2374 126),Z3508⟩,⟨Z602,Z1557,(R Z2645 u123 123),Z3724⟩,⟨(R u65 Z847 65),(R u100 Z1848 100),(R u57 Z2919 57),Z3907⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4024,(R u100 Z186 100),(R u100 Z186 100)⟩,(R Z1097 u30 30),(R Z2169 u122 122),Z3328⟩,⟨⟨Z477,Z4146,Z477,Z477⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u48 Z2442 48),Z3563⟩,⟨(R Z676 u30 30),Z1583,(R u124 (R u100 Z2693 100) 124),Z3778⟩,⟨Z881,(R u101 Z1891 101),(R u121 Z2944 121),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3963,(R u65 Z21 65),(R u65 Z21 65)⟩,Z924,(R u101 Z1934 101),(R u57 Z3124 57)⟩,⟨⟨(R u71 Z330 71),Z4054,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1174 71),(R u48 Z2236 48),Z3401⟩,⟨Z503,(R Z1468 u30 30),(R u121 Z2532 121),Z3616⟩,⟨Z761,Z1641,(R u126 Z2799 126),Z3833⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3984,(R u1 Z43 1),(R u1 Z43 1)⟩,Z966,(R u48 Z2026 48),Z3225⟩,⟨⟨(R u71 Z370 71),Z4082,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1213,(R u101 Z2317 101),Z3452⟩,⟨(R Z567 u28 28),(R u126 (R u94 Z1539 94) 126),Z2610,Z3670⟩,⟨Z795,(R u100 Z1752 100),(R Z2856 u120 120),Z3886⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4007,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1021 u92 92),Z2126,(R u126 (R u124 Z3291 124) 126)⟩,⟨⟨Z452,Z4120,Z452,Z452⟩,(R u121 Z1271 121),(R u48 Z2383 48),Z3515⟩,⟨Z609,Z1562,Z2651,Z3754⟩,⟨Z864,(R u100 Z1860 100),(R u57 Z2923 57),Z3914⟩⟩,⟨⟨⟨Z258,Z4029,Z258,Z258⟩,(R u94 Z1120 94),Z2191,Z3337⟩,⟨Z481,Z1353,(R (R u48 Z2456 48) u64 64),Z3569⟩,⟨(R u7 Z713 7),Z1590,(R u37 Z2719 37),Z3784⟩,⟨Z895,(R u101 Z1898 101),(R u57 Z3012 57),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3967,(R u65 Z26 65),(R u65 Z26 65)⟩,Z935,Z1957,(R u126 (R u121 Z3138 121) 126)⟩,⟨⟨Z334,Z4059,Z334,Z334⟩,Z1187,(R u124 (R u100 Z2257 100) 124),Z3427⟩,⟨Z515,(R Z1472 u30 30),(R Z2562 u58 58),Z3620⟩,⟨(R u48 Z768 48),(R u37 (R u1 Z1678 1) 37),(R u56 Z2808 56),Z3841⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3989,(R u65 Z64 65),(R u65 Z64 65)⟩,Z973,(R u57 Z2067 57),(R Z3232 u64 64)⟩,⟨⟨(R u65 Z421 65),Z4087,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1235,Z2336,Z3479⟩,⟨(R Z572 u28 28),(R u126 (R u94 Z1544 94) 126),Z2616,Z3710⟩,⟨(R u1 Z814 1),Z1763,(R u56 Z2869 56),Z3898⟩⟩,⟨⟨⟨Z155,Z4012,Z155,Z155⟩,Z1028,(R Z2141 u58 58),Z3317⟩,⟨⟨Z456,Z4130,Z456,Z456⟩,(R u121 Z1279 121),(R u48 Z2389 48),Z3524⟩,⟨(R Z621 u5 5),Z1566,(R u100 Z2676 100),Z3759⟩,⟨Z869,(R u100 Z1867 100),(R u57 Z2927 57),Z3922⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4036,(R Z268 u5 5),(R Z268 u5 5)⟩,(R u7 Z1137 7),Z2195,Z3352⟩,⟨Z485,(R Z1364 u28 28),(R (R u48 Z2461 48) u64 64),Z3575⟩,⟨(R u7 Z723 7),Z1598,(R u101 Z2742 101),Z3791⟩,⟨Z905,(R u37 Z1906 37),(R u124 Z3095 124),Z3946⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3972,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z945,(R u37 (R u7 Z1973 7) 37),(R u126 Z3186 126)⟩,⟨⟨(R u7 Z340 7),Z4066,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1194,(R u100 Z2264 100),Z3436⟩,⟨Z523,(R u126 (R u94 Z1530 94) 126),(R Z2566 u58 58),Z3641⟩,⟨Z772,(R u101 (R u65 Z1704 65) 101),(R u56 Z2815 56),Z3868⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3994,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z992 u28 28),(R u57 Z2080 57),(R Z3236 u64 64)⟩,⟨⟨Z436,Z4093,Z436,Z436⟩,(R u57 Z1245 57),Z2347,Z3500⟩,⟨(R Z596 u92 92),Z1553,Z2630,Z3716⟩,⟨(R u1 Z827 1),(R u100 Z1799 100),(R (R u56 Z2881 56) u64 64),Z3903⟩⟩,⟨⟨⟨Z179,Z4019,Z179,Z179⟩,(R Z1049 u5 5),Z2152,Z3322⟩,⟨⟨Z460,Z4135,Z460,Z460⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z2432 u112 112),Z3534⟩,⟨Z652,Z1572,(R u100 Z2683 100),Z3763⟩,⟨Z877,(R u37 Z1885 37),(R u121 Z2940 121),Z3928⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4041,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u7 Z1146 7),(R Z2219 u123 123),Z3375⟩,⟨Z491,Z1381,(R u57 Z2497 57),Z3589⟩,⟨(R u71 Z740 71),Z1614,Z2760,Z3823⟩,⟨Z913,(R u37 Z1910 37),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3960,(R u1 Z15 1),(R u1 Z15 1)⟩,Z919,Z1931,(R u57 Z3117 57)⟩,⟨⟨(R u71 Z322 71),Z4050,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1165 71),(R u48 Z2224 48),Z3388⟩,⟨Z497,(R Z1393 u123 123),(R u121 Z2523 121),Z3613⟩,⟨(R u71 Z751 71),(R (R Z1631 u28 28) u64 64),(R u126 Z2784 126),Z3830⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3981,(R u1 Z39 1),(R u1 Z39 1)⟩,Z956,(R u101 (R u71 Z2000 71) 101),(R u126 (R u94 Z3204 94) 126)⟩,⟨⟨(R u71 Z365 71),Z4073,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u56 Z1201 56),(R u37 Z2296 37),Z3446⟩,⟨Z540,(R u126 (R u94 Z1536 94) 126),(R Z2593 u122 122),Z3661⟩,⟨(R u48 Z777 48),(R Z1735 u36 36),Z2843,Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4002,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1017 u92 92),(R u121 Z2102 121),(R Z3260 u123 123)⟩,⟨⟨Z446,Z4115,Z446,Z446⟩,(R u121 Z1265 121),(R u126 Z2375 126),Z3509⟩,⟨Z603,Z1558,(R Z2646 u123 123),Z3733⟩,⟨(R u65 Z849 65),(R u100 Z1853 100),(R u57 Z2920 57),Z3908⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4025,(R u100 Z187 100),(R u100 Z187 100)⟩,(R Z1098 u30 30),Z2170,Z3331⟩,⟨⟨Z478,Z4153,Z478,Z478⟩,(R u94 Z1331 94),(R u48 Z2444 48),Z3564⟩,⟨(R Z678 u30 30),Z1584,Z2700,Z3780⟩,⟨Z882,(R u101 Z1892 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3964,(R u65 Z22 65),(R u65 Z22 65)⟩,Z926,(R u101 Z1936 101),(R u126 (R u121 Z3132 121) 126)⟩,⟨⟨(R u71 Z331 71),Z4055,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1175 71),(R u100 Z2251 100),Z3408⟩,⟨Z509,(R Z1469 u30 30),Z2541,Z3617⟩,⟨(R u48 Z762 48),(R u37 (R u1 Z1666 1) 37),(R Z2802 u120 120),Z3835⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3985,(R u1 Z44 1),(R u1 Z44 1)⟩,Z969,(R u56 (R u48 Z2031 48) 56),Z3226⟩,⟨⟨(R u1 Z398 1),Z4084,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1220,Z2329,Z3454⟩,⟨(R Z569 u28 28),(R u94 Z1540 94),Z2612,Z3674⟩,⟨Z801,(R u100 Z1753 100),(R u56 Z2862 56),Z3895⟩⟩,⟨⟨⟨Z141,Z4008,Z141,Z141⟩,(R Z1022 u92 92),Z2135,(R u126 Z3294 126)⟩,⟨⟨Z453,Z4121,Z453,Z453⟩,(R u121 Z1274 121),(R u48 Z2385 48),Z3517⟩,⟨Z612,Z1563,(R u56 Z2654 56),Z3756⟩,⟨Z865,(R u100 Z1861 100),(R u57 Z2924 57),Z3918⟩⟩,⟨⟨⟨Z261,Z4033,Z261,Z261⟩,Z1129,Z2192,Z3339⟩,⟨Z482,Z1358,(R (R u48 Z2458 48) u64 64),Z3570⟩,⟨(R u7 Z716 7),Z1591,Z2722,Z3786⟩,⟨Z899,(R u101 Z1899 101),(R u57 Z3013 57),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3969,(R u65 Z31 65),(R u65 Z31 65)⟩,Z938,Z1958,(R u121 Z3142 121)⟩,⟨⟨(R u7 Z335 7),Z4060,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u56 Z1189 56),(R u100 Z2258 100),Z3432⟩,⟨Z519,Z1499,(R Z2563 u58 58),Z3632⟩,⟨Z769,(R u101 (R u65 Z1692 65) 101),(R u56 Z2810 56),Z3854⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3990,(R u65 Z65 65),(R u65 Z65 65)⟩,Z976,(R u57 Z2070 57),(R Z3233 u64 64)⟩,⟨⟨(R u65 Z424 65),Z4088,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u57 Z1239 57),(R u48 Z2340 48),Z3481⟩,⟨Z574,(R u126 (R u94 Z1545 94) 126),Z2618,Z3712⟩,⟨(R u1 Z817 1),Z1765,(R u56 Z2875 56),Z3899⟩⟩,⟨⟨⟨Z158,Z4016,Z158,Z158⟩,Z1032,(R Z2143 u58 58),Z3318⟩,⟨⟨Z457,Z4131,Z457,Z457⟩,(R u121 Z1280 121),(R u48 Z2392 48),Z3528⟩,⟨(R Z625 u5 5),Z1568,Z2677,Z3760⟩,⟨Z873,(R u100 Z1868 100),(R u57 Z2928 57),Z3923⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4037,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u7 Z1139 7),Z2203,Z3353⟩,⟨Z487,(R Z1365 u28 28),Z2488,Z3577⟩,⟨(R u7 Z725 7),Z1600,Z2753,Z3792⟩,⟨Z906,(R u37 Z1907 37),(R u124 (R (R Z3099 u122 122) u123 123) 124),Z3947⟩⟩⟩,⟨⟨⟨⟨Z35,Z3974,Z35,Z35⟩,Z948,(R u37 (R u7 Z1974 7) 37),(R u126 (R u94 Z3188 94) 126)⟩,⟨⟨(R u7 Z341 7),Z4068,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u56 Z1195 56),(R u124 Z2265 124),Z3437⟩,⟨Z525,(R u94 Z1532 94),(R Z2567 u58 58),Z3644⟩,⟨(R u48 Z773 48),Z1712,Z2817,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3998,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z993,(R u57 Z2083 57),Z3246⟩,⟨⟨Z440,Z4094,Z440,Z440⟩,(R u57 Z1248 57),(R u126 Z2361 126),Z3501⟩,⟨(R Z597 u92 92),Z1554,(R Z2641 u123 123),Z3718⟩,⟨Z833,Z1817,(R (R u56 Z2883 56) u64 64),Z3904⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4020,(R u100 Z182 100),(R u100 Z182 100)⟩,(R Z1072 u69 69),(R Z2164 u122 122),Z3323⟩,⟨⟨Z469,Z4139,Z469,Z469⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u48 Z2437 48),Z3536⟩,⟨Z654,Z1577,(R u124 (R u100 Z2687 100) 124),Z3764⟩,⟨Z878,(R u37 (R Z1888 u5 5) 37),(R u121 Z2941 121),Z3929⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4042,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1148 7),(R Z2220 u123 123),Z3382⟩,⟨Z492,(R (R Z1389 u92 92) u123 123),(R u57 Z2499 57),Z3591⟩,⟨(R u71 Z742 71),(R (R Z1627 u28 28) u30 30),(R u56 Z2765 56),Z3826⟩,⟨Z914,(R u37 Z1911 37),(R u124 (R (R Z3103 u92 92) u123 123) 124),Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3961,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z921,(R u101 Z1932 101),(R u57 Z3118 57)⟩,⟨⟨(R u71 Z327 71),Z4051,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1171 71),Z2227,Z3390⟩,⟨Z499,Z1447,(R u121 Z2525 121),Z3614⟩,⟨Z758,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u126 Z2796 126),Z3831⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3982,(R u1 Z41 1),(R u1 Z41 1)⟩,Z958,Z2011,(R u126 (R Z3205 u122 122) 126)⟩,⟨⟨(R u71 Z367 71),Z4074,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u56 Z1202 56),Z2299,Z3449⟩,⟨Z541,(R u94 Z1537 94),Z2594,Z3663⟩,⟨(R u48 Z778 48),(R u100 Z1749 100),Z2850,Z3884⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4004,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1018 u92 92),(R u121 Z2106 121),(R Z3262 u123 123)⟩,⟨⟨Z450,Z4116,Z450,Z450⟩,(R u121 Z1268 121),(R Z2377 u112 112),Z3510⟩,⟨Z605,Z1559,Z2647,Z3738⟩,⟨(R u65 Z853 65),(R u100 Z1854 100),(R u57 Z2921 57),Z3909⟩⟩,⟨⟨⟨Z188,Z4026,Z188,Z188⟩,(R Z1100 u30 30),Z2172,Z3333⟩,⟨⟨Z479,Z4157,Z479,Z479⟩,(R (R Z1338 u92 92) u122 122),(R u48 Z2448 48),Z3566⟩,⟨Z700,Z1585,(R u37 Z2710 37),Z3782⟩,⟨Z884,(R u101 Z1895 101),(R u57 Z3010 57),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3965,(R u65 Z23 65),(R u65 Z23 65)⟩,Z928,(R u101 Z1937 101),(R u126 (R u121 Z3136 121) 126)⟩,⟨⟨(R u71 Z332 71),Z4056,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1182,(R u124 Z2252 124),Z3424⟩,⟨Z512,(R Z1470 u30 30),Z2547,Z3618⟩,⟨Z764,(R u37 (R u1 Z1672 1) 37),Z2806,Z3837⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3986,(R u1 Z45 1),(R u1 Z45 1)⟩,Z970,(R (R Z2061 u112 112) u120 120),Z3227⟩,⟨⟨Z410,Z4085,Z410,Z410⟩,Z1225,(R u48 Z2330 48),Z3456⟩,⟨(R Z570 u28 28),(R u126 (R u94 Z1541 94) 126),Z2613,Z3707⟩,⟨(R Z808 u112 112),(R u100 Z1754 100),(R u56 Z2863 56),Z3896⟩⟩,⟨⟨⟨Z152,Z4009,Z152,Z152⟩,Z1025,(R Z2138 u58 58),(R u124 Z3297 124)⟩,⟨⟨Z454,Z4122,Z454,Z454⟩,(R u121 Z1276 121),(R u48 Z2386 48),Z3519⟩,⟨Z615,Z1564,(R u56 Z2660 56),Z3757⟩,⟨Z866,(R u100 Z1865 100),(R u57 Z2925 57),Z3920⟩⟩,⟨⟨⟨Z264,Z4034,Z264,Z264⟩,(R u7 Z1132 7),Z2193,Z3341⟩,⟨Z483,(R Z1362 u28 28),(R (R u48 Z2459 48) u64 64),Z3572⟩,⟨(R u7 Z719 7),Z1592,(R u101 Z2729 101),Z3787⟩,⟨Z902,(R u101 Z1901 101),(R u57 Z3014 57),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3970,(R u65 Z32 65),(R u65 Z32 65)⟩,Z940,(R u37 (R u7 Z1962 7) 37),(R u121 Z3143 121)⟩,⟨⟨(R u7 Z338 7),Z4064,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u56 Z1191 56),(R u124 Z2259 124),Z3433⟩,⟨Z520,(R u94 Z1527 94),Z2564,Z3633⟩,⟨Z770,(R u101 (R u65 Z1698 65) 101),(R u56 Z2811 56),Z3861⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3991,(R u65 Z69 65),(R u65 Z69 65)⟩,Z982,(R u57 Z2074 57),(R Z3234 u64 64)⟩,⟨⟨(R u65 Z427 65),Z4091,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u57 Z1242 57),(R u48 Z2342 48),Z3491⟩,⟨Z594,(R u126 (R u94 Z1546 94) 126),Z2619,Z3713⟩,⟨(R u1 Z823 1),(R Z1787 u36 36),(R u56 Z2878 56),Z3900⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4017,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1041,Z2144,Z3319⟩,⟨⟨Z458,Z4132,Z458,Z458⟩,Z1288,Z2408,Z3530⟩,⟨Z637,Z1569,(R u124 (R u100 Z2681 100) 124),Z3761⟩,⟨Z875,(R u100 Z1869 100),(R (R u57 Z2929 57) u58 58),Z3924⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4039,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u7 Z1141 7),Z2205,Z3372⟩,⟨Z488,(R Z1366 u28 28),(R u57 Z2490 57),Z3578⟩,⟨(R u71 Z736 71),Z1603,(R u56 Z2754 56),Z3801⟩,⟨Z910,(R u37 Z1908 37),(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3975,(R u1 Z36 1),(R u1 Z36 1)⟩,Z950,(R u101 (R u71 Z1988 71) 101),(R u126 Z3198 126)⟩,⟨⟨(R u7 Z344 7),Z4069,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u56 Z1197 56),(R u124 (R u100 Z2269 100) 124),Z3439⟩,⟨Z529,(R u126 (R u94 Z1533 94) 126),(R Z2588 u122 122),Z3645⟩,⟨(R u48 Z774 48),Z1729,Z2821,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3999,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z994 u28 28),(R u121 Z2093 121),Z3251⟩,⟨⟨Z441,Z4101,Z441,Z441⟩,(R u57 Z1250 57),(R u126 Z2365 126),Z3503⟩,⟨(R Z598 u92 92),Z1555,(R Z2642 u123 123),Z3719⟩,⟨(R u65 Z840 65),(R u100 Z1846 100),(R (R u56 Z2884 56) u64 64),Z3905⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4021,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1076,(R Z2166 u122 122),Z3325⟩,⟨⟨Z470,Z4141,Z470,Z470⟩,(R (R Z1312 u28 28) u58 58),(R u48 Z2439 48),Z3540⟩,⟨Z665,Z1579,(R u124 Z2688 124),Z3775⟩,⟨Z879,(R u101 Z1889 101),(R u121 Z2942 121),Z3930⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4044,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1149 7),(R Z2221 u123 123),Z3384⟩,⟨Z493,(R (R Z1390 u92 92) u123 123),(R u57 Z2503 57),Z3596⟩,⟨(R u71 Z746 71),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u56 Z2766 56),Z3827⟩,⟨Z915,(R u37 Z1912 37),(R u124 (R (R Z3104 u92 92) u122 122) 124),Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3962,(R u65 Z19 65),(R u65 Z19 65)⟩,Z922,(R u101 Z1933 101),(R u57 Z3123 57)⟩,⟨⟨(R u71 Z328 71),Z4052,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1172 71),(R u48 Z2230 48),Z3395⟩,⟨Z500,Z1461,(R u121 Z2529 121),Z3615⟩,⟨Z759,(R u94 Z1636 94),(R u126 Z2797 126),Z3832⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3983,(R u1 Z42 1),(R u1 Z42 1)⟩,Z964,(R u56 (R u48 Z2025 48) 56),Z3211⟩,⟨⟨(R u71 Z369 71),Z4078,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1203,(R u101 Z2304 101),Z3451⟩,⟨Z546,(R u94 Z1538 94),Z2607,Z3665⟩,⟨Z790,(R u100 Z1750 100),(R Z2855 u120 120),Z3885⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4006,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1020 u92 92),Z2117,(R Z3263 u123 123)⟩,⟨⟨Z451,Z4117,Z451,Z451⟩,(R u121 Z1270 121),Z2382,Z3512⟩,⟨Z606,Z1560,(R u56 Z2648 56),Z3741⟩,⟨(R u65 Z856 65),(R u100 Z1858 100),(R u57 Z2922 57),Z3910⟩⟩,⟨⟨⟨Z247,Z4028,Z247,Z247⟩,(R Z1102 u30 30),Z2185,Z3335⟩,⟨⟨Z480,Z4161,Z480,Z480⟩,Z1341,(R u48 Z2453 48),Z3568⟩,⟨Z705,Z1586,(R u37 Z2716 37),Z3783⟩,⟨Z887,(R u101 Z1896 101),(R u57 Z3011 57),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3966,(R u65 Z25 65),(R u65 Z25 65)⟩,Z932,(R u101 Z1938 101),(R u126 (R u121 Z3137 121) 126)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4057,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u56 Z1186 56),Z2253,Z3425⟩,⟨Z514,(R Z1471 u30 30),Z2560,Z3619⟩,⟨(R u48 Z765 48),(R u37 (R u1 Z1677 1) 37),(R u56 Z2807 56),Z3839⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3988,(R u65 Z63 65),(R u65 Z63 65)⟩,Z971,Z2064,Z3230⟩,⟨⟨(R u65 Z415 65),Z4086,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1232 u120 120),(R u48 Z2333 48),Z3458⟩,⟨(R Z571 u28 28),(R u126 (R u94 Z1542 94) 126),Z2615,Z3708⟩,⟨Z811,Z1758,(R u56 Z2866 56),Z3897⟩⟩,⟨⟨⟨Z153,Z4011,Z153,Z153⟩,Z1027,(R Z2140 u58 58),(R u126 (R u124 Z3303 124) 126)⟩,⟨⟨Z455,Z4123,Z455,Z455⟩,(R u121 Z1277 121),(R u48 Z2388 48),Z3521⟩,⟨Z618,Z1565,(R u124 Z2675 124),Z3758⟩,⟨Z868,(R u100 Z1866 100),(R u57 Z2926 57),Z3921⟩⟩,⟨⟨⟨Z267,Z4035,Z267,Z267⟩,(R u7 Z1135 7),Z2194,Z3351⟩,⟨Z484,(R Z1363 u28 28),(R (R u48 Z2460 48) u64 64),Z3574⟩,⟨(R u7 Z722 7),Z1597,(R u101 Z2740 101),Z3789⟩,⟨Z903,(R u101 (R Z1904 u69 69) 101),(R u57 Z3015 57),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3971,(R u65 Z33 65),(R u65 Z33 65)⟩,Z943,(R u37 (R u7 Z1971 7) 37),(R u121 Z3144 121)⟩,⟨⟨(R u7 Z339 7),Z4065,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1193,(R u124 (R u100 Z2263 100) 124),Z3434⟩,⟨Z522,(R u94 Z1528 94),(R Z2565 u58 58),Z3635⟩,⟨(R u48 Z771 48),(R u101 (R u65 Z1703 65) 101),(R u56 Z2813 56),Z3866⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3993,(R u65 Z70 65),(R u65 Z70 65)⟩,Z986,(R u57 Z2076 57),(R Z3235 u64 64)⟩,⟨⟨(R u65 Z428 65),Z4092,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u57 Z1244 57),(R u48 Z2344 48),Z3498⟩,⟨(R Z595 u92 92),(R u94 Z1547 94),Z2627,Z3715⟩,⟨(R u1 Z825 1),(R Z1788 u36 36),(R (R u56 Z2880 56) u64 64),Z3902⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4018,(R Z164 u36 36),(R Z164 u36 36)⟩,(R Z1046 u5 5),Z2150,Z3321⟩,⟨⟨Z459,Z4134,Z459,Z459⟩,(R (R Z1309 u28 28) u30 30),(R Z2430 u112 112),Z3531⟩,⟨(R Z647 u69 69),Z1571,(R u124 Z2682 124),Z3762⟩,⟨Z876,(R u100 Z1870 100),(R u121 Z2939 121),Z3927⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4040,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u7 Z1145 7),(R Z2217 u123 123),Z3373⟩,⟨Z489,Z1367,(R u57 Z2493 57),Z3579⟩,⟨(R u71 Z739 71),Z1606,(R u56 Z2757 56),Z3820⟩,⟨Z912,(R u37 Z1909 37),(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3979,(R u1 Z37 1),(R u1 Z37 1)⟩,Z952,(R u101 (R u71 Z1997 71) 101),(R u126 (R u94 Z3199 94) 126)⟩,⟨⟨Z360,Z4070,Z360,Z360⟩,Z1199,(R u37 Z2287 37),Z3443⟩,⟨Z535,(R u94 Z1534 94),(R Z2589 u122 122),Z3647⟩,⟨Z775,Z1732,Z2824,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4000,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z995 u28 28),(R u121 Z2096 121),(R Z3258 u123 123)⟩,⟨⟨Z443,Z4102,Z443,Z443⟩,(R u57 Z1251 57),(R u126 Z2372 126),Z3506⟩,⟨Z599,Z1556,(R Z2644 u123 123),Z3722⟩,⟨(R u65 Z845 65),(R u100 Z1847 100),(R (R u56 Z2885 56) u64 64),Z3906⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4023,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1088,(R Z2167 u122 122),Z3327⟩,⟨⟨Z472,Z4142,Z472,Z472⟩,(R (R Z1313 u30 30) u58 58),(R u48 Z2440 48),Z3545⟩,⟨(R Z675 u30 30),Z1580,(R u100 Z2689 100),Z3776⟩,⟨Z880,(R u101 Z1890 101),(R u121 Z2943 121),Z3937⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4045,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1151,(R Z2222 u123 123),Z3385⟩,⟨Z494,(R (R Z1391 u92 92) u123 123),(R u121 Z2516 121),Z3609⟩,⟨(R u71 Z748 71),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u56 Z2769 56),Z3828⟩,⟨Z916,(R u37 Z1913 37),Z3105,Z3955⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
