import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2459269 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109963242962996) (lf 57349) (lf 57349)) (lf 10994736881380318601250) (lf 1695943) (lf 974899)) (node (node (lf 9961593105864873607174) (lf 15435874383) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3557187603) (lf 14967070931) (lf 140203773386943)) (node (lf 120409073885339) (lf 1135012671294636188) (lf 8302034753247350751392) (lf 3227973)) (node (lf 55528357404707) (lf 1630279) (lf 7449960491) (lf 11543085080))) (node (node (node (lf 2483134469) (lf 123157785346106) (lf 2483134469) (lf 2483134469)) (lf 3984712917445207425036) (lf 1728595) (lf 974951)) (node (node (lf 14026940553) (lf 138553766936676) (lf 14026940553) (lf 14026940553)) (lf 12148170917) (lf 68725987057741) (lf 3195139)) (node (lf 4228128799) (lf 140200686117039) (lf 15504007331) (lf 3342673)) (node (lf 125905424130211) (lf 8560262142083443769540) (lf 68726792478765) (lf 94568469331996))) (node (node (node (lf 1122313) (lf 13422362691) (lf 1122313) (lf 1122313)) (lf 12819226795) (lf 121510330785989) (lf 17114816747)) (node (lf 29139004497941) (lf 549473243359494186) (lf 123709890928845) (lf 3244303)) (node (lf 53330676293661) (lf 9445602264933327044768) (lf 8707908163813707907236) (lf 3228003)) (node (lf 1368103) (lf 1695949) (lf 139104127590573) (lf 98967321215016))) (node (node (node (lf 24740957888517) (lf 17046683715) (lf 24740957888517) (lf 24740957888517)) (lf 35737416572945) (lf 122060287918278) (lf 16980599005)) (node (lf 18143619751945) (lf 12550774941) (lf 12913288357382577569822) (lf 3309861)) (node (lf 2885984291) (lf 55531042021381) (lf 1071984270166999238) (lf 12080021511)) (node (lf 216195324652584968) (lf 7315497029) (lf 1144045712696983758) (lf 105564659515436)))) (node (node (node (node (lf 548899) (lf 123157382692916) (lf 548899) (lf 548899)) (lf 837765199746654370) (lf 53331750395977) (lf 811091)) (node (node (lf 13825851536) (lf 17046683727) (lf 13825851536) (lf 13825851536)) (lf 12550840499) (lf 16846119067) (lf 1153061708313116862)) (node (lf 1286173) (lf 69823350956091) (lf 9445746396616225063072) (lf 3227975)) (node (lf 55528357437477) (lf 1035941177416278210) (lf 16846266603) (lf 548888))) (node (node (node (lf 2508919334607006007301) (lf 139650460008506) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 1433647) (lf 1745107) (lf 8389615723)) (node (node (lf 7674638256168252833928) (lf 139654889193596) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819308723) (lf 51132995575837) (lf 3293443)) (node (lf 6375858207) (lf 1144019871287689390) (lf 59930162520101) (lf 3178845)) (node (lf 99517413531813) (lf 8560262142083443769480) (lf 8389501005) (lf 10469531676))) (node (node (node (lf 22541666230281) (lf 1597519) (lf 22541666230281) (lf 22541666230281)) (lf 1450033) (lf 990910679573217476) (lf 16846119099)) (node (lf 46732801155093) (lf 4501284809600976371738) (lf 123709890863261) (lf 3178773)) (node (lf 53330676293649) (lf 680003) (lf 1892455) (lf 3244397)) (node (lf 10846892702916925472774) (lf 1794255) (lf 1135037413930401964) (lf 13087604776))) (node (node (node (lf 86321394720901) (lf 116561655005256) (lf 86321394720901) (lf 86321394720901)) (lf 91880723694654925561987088) (lf 123709622493385) (lf 1153060609606910172)) (node (lf 2147688456) (lf 12953493661) (lf 17114587355) (lf 3326247)) (node (lf 3615787041520735256611) (lf 117111747322053) (lf 1071983720075411622) (lf 1597447)) (node (lf 128104447402149) (lf 15906513101) (lf 7449976881) (lf 11543371820)))) (node (node (node (node (lf 1597603) (lf 139650057355316) (lf 1597603) (lf 1597603)) (lf 1417261) (lf 53331750363153) (lf 2056419)) (node (node (lf 3288473609) (lf 126458065109076) (lf 3288473609) (lf 3288473609)) (lf 12550824099) (lf 68725987057755) (lf 141304358772929)) (node (lf 414348759850500116) (lf 69823216705567) (lf 6778806307) (lf 3244363)) (node (lf 29140078338053) (lf 43985364631620) (lf 16846250155) (lf 1695768))) (node (node (node (lf 13221601413) (lf 12885549120) (lf 13221601413) (lf 13221601413)) (lf 7449485359) (lf 51132995624981) (lf 8523833435)) (node (lf 1220629) (lf 104465954128038) (lf 105181121531399715726917660) (lf 3211529)) (node (lf 53328528793629) (lf 4362584096) (lf 59380406698020) (lf 3293533)) (node (lf 125905424130181) (lf 745549) (lf 68726792429613) (lf 13892812828))) (node (node (node (lf 79790579942186610048679940) (lf 15033172035) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3288719401) (lf 990910679573102740) (lf 68727664902236)) (node (lf 83418980732527781374738436) (lf 9224227823600260169882) (lf 139103053717661) (lf 3244315)) (node (lf 106113677893777) (lf 1728707) (lf 531481387455791142) (lf 3342703)) (node (lf 11745435815) (lf 1925339) (lf 7449960495) (lf 116559507521576))) (node (node (node (lf 918828892453707908) (lf 138551887888456) (lf 918828892453707908) (lf 918828892453707908)) (lf 97318390276241) (lf 6241869907) (lf 572024230805094462)) (node (lf 32437673631771) (lf 16980123805) (lf 53332690051105) (lf 3178801)) (node (lf 15235080355) (lf 117111478853765) (lf 128108474212521) (lf 14227767303)) (node (lf 8560081976655523119240) (lf 15906611405) (lf 7382859824) (lf 125355869110316)))) (node (node (node (node (lf 1409359877) (lf 109963645616186) (lf 1409359877) (lf 1409359877)) (lf 26941055082509) (lf 123709085556937) (lf 1859763)) (node (node (lf 5436219409) (lf 126458870415456) (lf 5436219409) (lf 5436219409)) (lf 3557179412) (lf 68725718605853) (lf 141304291655872)) (node (lf 14832378013) (lf 12953575611) (lf 15504023779) (lf 3178833)) (node (lf 88255274378863047984037892) (lf 43985364615176) (lf 8389501035) (lf 15435874328))) (node (node (node (lf 7231862348606289805445) (lf 125357211287616) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7449468967) (lf 50583239802900) (lf 17114833147)) (node (lf 29139004465171) (lf 106115288703145) (lf 123709890977949) (lf 3195149)) (node (lf 18143888220177) (lf 12953575601) (lf 130307497681093) (lf 3277151)) (node (lf 125906229436549) (lf 745539) (lf 139104127639781) (lf 126454307012636))) (node (node (node (lf 110512261111941) (lf 15435874371) (lf 110512261111941) (lf 110512261111941)) (lf 3288703017) (lf 1777863) (lf 8389492828)) (node (lf 117110136348821) (lf 16980123835) (lf 1826911) (lf 3211553)) (node (lf 105563922071696) (lf 55531042054213) (lf 128108608643239) (lf 196615)) (node (lf 15503581351) (lf 6241787981) (lf 69826438291503) (lf 138549740404776))) (node (node (node (lf 253959) (lf 15033172047) (lf 253959) (lf 253959)) (lf 864788446912512144) (lf 4501428942933745877018) (lf 141304358985967)) (node (lf 10404224882845128286226) (lf 16979959965) (lf 436900847076114464) (lf 3309887)) (node (lf 24741763391523) (lf 125907840311429) (lf 7449976939) (lf 16912449543)) (node (lf 32438613270563) (lf 647239) (lf 7248412720) (lf 102266661453876))))) (node (node (node (node (node (lf 155653) (lf 12080242740) (lf 155653) (lf 155653)) (lf 96218878664867) (lf 1827023) (lf 1007715)) (node (node (lf 1433745) (lf 15436734566) (lf 1433745) (lf 1433745)) (lf 3959840803) (lf 16846151899) (lf 1153061709118554334)) (node (lf 12483526811) (lf 1564735) (lf 9445746397716005191840) (lf 3293509)) (node (lf 55528894275619) (lf 12027628456416746422278) (lf 4501501009324950700074) (lf 12080021528))) (node (node (node (lf 2483200005) (lf 125356808634426) (lf 2483200005) (lf 2483200005)) (lf 486415151055323148) (lf 6107603027) (lf 8523800679)) (node (node (lf 11879587985) (lf 139653278580836) (lf 11879587985) (lf 11879587985)) (lf 12148170901) (lf 53332555702301) (lf 3227907)) (node (lf 6375612447) (lf 12819325103) (lf 15772442787) (lf 3227987)) (node (lf 99517413499043) (lf 7969930299079227113608) (lf 8389501029) (lf 98966515908636))) (node (node (node (lf 22541666164741) (lf 13423370312) (lf 22541666164741) (lf 22541666164741)) (lf 16040452267) (lf 117112149942421) (lf 17114816731)) (node (lf 46731190542357) (lf 549473243359494170) (lf 139103322218709) (lf 3260687)) (node (lf 35736342700049) (lf 1597507) (lf 1044961022799544484) (lf 3309923)) (node (lf 25841275035683) (lf 1679555) (lf 130307497500845) (lf 102265856147496))) (node (node (node (lf 42334217805837) (lf 17047249022) (lf 42334217805837) (lf 42334217805837)) (lf 4362477609) (lf 15101272277) (lf 17249050861)) (node (lf 17593863929864) (lf 16980074669) (lf 15101321435) (lf 3211559)) (node (lf 3422855203) (lf 97926090784102505085681668) (lf 1071984270166999206) (lf 12482723847)) (node (lf 22542538801160) (lf 7315628109) (lf 1076488969238724782) (lf 11543273516)))) (node (node (node (node (lf 9518817198302440767492) (lf 125356405981236) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1053937981860438178) (lf 5436448841) (lf 811059)) (node (node (lf 1187857) (lf 17047347326) (lf 1187857) (lf 1187857)) (lf 12148170915) (lf 9224371956933029675162) (lf 1148555359906676926)) (node (lf 18143888236565) (lf 69823350956079) (lf 1859683) (lf 3342663)) (node (lf 29139809902597) (lf 1646665) (lf 16040943843) (lf 1597464))) (node (node (node (lf 10000343173) (lf 12885450816) (lf 10000343173) (lf 10000343173)) (lf 3288719403) (lf 14698586323) (lf 8389615707)) (node (lf 1812111379) (lf 1564857) (lf 68725718556701) (lf 3326211)) (node (lf 1318945) (lf 1581121) (lf 55531981545509) (lf 3195229)) (node (lf 125905692598437) (lf 8560262142083443753096) (lf 8389500973) (lf 13087506460))) (node (node (node (lf 40133852274697) (lf 1695939) (lf 40133852274697) (lf 40133852274697)) (lf 35737416622125) (lf 990910679573217428) (lf 9372081034554964132026)) (node (lf 29139004465157) (lf 12819325107) (lf 139103322218653) (lf 3227925)) (node (lf 87045020344130017658339344) (lf 811075) (lf 61029808365607) (lf 3211631)) (node (lf 10847144907794593103878) (lf 1925327) (lf 1957999) (lf 109962437656616))) (node (node (node (lf 95117487743109) (lf 123158724870216) (lf 95117487743109) (lf 95117487743109)) (lf 97318524526761) (lf 123159866671304) (lf 2089087)) (node (lf 17593863929864) (lf 16980123829) (lf 1144037465621479630) (lf 3162411)) (node (lf 11208532131) (lf 125907840344261) (lf 128108608659657) (lf 13422362631)) (node (lf 128105521160357) (lf 14832738501) (lf 7449747505) (lf 13892943916)))) (node (node (node (node (lf 13020446852) (lf 105565599039546) (lf 13020446852) (lf 13020446852)) (lf 26941055131685) (lf 5436416017) (lf 2056403)) (node (node (lf 5435957257) (lf 138552693194836) (lf 5435957257) (lf 5435957257)) (lf 1482805) (lf 53332555816989) (lf 141304224555201)) (node (lf 414348759850500108) (lf 11732417495893935505438) (lf 7181492323) (lf 3260747)) (node (lf 55528894341157) (lf 360328107062231048) (lf 9224444023324234498218) (lf 14227767320))) (node (node (node (lf 11074183301) (lf 13893107776) (lf 11074183301) (lf 11074183301)) (lf 4228243499) (lf 46734814781461) (lf 8523833403)) (node (lf 15944596496403) (lf 12953526453) (lf 105181121517887267174711324) (lf 3227913)) (node (lf 35736342749209) (lf 35738289045536) (lf 55531914428452) (lf 3342685)) (node (lf 99517413499013) (lf 876621) (lf 59930162339885) (lf 116558702215196))) (node (node (node (lf 79791760533807327459983364) (lf 15033983072) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4362477615) (lf 1777875) (lf 8389607532)) (node (lf 83418980840616371656237060) (lf 12953542837) (lf 139103053652125) (lf 3277083)) (node (lf 123705863938193) (lf 1859779) (lf 531485236082032678) (lf 3252619)) (node (lf 15503532199) (lf 1053962173398220994) (lf 8523735143) (lf 123156577386536))) (node (node (node (lf 253969) (lf 139651399532616) (lf 253969) (lf 253969)) (lf 106114751733905) (lf 8255152219) (lf 572024230804963390)) (node (lf 32437539397651) (lf 12148121757) (lf 53332555735073) (lf 3162431)) (node (lf 12013887651) (lf 125907571875973) (lf 128108541313192) (lf 15033171975)) (node (lf 8560118005452542083208) (lf 8707854109071898083468) (lf 60480387940400) (lf 126455380754476)))) (node (node (node (node (lf 2483101701) (lf 12482895930) (lf 2483101701) (lf 2483101701)) (lf 59926672416805) (lf 114912724066449) (lf 1728691)) (node (node (lf 2951695242168969035784) (lf 138553498501216) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 29140413874196) (lf 53332555767885) (lf 141304157438144)) (node (lf 10537312397) (lf 140200686117051) (lf 15772459235) (lf 3211601)) (node (lf 88255274414894044026257412) (lf 114912455614661) (lf 7315742765) (lf 16912449560))) (node (node (node (lf 73735) (lf 126456722931776) (lf 73735) (lf 73735)) (lf 7449600047) (lf 46734747664404) (lf 16980599019)) (node (lf 46731190509587) (lf 105565532881064) (lf 139103053766869) (lf 3326221)) (node (lf 35736342732825) (lf 12953575585) (lf 130307766132933) (lf 3318163)) (node (lf 6641602578041397330052) (lf 876611) (lf 130307900350637) (lf 138548935098396))) (node (node (node (lf 110512261177481) (lf 15436636262) (lf 110512261177481) (lf 110512261177481)) (lf 35737416605713) (lf 1827027) (lf 17249050875)) (node (lf 117110136283269) (lf 12550840493) (lf 69825498701915) (lf 3178789)) (node (lf 123156108116112) (lf 46734143692805) (lf 131407277777063) (lf 10469212167)) (node (lf 1384489) (lf 7315529805) (lf 110621361574202983892762670) (lf 139649252048936))) (node (node (node (lf 385031) (lf 15034081376) (lf 385031) (lf 385031)) (lf 1466419) (lf 14967087323) (lf 141304358985951)) (node (lf 10404368998033204142098) (lf 864793395117523100) (lf 53332622835744) (lf 3350935)) (node (lf 29139809902627) (lf 125908377182341) (lf 7315742819) (lf 17046683655)) (node (lf 58827831877675) (lf 778319) (lf 1007735) (lf 105565196386356))))) (node (node (node (node (node (lf 548869) (lf 13893009460) (lf 548869) (lf 548869)) (lf 102815948431523) (lf 1958095) (lf 1007699)) (node (node (lf 1695889) (lf 16912449615) (lf 1695889) (lf 1695889)) (lf 3959840787) (lf 14967070875) (lf 1153061709118554302)) (node (lf 14631010459) (lf 35738356244527) (lf 9445746397716005126304) (lf 3342661)) (node (lf 29140078370853) (lf 12027736546106338197510) (lf 16040960235) (lf 12482723864))) (node (node (node (lf 4630683653) (lf 126456320278586) (lf 4630683653) (lf 4630683653)) (lf 15906218149) (lf 5704933395) (lf 2056315)) (node (node (lf 14027071633) (lf 138553901154406) (lf 14027071633) (lf 14027071633)) (lf 12148056213) (lf 68725987057693) (lf 3252619)) (node (lf 4228112411) (lf 17114325179) (lf 1876069) (lf 3277139)) (node (lf 125905692565667) (lf 8560226109437932765320) (lf 7315693645) (lf 102265050841116))) (node (node (node (lf 40133852209157) (lf 647235) (lf 40133852209157) (lf 40133852209157)) (lf 16040452263) (lf 121510599237829) (lf 17114816699)) (node (lf 29138736029701) (lf 549473243359428634) (lf 123709890928797) (lf 3293455)) (node (lf 53328528744465) (lf 565315) (lf 1062975421309026468) (lf 3342691)) (node (lf 56627600613411) (lf 1794253) (lf 139104127393965) (lf 105564391079976))) (node (node (node (lf 9887797112474236461060) (lf 13422420040) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 3288670225) (lf 14564368585) (lf 17249050845)) (node (lf 2147688468) (lf 16980074653) (lf 140202833862875) (lf 3227943)) (node (lf 6644080675) (lf 97926681079912863791333380) (lf 1044962122311188646) (lf 12885426183)) (node (lf 26391030841352) (lf 3984911095072614285324) (lf 1144045712696787118) (lf 13087637548)))) (node (node (node (node (lf 1335429) (lf 126455917625396) (lf 1335429) (lf 1335429)) (lf 1053944579064430763) (lf 6510223437) (lf 679987)) (node (node (lf 1140957193) (lf 123159530176596) (lf 1140957193) (lf 1140957193)) (lf 1532083) (lf 1810525) (lf 141304359002337)) (node (lf 18143888187405) (lf 69823350956063) (lf 6913040483) (lf 3162443)) (node (lf 55528894308389) (lf 44535120453701) (lf 16846282987) (lf 13422362648))) (node (node (node (lf 11074084997) (lf 13087801408) (lf 11074084997) (lf 11074084997)) (lf 3288719399) (lf 1794259) (lf 8389615675)) (node (lf 5570207763) (lf 1466535) (lf 68725718491165) (lf 3350935)) (node (lf 18144022470681) (lf 35738356162593) (lf 59930162274341) (lf 3244381)) (node (lf 99517145063557) (lf 647245) (lf 7315497005) (lf 109961632350236))) (node (node (node (lf 40134926016521) (lf 14227767363) (lf 40134926016521) (lf 40134926016521)) (lf 3288719405) (lf 972894631594852500) (lf 2072701)) (node (lf 46732801187861) (lf 12819325099) (lf 139103053717709) (lf 3326229)) (node (lf 87046200935750735069642768) (lf 1614019) (lf 531485236082262086) (lf 3285391)) (node (lf 11342766243) (lf 1794243) (lf 7449960551) (lf 11274936360))) (node (node (node (lf 112709673787525) (lf 125357748158536) (lf 112709673787525) (lf 112709673787525)) (lf 106114751783081) (lf 1794139) (lf 69827243663423)) (node (lf 1269787) (lf 12953428125) (lf 1843297) (lf 3244331)) (node (lf 12013838499) (lf 112713432342661) (lf 128108608659625) (lf 647175)) (node (lf 6789194545579406164104) (lf 15906480325) (lf 7315529777) (lf 116559775957036)))) (node (node (node (node (lf 1089541) (lf 12482797626) (lf 1089541) (lf 1089541)) (lf 24741897609229) (lf 6510223377) (lf 2056371)) (node (node (lf 3288604689) (lf 139652204838996) (lf 3288604689) (lf 3288604689)) (lf 29140480991253) (lf 68725718605909) (lf 141304291885280)) (node (lf 414348759850450956) (lf 11732696719620923834398) (lf 6913024035) (lf 3293515)) (node (lf 55528357404677) (lf 40136872591368) (lf 1941613) (lf 15033171992))) (node (node (node (lf 13221666949) (lf 116561118134336) (lf 13221666949) (lf 13221666949)) (lf 7449468971) (lf 51132995510293) (lf 8255266875)) (node (lf 29138736029715) (lf 12416622761) (lf 123709890978005) (lf 3326217)) (node (lf 53328528793625) (lf 35738289045536) (lf 59380406452260) (lf 3211615)) (node (lf 125906229502117) (lf 745551) (lf 68726792233005) (lf 123155772080156))) (node (node (node (lf 79791760605864921497911300) (lf 15301640259) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 35737416605737) (lf 14967054535) (lf 8389607516)) (node (lf 99516339626117) (lf 12953542829) (lf 8265136760400524181660) (lf 3326235)) (node (lf 123708011454621) (lf 1613893) (lf 131407277777123) (lf 3187075)) (node (lf 11745419427) (lf 1679437) (lf 7449927727) (lf 125355600674856))) (node (node (node (lf 385041) (lf 14227767375) (lf 385041) (lf 385041)) (lf 797232803100295312) (lf 6241869851) (lf 572024230268092478)) (node (lf 50031738724379) (lf 16980025517) (lf 53332622934096) (lf 3211583)) (node (lf 8338730055520019054755) (lf 125908377247941) (lf 128108407095464) (lf 15301640199)) (node (lf 8560118009301034123400) (lf 1695823) (lf 60480387940400) (lf 138550008840236)))) (node (node (node (node (lf 4630585349) (lf 13893058618) (lf 4630585349) (lf 4630585349)) (lf 216197523944275980) (lf 123709085556881) (lf 137454121795762)) (node (node (lf 10805715081) (lf 139653010145376) (lf 10805715081) (lf 10805715081)) (lf 29140413874196) (lf 68725987057749) (lf 3162371)) (node (lf 8117288054694580748428) (lf 12953575599) (lf 15369789603) (lf 3244369)) (node (lf 95119098552483) (lf 128106595147913) (lf 68726792478821) (lf 17046683672))) (node (node (node (lf 319495) (lf 138551351017536) (lf 319495) (lf 319495)) (lf 12819243183) (lf 50583239688212) (lf 16980599003)) (node (lf 46732801122323) (lf 1531963) (lf 121510733455517) (lf 3162383)) (node (lf 53328528777241) (lf 17248559295) (lf 1062977070778040516) (lf 3342687)) (node (lf 8412490009117514285188) (lf 876635) (lf 139104127639725) (lf 139648446742556))) (node (node (node (lf 92368641532036) (lf 16912449603) (lf 92368641532036) (lf 92368641532036)) (lf 4362477613) (lf 1728711) (lf 139105067180253)) (node (lf 98966516703364) (lf 12550840477) (lf 69825498701855) (lf 3195173)) (node (lf 1335331) (lf 55530236715013) (lf 131407143526599) (lf 11274616839)) (node (lf 26940786647049) (lf 5436448781) (lf 140203773485287) (lf 98967589650476))) (node (node (node (lf 647199) (lf 15301640271) (lf 647199) (lf 647199)) (lf 3959857203) (lf 14832853203) (lf 141304358985919)) (node (lf 10404369013426501156891) (lf 1135012671697289372) (lf 53332488618016) (lf 3178821)) (node (lf 55528088969251) (lf 7822338331541218279556) (lf 7315742763) (lf 10469212184)) (node (lf 58827831861283) (lf 909391) (lf 974947) (lf 12080144436))))) (node (node (node (node (node (lf 286739) (lf 116560312827956) (lf 286739) (lf 286739)) (lf 129204227498147) (lf 1712209) (lf 1007667)) (node (node (lf 1695919) (lf 16913129596) (lf 1695919) (lf 1695919)) (lf 1482931) (lf 14698569883) (lf 1153061709118423230)) (node (lf 14631256219) (lf 35738356244511) (lf 9445746397715736690848) (lf 3211591)) (node (lf 24741763391493) (lf 15503794375) (lf 15906726115) (lf 12885426200))) (node (node (node (lf 4630814725) (lf 138550948364346) (lf 4630814725) (lf 4630814725)) (lf 8707655931444491223180) (lf 12470404363979179180050) (lf 8523849851)) (node (node (lf 14027202705) (lf 139653412798566) (lf 14027202705) (lf 14027202705)) (lf 828761849185206420) (lf 68725718556749) (lf 3285391)) (node (lf 6375596059) (lf 17114325167) (lf 59930162520133) (lf 3342675)) (node (lf 125906229436579) (lf 8560262138234951729288) (lf 7315693613) (lf 105563585773596))) (node (node (node (lf 40134925950981) (lf 1695811) (lf 40134925950981) (lf 40134925950981)) (lf 16040583343) (lf 119311307415701) (lf 16846250171)) (node (lf 46730922074117) (lf 549471593488007194) (lf 139103322218701) (lf 3326223)) (node (lf 53330676293657) (lf 581699) (lf 1062977070777794724) (lf 3178861)) (node (lf 56628003282983) (lf 1925325) (lf 1067481769849749676) (lf 11274838056))) (node (node (node (lf 9887797121270329483268) (lf 13893173320) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4362477585) (lf 15101272265) (lf 16980484317)) (node (lf 1677885448) (lf 12953493677) (lf 17114603743) (lf 3309863)) (node (lf 2886000675) (lf 97926681115943859833552900) (lf 1071984270166769830) (lf 548871)) (node (lf 26391030824968) (lf 14027432133) (lf 7449976913) (lf 109962706092076)))) (node (node (node (node (lf 1597573) (lf 138550545711156) (lf 1597573) (lf 1597573)) (lf 1053944579064422562) (lf 6510223433) (lf 549504032302579762)) (node (node (lf 2214731785) (lf 125358553464916) (lf 2214731785) (lf 2214731785)) (lf 1466531) (lf 53332555817045) (lf 141304359002305)) (node (lf 144131132739452940) (lf 69823216705583) (lf 7181475939) (lf 3195211)) (node (lf 55528088969221) (lf 44535120437257) (lf 16040943787) (lf 647192))) (node (node (node (lf 13221568645) (lf 109964048269376) (lf 13221568645) (lf 13221568645)) (lf 4228259887) (lf 1744981) (lf 8523833451)) (node (lf 369322658980069395) (lf 1564839) (lf 105180088500219139439820828) (lf 3178761)) (node (lf 35736342749213) (lf 4362584112) (lf 59380406698052) (lf 3277149)) (node (lf 125906229469349) (lf 630851) (lf 68726792429645) (lf 10469629980))) (node (node (node (lf 40134926082057) (lf 14228676692) (lf 40134926082057) (lf 40134926082057)) (lf 35737416622121) (lf 990909030104334484) (lf 68727732019293)) (node (lf 46732801122309) (lf 12550824107) (lf 121510330736797) (lf 3195163)) (node (lf 87046201075363972919820304) (lf 1630403) (lf 531485236082262054) (lf 3309935)) (node (lf 127004935774371) (lf 1925315) (lf 8523735147) (lf 13892911144))) (node (node (node (lf 918820095555379332) (lf 126457259802696) (lf 918820095555379332) (lf 918820095555379332)) (lf 106114751766697) (lf 6376104027) (lf 572024230805094494)) (node (lf 17044376608787) (lf 16980123821) (lf 53332690051153) (lf 3309867)) (node (lf 15235063971) (lf 125908377215173) (lf 128108608430249) (lf 1695751)) (node (lf 8560118009301034123428) (lf 13758931085) (lf 7382859856) (lf 123156845821996)))) (node (node (node (node (lf 872488965) (lf 13087752250) (lf 872488965) (lf 872488965)) (lf 59926403964965) (lf 101553310987325458780586000) (lf 1859795)) (node (node (lf 5436088337) (lf 125359358771296) (lf 5436088337) (lf 5436088337)) (lf 3557179428) (lf 51133398294557) (lf 141304291885248)) (node (lf 10805813397) (lf 11732696719070832476190) (lf 106993846205060452603936802) (lf 3342667)) (node (lf 55528894275589) (lf 43985364631560) (lf 7315742821) (lf 15301640216))) (node (node (node (lf 13221798021) (lf 123158187999296) (lf 13221798021) (lf 13221798021)) (lf 4228243495) (lf 50583239802948) (lf 8255135803)) (node (lf 46730922074131) (lf 12953526441) (lf 139103322218715) (lf 3178765)) (node (lf 53330676293663) (lf 4362469408) (lf 128108474425541) (lf 3244383)) (node (lf 125905692565637) (lf 876623) (lf 110016824868412175078228012) (lf 125354795368476))) (node (node (node (lf 110510650499205) (lf 15302418532) (lf 110510650499205) (lf 110510650499205)) (lf 26941055115281) (lf 1827033) (lf 68727664902236)) (node (lf 117108525670533) (lf 12953542813) (lf 9298167940976811278492) (lf 3178785)) (node (lf 123708011454609) (lf 55530505183301) (lf 128108608643271) (lf 3219847)) (node (lf 15503515811) (lf 5436448837) (lf 8523735087) (lf 126455112319016))) (node (node (node (lf 647185) (lf 14228774996) (lf 647185) (lf 647185)) (lf 864788446912544912) (lf 6376087579) (lf 572022031244836926)) (node (lf 50031738707987) (lf 16980025501) (lf 53332622934048) (lf 3277119)) (node (lf 1351717) (lf 117111747289221) (lf 1925227) (lf 15435874311)) (node (lf 8560118009301034107016) (lf 663631) (lf 7382630448) (lf 139649520484396)))) (node (node (node (node (lf 1409392645) (lf 116560715481146) (lf 1409392645) (lf 1409392645)) (lf 486415151055323172) (lf 123709085524113) (lf 1040503)) (node (node (lf 11879456905) (lf 126459138850916) (lf 11879456905) (lf 11879456905)) (lf 3557064724) (lf 53332555767837) (lf 3187075)) (node (lf 2214846491) (lf 17114341567) (lf 15772475619) (lf 3293521)) (node (lf 99517145063587) (lf 128107668971721) (lf 59930565189677) (lf 92369446043676))) (node (node (node (lf 581639) (lf 139650862661696) (lf 581639) (lf 581639)) (lf 16040468655) (lf 119311307530437) (lf 16980598971)) (node (lf 15944596496389) (lf 279255615845777434) (lf 139103053766813) (lf 3211535)) (node (lf 35736342732817) (lf 12953526433) (lf 1062977070778040484) (lf 3162467)) (node (lf 8412526040113556504708) (lf 12175328519692063703106) (lf 139104127590605) (lf 94569274638376))) (node (node (node (lf 109960827576452) (lf 16913031292) (lf 109960827576452) (lf 109960827576452)) (lf 3288702993) (lf 1827015) (lf 16980599021)) (node (lf 116558702747780) (lf 16980074677) (lf 12913153249393756454942) (lf 3227941)) (node (lf 2617548835) (lf 55531042086981) (lf 131407143526567) (lf 11543085063)) (node (lf 26391030841380) (lf 6241755205) (lf 140203773452463) (lf 102266124582956))) (node (node (node (lf 647215) (lf 15302516836) (lf 647215) (lf 647215)) (lf 3557187619) (lf 16846135515) (lf 140204578824415)) (node (lf 10404369013426501148690) (lf 1135009372759752860) (lf 9445746397716005191888) (lf 3195205)) (node (lf 29140078338083) (lf 8412634141899923931268) (lf 7449960547) (lf 11274616856)) (node (lf 10994736874783114616866) (lf 1712335) (lf 974931) (lf 13087703092))))))
set_option maxRecDepth 524288 in
private def p2459269 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x282e5058a2d091a28cc3c04a2d945a291c5214a49891a1952523c48d05aa241452087a4941f283c34381d1148b18541584a43945a12343d38a41819a27ea51fc48d120928f60bb82969477189c3284a39920a204a51bc77f031a1e5a516c2ed145928d60648298946703244fd49cd81922732516c48d145a27ea518c26b04e20222517c08b11d928b60648786945328a40404a2b8a3215a20a5c081029628a635e87550dad289e2ee8684944b101c2e585f6929b033446146dd8eae1b723a6c94d01011b0e3a686c2944706343f84a2181921df250fc38708c110ce30484330a6528762ca85468a8306ac28c8540943712344fe4a19880a10042b34a1783a20ac250ac3030b9619c223ec47d08f611824bdc61f12f5284e18e80889423064c0c287d491f309cc47c4a0f8d121a1c20286150b1a0ac40e985e2941b0c9c0444a0b891a28262d58658940f1954502c605086d280e20785f8940324a4466494980b225224ffc601053127f6313865493f724a414c420b8b1e082a4fcc20502e927de02d81f493eb189c33949f38eaa1a7400547018ea61c024f8c56b0ac11ace3a986b293df148430e402b813a00ac02f49ed819a272e4e5829893d713444f4c429089d279e31689e5894a19524f1c0c101d51c5e38b83be93c306340f349df8852119422549dd8976122a4edc4c508d211424ecc0c901d5275e2898515116d275624e843893a7181421c49d1809e273e2078398939b0a6c4e5c60d08711bc60c688a284d309a43788080937f04f427e49bd8cb622ea4ddc0b112c9245613e80b1053122ee31c89bf113a222c31d886312e6225445d8613122a118c22549158c72218c4458973112a26ec4df889d0c7622ec48a8613137a11244dc8377022f045c06e49bd8c7225cc44a89bf137926ee31c89bb05d60bd441f89ab0fed1afe35f8080939302c407249bf8c7226fc40882eb05ee0bd441f87bd0fee271e12e89a4937f18e44e288a30f3a18fc4df8828938b18e4445863b10c625cc44a88bb122a18fc41486130c2216fc1ba844f0a8a02c415288c31021270e286854c937718e43ce86390c76218c445891512e6225445d89c3113a04ac4dd49c3827a051c4e0c7bd05e220fa4dfc27d13270a6414b80c10326264a4dec463113926ee23189b98c2614241f38448936f095419b49b583820ac24d9c963107d26c604087190eaa1af24b1c26312c526be17a87bd0fee26b609d89ab84ba0cda4d4c2b5134f074c15849a582820cda4d1c6090a6125ce31c897313430bac17b82f5107e1ef43fb825d12c5267e0618980933b103c27e47118e220efa4cdc13b066122c643188b093331434297499786b214d24cac1c103bd264e3fb82f90f792646064898f828e03924c2c49f1309263628685a70a61262e2998609087526261318336930f04f4072498586b210f24c1c3030561260609e897f809e03aa4bec193117925ce31c8973102125ee31088a692f318444bc49738c7e18e4414827d12e525e62b8853e92e725cc14c49778ada14fa4bac0c9087525ce064879c92e3230c414496f839a0ac24b6c3750a8925ae0c381e68e271cbc353c3bf0d4e1c4a4b4c61306d211942244967827603924b2c04f01cd22e6308851b117219a24b1c33702761e724b0c3730a85195e32b895f8c0614c24aec27d1199256e49f81b103e614fc2a183ed005e0df24acc40f072d255e28c83870ad615924aac56d03dd254e29886030ca51c362068415077e019438687550d6d251625d894492a3032414f469f812e077c0f3823701021af434f86d70e3205340278416929f020418b894d8d861d3437b494b8b46194a4a4c1b103e51b2600580d10d3a1d54364494786ea11224a2c42b089d250e28c836f128315ac2a1493f83620dec2a144e389c610b4230493d8a3614f249dc69f0e1a0efa49cc50d0a6124de20a85f8926b189c3294933872a024c1c84931819224be14c86778c1a10ea33ac6770bf619d2496c633058124ae30086070ce524a63038654924f1234227492586de14f2491c5d30bdd248628e853e8e1f1c3c1df491f835e0a9a48ec68d1237139c3434919870e203248bc4d10852112a48ac63b0c7a0f4a489c5190a7924462e0853e921f18841c387d6921b0fb41f58668921718e433442d18c8a0b42484c627120f16c432949058c5a1952481c6050ca924061b7854291ff143429948fd863e1a1211ec23d011123ee13681d103e923e6136808891ef0e1c2b248f5893e10f2367c7570d9d213e4278012902f205c00948f38d1a20da478c42d0c3923be291861c91db02041df86bf11d71d5c38748e986aa113221fc617087e150a473c4c508952396261844a91c7127c0a084f691c318fc30e48df8a3215b42b148dd84aa236e09d833691b310a430e48d78852118246ac5950ca5234e255865491a3020402a86bd0eaa1aba363c70b0d5b020435686c6919f129427b48cd830a0a5a465c193052d05460a880889193055c04448c786aa10ea462c18d052d230e13e82989183051c19848bf8016020435087570d7d1a9600586a38d4a1a8a45ec27d052d22ee25d84cd07a522e625b84c707a522de00583bf0d461d4c38848b5898619a2459c62d0ca51bc635e87550de1054e0a980889163067c0d68012879f0f3c00948af881a128c27e48ad86de1122455c25d065d) (ReplayFast.packedGroup 6 0x2d1e59384de967719ac27682eb0d312ce61a4834508752c7658e8b3b0192204459c868d10122d160a3898896772cec46188110d1a263c4044b4382660c1c1984b4195b61af437e8365167f010c0734b3d849e0c141974b3b91862ce6408868f0ff52cde5888adb12ca2c6259ac633162e039258ecb1d0612266c54b8a5d16671e8c598c2f90fb92cbe0998a98965b09840a18334965704cc0724b298d862a2a593c42308de10e2592c14501d110ce59180b7018e10cc3504b2395ee2c2258eca5d0ff61a4c58e80c305e21e8a590c423091e136c23c4b1f850605841634b1d90120bc44c387a2963701240734b198d7a1afc37e86a1084a10e421d83df06c92c5e09081230ce52c56514814e96270ff41fd866e96230d241a5860e88670a0c2194af58c66137457a443382fa1444219860e961f096455b8b0d8b3616b43874ab78bf217c42068ab6961718cc18785d70ce12c26584860d05060a1421d83610d412c265858af91612262a585c17d031e1a84212860f0a5610ea584c35f0e1d2c1e4b2882e96071f3c5814b058b4a1c42581c00f00221d0a580c30915812bfe12c8afd85ce1fd257dc5d30c4619ba38fc4170e3e1b9a57cc5970a1e14c257bc423091e10e257ac3110ce52bce06180e495e313a43414aef86d615ac29e4aed8186263a575c0c3093e2b1c08884f7084203b426c848a95d301040754a8f801e2a3a573c30913352b962f8830315c7172c3424ae1826a039256fc10702392b76158830315812a9e4198aa69523003c5484a23830a288a56dc03b01cd2b660c281f895af0c2c18686a895ab051c19b4ad38b7e16e4554c80515512b460c48530959f0a1c0f38177054e02c40734acd8b0a178a565c14702761ed2564c4eb08c12b1e061849f08712b160dc89609587003406f4ac18c662ac255fc0b1131d2af62b08565048a179255dc3550a652ae612c85a714052ade2e7870e956b14642fc85f70b2a172c29e856106aa2ace1c083909563188c2e9867082df05bc30e4a93801e2a4a557c4db09ba23b2556c049028a03aa0fcc04f03cd05a60fc851502d12a760078a9c9557109421c4aa98022003c3b44aa78022003c3d54aa58b4e265a551c28b0f912a8620688ec953f002c37781fe953b00443a04a9b8c2e118254cc26306692a5e12a832e952b00443c54a938022205a548c0110ea925660278958951f00444274a8d8a16183a545c73909bd2a260c48938950f09642fc4a8587f21b1c1c24a8383122632540c25d0bf129fe2a1853f07da0df253ec18903cd29ee2ee856094f312940a0811094ef1f343e388be94eb184c2254a7390a221e43b988be94e3094c2cc88ec94cf1ab439e49dd8a361872168c28d064a0b42431c2910799217e13f82810d49216e1f883ed089d215e30f897b03ae1d12429c5110c1d212e32c8653093212b431487109093184c22648438c36113a416c79f031a1eda3ffc34d089d1f964f986a50db61c442d781988d3f048434f43d38c7a27721c4c40107110e161fc838487070fe41c14385868e0e121c1c3470705004600883d2801f003c1e9401390a6004a3e4c85f00251e2e3c580128f5720b400947698ffe004a3abc85b00251d563d580128ea7215c009474590c6004a3a1c7c900251d063f280128e7f210c009473b9096004a398c84900251bee3b48012879b0f34009434f869e004a1a1c34300250d461a8801287870f0c009434d869a004a1a9c35300251aae37d86aa8dd31bec37446d58df61b52366c6fb0d991aee37d86ba8d6b1bec35a43bf8e760efa040c73b0101002e39d800a8e071cec381472b8e761cc238fc73b0e3d1c963a98724884f1d4c21346e58ea61b9236fc7530dbd1b2e3a986ca8e131d4c384470f8eae1c3a350c7570d411c9e3ab872a8dff1d5c37f46b98eae1ae238ac7550e291af63aa86bc8de71d5437946eb8eaa1baa28bc7430a2d1c963a085168e471d1428b47158e7e145a213c723084d1b1639384268d831c9421343bf8e2a0efa040c6c501011af635e80808d531b04040400b8d52002a355c6ab00151a7e1fb869e94c7146430e470d87ee1c324adc00f12b5275e1a589d691a300ec46849b9898226e245cc353117115062b6854093bb10ac4ee48fb856e23ea0e5c03d0395072601e81c8884f0d2421345178696145a1b2c34506c9176e1fe85da89c30fec27044df87f6137a1b3c34506cd0d8e1a2836280ab00ec02a40538076014a028c03b00a10e1601f8384870700fc1c1441787ee105a530c32514c50df61a6837c8bc710142f144eb880613aa1bfc34d06fd178620285e08bcb10142f24389869e0e22105c243041528963448a250a09293e5308a4f14cd29be2e98a6d8a1a153a535c9d30ca929a634884e70a05299e52087a5144328844614a4189562902527c2d5149d29961c385608d871b0c0404a638c8a1a2a530c2ed149d297e140827f03161a923a6c6710be2094433785f102520994189c74d0625297606488c291d7137c1df88eb0e691a86350800a94b70d641ca4a5989b21a2a11ec49d0ca1028e051823c94af12744fe4a558a3a05d2529c60b0a6129462738504949f1e1c0648a4d14961e9a526c0c9095627ea525c2e1148f230c409469d8016066434e87550db5290e24e8904945b14c4368c60b0535081e10381748d4703ec00586a30da1)) (q (ReplayFast.packedGroup 6 0x12409c80ea82cf059c4d180c901862d5c3d182f105f21fec5aa87dc95d718ec31e8aa89347187c3198b1316162c6c56d8b3516721afc356873d15d6268c596830914ba1fec17782f10fba1e8c12c8b0c9347039409e8a5d13452bae30f863316262cd456d8b0b16361ab439e86bf16722bac596830905d60bd45ab8b770fc22c3623c8b0d0e412cb65a386728e432b6c35687210d7e2ce431985f90be21be420b85cf12fe1c3c23c8b1495d7187c5858adb166a18cc5898b1b0d7e2ce457b80e5161e04f4397416792e6059c06480c3016e031c5968aeb05d60bd417b81dd0e5e2ddc3ad87a90f5e1a7c59e83370286038435f81e702f21a82596cb2f13471e8c1788b450ff5059e4b9816714ba268c575c8110cd229742ca8b790ff60bbc3ee82591659268e5a286690b2a2dec17782f114ba1e8c4d1813d15d62b4a4d1c80b0fba1e8c0c489a3158d2dee52e87fa96f316541318a5d0bf217c440484070b96141434284e506062a5c3ee85c50b7a2aa2596c5f10b9623f258ec3030d09059e4b9866905d60bd42ca8b770bf217c420385cb163a059c41f8a51106d059e5968166963b0bdc175897309da2c7441f81dd027a127c27b84d90d052dde12c82630fc12c765658336829f053c3c28b1d10262dbc5b987f896eb16542e08823145b06345164b7385de25440c287de96e3217c3884b6f85d6204a5b6c17d0a612c763c28b1d16da1fe40648b2d103620543b18263146a25441978b6984fe0a040c58b6896db1e1417a82f70fbe23743d24b698d4a2b5a596c04916592c76414868d10422d143c2414f829e2c745b44b6b8212037a5b4c78716ce1e0c4ae82ef0f012a563c8863b0c7a2a525b3c2eb0f0d2ade2fc8ab7082a1afa5b2c27d05852d8e0a08330963b2c745b0c30916bf098c1974b3b96922cea58ec78f0eb21e243ce868f0d1a1e1c3ca8263163a26943be8b5f05ee1e0c45e80bd019e2cf419b817b0d42052435f4b5f8f0e098c4d2877d11860bdc3c14b5d83be006c0f24b5b81aa1e2a5a8c6a10d4a1afc2e8871096970bdc3be4b1d860e04dc54c414f963a053c0618b4b16ae2d425acc1e701c20cd25abc72f03ba2d561848a9696a703840f34b5185ee1ed434687bc969f013c0f14b4d807603a25a5c0c3165f2d140eec2eb05ee1e9a0a7cb1d029e07740248aad161223cc596c14301d507760ee8b0902ce23ca584c68f0d262272479c8f3107d059e131869f02ce2b861fb83fd0bed1a7e1838b2e82cf098c59c869f07622d243068605084a03940b3832e8e8f17e437cc3d907ae10f20b3c13b15b60c1435f86cf01f60b1c07380430d4205840b381de8d3f1a7c56d898902762b8421186f9087a2cf4131857f131204ec56d86bd12ca1d1a570c13b04c62ce421c843b0df218dc23a832f04c615fc09d8293060a1af404086bf0db61b9c3a3804f06b207e40f2815f0d42072c0cd82850c1e0b1c2a582170be11d1e38c86fd06ca105c2fc85a70e5f0bd417b87a08df312c43978b3d0d851a7e56d82630c0217ec2ff8621087210ec5a4898902760cbc13183050d7a020439487470e9e12c41de84750bb60b1c2f885f70d3e14b410b85b683bb1be457081dc8df30b24295c147163d07764c781dc862b0d441a9861c83bb2c242ff8b49087610e431085fb0c0207742bf836106b609445a041dd965a0774128852a83bb2b6c35e8081150a1bf437c831503ba25641b241dd95f2165c16085810be207740734b2d95b62bdc59c870f12761afc37e899f06ca149c5964b3f84a208dc11d81df0a5a17c2596c2510bee17e411c852d03bd2c265708b0896470a0c42983649613263c5844b1f87ee0fec27d4b0995ee2ce416481fd04a214ac001870f0e4b103424d85f907c210f2001c99f00061814392499f84a2013c47ac40f03ca08e42fb472584a210e439285270bed1c9657b8b39169224ec37e843b04a215fc1b284390472077c29685f90a4f13cc07240038e6a094456d8af70006109427080e7165a010c293452b8ba217c42cd82eb05ea1f82293caf716721c5c49d86fd0daa2bdc59c86ab038607940ef804f02fa0d9447a80fb163d000e1288adb15ee2ce421d8b49000615fc293860f05061a944f987110dfa17442fb85f1081e165c1b2452784a214ac293457f8086009c0f3452b838605940ef400384a2001c00182850c1e149e293857f0af617c2293c25112761c4437e852b0bee17c4207852706c914ae12885d504721c9429581de85932224347883083fb2b6c57b8b390d7e07f4302863516921c3a0fecadb0d861ce435f86cf01021be437386bd0dfa2bdc59c8b23161207f43068283087210ec5638b49062a1a8401380fb0e1e010c0f180eb039613cc2e685ef0afa0b120fecadb16722c8c57b84e1165a1c3c59f86cf15b62bdc59c86a103fa0b244cf836511e90b2607d831505912cb6206849b09e92c260038003050a2cda0a7c61f0c662b6c59a814f06560c243398b2d164e2c225a4c43907be10ea59dc6a70e5e12c2594cb2716512c2630f8633162619ac58586990d8613b4545414f9636053a4f8c6e30395053e59d80e50c3e2cd43198b1315b62c2c36187390d7a1b5c35f814f05d6187c3198adb16722c4c23c8b0910722cd44f84479884603d424b8b2708f127c630f84df12ca19bc41785cb0ba620ec28c838713e1) (ReplayFast.packedGroup 6 0xd925cac2390462077a5c9c62d11a52e460da8544823f047c1614b8f8a1e14ba5c6c7110a221a925c5c75b0f5223b24d1c0c9102a1d8c14f8a3513f6062c0bd818d0c1a0a0425389f312ea1bf44d1469f8d2a1e1400188130d3e098c2d583370fbe04ec17987a49713095456a4b87849e2e16185832e97071c4438483828d3f1a5440f869f00052e0629081d70ac51a7e4098785103620543b182630be20a143298659066e0cbc314862b094e04cc11d88ec8d2b000c34a869f0f25262e1738780831f0d840c7898a8d3f1e3c3ac87890c5a1a7c3c188c3117a241432980bd019e05ec1f184950d56166438b469f8c5a1954255877d0ca616ac17987808d2b000c34f86950ee2213443a8807170209f4316895d11860a5c4828653016a03140bd83e300161a94377871108ea0b1c161823303fd2e0631685990ca52dfe0bd86a08d2b18b434a8a5d0ca619542d584ab16db1f7417687a28d2b297434a87fa96b31dcc42888ec961f050c19b469f80061a7c58788350c5a194c2d582e70fd92d4612485f0966f059430747138e2612ba587c62d0ca619542d584ab161e2c6e17482e70f412c3e3f082f30f4d2bfe2538afd8b521942528c1b9036a28960d3874092d70fdc1fd84f48e970d241a284368aff15fc1b2474787ee0ff42f747258a222db2390c5190ad614fa34fc2930d2a098c31688db0f66194c2d582f30fd91a56131862d12961a7c19b8143167a194c32a85ab0b52166424a8ae10ba2031c07081e503ce00f40af86a90dbe066a2e8cadb167223b2219c7e90ebe1f8c476427590fa21543ba88ec829f069c3a140038006053c3e141fd863e246a0a7c7d10efe1f640fe87c50fa2053c3bf41fd94ba1f0417a82f70f7e26b43cf418786120cc20a7c2eb14ba1f0207bc5cd0a99000e34a814f104e03dc001417d808625aa001c79b1126000c30f863302fa0c4457a8b170ce6226c07484d9009e140c233887082fb187c5858633110a05f440780c904fa0a6c58d818b02f6063459b417d82fa20f40618b7e82fb187c5858633107a221442e877916361afc17482e70f761fd423c82590e8e2c3c387859b0e41000e41e879b1126000c06480c31701000e449879b107a2d443cd889300061d2c57f883c8007224c3cd883d115210cc001874b113620f43cd888510ba1de4449817d05d20b9c3dd87f50272061c114831f144a09d40538a50830f1d1c35486bf0d7a1ab4380871916b2061c58a84790e1e166c2fc840714a1061e3a3897f01d6105c02185f906ca166c21d84230e1d05f6442885d0ef2061c57e40038e962bdc39288a9107a221442e877902fa07f400185d10be2166c57e4433863e28941248b51086528961a082b30e9510ce18f84331136139c51244338bfe10cc5638b81901e2dfe17487ba81ef053c07b889296fb050c3544b7b8a3a0d4a5bcc51d0a8903de3cd882714ba203c442885d0ef21a7c07b428580920a125acc6050c6a18dc5a487168d2b053c3cd8893104e1a545a88b4310792d4652e880f05d21eec061812d01c92d0609e8af28d2b29744078b41107a0ba417387bb0fea030c34a4b4194ba203c442885d0ef203de1318b3d11b60cdc3dd814305e61aa43fa80f7016e031c07086a51633079c0af81e49283072c0f2474b94ba203a219c0c9155a09f414d818d114205ec0c5888510ba1de4310874b133e10cc438474b8e962c6234ac77910ba22140c382590e8e250445486950c3e18cc5858b1b09da1af435687210dfa166c38b842308f210ec58a857f12fe0d924a0c2590e8e1de442e8885030e228441e866b0d22226c0fe8af7133e21c421980030b3617442f844338c4225044528177132a255a0c3c2590b4e06242f881f903be079c2988535047201242fe860306be1afc2198b7481ef096446d833702862cf434f86bd0d6e2d445aa80810e9e2d0437e86ad168a1d1c38b842301ee10ec0c389a28e8f16b43a34b5184b20ecc2cd81fb043e088c0c38064968309642d381890be224e457c85da80071c3c00149418bfe188421d88a506aa14644a041fd955a07f42ff8621169210ec5a0874b950a25622d2c0b701c9149e3a585da82fb05f40ef81c103870a1c159831f056105f6442885d0ef2063c0be81c30bf21054442885d0ef217c42fc840d16a2109405b852708710a160a180e8838716942cb852d0e2e1aac21280b7087503de31b83bd0762098c0fc81df03ce010c0248b790bee105c38e87190d7a0c140e18b590d4a0a1407b80ae96f308e404086a90e9e176c310854b038a183c14286a496eb17c42fc8239136326c420b4b1d910e004400787c8829f053c40f8793163a201c13e895d16e70a643f680c116af0be43d94b1d85d60bd417b88350fda23743d94a8f81820a6245cc8c5111d059e43b8a8e829f053c0b3878511722c743c1827d12ba0a643c080cd165f0be43be4b1d85d60bd43c38b550f012a5631e863b0f22003c54a48b98f3a25cc45c87970cd216542e0878104b225742f887830b960bac3c38b1d152d22e629288b90f0609f4596ca37052d22e617582f505ee1e1c3c0877d04aa26943ca8a970606246a0b3c14f02ce207459687f901922dcc14c8951102618340bb818d030a2d144ba88230fbe20841aa8b7511721512596c2eb05ea0bdc4098b7711b61e92586c25703cd268e4b283648273))) (q (q (ReplayFast.packedGroup 6 0x15b4652405f856e017a5d7c251184d2e663158bae850709f45474169850605a20fbc57103ed2c863188b2095df14645774a85807e2a125b6cb1b16d92c2606c8b9891e72c244794a7b8a3e29ea54ec7eb15392a4e40e8a92884b0cbc19b830502921aa207bc423084a1aac3858717070603da687c1ad054d0176050805c9a1b0dbc2264d0b881e0e42684c4b509820042683c35d032e14ca682c1d3118d32ce1398cb29a070d6421d4cff863233fa680c48d09e933fe14682b0999f23e40e9856f199e23da5c1c4db170525262b8894899fb0a3c3b44ccf8c32074c2b78cce97b715c429e49eb8b4e09342f8493d86de15c449e48fb81ae27aa463c56d17b509b62858609118e150a02fc8fb03a209b402f802d03dd017e041805f11f507ce04f805f03e50c8e14681d106460ac267dc0d70ed12f962248be5089526360c9898c930b030c4c24cf98822052427e4cf7993a312267ac411073133ce1ab835d116d33c6313866e99df1914192868499db17340fd858299d7067c0d687c899d30c9448d4ce78bf6194a672c0db0f15338e671861b054d338e0cf81ad06a13386157868a99a724fc1bd8cd30a36133c25e800e983330642264cdf8606335266ec40f19b704f425284fc84ef07bc04f827699b3074419382b099af05dc1534cd5851e25ba669c93f01ae330630b844e997332e46604cd18b5624d2667c2b103ea016c50945d98c460c2c2ec867083ef01640d881f6999b189c5584ccb833e06b43c54cc98b4624d2663c5cb0be9331641a825d0fd9330e41d825d0fe53306158828f0f9132fe1c383a6997b0d342244cbb89ba19ca537c62314dd32e60e687c8996f10142018682996b09743c04cb380b607da658c149065a0b040b0822b117d32be062804501d5239623188e4995b1394321868699570a3c1a7409f83de027c0f94ca9819a03043c94ca78c4e2792652c519036206841a7856495231ec45484c678ade319a478c64311e1328e00780dc9943274c3284c9f831a0a0405a829a993b18a42ce8652993710ec304852e9933124c26d84f6992f103c27a4b8d8a1e2e3264ac5d30a9d324e0608986991f1e1461cc4a5018227ea5f0c763102a206c5f08827191e060c0cb8c39053202e4352884b0b5e16743888c918932312a61cc6071252217c61c4c8f853e0a5c05c80cb0c0e09fc49486a51873194c24c84ad187132360c985b119170a5c644c6070ca52f863c28be11026030414f819305de1f7a643c49309b613d2368c44908960d5405886d10a6532164f986fd06c5320e2ef83210d09320624f89ec98ff02444a74c7d845e13f427b809902521aa263dc6e50d5131e6118822d0a9d2f865f089670f0931de09d878487270e141c94c758c162312639c183032e217c3508c7181720a62637c2970c1614ca636c1830d4931ae0c6853498d32f0c30e4c67870e159a049c091012617e25dacbb50ca53196234869498c7182c2a74c6182fe30fa62fc15f052d275631485a10ca5240e24e890313a929c613385a914e1317624884a10e1d30a62468c28988b0a64622865498b705dc2a14c59828e315e24e84f698ab03644734c538b4614ba628c0b7018e1a82627c49511d9038e05880e2989b1244625c62b0ca9312632a865307c612443884c47829223b2605c26118153116058848d0895310e14f82971883031442f4c3f8d7e1aa4350885f016a0a6261eca53052d2fee2d18bfa987712745194c398b3a1c4261bc1e5050a0cdc19782370266253a61ac5a30a6130ce0c681de986305dc14f4c2f86de250c2288c2d82ee02c414f4c2b86160c344764c2986aa113a613c5d50bed308e2cc8c22984b094c53888ed184718a43294c218bae173c4764c1f881e248a60ec13d119d27fe06489fe94bf0a6452f829e982b30543ef49c38c46174c4e14c1b850a2b5a60cc3550a5d305e24e8658982b06940db88169827103c27d4bf997f214f2603c62f180d304638587090d5a2b5c2eb8674981f0c2c1298334960b165c5824c0d870a0e42605c149066d30262148448980f18c44764c0580820e5a601c51f0c39300625d844a97ff18c43374aa1882a2a825fec0c113012fee0c6893897f300dc1be4bf786ca1c16355870497eb103c2fb4bf38b4e17c25f8c0c1053d2fbe02780e897db09640fc4bc786b22f1a5f5c193053d2f1e0648bc697d311944564be785ee037a5f2c03506a52f5e40e84bb17ad2f8e0d6819f102d2f86060878497bf06940db83ce97bb20742dc85bf15252f6e28c856497b30ad41534bd7899a2a4a5eac46508992f4e1bd834c97a304dc1984bcf8bfe10942a886a1179b1c1c1c14bcb804e25d25e4c19705352f1e0c686d1031a14ca363c54f0a9a071c3638382978b11242258b9f806a0dfa2cfc59f173d2f0e147834c97830d8c37f86b0977f0dbc5dd8542977b139c46b4bbb8c2e11325dcc2e90f492ede2d18ba706b22ed6301852e9767168c32c4bb18a5e182421b4baf892a19525d6c5ab0ca528960dc8a2497571ee406a87569753098c46d4ba78b4608f25d2c4ab13f92d6624e8654934721e45ac469f8372069c1a6469580061a5440f87850d3e268c3fc469f8d2a1e1440f80030d3e0ba43d28ba381862e862558a6a973f143c5684b9d870a0e5a08fc307023e0cc25cdc46f13e92e6606a884e90a70a0c4294b978e0a) (ReplayFast.packedGroup 6 0xfd440e83ff10660f0444382e505c61ec43f5825d08020cda201c14113390fd61fa830307fe20cc1e08403110d0fd61fa83ff10660cc43c881471abe21ea200c13b0f210fd61ff88330782221c43b83f511561fac17182f9103a25343d843f58782221c18184010782221c423876f07ea0c24185830d103a0b8c17287eb0f620974066833705320a7c09f81630502064445f487f86aa0e92433ca3512a218340b1843b004e30fc3e7c267161d160e2e785828e770524280c267066d10161818403861210066ba888a87ff1e441e0888705d620141e0888705b20bc440e82830f610f2e0428401080a074c15886190ad10f0620183cb07fe222c1e08d831065100e201887b07fe222c1e088330f62279c6c143cb878220cc31683cb0ca5100e1ff888b078220cc34883ff11160f046a9883287ff0f044198403100a0ba41ff8ba50f61100e201861f078220cc042850104f6182c13e881d06320ac40e081d3192a220a280c791146a0ffa201c3c110660adc04243ff90ee332443f83c1106610042018d5f11ae21ec2328ca710ce1ec420785011106248c1e5c5ab1ad9021604287ce87930b0c197811f0caa11d461243c187fe0f2c1e483c10e762a4c16d87eb0b56353239dc3ff057a286443f8287010a1f3c15a81af054e0f241e583c11a5a07346a58a910e76036c5c988769a5b0a1c04287cf056a06bc1538087079634b417980d5041a295439d4d2d8f220a1c04287cf056a06bc15380b107920f2c1e08967152128666aa894a87ff0ffc40e862d1432252c43f4a199432220c280c0850a021f3a50ccd2d10fe286440283ff103a09f4316832b0c9a02143e78403080a188432985950b5216642d587eb0356047c46182970caa008c6a48303060a1a2c30889790a8a219c1aa8d63066e358434d86889ac3211c3b783f51ac223b404b808f0731358e2d58085108e1dbc1fa826714e21afc23886dd1ab3183c28a81989a9320141ff881d04fa18b408f88470ede0fd4161832f08ea29c2696c3ff103a311e316894a94330ffc40e8b0111150ffe6b7888b188e0c34185888b1432220c49a888b0b5216641ff8627108e1dbc1fa8afb066e19542378a7098cb124453843ff91160cac423876f07ea04ac1ff887b029223b424889fc988f35bc44586271562220c50cc0850f9e10040e988c7199221fa280c1d30ada28621ffc88b0c9a0ffc20186971436141213cc5a91a39083e2d48658810b02146b98832810b0f246a48d2d0c9a0f2c62382bd0c9602140ed8087065609e413186111aaa0ffc20184050ca616542d185ab10fe1fac19783370caa358c29f8545060604ac24686890d36140463285731ab2075c39d820f0062089a623c263065635246968d550c9a211c3b783f507fe100c1e08cf311161a5c32985a90b320cbc19b8b870caa0c34095848d0a0a21ec2488c469a9335cc41982631a5a355432683c907960ffc20183c1080a361c3f58d7f1526298434b83370caa04ac246850505c235226bfcd731066100c2028b5f16c20c0c6bf4d7d86062d7a6b9cd2d1aaa35f44028d870fd634b4423876f07ea0f241e583c105aa0bb440e8a9104fa36242d48599118635cc14b4d898ca634b26c3cbad1a5935f66968d5505ce35f26c2c5a9095a19626c1c3cb07920f045498403080a33cc18d868a9b0308cc54f4d7f8d16222a6a6c403080a24d46a64d7d975a1faa696cd2d1066221c6be881d05d60bbc402895d0fd535f6696883305b2221a6bdc18d1af331d42984d2d910e2d7c1818d751a5a222a0c7c18f053d34b61e583c907820c245498263108e1dbc1fa82df05ca0b8c4028a910fd6061419b829f119a04fc6964d778c5e18c41ed88ea98f731ec0e54d758806101431c868a9ae7324405c8d190e2135c60d381b906a135be201840514c135b617687ea9ad70a5c6118c49016a34624f8c6a10bae27c26b4c13d13c5359e62886be9acb061414f4d63836e069439d4d61892a21dc6afc4010806118c46b4d5d8af2137c3374d5b828e1e426acc401080a18442b44d57818a0a7a6a9c403080a354a6aac3c90796100c1e084050c5a189c6a68a929aa70c7c3444d5184b623b26a7c303065d3536530888a9a97035439d4d4990f612945484d47911e03243cb4d4582560cd26a1c89f031a20326a0c0c901c934fe312865293f3073c4fc4d3d84c61f024b6c1a50b8625b269dc2630fa534e62dd85c3002134de558880c9a6b168c29a4d3386e2035c2264d318a7a34be01b834c9a5b2b5c0c7c0cb10bd031e063818e955702dc55545e78c62136c33785e709e91c3635089f084431c341104d2b86f6210a10bc27d058e0a5c10b86529a530d6464d4d27893a10f2692c673047619ba691c6110d0d34860c687e49a3f16bc68ec4a10cb1310614f8297188233da68dc2b102ea09041944d19831605ec3524d178d6a1c2a514ca290299345660984d914c127e61488521033a27e2689c6170a79344645d84bb0cd12dd601e8b74979f0d245e74b83868e2e0a472c42911c933ce32286410c862a4a3a6cb130e9930961338c2496eb2b845ba4b2987f62ca25e7c609179d31f658f8c7c999f0d146794c2187fa3082550c3f7154111e631b8478955f0fec5574ca5856e333a5c1c3fb17052f9630b8be4990b0d146424b8b8f5e2e2a53bc75d14ed256e4a4895a984f)) (q (ReplayFast.packedGroup 6 0x20626d8ca911b5f177447e4dad8c02242c2e08299119a03043d0481d8c420a4c6d6889908522fa425d881c9b5b18846d68c930f7136b61b786010a32250c2b58177124a0a6c2dc85bf016203044a28a909b57188408482f11136229418f85191b3610a430e8871051e1f24207837b01ae113c24683f50bba1a2c26c84f49b4f187c300889d112a369c4de8dab118a228a6d5c61f115230e43de8895085225ec2928d9b10e6360e02786210bf6103c4cf895907320e141aa87070dfe2ab405880c5089e0d9c24683e10ca12ab65568d8312fd369e30f889d055a369c4548c390f7a10a44bd89e31146146430e828d051e20a43a28da9920a0dec06b848d13d1278e2fe89e29b4f187c6d588a3031a25ec6d3887303f209646d44dab8c3e25ec21485190c3a0a34414895d1b530bbc3fb4da788520f0423283870c3a2b2414784bb121a1d124aac3750b86151a156c60112aa0ab4378ca350fa10ab64aa82ad0de2118c14981170fb236962148d4c960f187447886410021255615686f11b4a255441a80c9160e119c273862110760e1c230861712aa20d40648847107215ac043495589ce188441d846311ae0e041c3882f009e259405880c10f4e13144aa8394822f1a3408b4a1f88ce287a08bc4e70852118c26188e5121a045c2814da58c4218041318ae116be0cdc14c8285052e0484070817b03ca29ce01e823718f50ab630082ad14e6368e51a888c94e70ab46c482ad168a35ba156c5fb055a29cc3ec87d31b46252c3ea4c41988231b467b4da3885218843eb87c5028e1d743e387cd0de217ec30085191b2a1f0c19b811f0caa12842488c2494e718045398da3118a20e26d1ca730c022d146d0c8c5112d367e30088c5114136762328d4c94e7188415686f10bf618046ce8837113214642148d9510420a6406280b5023e0a1459e829702f629ca6cec6210de218045a2883110561d9441e883b0a3210a46ca8813120a230c14b84a1092202d468c8c230e2136563228d949b3710a41b7856b08ca0e1c1d383a11a6601726ccc0110e7d365e3d6828f0e7e0dec06b844e9b2b0a3430e4d9397d236462268a77891a02c44fd47b18bf615ac28c88d512490ab63788639055a1ec43e287d30f96051c6c887d5028e32bc60981470c020cdc14c8331052e1cec12980b50252060c53b4d91885218843eb86010a321874147874306f62674487c48d10d70a64058844e8f631ec4310883b168a22623d8c2ad0de21ec44878897106e21ac0c68d3b03f1243e37882ad0f622d1441c882f031a07e44238b77018223ee17c87a68f6318e428c890f106e21ac02784290c3a0a3c009837b0f6223ec3da490f8a3218e45a284290c3a0a3414788130f560dec14188fb0f4d0ab63788293055a1f143e98621121e051c3eb842908ca1184274881d1b190ab6149842908ca1884156883b1132364444f8d43110e211c26880c10f7136460a3846508520dbc4e4844c855b1bc42328429052618041c388d709d220741568d91112e063444384d10f6a030414d42ad8c7220e40c68887099a2a9c2ee851f0ad20ab430e4d91828e363621485fd01ca02c40608917089a1edc4168aba903b0e1c232842906de2fa42b5844d099a134453d8b9e8de3187c30087db1b1e187c6c6842908c61bc46a688a88de3187c231842912f6130c4728c09121a02c44de8bc30c3a207428c86f09b1f28d444a4d8d8c3e20fc44e81471b1a363c30f897b08ca22540648847114615ac28c80869b1b187c41f889d028e36346c7cbef10e5363630f883f113a051c6c68d411129363630f897b070e10a446b8ac908f622b4451818d110d2f1e3ec8bc710e1362e2fd894a978f22845e388929b1327fc41a4d87831a21da6c1c135150935fe00780129aeb223426587b29ae727fc4344d6f93fe1f426b6c1ab0fe5358e6968c3e9ac30c0c1984d5f8a3206ac2a14d5b91262d5c3f64d55899a2a9a6a9c18d142220b417c88a09a9b17ec3008c44944721bc3dc80c112fd28465088a230f7d352e26c8c129a93185c22085449a7313f423784e09a5b04a46094d098c2206ac29f859519cd334e2c88174996f17ec4f24ca5898a328e2148be8810b02146524c5b810a34e261ac0851a112e7e0428ca295a302146694151810a0542007c085001d28c60428a30802302140084a13810a284a051c085014528360428a0c919302144644089810a02220a9c08502a5286602c836d197d278e0c68c348757015c1b6841b075525561aa8450929b309c4aa41f38ada07ca486c449006a112a47cc08511f107d6224844b121a2e7a0f9c519184e256c0f940a78142029c0fa492391861f0a45fc4830c39222e1aa89e8910f180422580b10535220e05a86aa90f7061412c81e690ef180414b48478c0220ce0c6829a903b180414d480586e6244a3f5c5fd0b4e2b423d8c13b13c51e461e884bb07e91dbe30e8449089600d45e1440586de11421ffc4f707b213ea1fac8930f76133c25e8b1c8797134425d84cd15210f062908617070e119446b8ac908f62f92043c5ff0c0203244ba829b06aa316a042c3ff07ea20141e08887010a0b7c40e40859066021415a83c1110e0bd43f5825d057a021c202888b0c7232dc346876e810f207441980870cd62c0419483cb11051dbe6ad887a880b0f044438405066510060a389aa87eb) (q (ReplayFast.packedGroup 6 0x10a404381510c02264c44d8639053203043da8297133e225c0c982f90fdd267e0e9856d0a32231c5688cab0c392076266881c9327051c04386011326267c14c8337016203140608331052e2d34534822f028e2c7c42e88a110e2099c0c18d6294d3051c534848d09a213f420787ac94d305440ed861f13d221b61aa822f028e2c7c5a6826710da04a4361873909c211bc074899d11a121b62fe8c1309f621b42f6852e933f05440e98465070e15bc2b28a7b0a422f9407280c10de1264e0a881d3010e15b428c893f0ac620cc2ee80e511e202c40608d8d0de227a247bc61d1067074c65588c68de310bc1e583f48b1b0d544a242ad93fe2252043c61f010e228c2fd894b05590f061e088f6855b187c454861f010e228c30f8601132507f617c87f6810f187c0a8897b0ada14640fe8087112907f630f842912f614640a881d3118e15b449f8cab0c3a271445485630b1a34241a78c2702ea150c1218d8d0c9208320a8c61f0c020ab40a887db0c421f5c18f81fd0d22139c656891b108e1a2458185df119226e437841fd82a207f44ff87d11066362c3ea483382a2187c3ed86210fae14643e981fd18721e7c2148d9b1b2a1f0c0fe81510f961f4c31087c70f9a1804207829901622414611848d09421244388880593d21c241aa8c0c83fb054415687d903fa1f54178879f05b20a0c5f041fd82a20ab430f87db0c421f5c3ec868f108e0c7c31c868709d22c0c6d98d6e82a30ab40a8880503fa20cc4cf831f0656282c34885fb195a139c48d864113c6288e4a5888e93c713042318c35001e0d3c46b499f855a20cc18f82ad02a220cc34881fd100a17ec310899f09ce246c34486451296288c44f499f8d2232b414984e71236118c344864114d229d40aa8b9f0c26139c34884631372278c2ef88c8908f19046d7483383fa054430f88a3108e20cc2628d7f0f79211e30f81fd1146225406488469067118c0c688470bfa02c455d845083fb0ab4419831f106607f432186410c8a184c4028151055a0cac149899f14162ab440f816709920a0c3d94aad898213142318d8d173e11324cfc2ad02a220cc0fe86430c821914310899f01922ab44618824955b287c34884e70d12288e2ef88c90d29267e50f869109ce1a2444881670bbe267c4648504943f118c6c68c0883fb0ab40a881fd1065278e23084ff08320e22419c1511066184c30f86011b1e187c50f89e30f79287e3008a8e93c7118c65288e7137621ca419c8051066054242bc957083e076404448338c3e18046c7861f12f6146421484630c3a0a3c3a2837b1b222432402c151055a201442b86910c4220cc452831f09ce246c65686890c2619042ef8b1d119226e450f8bc69373118c4dc4857855a0544402861f0c0222a4451818d10ae2254443c0c90535215e261842908c6221a402c601100a28d442b499f883a022243dc4c71b59215e0fe86130c7219043218893163a363423184c1089107f634881fc900b187c454880510e6013c177887b0fed20164bd85190ad6255c1c38abd10ae16e4402476f898610a4231876e90671a4431c81fc903b003c008801282a327fc0a847b1830a2fb20a8c2ad1b4e054431c86450f6222344498c390f66207c4ae82ed0fd91ec66d381510c72188440e88330f6234cc6d381510c722074322882705061eea419ca2311491ec66d381510c82190c6c6881d0c8a18e441987b10f6a0a0c41047b18f62267a419c89b0f7635a4020804f10e215ac2328cbe903b20746d381510c022ab46d086130c2236744f18832955b20746d381510c72367a40ecda702a2190c32086450c7218846c6881d114a249c412481d9b4e054432086431b1a191431c86130c222074556892710412ab66cd899f8a4a184c3088832924f184c46189050162249a45cc00f037520ce31085fb0c02360c3b5884110ca35ac4cf481d9b1a04244138b1d07ea113c06b87c912da25743fa41518c0220744468151151e1eca0a8c60111720ab431088910bf61494178889302a221a4027840f106625641cc80c5070a1c1c37f836707c21284328415192ae07640a882d7103e28fc34a4a23913230e43dc481d903a288c5568d338bf634cc61c89e30f6d2ab6511881d0bf62ab4699c94b112d2ab6511881d0c422ab44f1889e955b207451189e308522ab46c1886c955b278c21484651a661d4c14789ee944720746d38621155a288c44c87b50a3210a40608d951b2f230c4104a238c4230e43dc85190f62288a556c81d1b4e188455688990a3210a430e8d95051e20846d480129b1b0dec1ba8d8780220d32556c81d0a4a188455684291b0636744374aad903a04246d385191b36288e29284291b0618746ca8d97147e20624cfc8c3106620644c0c4291b2920ce4cf8aad12b120766d3881d1b3e0ab430082f113021ed444b80c11065260615682f11446361c0608847130221b26c3cd870f6d288e15682f10c42288c44f87b91aff03044234d538022003c3ab4a2388ca0e1c46b84e9055a0bc4214868f1b1a04f46d88d530f6e1334368481d9b4e0ab43008dab103a2a3c3dd481d8c420ab46bf881d144535fe3478db311321464214831f11fa187434385dd051e13a46bf4a2394460ab26d9c4cd1b5b16fc4854a238d1e18842148dad099a12ec6d987b9027a288a6d9c5191b6203044c082831b2a) (ReplayFast.packedGroup 6 0x23a41aa844f128a26e6266885691d30e441cc83851a2e0142464c4290bba1dbc345838108aa23a41c846d9978e1b645bf8b2d0d22021c18f8cad0d22211c18f832b03b61e6c42b84e712361a2432285df119226e43c98a0b0d2930d63fa82ed0f752cb65e381db010e18043cd8c41165a21b604387950bf630d40438b7f0c8a1e14321864110d931060438bc70f361e542fd894b0f2e301461acb590f25301628c80870bf61804214861d051e0a643c580b106f629242274bc78db2021c30082ef119a1e0242bc00f00221e2a36ccb7f010e17ec30086d910ae118c3c787890eb21e1c3c98bc7180a1e6a5e3c6390d1a35f448d4857810e1e1c5e38856980b0a6405e82970caa346424a8a74978f30140ed808705260aec3ca879b178e021c3ac87890f1e14645bf85fb0c0210a46ca8785023e2cf432986550b3216a4248873b11d9215e0ed808710ad301604386010f2a23343c0826305f22e764d2877c946f1904321801092f7177c193868a90ef00f463d46d9810e1b640ed8857946e21da36cc08703b60a4c15d8787180a10bc5ce84ed010e1d643c486210c02215c3c6829913122d7c4bd8ca902421c1c36c8385029a025c026839690af0e1c2b5895710ae07640eb83a90112015c3c54c05810e1e1c0ed829305761e4c043842905262dfc5ce81171a9a1e6a5f4c5bb0a892e760438795173a2f1e3c980870eb21e243c78b7f04c626943be8bc70f0a0c9414682b10382077c0c28be585c21e025e3c5fb0c02047c59e873b12f61afa5cec08708521e543008263134a0a643be80b11a9a245c3cd4b7f8c3e021c3ce4a278c82289a5b9c64309d21a2a578c37b036e151255ec40707312aee3218af0922306ac4884aad8bf62d6254dc5c10a8929d62fd8c2315fe1c42534c6431b19288e0eb8564932727746c6497b8c020a6414b8023017a2dfa4adc13719610ab61318bf4837f15b44ad41518c7618f46c6408782a206fc15680870d22264c15681bf12f6021a4ffc2b703a602142b68c2700be027c044499389ce0c7c15b86870d1218543208cd90bc525ee348815109ce074c18f82b7148a1a1a156c601055a18844ff82ad037e25ec3108293022e22944c98d8b113d264e1568621037e25ec2738151052618044c989ff946a22424c9c4630852235c1c4836f194a15c45f4844d098212d406e8b9f0a3624fa156c601055a27fc4c98a23146a20d2511c15103a606fc30084e7147a29a4511815103a6231c1c081510ada18046b98299052e339c0bb85950a8e0d541ca839101c217b419b4a69946a224a511cd8b1a8e0a624c9c2ad1326288a50fc42908c6139c46b893f11ee287c1a74a23837e180414c842908c602c406088e70f75278e25a89e2943f190c61a8a1e93ff0ab430f86011152363c4c9c1bf08c63692156c2ad13260c0c51189ff14d1225e0e9889694d3180441a829901821ecc45582f90fd928f6233856f070e2a6c2b24a23837e0a4c08b4993837e1a3431c891a8edf177428f8568855b187c4de861f037e1dbc15648978ada146461385428edf1dbc30c84c308c610a430e88498a422f920dfc1bf0c42264c42481bf02a218040e982b7144628d42fd8893112e252c0f9888e944705440e9808710920c7c15b82b10c2a18043478c8311f202241a0809d147a07b2424c1bf0c02368c31081bf1092264e4ff8890909306fc0a885fb03a621246c4814713fe224c43a884d0ee2225c434898f018a02d4620888f0ada231c1c08401081e1fb419b81ab049230140f8489792ae288a424c601146a06fc300883508022dca402c0c101c906fe2fd8849037e1884402889f112e252c45248978c42264a402c1bf0c42212444c8993114a225c437888110b217ec300840f053202c432a8c23091a201462449938c020bc454787b883eb16e42a241bf9092021c0a88293037e074c33f82b703e6056c0fa889a837f212404381bf03eb05442fd860103a60c7c15b82b111f20a6414b8655016205dc24681ed108600bc5e141bf82a2021c42489930a920a4c30081d3063e19fc15b8cd511f2056c42e87790f9221c44508015081e0a6405a829702ee060c0f686ab00821c2c5ce415b856e074c18f88f90562185466a867f08521a3c17882ef108e1a1c1a0815b09d2115c04e81f503da133400781be932715b428c893f03a60c7c15b883305612126043815103b617f42fd86010c42264c424883110561d9441b883b085219fc4178a69107232346838299052e194c32a8c9d016a060c24887e494d3146447b8d950c82190c409886d9b1a249a424c9930c42212444c814710d9267e32089dc90db188444088590eee17ec4a5889f112e21b44374897885211941b78d9290db267419b84a10922309469683309093054404381d30852264c2fd88491296225c46384591a9921260a8867f0852076c30f85fb0c02051c4248299066e02c406283310caa1234436844e909305440e98429118e23dc320864301ca36340588459109119fe0e9842908ca0e1c2b78c6708c2159453d84e90cfe186429083151432003a4c9c99302a2188441d8429010e20f431c88f7107220dc3b2882b0c020a6405880c5018202d43d384d1122e0a5c227846503060d5441786ab081e1c2c60648f78ada146449f88f6932718844c988a51132051c07283370182330c17c87b89327))))) (q (q (q (ReplayFast.packedGroup 6 0x17c41ed85d90c0618bc318854f0e1e071c6d483368bb3174c13185f10bee0f6c5588afb0bb20c344d88b19050a359c5944c4f8c4e313c3e08ab119a20c246dd87c2989f174c31382631b622c4c558830b061a36bc57f85f10b320a1462789fc9b8f1e6c3bf85d30c4e35fc27682631b622c4c55885d911a617dc1868c7b066d37162e185bb155136a60998da89a9b0cbc198826704a635326e1c5bf153936660078d989b8318ec31e8a909b7f165449a4123824628a25bec13316f9250658c89409b7b17a41974dbb85b61efa6dcc345069614ba6dbc04f03c936d6013885e96d30a1451a8b6912a126c6024804f136136c601d803d03c901866118b70805301840ca804500512fce12e8bf299cf04fc6734daf868e0d2c2a64dad8f860b743cf414f835e053a6d5cb2f104e369e17a87de965f0b7c5974da38f0a0b6c3c04d899b1236760d4819f035a1d026c4c7bf036636726bfcd89065610bc4c888091afe226c3ca82f71b4e36aa6bfcd8906561e5421789911012369c6d187ef10a21dcc43c8d7f05ba20844fe84a7092a0cbc5a18d51849635426d3c3091b4e20826d5cacb066136a60a186be9b470bd41798da29243069c4904da785be0b746d1cd7f113536866d187ba9b3f0ad43ec4d89865610bc6c44d9d83461d0a6c4c9911b3a367c6d083091b12295c413898f0186369616e87ba9b4703543e44da1918236226cfca57101d36766d08d9f1b3a0bdc16f87b515ce208259dc13b15e5274e59d89d29b43367c6ce82f705be2bb40a381870f49367e6ce89911012051c198833706121fe4171825d0fb936764c88783196b32d41848d9185be1e1265ac2f5196a0cba4c8c9910f0e20dc41a8d91187620f26cdc2370a9d36464c888350f0e032452388371b22127c6c9c2e50f4d36463c38d8f8192272a6a8c9d51aa1109e42f84270c1d362e4ea8b709abb1cf46ae4d7f974a1ed25b8c9fb053212545b84d638e020d8a60dc73d09bd27fe28d853e9323358c4c88793111a1dc442688751126051c19b89ff04e2207c46089351afe086c17087ec9323358c4c8879510f221443b9889b01920a643138a330c1a09fc1408495094e0a7c4ba8935004e14b442f89f30e221b6c4ea85790332306c33849919322362652b879a9ae7074c46f4d639ac61e5443c88510ee622340648a5d10420a6414f860d12ea009c42f82e515960cc419b80eb01222b5a6b1cd631ad61b646b9879310ea051c4608271066e0c2c40f8d7f05ca1ecc060829901d609fc6c1c091003630fa6bfc14718862b5c04880e89ae732044c8877d0f1e09c417287849adf217c14b4d6b86920d1442689750f1135a61ef83e30a69358e3b889910eb128760bb8a1c995b184c3248647195935566b8844c955b0cdc43d8aac9a9b04bc63941f58a3607d2600c42b180131f62b6854298e71afc3548c73031d03fe27e8c7d0132063c36186bd0da61adc07f81110226032c1ee821900cd351e2d3840f150134ce1fe83fb0ce934b642f817f052d346e290829111c130162e98c049a2f19d4339863118412cc617b8b309a13166c5504ce784b60cd2661cb5d00a532fe0d381b90ead207625d881c9963184c31e8cad9b1a113a018c03106fd31ee04b8a2898e30a24470414f8372053a62ecc5d0d7d0e761ce83889883230c41482e11aca1fda602c54f0c062bea5e3c2e30fb92dfe25d8d5484e3230c13888bc965f0b6c3fa48c7918e21ee419887a918f2e1c44b8331118e0cda596c3e119092ab613086a8833b067451881ec94eb1a8437181c89447067c0d687aa943f06443524271804609f418486330586061c138832e8fff0d443ff49ff8f66329c449495b811e28a2499c25b066d23a62e08b7891932f8441148c784c22b5a44bc12f027e1aa243dcd19031d20ce1408c708db30c345e8418f831e0a5a33fc2b503a60a1c290819f1a3506fe2908a22805b00b401b83a4810f036c18a4059810e18843cc80870bf606fc3cb80590c03252c3cd4059810e01645bf82930c0218e4346811712360c943c288bd0532064c65482a9965e1e020dfc0870cfe074c02c8b7f09ce28f43c687890f1e1b6414985fb0c02231c1c081bf0f360aa43c98299019e195421a8495072a24cc53a837d8d660142154c1d311be17742b68519143d06fe0e988df0bba14642738a3d0c721a3408b88970d0e21ec1be8857037e0aa4478405980b2021c2fd879b106621b64a5879690670164043879b0f2a21b46028aad0f2519fe36c80870efd0e4e1ca893300a1056e30c81d3037e20ca02ccb7f0db2021c149877f00b21e1c17789ff010a1e043cb815b0f1a169c0c989970f25016604387950eb21e243c78b7f00b20c0c192878507261e4c2fd86010532033c05e832f0662256c14b4393810e2dfc02c83250f0a0c0c36c877f0f2a1d643c4878f0c7217f42fd8601085219fc47b878d0f2e0a64161832f06620a5c68382718156256a02cc0870db21dfc0e987950eb21e245bf86210c0223243c988e90f2e0a6406780bd0e760a5c0bb819303061e0435589f30e161abc02880590f1a0d64207839280b3074c1c38c670ade177c2b285210f16022402c827103e123a628c856d12ae24443c68781081e097455a48c9810e2dfc36c877f03a61e5431c86210bfa1804214867f11ee1e343cb8299081e02c439d8d071192) (ReplayFast.packedGroup 6 0x4ec01083f2843f30dc0278a5a804337b41968143026604ec15e812305ba1ea43ad85ab129e08cc5cc89d500ca1c5c35d802080cb129c6f740218446087c01080649be308ec2f84def8b6a19626f6c33704ba2e8c1f94deb8b46254a6f4cb990caa1964503874b0c520f843534de7894e0d7c503420f894e083a6f2c2dd0f41378e5898627110924ce56b8b7d12652fe65fc853e9bc334b46efc0cf1bbb064414f4d2d9a5a1a926edc61f16d1376609187929baf0d644974c758c3e35fc3c94533831a31d42994dd586de15c40d78543177e184428e80869ba724342248d8786d2361a6e8c5d317e5373e17087e29b9b0fcc3d1892b85c21f721f9c2dd05b61e82078c63301e2137449582c2823736341f9811b089d219e309863b0c7a219a6c5c18d117931866308c4286b70324498835b1b15372e49a89fd13aa0f8c3894dc98b6a168438b4dc78c8e27726dec6490c3936ee3248d8c9b6b144c2a6499180b226426d8cc431b4b346405a8a5e9aef07045374d67807e00ec1cb4d5f85c21fca6a2c449121a0d32699c25316f9098613086048a6f112429b861c98a3184c323864910cf3634224485385c61e12191c0d70f15066e37487508247048c6b3819b0192266c433419b9ace357c699819b0c9a048c21787fd10061d843fc86330c3e35fc55884ed101a2c2c33886731b4a2b9c2e587a310ce132c6a28d77026636a43568c510e7a074c46f880b0646214a6bbcd670661351669e8d450005359e6af8d3302460c3418583090ff220543b1881b0815357e699819b0246359c6af8867019235da6afc30d061636c4091861f01922b6c2178d6b146a357c2054db19a66066c6b38d7785ca1e8a6afc607162534ce0cd8d5f1ace34cc6b9c8ab0e5d34ce18482f70f49219e0918adb1672048c30f8da51a6635fc27689d310cd359e59d81229abf0b7c0cd4ced801e004418a419b8c3e066a091c61f024528f624f8402922315b448845d185ca0b8c3d041239afe13b451e8ced0ba21e14319878f0eb22c2c339809586620cbc04a812299db066c2e88b28805302fc01442178c5a085a31ac59b0c6923a60d288e881ff08bc07f40f78bfe03da4e9c62713a500a61ae802898f70fdc63d4b8d86962e3231ac63519d91a560ed8694943315bc50c4c7d8a3231f24b6c56d1abd207628e896c8f23130c40e43ef885e1e42018c3ef0061345e303829898232d7c3bf49118a3224422e8c19b147a17425e3c2df178d17463c78759065e0cc412e826704a604bc3c086a90ba20bd43c14a3d86121e140cd8a3d1651301605e8b7185020a62594c2e50ef928f65948a3c965700ec01e875d04c60792594ca330eb21e3c56b85d18eb21e2406682990ba219da52dc5f10bee0f6c20b4a3d86121e140cd82df0f0528ce1338605827e0cda2e8c18f1b6a0a620cdcd7f09da17443bc885d110a28cc0cd80c90c0a36944cd89d310cf2cac6b34605910a21743bc830b061a102e0648866833717440cd880e8647108c26f419b83361744519832316e222940e98b3b0f76301419a8133114a3694442885d0ef235fc51e86730cea345c60886050b962d241c28c6701c221c42058396947b2294442885d09da136451e887114b619c42f88d770bed296e45287790b96175c46f8a85165222840708a5a980b097417987f496e3066c2e88a3306462c04413832f04ba2cba191c1db1afe13b4181830906160c344138d9f0512269c45285d3110a21743bc8323056202240e0808b0a9e301436186bf0a2a1ce46288b46946717443cd48eb8a2a183a2e8c5d116d109ae13580888ba31744313842f11d6032414c8a330c1a129c589895115b635ac21d8c23004e2dc2475c19b0f12189c49a85a3061a23ac589875913fa12546118aff184a30ac19b80970bee172c3cc8d730f2d23ae4fe84951846189c57f8d7f09da174c6d78b1311d62bea2e8c5d116d136960a18267066917461848ba519a217443fc87a513630bcc3ef45d18ba236943fe87610c4e2bfc589830d13fa308c4d88495066e050c6154da58c4e2bfc6688b13061a0c2c4fe849505b6308c3af87e30866313e6128b0e96d3189c3388dbd0ca517462e886270eb21e243c78c4e8ba30c246688da30f05066e6bf84ed033617443ec877910ba221413188c716d20cd43cd80c90266050c6b389d38c5e18c44e94d678ce219cc2eb8b2893a718144e94b698ef2221442e8b690f3517460cd85d116be1d743e387cd0c4e313e4fe8aff092a0cbc1988b17184917462e8875d0f8e1f346278bcb8192018614c8a330c1a129c0308bcb12a1313e2e8877e9363189c3298a71092a27f22e8c30d0616189c4d880c9126a2c4c2cc85a914660a1424a85d09363098c186830b0c4e35fc2768935162616642d4833711a627f44ad849503ca00f463d85f70ba6250437187890e1d066e0cd87d904c626c4197880f0612209c5d48da493631e6c0cdc19b0f822e943cf8cd105e61efa2ecc05501d1066e0cd8263065e0c34185862715fe33445d4842f131227f461182850256123424a869517160b84219419b8efe189c2ec8d7f04c626c4589832f0a4a13b4186830b0c4e2bfc66888d304c60cdc4fe8c23092a256c0f281e71632072c37186dd0e1e00140cd495b8076256a4d8c62710d917666bf84ed1b8e313c3ec877910ba221413185d30bee)) (q (ReplayFast.packedGroup 6 0x5ac0b682b098b30a1c15982b093b30484074487f8852118c62a45f5815a183a105c9d90322310a082c00b0656224c43f869b00161fb42d5832b198a13b4426887509ce04144038c59103e0cdc4ea86530cb2298409d862b0b961c4c1ec85f4820b139c3f685ab050e0ad466c86530c5a207c1928a61135233542f1820b07a2041262cc9d50c5a085c48282830ca611d42da871290ff002c44987ed10fe1004446487f90fe315e40f8c4f8c5a2eb204dc04b01352f2e30d842b19d927fe2dd89fe978f12944ce41038212040a5dec1610d4909ae04f826b03dd2cee04382a69667118c27384ff0a0602940ac4b3199aa1d02597c347068a342c4204aed8e2218ac62449d990be2762555c42908c6139c65288f70712235a533c3d90e25276614c80b51a5925d62468ca292e7118c5de4971832e31b2495cc5b0a89246e4b2887090ff1914674410585a20b74082440b8c0e252a005cb3b10fe102c48d80c900160a64197827d04ba17443d2491b90fe102c17282f914ba002c495487f90fe1e8c205800b11562cc243fc40b001635ca205c91b10fe203c42e88850ef2002c1978253066204cc205487f9236002c217887f019228d4197860704fe0a044a88adb125e35ac329825d004e14b44f986db04c6066243fc8030ec21ff4005887e923b0c94158491b92361eec17989710fe9246e005891d05e60b74005892b12e21f8c3f4875f123525c600588aa925722ac3ef491d8f521d6c3d7887f86620cbc099887e9237002c1978b4310ff083c5cc8c248083010443f4021905204ec010406b89da1a62010c2e50f79002e010812300d62044444877b001604ec48d400b82460084064800b11521ef4172897080d70084091800b11520bdc59d87bc8043048c010897306062474010892b028e01ac0648acb053209f4172882092573504035491b8192048c495402180d60324005891b1186008248dc00b110a1de403580c90246246c44d814712570a6419b827d045e087c63f89d89237002c42e88850ef201ac064830309ce1a2c14c85cb0c1a09fc14089751692254410f8027081627cc1178df10dfa14b41b280e7071e17da327c41509f9138653384e08487163c12185e280d7048c035897306062474327880908022bb4599464f8606048c4b9891d0c9e0bdc56546f7884610e2327c303024625cc48e89890c9e176417b8aed0f3d193e143812312e60ad466a8315035a272415341698312077a045c179038a05a2035c08b057a002c181842f101e01ac3218641163a1bdc3ec864f13111bde14382b519aa33ac15380b112ce3682327c12b0276051c001835b8f76132444d406b8016203c0458307060a0af4181832b06b613b40a3869b00d61a121adc00b10ba22143bc8303085e226c273868b0b9601ac095813b02860cb46d487bb0d7a0bcc38c87f506b61f64001848d02fa2aac52d86a1009e2c621adc287056a33546d08ceb054d01ae14389890fb2367c4d48cd519b202242f187c919d6163c2c289ab066e1fd4124806b044d022e00580210606022c40787f9123a20242008bc68117002c01083030116209c48e8821028e0bd44d587de8117022c16f835a8bb326243e9435b8016226c2008b2e8117002c010830312361a3459782dd04ba236c3dd40218c721914413400b8016008409188110246032443088890ef60182005c00b011619141ad8c3b0192365a1adc021011618940058b591011022e005808b18761dcc42888791795022e010800b10121934181832b0d361a1c26c8c588017022c0648123085e0a644fd860704fa09fc14084a712a2087c56d8d6b125e194c013852d0d42002c4f986f50dc21bf418b836500fe08dc117835b1b6e066210fc12101c9022e01087fd0ec2200c04586450ff20c141838c4e811700843fe8761100613b418184e70d16172c04583371732308c107870f1b5200845cc88030ffa083c611870f0e360cdc09d87a30ec2048c03a8237060a1fe42ec821f0f8117662ec86030bf617c42a785950c9e168c2d5880d140e202c3ee83550a81176632985ab1255022e010822f04ba2e8c0458307090b37343fc408b80421ff43b08803189d01a65cc88b68043048c010848500d2189430a80210dee0c14183808b085e195424685d917c71a544d8c12b1311176659587cd0f8e313a045c2b519b22e8c611820f1732194c2d580890116176237bc02100d2189446987a51362194a034c021024601a4242c829060a0c1c091886111121dec6274069860601a43168305060e12145ac887910a21dcc6274485890a050c09d862d1732194c611820f0b56176637b8b8a890b0cdc31684e70d16172c5c98b990caa194c2538b4d0bb20fdc03b83b70f5e121437bc2f3086517661338c4f131217b435e8347000a0d1435783910bb101a6010881b00d220840a38ad5045e1bdc0948c568def127409183171bd21bda034c02100d237bc11d822f17c537ce34a87c297c70cdc09d87a50be226c62d589b080d30084181812117461e94273868b050e26243e189a9056a335466c80890bc62f8c40b8337135616142c780690492089c3ef4def8042205440d8763189d37b64ea8d51161e23b2627cb991846083c62788ec986f1a6c343402180420edc1da83ad00fe01f403b83fd07ee121416d8432890b09742d585f48447121408240219bda) (ReplayFast.packedGroup 6 0x2dc435588b70d8a15ee2bd860e923b095c41e87e1106e06143b28831105628042508491052e0a7c4ea827f050222dc062878684af1e1c12b80c9107a230c4098dfd1be9095e3c382bb04ae062c6ab42bb82f609fc14b4257906a1e1c2768df7107220f40848a4b0fc206146d0829f01620aec12b882e85770dbc4ed4257830a0a5c13d81db05260aec02c8765106220ac02781f903c6095c11681c1187e24744ec883f13fa2e6c6e54a4b91ce02c452548e78852118c4734dfd830a322a6c0c9050c5a09f46118b710ca616a43898475058e36041614b71816a2dc2034cc0500d137ee218860e991716ac6454df7831a20f46fb8da09bf3168c32b4df792a616c46fac2e10fc1361e13e8a3518ab18b413e8059120a327432983e30e2614a4599c4710c1d26be4098a43107925de28c89768b0727540328b990e2107ee31981fb0b0524b602c827d0c66183a368c4a51411160611a8023125a0b0c338858102c202ac54f4605984632446c288ed184a18121b4c3711b0d045e472836908d21b4408b88110162130c4d788a3115a185c59985b90b7e37c2599c36f186215124d7c8c310522fac6fb4369898603641b4868d05d62cca477c6170a46374a1b4c4690986036c3a286d108520a2c4de844906d223bc6f846d18162130c23484ed085622b46fa88f30d1a228c368881118aa26bc3ce46d191861b4441481931bef0b8c3fb4df5898611a421588ad121a0f441e289bd116a171c17a82f901b937c6008800f1bdf0d341a884488e070d8c38186e69bd3008c61f41c78baa071c2a94dbb8b8616ec5534db5830a077a592c04b1649368645e88129a930a5c14f8d4184fa03046c988129323264441f4d1d85ba1e9a674c61d19cf191c6dd4c7584ca09444764c2f8c5216743284ac98e021c721e0c3091bb50cce214861d05163512166c3331bb219ac1e0877f19ce31d43c183330f2a187c6ec866b0f1e1e243ac88c70efa1b646058b870d52297c058842908ca2b2446b891708f61e6c61782cd0f2d339e1c38332878315bc0e983c098eb1e5463a879b05ee0b7c3be878519b30c245b14c7586663764313894b0ca61e5c2ca85190ad62492199c3330f0633643cd82f50f0233643cd83330f061e5414382f718ea1df266cc3330f0627f466c8cd10f0133663ca84a505e61df263ac14116c626dc18189a90efd0cce3ca87890eb21e3c138878506661df463a8cd117c931d63ca87890eb21e3c138878506661df4172879a86671e543c487590f1e09c43c2878d0282329c5b183370f360b8c3c0833304b6063c56b4c5198a223625e9c12112b52d2e18882c3024e19ca48fc5f10bf2175463d46678efe0bbc175878112ba1e0a199c79b17a613b43c787890eb231d4199878303261e5c13887850c7e247c3cc8d0508ba23da199c79b0c3e2f4c3c787890eb2199c3cb819503022d2c0a082df0f0a0c243198af519ce0ccc12582130d520b1407986a4923f103c60f85d3043617da333c2eb0cd613b43c38c7505be1e143338ce5160219fc3cc46678cce247a4dcc4bb13712f4e3cd877f030a1e0c5e9878704aa2d544d28cc18f0a30de16e877c97a70614175878295bf275432c84a10e212b662e68db4947332441978331025e3092333c1a70516147451c86671a92198430e4a3988520a2c28e844f06ea2a5430e491f8f1606e41bd81f5128a215c2df84cd0fcb33042a2430f850e0ad448f42cd8f2a1e243ac8c8d061e1e043c282cd1252129451c42cd8eb21e241878785191a1e0464e878f052e0a640c6819703060b343158ad9116e1f9468e4ad9817228e6170877c859b33dc32982cd0d490c3e02c827d0c5a290c45e88c313ce194c0cb81830d920b3629485f484831f845bb8ad884130b341208208846b0c3c16082350ce121fe01980dc8d3f0a940588177053e1fea33ac3c507a2171a270c463181105a612c8168886719bc33a822f180d0dfe4ea8c48837b051c27b8129163e2d34270416f828e12944fe8ad5045e2d344f38c1d09fa2c7c0948099129d054e05980ea823316c44a9410790721f840c487c4806f036451c89e9050e041c06c82a70d3e03641438107054e00dc6978369050e041c06c82a7085205ba01bc0d9050e041c153803705e60bdc16e8a3905d200c41bf83c515be04640de816b064e054c219410785ee28e414380d9020e21fc28e842914d3113c4cf8a690c3921fe0838a3901b210a45e9844e820f21fc08344339b2e10cc61b8d970866095419b812b15bd041e21482dd14720364227844b08ca00c415a82e905e6365c08384338fea1efc66c8ce90865041e0838c378faa1f0c6b987d8820f365c6a0830304aa0cdc095811d08ae041c61b4d97907a1f8440988391ae716c44594d419a822a5c3bf88c10fa535063c088c10fdd041e321810699d332744ea87f088671e043f787f50fbe2d0c14284a109222cf42194a39885228e266cccd9113633a43fa4315850e0c5251cc4cf097a123414381091472267c67686f10c4a1952687c287056a343a51cc4d1098a036414382e9091a0b741798a3919b2226c3fa8d41054e33ac674cce90fb135066cf8ce997121e6a66cc6550c5a1f7c4118ca58b62196251cca39107905be51b816e98db250c0d381b9069d300e3208c028233036414382b5054e04640d6819f0ffd0f2631683c882d7))) (q (q (ReplayFast.packedGroup 6 0x37c4068757110221643bb829d06de113c3cc842110de209417087f30b56082c0d18ade90df016413e89050c5a22f425084911846183c1df81650a2d0a761be88a513da149406f880d11022164437840f1a861fcc170882504fa241431684a1184631243808709181a0d9c01280270539350e2d585f90bde0934293c1a3184624d432c84a10e1e149a5e3c141178d3176183830518ba2412539c253065a26746098491025223b21bec9ed11221d5c53987d71a860df422786171aae2a6e0d58a9a86fb037c4068d43107629cc4f6889111021ddc1aa836f10de103c1cc8d5705c60be441287b911862d8c1418307060a1cec065837d0d51355e41d87f308021e626a1cd4305e21ee26a9c2130bf1350e16c882501be2034141879894e729cc3dc8d331076336666c82ef0fe5336606f880d12ba32fe16c882494e70bc441d8a7317ab0be43f94a7384c6037c4068881136e22ac0c288cd0e7604dc0ef827f14e527b63cc800b1076037c40689ed0f722f54497c0cf125e009c14f4bd581be203444088590eee0bc41768c05114a1fcc5d5cd2d0b0527b624f80df13da2032098c49f026110ce61084330be12a1e11d85f6937f1474483c28f0c391d5e06f880d0eae245441247578162037c40687570fe6241c45289798b5625be6448298920f1e643ab87f308020b6441d422785220c64113475785c21ee405889870f31192e32587b88ea309f4163442780b2109a1bfc20b06fd1ad60628ddc8c9730e43cc457b86f60d4a299c6b50ea1068e31584910ca105f62d58a8682e309640be4131826213da0b5c49f137d037e0b888910a660ba417587b9114a12ac06f831f13fa229a06fc53301be0bac452828705660a9c0b58757035a068a06fc53301be0b4c41240df82e2224429980df17560bac5c988a481bf05c4299800d05d2037a0b8c5330af620940b882eb114915ee169853282e305c423188990a660ba44f387b882e315ec06d87570a6610a414382d305d60b9c1528825114a1fcc0b88c091ae6227c28e8b790c3a0fc423f85891aa505c629982eb114a0b4c41282e70fe605c41ba890682e315ec06d8757085214cc143864b114e0c7c6a18c5902e21872325c53305ce1fcc17588a505a620942bd82a501b61d5c0588799050e192c483cd73113d192e33584290a3a0dbc30e838910de235c4b284830fae192c0e68cd28af714cc1598287054e0b4c17582e7104a22943f9862d197e241c44f4533907615ec29945918b622ed22bdc57b10760a1c01b87b917aa1f5c15a8979054e02c42c8457b907614cc41d896f016215ec3dc85918f3204ec2c8492b8856110c495496f8f3225bc44c8cd911ca229266cc83b114e220442c87770782209416e87b9027627f419b8331192224d41f1822f061a37b416d87f292df20ec4b7879919b2229451783c10f720b7441241a383461f5a66cc83b12de0bdc3dc82df19b220924b7c8a71076355c448896f0fae00dc3dc8d33828226224b7cd57112200dc3dc883b12de22943cc8a2f82de2d8a4bcc19f035a1d5a4b7c2b51076355c44880370f720504143863912de338c1538d0f0c3a067c1a9496f8162164607287988347068c3f98119197e227a078c31101e115ee06c85339a6622420d1c1b303461d5a113c2b712dd01be29987d70c4a1844037882519ce194c2ca85ab1ada1512037c06f06ea249a037c27d0a661f5c02c86250c22220442c87771a86229c2bd89791aa615dc2c88653078216a42d5883b0fe62d2c11a81ab04de1514113837b05da1ee40378c91145d25e66a188a70af609f429987d700b21894309888110b21ddc236847f169608d44618297120a194c61180b102ee0f8c476844f12f20d5443784130732012c3cc4d438c8619046a9457b8c4a2352299c64d0a66189444088590eee194c32a848d07c615ec14b829f04fa09fc0588825195a2244067859900d115ee32685330c4a194c2ca81db0c2205dc29f85450af6209432486471aa60dac2b9457b8c22193429986250ca616540bb85450a7e05ec0c581db110221643bb843111220dbc2b94431918609f432a83e300b201a4218857a8a67229444f82931a8618943098533053e19541aa80b1086a123422788909aaf20ec699c00b0f3131fe305829894cf16ac61186530cb217e431584f314cd30a662d8b789257185c495835092b70cbc0ef81e7024208dc4ad4119831204625eac98902761e625cdc27d0c5a194c2d483c896d3220442c87770f9e0be43f988ab135604cc1728825117a230c182817f1bd1292e44088590eee030409d89db13360a6419b821f04fa08bc63f80ea93b704ec060899b05320cdc186830b04fe0a7c6c180ea895b220442c877713b61ee409d899b061a27f419b84ad093230924edc05916d20c244128cd11abd24764b88c428d8b2b5c1988d33065d095e48e883d0d8a20d412b87fb047a18b416e8812923b20f448e85ab0fc1247612b82f30ff51b1612b87fb0d8a0bcc3f046c5907a076c12b87fb01b210a448e86c504ae1fec06c89af86de2f5248ec42904ae1fec3c380d9107a20bc02782dd102618b432a848d089e0d541cc84f301d11b161088839020e16c432b8c290a69095e48e8257106e1b1441a82e1135d1b161708837107a204c6d0827d0c5a24140c5817b0ca61284248842f00b21d94418882b0f0e) (ReplayFast.packedGroup 6 0xbac44d4b0986f614e4634410d821a226c41b879516120bc43da4b0985062c223c8c7911ba525360e9894c984f16e449e4c038bca15a25f4c5bf03422de25eac28d06322f264d38d770561241e2908906975702c44a24b8d8a1a016410e8c73060a31e4197410d821a226a5c0c5cb02be05942a7410d821a1fbc17c87b505c620841418794843b0c1c0978330821b09744558337024204340c8817f043a1ed41728821060a08cc0a1879484671dcc4288879187e28a210ec13b0f290436090877310a221e445e829f052e208413f828105ca1ed4065813f021a1a8435f823304392b9612e8ae511552aae555883696d316e44854b0f8e36296a584c2d910412bbe12c8db4959b2aac4464abf80b2097419b88ab0242033409f88c30532253c3058ab58baa366a555c00b0f29285650a82b094f729ec12d8b0e842f18b43298905042e11d46e44a7b84fa0a5c0bf8299168637a4182824b065d28ae26e8b1709ed25de232846089c30c5417587aa862b1e2c009c4e10f92004c18a44e192ee1da400584e10026002c42787ff147e28aa4bbc9770026241451549778016213c24680130ffe02c44618a2a8e8b32745b88c8d1252195432c8297095a18ac0c18d20862b1d1419589770c720c52009c32b002625dc555800b14f6213a555c00b109e0d441a983c3079a0f3c1e58ae718e22a4a53dc7ff09c302c458489670ea9004e3e4800b109e0d344fe848d09c21ffc55f801294cb286c3ff4a2b8e8a0f3c1e183cd15260d441a98d9492ef1da432687ab0016213c4bb8a2b14c7230c40b4a2b8ed21eac1a883530e621bec1a18a2b13b636543a24a2b8c9a1eac005884f069a0f3c3788a2b09c2004a525c2590be128ae3d5800b109e19344c78977879e02c406086f10ffd1526313837e84871524121406192ee0182166c2cd00c1289e6368060943f300c0304a198a922b32424c84900c126a64d48060934f269c03049f99a0a0182488c91100c127be63e806093c7346c030439d8a920e7233fc67f00c1237e46f806082b7056c030497b92f601824b9ca2700c1211e42380608edf1dbc03048f791ee01824b6c96d00c106fe0df806092af2864030494d929a01820f9c1f300c1021604280609287152469b491393f20182453cc6700c122966138060913f320c030489994ca0182448c91300c1220657780608e431c8403048599702018241dca7b00c1209655a8060901b298c03047f3945601822a0c54100c11f5e4f780608f73250c030479992ae01820ecc1d900c1073e0e7806083af075c0304387870e01822adc55b00c1177e2ef80608bbb1774030455d8aba0182290c52100c1074e0e980608adb15b4030456f8ade01822b5c56b00c1178e2a485e28ad315a403045678ace01822b1c56300c115962b280608ac3158403045e18a9217822abc55700c115562aa80608abf157c03045598ab2018228fc51f00c1146628c8060871315241c445738a9215ca37bc4950ded1dde0da851b17d1195e49c80270a5d12b60628bc88337066c2ed44318c5a09f46eb8653019e0a5c0c1843085a30a6406780bd17550a762f885f9024208ec63d422384460b42037cc91184601ba06fc833112e287c0c740618f320a74448800b01be203403087d716d222946fe8a4f0fe50a76030829d0fad0c060c28bf0853b0a744528cd914950a7606f880d110221643bb8dfd18461fcc5c6882505c21ee4648806f9b0a21ec388406181be20343cc888110b21ddc5b488a500c2227c6f585a3032e060c32986030c5618a45b8852f0cb20f7c45b40618cae20ec5b488a501be2034030829d11321e6425688a700de06ac27389730712328c2b889ff13c501be41d80df101a0a7444c88a50f3212b4453806f15560c025c6c0df101a1e6413e862d171a0304062842f053a016444088590eee22f43298655184616a438984710c1e05946c04b698cae292e41d80df101a1e645258b690f71239e18488aa8caf239c32b80df101a1e6447382ed05061ee2473c06101be20343cc829d11321fcc5ea80b10182239c3dc4bd581be203414c80df101a181c13e882505b22eb44524b8d81be0a64406465785aa2092030c89100c222943cc800b1076037c40680c90cad01863cc80df101a032444088590eee0182465c639063e1a3c343429d853a1e622c0c6330b011d5e46581930b4e294a1bec41504ca17e214ec29d0f720df441d80df149620321bec37d114a037c406829d0f72030432bc29904fa32fa14ec37d114a0a7424680df101a13446c7889086fb0a74246837d1076051c46087cf066e27f4325c253189606f21bec0df101a0a742468c390f7219642d582ed0fe50a7614e865717aa229214ec64b11220a7444f875706fa222c29a437d8cae229406f880d053a0df43dc8d43113d195e14e80df101a227c2d181a3110221643bb8657032e060c6118659094222dc5b887988caf0a7406f880d113e355c2d181a311021ddc69a86570a6200942508b8d016a1e626abc29d113e355c06f880d1a2f345c4a54d5781be203414e837d113e22944618beb0ba220925eac37d0f720a7444f85a717a9350e0c98bd48c971e6406f880d053a0df43dc889f0192350c32588a49a8712744f6c5a31941192e00582f110750df606f880d19261e6214ec0df101a0df4452864b06fa22944f688910a4a)) (q (ReplayFast.packedGroup 6 0x23922dbc1ab00c10b261fc83f707220d541ac854110f9026e02c84ed059219ac04d8de3162618cc16c881a85930fe41fb82c906aa0e42164c6990f9a10442db8875059221f42b68519127e150c0d08730859322241fd83fd07ee304c27a85ef091a16542d185a7110a1fa448582f9059205043d7452b8a561e3a395c595116516de1fc83f70e5616dc43e472b8d321f34208856d0a320ff41fb853d0b2a17ba34cc3f907ee1a643c746e1893a25aa34cc04f072d17662d185ee8b6f0d641c845538bb220c2208c845075a1db41fc83f70822182c28685150aa601bc2db886507220e5c00e86e10d320d9c37e870113e61cb41da83ad07f60fdc27a883309651b861aa83fb07ee13d4246849d10ea10a443545b78b6e21d434cc55300de1a6444483fd07ee25ac2fb85ef091a127c24e85950f5e221417c890b0fd2097416445b78822143443e850b07fa0fdc1b785f70bde16545ed85450f9a09643f481b7034a1cc22a9c4ed0822143428a86030c160ff41fb8553106217442fb85ef04ba21141db83b5075a1db414b82990046066436d86e10dbe27cc3958749017a02e425786550b6d154e20885150c160ff41fc80590f1e154c3b987e905da2a3c3d74773908a01fc3b688cd052e2dc40c88a748d33016420886031625104602c84108c9721d42ecc00b0f1d17461fe83f7084f098c2fb441187f20ff42a64349828e0cdc0d486590bda13f210ac1471182302c325833683531cec24884a1028e2c7c5a683371182263c5768a73184a0314359805513b103fe17c84010fed026e02c806f01fe1e1c41f8991035220f4415876510622dc464987a709a20d2405880c5084e0a5c2e8881315ea18cc11a82f90fc2064c0bf8839187e176404d87730b721a64334409b828a20ac3b2846d128a1a8c1b782c7105e084c10a841101351dce6c689e88bb318ec65845d180de03fc3c381a9107a324c6c94427869206a407f883d1a821e1a1a4c1a901fe20f403787871926082e3d3829904fa0b9440941fd843e32ea07fc06f01fe07f410587bd059b03044c7420b83fa01bc07f820b19261ea2105c06f01fe06a40a38b4d163e07f4166818713b61e942e88147066e230411786d9163e2d3410542cd8f7621744ed41fd80de03fc0a38b1f169a06a40fe88a910ba0b3436c88c1066e08bc105c20b12650b360d481fd01fe22a40378147030e08ce41382e10fe907f611981fd01fe1004037423380de03fc20082f900de03fc0a3818705ca1f7a105c147066e096c58f8b4d131e031463040ff80de06a43c4879b0eb21e3c3ce82710f0a2ca402c806f0f121d643c7879d04e21e140d4879b1afe0b340a08c9910662d8c4d286d901fe08bc25182e30f02096c47686a9180e144c0c78191084d06a60d4820b04661e741a487810f1e1d643c4806f04e20dfe170878486931e3c3ac878900de01641a489fd066e124425084f1029227d44ea8c2a86931e3c3ac878900de27f424884a10db23542119c06f041606a411983490696218449688150802373a119c06f0416051c5a68b1f066e23040d4825d18461cec62e823310520b843fb4233828e2c7c5a68337118227f41868c651269082e0d4883f132220c4037882b0f0e189c3b2837f0fc22dc44fe893509220f8c1058177126a16544fe83e3092210bc313864d04ae1f1441587651062252c61188390e220b8403088131186008c4eb842684171e1c5b8882b0eca20c414b829f04fe031461188b6835301bc0d487a70f7a1ea449a806f0efa27f424887af15aa1d6c36c8a70835330e4653879c821b003406e406f841608cc41b8c8903521f4c086887910a21dcc2ec8821134601ba3cac5a3031a254a037c06f0f691766446810d03521f4c217820b042221e44288773118622f4011817b00de36043ca4233955620840d48d3b066e1f4c2ec889d10122d7c18383050212230c45e802302f608cc1428794913b04344468037078222722ecc1a90f2a2b2c2ec4aab83521f4c4d187b517521e52446c88d159a2aaa5cdca5f1a32033c6b74acd959a31544104acd8f2a22345668a5d10112b361058acd05ce20da0d4cb9b0f6a320c41081a9106e082c3ca828319130b9c4044c83835220dc62ac2d504152e6e10581a905da20da0d4c1a90f2910c62188c551179268e170820a8e8b168c0058deb0ca6065c0c186030a5e2dc43a283df190906a60d4820b13460bcc40449a38416268c1708820934704343e7887910a21dcc31688c317362d0c45e890513460c146f4847502c21d424d1c10d18461f3c43c88510ee62e6c5a188b3060a16a44d141a98f6a06a440480c1159603920d4cacb041606a463ec9c917b30a1c5ec4c71850e0acc1534c6783ae070a564c3d706c62b2420b47ef818612ac650420b821a082c40487ef0b56319c63887b498cf082c404810d0fde16ac3ca810918ce20dc1698c7c98e331c40864c7d91662082638c6530c5a0b74410484b8ca6180c29785310cb2361442580270956358a0bac1d702e931b62b8896087b33224466420b8f2a04343f7887910a21dcc2d5820b10962754329865911661ed431588210e220b5c1ec8a81106d10fe1b78bbf087e113a634c4ab0cb1312e697844c9137146446c410d821a202444d8c4b05ea1fba625cc4b106e1e54633889b021a0bdc4044c67959626aa625c10d1012) (q (ReplayFast.packedGroup 6 0x46e31d863d1b1a184408d865f0a79046e31d863d1b1a184423d8545090e046c39f863f08f6046c40c86110c7618f46c685450c26069c0088801099a0fe208dc63b0c7a36343088545090e184c24081a700221334433844f073e046c06e44878c7a18ec3098033001e133422744818c7a184c31d869b0ad618446c685450786271431183f70c7a18ec31f862515262c0c37d8343062a174c3d5810d155206d454e825915f62c2c57a85f10bee136c684447b8c7a18ec2df865d0022003c43384650e7d10b655384118022003c18a43f78c7618f46c6861107ee0ff632f854487ef06c40d081af0c7618fc1fb84cd17ae0f2c4dc828315d50fde31d863d1b1a184c2278c2d0ed10ede08480dc821b0edc08683fc876f18ec31e8d8d0c7e18441db83f70a8a0bbc2df8bdd1606257454e43f78c7618f46c686130796113c1db83f7016218fc0bb829b04fa1e144b287c2876f18ec31e8d8d0c260f2c2278611076e37042df8be90a8a00cc3aa43b78c7618f46c686130796113c30880b10c7e10441db85448823035c05881a114c50ff631d863d1b1a18fc30989b90f0a0fe648a844e821b04241498c930c7618f46c686130c22130c2278b9f021a16fc2a2803305de06ea1fbc6110c7618f46c6829307ee04241fc854502ee18fc30983fd089e22f45eb43fd8c2218ec31e8d8d05260fdc08483f910fe15121fcc63b0c7a363430985bf0cba003c06e844e87ef18ec31e8d8d0c260f2c22780b10c7e0fdc461881887ef18ec1e58ca2876f230c5ee43b5802222e21d6c481117d0e0e24384890c3909d6459878482db1e0400587e0822f175412685f6813701dc39b87350e121c3c1c18ad880ff107c0ab806e80fb0ad40cf81cd19aa284c47c805b03d901de0b688750aa6045c442809b0822200c0b6887505a6206c1db807700fe01f41d683b505d22e4c5c5409b813609d21d0c46708c10ce61c384670741026e28c83fd10ca0ce43e6809b1006045c44283f907ee0e440be874706aa1fa42ca8b9086730ff4432809b100605b428c856d035e29fc2a18035061d07be143856d035e26a40e9833903dd0ff608b83fd0c9622221fec38702da21d42b58117110a0ff41fb883b0dc217bc23384e70b2a1184689842d06d6138a1fdc519035e15b429f416d82da09d62ec887c82db09d4401809b10ca25d413a880302da026c432836f082215ac28c853d0b2a045c44286510c4a23620b6c09b10ca10443dc816d0e62026c432836f08221ee408b8885036206dc01987cd0fd2210c2468a0084eb11ec08b888504ea0fec1fb84f5091a12943d780d913d111ee1fc83f706aa0dbc1c8886484eb09d423d84e71112045c6f1447b8c3e139c44443a788522f1202ec56b08d2289c1b787b9074e0e840d781b900b90a2e2b58519124909d62e8880308c610a41db83b5075a01fc03e807711ae11ec1c485d904ea328c1b784c1096a113427180db0a361cc414581a713ba16242a245d9822e22141fe83f70bb111ee2e8880308c610a41c388650f1e2224410835508f52086226844901b6130425a873109c60a2c50f478f822e192e44283fb07fa189c1b445d18852026c20888650a570e1c4bb40a58a06029427f447b87f20fdc1c84117822e1744418847b0a56222431c868d09ce1a1c34182471432242c261864a8a57174441881170822200c16f8b01103511ee08b8411100614ac1758830822f1e3c1db807700fe01f41d683b5022e219404d880305ee2e2c175883105ea26b43f4442784c607e21b4c61f0cdd045e2e8883106d2045c40143698ba220c41fe83f706d215bc21387cc86d31744418836908f621d4232866b070e10a446b878f1042036c0df80129043300422584eb098511ee2e8855286d31744418864b06d22222199c84906650da62328639070e10a40df828711ae20ec6a2808708f60da422645d18ba20bac40144338e8e10ca404c5a31095046e267811a846b18cc11a47d38c662d2a3dac32b149d1e4601e8a748d3711a43c842c988d20b22276c4c31ae911ae276846a89af13b426b44d589da1352283c4ed0d3513ae27684ea80df141c03745058a0a01ba281c50300dd13fe27f806e8a131424037415782ae01ba25cc4b900dd12de25b806e896b12d4037446388c601ba233c46700dd107620e806e883f107c03744e589ca01ba273c4e700dd1306260806e8993132403744c7898e01ba20cc41900dd1316262806e8997132c03744c3898601ba346c68d00dd1a46348806e82ab055403746938d2601ba234c46900dd17463da8831022f045c2e887cc8edb06343b647b5822e1f341fe83f70bee096417787e88ee716e4492476d8cd216546bc4749885623da34cc5bf1101138e008800f0e61045e208809b10ca021408b806f0a5620c208bc411013621942b78059022e2c4c312863303a6206c146838708ce054427181bf0a3e1cc44ab8cec8593184c31d863d0f2105461c38564822f026c432811710ea154c04d88650822021204dc78f0822026c43a83f707f20e441ac887d06aa032434c87cd186227ba04dc09b0b2a1d1a04dc2c91062026c03786990f9a10443a3874910fa15b42db88910fd216ac442869302a222d23a4c5a70b461fa417788848593026c03786990f9a10443a38ae10b2a09743f482c910ea16dc43e85a3110a0b8c40d88c30162) (ReplayFast.packedGroup 6 0xcdc3c98ad50286154c330847111d5231e3b8884d118e1fb44a18835198a253c449895790660cba4a7c943106a1e4c4638cc505ee236c3d9494392860bac4494943918e1fb41698c569277136420384fe926707043cc49318b560964501422384460e1c2354223844624c44fc87d09263088c46387ed04b21464235856b0f3222640e085cb125b077c2f881770b2a1c82492c3050ba122062638668871f0704121c3810ad1088e1c7881f111e231c3f682df05ba0b4c449883502321f441118303064a376c44a4223856a0a244d48cc9112a33bc507824304450e3e44788c70fda169c1c78259124a20d44738895152e313c2f883031102224a492c2eb1ae6224a47dc8f90681220645d8ae2871f231c3f6838f05d6313c449438f918e1fb441a88e7112a1e4c3e888c70fda26b4440810481e703cc07a87468127169c0c4825903ce14d42fc8093003a0e3c56448ed935a1e4a463c8c705ea224a463c2e7118e20d2474c9b10a09239632a848d17c5237e1838bd0918f0bcc3d982db103e231c3b8884d0b52237610e8605060a1e3a468c4e708c1231e17a88c7112521e643c8530918f0b6c459881e917f0e1c23e48b9861622de1868604916b055c04447298966138c394489d8c8a0c6c44bc4e70d0d223602c89710a520a0430780ad0531222602c833f14be217c2fac3bf0e8e145c2fa4885839a2952440c2f70f6521fe2e5889890fb10ac25a88ac90f3142c43bc2870c3914ae214852a90eb0d8c437c701067d219e5e0805490670cdc09085ab0be220cc11d860490cb230c4034017802e0f74033456195aa1e4a0f4c5ab147500d62e58560800700d408689c50c7e000c0f48865034e06840d2886710261f843fd895d0f89219e0918807103e1f444ae87ec83d32714001803502ee043431f81b910ce048c0f4880690cf204c45e87fa90cb18ec31e8003078610b203bc07715d910c603b84308e8b01dc3a2480980ee2022168c07705a1214603b8b8c909701dc55f484980ee276a362c0770d89211603b895a81bf01dc06f452780ee149a41dc07710dd085e03b82168a9301dc2a4483780ee29ea419c07714cd20c603b8c5c904301dc43b406980ee01a240dc07715bd160e03b8582900701dc58247e980ee31d23e6c0771b0d1ebe03b8bd28c0b01dc302478f80ee28e21e4c07707911d1e03b88b68e6f01dc6e5473180ee353238bc07718551c4e03b8da88e2301dc5be470f80ee274a04ac07701291b8603b8c728d8f01dc55646c380ee231a189c0770625052e03b814a84e301dc13846bf80ee225a35ec077145103de03b80f684d301dc134442580ee1092356c07719ed1aa603b8cce8d4f01dc612469b80ee3122330c077187d197e03b86c68cbb01dc55b464b80ee2c522ecc07715ad174603b88ec8aa701dc38943bf80ee0efa271c0771275138603b86a6891301dc387448780ee1c5a1fec0770d590fe603b86c287ef01dc35f408180ee02021bcc0770d790cfe03b8710863b01dc35441eb80ee29c20dac07713ad053e03b894e823701dc4684003806a046c0a781db05de198408681770c7e185432681b50fba0964001833b067e26d40ef41b585e218fc086803502ee06d20f4c8bd103d06d614b829f04fa0fe20a7c14f036907860e988de836b197c01a89c50c7a18ec31286150c2200445818d2f0a7a15b40f481eb13062ac20a7c035029e06c40d083c2829f046c3e0803502ee04343e8863f0f8609f4443877e823700d40a78035036a069c0dc874104b20de401a81a70372046c027878a82370de41c5811b006a069c0dc81af02ee18e431d86110ae607840e08c59069e0c746014379823600d40a78035138a06d40d381b902ee0de42b5873e86f3189455883030e82316412c8994823700d40d3865f0c2234c201ac10d006a0ff431e863b15521844569854506d614fc08d83790ada200440387c105e2121a1bcc03507fa18f431d8aa90c222b4c2a2836b138a14fc1bc811b0c4a0fda243c7a30f061206061896487ef250c2b98303056e0fda1fec11b021a18f431d83fd02ce18fc31e863b152609f414c80cd05e22a421fec6110b7e15141aa810d0c7e0ff414c860d04fa10ec40f43fd8236043431f83fd04fa0bc41fc43fd82360434178839f99520e7a1fcc81f019a1e921cfc7b3146a1df208dc10d006a18fc08d839f0f8a1fec41a881304fa25743f08299019a23ea1cfc11b021a271431f8123103e2d843e8411b8c22043401a863d0c76046c55387fb106a16fc2a2835512621e1a08dc10d138a18f431d863f0246059c40f85bf1602018201ac615006a0a9c15a811b0c2216fc2a283eb05ea0dac4e2810d0c7e0bdc175864d000604ac1fc839f0fa10fe617581230f8a07744178787018625fa1fbccd507850e7e41a87b30f2623743f64035821a046c2df86110a8a00d45f3411b8c7a18ec008800f09c1043631e863b0c2236341fe83f70c7618f46c6863f02ee121c1cf847b021a1f0c45e87c0821b0e7c31d863d1b1a121c1e1863b0c7a3634243839f08f60fdc1fc810d02ee046c47487dd04b207e43c1447b834e0f0a1fcc39f099a18ec31e8d8d0c26113c34f80b102ee0a7c1cf863b0c7a363424389c50c7e1fe45aa87dd11d20f0a1cfc63b0c7a3634243817702360fdc0088b03062a1eac0868aa9036a2a7412c81f91529)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5b43f6878104e21efc1f987e30ebe2a2c30886250006192467387f5153a0f54556856d03a622942a14aad8ca633342cc830d0616181457d89fd08de06a42a94a8b930205b43f6878104e20a343df83f311ee18743f080590ba61f8c285851d0a9e1d0400a89c504a62e124c0c98107e61efc13887f70c8a05b43f688f71b2a142c146899f11720c943c087e30e8200544fa8a6119de2dcc2738457001e141c266890c93eb01642e585e30a9e08a44e2cb710f2209fc62f498182da10a43f648b98a3a2602432c29718de30f413f828110ca2cb2138c27102da1fb2138c2710f011a8e18286e084e30fcc3ef827d0fc21f8c3af82710c6f0a6405a8b43117a10c60c1814304570c144284143968609f414c80b5018a266c160863706620cbc0a186610d4608aa138c43104e21f7c1f987e10fe222e43ef827d0fc61d7c14c80c1018a02d45a188bd0d3a05841608331065e0afc31b80fb0d9e050c12983f69173000c18183090fee1a3435e868709ca2a2a138c4310c9a10bc1f987df04fa1f843df87e30ebe051c1388299066e1fdc05880c1016a18e43d08b43066222f42688303060a05dc133885107ee1fc439389d70fce26742078c1309b211bc34584b30b960f8c2f7443187e61f843fa84310fce1f7c35387f1147e328a353c7e30ebe1d12218c7df0c5a194c2ca88bd04fa0a6406087e30ebe0b041838655091a02d406280b10f7e1a9c21887f10d3a27140ae87408d4f195432983e30fc61d7c56a84910d4d0fce3f087e30fba05b456587f50f022ab430f862713fa24d41f183f30fbe0c2457389f50ce2230423785790aa50fce3f1875f159a22e41f94acd93363792556c7e115961fd43c0816d0fda1f743fb80370f4228bc556899b05fa0c0c3fb86450852118c2738d950d1611841c4855c95971e043ee816d0fda1f845568acb0fee0b7c3ef8ae70e5d2b2e3f38781006e1e8409d89c9006e1e845658d89006e1e8409d8bee959704ec5ec8bef0f7d2afe14388d8955b1f840b687ed0f021f745568abf0f7e0bdc5d487a0957f076c55f8d8917b1073e2b781ce957f0ad43c080db0026337c4cd872e956f147413b4aad8fc205b43f6878107161f7414387e30fea2ab455b8dcd145e11a46ea88090fe12ade3ee816d0fda2ab43f082b50f021f7c17e803701b21fdc5ec8ce30612067c46084c508d23512556c7e10fea05b43f687dd155a1e846e680370fbe0f043fb4aad8f7e1f845d4878095571f7c1418780952b0e1c27588d6895b327c54a85310a6a1c94642860b09592a562d18c9f0e4a31ac57c81a30d512a2e2dc8dc287cf30241d383e70a1129ee3fa87950fb929d62b8846912aa27fc43e8b9f177d29ce2918cd30c3927de15b8a1311f227da1c1c383091529c627284b70a09299e39787ba858b182c30182c2845708ac15fc2bf0c0e0b12531c27d061218cc30f82710ce608d404a4a29830e28a408588c2947309fc497869c945318cc1848b64944f18842e98ab10c06153a50fc9c50ffd285e10f814e941f2eac14f48cf8252233a4edc38911a3118c21488d093af15c421f49d3834209da4e2c1b106f61f924dcc6170a8926d623184508dd31ba42c149a3917a237c0bf86a5134610924d8c21105f5268e12d824b063926463c28be50ef9095e12b87a69307260c1698d1c93072ee44094977836231b24b5c96b09ed25d616f8b6e92d7025c27a43c381b60f0a4adc4e11515253e2708738929b0adc0e98cfe92871dec475c5a31bd6060c0cb86530c0e180c314862b053214bc32c8c6901720f7c3548c84839f073c290815084ef15c4480423f83a607842b6894d047e28c4452827691632ba40f644a9916212a43ce800b112a2f6406c87bd0162259a254c83f11d622a416984a891d70bac41f44a9907e12a441448dd9426285c04444a985ce313c3fb40bb86b214bc6948535171e18242888023017610dc35584970952121a432c027004a0a7a374cc051bc11af6261866889a712442e844bf918e207c4038771109a12fc26987d104c60cdc59e832f117a0c1c0c5817b0d7a050c33046bd918e201c26987d100b2362c45e817b0316098c197830704fa233459e8865066e1dc442686bd1466023c6ad86c9128218b461180ad0dd21c8e391860e8d7b231c4038771109a0c7468c887b015a356c41d86bc89a71e4c46388070ee221345a188bd16e205dc2698283060a214444788371ab622cc2ca806090a325c438885010639134e46388070ee22134160862d133622ac6ad42c184fa0b041978331117a230c5b8822b02c21c4401186a4897f231c403881f04fa1dc44268299160222f444a802311ba224c31c8851111e12fc05c821d11d628cc26948eb80460cbc198825302161afc5de82be89a7231c40380590ee22134181830507ee1a845c08684897f224c4758639118e201c45e81770f66356c27684d3097e22ac4ae825d02ce0c0c3e8851b0b7214fc34285710b962fd4434485190a2099c19b81430f2521464638807103e22f40c987ed11ba224c3b8884d10a22d5a475c639121616542e08ae50fd923764638807103e09f414c8059117a008c3b8884d0c5a313c48288b31296047c1f183c9060a2374131826703d60de423886db1ab1237640f8771118e201c13e8059109a22cc48283e307920c1446e862d023e308c14c88bd0046) (ReplayFast.packedGroup 6 0x149408380530b4e10a443c410782ee2f64083438d8fe21fec16f80b101b61eac3c387e30f4e014c2d387f50cd601ac04987c50cfe143432b838d0a5d1fd64c388f2871b169c33585d3138601ac2f885ef04be0e3456447f18eae014a3f1c1270fc60bc441782f105ee1fec172881309a224544ef47ed84be24da0d0c1a1156d1f9e54487c08fcb16b42f74127824e1f8e17888348fc309642d385f88e0f1654501412780a6049c17882f70ff60b94409827d053202c42318916824f0bc417b87fb05ca204c13e882b0eca1344084864d0f0e103c14c8297018a02d40bf86a10d4a1c1c396842910d60d541c88399070a012c0708117133a13ec330846f096604a409385ad1aa60afa3efc1930a69104e20985f88fbb0dc406d844c8f7f168c5da47a1825e17423c0c42908c6112a3b6c46910f9193e0a4864e8ebf330c0f2474186c6009400e80ea8d8717bc11882688c8f1a346d9453b8a3a0a4430e45398a3217242a240358b2a14ec29c80350bdd16062978b8f0a1a176a29fc86f06c90c66314816d8c560cfa04cc0031019014e0b687dd00a6026418c829904fa1f7c16c82d70fea29043d04319813203243c0416d80a60bac3fa82d30fbe18b404c829311a62db204cc05301321f740b6831918b1145e2148c4a8633014c04c87dd06321efc29f87e70a2e0c643df853f0fce07040bb8b4f0f0114fe02980990fba0bac3fa82d30fbe18b43f682e90f42252c32a87f1091a12941b784690ca622b451285951371145e63880b112ca1e0218cc05301321f743f682eb0fea0b4c3ef862d02da0acc4a587f1061e036c598416d81321f74029831f0fee0c643ef8a130fda0ba43d083030c3e18cc33984d905d60cf43fa865513ce123423180a4813305b404c87f700a60c0c18c87df04fa01643f1875f117a1604461444583a615bc4fb43c588ca2a52138cda5117902660b687f700a601643f686470fea09c43f885a3116628ec3ef848d013225343df8a110a6231ac6b4860b06aa0a6c0588451088a118a04cc62700a60cac3af8ccd0ba62bec094809884e305b432387f50fda0f1413840998e9a17c42f7822f013209a21e2c7f504f6186c147828d0e821f7c1bd890f120909c602c87f7078a226c2e98271038214fc2a742718ba6014c1e2832b0fc61d7c15882b70f7e1b0c2ca85a90a2e1e8421489bf0e820dec13882d70fbd1b0e313805911661d32323c05305e20b6455587a08a7f142c46c43c580a618541e280030fe214fc50882b7179114fe30886130c2a238445e87de878b189430880590fc61d7c3fa83c50f7e191c5858c47124e22f448288b318461fc41b78177031605ec2ca85a90a7e15cc44484750ea21e04353cb71153d191e1e287bf0fea1f8c3af87df0c92191c54e83d50a2e1e8426786c301621a9c3c046c38c2632b422787f106aa168c63546a78ebe1f8c1e287bf0fea1f7c3248647153a0f5428b87a10fbe19243238a9d099e25a44b287e6878b18540298059056e1db43c089a705621f7c2e981c105ae1e840608c7f0a9d05b63f68053063e05b41e286a70c721db467946a780a61e0418f86a70fbe09f436187f505e22a3c3d0476d8fea1b0e316827d00a60adc66a8653053216542d180b10fe224142468a1e8d4f014c18f878105ae0b643d087f518721a4444b43c582da014c3f687e30ebe1efc1e287df05b21fd416b87a1095b361428b4445895a1e021e2c7bf00a61f8c1e283d10c8211143fa862d188e194c3f885950a3619b445e836f06f605dc5e1853f132615cc210884710761a42222c64104fa014c18f868f11fa25cc2c58585052e05dc50881f507e714fc1b78572878b09f43358053153a10ac32183c50d1e12ec68885c7161221aa1e2c42b08da09f402c87e30ebe1fd431687950532194c3f880b10b521664336833f117a31141bd8d19088a2f0c0568a8d14d105b63f683c5078e05b431c86450fea1f7c361816d0c8a1a9c3ef416d80a60fcc3b687df05b21fd416b816c895b1efc3af87f11422168c256476d8fda0f1c1e280530d4e1efc36187f50d1e13346d9876d0fe11b0e45e8a111b1a19b2353c7ed00a60c7c15b878119aa0a0c3d082f1099e1fd431688c31166252c0588595143e1fc2336c62d0ca617662ca82708a2f324443d8c23067d0fce0298691063e225a138c8bd118624140bb80b1091a1f920b6c7a118721e02029c3f30fc205b45bb87e30ebe26245af812100a607940f38b19046e062c3c0808f850a1982029c7e107e601640b68b5f131204845bb82710fc61d7c04786a70d86048c5c385d906f2020435986cb14be1b5c00c80e1029a217c0688053000e02b41568a030af2174c33685170c1d1a9e0b683f30fc226240478b5f02422ddc3f1875f0d4e053c11b823b03be2d740bd878116e22d1402786a1161d1a9e3f083f302da262446180e10f0109c63c087e102da0fcc1498d8b0fbe2ddc53d88db05ca1e820b6c3f30ebe1e040b687f10d4e1f9c13887f5193a2dc44a58deb0b46180c31581830d5214ba536c1c114da074a138c78107e61f845568270959b14342e989c30a5e0e342f74acb88c63022353c78104e20fcc3f086a70fea2ab617287a1151703044b346a7871605b43f887810fc21a9c1f94981847608c419745518a9a154411c81c882db05b43f6842904e20a346e387e11302)) (q (ReplayFast.packedGroup 6 0x1643c1861f0f3a070c3c3800d0f1a188415a877f0aea13542b3402d8c4229a4310861f0f3a147c2748857001a1e34273840f09b2185c01c8377005900e631081d30efe00343c685190f2e01643c185fb0f262e9c55c84ef0f3500b602c878301b63404227400d8c3e1e74310838700da003401c81d9005a184428f855f0ab233842748089001e015c1b680a6805b18840a4852b0c3e1e74036800d007204fc1118793038201643c1802d0efe17ec0d98797174e1e6c0b484ee844707641c38467055e02243458057083e156c1d44149827e188403680590f06187c3ce82870bf6139c46c879302921e6c5d38797036706e42b589608293188402c87830c3e1e74016877f05d61e1c17b8263173904fe310806d001a00e40ec80590f06187c3ce83870bf6184c31c86410c861e6c007836d027e22642b587970292139c33d808900ae106c1d18465174e088a0a4c621070e17ec29584610f262e9c233413f8c82190c007836d03b20e1c2ad808900ae029e20d83a480db188403687970f32075c3c5406d8c4229a43c5862100b21e0c30f879d005a1dfc1c38c6703ae1e1c2b482630b962fcc02985f10b460bd43cd40398c4201643c1861f0f3a00b43bf87990f2e1e2c01c81b30fd6014a01cc0590f06187c3ce81c30f0e18843cc8797005a0e1c3bf80390ad2184430b806d0d0a1a2c26c84e708ae141c3ee87930fd6238c154406d8c4201643c1861f0f3a070c3c3802d1afa1dfa01cc0a70c42187c3ce83870ede15542ef80590f060a1c044805711e2215c036841b06da00e41d18b5b08ce114c3be861d196e045631c879a814f188402c87830c3e1e74016877f03861e1c3cc8797070e1dbc2b285670c22185c2ef878b1afa022405384e908ae0eac42b40a78c420e1c343846108ce141c3f584ee805b0e1c14382b503a6073c2b7887b014e027c016878a81bf1e243ac81150f0a04443c180df196a1e6a08ac0df0f36025433582e50efa0f7408a879681bf189c04a87590f12313432a86d9126a07ac250861f065e0cdc0a484f10e2e15e4678409581be1e6c2f080530c4e1d6424c813f0efa0254184837e812b187c04a867289330c2c6ed413f8f121d6406f879b027e22dc198413f81be1e6c313861f0caa126449a83e30eb21e24097813f07fa35742e845e181be33443cd418f88d222b206fc0df0c7e1e1432f88e700a504465148a6281bf04443c180df00a60b8c17c85e081bf1d643c488ab13560c2c184878505ca1df406f86bf02fe063a35dc51910ed044635d879710a60b7c17a878500a618cc1848a9715620442429c6bb0f2e16542e0805304ba17c42e98dd90d761e5c28c8abe8eef10ac43b46bb8d76239c6c887570f051aee029865f85ea0be417187830bc31df4514878489df0bd402944d38eee014a1fdc935199a16a42cc830b061a181457d89fd08de154a08ac1151bb2000c1fd8403885223da1fdc003022a0fec6ec866b065601ac2f085b90cd224f424684d10f1a100c3be41158cd604543bf82630eb21e243cd8935066e16a42cc8149026e2e1c26989fc87f7187c3ac878907f61e6c31385e713fa24d4668859500a616dc2e98ab115f60c3427781eb0bed0fee3ac878907f61df417b82e50f06298c3c243fb82120fec3c1862f145211de429805287f70b7c3c28b0103c10f763ce81410eb21e2419b86d906620c2c184878505be0b8c3c1805304b61b8208ac77f0f3a2d7c4c4830902822ca43c2411187f61dfa046c8630c39005e09e80eb022a044427b84fd011a005c1ee84770d7518be12e8401173908c611885f88a9b168c2078a03046308c42f7453f9732195432c8a0714d618a41f080250a7d144e43e87fa838f174c207840d0cae071c33786030c5e15342448bcc838f174c2078415081a137432f8513155e2e0c0e3435b89720d6a546c2f900a506960d28052869f0044007834e94f7002c3cb4a698a420d4a512c0590c5a2c444184a15915e17420d5c1ab00a50d6e50a84c706b5285658e84cb1521284e2d585f094232a842f746358a2618d21e3c1f50d1e0dec1e3415b82b6269a4fbc1e103a6056c50a49f5861227f446089c3891a1e024dcc469122d179e24885e7034525ce2508afc8def1bdc4a78b4692d3130c60484e70d1a235c1cdc39b09fd24ee692896b07ed071628a81c5192924de0e981f289ab172c15643c7878e0f445b482f109a9245e43e8806922b096416ac2d500a5243e31386510bde19bc246893a91fb16042f848e199f61e8a464c0670d771aec243487d80161e0a43dca0d056121ae1cf8298907714341ac835f01ed206e3db881b188e1eea40dc7b710360bac3d1481b92fa203617780528fef0a0c46447f585aa0bbc41347e3868a21bc1b3463b8d7a18ec31e842c8cff118c46b466588c61e4a29bc53709f9195e26d8bfe8a6f11bc27d4443826e05241fb4437891e10da17dccc10f050a9611b81c88547206c3298d2d0c0e064414b41078fc61994083883919461e9c15182fb051a1fec02c865b1056014c41784290c3a371c406850b0f0e030418082990c0e35240c882a50ba60e36558854f046e2712152c0530ff635240c887a706020bec415883f11e604f44fa8d148547198c32d8665071a036c15282a30f5624845bc8447088614da1c6c429089e0dec5bd8abe820f196c3f887fb071a) (ReplayFast.packedGroup 6 0x37140294211842219d2083c211020d049e10881268a731fd40294523842214e227dca7500a513e65788052820b084408244f18422331226dca3100a50ed610883b488ef16dc029446b92da014a22fc54100a51176495805288b7244c02944579536014a104c2110411114e6dd8052848308441204207840e014a21bc2111b2d09ae1358052884b27fc02944239222014a0cec19d00a5106e4aa805287bb316c02943c7903a014a1e2cbdf00a50eae1088b768753293c02942038406014a038c21100e10e9610885c8874716f402943978b76014a1c2c2110b8d0816102805284df09bc02941bb842206ea106c21104190dfe2e1805286ef171402942fd84220bf217fc21105fd0db62e08052844b089402941b7836e014a176c2ed00a50b86170805280930124586435d864a269a191c5b51a5a0c6217cccb311b90b6e16d805285eb091c2f142078a46081a10bc27d052e230c10b817f0322220a179c7b500a50bbe36680d0821700343cd40f98846136c31883b10c3e19bc2eb8b21145624ec57b8437192e25ac27b831d0dfe1b3c012810b01561a9459180f885cf18e4347868485c71eec0d184a117150abe4638806855b30a402942ab90e2328c44942a99a7213ea048c5950b8202442f842239a1a0e2205cc4c11639024612c805280a317bc2fb88030e121acc1c28391072e0d740488050812b037c3c3400d812a1e1c00682d90f0a0bac3c1827d05e221aa02bc66b0789003600680950f0e0b6402b400d812a1e1c16c878505d60bbc3c18053001a25f43cb400d812a1e1c16c878505d61e0c13e82f10efa0bbc02982b7001a00b43ac878901721e7414b82990d1e0c7c0bb80b11b6633543c583c706f6251442b40b984fa18cc3e9823513ee22f414c85d30c6a008c0bf80b90cae1d1c2d68a10812b02543c28b29012a1e140168141066e0974065c2e300a5025604a878304fa00b43ac878901961e4c64082990efa02f406789a3151907ce39d88df084a094c18e40cb812a1e0c065877d03e61e5c3ab8a8c83e702543c180cb01be070c3ce8639085226fa0e1c77d064613440168a8d117a05dc0c9895d04ba1e5c3bf89d7143e1c1c3c640cb812a1e0c13e802d001a1d643c4814103860cdc1988299060608bc18380cb017222f44d1805303b600b40a080df0f3a18e43ac878904ce1b841fe87970d3a244428a815f0a9e172c2f585cd0d16136427c84930946121a0e1c02d02821d643c4877f066e0cc412783070d8d025601682f500a60bdc4e3877c805b056c04a88bb0f3a225c18181c300a6056c01682eb11561e1a0e1c15b05ea00b204ac15b005a02545b3415b8d1a1a4c3ce80950f0d00b60168782829311140ad402d829200b40f9866905b2000c45d878505e20bbc3cb877d00a6169c0e141f3829200b417882d905de1df43c2805303e61e7411187970b7e16e442b84e51195088e17787f083e716540e1c27d00b21d643c482350fa625f445e829912ba1e5c0bb819102fe02c465480b90efe275c350878d07ee097c209414989961df401684c319520b644618784805b1d643c380df0f3a22ec01681490996130c3be87931952139c34185dd1096230c23b4149805a1e1c06f88bb0f3a19a45b485bd029100b63c380df11761e743ac8789005a19a42ca81c310ae13940f980530b820be417187970efa1e145198731043a1a8a0f9c25d135622ac09583030a0a1a242038cc6838716fc2e281498fe21e5a09fc0a5048e022202bc6670f0900b625b84c710ad003630f879d00b21e0c006878d00ae1364273840f005a1e6c09f8793006e1df425284f4827f103c24e84f4814f16542d58a510a8900b630f879d00ae00b402c87830c72116c43b4057805a003402c8783050e187c3ce86210bfe015c181831f0f0e029c3cd863911b21e4c608878d056a074c66581f317b21e5c0588d02814f015c30f879d063e1e1c506830300b21e0c31085fb16be1dfc15a81d3014e15b44364057801a01643c182870c3e1e7431085fb13521dfc02b8a610d161a245b987850c2618e432088570f3604fc348878702921e4c33284c1121a32f4565885906ea15d20a4c42f11c904fe3cd80590f06141c08acc4f00db0b9c029405780b21e0c143862113521dfc006878d0c3e1e742e58057081e0ab43c388cb0f3605f44c540578c3e1e7431085df00b21e0c143802d0bf6015c22e808908b204fc343806d022904fe33c861c80db292405240578c3e1e7431085dd0bbe172c02c8783050e26a43bf85fb11a21e4c02b86870c72190c3cd885701121074036878705ce2eb4029406d949223a202bc68d0d221e6c3c3826311a6284c3be803985e6014a016c00d0f1a187c3ce86210bfa184430b85190f2e00b402b803900da1a2c44b855d0d1a11843cd866506b2314a036c6210556187c3ce8a0d060601643c1802d00ae070c3c380390a3218442fd806d0aaa3044053cccb013d01b63cb86830d1a180202bc6110abe338201cc02d0c421464308861f0f3a015c15580390aba1a2a02bc6210c3e1e74308802d12f6022402c878303861e1c006828705620c0c60885210f16185c30882871996343c04f80870aae11ac230402d8c42148428c8611001a1e3402c8783050e187c3ce84e7005a070c3c3878b08be00e415886810ace15d46878b5b010e1df451e87928073))) (q (q (ReplayFast.packedGroup 6 0x1ea43ad8222853b1ef40e187a70aae1ecc3d4875b0a3a199c3d1822382220a743d240dd838602c402887a70aae1ecc06e86170a36147433387a30eaa1df4111890d131e118a111c48d13f61bc206ec5570f6613e406e8a510cce0a1c22e83c7160d070e02885570f66010c0e182230f46294416d87a514ce22cc2ca841b07e6151220dc05104461e8c2ab87b305b61e94533862d0caa123430b851d0af6113a111c7a703861e7c3d4875b04461e943be808f917a062c0bd8b3d1686023a111c75b0aae1e9c02181c30f3e1ecc31082bd0836262414e81210cd610a46ca850b156a053c39d84630446234220dc7a703862d7c3cf41c3861e1e8c02881ab03b61e9c2ab87b300861ea40e187a5053a079c611877d069213ec2ab89db0f650a7602887a70086155c3d4875b0f7a032c3dd8c23126a189c24c89fd199a16a41fd8afb092204a439d85d083870c3c3d180510f4e1ea43ad81110f7a070c18787a300a2155c3d9829d0c2e146c227866d0de10a760d584570a8a1cac3dd41c38356155c3d9837506f62f0c0e1842b06a22a440e682068387155c3d9837b1786267c6c68643137e1d52068c199000e0342028c7a703860144148c0b1131e1df2028c0510f461e9c0e1830f0f3e2e243be41c38f4e070c22387ba84ab09744ab423f8aae1ecc30886250c8619043298d8d152216542a281b9837211ea0e1c0510f461e9c02181c30f7a2c0416f87a48387010c00185570f66050c32385b915221db44ed40e184aa038204bc55719461eca028c7a70526155c3d980430f521d6c12e88ab066e255c09581210f76000c02881c30b5a166c11f84ed028626c43de85d30bee0a3404b842915961c5c2368992847f18bc3d341c380861e9c12e8337025622ac09087a90aae1d6c4ab87bb00a2000c3d985f10ba61ef4317814281c30aec07041438d1a1af2028c7a90eb616542dc85bf0be217e454885d30baa1734203846d0f7a2a843468a708087155c3d980430f46050c02881c3030a064c3cf87b70ada146449f875483871e8c0e187570f6d070e3d188bd0f4a322c3dd863f052e09ec2ab889b0f6505d61aa89b480a3010c3d18051117a1e940f381750f6e01446f5417580861e8c02888bd0f4a050c2ab87b30a32032c3dd8297053e09ec30389290162194c2468cad0b2a187427c8350811b2dc43be405182ea1e7c0bb81430f4e010c3d1808d0f6e065c0c185570f661ea43ad80510f76079c3d281c316e22d0c21841e781961eea028c5570f521d6c2d1894b193a1efc32c862b07be1d1c2a9887516e21534293840f00a102360a185570f6614642b684770846109449f841b0b2a1eec54883510ca622cc312808d0f4905d63d3817700861e8c0ed882d0aae1ecc13187b90f5a1ea43ad8175009e07944b280b516be262468c82370e2105d63d3817700861e8c0ed882d0aae1ecc3dc87ad0a32050c0ba404d80ea01344a0417583b620b42ab87b30eb61d5427c859504c62d7c4c48a030539050e3d380430f46155c3d4875b02ba14840a1879f047e1e9414882630b0205d4070c1851aca23344db80e103cd16063d381430f3e098c0ae80430f46155c3d4875b02ee079c2c08d65119a26dc070c01905020384364458182ee050c3cf87a700861e8c11f87a5034a1edc0658deb0f7508fe45e81770aae1ecc6c587b712ba0f1c5b087bd146e075c14787d7040e10ac54841438f4e010c3d1823f0f4a22f4461802302ba1ea43ad877d16861f3c0a183050cc108fe3d385570f661ea43ad845b04ba10a44f189570f75044608880878c660c241604043810e1e9c11f80430f4a111c16f87ba888f09742ab87a90eb6255a021c043088d08fe043823f088f0ad43cf43b389da1e0211fc2db047d05d61028174847f1e9c3d2804384c6155c3d9875b13120cbc59e8309060e1df456a82850e261c4404083790dfe1b943a787191282013c02187ad14b601742ed87b7076615e41b18580810f155c3d987a7047e1e7c0438a6705b61e9431688b30caa1654246828716be252c18187b70562146452885450852075c15384471a89021e3d3823f010e1e7a333c0db00263392043c6670f4a09542ab87b30f521d6c1ae8b55152e1eec3de8303050e18e415881c103ae077c0438cd68ccf155c3d4875b05be1eec1aeca9704aa20ca11fc23f0f6e199c2d1835d05b622cc3d2435d8cce19341ae46678f4e299c12e82871a9e269a1aec2fd05be1eec16d828906ba33443de463196361e8a309cc051732083c6118b9b067d052e5428959029505260a489368aaf155c31887a30656260c333861311661eea333c6310f46184c3dd86658b5601b232fc5ab182d18c630987bb0f521d6c3748a2105aa1e92309c2d90f4a0bac51087a28c0322f43d145578aae1e9a2ffc2d710510ab60d282ac8bfb1e0405880d9188220422fdc463159614241aa8abc8bc30d5456545c98506171e16c88288b8b0a8c4ea8d2d06461a6a2e1c29f118606142e0c2d5105116f605887808b7713143c045b796e224742bec6ad1a3e0c62274c41117f213a46914575801600322b3c79b0016224a2b2c78d001621a22afc57d0ea102b605686c08abb16fc263890a8ab70a1c214890710f2021c0bb8bd88ab30b6c03688128aaf002c3be45418a82223a2aac3611075150653d883887db0fb41f8844880a7) (ReplayFast.packedGroup 6 0x1f340c985c08413131402142038182010a0bac19b1022082402181750f3a080c0c28215191622a210ac19b10220b944ae88288407002c44a804304062d142fe42038016225454688a9091a085426241d583aa080c52a4271908a0cda11fc2f1008505d6104883f02ea270445441758f3a066c40885c303b60164430877b16e2032406288951bfa1e5461182d5114620a413e862d116622f413889050b5205ec34d833f0d5605d42388722841308244548963107e20340cd881112ba171a104c19b102221843bd84ac833712a43ed8209136626840cd4209808612a43ed89a1115221843bd879d05d220fc005835d0071079e546804282ab0554021419b915201b462782d31051060e12c85a7031224e42f881738b4e06240b48b950b3e1c940cd81ca812f362c5f0404382e61e8c04b80430656206c4c14173812e1edc3ab8183012e05cc416879f0f6e155c3d4875b17f6168c69a8df90e4a14c41ef860b053600943be8c9f0d4232143718b4f03f209440e541738086025c40d87a50f6e25344c682d4812f155c3d980430656025c3dd800303ce05cc1e582090f4a07743d1895d04fa1e7c14b829902ee02c44eb87ad047e0a7433482950d1e174c3de429d8aae1ecc04b87bb00860cac0ee87a304121e9413e829702ee079c4ae879f02e60f2c14c80b113ae1eb414e840f047e16542df8663183e17bc54887bd0b962aea14ec0970f76155c3d98043065607743d182090f4a09f414c80b1076508fe04b87bb0aae1ecc0b98043065607743d182090f4a09f414b817703ce25743cf800313de1d246c6403586aa2acc01a417383ce025c3dd85570f66010c0b9829d0f5905ce04b87bb04121e940b9823f0f45082604b87bb05b2010a0b9c5570f66025c3dd800303ce16e414a8043059e163c4ae827d0f3e0a5c0bb80610ba61ef41738429133e05cc10442cf812e1eec00185b90a36079c2c985cb059e0a543d642cf812e1eec0f385570f66010c14ecc270f3e08fc3d1895d05b21e9214ac5570f66010c148840f0bde17dc10d804306560b640ee86010f490a4634986bc847f0bac02141e7812e060e3dd880d008505d6611866d117a22cc482836f02ee16a42a9857308da10946c640ab88c6243a04bc0430656025c056806c812f05d405580970aae1ecc0c187bd03ce0dbc4ed41e78f46155c3d9804303ce0b5433687a483cf02ac04b804303061ef4348864d113a0bfa0c1c0ab012e155c3d989fd091a2b2c4fe848d0f4602ac04b85570f66010c0c182d50f4a16f446141838aae1ecc49a859513fa189c05580970c9a1ea417f873719ce11b42378d8d0cde146c2e5859308520b3c30e4175808605d43de893503ce1e8c0c182238b560b520f3c1750f7a24d433280428387130456541838f4a02ac04b85570f66230c48280b1138505d62ab87b302ea060c31286450c86190432987a51b1a17620c1c1750156025c02186910aae1ecc44f88b5063e211c343808909ca2a446c684c1083a142422a866d13f21e943cf8dfd05a905d6021832b0f462db4056cc4f130502ae2ab87b300b2187c31087a30f7a1464214823f10ed025e021817505aa1e9431688d502ea010c05580970c6102ae0ba852500861e7c23b8b6d0f4a18b42ab87a90eb6230c45e88b3120a09f4626802307c602ac0da869d0c1e057c2a780ad0af21382055c023116618b400380ab0332157c36f869a812f025c3d681750a4a1ea43ad81830f4a230c31688bd116609f462682bb004625cc2cc840f077e1d1c2fa86ef01562ebc0ff8750830705d40c14097812e123448281750f4a060e16a804282eb16ac2ab87b313aa24d432986590f7a18942468ca30f5a1df402188b30f4a0c6c326840f140608c42f7825f0b960b8c34581351a9502365b886b50b8901466aa8c7080871e9c02887b702ea1ef40468dd1008505d604680510f6e169c2ab87b30f4e01443db808d02ea010c6a387ad0a1a14bc1aa84650aae1ecc2148291089905d60ba808d00a21edc02185570f6632940c1417582ea070c0f3418383061eea0f3c1e7091a01443db80430a1a155c3d985e10a5d079e04680510f6e010c28687a70aae1ea46a385310a5e06541ef836310ea1c0439689d50965070e04680510b4e1eda0bac1750f7618e42ab87b300a21edc3d38043011a11c4239846d091a1434310860f04f610a430e81831a8e1eb423288ef1a89060e468846312d20e220bac7a7088e023206ec5310a5e06540c08c84811b01443db808d01ba1eec16d8c470f490376397808d8f46023406e875b0f5201443db85b70ef9037602887b70f46023464e81c3008614342ab87a901ba05d4297865907be154a0bac08d00a2168c3db40dd81ba01443db80430a1a18842ab87b30c56195424684710c1e0a540ba88fe811b1e8c0e187a700a21edc021850d0aae1ecc3d4875b0f76023406587a502221ef431c81430b2a0ddc1d1852f0b1a2a42046c7bb01961e9c3d180510f6e1ea43ad87a5118622f40f980230306023435241c38162230c3d281e701bb014468b87b680a301440e180b101ba16541b687bb044625bc3d1422380a203741b687bb0aae1ecc1bf8397152210ac2ca81c30f4e199c45987a50c9214ea06ec1c300a21e9c2ab87b3008603743de829d09f2088c3d18a51050e151422e8ce916021e92111c7bd0f4e)) (q (ReplayFast.packedGroup 6 0x846be868486970cac00480210c8a0bb433c822b0006224c31281e111ca1f42115c22b06961f441b383b180120084082879286cf0d9c021822b111e1d5c1d7c2f7100d0de61bc80810dfa1d3c3a088fc86cf23b4115434b8456223c2d3800917e60624160c93902e508ae1158792852b324464e8d1f119108ae44782951126032c4498009004221343b8832b103e0bb434681470582201c1988b71117a2d0c11542c189de224a14ac88f052a311c40f429583c60b6c4034203864a0082004c00919a21dc4426800901be0abc195864d0cd61a5c25f816f85c22124021400981be05bc449832b09e2002440f8295066d05be004881f0196224a0adc3d707b614d2004c3090012230406f400986560af4176889302b6224c1848633109a1dc445582c109de201a002c009000a1d9c0f187cf02de010c09d80c11752266c19b89ab053e087c11781990dba0fda0b7c05902de078c42a800b109a0ee41d7834b00120d1c08482030b5637f432986590f8e1894257872d08061b942a8420386ce0164316827d162105be460816f00861f3c200820306cf0b8440a420387761d9c13e8a2483c7080c0f18147169a16da0f1c1e304070d143df41e388160a641b38202807700ec01e81e286cf016464e810900160a5c1b3862b0b4619642a983df0f7d0d9e64e86550ca616bc2948b330aa5059631583b900160164626894b091e2dc432985950b5613fc1b380c50a420ec42808165130208dc23b854f0c16145434e82968763002c626862b00b219541b38521018a11c43e783b9065e0cc412981330e221984621885f166d0d9e1dc8c4d0c56252c27f86530b562dc414c829f15b609fc34e801b8036039a0b2c5090a020ee4626862b1296123c27f86530b56165432a846f08e21f3c1de83b10016059456d821f029e0fec23b41658b2a2dc402c87cf001603140b2860b04fe271428e86af0dfa0d9c29086610d5604cc4ec870b066e01542f485ed0a9e3032290c4550ee1147637989f300f20c5c57d847682cb0164307829702ca066434e86db00f21bcc38a8afb062d14261dc8c4d0c56252c27f86530b56195423a83bd04fa22f446182c7060a03140b0819903fe1bac36d45018772313431584ff0ca616ac648804306560d6c22a82e1124513fe3e781db04c62d7c4c48b2b1b621c743888981046e36dc52d44c5898a2b2a247c48f104618ac32985ab192213ee1708042891f123c45e84fb060a0ef413e862d00b21dd442a865508ea11c427f860f058e05943534007891e22f4084862d0eea215427d800709ff09f4062829889f71dd442a8216800f001c34e80b51185001e182830704fa001c0b082c701f61b4c36783f90e261402247c62d0eea215416041118eea21540888020824f03040648127008503e624780f889db173c50944e78a3a069c48042e985d2010a263c39709f112f6215863d10ed0b3e167804289530a346de4499897a010a23dc2b711b911ce260894688bb115414c445789fe10646f8816688ab02c4060844d84121e02223c80f188e1fe2218c5671079108e273802085af0b5c021441d81860304403441b8fce202a1f9c0c308f10f2e06189ca87670a0c3e1435b8f8a002c3e842ff896e131c55342f18aca20ba176c4bf10690b9e3cd87890eb21ba2167c10906b5066e12b87c481b303640214037806e066a0bac8d1004100de0ba87c305b60b3c01b4175806e05d427782cf935a1dfa0bac7d9006e0b3c3bf813b139205d2167c03705ce0b3c3ec42e789de271c01b42e3885226ba167ca2f0efd0a8e1b7876d055905d60ba87d1053b28fc3c0403780860ba43e28dad05ee1f640ba87d101b200dc01089f50efd00de0ba87d1006e010a0bac17503371f14175806d05a61f6462787c2831f091462c417580161dfa07fc2ed008500863ce819b1022063c41f80ff115200840ba8861028e23043e78337189a08bc0de8c230351063e07f88a900421e740cd881110c21dec61c816d989a010c5b882ed0b560a8a0a4ca8d0086032c3fb40ff829220fc010879d0336204407f8203131d05260cd881105b21e7441482f104fa2a3c0214045856e0522010c79d02da01140cd8811031e008441f82f105b2010c14188288043066c408800310c21dec00588950d7a0db441b802113550a5609d8214831f1e74022819b102223cc0c78a8b0085063e3ce819b102221843bd8a8d106e0b94414416d8f3a228c0b6818e842b0b94021418f8336204402282970eae09f4065882882db066c40888a3032601140f3819b1022011406085c912ce20fa022c19b102221843bd88a90f3a063c4398b71184601144518deb0f7e252c4b8835702d901160cd881111521e745b8817510c21dec2928045112a1ba451a8a3912a1011610a80430a4a05d43ce819b1022063c4398295008a0a7a14ac043098a16f2022c4c51152066c4088b7110c21dec14c88c30c0e09fc41486530b560b5434e8697195e011409585fa842b1e74454819b1022063c611887310c21dec0608c911b0a0a6419f885f008a039a0c7c1750f3a066c40888a90fb60e2c10a88a30ae2063c02180c1149a0a6444a860706de194c50e829e831f05d43ed88a90f3a0e2c10a88a30ae20a5441f800b112a1314568818f0c2e274c1a8429591520bb462785fe842b066c40888610ef61d144a18deb107e) (q (ReplayFast.packedGroup 6 0xbde17b804286cf133c02141018202010a035c66b00d50ca63358328869719ac34b43498cd613aa193c66b0bc900863458020864b1a0c01043218d0e008218fc68500410c6e3448020862f1a4401042ed8bba0082172c32100410b86193802085bb177c01042cd86360082164c31f00410b1e33e8020855f1a3c01042798c860082120c641004108ce32280208297052c325422b96721bda07bc60901ed071e31181c6840b00146a44107885e041a0ffc005048107ee310854e83e70d1443a41c58c4607120f7c5a70fbd07ae00e886683c7189c33841d58b3607ea0dec1a503a906ce28c81b28353146c3b94199856e07ba0b2c51b098d058606d8d0e82670a1c4d44123901a30d208fc12300110446004883481c30f0c42d40d1874613bc1bb8aa8811f17dc2f8840f0b5621c2043c27d000a07cc14c82970d961b7c01180d080f311546b24007898a010a002c00700f2098c5d48989008600145468d65030a2d4a002c00b000e01e45d4804303b62cac002885d011e03841194007810e00140058009000e266c455804302220b84413810d84fa117203cc0870016002422a800b000e01640b0813b00f20854004810d023e1ad409987cf15b60a64461860b04fe20543e18661156a100a03cc11f0d6a021c005800902c204ec02180050ef2217441b882702ca01e42dd416f8b962964010416582ba001442e877916e21f3c003800b00121a9436288b90041047e0b0813b0086001400381110466001c00281110ef2021c005800902c204cc3e788c3060a047a0b0c9ab02c2001c088833704a62d3404387cf000a002c00481651186047e062811e82cb001400389ab022221745a6882702ca05bc01041659356058419b8253169a1f3c335814e82c3001c0888005060e087c4138143818213ea08fc85d063a217c22e4111801600240868074810f263c460830315aa094c0a38b4d168a10043e78005000e002c004832b0162030402181ff151a141c3ec81ab010e12344eb8871081e304c29b84d902521a241fb85cb0e4e17bc1f184b2810f13dc4ce84d910e2348c13b4005800a021c0a388c1189a2b545a6822f0f9e308c5a282790e2e06a40de4087810e002c004800502ca117461186071252194c2d48552810f00140608adb023d01ce2728020800f001c3ab800704ba01cc42a87751516010c005808712ae2282043c2e5104501ce42a8775106e001e5458043001601cc0cc80870eea2154450800716e20b84411862d04fa2d0c461808f117a241445980c50d3a0f8c0b082c708ea12bc07d86d50e65001e0438a8b008607ac0398199010e22843ba8855189a2a2c021808f000d021e0f1807303322a2c021823304fa01cc0cc81e310ba1de431b40739516010c010811100e62a340f1877910ba021a039ca8b008604440f18233151604440f181ff0042002c004807502860b243b18815103201cc14b860b04fe0a043e78d070d4a1b120ffc0210086051c0c38a8d0466010a088ca8b008604440f5c2e11045066600580090c7201d20a1c00b001218fc03a411f8276030419b87cf1092266c14c825304fa285a082c37f072e104203ac00d020a0db40a4407396e225c4362807500e62142082ca8d0196010c166814300420a0c40a876310910356004800b00f600b2040c68d004101e606b87c8805f0024017807880f7002401785750acd01e6005879a805f002424e874b1486048c32a8c4d182e281c494862907c200bc24486f5122e0a5c296853f010201e403d8316810312744ce840f065a2a1c221402f893a002c6268c17140e0d14198832f0eb204dc0f5400980121f441318561005d002606a884f0f2602040ed822b02ba0024082830f00722b0a082c81f045614944268771100e09f414c80c5016a1a7445e40098f26020440f822b109a1dc441b8009100e0c3c17b8ac281ab00bc3c981470102207c1158105061e035402189e7112626ac2774105805e1e4c19582ed103e21343b8880704fa20dc14c839f151a141a040c79303b600bc42680810196224c1578c2306910206200802e801300240828020805f02044498771109a0954115802f023e06640d5828d040a22120ccc2af0102224c6118771109a09540cc80431b0a324419f81ff002a213a0ffc84d0ee2217c435419985c200ba040c00900420204017411f8fa20abc0048021005e21343b880811126095425684fa81030c94322868d112d00be017822b0a4a0024010884d0ee20cac40f82ed0d1a224c0408807103e18b442687710ca616642d4811f008632443c78a33043a249208fc771109a095401c40818c5a188413e88c304aa194c2cc85a90792047c45e8905060a008c302855302ca11c423a860f058e14540ff86ed0dde1b7c040819904ce262463d87af0bee152c0f241f185ba010a017c22b005e15ac28c8799113207042e581f10fa225dc0e7884e83e3098c496402f90d200bc3e8879313122d7c0908263009e0a140f28b19046e2082017c22b0ada0d2c0048021065607840e985cb0bba00bc27883b1115617c4346855d06061654274402f8ada14640d5846b00c229fc017859516a207c21a5c86904560d2c3e8856d081e209412e81ab08d600d4030434b90d2135442687710656098c1a5850706ce269402180e1075d0d9e195886909aa0d2c2838263134a079a1a5c34b0012) (ReplayFast.packedGroup 6 0x45440584451142085c3ea87750959085e26584451142045440588550eea13443cb821705ae208a26bc31702aa0b2415b88fa89ab308c3a344cb822a202c26580ff1071134641c84cf822a132c4054445822a202c2228839099700143cb44c98192221c4e680c704fe0a0424d8bf6879b0e7c21489df00ae035c31e8907079913162c385851131111608a880b047e0b64220c82305061e5a1ffc5cb05350f8e21183e4838f01cc1f2414b933a05140a5412b838e17da08ac115114204ac1758838877b334403643718ba6284a18ac4450265087647c84c4822b04ac41c82d3022a208a0d6c31b048209142f1412b82561e5c09d89ab0439067e18183208257087419587970a8204ac2008208825708740cf87d506561e5c2a0812b17121e020cfc32b02562f640d6819f0ea50b0e17082b0843b00e41618d9d043a0ad45ec80b10cce1e5c0e6813b09b622c2135cd9d056a2f6433381cd04d50b0e01c879717521f5210ec32b0a8104ae06c8540823710ac55440ed84820c82071c44106f62f0c4c940d1827a13da05cc619158a2a8a031c3030f36159c002880f056a058465c404b8812018a021c423064100561438014806312d405c4015851e0c5400280310086012c30a80e30cd20db44058595051a1fe43b087fd001600540f380d1168604ec4cd8ae7146611b4181830506420c7c18e84d900e6172c3808c1307fe28441b18b8e81c7012c002832b051a1fe4018800b0222185424684c3073e051c4cd8ae709ee0c0c1de404b851e00141958043051a1fe401887610ffa002c088804b0276266c5738a33043a0c14040833707ee22bc35c8769002a019c071848d099a12ec27e8113001e17b42f580f50aee2842071c005051e0a3419587f90096266c3b48015060a1d84519821d07fa1cf40188ae701022ea409d800b022203b41c583710236038c42140ed9002103c154404b8086079c0184043851a00143fc80310656002c088861b0c2a0974200832f11b6130c147830306120c5404080d7063e1af4695858510b60e12018c00519fa0a34002880f00621d843fe832b001604443fc8305168622cc3168655091a0f8c02189e7189a035c695884310160d541b88c9d100217440258cf480870cac00581110c36001440787f90c5a19542468463121900c6002832b0016044430d827b13360cc446080d702560824695890d1086202c4dc83550062010c2c88dcd01da1fe431682c2898f013c53e44c585920c5c1a044bf901e12e6649879a865b25dc1a8412391420b7c3bc832d024621944a8879a824720f40c9812304fa14e2091c83d05321e6c060819302450cb616f883d065a12e425f8296897309f425c44bf91421e6c0c982df107a0a64060812289732534413432d80b222842868d0703b60b7c41e885d0f360cb4413827d046a2714537432d856e2f5216fc2df065a203c002879a865b0b7c19684b9097e1fe447381e6897f085425cc32d09720cac06587f915ce025225cc32b04ba0cdc09d8094865b0cac0028094830f061c3fc42df865a0bdc25c832d05be22ac06f8ae71b4d0b7e16f832c89730cb417b832d061213bc16f8c77135512ce2d3855a895f119419988bf00ad123e06c848e89530b6c413432d865a0cdc1978309104e1e6c09d81f0865b12a4184832d135636aa254c11f06621e6c460813b0219128e06c8780891f08244ef407980f21f12004c00b00110d6643888a111260d645d8448b871205d223ac2cd064111366b0832085cb0b940444405840604221f2c2c906410a6e164831e80c716cc251806306ae0f920b4cc930019056e21584a882871ff43b08255135a0854407410d81b21132080c4fb148d031e33b829a8093062430f8049018e169c552825902d21f844af872502b6105c5ba871d162e169435240e78c3e2bd42d38259161603e432e40798f0e01e441c818d01ce04044a8811082031d94217886481cf01e441c818d0f0e20ac3b28297009e0aec305828113c22d3c683822d0e1901e63c3847502021014145882f009e01e4073810d1025039e0a180e6880b14943c3882b0eca044406482bb12ca123a080c787080a20bc02781010222032407341018b2a35ec41c847510561d9403c836d08a620f42158935116601cc13c84b5095a204c080848a80f311d403c8786880b16546bd8839057611d43c3882b0eca0e2c247811108d21db43dc84530d3e0c041048404891f2dc40648951146a062c30686ab08762d245cb447588ea16542478d7b1071123e23a8787091e095c1b683ab030a07e40ef8933105d123e23a8787187220f4180836c88eb1e1c247883908ea044406484af093e272a257c787091e20e423a81110192082c12b4475851620bc5fe825708ea0812247c765031a0a5c13e8813053e254443280c104ae049c0654475830a079a238c0250032273a22ec0d706a1115603982f48817035c3d543fb8466080c18f43ed8466080c01043e18a3e2dfa1d3c42907da0e9a192c5cb09b20c921efc83d17461e1a1edc5cb063d0f5e2e5831a819f0a7c14b80cf04fe1d1a1e4c42306490ef626c83208777108c101823306410bd619282f506410bf605280888213042417e41598212135a08ec10902b101c608480708087047402140398072010a1dcc4cb00850ec62648042875f12e402140d781ae010a1cfc4d10085))))) (q (q (q (ReplayFast.packedGroup 6 0xd7c5d840a1814200ac0cb813f000a203c00f8d9d001604440a381db1b3e2f643338cdf0661065e09f802b022a028400285a3145e00e42424183881e304c19285ee81431e6c09f802b003e04542838239085e060c3c18d9d032e02840f9c0d917b1065e2d18bc7186e09d20c1c5a312a61efc3298bb31166065c315862909421e140c181f28473168c10bcc17022107b624c842c827f20f408a839b0056045441e87870ff630e427d813e831b1b0c2fc4183881e131c2f7413f907a20ac3b288130c5a063445e401f803e1f1409f81ec803f04540c181ed00562d140f6802b003e080e0f384ef040508465f7882e8407324c3fd41f180ea1e0a0f6c00d003f007c0f6813f0f8907b60f6801f107a2d1401541ed83da00ac252827083db007c0f6802b022a046401c8147169a046400287fd03e21fe41428c4d193a347c5a184a283e300146e6401381ae004a0f6c01f0056066c4f38c1d1026136411982030a0e0c8200fc01f0efd06362be888d1165007e3cd8787005604540c687890eb2046400f8038831b07b4217802b022a06343c1401f894a05045b18c91185e0cdc6058d1f049e17440928a790226007c14a418d831a254c2ce85af118a0a7c6378c4d050224a40128345090e129417741ed8efe1e1c088802b022a10c4131849d176e168c6f38b2b0e9630bc11e81a30c9e17c418c84890d661d7c11c85d1088613dc0948a9880df0f7c0cd402b80de26f4015831707c501be015821d00dd06765f087f880df00ac18b819d084604540f682c90636172c3ec81890b4e24e416e88b5022a169c12c806e83db06743ec811500560c5c036880f031a108c1f28233117a209a037c5f3080e01bc282846708c612341ac419d80560c5c08a842307ca18944a540318062140a052c24105da0c7a051cc7108c6145a04ec23308e900ae08a809d014600ac052819d04ba236c016419d937a020435e83a306ee00b4208813b00e61132052c9bd0102079c12e832f042e2fca015c0a3013a02940ed802b000a00540ce880f1b3e0584214810d027607b408482330406187466a835283db367463e419d822a028c5d987bf091a1782050c7bf068a2022015c0a3013a029408a879b005616c40508783056a0a1c214819d08d2074408482330406187466a850b0cce30620e8c20901b2112a0cec0a501421e0c3cd809d022a028c015819d02ea0e242028132833b04546b982fa81430454052809d01461e6c3ab802b83da1e0c6ce82b5050e10a41358bd903a2199c0e68cd5084605d42318089033a016c01580a1073a01bc163890683db1d644758991057a132a051c09d0222002c016809d0222002c08a80a305ce133c3c181930016133c0f88d730f09064e2558a0882e707c441340a3813a04440058115099e028c0b980388147002c3ac87830b4630146dc8c3d0cb2194c4b884a706310276052811505861e1c0c9809d010220f42d887ef0146044204ec2c3013a10bc0f689bd09861af4108842308c60f241dd83a683db02740c982c3014a045441e80a38146058415a87ab0212080c66a40a38eca23ac3fd409d83261e1c16180a5022a0444170883d137a108c1e48321048e080c409808905061fec15a82ff0cd2161450c838503a60fa42828a23013a028c0f642ff822a064c08882e1107a1e1c4de84230642080c40982830ff60f24061848d05fe162c43b842108710b8620d878683270b0c08a819305c2020441e8209191a0f6a170c2c3022a0b8410a82f7102625f43fd42e1822a0b0c41e85b103260824211846305fa0b8469f832083271e1c1618115022210dc17b85a70ff6064c2224437907a04541618c8d0ff607c421b43bb8b0a115a161c2c3107a020427787fb0f0e079c1dd87f685870b0c08a839b8b4622cc2ac42c3822a1d943fd88eb073507460e882c2873704542d188b309f6204a130c35b0efd029605287c50efe04fe00280370f81029613084cf014a2ea409f4261814a0e6c09f811504c204542178ba90996024c16d44cb988e1e12263c5cb07f509861308ba9099d128e59e85d0891f20543b185d084c3327464882610f2a1efc5af8989165636143fe8b3f0f410e6e0528111022a04fc0b9c00b099e12ac5d940a5822a04fc0b9848f107a26f404080a502221af4261842302ea118c565839b074d029604084ef0b4e06244de8997151220bc21183c908ce0bb417f80a4891f045409f8787083604442d18271091a108c3c08acb01620d544b2882f133214aa052c503014a047220dc4ab018627b2138cbb3022905ce3fd818d17e21e1a09fc13f0f8a1dfc002835b021a1f0209fc13f022a09c408c84cf00160444251848f000a04542d38bf3083605ca251c00b022208240c484a3058300142138800827f04541388787058220f44de808107720eac2638423079220bc1908467027d0b0608a82c104e10f6e25187fa85830eac0c48a130b620b02138c11507b6079c26582710072203a267c02d0f3509c60c6800504e1132e08a80390f2a168c242c8b309090f6e0f383da888b294c44343db907a0f6c220c0390ff50f6e3ca811484e3098c138421786060f6a08ac4451142085c2208115101630e43cb4441888a2284265862709a211045d682d48883085c08a84411015132e26584cf1072087615b821d05920c5c15b88b503a229141f144cb90aa) (ReplayFast.packedGroup 6 0xae33387aa805311f41a48460803f13641b4401d8056045400f801d03122fb455c84ce803b007c00e80170c3e04542d3802900921de442e87d900ae012c02d889305a6209c31982870266074c2ad816108520c0c30886710ce6172c26c856908b233ac3e48a73067a0cec018405b81760ba2025c0170c3e007c024885d0ef200a400e82d3104e2bd41748017022a169c20785ef0b9e1fb402d8c8700961742024c02905d60072014c01f0716007400b82df0c3e04542d3883d0f8a00a402481110986015c09981d30ab60c0c30886250cb618fc0ee86710652172c0418569023a11641f3405b802e039c08a4057802e04542d38acc8093005c08a801f05be169c00e883d0eca20ac05d82f68053005c00f840f022a169c30f85ef0b9e08c43f682df0eca20ac41e801d03ba25d40258c8701e22abc219401f802e04542d3801f0052062412c84cf0126077c6dc803d009100a600e802900ae0bac3ec40578052007c00e805710e20a1c18a80eb11260584214846903a211ec03e815704e6107c02d8d450152130403840eb822a143400b85d30b4e24e40c08a6f0a5e17c42f789eb03920d7c12f871e80af00741758029802e0b7c417801d002e0b7c3e280290266074c2b78151114e147c123832680530074143801705be1f1415a883d0c3e04542e98a6d15ba25d200fc01d002e04540148a8301d60bac3bc885d10e2007c1c388c708ca235c02b8483095d03ae0148115002e2a0c00e82df107a20ac3b2882f003e044402b863d095d00a600e801705be0454075883d0fb221c418a802905d103ae00e82eb003a005c16f861f022a169c4158765012a1fb40ee8975027a03c40778b0b19322852073c5d713d5007600b82df003a03d43fd880f01ce1ff43b080eb100e130c11f8463085202f605e878081d704542d380bb047d039e3fe8761002e187c08a85a7081e307c3f687e1046217bc3e085cf129a1fe457a805506ae2a141c840558ba2321c11f401d822a007407a805501261d843fe8115002e01243c14055802e0b7c07a87fb100200743e080e7010a005c08a85a70ba6143449c85f100aa17ba073c0f50f82005c16f87fb1002203c3fe801d022a169c16c87f9099e08fc06180ef08f2326c1af833f0dca021400b81150b4e24e45608a6f03020a9200ec017022a03ac541801d0ec21ff44078801003e201c1e6842900ae119425d8c01017b24341db401f84b204540c480170b4e03e400f80e70e4a167c29a83bf14961fb43f083610dde175c6108aaf040204c4110401d822a005c54182590b4e292c3f085d7081a30cc4f087251b7207bc01e801d145a1c340e580bd0e0503ae08a80eb0eae2002075c0eb002e187c08a85a701ea1d843e0880f05b21fe457a8b0b0fda0c7437280f303020724537808481e704542d38939010903be00b81150a1e0752075c01705be03d43fd40558a5e065412f8ac8808322642628151048a0c9a015c0171212045200fc49b0b6604fa00bc01f005601b400b402b80aa00ac02084a5003e005c08a82d5120a067206ec135028a13cc0c640bf8162230c4c84055803e005c036805481670b2466a40a18a3e0bb42b140558082015440784b90055015600f880d002d010600f80ff002d007e00f8259022a062402080170592265462c401f808200dc00b801f00820b24099404181ea045400b804100aa04644074055855e26f42d383ff1495010607a801f002e04543e08041129a111a020c0f50f8202843fe8761003e005c0158115055e26f42d38783027a22bc3f68183100215bc02080e501d202fc059805501ba1ac428886a0808304f424f80c302d62ec4075840712320102050c0f50142203c00b8027989e009a050c23f002d007e08a8a83022a028400f8017005603bc0b780298b4e1de43cd885d027a054c49c840f0052060402582d3182614dc3f685ef0bf208c441385cd042603cc2e88129057d03be00b82e9003d028600f82eb002d007e00b802b022a007c4c6880f02de35cc013c2d70ff1007e08a8a83137a005c1578115005608fc00f87610ffa1e0c09e85a70306054a00fc00d01822faa00bc02b022a007c00b8027014207ac41780ef03e626f43ab87fb0f0e2614259811081df20bc20781150b4e20ac3b2850d12720604025852f0fda17bc2fc82310b9a08643c3813d0a6e1aa42e880b301de043a0f5c0a1004e005c00f802b022a07ac0f9c6d1107907ae0f589bd03e604443ab87fb0852119419983e110ed07ce5a0878683d70e2c415876503b61e1c0a9c50d0b4e04f449c81810a5e22bc3f681f301ba07ac0a941f38aaa2b1a0b7c5b1094a1962050c027002e271c0154027804e02840b782f70ff505be00b80f58eae0452050c02705ee00ac08a8017003e076c03d842f0b4e1d5c12e87830ec2051c540840f082a103419a8bf304760de44ec821f03d6006447e853300a9009e08a8017003e00ac01380a108021e6a050c7570142169c10b8401199607ca050c4010f05009e08a80170b4e20f464687fb1166260a00bc203014200ac08a823909de05044de807b085e01d40f887610ffa22bc065833714660cc40ce825306060c1c18e83f707fa1c0435c80170b2e2e3c57c802706c6103c609816f0bdd005e243849301ea005c08980bf00cd08e60f380a0840700ac05082030f0d065e27787fa827f)) (q (ReplayFast.packedGroup 6 0xb643fd41098f821e0c4e8880081eb013c1ca408d989a0232030c97318460aec34d829d08e2297a01ac061006a065a051c6490581014e02980a301ea09ac41e81150212038415a81730fb21e6c4d6811d021905ce17f82870691045641e80e1056a1f6408a8095025f26b45aa8172822b1f6441e879b175200e207ac2fd01ea09ac1438109031a075c097842f022a1d6412a8786822b09ac1438109031a075c097811505ba090446c42dd821200440fb81c2856b0ad416e412f840e0d02084c26b04f21dda07ac02b04620bf421780f50efe1d643c3825505b600e4097878481eb0c9408a80f48057036c01540f5821a03d4084411581c20cf408c8114864b0a1c13582ff00720c940918349868209040d7c429035d0d060fb842d0306052217ec34119a2075c0c6809506960a1c135803903d606f41038325002212d41d6846305f90d06668862704d60d0446a82ec868300ac532432582320386145824f04a60c940d982ff06a20cd4070858907490cf60cc82dd006d066615a80368147014c05182b300da0d241648c5903ae0cf44388199006e09641a04349833200dc159806d04b204c443883418f3609260278ace83b30a2c020c253008103a6027813d01d1038e0d987c88147014c03680e3059231640eb833d059231640eb81d90566066401b82e900da0d2418b82d3116a0d04124835719ca028a1abcacf009e313c40c43498da201b219ec28b03660d4419a80e104820e92071c3bd00a5005e071801686772dec00b40b98172005a196c32d002d0cd635d80168667252400b40eb81d61322194c473002d05960b28016820b041400b408781d6021a192c4e7002d00d601a8016862b100c00b405180a2005a171c2e3002d0a8e1518016837b06f400b41b7836e005a0d5c1ab002d0c3e1e280168123024400b430786da005a17fca51002d0bee22f801685df11dc00b42ed89f2005a170c3dd002d06960d2801685bf134c00b40a7814e005a155c2ab002d0b7649b8016836706cc00b42c793ee005a161c9bf002d0b0629d8016857f148c00b41a18342005a04cc099002d0a2e1458016857b03ac3f142ad8cda005a001c003002d07860f08016854b1db400b427784ee005a150c0eb0d390a760758888852b275c00b41a98352005a144c43f002d0a1634c80168333066400b41b98372005a139c7f3002d09c62b6801684db27e400b406180c2005a135c519002d0996448801684af1c8400b42538ad6005a127c7b9002d091e3cc8016848b295400b4243855a005a11dc9ef002d08e66b88016846f114c00b4231861e005a110cce7002d08665bc8016842f109400b42139b8e005a101cbf9002d0806490801683eb07d400b41f79b1a005a0f9cca3002d07be49e801683d70f1c00b41df84da005a0eec901002d0756452801683a307dc00b41cb982a005a0e4c0eb0afd06c65698016835f277400b41a7872e005a0cec5b9002d065e2a18016832b06c400b418d834e005a0c4c373002d061e075836483070dfc00b41818b7e005a0b7c375002d055e1bd801682a714f400b41498a8a005a09fc547002d04b628d8016821f06bc00b40f386d6005a077c36f002d01762b8801680a7203c02980170ff61d84217805d0b560d7432987c10c4a100a02ec0170ff61e0c00a851901e603bc02e81231002041423b87c11a7a0b04027817703ca15140e083551b1a0e54176824281df1fec3c18a2f027e2d1407740f38ff61e0c1e087f9021e1f045d484fa80a7014c40740f1840e0c9c2b44053802e14640788053189e1fe414680f280a7005c07882c90f0601143e087610a320b543fc8149062e0174052880102a22aa46c683c7053a014c1ea8545016223840bb897f116632440fc812d0b321fa20a8c31704f2071a0a4c0170f0614644f3813f100227441aa8149137627a20a4c01709320d9c0298aa9078a151209fc01706de0a2c3dc8053034a10ac24c80a9089d03c602287c1027e096462781e914261fe424685cb051a03e4400893101e104fe3c180450f8204fc02e880105aa1fe451f801c827f1e0c0988801081e336c07f4045808a005a097c263066e04bc59e860482670a8430e4131802e1464145856b0081048e13c8073096a10ac1c1411d802e096428c8871011e013c4ac85cb071e079208cca2f027a12944ce882e822b2e2412b410f802e14642b6893f08b61da207cc0170a321ee42b58177132a158a07ac0170a320a24079c23311b103c600b851908c6314202ec0170eda0a2c02e805281df005c3e0880108ee11ac207803481d7149400b40e7994e12e205dc2d9103102a606c88e0812f0d9c24c885680fb0b5440f405b907a0a0c065881280af181c13f8281156208dc3c8404b89de20f200ec9bb0f01005e08a805b0096015c00e801705be20f404b87fb00fa079a04bc057002e0b7c41e801d09dd01f608a801d0196025a038c2650825015e02b807d003a01c203ec01d01fe0454025801d05aa025a025c017022a01f402580bb0f89012e03e8017003a203402587d880fb045402d801700fa007416f883d032e01f400b82df107a02a404a407d80ae01f205dccc905bd02a600e814880fb007403e807180da01c2049c0d70f9101f600b801d101a048a038c80d101d016e664801680af005c025c62712960452024c7f906121fea018c1870ff5) (q (ReplayFast.packedGroup 6 0x6041808b02807b000c18a80788077000400b800d003a000c18a826b05920abc40680a5063e0c842e584d9007616540c0803d149601c201ec001002e0abc16480a5101a00741498003062a03bc12783b5128a08fc01983b68077000c11f8669006b1234068401d8002005c006801d000609ac04081030d7a0a1c25e8181033a33b200ec001002e0034135801d006a06040ce80aa806b000400b800d003a000c18a826b051601ac40081090f821fec1aa8035084d007600e8003062a0bac15787c1053609642e58bf501220a2c400401780761e2442e803d0ffa001441580450f8e0124145859507b200ec3c4803d0ffa001441580450f8e01241278017054606dc1a1403d868a0d1c0708841056a03d43e3403b80a610bc01e879b0eb200ec0508787017e0d743bf40bf8f36000418a8233189e1e12050c045012f37f43bf403b807a1e6c0298097014200ea04bc045007709ac01d85950306069c42b815b04e900ee3bf8759000209ac176812300761874256824104f202fc04b81f7089d00f60298001000a03c401e883d00f20c541198c4f102500f60788053052600041648045007a054418b80a503ee070c1da82be807b01140788053007a1f640c2811b0516165412c80f90b96292a08dcbed10e100f6046803d0eba06145008b4f091a07cc3b540f180a6001407880790143000413581d304e20c540d580a1022b09e41a040f180a600041648045002e054418b80a503ee090c07881831606003c58e86fb095a03fa078c05304d607dc0a4817704860bb41a888bd024618741198816802f0114000801701e216540c181a7023604544388b1d17fa2744215827907de0d54483809313d104560008c39116604545e5826b120e18741468a93102e126406b411b844a093a08ac27904662a4a078c045002e09ac14582ed01e2057443840f184d60bb4091803b0c3a090413c823303ee090c4938816802f09ac3ec801705da048c01d861d048209e411981f7124e1f0a01dc42b06a207ac0eb81a5040e004200bc5950306069c4598b0302b61f0a000c0010f1200ec0018017062a1f1c07887fd03520122078c06b007501261a28347009100ee00087890076001441580450f8e0d141a38131009303d4420403b800221743c487fd19a201b401c882b01c204ec15a89890f8d0006000800d002e00ec024405986020eca01dc00500060c5403c8059033a06042ca826b16e206a40388185057600ec14f80c515de27c45254071800a1f2c581812702b6248a02cc0030522324c11f40498002003400b826b00b201240c0819d00e202ae216842b097a026400a87fa80e302ac2ca81730c3e0cac17581150362200412c842b009e2fb404c817904f608d43e981e500e22082024c003062a005c03582910f821fec4d68b5f042a012202cc001001a005c001826b00b206040ce80ab01e20a1c25e8cec81e3165430f876103620964236815b0ff22c2c57a865c815706740c08003062a09ac3e084bd16050166006801700060c54145805900d61f045c487fa80d7000c214833480b3003413582eb0f822004084835517da00d60bb8148802f000c18a8307003a001400b829100f1005e00e800500060c541358307051600d400b880d00d619a200bc307000612ec266839f002e2ff40a4830f1b3100d640687c4803b13bc001801d03d60a3c0eb81a5040e046c483401d84d60c1c17684ef0ed100060298001003a1e6c04a80450efe37f404a80450efe1d642568209017e1e0200ec05304d60074668803503b221c201ac005107a01143d887d8803b014c002800100b209ac01a8779107a01143ec801d0b2a060c0d38b1d096a0a940ad8871104e01c41418b0b0f0202c44bf8b350c950076002883d008a1f641458871003a01860608964803b0a2c43880450fb2082400e403580a600140008059006a01e40f082ef0b960d2c2ca80aa806b36fc022803501820a0c56d84ad05aa1f0a01ac26b02620bb4091804504121e0405888c3006a0b540d288190f8605240788355070203d201ac0450e86259439f400180a604c4000879b0f1a0254022877f0c4e1d6402c85e700c100060298131000a000441e8765105e30e4046819b035600d2000c053026210bc022815700021f6401fc7b110e100062a48935007e00043ae876b0b4216d462682bd01e9055e0228053026210bc0ab87d910e22ff40b78595034e0fd44e8840f12b20d542f7838113d2172c04981d704e505be43880450fb209ac176815d93a20d540a481a50f91055e0228053026230e40b785951476123425080d700a6165445981a30c4e001402c842903960a3c0ae40d782ae035c4f4415d8b2a22cc0d181a70c4e057417081bd03ae028c0c583270f8625641c0827283971bec3a187ff0e9a0df405881fd184103c61358149069a06f40eb80f082df09ac02982ed008a04c40b78177117a06940bb874303961cfc48a81f882df011413582ed02462364313814906aa08840b7834d02ba06f40eb820700220c9c2368273070225cc685818b8ed61f2c40c88bd1846062c14e42c1834a34ba091cbc3051a05240e581771179040e00180810d7a06c4039812306420f4c00a82cb0ff6040c11f41a9852603bc129824f050a06a40bb8a0f076900d6207827104d600d20b9c4c305160a942348285023b06746f841158ff2) (ReplayFast.packedGroup 6 0x7bc2ca82d7017d00ee15b81a100ba09bc0d581d106a6077200ec1a101de0072011c1f314ee0b8a00ec295089e06541a8400f912621a466e879280030074007800105d6044401182f7009a0034130848105e1008e007801d00060cd421082eb04d6094c011803b06aa0004088800d018610ea01dc239032d008e00782f70039003e000801d01aa003400781110ff60324011828310260a3404c842108760d5403c895102ee08ea011c01d001a000408880c904160072007c01d001a011401d800f0046000420e82d9009e0c044b288008047203400e400f803a01141358253050a203401182c9055e02940208151001d010600e800300460abc1f282c9014a00ec1428001001a1074029849f1396010401d4053800209ac4038167053209ec1d6404f92461f0201dc23f0039003e008800f009d008e01181d7048d008e00e80450046094c135804f031200ea027c1bb069a065a011c253060e09941608256803b008c00e8001009a013c029889308621e6c3ec80c312360a1c16482b30562075c0714053803a008c0008053022212ac5c98a0902362e82029c00100da064c463404f8002013c0888ba50861013e0268001077a224c3cd87d90186246c1de81b3048e075c3e44023809e0074000804d05d20444218826100a6017c17880850016098c3c48022810b0134000826100f700e41d58a13189e172c409842307d9017e000801d05d210c41298001009a09841358039075621fc5094053803a0ba40008431022209ac24e8c17140e0d54053404f803a000408f82e9022210c404a882b0eca189c02680df00a60bc40278aff00720eac0f4817109da2c6424a8747016e2592029c2e90366094c0008431126a16541008108809b074c12382b4807700ec0a94023865e26246118b99041e048427183bf0dae1b9c026814c803b000400e81110862144c5208001003a0444289843100460bc46b5805304c2017c3ac861280bf04440c5851280a70004088851308620bc46b581db04da0e0402982e70eb2083c6118c05173224bc067833f0e8e058c3598299072610d41aa81030cb1014e00081110012032456d86e901cd008e000801d0222144c218802300a60384130805f00162cac3c4861280bf000408880790a25014e00e800100f603c40cd401d803a203c3cd805f010a014c0444085810a02263ec828302b6209a02fc01d0f36203c01182c90112054418b84d7014a1f6458e805f10e21ec407f40898f36203c04480530fb2000444980c91235022600088930f3621743bc838b010a1f6407f8171030a03aa00ec023003a02240558053013d02ae042809f81f212ac0008ca913f502261648001100e010418b804304662e4c3fc405f84a6017a020c783027a000420e80e4803b008c000808900a6027c00e80ff01a203d200ec09f000235ac07f801d008230ec3ac409f80a60b243c188010f82027c0a88317014a02aa04fc001100e127402787610656267409a814b04a223d2044c02305920214044809f02a20c5c05280ab01fe03461958a0b02aa0004068827d1be60c5c066c2c90466010a055c15500021f0455483b105ae1a5204fc0850002127404f8d6b05e60074500875c813f02141c587fd0f061f0405584fb0ff218b411e859504a6027a055c49d0b5605c40be8651081a0c6403880aa81130214000880701ea03fa011c001023e02240118111174a20f2011c08900460004066805302de203c267887101e61f620b7cba500a6000440388690f261f44079cca912c903360448023000203cc449880f019a05cc26780850fb2056e18082d481e702140798ba501f103ce0008807095628ec2ca815a8113000408f8089022220f43fd809510561d9406486e9020103c60e982468113008c000815501120b5c07880f31126133c43880c900a625943ec40f381e6334417940f38c4e187c00089fd091a1a540d287d081e30b5c0aa861f0002203c31381a501e102260118155010a0b5c04480f3000205bc0bc84ce82e7230c413416f823e282c34a877f02bb29743e140f382aa021416b8001101e03c63e08a1b0d29027e0b781728113094c000811f100e207c3e8827d0d2a03c414b8177098a095a02fc0f308320ce2011c1570045014e0e9827100be0adc04f8088804705740c0815d0c3e000402988930046189c0d2c2b7058d062e06489648303295c0bdc80f0f3605e652e8826813f075404f417384a624640df876882df06240db813e8047224c626802282bb0b5c029415b84a609ac48c81bf0ed206240a94157994e12fa011c84d0ee2224c40387d1103e1e4c13e8297053227f4011817b016a128426a41498006060444041318102000c166804281c3073c070411b8186368a084c001023e1eaa06fc7c506b6037a07cc00101f1040e2ca82fa81f321343b884ad0fa103d66fe87d081e30ebc1d882cf1416059a073c00107520442070c26b08460e1c19683a081a328d43c4875905a102fe45987f881571274502823c814303cc09f40718e02061a037c49d0e961ba2035c9e7103d014e0008111005e20f441587650ff601bc31386e9047a165417d83551a4e032404a4041909a1dc400e8806807b039c07f403b84d6010200ec6e9011a1e4a00bc183034e2c72000c001002e003400e8005007a00ec002803d055e0b24052880d00060c5435e81c7047e)))) (q (q (ReplayFast.packedGroup 6 0x2bec51d824d04be04a423783fd183500860198021047e003409e8003055e0b2419084d9000e201460988008043023c0038b2f004200b402f806b00fe1e6c3ac84ac805b203c4008cdd0f0500860038b2f011e008401680ff0126025c3cd4093881e359c3d8808d0fb10086019880f004203fa047c08f012612fc36882d513ce323a049c08f000e00cc16482b719aa0b5c04980ff0002103c08b8d67165e0264627827d11861e6c14b8b7108e205fc3528a3511261e6c3e48b2501ae0c742468135133902663c2808d104d024e047802d800e00b407f408f800e203c4008783081e336c045c2d70ff2313c07f407f97fa017a038c40f1826037427a402180021e0c0038801081e1d843fe85ab022e02fc2f787ed03460b3411985cb0b9a008426c8c1309ea04d425085d080d721c461c878c80bf1f6461c877e80ab080c1f58152809b0004116822f144d00ce000804d0066015431185d30cae36bc02f8071081e307c6b3806a80e3001c3c680c9118602ea035c5f70b5a166c602821b019d017e406803280ab1e0c0038801081e05ac11f403d8c4e16ac11e40338002013400385d3006600f4016865f011e307c3cd821b12a100f601e8032809b013402a8169047d015600082d90c46001c3fe876110021e0c3fc840f16162bd411f813d164a22bc406863500a90146028836709322aa40b283ce80a302a406b87fe809b000400386230ba636bc32b803302ae00f4016808f081e307c126825f1ace16ac2d6859b155e1ca464b40338002001c40788010f06103c60f8cdb0b5603fa016c8710f1a21043b5808c802f02bc0da4007800e0bac00b8051000e005c0168001000e203411f804d083a174c01980530c4236bc1c582d90132181c3198a350ff1014e37c87e4806710740194051800e1a4c00184670846010c03f82e4809b001c349814900060a9423484c3023a0a4200bc00705d6005a01ac259004700042e98621027a36bc5a6812a802f001c0068017004500ce16c88071186207a00bc007001a001c00b823f055e000c1f284d9006a07ca014c9c905c5005e003800d002e008e011841d130d008e11f8006802f001c0778003085207cc1718465097613340148045069e18740fa80331955001e000805f10ba1de4003838b0f36005c02880231126030c02687d9059201b41698c5904b2209c0e0817108f2022c31a8bcf08762d2443781c8809b014c00b402380460134028c001002e017c3cd885d0ef2008c003838b00a2224c061806b0fb201b409c85d304b207140b885f114b616b438e80f70e02072421d406b8002017c3cd80511126001c061801700ba043c15c80b9054e174c0ef81fb03820ccc5b540518002005c02f802301de11a403587d90ba601b4028825901b61f240c682190b2a17c200bc05f0f36008c003880f002e0c5c14180cd104d005e003805f0f36203c00b88930506024c0384099800218845588afb043e2c9c04d8b4681270004003805f0506174c310885d03b602246ef8a3500ae318a044c2d5104d005e02f879b101e008c00380ef054a0a0c00b80718fb20c0429c40178002203c2e980c10c4221740ed805d002e0a6414f86070c1606441c64017802e06ac09f405f8002017c0448023062e119c211807f05ca010c18d8241031e178a032c06500e2160a044c3bd00bd01be00084ab0c4e2ac457d8a3b025216642d480c30455017e011806f00be001c03c808589560c5c5208905019a1fe203cc793100e107414c860704fa194c111881e80df27f402f800709561e4c403841d126a0a642d5827d00f901ae15c803a80bf008c0268627149207ca026c46908520ca4152831702ea108c03f834f05ca03b201dc10f034200ec30886191675008e00380230f3604f402f804d15e6224a02fc4bf000d008e0038023009a017c4f2862d05a61e1202fc2d3174601aa029c2870566017408782f8809b03bc21481f305c611943ee833b10ee11fc0ac83c307e206e410c404185c602c44c3403b821e09da011c00700460104654803a80831e0c5a088068047001c17180b1004600ee25289fa80470b8c05889870f05001e1748023071601343bc885d0f36203c02087d901fe061400380c9110e183413f8281018e05c45a4803a800f001c44940418f36014c44980c911860102029c209003a0684049404d809a03fc6fe8023009a03fc00082590b560dc450980bf062e131a026c023009a03fc029805f0eba1f1c374405f99a2135a029c0ff00a61f44003c0ef000d014e2d586530cb20b5c303862d091a0a6440f80b10039013e077846904120a8c228845d08910136000802306561ff43b087c101fe013440384d70c4e16ac1b88afb156228ec12f824d02520c4c24a84a70c6a1742026c209003a0684054402385d20b5c011817b004603fc0268c3b0eb201ba026c02305ae290c3fc403b8e0a061a011c2e90046224c3c988070ee221340b64027835601740c180a080470ba401d8023101e1f64013895d00830b5c413402781de0e2c020824309320aaa011c023004e0134027848d03e5009e013804d81de090c24c81f28047008c026404f940227ec32c86550f8e1d743bf80b5018a0c8a026c0a905c501163088619025a33b201dc1a10076010604982e2807700ec0778041055a0b5c40a8763011a1e12020c1a1015200741b384991552) (ReplayFast.packedGroup 6 0x560008209002a122a008c0070f0e00440888b41000e00440888787004600b40568036805b001c3fd803300530324105883c8047001c3c380110222110406481e7000e240c41e4011800e1e1c008813d00461f1401482108047001c01186d1107a000c64987fb050e0584214833b0c39008e00380230ff613bc41e89e705b6204a011c0071872016a008c0070022066c0f382f7000e1f143c380350ff500460038787002200c400387fb006600841cf8015105e049c1054011807200040038011105e103c0f3883d0a0e06ac0ed87870c421d94415800b0ff6008c00e84d9182613d40388135028a12442508599090e17445b886d50452175407d85e30bee0fec1178c79058a204a011c241034e05940968123035d0076000800700160bd430881148023001c0d580ef002a017409f8499046d002e0038095001600444d6800700020044005809510561d942e9801d0f8a33441d5883d004600b408880c3038a04e40b885f70be2014c2cd89650002105c07b871b0872125c244402d8002174c048801f800e000c08386bc803b001c00085d30022007c08880950016030c029802d086200744158623007a25d431983f3166a18d44ad8afa807b001c04a801f02222d04005401f800e02540058011003a334441e8003046210a4161802a803b26b400380010ba620ac3fd80c10532182c0fd8d65053e064402b4011800e002c04a80110276007400f800109de2c04254401f8002189c666833706120c2c186865304ce16642d48c9105b6123a00ec0070002002c04a8011027600143fe87611602303c3fc80cb004218141868ccc8023001c0058095002200740888ba309de10c200ec00709de20f4415806b000e010408c4011800e1fec04a800b0506204c00880cb0041004600380950ff6002c4158c3900d5002e003809500220074005803d04ba0bdc00f812f0fb100f600387c50756007c01bc2f71079007e1b880008017001c000801d0022025401b800b003d00de0038cd100421fec3e28035830a081200ec007012a007401a8031001100d6003801d002200c4088802d05ee10c2016c0070eca00f4016401d800e004404a8cd100420074088811f0a260324105401d800e00040088095085e007400fc0051602050c3fc401d800e3344010839f03b620ac3fd8b71002a003c093829f03220a6400085d30c46181c305827f156207ec55a8790802b001c0d0840b003900460038011023e1104003801102220254064811f0201004601c8001000e079c04a80210022005400380010c46174c6d7819b000a2cac69e812b0f8100460008007012a079c0108011002b013c1c480010ba6189c00f4011800e025401a8005028e00540084035800e00040f380210ba6189c1b484dd03b61d9401a800f081e17dc592804d04d100d600381a108160b8a018c0d9046100460188429042601440f580a3002100ce003882b0eca02343fd4021800e203c002883c801f001c4008005105d001e0078021050e0acc01b8035001e133c0218033006a012400387d88067000401a800f004201b417582d3006608c442e8893104e02c42e9863315620da41888635168e0fcc0474043806a003c267802105d6001c3ec803500dd001e003803500c221c201ac00f00420a1c1598035006f0b2418b82b10002108c0d68042806b0ef4010400f806a016401980210566001c175879b10e204f45f7803701661f24207816102d6003a030c021056601b412c824880b3008403686d1006500d602c8079009200d401980610f3501e60198021000e0bac3cd8871081e01bc0b588c680df0084143847b01060b4c08782eb00da10a40b087c9039a29cc106824480c303a43ec40598c4e279401940358066008403680070f9600d43c6404985d6008201fc00107a21152019c2e9004300cc01080070092133c030821d00de00fc11f813100b100fe01f87d880df203403f80fe80c300040108151062e001c4078003029206c410e8045052215cc101405586060f5a024c001000e00840198049071202140ba807880930154019802109ae03fc6fe804880ab022c01980210002001c1c4808502ea201a024c77f00020c5c003838902ea108c3e8809d02b900ce000803303b600840038049099e174c2b9806104b217c42ca803f00061a4c148866900aa052425b8044807f00fc4074061800e133c406880f10e2018407f4049800e00cc024802100d6334407f404980921e22035c0010c4e174c31081e315f632446118d8500d500ce00085d300661884010806f00fa334426780c10532181c3058ab103f62ad46d7829f0322271203ec23f011201f466887d8811300042e986211b5e33443cd889301921c3c0298d8f06d22ac4237812909be12c4393873480fb08fc23184290412112c48680b11bde33444618227104d01be07f880d006601bc04486270caa12ac3c9828300f901be07f880d006601bc044c79b00ff0a0c044406f8042189c21484630caa123405e406b8252256a00fc463003e235a019c021006601ac00085d30ffa00843c1806f05b21fe4319807f100e10745588369025218d45a38b27011f014c4a7407f88c6130c214890d076e112a037c761005a203a035c02100660004010880d101e189c00383890f062bec03784d90cfe201a019c761047e203c07f802d800216ac31383711562)) (q (ReplayFast.packedGroup 5 0x1d643c4800305261284279807709c217441cc86cb0da62cf455a804701fa182c30480d3002d005601880028027000c06c82e2801f004c002c0390007001c0008011000603540178009099e044428987590f1218840058c051732308c107833f019e24bc0da806910be108c0af82990a9e172c1f68785120a18b46fd40038036006400780110016133c00a80050006020435e825d0b2a06c419785f100e6015200dc00f085e004400e800500350076008800f085e1ff43b082548033006400a8011001e1004006401b8f12006a00cc01100321e24007842f00371d6412a4019801e004e2008010801f001c005800f002600540408149060e18ea009c001001e004c00580190f121d643c184ad0efe122c00882a5020a006a00cc0110026003c002813b0ffa1d8419b899b192208bc3e78c231b0a181427189d9043e049435b80190162019c4e18112801f004c008801d002a000c183807503e2007c007801b17521f0200dc1ab0035007e00881410ec2002c20780cb0ff228cc19888df060a0fe439c82a8803703bc00d401d8022004c32684a5145e1e0c5e3878d01de34cc32c805f0b2a06ac00dc05d027d004e000800b03ce00540098022802b00843cd4013802210bc00987890eb21e0c39d8c23002a1dfc5af883113210056008875903b6021c4c84013802200140098b450f81004e0038011028e079c283800b0356004c0078c1309b20074120819f1181004e00381ab0022009c0d0805d0026085c0f682888023001c3c3800b0022005400d801f0222030c5d0883d000623cc0a4803f154e01140ce8669091a10f421c8355084204cc0fa401f800e00ac008800b003e20f42d58659091a07cc24580008057001c00d804b000e1e1c015811117460052015c00100360044014c00b0916001c17f80ef054a11a415182df00562eec1a0401b800e0054008878700161fec060801b12f220f400188f30292007c08883cb091a00a4334401f800e002c47981490006007c014c19d007e10b200dc0070ff600543c3801b0222290402d401b800e1fec00a80110eca20ac0058029107a12b400d4029800623cc18386bc8037001c3c380150ff603043b2882b053209fc140829f00360a8200ac0070022002c00a87c500520bdc03d883c8053001c00a87c500221e1c00587fb005206146fe883d000623cc0a483b90cd207fc0ce8951105e10b415281108053001c3fd80150f8a00443b2882b0016079c41e80290c260442014c0010047013c2454015800e005417b883d015a00e200ac00700221e1c3b2882b00161fec00a811100461ba40144023800e1e1c00580110ff6005408880c90201) (q (ReplayFast.packedGroup 3 0x1dfc4db8a97026e0062002c011001e001426787590f1210bc12a8012801f004400789ad0027000400280290005003e002810d00050016007810b00220014009800f0eb21e240a084a5002a1e344f28c4d066e13f45b186290496096c20488cf0ba10056001800f002200140098141136e1dfc0cc803a8027003c002800309de1e6c4f38da2801f001400889c7000613bc0028011145e050400889890662018c3ec40058006003c00282f70f350016000800f0eb2001400180d9002210bc310800b00261e3462689d5002a1dfc4db8c0b152e04dc00c8655091a222c00b40198002180c3168ab5029d005e0008011026e) (ReplayFast.packedGroup 2 0xe00140088009000200342184001800e000c00281110326000c0058011000a00243ac800104ba16ac4d5832f0242247a001c005000600e40038011001204440018b931b45002e00380010022188400280090eb21e2408880030016290c24e8b590f0a281c53580b1004a0b6c0328cf90462)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2459269 : (runProg 6 (evenMask 217) (s2459269,get4 s2459269 0) p2459269).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h52 h56 h58 h60 h64 h75 h91 h94 h107 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u124 := (R u60 Z3052 60)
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
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2459269 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4022,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1049 u5 5),(R u101 (R u71 Z1997 71) 101),(R u57 Z2922 57)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4122,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u57 Z1245 57),(R u101 Z2313 101),Z3257⟩,⟨Z635,(R u94 Z1552 94),Z2483,Z3635⟩,⟨Z871,Z1765,(R u37 Z2716 37),(R Z3941 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4058,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1099 u150 150),Z2064,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u71 Z367 71),Z4156,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u94 Z1319 94),Z2343,Z3319⟩,⟨(R u7 Z713 7),Z1588,(R u121 Z2529 121),Z3696⟩,⟨Z894,Z1865,Z2762,Z3961⟩⟩,⟨⟨⟨Z141,Z4079,Z141,Z141⟩,(R u71 Z1169 71),Z2148,(R u121 Z3142 121)⟩,⟨Z452,(R (R Z1469 u30 30) u157 157),Z2366,Z3385⟩,⟨Z774,Z1657,Z2590,Z3769⟩,⟨Z917,(R u101 Z1889 101),Z2797,Z3981⟩⟩,⟨⟨⟨Z264,Z4101,Z264,Z264⟩,Z1199,(R (R u107 Z2217 107) u123 123),(R u94 Z3194 94)⟩,⟨Z557,(R u94 Z1534 94),(R Z2408 u43 43),Z3495⟩,⟨(R u1 Z817 1),Z1732,(R Z2641 u123 123),Z3903⟩,⟨(R (R Z993 u52 52) u148 148),(R u37 Z1911 37),(R Z2853 u120 120),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4027,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1070 u69 69),Z2022,(R u57 Z2926 57)⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z4130,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,(R u121 Z1268 121),(R u101 Z2322 101),(R Z3262 u123 123)⟩,⟨Z652,Z1557,Z2487,Z3645⟩,⟨Z877,(R Z1814 u67 67),(R u101 Z2734 101),(R Z3946 u76 76)⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4064,(R Z61 u130 130),(R Z61 u130 130)⟩,Z1129,(R u121 (R u107 Z2093 107) 121),(R u57 Z3110 57)⟩,⟨⟨Z386,Z4167,Z386,Z386⟩,(R u91 Z1368 91),Z2347,Z3325⟩,⟨(R u7 Z725 7),(R Z1603 u79 79),Z2548,Z3742⟩,⟨Z901,Z1869,(R u56 Z2767 56),Z3966⟩⟩,⟨⟨⟨Z158,Z4083,Z158,Z158⟩,Z1182,(R Z2164 u122 122),(R u121 Z3150 121)⟩,⟨Z456,(R Z1473 u157 157),Z2370,Z3412⟩,⟨Z778,(R u37 (R u1 Z1677 1) 37),Z2594,Z3813⟩,⟨(R Z938 u27 27),(R u101 Z1895 101),(R Z2803 u120 120),Z3986⟩⟩,⟨⟨⟨Z284,Z4105,Z284,Z284⟩,Z1203,Z2260,(R Z3205 u122 122)⟩,⟨(R (R (R (R Z571 u11 11) u28 28) u44 44) u140 140),(R u94 Z1538 94),(R u107 Z2420 107),Z3506⟩,⟨(R Z833 u145 145),Z1749,(R Z2646 u123 123),Z3912⟩,⟨Z1000,(R u101 Z1934 101),(R u56 Z2863 56),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4033,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1076,Z2029,(R u121 Z2939 121)⟩,⟨⟨(R u7 Z340 7),Z4135,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u121 Z1279 121),Z2332,Z3300⟩,⟨(R (R Z675 u30 30) u142 142),Z1569,(R u57 Z2497 57),Z3665⟩,⟨Z881,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u101 Z2746 101),(R Z3950 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4068,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u7 Z1139 7),Z2124,(R u57 Z3117 57)⟩,⟨Z440,(R (R u91 Z1389 91) u123 123),Z2353,Z3352⟩,⟨Z762,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3747⟩,⟨Z906,(R u37 Z1875 37),Z2771,Z3970⟩⟩,⟨⟨⟨Z162,Z4089,Z162,Z162⟩,(R u56 Z1189 56),(R Z2169 u122 122),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z462,Z1499,Z2374,Z3445⟩,⟨Z798,(R u101 (R u65 Z1703 65) 101),(R (R Z2618 u52 52) u179 179),Z3825⟩,⟨(R u91 Z948 91),(R u101 Z1901 101),(R u56 Z2810 56),Z3990⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4112,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1220,(R u37 Z2281 37),(R (R Z3233 u64 64) u191 191)⟩,⟨Z602,(R u94 Z1542 94),Z2439,Z3545⟩,⟨(R u65 Z853 65),Z1753,Z2689,Z3921⟩,⟨Z1019,(R u101 Z1939 101),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4053,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1088,Z2048,(R u121 Z2943 121)⟩,⟨⟨(R u7 Z344 7),Z4148,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2339,(R (R Z3315 u120 120) u124 124)⟩,⟨(R u94 Z694 94),(R u91 Z1580 91),(R u121 Z2516 121),Z3689⟩,⟨Z887,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u56 Z2755 56),(R Z3955 u76 76)⟩⟩,⟨⟨⟨Z87,Z4073,Z87,Z87⟩,(R u7 Z1148 7),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3132 121)⟩,⟨Z446,Z1431,Z2359,Z3373⟩,⟨Z769,(R u94 Z1634 94),Z2573,Z3754⟩,⟨Z910,(R u37 Z1882 37),Z2784,Z3975⟩⟩,⟨⟨⟨Z183,Z4093,Z183,Z183⟩,(R u56 Z1195 56),(R u107 (R u75 Z2205 75) 107),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z485,(R u94 Z1530 94),Z2382,Z3470⟩,⟨(R (R Z805 u76 76) u79 79),Z1726,Z2624,(R Z3895 u76 76)⟩,⟨(R u91 Z961 91),(R u37 Z1907 37),Z2824,Z3997⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4118,(R u7 Z311 7),(R u7 Z311 7)⟩,(R Z1233 u120 120),(R Z2299 u173 173),Z3239⟩,⟨(R Z620 u5 5),(R u94 Z1546 94),(R (R Z2459 u64 64) u176 176),Z3611⟩,⟨Z865,Z1757,(R u37 Z2703 37),Z3935⟩,⟨Z1028,(R u37 (R u7 Z1971 7) 37),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4023,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1050,(R u101 (R u71 Z1999 71) 101),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z321 71),Z4123,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1253 57),(R u101 Z2316 101),(R Z3258 u123 123)⟩,⟨(R (R (R Z646 u69 69) u73 73) u79 79),Z1553,Z2484,Z3639⟩,⟨Z873,(R Z1787 u43 43),(R Z2722 u181 181),(R Z3942 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4059,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1100 u30 30) u150 150),(R u57 Z2070 57),(R u57 Z3010 57)⟩,⟨⟨(R u71 Z368 71),Z4157,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u94 Z1320 94),Z2344,Z3321⟩,⟨(R u7 Z714 7),(R u91 Z1590 91),(R u121 Z2532 121),Z3701⟩,⟨Z895,Z1866,(R u56 Z2764 56),Z3962⟩⟩,⟨⟨⟨Z155,Z4080,Z155,Z155⟩,(R u71 Z1171 71),Z2152,(R u121 Z3143 121)⟩,⟨Z453,(R (R Z1470 u30 30) u157 157),Z2367,Z3386⟩,⟨Z775,Z1659,(R Z2591 u122 122),Z3773⟩,⟨Z918,(R u101 Z1890 101),Z2798,Z3983⟩⟩,⟨⟨⟨Z267,Z4102,Z267,Z267⟩,(R u56 Z1200 56),(R u107 Z2250 107),(R u94 Z3199 94)⟩,⟨(R (R (R Z567 u11 11) u28 28) u140 140),(R u94 Z1535 94),(R u107 Z2409 107),Z3500⟩,⟨(R u1 Z819 1),Z1734,(R Z2642 u123 123),Z3907⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),(R u37 Z1913 37),(R Z2855 u120 120),Z4003⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4028,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1072 u69 69),(R u56 Z2023 56),(R u57 Z2927 57)⟩,⟨⟨Z334,Z4131,Z334,Z334⟩,(R u121 Z1270 121),Z2325,(R Z3263 u123 123)⟩,⟨Z653,Z1562,Z2488,Z3651⟩,⟨Z878,Z1818,(R u101 Z2738 101),(R Z3947 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4065,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u7 Z1132 7),(R u121 Z2096 121),(R u57 Z3111 57)⟩,⟨(R u1 Z392 1),(R u91 (R u75 Z1373 75) 91),Z2348,Z3327⟩,⟨Z758,Z1606,Z2551,Z3743⟩,⟨Z903,Z1870,(R u56 Z2768 56),Z3967⟩⟩,⟨⟨⟨Z159,Z4084,Z159,Z159⟩,Z1184,(R Z2166 u122 122),Z3155⟩,⟨Z457,(R u94 Z1474 94),Z2371,Z3415⟩,⟨Z779,(R u37 (R u1 Z1678 1) 37),Z2607,Z3820⟩,⟨(R Z943 u27 27),(R u101 Z1896 101),Z2806,Z3987⟩⟩,⟨⟨⟨Z285,Z4107,Z285,Z285⟩,Z1209,(R (R Z2275 u76 76) u124 124),Z3211⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u94 Z1539 94),(R Z2432 u79 79),Z3517⟩,⟨(R u65 Z840 65),Z1750,Z2676,Z3915⟩,⟨Z1011,(R u101 Z1936 101),(R u56 Z2869 56),Z4007⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z4050,(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,Z1077,(R u56 Z2030 56),(R u121 Z2940 121)⟩,⟨⟨(R u7 Z341 7),Z4138,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1288,Z2333,Z3306⟩,⟨(R (R Z676 u30 30) u142 142),(R Z1574 u27 27),(R u57 Z2499 57),Z3666⟩,⟨Z882,(R (R Z1841 u52 52) u164 164),Z2748,(R Z3951 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4069,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u7 Z1143 7),Z2126,(R u57 Z3118 57)⟩,⟨Z441,(R u91 Z1421 91),Z2354,Z3353⟩,⟨Z764,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3749⟩,⟨Z907,(R u37 Z1876 37),Z2772,Z3971⟩⟩,⟨⟨⟨Z163,Z4090,Z163,Z163⟩,(R u56 Z1191 56),(R u107 (R u75 Z2200 75) 107),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z466,(R u94 Z1527 94),Z2375,Z3446⟩,⟨Z799,(R u101 (R u65 Z1704 65) 101),(R (R Z2619 u52 52) u179 179),Z3854⟩,⟨(R u91 Z952 91),(R u101 (R Z1904 u69 69) 101),(R u56 Z2811 56),Z3992⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4113,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1225,(R u37 Z2284 37),(R (R Z3234 u64 64) u191 191)⟩,⟨Z605,(R u94 Z1543 94),Z2450,Z3606⟩,⟨(R u65 Z854 65),Z1754,(R (R Z2698 u120 120) u124 124),Z3925⟩,⟨Z1020,Z1957,(R (R u56 (R Z2882 u52 52) 56) u184 184),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4054,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1089,Z2050,(R u121 Z2944 121)⟩,⟨⟨(R Z360 u136 136),Z4151,(R Z360 u136 136),(R Z360 u136 136)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2340,(R (R Z3316 u120 120) u124 124)⟩,⟨(R u94 Z695 94),Z1583,(R u121 Z2519 121),Z3690⟩,⟨Z889,Z1845,(R u56 Z2757 56),(R Z3958 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4074,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1149 7),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3136 121)⟩,⟨Z447,(R (R Z1446 u76 76) u124 124),Z2361,Z3380⟩,⟨Z770,(R u94 Z1635 94),Z2579,Z3756⟩,⟨Z911,(R u37 Z1883 37),Z2786,Z3978⟩⟩,⟨⟨⟨Z186,Z4094,Z186,Z186⟩,Z1196,(R u107 (R u75 Z2209 75) 107),(R u94 Z3188 94)⟩,⟨Z486,(R u94 Z1531 94),Z2385,Z3488⟩,⟨(R (R Z806 u76 76) u79 79),Z1727,Z2627,Z3897⟩,⟨Z970,(R u37 Z1908 37),Z2832,Z3998⟩⟩,⟨⟨⟨(R u7 Z312 7),Z4119,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1235,(R u101 Z2304 101),Z3240⟩,⟨(R Z621 u5 5),(R u94 Z1547 94),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3613⟩,⟨Z866,Z1758,(R u37 Z2706 37),Z3937⟩,⟨Z1032,(R u37 (R u7 Z1973 7) 37),(R u57 Z2919 57),Z4019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4024,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1054,(R u101 (R u71 Z2000 71) 101),(R u57 Z2924 57)⟩,⟨⟨(R u71 Z322 71),Z4128,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u57 Z1254 57),(R u101 Z2317 101),(R Z3259 u123 123)⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),Z1555,Z2485,Z3641⟩,⟨Z875,(R Z1791 u43 43),(R u101 Z2729 101),(R Z3944 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4060,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u94 Z1120 94),(R u57 Z2074 57),Z3105⟩,⟨⟨(R u71 Z369 71),Z4160,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u94 Z1331 94),Z2345,Z3322⟩,⟨(R u7 Z719 7),(R u91 Z1592 91),Z2541,Z3703⟩,⟨Z897,Z1867,(R u56 Z2765 56),Z3964⟩⟩,⟨⟨⟨Z156,Z4081,Z156,Z156⟩,(R u71 Z1174 71),Z2154,(R u121 Z3144 121)⟩,⟨Z454,(R (R Z1471 u30 30) u157 157),Z2368,Z3388⟩,⟨Z776,(R u37 (R u1 Z1666 1) 37),(R Z2592 u122 122),Z3774⟩,⟨Z921,(R u101 Z1891 101),Z2799,Z3984⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4103,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u56 Z1201 56),(R u107 Z2251 107),(R u94 Z3200 94)⟩,⟨(R (R (R (R Z569 u11 11) u28 28) u44 44) u140 140),(R u94 Z1536 94),Z2411,Z3501⟩,⟨(R u1 Z821 1),Z1735,(R Z2644 u123 123),Z3909⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),(R Z1931 u166 166),(R Z2856 u120 120),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4029,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1073 u69 69),(R u56 Z2025 56),(R u57 Z2928 57)⟩,⟨⟨(R u7 Z335 7),Z4133,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u121 (R u91 Z1274 91) 121),Z2329,Z3293⟩,⟨Z663,Z1563,(R u57 Z2490 57),Z3661⟩,⟨Z879,Z1819,(R u101 Z2740 101),(R Z3948 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4066,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u7 Z1135 7),(R u121 (R u107 Z2102 107) 121),(R u57 Z3112 57)⟩,⟨(R u1 Z396 1),(R u91 (R u75 Z1381 75) 91),Z2349,Z3328⟩,⟨Z759,Z1614,Z2560,Z3745⟩,⟨Z904,(R u37 Z1873 37),(R u56 Z2769 56),Z3968⟩⟩,⟨⟨⟨Z160,Z4085,Z160,Z160⟩,(R u56 Z1186 56),(R Z2167 u122 122),Z3158⟩,⟨Z459,(R u94 Z1475 94),Z2372,Z3420⟩,⟨Z780,(R u101 (R u65 Z1692 65) 101),(R (R Z2615 u52 52) u179 179),Z3823⟩,⟨(R u91 Z945 91),(R u101 Z1898 101),(R u56 Z2807 56),Z3988⟩⟩,⟨⟨⟨Z286,Z4108,Z286,Z286⟩,Z1213,Z2276,Z3226⟩,⟨Z599,(R u94 Z1540 94),Z2435,Z3521⟩,⟨(R u65 Z845 65),Z1751,Z2677,Z3917⟩,⟨Z1017,(R u101 Z1937 101),(R u56 Z2875 56),Z4008⟩⟩⟩,⟨⟨⟨⟨Z35,Z4051,Z35,Z35⟩,Z1082,(R u56 Z2031 56),(R u121 Z2941 121)⟩,⟨⟨(R u7 Z342 7),Z4139,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1296,Z2335,(R (R Z3311 u120 120) u124 124)⟩,⟨(R (R Z678 u30 30) u142 142),(R Z1578 u27 27),(R u57 Z2503 57),Z3668⟩,⟨Z883,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2753,(R Z3953 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4070,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u7 Z1145 7),Z2135,(R u57 Z3123 57)⟩,⟨Z443,(R u91 Z1422 91),Z2356,Z3359⟩,⟨Z765,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3752⟩,⟨Z908,(R u37 Z1879 37),Z2773,Z3973⟩⟩,⟨⟨⟨Z164,Z4091,Z164,Z164⟩,Z1193,(R u107 Z2201 107),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z483,(R u94 Z1528 94),Z2377,Z3449⟩,⟨Z800,Z1712,Z2621,Z3866⟩,⟨(R u91 Z954 91),Z1905,(R u56 Z2813 56),Z3993⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4114,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1231 u120 120),(R u37 Z2285 37),(R (R Z3235 u64 64) u191 191)⟩,⟨Z609,(R u94 Z1544 94),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3608⟩,⟨Z859,Z1755,(R (R Z2699 u120 120) u124 124),Z3927⟩,⟨Z1021,Z1958,(R (R (R u56 Z2883 56) u64 64) u184 184),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4055,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1097 u30 30) u150 150),Z2052,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u71 Z365 71),Z4152,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R (R Z1313 u30 30) u58 58) u154 154),Z2341,Z3317⟩,⟨Z700,(R u91 Z1584 91),(R u121 Z2523 121),Z3691⟩,⟨Z891,Z1854,Z2758,(R Z3959 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4077,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1163 71),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3137 121)⟩,⟨Z450,Z1447,Z2362,Z3382⟩,⟨Z771,(R u94 Z1636 94),(R Z2588 u122 122),Z3757⟩,⟨Z913,(R u37 Z1885 37),Z2788,Z3979⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u76 76),Z4099,(R (R Z188 u67 67) u76 76),(R (R Z188 u67 67) u76 76)⟩,(R u56 Z1197 56),(R u107 (R u75 Z2211 75) 107),Z3192⟩,⟨(R (R Z487 u73 73) u76 76),(R u94 Z1532 94),Z2392,Z3489⟩,⟨Z811,Z1728,Z2632,Z3899⟩,⟨Z982,(R u37 Z1909 37),Z2843,Z3999⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4120,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u57 Z1242 57),(R u101 Z2307 101),Z3241⟩,⟨(R Z623 u5 5),(R u94 Z1550 94),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3632⟩,⟨Z868,Z1760,(R u37 Z2710 37),(R Z3939 u76 76)⟩,⟨Z1041,(R u37 (R u7 Z1974 7) 37),(R u57 Z2920 57),Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4025,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1056,Z2011,(R u57 Z2925 57)⟩,⟨⟨(R u71 Z332 71),Z4129,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u121 (R u91 Z1265 91) 121),(R u101 Z2320 101),(R Z3260 u123 123)⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),Z1556,Z2486,Z3644⟩,⟨Z876,(R u107 Z1799 107),(R u101 Z2732 101),(R Z3945 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4063,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1125,(R Z2086 u43 43),(R u57 Z3106 57)⟩,⟨⟨(R u71 Z370 71),Z4161,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1338 u122 122),Z2346,Z3324⟩,⟨(R u7 Z720 7),(R u91 Z1597 91),Z2547,Z3706⟩,⟨Z899,Z1868,(R u56 Z2766 56),Z3965⟩⟩,⟨⟨⟨Z157,Z4082,Z157,Z157⟩,(R u71 Z1175 71),Z2158,(R u121 Z3149 121)⟩,⟨Z455,(R (R Z1472 u30 30) u157 157),Z2369,Z3390⟩,⟨Z777,(R u37 (R u1 Z1672 1) 37),(R Z2593 u122 122),Z3810⟩,⟨Z924,(R u101 Z1892 101),(R Z2802 u120 120),Z3985⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4104,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u56 Z1202 56),(R u107 Z2254 107),(R u94 Z3204 94)⟩,⟨(R (R (R (R Z570 u11 11) u28 28) u44 44) u140 140),(R u94 Z1537 94),(R u107 Z2414 107),Z3505⟩,⟨(R u1 Z823 1),Z1737,(R Z2645 u123 123),Z3911⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),(R u101 Z1932 101),(R u56 Z2862 56),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4032,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1075 u69 69),(R u56 Z2028 56),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R u7 Z339 7),Z4134,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u121 (R u91 Z1276 91) 121),Z2330,Z3294⟩,⟨(R (R Z673 u30 30) u142 142),Z1568,(R u57 Z2493 57),Z3663⟩,⟨Z880,Z1831,(R u101 Z2742 101),(R Z3949 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4067,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u7 Z1137 7),Z2117,(R u57 Z3116 57)⟩,⟨(R (R Z410 u11 11) u137 137),(R u91 (R u75 Z1384 75) 91),Z2351,Z3351⟩,⟨Z761,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3746⟩,⟨Z905,(R u37 Z1874 37),Z2770,Z3969⟩⟩,⟨⟨⟨Z161,Z4086,Z161,Z161⟩,Z1187,(R Z2168 u122 122),Z3166⟩,⟨Z460,(R u94 Z1478 94),Z2373,Z3443⟩,⟨Z782,(R u101 (R u65 Z1698 65) 101),(R (R Z2616 u52 52) u179 179),Z3824⟩,⟨Z947,(R u101 Z1899 101),(R u56 Z2808 56),Z3989⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4109,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1219,(R u37 Z2278 37),(R (R Z3232 u64 64) u191 191)⟩,⟨Z600,(R u94 Z1541 94),Z2437,Z3524⟩,⟨(R u65 Z847 65),Z1752,Z2683,Z3918⟩,⟨Z1018,(R u101 Z1938 101),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4052,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1083,Z2033,(R u121 Z2942 121)⟩,⟨⟨(R u7 Z343 7),Z4147,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2336,(R (R Z3312 u120 120) u124 124)⟩,⟨(R u94 Z690 94),(R Z1579 u27 27),Z2511,Z3670⟩,⟨Z884,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u56 Z2754 56),(R Z3954 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4072,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u7 Z1146 7),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3124 57)⟩,⟨Z444,(R u91 Z1425 91),Z2358,Z3372⟩,⟨Z768,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2570,Z3753⟩,⟨Z909,(R u37 Z1880 37),Z2778,Z3974⟩⟩,⟨⟨⟨Z180,Z4092,Z180,Z180⟩,Z1194,(R u107 (R u75 Z2203 75) 107),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z484,(R u94 Z1529 94),Z2379,Z3469⟩,⟨Z804,Z1724,Z2623,Z3868⟩,⟨(R u91 Z958 91),(R u37 Z1906 37),(R u56 Z2815 56),Z3994⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4115,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1232 u120 120),(R u37 Z2291 37),(R (R Z3236 u64 64) u191 191)⟩,⟨Z618,(R u94 Z1545 94),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3610⟩,⟨Z864,Z1756,Z2700,Z3929⟩,⟨Z1022,(R u37 (R u7 Z1962 7) 37),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4056,(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R Z1098 u30 30) u150 150),Z2055,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u71 Z366 71),Z4153,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2342,Z3318⟩,⟨(R u7 Z707 7),(R u91 Z1586 91),(R u121 Z2525 121),Z3694⟩,⟨Z892,Z1861,Z2760,Z3960⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4078,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1165 71),Z2145,(R u121 Z3138 121)⟩,⟨Z451,(R (R Z1468 u30 30) u157 157),Z2365,Z3384⟩,⟨Z772,(R u94 Z1644 94),(R Z2589 u122 122),Z3765⟩,⟨Z915,(R u37 (R Z1888 u5 5) 37),Z2796,Z3980⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z4100,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,(R u56 Z1198 56),(R u107 (R u75 Z2214 75) 107),(R u94 Z3193 94)⟩,⟨(R (R Z488 u73 73) u76 76),(R u94 Z1533 94),(R Z2404 u43 43),Z3491⟩,⟨(R u1 Z814 1),Z1729,Z2633,Z3901⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),(R u37 Z1910 37),Z2850,Z4001⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4121,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u57 Z1244 57),(R u101 Z2310 101),Z3251⟩,⟨(R Z625 u5 5),(R u94 Z1551 94),Z2482,Z3633⟩,⟨Z869,Z1761,(R u37 Z2712 37),(R Z3940 u76 76)⟩,⟨(R Z1046 u5 5),(R u101 (R u71 Z1988 71) 101),(R u57 Z2921 57),Z4021⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2459269 ok2459269)
